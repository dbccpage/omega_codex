import Gln.GaussianModel.Arakelov.GradedModules.CentralForms

noncomputable section
namespace Arakelov.Graded
open Finset Function Layers Arakelov.Graded.Mod
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal
variable {G A Λ σ τ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} [LinearOrder σ] [Fintype σ] [LinearOrder τ] [Fintype τ]
  {r n c : ℕ} {a b : G} {ε : ℝ≥0∞} (μ : Gauge Λ)

namespace Mod

def IsOp (S T : 𝒜.Mod Λ) (d : ∀ a, S a →ₗ[Λ] T a) : Prop :=
  ∀ (s : 𝒜.Central) a b, a + s.deg = b → ∀ m, d b (S.act a b s.val m) = T.act a b s.val (d a m)

theorem Hom.isOp {S T : 𝒜.Mod Λ} (φ : S.Hom T) : IsOp S T φ := fun _ _ _ _ _ => φ.comm ..

variable (𝒜 Λ) in
structure Complex where
  K : ℕ → 𝒜.Mod Λ
  d (p) (a : G) : K (p + 1) a →ₗ[Λ] K p a
  op (p) : IsOp _ _ (d p)
  dd (p) (a : G) (m) : d p a (d (p + 1) a m) = 0

def Complex.Kills (L : Complex Λ 𝒜) (p : ℕ) (s : 𝒜.Central) (a : G) : Prop :=
  ∀ b, a + s.deg = b → ∀ m, L.d p a m = 0 → (L.K (p + 1)).act a b s.val m ∈ (L.d (p + 1) b).range

variable (T : 𝒜.Mod Λ) (y : σ → 𝒜.Central)

def Small (n : ℕ) (a : G) (ε : ℝ≥0∞) : Prop := ∀ k : σ → ℕ, (∀ j, k j ≤ n) → T.along μ y (a + ∑ j, k j • (y j).deg) ≤ ε

variable {μ T y} in
theorem Small.pow (h : T.Small μ y n a ε) (p : 0 < n) : T.along μ (y · ^ n) a ≤ 2 ^ (card σ * n) * ε := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 p
  rw [← kosLength_eq]
  exact T.acts.kosLength_pow μ _ (fun _ => n) (by simp [mul_add]) fun k l => (T.kosLength_eq ..).trans_le (h k fun j => (l j).step)

theorem Complex.map_le (L : Complex Λ 𝒜) (u : 𝒜.Central) (l : card σ ≤ n) (pos : 0 < n) (e : a + n • u.deg = b)
    (kills : ∀ p < n, ∀ V : Finset σ, ∀ j, L.Kills p (u * y j) (a + p • (u.deg + ∑ i ∈ V, (y i).deg))) (small : ∀ p ≤ n, (L.K (p + 1)).Small μ y n b ε) :
    μ ((L.d 0 a).ker.map ((L.K 1).act a b (u.val ^ n))) (L.d 1 b).range ≤ (n + 1) * (2 ^ (card σ * n) * ε) := by
  subst e
  let d (p) : (∀ a, L.K (p + 1) a) →ₗ[Λ] ∀ a, L.K p a := .pi fun a => L.d p a ∘ₗ .proj a
  have de (p a m) : d p (emb _ a m) = emb _ a (L.d p a m) := funext fun b => by obtain rfl | n := eq_or_ne b a <;> simp [d, emb, *]
  refine le_trans (μ.le_of_map (emb _ _) ?_ ?_) ((stairs μ (y := y) (u := u) (g := a) (d := d) (fun p => (L.K p).acts)
    (fun p _ _ ⟨m, e⟩ => ⟨_, e ▸ (de ..).symm⟩) (fun p s _ => funext fun _ => L.op p s _ _ (sub_add_cancel ..) _)
    (fun _ _ => funext fun _ => L.dd ..) l ?_).trans ?_)
  · rintro _ ⟨m, z : _ = _, rfl⟩
    exact ⟨_, ⟨⟨m, rfl⟩, by simp [de, z]⟩, ops_emb _ (u ^ n) rfl m⟩
  · rintro m - ⟨_, ⟨m, rfl⟩, e⟩
    exact ⟨m, emb_injective _ ((de ..).symm.trans e)⟩
  · rintro p l V j _ ⟨m, rfl⟩ z
    obtain ⟨v, e⟩ := kills p l V j _ rfl m (emb_injective _ (by rw [← de, z, map_zero]))
    exact ⟨_, ⟨v, rfl⟩, by rw [de, e, ops_emb _ _ rfl]⟩
  · refine (sum_le_card_nsmul _ _ (2 ^ (card σ * n) * ε) fun p m => ?_).trans (by simp)
    exact (kosLength_eq _ μ (y · ^ n)).trans_le ((small p (mem_range_succ_iff.1 m)).pow pos)

def koszulComplex (z : τ → 𝒜.Central) : Complex Λ 𝒜 where
  K _ := pi fun V : Finset τ => T.twist (∑ j ∈ V, (z j).deg)
  d _ a := T.koszul (z · |>.val) (∑ j ∈ ·, (z j).deg + a)
  op _ s a b e m := funext fun V => by
    subst e
    change T.koszul _ (∑ j ∈ ·, (z j).deg + _) _ V = T.act _ _ s.val (T.koszul _ (∑ j ∈ ·, (z j).deg + a) m V)
    rw [koszul_apply, koszul_apply, map_sum]
    refine sum_congr rfl fun j k => ?_
    rw [map_zsmul, T.act_act ((z j).maps (by simp [k]; abel)) s.maps, (z j).comm]
    exact congrArg _ (T.act_act s.maps ((z j).maps (by simp [k]; abel)) _)
  dd _ _ := T.koszul_koszul z fun _ => add_comm ..

def Divides (z : τ → 𝒜.Central) (s : 𝒜.Central) (a : G) : Prop := ∃ g : τ → A, (∀ k, g k ∈ 𝒜.deg (s.deg - (z k).deg)) ∧
  ∀ (V : Finset τ) b c, b = a + ∑ k ∈ V, (z k).deg → b + s.deg = c → ∀ m, T.act b c s.val m = T.act b c (∑ k, (z k).val * g k) m

variable {T} in
theorem Divides.kills {z : τ → 𝒜.Central} {s} (h : T.Divides z s a) (p) : (T.koszulComplex z).Kills p s a := by
  rintro _ rfl m e
  obtain ⟨g, d, h⟩ := h
  refine Set.mem_of_eq_of_mem (s := SetLike.coe (LinearMap.range _)) ?_ (sum_mem (t := univ) fun k _ =>
    T.koszul_kills z (d' := (∑ j ∈ ·, (z j).deg + (a + s.deg))) (fun _ => add_comm ..) (fun _ => (add_assoc ..).symm) e k (d k))
  refine funext fun V => (h V _ _ (add_comm ..) (add_assoc ..) _).trans ?_
  exact (T.act_sum (fun k _ => mul_mem (z k).mem (d k)) _).trans (Finset.sum_apply V _ fun k V => T.act _ (∑ j ∈ V, (z j).deg + _) _ (m V)).symm

theorem along_le (z : τ → 𝒜.Central) (l : card σ ≤ n) (pos : 0 < n) (dvd : ∀ p < n, ∀ V : Finset σ, ∀ j, T.Divides z (y j) (a + p • ∑ i ∈ V, (y i).deg))
    (small : ∀ V : Finset τ, T.Small μ y n (a + ∑ k ∈ V, (z k).deg) ε) : T.along μ z a ≤ (n + 1) * (2 ^ (card σ * n) * (2 ^ card τ * ε)) := by
  refine le_trans ?_ ((T.koszulComplex z).map_le μ y 1 (a := a) (b := a) l pos (by simp) (fun p l V j => by simpa using (dvd p l V j).kills p) fun p _ k l => ?_)
  · rw [along, funext fun _ => add_comm a _]
    rw [Central.one_val, one_pow]
    exact μ.mono_left fun m k => ⟨m, k, act_one ((T.koszulComplex z).K 1) ..⟩
  · refine (homology_pi ..).trans ((sum_le_card_nsmul _ _ ε fun V _ => ?_).trans (by simp))
    exact (congrArg (T.homology μ _) (funext fun _ => by dsimp only; abel)).trans_le (small V k l)

end Mod

namespace Axes
variable (x : 𝒜.Axes r) {T : 𝒜.Mod Λ}

def reach (r c : ℕ) := (r + 1) * (r + 2) * c

def loss (r c : ℕ) : ℕ := (r + 2) * 2 ^ ((r + 1) * (r + 1 + c))

theorem sum_le {k : Fin (r + 1) → ℕ} (h : ∀ j, k j ≤ n) : ∑ j, k j ≤ (r + 1) * n := by simpa using sum_le_card_nsmul univ k n (by simpa)

theorem along_pow (pos : 0 < c) (h : ∀ q ≤ (r + 1) * c, T.koszulDefect μ x (a + q • x.unit) ≤ ε) : T.along μ (x.axis · ^ c) a ≤ 2 ^ ((r + 1) * c) * ε := by
  simpa using Small.pow (T := T) (y := x.axis) (fun k l => by simpa only [along_axis, axis_deg, ← sum_smul] using h _ (sum_le l)) pos

theorem small (pos : 0 < c) (h : ∀ q ≤ reach r c, T.koszulDefect μ x (a + q • x.unit) ≤ ε) : T.Small μ (x.axis · ^ c) (r + 1) a (2 ^ ((r + 1) * c) * ε) :=
  fun k l => x.along_pow μ pos fun q m => by
    simpa [← sum_smul, add_smul, mul_smul, add_assoc] using h ((∑ j, k j) * c + q) (by grw [sum_le l, m, reach]; exact Eq.le (by ring))

theorem complex_le (L : Complex Λ 𝒜) (pos : 0 < c) (kills : ∀ p ≤ r, ∀ q ≤ reach r c, ∀ j, L.Kills p (x.axis j ^ c) (a + q • x.unit))
    (small : ∀ p ≤ r + 1, ∀ q ≤ reach r c, (L.K (p + 1)).koszulDefect μ x (a + q • x.unit) ≤ ε) : μ (L.d 0 a).ker (L.d 1 a).range ≤ loss r c * ε := by
  refine le_trans (μ.mono_left fun m z => by exact ⟨m, z, by simp⟩) ((L.map_le μ (x.axis · ^ c) 1 (a := a) (b := a) (n := r + 1) (by simp) r.succ_pos (by simp)
    (fun p l V j => ?_) fun p l => x.small μ pos (small p l)).trans (Eq.le (by simp [loss]; ring)))
  simpa [mul_smul] using kills p (by omega) (p * #V * c) (by unfold reach; gcongr; exact (card_le_univ V).trans (by simp)) j

theorem along_le (z : τ → 𝒜.Central) (pos : 0 < c) (dvd : ∀ q ≤ reach r c, ∀ j, T.Divides z (x.axis j ^ c) (a + q • x.unit))
    (small : ∀ V : Finset τ, ∀ q ≤ reach r c, T.koszulDefect μ x (a + ∑ k ∈ V, (z k).deg + q • x.unit) ≤ ε) : T.along μ z a ≤ loss r c * 2 ^ card τ * ε := by
  refine (T.along_le μ (x.axis · ^ c) z (n := r + 1) (by simp) r.succ_pos (fun p l V j => ?_) fun V => x.small μ pos (small V)).trans
    (Eq.le (by simp [loss]; ring))
  simpa [mul_smul] using dvd (p * #V * c) (by unfold reach; gcongr; exact (card_le_univ V).trans (by simp)) j

theorem koszulExact {W} (h : T.Regular x W) (z : τ → 𝒜.Central) (pos : 0 < c) (dvd : ∀ q ≤ reach r c, ∀ j, T.Divides z (x.axis j ^ c) (a + q • x.unit))
    (mem : ∀ V : Finset τ, ∀ q ≤ reach r c, a + ∑ k ∈ V, (z k).deg + q • x.unit ∈ W) : T.KoszulExact (z · |>.val) (a + ∑ k ∈ ·, (z k).deg) := by
  simpa [koszulExact_iff] using x.along_le (.strict Λ) z pos dvd fun V q l => (h.koszulDefect_eq_zero_of_regular _ (mem V q l)).le

end Axes
end Arakelov.Graded
