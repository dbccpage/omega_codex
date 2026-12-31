import Gln.GaussianModel.Arakelov.GradedModules.HereditaryRings
import Gln.GaussianModel.Arakelov.GradedModules.KoszulEstimates

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Current
open Finset Filter Function Arakelov.Graded Arakelov.Graded.Mod
open scoped Pointwise
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r : ℕ} {x : 𝒜.Axes r} {a b : G}

attribute [local instance 2000] Graded.Mod.module

theorem exact_of_chain {K : ℕ → 𝒜.Mod Λ} (d : ∀ p, (K (p + 1)).Hom (K p)) (dd : ∀ p a m, d p a (d (p + 1) a m) = 0) (onto : ∀ a, Surjective (d 0 a))
    (h : ∀ p ≤ r + 1, (K (p + 1)).KoszulExact x.form (x.from a) ∧ ∀ V, (d p (x.from a V)).ker ≤ (d (p + 1) _).range) : (K 0).KoszulExact x.form (x.from a) := by
  let δ p := (K p).koszul x.form (x.from a)
  let D p := LinearMap.piMap fun V => d p (x.from a V)
  have comm p y : D p (δ _ y) = δ p (D p y) := funext ((d p).koszul y)
  suffices ∀ j p, p + j = r + 2 → ∀ z, (∀ V, ∃ y, d p _ y = z V ∧ (#V < p → y = 0)) → δ p z = 0 → ∃ y, δ p (D p y) = z from
    fun z e => (this _ 0 (zero_add _) z (fun V => by simpa using onto _ (z V)) e).elim fun _ e => ⟨_, e⟩
  intro j
  induction j with (intro p l z k zero; choose y e low using k; obtain rfl : D p y = z := funext e)
  | zero => exact ⟨0, by simp [show y = 0 from funext fun V => low V (by grind [card_finset_fin_le V])]⟩
  | succ j ih =>
    obtain ⟨reg, exact⟩ := h p (by omega)
    obtain ⟨u, e⟩ := ih (p + 1) (by omega) (δ _ y) (fun V => by
      by_cases l : #V < p + 1
      · exact ⟨0, (map_zero _).trans ((koszul_apply ..).trans (sum_eq_zero fun j m => by simp [low _ (by grind : #(V.erase j) < p)])).symm, by simp⟩
      · exact (exact V (congrFun ((comm p y).trans zero) V)).imp fun _ e => ⟨e, by simp [l]⟩) (koszul_sq _ y)
    obtain ⟨v, e⟩ := @reg (y - D _ u) ((map_sub ..).trans (sub_eq_zero.2 e.symm))
    exact ⟨v, by rw [← comm, show δ _ v = _ from e, map_sub, sub_eq_self]; exact funext fun _ => dd ..⟩

theorem exists_sum {T : 𝒜.Mod Λ} {c} (h : T.KoszulExact x.form (x.from a)) (p : a + r • x.unit = b) (q : b + x.unit = c) (z : T c) : ∃ y : _ → T b, ∑ j, T.act b c (x.form j) (y j) = z := by
  have h : T.KoszulExact (x.form · ^ 1) (x.jump 1 a) := by rwa [show x.jump 1 a = x.from a from funext fun _ => by simp only [Axes.jump]; module, funext fun j => pow_one (x.form j)]
  have h : x.Vanishes 1 T r a := Axes.vanishes_iff.2 fun z _ => @h z
  simpa using h.exists_sum (b := b) (by simpa) (by simpa) z

def present {T : 𝒜.Mod ℤ} (Z : T.Sub) (a : G) : ((𝒜.self.twist (-a)).finsupp (Z a)).Hom T :=
  ⟨fun b => linear _ (Finsupp.liftAddHom fun z : Z a => (T.span z.1 b).toAddMonoidHom).map_add, fun b c f m => by
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add _ _ p q => simp only [map_add, p, q]
    | single z g => exact (congrArg _ (Finsupp.mapRange_single (hf := map_zero _))).trans ((Finsupp.liftAddHom_apply_single ..).trans (((T.span z.1).comm b c f g).trans
      (congrArg _ (Finsupp.liftAddHom_apply_single (fun z : Z a => (T.span z.1 b).toAddMonoidHom) z g).symm)))⟩

theorem present_single {T : 𝒜.Mod ℤ} {Z : T.Sub} (z f) : present Z a b (.single z f) = T.act a b f.1 z := Finsupp.liftAddHom_apply_single ..

theorem present_mem {T : 𝒜.Mod ℤ} {Z : T.Sub} (m) : present Z a b m ∈ Z b := (Z b).sum_mem (t := m.support) fun z _ => Z.mem _ (m z).1 z.2

def syzygy (T : 𝒜.Mod ℤ) (a : ℕ → G) : ℕ → Σ T : 𝒜.Mod ℤ, T.Sub
  | 0 => ⟨T, ⊤⟩
  | p + 1 => ⟨_, (present (syzygy T a p).2 (a p)).ker⟩

theorem eventually_regular (reg : x.IsRegular) {w c : ℕ} (pos : 0 < c) (divide : ∀ a ∈ x.ball w, ∀ j,
      x.form j ^ c ∈ AddSubmonoid.closure (𝒜.deg ((w + 1) • x.unit - a) * 𝒜.deg (c • x.unit - ((w + 1) • x.unit - a)) : Set A)) :
    ∀ᶠ n : ℕ in atTop, ∀ T : 𝒜.Mod Λ, (∀ b m, m ∈ AddSubmonoid.closure {T.act ((-n : ℤ) • x.unit) b f z | (f) (z)}) →
      (∀ k : ℤ, |k| ≤ n → T.KoszulExact x.form (x.from (k • x.unit))) → T.Regular x (x.ball w) := by
  filter_upwards [eventually_ge_atTop (w + r + 3 + Axes.reach r c + (2 * r + 3) * (r + 1))] with n big T gen whole a m
  let o (p : ℕ) := (-n + (p * (r + 1) : ℕ) : ℤ) • x.unit
  have cone {a b} (h : a ∈ x.cone) (e : a = b) : b ∈ x.cone := e ▸ h
  let K p := (syzygy T.forget o p).1
  let Z p : (K p).Sub := (syzygy T.forget o p).2
  let d p : (K (p + 1)).Hom (K p) := present (Z p) (o p)
  have forget a : T.forget.KoszulExact x.form (x.from a) ↔ T.KoszulExact x.form (x.from a) := by
    have : ⇑(T.forget.koszul x.form (x.from a)) = T.koszul x.form (x.from a) := funext₂ fun m V => (T.forget.koszul_apply ..).trans (T.koszul_apply ..).symm
    simp only [KoszulExact, SetLike.le_def, LinearMap.mem_ker, LinearMap.mem_range, this]
  have dd p a m : d p a (d (p + 1) a m) = 0 := present_mem (Z := Z (p + 1)) m
  have base p {a b f z} (e : a = o p) (h : z ∈ Z p a) : (K p).act a b f z ∈ (d p).range b := by
    subst e
    by_cases k : f ∈ 𝒜.deg (b - o p)
    exacts [⟨_, present_single (Z := Z p) ⟨z, h⟩ ⟨f, Graded.cast k⟩⟩, (K p).act_of_notMem k z ▸ zero_mem _]
  have onto b : Surjective (d 0 b) := fun m => (AddSubmonoid.closure_le (S := ((d 0).range b).toAddSubmonoid)).2 (by rintro _ ⟨f, z, rfl⟩; exact base 0 (by simp [o]) trivial) (gen b m)
  have free p {a} (h : a - o p - x.unit ∈ x.cone) : (K (p + 1)).KoszulExact x.form (x.from a) := Axes.koszulExact_iff.2 fun _ z =>
    Axes.exists_finsupp z fun _ => Axes.koszulExact_iff.1 (Regular.twist (W' := {a}) reg (by rintro _ rfl; exact cone h (by abel)) a rfl) _
  have exact p : (∀ k : ℤ, -n + (p * (r + 1) : ℕ) ≤ k → k + r < n → (Z p).mod.Regular x {k • x.unit}) ∧
      ∀ k : ℤ, -n + (p * (r + 1) : ℕ) ≤ k → k ≤ n → ∀ b, b = k • x.unit → Z p b ≤ (d p).range b := by
    induction p with
    | zero => exact ⟨fun k _ _ => (Regular.congr (Z 0).incl fun _ _ _ => Submodule.topEquiv.bijective).2 fun _ e => (forget _).2 (e.symm ▸ whole k (abs_le.2 (by omega))), fun _ _ _ b _ m _ => onto b m⟩
    | succ p ih =>
      have reg (k : ℤ) (l : -n + (p * (r + 1) : ℕ) < k) (le : k + r < n) : (Z (p + 1)).mod.Regular x {k • x.unit} := by
        refine .left (φ := (Z _).incl) (ψ := (Z p).lift (d p) fun _ => present_mem) ?_ ?_ (ih.1 k l.le le) <;> rintro _ rfl
        · exact fun V => ⟨Subtype.val_injective, fun y => ⟨fun e => ⟨⟨y, congrArg Subtype.val e⟩, rfl⟩, fun ⟨z, e⟩ => e ▸ Subtype.ext z.2⟩, fun z =>
            (ih.2 (k + #V) (by omega) (by have := card_finset_fin_le V; omega) _ (by module) z.2).imp fun _ e => Subtype.ext e⟩
        · exact free p (Set.mem_of_eq_of_mem (by simp only [o]; module) (x.zsmul_mem_cone (m := k + n - 1 - (p * (r + 1) : ℕ)) (by omega)))
      refine ⟨fun k l => reg k (by rw [Nat.succ_mul] at l; omega), fun k l => ?_⟩
      induction k, l using Int.leInduction with
      | base => exact fun _ b e z h => (K _).act_one b z ▸ base _ e h
      | succ k l next =>
        intro le b e z h
        rw [Nat.succ_mul] at l
        have := reg (k - r) (by omega) (by omega)
        obtain ⟨y, e⟩ := exists_sum (b := k • x.unit) (this _ rfl) (by module) (by rw [e]; module) (⟨z, h⟩ : (Z _).mod b)
        exact Set.mem_of_eq_of_mem (congr(($e).1).symm.trans (Submodule.coe_sum ..)) (sum_mem fun j _ => Sub.mem _ _ _ (next (by omega) _ rfl (y j).2))
  have le {p} (l : p ≤ 2 * r + 3) := Nat.mul_le_mul_right (r + 1) l
  have free p (l : p ≤ 2 * r + 3) (q : ℕ) := free p (a := a + q • x.unit) <| Set.mem_of_eq_of_mem (by simp only [o]; module)
    (add_mem m.1 (x.zsmul_mem_cone (m := q + n - w - 1 - (p * (r + 1) : ℕ)) (by have := le l; omega)))
  refine (forget a).1 <| exact_of_chain (K := K) d dd onto fun p l => ⟨by have := free p (by omega) 0; rwa [zero_smul, add_zero] at this, fun V => QuaternionForms.Gauge.strict_eq_zero.1 (bot_unique ?_)⟩
  refine (x.complex_le (.strict ℤ) ⟨(K <| p + ·), fun q => d (p + q), fun _ => Hom.isOp _, fun _ => dd _⟩ pos (fun i li q lq j b e z k => ?_) fun i li q _ => ?_).trans (mul_zero _).le
  · suffices ∀ f ∈ AddSubmonoid.closure _, f ∈ 𝒜.deg (b - (x.from a V + q • x.unit)) ∧ (K (p + i + 1)).act _ b f z ∈ (d _).range b from (this _ (divide a m j)).2
    obtain rfl : _ + c • x.unit = b := e
    refine fun f => AddSubmonoid.closure_induction ?_ (by simp) fun _ _ _ _ h k => ⟨add_mem h.1 k.1, (K _).act_add h.1 k.1 z ▸ add_mem h.2 k.2⟩
    rintro _ ⟨t, u, g, v, rfl⟩
    have := le (p := p + i + 1) (by omega)
    have := card_finset_fin_le V
    rw [← (K _).act_act (b := (w + 1 + #V + q : ℤ) • x.unit) (Graded.cast u) (Graded.cast v)]
    exact ⟨Graded.mul_mem u v, Sub.mem _ _ _ ((exact _).2 _ (by omega) (by omega) _ rfl ((Z _).mem _ _ k))⟩
  · rw [add_assoc, ← add_smul]; exact ((Mod.koszulExact_iff _).1 (free (p + i) (by omega) _)).le

end Arakelov.Current
