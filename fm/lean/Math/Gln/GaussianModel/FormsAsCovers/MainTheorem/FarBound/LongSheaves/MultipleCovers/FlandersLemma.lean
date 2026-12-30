import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Flanders.CompleteSpaces
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section

namespace FormsAsCovers.Summit.Far.Double

open Finset Filter Topology
open scoped ENNReal NNReal

variable {Λ M N : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (G : QuaternionForms.Gauge Λ) {D : Type*}

def Descends (X : Submodule Λ M) : Prop := ∀ ⦃K : ℕ → Submodule Λ M⦄, Antitone K → (∀ n, G.Closed (K n)) → G X (⨅ n, K n) ≤ ⨆ n, G X (K n)

theorem le_of_forall_nat {x S : ℝ≥0∞} (h : ∀ k : ℕ, k * x ≤ (k + 1) * S) : x ≤ S := by
  induction S using ENNReal.recTopCoe with | top => exact le_top | coe S => ?_
  lift x to ℝ≥0 using ne_top_of_le_ne_top (b := (1 + 1) * S) (by finiteness) (by simpa using h 1)
  by_contra! l
  obtain ⟨k, big⟩ := exists_nat_gt ((S : ℝ) / (x - S))
  have : (k : ℝ) * x ≤ (k + 1) * S := mod_cast h k
  linarith [(div_lt_iff₀ (sub_pos.2 (show (S : ℝ) < x from mod_cast l))).1 big]

variable [Algebra ℚ Λ]

theorem pencil_le (u v : M →ₗ[Λ] N) (X : Submodule Λ M) (Y) (k : ℕ) : k * G (X.map u) Y ≤ ∑ n : Fin (k + 1), G (X.map (n.1 • u + v)) Y := by
  let : Module ℚ N := .compHom N (algebraMap ℚ Λ)
  have : IsScalarTower ℚ Λ N := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨W, inv⟩ : ∃ W, W * Matrix.vandermonde (fun n : Fin (k + 1) => (n.1 : ℚ)) = 1 :=
    ⟨_, Matrix.nonsing_inv_mul _ (Matrix.det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp Fin.val_injective)).isUnit⟩
  have dual {j} (a : j ≤ k) : ∃ l : (Fin (k + 1) → N) →ₗ[Λ] N, ∀ i ≤ k, ∀ w, l (fun n => n.1 ^ i • w) = if j = i then w else 0 :=
    ⟨∑ n, W ⟨j, by omega⟩ n • .proj n, fun i b w => by
      have := congrArg (· • w) (congrFun₂ inv ⟨j, by omega⟩ ⟨i, by omega⟩)
      rw [Matrix.one_apply, if_congr Fin.mk_eq_mk rfl rfl] at this
      simpa [Matrix.mul_apply, sum_smul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ] using this⟩
  let p (i : ℕ) : M →ₗ[Λ] Fin (k + 1) → N := .pi fun n => n.1 ^ i • (n.1 • u + v)
  have eq i x : p i x = (fun n : Fin (k + 1) => n.1 ^ (i + 1) • u x) + fun n => n.1 ^ i • v x := by ext n; simp [p, pow_succ, mul_smul]
  have key j (a : j ≤ k) : j * G (X.map u) Y ≤ G ((range j).sup fun i => X.map (p i)) (.pi .univ fun _ => Y) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨l, e⟩ := dual a
      rw [range_add_one, sup_insert, sup_comm, G.sup_left, Nat.cast_succ, add_one_mul]
      refine add_le_add (ih (by omega)) (le_trans ?_ (G.anti_right (Y := Y.comap l) (sup_le (Finset.sup_le fun i m => ?_) fun w m => ?_)))
      · rw [← G.map_left, ← Submodule.map_comp, show l ∘ₗ p j = u by ext x; simp [eq, e _ a, e j (by omega)]]
      · rintro _ ⟨x, -, rfl⟩
        have := mem_range.1 m
        simp [eq, e i (by omega), e (i + 1) (by omega), this.ne', show j + 1 ≠ i by omega]
      have sum : w = ∑ i : Fin (k + 1), fun n : Fin (k + 1) => n.1 ^ i.1 • ∑ t, W i t • w t := funext fun n => by
        have := congr(∑ t, $(mul_eq_one_comm.1 inv) n t • w t)
        simp only [Matrix.mul_apply, sum_smul] at this
        rw [sum_comm] at this
        simpa [Matrix.one_apply, smul_sum, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ] using this.symm
      rw [Submodule.mem_comap, sum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [e _ i.is_le]; split
      exacts [sum_mem fun t _ => Y.smul_of_tower_mem _ (m t trivial), zero_mem _]
  refine (key k le_rfl).trans ((G.mono_left (Finset.sup_le fun i _ => ?_)).trans_eq (G.pi ..))
  rintro _ ⟨x, m, rfl⟩ n -
  exact nsmul_mem (Submodule.mem_map_of_mem m) _

theorem le_sum_gauge_map_smul_add_for_leak (u v : M →ₗ[Λ] N) (X : Submodule Λ M) (Y : Submodule Λ N) (k : ℕ) :
    k * (G (X.map u) Y + G ((X ⊓ Y.comap u).map v) (X.map u ⊔ Y)) ≤ ∑ n : Fin (k + 1), G (X.map (n.1 • u + v)) Y := by
  rw [← G.sup_left, sup_comm, G.sup_left, mul_add]
  grw [pencil_le G u v, show (k : ℝ≥0∞) * G ((X ⊓ Y.comap u).map v) Y ≤ ∑ _ : Fin (k + 1), G ((X ⊓ Y.comap u).map v) Y by simp [add_mul], ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [← G.sup_left, ← G.sup_self (X.map _)]
  refine G.mono_left (sup_le ?_ le_sup_left)
  rintro _ ⟨x, m, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, m.1, rfl⟩, _, neg_mem (nsmul_mem (show u x ∈ Y from m.2) n.1), by simp⟩

theorem exists_general (𝒞 : AddSubmonoid (M →ₗ[Λ] N)) {X : D → Submodule Λ M} (Y : D → Submodule Λ N) {s : Finset D} (fin : ∀ a ∈ s, G (X a) ⊥ ≠ ∞) {τ : ℝ≥0∞}
    (pos : τ ≠ 0) : ∃ c ∈ 𝒞, ∀ c' ∈ 𝒞, ∀ a ∈ s, G ((X a ⊓ (Y a).comap c).map c') ((X a).map c ⊔ Y a) ≤ τ := by
  obtain ⟨Φ, eq⟩ : ∃ Φ : 𝒞 → ℝ≥0∞, ∀ c, Φ c = ∑ a ∈ s, G ((X a).map c.1) (Y a) := ⟨_, fun _ => rfl⟩
  have top : ⨆ c, Φ c ≠ ∞ := ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fin) (iSup_le fun c => by
    rw [eq]; exact sum_le_sum fun a _ => by rw [G.map_left]; exact G.anti_right bot_le)
  obtain ⟨c, near⟩ : ∃ c, ⨆ c, Φ c < Φ c + τ := lt_iSup_iff.1 ((ENNReal.lt_add_right top pos).trans_eq (ENNReal.iSup_add Φ))
  refine ⟨c, c.2, fun c' m a o => ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top top (le_iSup Φ c)) (le_trans (le_of_forall_nat fun k => ?_) near.le)⟩
  have one := single_le_sum (f := fun a => G ((X a ⊓ (Y a).comap c.1).map c') ((X a).map c.1 ⊔ Y a)) (fun _ _ => bot_le) o
  have two := sum_le_sum (s := s) fun a _ => le_sum_gauge_map_smul_add_for_leak G c.1 c' (X a) (Y a) k
  have three := sum_le_sum (s := univ) fun (n : Fin (k + 1)) _ => (eq ⟨n.1 • c.1 + c', add_mem (nsmul_mem c.2 _) m⟩).ge.trans (le_iSup Φ _)
  rw [← mul_sum, sum_add_distrib, ← eq, sum_comm] at two
  exact (mul_le_mul_right (add_le_add le_rfl one) _).trans (two.trans (three.trans_eq (by simp)))

theorem exists_trimmed (𝒞 : AddSubmonoid (Module.End Λ N)) {X : D → Submodule Λ N} (Y : D → Submodule Λ N) {s : Finset D}
    (fin : ∀ a ∈ s, G (X a) ⊥ ≠ ∞) (whole : ∀ a ∈ s, Descends G (X a)) {ε : ℝ≥0∞} (pos : ε ≠ 0) : ∃ c ∈ 𝒞, ∃ X' ≤ X,
      (∀ a ∈ s, G (X a) (X' a) ≤ G ((X a).map c) (Y a) + ε ∧ G (⨆ c' ∈ 𝒞, (X' a).map c') ((X a).map c ⊔ Y a) ≤ ε) ∧
      (∀ a, ∀ v ∈ X a, (∀ c' ∈ 𝒞, c' v ∈ Y a) → v ∈ X' a) ∧
      ∀ ⦃f : Module.End Λ N⦄ ⦃a b⦄, (∀ c' ∈ 𝒞, Commute c' f) → X a ≤ (X b).comap f → Y a ≤ (Y b).comap f → X' a ≤ (X' b).comap f := by
  obtain ⟨τ, τp, sum⟩ := ENNReal.exists_pos_sum_of_countable' pos ℕ
  obtain ⟨K, Z, c, mem, K0, Z0, Ks, Zs, gen⟩ : ∃ (K Z : ℕ → D → Submodule Λ N) (c : ℕ → Module.End Λ N), (∀ n, c n ∈ 𝒞) ∧ K 0 = ⊤ ∧ Z 0 = Y ∧
      (∀ n a, K (n + 1) a = K n a ⊓ (G.closure (Z n a)).comap (c n)) ∧ (∀ n a, Z (n + 1) a = (X a ⊓ K n a).map (c n) ⊔ G.closure (Z n a)) ∧
      ∀ n, ∀ c' ∈ 𝒞, ∀ a ∈ s, G ((X a ⊓ K n a ⊓ (G.closure (Z n a)).comap (c n)).map c') (Z (n + 1) a) ≤ τ n := by
    choose c mem gen using fun n (p : (D → Submodule Λ N) × (D → Submodule Λ N)) => exists_general G 𝒞 (X := X ⊓ p.1) (G.closure <| p.2 ·)
      (fun a m => ne_top_of_le_ne_top (fin a m) (G.mono_left inf_le_left)) (τp n).ne'
    let S : ℕ → (D → Submodule Λ N) × (D → Submodule Λ N) := Nat.rec (⊤, Y) fun n p =>
      (fun a => p.1 a ⊓ (G.closure (p.2 a)).comap (c n p), fun a => (X a ⊓ p.1 a).map (c n p) ⊔ G.closure (p.2 a))
    exact ⟨(S · |>.1), (S · |>.2), fun n => c n (S n), fun _ => mem .., rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun n => gen n (S n)⟩
  simp only [inf_assoc, ← Ks] at gen
  have up n a : G.closure (Z n a) ≤ Z (n + 1) a := Zs n a ▸ le_sup_right
  have mono a : Monotone (Z · a) := monotone_nat_of_le_succ fun n => (G.le_closure _).trans (up n a)
  refine ⟨c 0, mem 0, fun a => X a ⊓ ⨅ n, K n a, fun _ => inf_le_left, fun a o => ?_, fun a v m h => ⟨m, (Submodule.mem_iInf _).2 fun n => ?_⟩,
    fun f a b comm x y v m => ⟨x m.1, (Submodule.mem_iInf _).2 fun n => ?_⟩⟩
  · have anti : Antitone (K · a) := antitone_nat_of_succ_le fun n => (Ks n a).trans_le inf_le_left
    have one n : G (X a) (K (n + 1) a) = G (X a) (K n a) + G ((X a ⊓ K n a).map (c n)) (Z n a) := by rw [Ks, G.inf_right, ← G.map_left, G.closure_right]
    have key n : G (X a) (K (n + 1) a) ≤ G ((X a).map (c 0)) (Y a) + ∑ i ∈ range n, τ i ∧ G (Z (n + 1) a) ((X a).map (c 0) ⊔ Y a) ≤ ∑ i ∈ range n, τ i := by
      induction n with
      | zero => exact ⟨by simp [one, K0, Z0], Zs 0 a ▸ (G.sup_sup ..).trans (by simp [K0, Z0])⟩
      | succ n ih =>
        rw [one, sum_range_succ, ← add_assoc]
        refine ⟨add_le_add ih.1 (gen n _ (mem _) a o), (G.triangle _ (Z (n + 1) a) _).trans ((add_comm ..).trans_le (add_le_add ih.2 ?_))⟩
        rw [Zs (n + 1)]; exact (G.sup_le_add ..).trans (by simpa using gen n _ (mem _) a o)
    have part n : ∑ i ∈ range n, τ i ≤ ε := (ENNReal.sum_le_tsum _).trans sum.le
    have null : G (⨆ c' ∈ 𝒞, (X a ⊓ ⨅ n, K n a).map c') (⨆ n, Z n a) = 0 := G.iSup_eq_zero.2 fun c' => G.iSup_eq_zero.2 fun m => nonpos_iff_eq_zero.1 <|
      ge_of_tendsto' (ENNReal.tendsto_atTop_zero_of_tsum_ne_top sum.ne_top) fun n =>
        (G.mono (Submodule.map_mono (inf_le_inf_left _ (iInf_le _ (n + 1)))) (le_iSup (Z · a) (n + 1))).trans (gen n c' m a o)
    constructor
    · refine (G.self_inf ..).trans_le ((whole a o anti fun n => ?_).trans (iSup_le fun n => (G.anti_right (anti n.le_succ)).trans ((key n).1.trans (add_le_add le_rfl (part n)))))
      induction n with
      | zero => simp [K0]
      | succ n ih => simpa only [Ks] using ih.inf ((G.closed_closure _).comap _)
    refine (G.triangle _ (⨆ n, Z n a) _).trans ?_
    rw [null, zero_add, G.iSup_left (mono a).directed_le]
    exact iSup_le fun n => (G.mono_left (mono a n.le_succ)).trans ((key n).2.trans (part n))
  · induction n with
    | zero => simp [K0]
    | succ n ih => exact Ks n a ▸ ⟨ih, G.le_closure _ (mono a n.zero_le (by simpa only [Z0] using h _ (mem n)))⟩
  suffices K n a ≤ (K n b).comap f ∧ Z n a ≤ (Z n b).comap f from this.1 ((Submodule.mem_iInf _).1 m.2 n)
  induction n with
  | zero => simpa [K0, Z0]
  | succ n ih =>
    have cl := (G.closure_mono ih.2).trans_eq (G.closure_comap ..)
    have e w : c n (f w) = f (c n w) := congr($(comm _ (mem n) |>.eq) w)
    simp only [Ks, Zs]
    exact ⟨fun w k => ⟨ih.1 k.1, show c n (f w) ∈ G.closure _ from e w ▸ cl k.2⟩,
      sup_le (Submodule.map_le_iff_le_comap.2 fun w k => Submodule.mem_sup_left ⟨f w, ⟨x k.1, ih.1 k.2⟩, e w⟩) fun _ k => Submodule.mem_sup_right (cl k)⟩

omit [Algebra ℚ Λ] in
theorem descends [RamanujanBound.BigLength Λ] (X : Submodule Λ M) : Descends (Grand.ParametrisedFamilies.gauge Λ) X := fun K anti _ => by
  simpa only [← Submodule.comap_iInf, QuaternionForms.Gauge.top_comap_subtype] using Wild.gauge_iInf (N := fun n => (K n).comap X.subtype) fun _ _ l => Submodule.comap_mono (anti l)

end FormsAsCovers.Summit.Far.Double
