import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.RelatorDerivativeStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.AffineGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Layers.DeepGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Lemmas.Part04

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U Finset
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
section
variable {R C V I J : Type} [CommRing R] [CommRing C] [Fintype I] [Fintype J] (ψ g : I → V → R) (ω : V → R) (δ : J → V →₀ ℤ)
def rm (u : V) : Matrix (Finset I) (Finset I) R := of fun S K => if K ⊆ S then ω u * (∏ i ∈ K, ψ i u) * ∏ i ∈ S \ K, g i u else 0
def dl (T : Finset I) (j : J) (K : Finset I) : R := (δ j).sum fun u n => n • rm ψ g ω u T K
def ph (s : I → R) (S : Finset I) (a : Finset I → R) : R := ∑ J ∈ S.powerset, (∏ j ∈ S \ J, s j) * a J
variable {ψ g ω δ}
omit [Fintype I] [Fintype J] in
theorem ringHom_map_dl (e : R →+* C) (T j K) : e (dl ψ g ω δ T j K) = dl (e ∘ ψ ·) (e ∘ g ·) (e ∘ ω) δ T j K := by simp [dl, rm, Finsupp.sum, apply_ite e]
omit [Fintype I] [Fintype J] in
theorem dl_eq_zero_of_not_subset {T K} (h : ¬ K ⊆ T) (j) : dl ψ g ω δ T j K = 0 := by simp [dl, rm, h]
theorem sum_mulVec_apply_eq_double_sum (w : J → Finset I → R) (T) : (∑ j, ((δ j).sum fun u n => n • rm ψ g ω u) *ᵥ w j) T = ∑ j, ∑ K, dl ψ g ω δ T j K * w j K := by
  simp [dl, mulVec, dotProduct, Finsupp.sum, Matrix.sum_apply, -zsmul_eq_mul]
theorem mulVec_apply_eq_sum_powerset (u a S) : (rm ψ g ω u *ᵥ a) S = ∑ K ∈ S.powerset, ω u * (∏ i ∈ K, ψ i u) * (∏ i ∈ S \ K, g i u) * a K := by
  rw [← Fintype.sum_ite_mem]; exact sum_congr rfl fun K _ => by simp [rm]
theorem ph_rm_mulVec {s s' : I → R} {u} {S : Finset I} (h : ∀ j ∈ S, s' j + g j u = ψ j u * s j) (a) : ph s' S (rm ψ g ω u *ᵥ a) = ω u * (∏ i ∈ S, ψ i u) * ph s S a := by
  simp only [ph, mulVec_apply_eq_sum_powerset, mul_sum]
  rw [sum_comm' (t' := S.powerset) (s' := fun K => Icc K S) (by simp only [mem_powerset, mem_Icc, le_eq_subset]; exact fun a b => ⟨fun o => ⟨⟨o.2, o.1⟩, o.2.trans o.1⟩, fun o => ⟨o.1.2, o.1.1⟩⟩)]
  refine sum_congr rfl fun K m => ?_
  have m := mem_powerset.1 m
  rw [← prod_sdiff m, show ω u * ((∏ i ∈ S \ K, ψ i u) * ∏ i ∈ K, ψ i u) * ((∏ j ∈ S \ K, s j) * a K) = ω u * (∏ i ∈ K, ψ i u) * a K * ∏ i ∈ S \ K, (g i u + s' i) by
    rw [prod_congr rfl fun j o => (add_comm _ _).trans (h j (mem_sdiff.1 o).1), prod_mul_distrib]; ring, prod_add, mul_sum]
  refine sum_nbij' (· \ K) (· ∪ K) (fun a o => mem_powerset.2 (sdiff_subset_sdiff (mem_Icc.1 o).2 Subset.rfl)) (fun a o => mem_Icc.2 ⟨subset_union_right, union_subset ((mem_powerset.1 o).trans sdiff_subset) m⟩)
    (fun a o => sdiff_union_of_subset (mem_Icc.1 o).1) (fun a o => union_sdiff_cancel_right (disjoint_of_subset_left (mem_powerset.1 o) sdiff_disjoint)) fun a o => ?_
  rw [show (S \ K) \ (a \ K) = S \ a by have := @(mem_Icc.1 o).1; ext i; simp only [mem_sdiff]; tauto]; ring
omit [Fintype I] in
theorem vertex_form_add (s : I → R) (S a b) : ph s S (a + b) = ph s S a + ph s S b := by simp [ph, mul_add, sum_add_distrib]
theorem exists_extension_of_finset_indexed_linear_system {d : Finset I → J → Finset I → R} (d0 : ∀ T K, ¬ K ⊆ T → ∀ j, d T j K = 0) {T} {v : J → R} (hv : ∑ j, d T j T * v j = 0)
    (h : ∀ K, T ⊂ K → ∃ (M : Finset I) (e : J → R), T ⊂ M ∧ ∑ j, d K j M * e j = 1 ∧ ∀ K' ≠ K, #K' ≤ #K → ∑ j, d K' j M * e j = 0) :
    ∃ w : J → Finset I → R, (w · T) = v ∧ (∀ j K, ¬ T ⊆ K → w j K = 0) ∧ ∀ K, ∑ j, ∑ M, d K j M * w j M = 0 := by
  choose! M e h1 h2 h3 using h
  suffices ∀ m, ∃ w : J → Finset I → R, (w · T) = v ∧ (∀ j K, ¬ T ⊆ K → w j K = 0) ∧ ∀ K, T ⊂ K → #K < m → ∑ j, ∑ M, d K j M * w j M = 0 by
    obtain ⟨w, a, b, c⟩ := this (Fintype.card I + 1)
    refine ⟨w, a, b, fun K => (em (T ⊂ K)).elim (c K · (Nat.lt_succ_of_le (card_le_univ K))) fun n => ?_⟩
    rw [sum_congr rfl fun j _ => sum_eq_single T (fun N _ o => (em (N ⊆ K)).elim (fun q => by rw [b j N fun r => n ((ssubset_of_ne_of_subset o.symm r).trans_subset q), mul_zero]) fun q => by rw [d0 _ _ q, zero_mul]) (by simp)]
    by_cases q : T ⊆ K
    · rw [← (eq_or_ssubset_of_subset q).resolve_right n, ← hv, ← a]
    · simp [d0 _ _ q]
  intro m
  induction m with
  | zero => exact ⟨fun j => Pi.single T (v j), by simp, fun j K n => Pi.single_eq_of_ne (by rintro rfl; exact n Subset.rfl) _, by simp⟩
  | succ m ih =>
    obtain ⟨w, a, b, c⟩ := ih
    have z : ∀ N, ¬ T ⊂ N → ∀ j, ∑ K with T ⊂ K ∧ #K = m, (if M K = N then (∑ j, ∑ M, d K j M * w j M) * e K j else 0) = 0 := fun N n j => sum_eq_zero fun K o => if_neg fun q : M K = N => n (q ▸ h1 K (mem_filter.1 o).2.1)
    refine ⟨fun j N => w j N - ∑ K with T ⊂ K ∧ #K = m, if M K = N then (∑ j, ∑ M, d K j M * w j M) * e K j else 0, by simpa only [z T (lt_irrefl T), sub_zero] using a, fun j K n => by simp only [b j K n, z K (mt (·.subset) n), sub_zero], fun K k l => ?_⟩
    generalize hD : (fun K => ∑ j, ∑ M, d K j M * w j M) = D
    have hD' := congrFun hD
    simp only [mul_sub, sum_sub_distrib, hD', mul_sum, mul_ite, mul_zero] at c ⊢
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true, mul_left_comm _ (D _), ← mul_sum]
    rw [sum_eq_single K (fun N o n => by rw [h3 N (mem_filter.1 o).2.1 K n.symm (by have := (mem_filter.1 o).2.2; omega), mul_zero]) fun n => by rw [c K k (by simp [k] at n; omega), zero_mul], h2 K k]; ring
theorem relation_map_eq_zero_and_proportional (ko : KoszulExactAtEnds) {h : ℕ} (h2 : 2 ≤ h) {η θ μ r : Fin h ⊕ Fin h → R} (q : IsRegularInEveryOrder (η - 1)) (u : ∀ j, η j * θ j = 1) (hμ : ∀ w, ∑ j, μ j * w j = SurfaceGroupOuterActions.mu (θ - 1) w) :
    (∑ j, r j * (θ j - 1) = 0 → ∀ e : R →+* C, (∀ j, e (η j) = 1) → ∀ j, e (r j) = 0) ∧ ((∀ j k, r j * μ k = r k * μ j) → ∃ c, ∀ j, r j = c * μ j) := by
  refine ⟨fun o e k j => ?_, fun o => ?_⟩
  · obtain ⟨M, -, hM⟩ := (ko _ _ _ q).1 (fun j => θ j * r j) (by rw [← neg_eq_zero, ← o, ← sum_neg_distrib]; exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply, Pi.one_apply]; linear_combination -r j * u j)
    rw [← one_mul (r j), ← u j, mul_assoc, map_mul, show θ j * r j = _ from congrFun hM j]; simp [mulVec, dotProduct, k]
  have m : ∀ j, ∃ ν ν', ν * ν' = 1 ∧ ν' * μ (Sum.swap j) = (η - 1) j := fun j => by
    have := hμ (Pi.single j.swap 1)
    cases j with
    | inl j => exact ⟨-θ (.inl j), -η (.inl j), by linear_combination u (.inl j), by simp [SurfaceGroupOuterActions.mu, Pi.single_apply] at this ⊢; rw [this]; linear_combination -u (.inl j)⟩
    | inr j => exact ⟨θ (.inr j), η (.inr j), by linear_combination u (.inr j), by simp [SurfaceGroupOuterActions.mu, Pi.single_apply] at this ⊢; rw [this]; linear_combination -u (.inr j)⟩
  choose ν ν' m1 m2 using m
  obtain ⟨c, e⟩ := ((ko _ _ _ q).2 (by simp; omega)).1 (fun j => ν' j * r j.swap) fun i j => by rw [← m2, ← m2]; linear_combination ν' i * ν' j * o j.swap i.swap
  refine ⟨c, Sum.swap_rightInverse.surjective.forall.2 fun j => ?_⟩
  have : ν' j * r j.swap = c * (η - 1) j := congrFun e j
  rw [← m2] at this
  linear_combination ν j * this - (r j.swap - c * μ j.swap) * m1 j
end
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [Fintype I] {ψ : I → Pt p V} {g : I → V → ℂ_[p]} {ω : Pt p V} {b : V → Finset I → ℂ_[p]}
theorem zv_iff_mem_zr_rm : IsTensorCocycle ψ g ω b ↔ b ∈ MatrixCocycles₃ (rm (ψ ·) g ω) := by rw [mem_matrixCocycles_iff]; simp only [IsTensorCocycle, funext_iff, Pi.add_apply, mulVec_apply_eq_sum_powerset, tv]
theorem rp_rm_of_cocycles (c : ∀ i, Continuous (ψ i)) (c' : Continuous ω) (z : ∀ i, g i ∈ ContinuousTwistedCocycles (ψ i)) : VirtuallySolubleAction.IsContinuousMatrixAction (rm (ψ ·) g ω) := by
  obtain ⟨ρ, h⟩ := exists_tensor_extension_matrix_hom ψ ω g fun i => (mem_Zc_iff_continuous_cocycle.1 (z i)).2
  have e : rm (ψ ·) g ω = ρ := funext fun y => Matrix.ext fun S K => by rw [h]; simp [rm]
  exact ⟨continuous_matrix fun S K => .if_const _ ((c'.mul (continuous_finsetProd _ fun i _ => c i)).mul (continuous_finsetProd _ fun i _ => (mem_Zc_iff_continuous_cocycle.1 (z i)).1)) continuous_const, Matrix.ext fun S K => by rw [e, ρ.map_one]; simp [one_apply], e ▸ ρ.map_mul⟩
theorem zv_update_zero_ite (h : IsTensorCocycle ψ g ω b) (i : I) : IsTensorCocycle ψ (Function.update g i 0) ω fun u K => if i ∈ K then 0 else b u K := ⟨continuous_pi fun K => .if_const _ continuous_const ((continuous_apply K).comp h.1), fun u v => funext fun K => by
  by_cases m : i ∈ K
  · simp only [Pi.add_apply, if_pos m, tv, zero_add]
    exact (sum_eq_zero fun M _ => by by_cases o : i ∈ M; exacts [by simp [o], by rw [prod_eq_zero (mem_sdiff.2 ⟨m, o⟩) (by simp)]; simp]).symm
  · simp only [Pi.add_apply, if_neg m, h.2, tv, add_right_inj]
    exact sum_congr rfl fun M o => by rw [if_neg (mt (mem_powerset.1 o ·) m), prod_congr rfl fun j q => congrFun (Function.update_of_ne (by rintro rfl; exact m (mem_sdiff.1 q).1) 0 g) u]⟩
theorem zv_update_zero_single (i : I) {c} (h : c ∈ ContinuousTwistedCocycles (ω * ∏ j ∈ univ.erase i, ψ j)) : IsTensorCocycle ψ (Function.update g i 0) ω fun u => Pi.single (univ.erase i) (c u) :=
  ⟨(continuous_single _).comp (mem_Zc_iff_continuous_cocycle.1 h).1, fun u v => funext fun K => by
    simp only [Pi.add_apply, tv, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_powerset, (mem_Zc_iff_continuous_cocycle.1 h).2]
    by_cases m : K = univ.erase i
    · simp [m]
    rw [if_neg m, if_neg m, zero_add]; split_ifs with o
    · rw [prod_eq_zero (i := i) (mem_sdiff.2 ⟨by_contra fun n => m (Subset.antisymm (fun j q => mem_erase.2 ⟨by rintro rfl; exact n q, mem_univ _⟩) o), by simp⟩) (by simp)]; simp
    · rfl⟩
theorem vertexForm_conj_commutator (h : IsTensorCocycle ψ g ω b) (z : ∀ i, g i ∈ ContinuousTwistedCocycles (ψ i)) {S : Finset I} {s s' : I → ℂ_[p]} {χ : Pt p V} (e : χ = ω * ∏ i ∈ S, ψ i) {k w a : V} (k1 : ∀ θ : Pt p V, θ k = 1) (gk : ∀ j, g j k = 0) (hs : ∀ j, s' j + g j w = ψ j w * s j)
    (ha : ∀ j, g j a = s' j * (ψ j a - 1)) : ph s' S (b (a * (w * k * w⁻¹) * a⁻¹ * (w * k * w⁻¹)⁻¹)) = (χ a - 1) * χ w * ph s S (b k) := by
  have co : ∀ {s s' : I → ℂ_[p]} u v, (∀ j, s' j + g j u = ψ j u * s j) → ph s' S (b (u * v)) = ph s' S (b u) + χ u * ph s S (b v) := fun u v o => by
    rw [(mem_matrixCocycles_iff.1 (zv_iff_mem_zr_rm.1 h)).2, vertex_form_add, ph_rm_mulVec fun j _ => o j, e]; simp
  have cj : ∀ {k : V} w, (∀ θ : Pt p V, θ k = 1) → (∀ j, g j k = 0) → (∀ θ : Pt p V, θ (w * k * w⁻¹) = 1) ∧ ∀ j, g j (w * k * w⁻¹) = 0 := fun {k} w k1 gk => by
    have t : ∀ θ : Pt p V, θ (w * k * w⁻¹) = 1 := fun θ => by rw [map_mul, map_mul, k1, mul_one, ← map_mul, mul_inv_cancel, map_one]
    refine ⟨t, fun j => ?_⟩
    have := (mem_Zc_iff_continuous_cocycle.1 (z j)).2 (w * k * w⁻¹) w
    rw [inv_mul_cancel_right, (mem_Zc_iff_continuous_cocycle.1 (z j)).2, gk, t] at this; linear_combination -this
  have c2 : ∀ {s s' : I → ℂ_[p]} {k : V} w, (∀ θ : Pt p V, θ k = 1) → (∀ j, g j k = 0) → (∀ j, s' j + g j w = ψ j w * s j) → ph s' S (b (w * k * w⁻¹)) = χ w * ph s S (b k) := fun {s s' k} w k1 gk hs => by
    have := co (s := s') (s' := s') (w * k * w⁻¹) w fun j => by simp only [cj w k1 gk]; simp
    rw [inv_mul_cancel_right, co _ _ hs, (cj w k1 gk).1] at this; linear_combination -this
  obtain ⟨t1, t2⟩ := cj w k1 gk
  rw [mul_assoc (χ a - 1), ← c2 w k1 gk hs]
  generalize w * k * w⁻¹ = k at t1 t2
  have t3 : ∀ θ : Pt p V, θ (a * k * a⁻¹ * k⁻¹) = 1 := fun θ => lb_c1 θ a k
  have := co (s := s') (s' := s') (a * k * a⁻¹ * k⁻¹) k fun j => by
    have := (mem_Zc_iff_continuous_cocycle.1 (z j)).2 (a * k * a⁻¹ * k⁻¹) k
    rw [inv_mul_cancel_right, (cj a t1 t2).2, t2] at this; rw [t3]; linear_combination -this
  rw [inv_mul_cancel_right, c2 (s := s') a t1 t2 fun j => by rw [ha]; ring, t3] at this; linear_combination -this
end ProPGrothendieck.SO.X
