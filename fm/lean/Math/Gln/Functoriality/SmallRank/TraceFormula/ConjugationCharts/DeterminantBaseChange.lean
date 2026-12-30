import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.NormedAlgebra
import Mathlib
section
open scoped TensorProduct
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
section good
variable {k B : Type} [Field k] [AddCommGroup B] [Module k B] [FiniteDimensional k B]
def Good (P a : Module.End k B) : Prop := P * P = P ∧ P * a = 0 ∧ a * P = 0 ∧ Function.Injective (P + a)
theorem Good.fix {P a : Module.End k B} (h : Good P a) (x) (hx : a x = 0) : P x = x := by
  have : (P + a) (x - P x) = 0 := by
    have e1 := congrArg (fun f => f x) h.1
    have e2 := congrArg (fun f => f x) h.2.2.1
    simp only [Module.End.mul_apply, LinearMap.zero_apply] at e1 e2
    simp [hx, e1, e2]
  exact (sub_eq_zero.1 (h.2.2.2 (this.trans (map_zero _).symm))).symm
theorem Good.uniq {P P' a : Module.End k B} (h : Good P a) (h' : Good P' a) : P = P' := by
  have sP : Function.Surjective (P' + a) := LinearMap.injective_iff_surjective.1 h'.2.2.2
  ext x
  obtain ⟨z, rfl⟩ := sP x
  have e1 := congrArg (fun f => f z) h'.1
  have e2 := congrArg (fun f => f z) h'.2.1
  have e3 := congrArg (fun f => f z) h.2.1
  have e4 := congrArg (fun f => f z) h'.2.2.1
  simp only [Module.End.mul_apply, LinearMap.zero_apply] at e1 e2 e3 e4
  simp only [LinearMap.add_apply, map_add, e1, e2, e3, add_zero]
  exact h.fix _ e4
theorem Good.conj {B' : Type} [AddCommGroup B'] [Module k B'] {P a : Module.End k B} (h : Good P a) (e : B ≃ₗ[k] B') :
    Good (e.conj P) (e.conj a) := by
  have c (f g : Module.End k B) : e.conj (f * g) = e.conj f * e.conj g := by
    ext x; simp [LinearEquiv.conj_apply]
  refine ⟨by rw [← c, h.1], by rw [← c, h.2.1, map_zero], by rw [← c, h.2.2.1, map_zero], ?_⟩
  rw [← map_add, LinearEquiv.conj_apply]
  exact e.injective.comp (h.2.2.2.comp e.symm.injective)
theorem det_conj' {B' : Type} [AddCommGroup B'] [Module k B'] [FiniteDimensional k B'] (f : Module.End k B)
    (e : B ≃ₗ[k] B') : LinearMap.det (e.conj f) = LinearMap.det f := by
  rw [LinearEquiv.conj_apply]; exact LinearMap.det_conj f e
theorem Good.bc (k' : Type) [Field k'] [Algebra k k'] {P a : Module.End k B} (h : Good P a) :
    Good (P.baseChange k') (a.baseChange k') := by
  have c (f g : Module.End k B) : (f * g).baseChange k' = f.baseChange k' * g.baseChange k' :=
    LinearMap.baseChange_comp _ _
  refine ⟨by rw [← c, h.1], by rw [← c, h.2.1, LinearMap.baseChange_zero], by rw [← c, h.2.2.1, LinearMap.baseChange_zero], ?_⟩
  have u : IsUnit (P + a) := (Module.End.isUnit_iff _).2 ⟨h.2.2.2, LinearMap.injective_iff_surjective.1 h.2.2.2⟩
  rw [← LinearMap.baseChange_add]
  have u' : IsUnit ((P + a).baseChange k') := by
    rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.det_baseChange]
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 u).map _
  exact ((Module.End.isUnit_iff _).1 u').1
end good
section ad
variable {k k' A : Type} [Field k] [Field k'] [Algebra k k'] [Ring A] [Algebra k A]
theorem ad_baseChange (g : A) : (ad k g).baseChange k' = ad k' ((1 : k') ⊗ₜ[k] g) := by
  refine TensorProduct.AlgebraTensorModule.ext fun x y => ?_
  simp [ad, LinearMap.baseChange_tmul, mul_sub, sub_mul, TensorProduct.tmul_sub]
theorem ad_conj {A' : Type} [Ring A'] [Algebra k A'] (e : A ≃ₐ[k] A') (g : A) :
    e.toLinearEquiv.conj (ad k g) = ad k (e g) := by
  ext x; simp [LinearEquiv.conj_apply, ad]
end ad
end SimpleTraceFormula.ConjugationCharts
end
end
section
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace SimpleTraceFormula.SupercuspidalOrbitalVanishing
variable {K : Type} [Field K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} {w : Fin n → K}
def cm (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) : Matrix (Fin n) (Fin n) K := of fun a i => (A ^ (i : ℕ) *ᵥ w) a
theorem cm_mulVec {p : K[X]} (h : p.natDegree < n) : cm A w *ᵥ (fun i => p.coeff i) = aeval A p *ᵥ w := by
  rw [aeval_eq_sum_range' h, Finset.sum_range, Matrix.sum_mulVec]
  ext a
  simp [cm, mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum, mul_comm, mul_assoc]
theorem ex_poly (hn : 0 < n) (a : Fin n → K) : ∃ p : K[X], p.natDegree < n ∧ a = fun i : Fin n => p.coeff i :=
  ⟨ofFn n a, ofFn_natDegree_lt hn a, funext fun i => (ofFn_coeff_eq_val_of_lt a i.2).symm⟩
theorem det_cm (hn : 0 < n) : (cm A w).det ≠ 0 ↔ ∀ p : K[X], p.natDegree < n → aeval A p *ᵥ w = 0 → p = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h p hp e
    by_contra h0
    refine h ⟨fun i => p.coeff i, fun e' => h0 ?_, by rw [cm_mulVec hp, e]⟩
    exact leadingCoeff_eq_zero.1 (congrFun e' ⟨_, hp⟩)
  · rintro h ⟨a, h0, e⟩
    obtain ⟨p, hp, rfl⟩ := ex_poly hn a
    rw [cm_mulVec hp] at e
    exact h0 (by rw [h p hp e]; ext; simp)
theorem mul_cm {x : Matrix (Fin n) (Fin n) K} (h : x * B = A * x) : x * cm B w = cm A (x *ᵥ w) := by
  have : ∀ i : ℕ, x * B ^ i = A ^ i * x := fun i => (SemiconjBy.pow_right h i).eq
  ext a i
  have e : x *ᵥ (B ^ (i : ℕ) *ᵥ w) = A ^ (i : ℕ) *ᵥ (x *ᵥ w) := by rw [mulVec_mulVec, mulVec_mulVec, this]
  exact congrFun e a
theorem ex_aeval (hn : 0 < n) (h : (cm A w).det ≠ 0) (u : Fin n → K) : ∃ p : K[X], u = aeval A p *ᵥ w := by
  obtain ⟨a, rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit h))) u
  obtain ⟨p, hp, rfl⟩ := ex_poly hn a
  exact ⟨p, cm_mulVec hp⟩
theorem comm_aeval (p : K[X]) : aeval A p * A = A * aeval A p := by
  simpa using congrArg (aeval A) (mul_comm p X)
theorem intertwiner_eq_aeval_mul_cyclicBasis (hn : 0 < n) (h : (cm A w).det ≠ 0) {x : Matrix (Fin n) (Fin n) K} (hx : x * B = A * x) (u) :
    ∃ p : K[X], x * cm B u = aeval A p * cm A w := by
  obtain ⟨p, hp⟩ := ex_aeval hn h (x *ᵥ u)
  exact ⟨p, by rw [mul_cm hx, mul_cm (comm_aeval p), hp]⟩
theorem mul_cm_comp (hn : 0 < n) : A * cm A w = cm A w * of fun j i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ A.charpoly).coeff j := by
  ext a i
  have h : (X ^ ((i : ℕ) + 1) %ₘ A.charpoly).natDegree < n := by
    have := natDegree_modByMonic_lt (X ^ ((i : ℕ) + 1)) A.charpoly_monic (by
      intro e; have := A.charpoly_natDegree_eq_dim; simp [e] at this; omega)
    simpa using this
  have := congrFun (cm_mulVec (A := A) (w := w) h) a
  rw [aeval_modByMonic_eq_self_of_root A.aeval_self_charpoly] at this
  refine Eq.trans ?_ this.symm
  rw [map_pow, aeval_X, pow_succ', ← mulVec_mulVec]; rfl
theorem minpoly_deg (h : A.charpoly.Separable) : (minpoly K A).natDegree = n := by
  have hi : IsIntegral K A := Algebra.IsIntegral.isIntegral A
  refine le_antisymm (by simpa using natDegree_le_of_dvd (minpoly_dvd_charpoly A) A.charpoly_monic.ne_zero) ?_
  let L := AlgebraicClosure K
  let f := algebraMap K L
  have hs : (A.charpoly.map f).Separable := h.map
  have hm : (minpoly K A).map f ≠ 0 := map_ne_zero (minpoly.ne_zero hi)
  have h1 : (A.charpoly.map f).roots ≤ ((minpoly K A).map f).roots := by
    rw [Multiset.le_iff_subset (nodup_roots hs)]
    intro α hα
    have h2 : α ∈ spectrum L (A.map f) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]; exact (mem_roots'.1 hα).2
    have h3 := spectrum.subset_polynomial_aeval _ ((minpoly K A).map f) ⟨α, h2, rfl⟩
    have h4 : aeval (A.map f) ((minpoly K A).map f) = 0 := by
      rw [aeval_map_algebraMap]
      have := aeval_algHom_apply ((Algebra.ofId K L).mapMatrix (m := Fin n)) A (minpoly K A)
      rw [minpoly.aeval, map_zero] at this; exact this
    rw [h4] at h3
    refine (mem_roots hm).2 (by_contra fun e => ?_)
    exact spectrum.mem_iff.1 h3 (by rw [sub_zero]; exact (Ne.isUnit e).map _)
  have h5 := (Multiset.card_le_card h1).trans (card_roots' _)
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots] at h5
  simpa using h5
theorem ex_cyc (hn : 0 < n) (h : A.charpoly.Separable) : ∃ w, (cm A w).det ≠ 0 := by
  obtain ⟨x, hx⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator K[X] (M := Module.AEval' (toLin' A))
  refine ⟨(Module.AEval'.of (toLin' A)).symm x, (det_cm hn).2 fun p hp e => by_contra fun h0 => ?_⟩
  have e0 : ∀ u, p • (Module.AEval'.of (toLin' A) u) = Module.AEval'.of (toLin' A) (aeval A p *ᵥ u) := fun u => by
    rw [← Module.AEval.of_aeval_smul]
    congr 1
    have := aeval_algHom_apply (toLinAlgEquiv' (R := K) (n := Fin n)) A p
    show aeval (toLinAlgEquiv' A) p u = _
    rw [this]; rfl
  have h1 : p ∈ Module.annihilator K[X] (Module.AEval' (toLin' A)) := by
    rw [← hx, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← (Module.AEval'.of (toLin' A)).apply_symm_apply x,
      e0, e, map_zero]
  have h2 : aeval A p = 0 := by
    refine Matrix.ext_iff_mulVec.2 fun u => ?_
    have := Module.mem_annihilator.1 h1 (Module.AEval'.of (toLin' A) u)
    rw [e0] at this; simpa using this
  have := natDegree_le_of_dvd (minpoly.dvd K A h2) h0
  rw [minpoly_deg h] at this; omega
theorem irr_iff (hn : 0 < n) : Irreducible A.charpoly ↔ ∀ w ≠ 0, (cm A w).det ≠ 0 := by
  have hd : A.charpoly.natDegree = n := by simp
  constructor
  · intro h w hw
    refine (det_cm hn).2 fun p hp e => by_contra fun h0 => hw ?_
    obtain ⟨a, b, hab⟩ := (h.coprime_iff_not_dvd (n := p)).2 fun d => by
      have := natDegree_le_of_dvd d h0; omega
    have := congrArg (fun q => aeval A q *ᵥ w) hab
    simpa [A.aeval_self_charpoly, ← mulVec_mulVec, e] using this.symm
  · intro h
    refine ⟨fun u => by have := natDegree_eq_zero_of_isUnit u; omega, fun a b e => ?_⟩
    by_contra hc
    have h0 := A.charpoly_monic.ne_zero
    rw [e] at h0
    have ha := left_ne_zero_of_mul h0
    have hb := right_ne_zero_of_mul h0
    have h1 := natDegree_mul ha hb
    rw [← e, hd] at h1
    have h2 := natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha fun u => hc (.inl u))
    have h3 := natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit hb fun u => hc (.inr u))
    have h4 : (fun _ => 1 : Fin n → K) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0, hn⟩)
    refine ha ((det_cm hn).1 (h _ fun e' => hb ((det_cm hn).1 (h _ h4) b (by omega) e')) a (by omega) ?_)
    rw [mulVec_mulVec, ← map_mul, ← e, A.aeval_self_charpoly, zero_mulVec]
theorem irr_inv (hn : 0 < n) (hAB : A * B = 1) (h : Irreducible A.charpoly) : Irreducible B.charpoly := by
  refine (irr_iff hn).2 fun w hw => ?_
  have h0 : ∀ m : ℕ, A ^ m * B ^ m = 1 := fun m => by
    rw [← (show Commute A B from hAB.trans (mul_eq_one_comm.1 hAB).symm).mul_pow, hAB, one_pow]
  have h1 := (irr_iff hn).1 h (B ^ (n - 1) *ᵥ w) fun e => hw (by
    rw [← one_mulVec w, ← h0 (n - 1), ← mulVec_mulVec, e, mulVec_zero])
  have : cm A (B ^ (n - 1) *ᵥ w) = (cm B w).submatrix id Fin.revPerm := by
    ext a i
    have : n - 1 = i + (Fin.rev i : ℕ) := by have := i.2; rw [Fin.val_rev]; omega
    simp only [cm, of_apply, submatrix_apply, id, Fin.revPerm_apply]
    rw [mulVec_mulVec, this, pow_add, ← mul_assoc, h0, one_mul]
  rw [this, det_permute'] at h1
  exact right_ne_zero_of_mul h1
end SimpleTraceFormula.SupercuspidalOrbitalVanishing
end
end
section
open Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.EllipticCentraliserCocompact
open SimpleTraceFormula.SupercuspidalOrbitalVanishing (cm)
variable {A : Type} [CommRing A] {n : ℕ}
def cA (M : Matrix (Fin n) (Fin n) A) (w : Fin n → A) : Matrix (Fin n) (Fin n) A := of fun a i => (M ^ (i : ℕ) *ᵥ w) a
theorem mul_cyclicMatrix_of_commute {M x : Matrix (Fin n) (Fin n) A} (h : x * M = M * x) (w) : x * cA M w = cA M (x *ᵥ w) := by
  have : ∀ i : ℕ, x * M ^ i = M ^ i * x := fun i => (SemiconjBy.pow_right h i).eq
  ext a i
  have e : x *ᵥ (M ^ (i : ℕ) *ᵥ w) = M ^ (i : ℕ) *ᵥ (x *ᵥ w) := by rw [mulVec_mulVec, mulVec_mulVec, this]
  exact congrFun e a
theorem cyclicMatrix_continuous [TopologicalSpace A] [IsTopologicalRing A] (M : Matrix (Fin n) (Fin n) A) :
    Continuous (cA M) :=
  continuous_matrix fun a _ => (continuous_apply a).comp (continuous_const.matrix_mulVec continuous_id)
variable {F : Type} [Field F] (φ : F →+* A)
theorem map_cm_eq_cA (γ : Matrix (Fin n) (Fin n) F) (ξ : Fin n → F) : (cm γ ξ).map φ = cA (γ.map φ) (φ ∘ ξ) := by
  ext a i
  simp only [cm, cA, map_apply, of_apply]
  rw [RingHom.map_mulVec, ← Matrix.map_pow]
theorem poly {γ : Matrix (Fin n) (Fin n) F} {w : Fin n → F} (hw : (cm γ w).det ≠ 0) {s : Matrix (Fin n) (Fin n) A}
    (hs : s * γ.map φ = γ.map φ * s) : ∃ c : Fin n → A, s = ∑ i, c i • (γ.map φ) ^ (i : ℕ) := by
  set G := γ.map φ
  set P := cA G (φ ∘ w)
  have hPe : P = (cm γ w).map φ := (map_cm_eq_cA φ γ w).symm
  have hdu : IsUnit (cm γ w).det := Ne.isUnit hw
  have hP : P * ((cm γ w)⁻¹).map φ = 1 := by
    rw [hPe, ← Matrix.map_mul, mul_nonsing_inv _ hdu]; simp
  set c := ((cm γ w)⁻¹).map φ *ᵥ (s *ᵥ (φ ∘ w))
  refine ⟨c, ?_⟩
  set r := ∑ i : Fin n, c i • G ^ (i : ℕ)
  have hr : r * G = G * r := by
    simp only [r, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
  have e1 : r *ᵥ (φ ∘ w) = P *ᵥ c := by
    rw [Matrix.sum_mulVec]
    ext a
    simp only [Finset.sum_apply, P, cA, mulVec, dotProduct, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : P *ᵥ c = s *ᵥ (φ ∘ w) := by rw [mulVec_mulVec, hP, one_mulVec]
  have : r * P = s * P := by rw [mul_cyclicMatrix_of_commute hr, mul_cyclicMatrix_of_commute hs, e1, e2]
  have := congrArg (· * ((cm γ w)⁻¹).map φ) this
  simp only [mul_assoc, hP, mul_one] at this
  exact this.symm
theorem comm {γ : Matrix (Fin n) (Fin n) F} {w : Fin n → F} (hw : (cm γ w).det ≠ 0) {s s' : Matrix (Fin n) (Fin n) A}
    (hs : s * γ.map φ = γ.map φ * s) (hs' : s' * γ.map φ = γ.map φ * s') : s * s' = s' * s := by
  obtain ⟨c, rfl⟩ := poly φ hw hs
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact ((SemiconjBy.pow_right hs' i).eq).symm
theorem col (hn : 0 < n) {γ : Matrix (Fin n) (Fin n) F} (hγ : Irreducible γ.charpoly) :
    ∃ N : Matrix (Fin n) (Fin n) A, ∀ ξ : Fin n → F, ξ ≠ 0 → ∃ y : Matrix (Fin n) (Fin n) F, y.det ≠ 0 ∧
      y * γ = γ * y ∧ ∀ s : Matrix (Fin n) (Fin n) A, s * γ.map φ = γ.map φ * s →
        s * y.map φ = cA (γ.map φ) (s *ᵥ (φ ∘ ξ)) * N := by
  set w0 : Fin n → F := fun _ => 1
  have hw0 : w0 ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0, hn⟩)
  have h0 := (SimpleTraceFormula.SupercuspidalOrbitalVanishing.irr_iff hn).1 hγ w0 hw0
  have hu : IsUnit (cm γ w0).det := Ne.isUnit h0
  refine ⟨((cm γ w0)⁻¹).map φ, fun ξ hξ => ?_⟩
  have h1 := (SimpleTraceFormula.SupercuspidalOrbitalVanishing.irr_iff hn).1 hγ ξ hξ
  have c0 := SimpleTraceFormula.SupercuspidalOrbitalVanishing.mul_cm_comp (A := γ) (w := w0) hn
  have c1 := SimpleTraceFormula.SupercuspidalOrbitalVanishing.mul_cm_comp (A := γ) (w := ξ) hn
  have e := congrArg (fun M => (cm γ w0)⁻¹ * M * (cm γ w0)⁻¹) c0
  simp only [Matrix.mul_assoc] at e
  rw [mul_nonsing_inv _ hu, Matrix.mul_one, ← Matrix.mul_assoc (cm γ w0)⁻¹ (cm γ w0), nonsing_inv_mul _ hu,
    Matrix.one_mul] at e
  refine ⟨cm γ ξ * (cm γ w0)⁻¹, ?_, ?_, fun s hs => ?_⟩
  · rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero h1 (inv_ne_zero h0)
  · rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← c1, Matrix.mul_assoc]
  · rw [Matrix.map_mul, ← Matrix.mul_assoc, map_cm_eq_cA, mul_cyclicMatrix_of_commute hs]
theorem fin_mat [TopologicalSpace A] [IsTopologicalRing A] (hd : ∀ C : Set A, IsCompact C → {q | φ q ∈ C}.Finite)
    {C : Set (Matrix (Fin n) (Fin n) A)} (hC : IsCompact C) : {z : Matrix (Fin n) (Fin n) F | z.map φ ∈ C}.Finite := by
  refine (Set.Finite.pi fun a => Set.Finite.pi fun b =>
    hd _ (hC.image (f := fun M : Matrix (Fin n) (Fin n) A => M a b) (continuous_id.matrix_elem a b))).subset fun z hz => ?_
  simp only [Set.mem_univ_pi, Set.mem_setOf_eq]
  exact fun a b => ⟨_, hz, rfl⟩
end SimpleTraceFormula.EllipticCentraliserCocompact
end
end
