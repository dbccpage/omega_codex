import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Trace

noncomputable section
namespace ProPGrothendieck.IR
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
open Polynomial
theorem exists_X_sub_one_pow_dvd_sub_comp {R : Type} [CommRing R] {N : ℕ} (u : IsUnit (N : R)) (q : R[X]) (n : ℕ) : ∃ g : R[X], (X - 1) ^ n ∣ q - g.comp (X ^ N) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨g, s, h⟩ := ih
    obtain ⟨v, hv⟩ := (u.pow n).exists_left_inv
    obtain ⟨w, hw⟩ : X - C 1 ∣ s - C (s.eval 1 * v) * (∑ i ∈ Finset.range N, X ^ i) ^ n := dvd_iff_isRoot.2 (by simp [eval_finsetSum, mul_assoc, hv])
    refine ⟨g + C (s.eval 1 * v) * (X - 1) ^ n, w, ?_⟩
    rw [add_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp, one_comp, ← mul_geom_sum, mul_pow]
    rw [C_1] at hw
    linear_combination h + (X - 1) ^ n * hw
theorem exists_aeval_pow_eq_self {R k E : Type} [CommRing R] [IsLocalRing R] [CommRing k] [Nontrivial k] [Ring E] [Algebra R E] (φ : R →+* k) {N n : ℕ} (u : IsUnit (N : R)) (a : E) (f : R[X]) (m : f.Monic)
    (z : aeval a f = 0) (h : f.map φ = (X - 1) ^ n) : ∃ g : R[X], aeval (a ^ N) g = a := by
  have := Submodule.le_of_le_smul_of_le_jacobson_bot (I := RingHom.ker φ) (N := (aeval (R := R) (a ^ N)).range.toSubmodule) (IsIntegral.fg_adjoin_singleton ⟨f, m, z⟩)
    ((IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)).trans (IsLocalRing.maximalIdeal_le_jacobson _)) fun y hy => by
      obtain ⟨q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval R a).le hy
      obtain ⟨g, s, e⟩ := exists_X_sub_one_pow_dvd_sub_comp u q n
      have e1 : aeval a q = aeval (a ^ N) g + aeval a (((X - 1) ^ n - f) * s) := by
        rw [eq_add_of_sub_eq' e, map_add, aeval_comp, aeval_X_pow, sub_mul, map_sub, map_mul _ f, z, zero_mul, sub_zero]
      refine e1.symm ▸ Submodule.add_mem_sup ⟨g, rfl⟩ ?_
      rw [aeval_eq_sum_range]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ (pow_mem (Algebra.self_mem_adjoin_singleton R a) i)
      rw [RingHom.mem_ker, ← coeff_map]
      simp [h]
  exact this (Algebra.self_mem_adjoin_singleton R a)
variable {K : Type} [CommRing K] {h : ℕ} (ξ : Fin h ⊕ Fin h → K)
def isInducedOnOrthogonalQuotient (J : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) (A : Module.End K (OrthogonalModSpan ξ)) : Prop := ∀ w : SymplecticOrthogonal ξ, ∃ w' : SymplecticOrthogonal ξ, w'.1 = J *ᵥ w.1 ∧ A (Submodule.Quotient.mk w) = Submodule.Quotient.mk w'
variable {ξ} {J J' : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} {A A' : Module.End K (OrthogonalModSpan ξ)}
theorem isInducedOnOrthogonalQuotient_unique (a : isInducedOnOrthogonalQuotient ξ J A) (b : isInducedOnOrthogonalQuotient ξ J A') : A = A' := LinearMap.ext fun x => by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, c, d⟩ := a w
  obtain ⟨v', c', d'⟩ := b w
  rw [d, d', Subtype.ext (c.trans c'.symm)]
theorem isInducedOnOrthogonalQuotient_mul (a : isInducedOnOrthogonalQuotient ξ J A) (b : isInducedOnOrthogonalQuotient ξ J' A') : isInducedOnOrthogonalQuotient ξ (J * J') (A * A') := fun w => by
  obtain ⟨v, c, d⟩ := b w
  obtain ⟨v', c', d'⟩ := a v
  exact ⟨v', by rw [c', c, mulVec_mulVec], by rw [Module.End.mul_apply, d, d']⟩
theorem isInducedOnOrthogonalQuotient_aeval (a : isInducedOnOrthogonalQuotient ξ J A) (q : K[X]) : isInducedOnOrthogonalQuotient ξ (aeval J q) (aeval A q) := by
  induction q using Polynomial.induction_on with
  | C c => exact fun w => ⟨c • w, by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec], by simp⟩
  | add q r b c =>
    intro w
    obtain ⟨v, d, e⟩ := b w
    obtain ⟨v', d', e'⟩ := c w
    exact ⟨v + v', by simp [add_mulVec, d, d'], by simp [e, e']⟩
  | monomial n c b => rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval A), aeval_X, aeval_X]; exact isInducedOnOrthogonalQuotient_mul b a
end
theorem exists_gram_det_ne_zero_of_mem_span {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E] (B : E →ₗ[K] E →ₗ[K] K) (S : Set E) (s : S.Nonempty) {n : ℕ} (d : Module.finrank K E ≤ n) (a : Fin n → E)
    (ha : ∀ i, a i ∈ Submodule.span K S) (h : (of fun i j => B (a i) (a j)).det ≠ 0) : ∃ b : Fin n → E, (∀ i, b i ∈ S) ∧ (of fun i j => B (b i) (b j)).det ≠ 0 := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  let b (i : Fin n) : E := if h : i.1 < _ then f ⟨i, h⟩ else s.some
  have this (i) : a i ∈ Submodule.span K (Set.range b) := Submodule.span_mono (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j, j.2.trans_le ((Submodule.finrank_le _).trans d)⟩, dif_pos j.2⟩) (f2.ge (ha i))
  choose P hP using fun i => (Submodule.mem_span_range_iff_exists_fun K).1 (this i)
  refine ⟨b, fun i => by simp only [b]; split_ifs; exacts [f1 _, s.some_mem], fun z => h ?_⟩
  have e : (of fun i j => B (a i) (a j)) = of P * (of fun i j => B (b i) (b j)) * (of P)ᵀ := by
    ext i j
    simp only [← hP, mul_apply, of_apply, transpose_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [e, det_mul, det_mul, z, mul_zero, zero_mul]
open MvPowerSeries
theorem mu_map_mulVec {R K : Type} [CommRing R] [CommRing K] (ev : R →+* K) {h : ℕ} (ξ : Fin h ⊕ Fin h → R) (J : Matrix _ _ R) (m : R) (H : ∀ w, mu ξ (J *ᵥ w) = m * mu ξ w) (w) :
    mu (ev ∘ ξ) (J.map ev *ᵥ w) = ev m * mu (ev ∘ ξ) w := by
  have a (v) : mu (ev ∘ ξ) (ev ∘ v) = ev (mu ξ v) := by simp [mu]
  refine LinearMap.congr_fun (f := kaPhi _ ∘ₗ mulVecLin _) (g := ev m • kaPhi _) (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_) w
  show mu (ev ∘ ξ) (J.map ev *ᵥ Pi.single i 1) = ev m * mu (ev ∘ ξ) (Pi.single i 1)
  have : (Pi.single i 1 : _ → K) = ev ∘ Pi.single i 1 := funext fun j => by simp [Pi.single_apply]
  rw [this, a, ← map_mul, ← H, ← a]
  exact congrArg _ (funext fun j => (RingHom.map_mulVec ev J _ j).symm)
theorem fi_of_uv_kb_jm_gi (uv : UV) (kb : SurfaceFoxMatrixProducts) (jm : SurfaceCohomologyMatrixStatement) (gi : SurfaceIrreducibleIffGram) : IrreducibleLayersFiniteIndex := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 pp sf inn con G' le inn' ix gl U
  obtain ⟨O, OU, cr, ir⟩ := gl U
  obtain ⟨h, x, χ, u⟩ := uv p Q g a b G p2 pp sf inn con O O.isOpen
  refine ⟨O, OU, cr, (gi p Q g a b G' p2 pp sf inn' (fun k m => con k (le m)) _ h x χ ⟨O.isOpen, cr⟩ u).2 ?_⟩
  obtain ⟨k, t, kT, kJ, t0⟩ := (gi p Q g a b G p2 pp sf inn con _ h x χ ⟨O.isOpen, cr⟩ u).1 ir
  obtain ⟨h2, -, kb⟩ := kb p Q g a b G p2 pp sf inn con _ h x χ ⟨O.isOpen, cr⟩ u
  replace jm (k) (m) := (jm p Q g a b G p2 pp sf inn con _ h x χ ⟨O.isOpen, cr⟩ u k m).1
  set T := HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O.toSubgroup
  have mo {k} (m : k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G' : Set (MulAut Q))) O.toSubgroup) : k ∈ T := ⟨m.1.imp fun _ c => ⟨Set.image_mono le c.1, c.2⟩, m.2⟩
  let R := MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  let φ : SurfacePowerSeriesRing p h →+* R := MvPowerSeries.map PadicInt.Coe.ringHom
  let ev := (algebraMap R K).comp φ
  have inj : Function.Injective ev := (IsFractionRing.injective R K).comp fun f f' e => MvPowerSeries.ext fun d => Subtype.ext (congrArg (coeff d) e)
  obtain ⟨⟨β⟩, ka⟩ := koszulMiddleHomologyFree_holds K h (ev ∘ X) ⟨.inl ⟨0, by omega⟩, ((map_ne_zero_iff _ inj).2 (fun e => one_ne_zero ((coeff_index_single_self_X _).symm.trans (congrArg _ e)))).isUnit⟩
  have := Module.Finite.of_basis β
  have ac {k} (m : k ∈ T) {J t δ} (j : IsSurfaceCohomologyMatrix x χ k J t δ) : ∃ A, isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) A ∧ LinearMap.trace _ _ A = ev t := by
    obtain ⟨_, _, _, j'⟩ := jm _ (kb k m k m).1
    have e := ((kb k m k m).2 _ _ _ _ _ _ _ _ _ j j j').1
    obtain ⟨-, -, μ, -, c, rfl, -⟩ := j
    obtain ⟨A, d, f, -⟩ := ka (J.map ev) (ev μ) (funext fun i => (RingHom.map_mulVec ev J _ i).symm.trans (congrArg ev (congrFun e i))) (mu_map_mulVec ev _ J μ c)
    exact ⟨A, d, by rw [f, map_sub, map_sub, map_one, AddMonoidHom.map_trace]⟩
  let Rp (k) (A) : Prop := k ∈ T ∧ ∃ J t δ, IsSurfaceCohomologyMatrix x χ k J t δ ∧ isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) A
  have ml {k k' A A'} (r : Rp k A) (r' : Rp k' A') {J t δ} (j : IsSurfaceCohomologyMatrix x χ (k ∘ k') J t δ) : isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) (A' * A) ∧ LinearMap.trace _ _ (A * A') = ev t := by
    obtain ⟨m, _, _, _, c, d⟩ := r
    obtain ⟨m', _, _, _, c', d'⟩ := r'
    have f : isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) (A' * A) := fun w => by
      rw [((kb k m k' m').2 _ _ _ _ _ _ _ _ _ c c' j).2 K ev w ((mem_symplecticOrthogonal_iff _ _).1 w.2), mulVec_mulVec]
      exact isInducedOnOrthogonalQuotient_mul d' d w
    obtain ⟨B, e, e'⟩ := ac (kb k m k' m').1 j
    exact ⟨f, by rw [LinearMap.trace_mul_comm, isInducedOnOrthogonalQuotient_unique f e, e']⟩
  have pw {k A} (r : Rp k A) (n : ℕ) : Rp k^[n] (A ^ n) := by
    induction n with
    | zero => exact ⟨⟨⟨_, ⟨1, G.one_mem, rfl⟩, fun _ => rfl⟩, fun _ _ _ => rfl⟩, 1, _, 1, ⟨fun i R _ _ _ _ e _ c _ => by simp [one_apply], Matrix.map_one _ (map_zero _) (map_one _), 1, map_one _, by simp, rfl, by simp⟩, fun w => ⟨w, by simp, rfl⟩⟩
    | succ n ih =>
      obtain ⟨J, t, δ, j⟩ := jm _ (kb _ ih.1 k r.1).1
      exact ⟨(kb _ ih.1 k r.1).1, J, t, δ, j, pow_succ' A n ▸ (ml ih r j).1⟩
  have it {k} (m : k ∈ T) : ∃ N, 0 < N ∧ ∀ n, k^[N * n] ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G' : Set (MulAut Q))) O.toSubgroup := by
    obtain ⟨⟨_, ⟨c, cG, rfl⟩, e⟩, f⟩ := m
    obtain ⟨N, N0, -, cN⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero ix cG
    have this (n : ℕ) : (∀ y, (k^[n] y : Q) = (c ^ n) y) ∧ ∀ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k^[n] y) = l y := by
      induction n with
      | zero => exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
      | succ n ih => exact ⟨fun y => by rw [Function.iterate_succ_apply, ih.1, e, pow_succ]; rfl, fun l d y => (ih.2 l d _).trans (f l d y)⟩
    exact ⟨N, N0, fun n => ⟨⟨_, ⟨c ^ (N * n), pow_mul c N n ▸ pow_mem cN.1 n, rfl⟩, (this _).1⟩, (this _).2⟩⟩
  have rp (i) : ∃ A, Rp (k i) A := by
    obtain ⟨J, t, δ, j⟩ := jm _ (kT i)
    exact (ac (kT i) j).imp fun A c => ⟨kT i, J, t, δ, j, c.1⟩
  choose A r using rp
  have gr {k : Fin ((2 * h - 2) ^ 2) → _} {A : _ → Module.End K (OrthogonalModSpan (ev ∘ X))} (r : ∀ i, Rp (k i) (A i)) {t : Matrix _ _ (SurfacePowerSeriesRing p h)} (j : ∀ i j, ∃ J δ, IsSurfaceCohomologyMatrix x χ (k i ∘ k j) J (t i j) δ) :
      (of fun i j => (LinearMap.mul K (Module.End K (OrthogonalModSpan (ev ∘ X)))).compr₂ (LinearMap.trace K _) (A i) (A j)).det = ev t.det := by
    rw [RingHom.map_det]
    congr 1
    ext i l
    obtain ⟨_, _, c⟩ := j i l
    exact (ml (r i) (r l) c).2
  let i₀ : Fin ((2 * h - 2) ^ 2) := ⟨0, pow_pos (by omega) 2⟩
  obtain ⟨B, c, d⟩ := exists_gram_det_ne_zero_of_mem_span _ {B | ∃ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G' : Set (MulAut Q))) O.toSubgroup, Rp k B} ⟨_, _, (it (kT i₀)).choose_spec.2 0, pw (r i₀) _⟩
    (by rw [Module.finrank_linearMap, Module.finrank_eq_card_basis β, Fintype.card_fin, sq]) A (fun i => by
      obtain ⟨N, N0, c⟩ := it (kT i)
      obtain ⟨-, J, t, δ, j, d⟩ := r i
      obtain ⟨q, e⟩ := exists_aeval_pow_eq_self (R := R) (n := Fintype.card (Fin h ⊕ Fin h)) constantCoeff (N := N) (isUnit_iff_constantCoeff.2 (by simpa using N0.ne')) (J.map ev) _ (J.map φ).charpoly_monic
        (by rw [← Polynomial.aeval_map_algebraMap K, ← charpoly_map]; exact aeval_self_charpoly _) (by
          rw [← charpoly_map, ← charpoly_one, show (J.map φ).map constantCoeff = (J.map constantCoeff).map PadicInt.Coe.ringHom from rfl, j.2.1, Matrix.map_one _ (map_zero _) (map_one _)])
      have f := isInducedOnOrthogonalQuotient_aeval (isInducedOnOrthogonalQuotient_aeval d (.X ^ N)) (q.map (algebraMap R K))
      rw [Polynomial.aeval_X_pow, Polynomial.aeval_X_pow, Polynomial.aeval_map_algebraMap, e] at f
      rw [isInducedOnOrthogonalQuotient_unique d f, Polynomial.aeval_eq_sum_range]
      exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, c n, pow_mul (A i) N n ▸ pw (r i) _⟩)) ((gr r kJ).trans_ne ((map_ne_zero_iff _ inj).2 t0))
  choose k' m r' using c
  choose J t' j using fun i l => jm _ (kb _ (r' i).1 _ (r' l).1).1
  exact ⟨k', t', m, fun i l => ⟨_, j i l⟩, fun z => d ((gr r' fun i l => ⟨_, j i l⟩).trans ((congrArg ev z).trans (map_zero _)))⟩
end ProPGrothendieck.IR
