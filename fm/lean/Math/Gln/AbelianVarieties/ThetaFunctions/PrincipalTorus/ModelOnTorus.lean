import Gln.AbelianVarieties.ThetaFunctions.Exponential.AbelianVariety
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Multiplication
import Gln.AbelianVarieties.ThetaFunctions.Reduction.AlmostUnramified
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.AbelianVariety
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.ConjugateTheta
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.OpenStabilizer
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.ComplexTorus

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M L : Fld} [NumberField K] [NumberField M] [NumberField L] {A : AbVar K} {e : Qb →+* ℂ}
  {ε : ℚ → Qb} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem exists_numberField_model_bg {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ Cx A e} (t : Tr A Ω j)
    (hε : ∀ t, e (ε t) = ex t) : ∃ (M : Fld) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _),
      QuotientThetaModel A X π ∧ X.Ω = Ω ∧ ∀ a, AdditiveValuedPoints.map A e rfl (π a) = j (re a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := ThetaGeometricPoints.AdditiveValuedPoints.map A (i := algebraMap K Qb) e rfl
  have inj : Function.Injective io := ThetaGeometricPoints.ptMap_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : Cx A e} (q : n • y = 0) : ∃ P, io P = y :=
    ThetaGeometricPoints.exists_of_torsion (ThetaGeometricPoints.torsionCount_of mult) rfl z q
  have tor : ∀ {n} {a : RationalVectorPair (Fin g)}, n • a ∈ IntegralVectors₂ _ → (m * n) • j (re a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (nsmul_re_mem_Ln_iff.2 ha)
  choose π₀ hπ using fun a : RationalVectorPair (Fin g) => show ∃ y, io y = j (ratToRealAddHom g a) by
    obtain ⟨n, n0, hn⟩ := WAll.exists_den a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A := AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (re a) := hπ
  have fx (σ : Five.Fix (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : Five.Fix (e '' K) →* Module.End ℤ (Cx A e) :=
    { toFun σ := (cj A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => ThetaGeometricPoints.AdditiveValuedPoints.ext (by
        change ThetaGeometricPoints.specMap (RingHom.id ℂ) ≫ P.mor = _
        simp [ThetaGeometricPoints.specMap])
      map_mul' σ τ := LinearMap.ext fun P => ThetaGeometricPoints.AdditiveValuedPoints.ext (by
        change ThetaGeometricPoints.specMap ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.mor =
          ThetaGeometricPoints.specMap (σ.1 : ℂ →+* ℂ) ≫ ThetaGeometricPoints.specMap (τ.1 : ℂ →+* ℂ) ≫ P.mor
        simp [ThetaGeometricPoints.specMap]) }
  have gl (σ : Five.Fix (e '' K)) (ν : Gal K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := ThetaGeometricPoints.AdditiveValuedPoints.ext (by
    change ThetaGeometricPoints.specMap (σ.1 : ℂ →+* ℂ) ≫ ThetaGeometricPoints.specMap e ≫ _ =
      ThetaGeometricPoints.specMap e ≫ ThetaGeometricPoints.specMap (ν.1 : Qb →+* Qb) ≫ _
    rw [← Category.assoc, ← Category.assoc, ThetaGeometricPoints.StructureMorphism.specMap_comp, ThetaGeometricPoints.StructureMorphism.specMap_comp]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, md, lc, hΦ⟩ := J.TorusGaloisAction.lc (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.onto _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := ThetaGeometricPoints.exists_open P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_galois_restriction_ringAut e (fx σ)
      rw [gl σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.hl (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((md.ex r).trans (hε r).symm)
  have gal (γ : Gal M) (σ : Gal K) (q : σ.1 = γ.1) (a a' : RationalVectorPair (Fin g)) (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := exists_ringAut_extending_embedding e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, gl _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := almostUnramified K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.algebraicThetaWithGaloisLaw_of_continuous md c0 lc ⟨max m' (max m 2), ?_⟩, md⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, gal, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, l2⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine gal γ (res le γ) rfl a a (ThetaGeometricPoints.AdditiveValuedPoints.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ l2 (π a).hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg ThetaGeometricPoints.AdditiveValuedPoints.hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact re_mem_realLattice_iff.1 (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, N0, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.onto (io y)
    obtain ⟨a, rfl⟩ := exists_re_eq_of_nsmul_mem_standardLattice N0.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem per_lat_eq_fromCols_mulVec (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    per Ω (lat (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j => (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, AnalyticThetaSeries.K.per]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem exists_theta_model_on_torus {σ : K →+* ℂ} {U} {t : Fin g → _} {u : _ →+ AdditiveValuedPoints A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : ThetaGeometricPoints.dim A = g) (x : IsExp (U := U) t u) (s : InSiegelHalfSpace₂ Ω) (N0 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : Fld) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), QuotientThetaModel A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K Qb) = σ ∧ ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : Qb →+* ℂ, e.comp (algebraMap K Qb) = σ := by
    have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : Qb →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : Qb →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => mem_range_embedding_of_isAlgebraic e (x := ex t)
    (let _ := e.toAlgebra; (ThetaTorsionValues.ex_alg t).tower_top Qb)
  obtain ⟨P, hP⟩ := s.exists_equiv
  let j : V (Fin g) →+ Cx A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ per Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ StandardLattice₂ g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := mem_Ln_iff_exists_lat.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← per_lat_eq_fromCols_mulVec]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := exists_numberField_model_bg (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← per_lat_eq_fromCols_mulVec, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, N0, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => ThetaGeometricPoints.ptMap_injective A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (re_mem_realLattice_iff.2 z)]

end ThetaUniformization.UniformizationLemmas

end
