import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.LocalVectors
open NumberField Filter
open scoped Classical
namespace ArtinSoluble.X.F3.LocalMultiplicityOne

theorem exists_finset {I : Type} (o : Set I) : ∃ s : Finset I, ∀ (M : Type) [AddCommMonoid M] (f : I → M),
    (∀ i j, f i = 0 → f j = 0) → ∑ᶠ i ∈ o, f i = ∑ i ∈ s, f i := by
  by_cases h : o.Finite
  · exact ⟨_, fun _ _ _ _ => finsum_mem_eq_finite_toFinset_sum _ h⟩
  refine ⟨∅, fun M _ f hf => ?_⟩
  by_cases! z : ∃ i, f i = 0
  · obtain ⟨i, z⟩ := z; simp [hf i _ z]
  exact finsum_mem_eq_zero_of_infinite (Set.Infinite.mono (fun i hi => ⟨hi, z i⟩) h)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {w : RamanujanSelberg.Pl K}

theorem schur (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (f : σ.V →ₗ[ℂ] σ.V) (h : ∀ g v, f (σ.π g v) = σ.π g (f v)) : ∃ c : ℂ, ∀ v, f v = c • v := by
  obtain ⟨_, irr⟩ := ArtinGaloisProofs.FlathLocalFixedLines.irred σ
  obtain ⟨v, v0⟩ := exists_ne (0 : σ.V)
  let U : Subgroup (GL (Fin n) (LocalCorrespondence.lf w).K) := ⟨⟨⟨{g | σ.π g v = v}, fun {a b} (ha : _ = _) (hb : _ = _) => by simp [ha, hb]⟩, by simp⟩,
    fun {a} (ha : _ = _) => (congrArg _ ha.symm).trans (σ.π.inv_self_apply a v)⟩
  have m := ArtinGaloisProofs.FlathLocalFixedLines.mem_fix σ U
  have := ArtinGaloisProofs.FlathLocalFixedLines.fd_fix σ U (σ.smooth v)
  have : Nontrivial (ArtinGalois.CohomologicalHeckeSystems.Fix σ U) := ⟨⟨v, (m v).2 fun _ => id⟩, 0, by simpa⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrict (p := ArtinGalois.CohomologicalHeckeSystems.Fix σ U) (q := ArtinGalois.CohomologicalHeckeSystems.Fix σ U)
    fun y hy => (m _).2 fun g hg => (h g y).symm.trans (congrArg f ((m y).1 hy g hg)))
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  refine ⟨c, fun v => Module.End.mem_eigenspace_iff.1 (((irr (Module.End.eigenspace f c) fun g y e => ?_).resolve_left fun e => ?_).ge trivial)⟩
  · rw [Module.End.mem_eigenspace_iff] at e ⊢
    rw [h, e, map_smul]
  · exact hy.2 (Subtype.ext (e.le (Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hy.apply_eq_smul))))

theorem satake_eq_of_hecke_eigenvalues (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) {a : Multiset ℂ} (ha : a.card = n) {y : (π.loc w).Y} (y0 : y ≠ 0)
    (hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), (π.loc w).π k y = y)
    (he : ∀ (j : Fin n) z, ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (UnitaryTraceFormula.tk w n (j + 1)) = MonoidAlgebra.mapDomain (ArithmeticGroupCohomology.localToAdelicGL w) z →
      (π.loc w).π.asAlgebraHom z y = ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ ((j + 1) * (n - (j + 1))) * a.esymm (j + 1)) • y) : RamanujanSelberg.satR π w = a := by
  obtain ⟨-, -, s1, s2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π w
  obtain ⟨α, hα⟩ := s1.1 ⟨y, y0, hy⟩
  obtain ⟨e1, -, -, h⟩ := RamanujanSelberg.hkL K n w
  rw [s2 α hα]
  refine (RamanujanSelberg.HeckeCosetSatake.vieta (by simpa using ha) fun j hj => ?_).symm
  rcases j with _ | j
  · simp [Multiset.esymm]
  rw [ha] at hj
  obtain ⟨ho, hh⟩ := h (SymplecticTransfer.unif w) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif _ hj
  have e := hh _ α y hα fun k hk => hy k (e1 ▸ hk)
  have tk (j) : UnitaryTraceFormula.tk w n j = RamanujanSelberg.blockScalarDiagonal j (SymplecticTransfer.unif w) := Units.ext (Matrix.ext fun a b => by
    obtain rfl | h := eq_or_ne a b
    · by_cases h' : a.val < j <;> simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, RamanujanSelberg.blockScalarDiagonal, h']
    · simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, RamanujanSelberg.blockScalarDiagonal, h])
  have f := he ⟨j, hj⟩ (∑ h ∈ ho.toFinset, .single h.out 1) (by
    rw [tk, ← e1, ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ ho]
    exact ((map_sum (MonoidAlgebra.mapDomainRingHom ℂ (ArithmeticGroupCohomology.localToAdelicGL w)) _ _).trans (by simp)).symm)
  rw [finsum_mem_eq_finite_toFinset_sum _ ho] at e
  simp only [map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_single, one_smul] at f
  refine mul_left_cancel₀ (pow_ne_zero _ ?_) (smul_left_injective ℂ y0 (f.symm.trans e))
  simp [RamanujanSelberg.q, Ideal.absNorm_eq_zero_iff, w.ne_bot]

end ArtinSoluble.X.F3.LocalMultiplicityOne
