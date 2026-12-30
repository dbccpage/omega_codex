import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.FiniteAssembly
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

variable {k : Fld} [NumberField k]

theorem finiteInclusion_scalarGL {N : ℕ} (w : RamanujanSelberg.Pl k) (x : (w.adicCompletion k)ˣ) :
    RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal N x : GL (Fin N) (w.adicCompletion k)) = (RamanujanSelberg.blockScalarDiagonal N (finitePlaceIdele w x) : GL (Fin N) (RamanujanSelberg.Ad k)) := by
  ext i j
  simp [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, scalar_val_eq_matrix_scalar, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, if_true]
    refine Prod.ext ?_ ?_
    · show (1 : InfiniteAdeleRing k) + ((0 : InfiniteAdeleRing k) - 0) = 1
      simp
    · apply RestrictedProduct.ext
      intro v
      show (1 : FiniteAdeleRing (𝓞 k) k) v + ((RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) w
          (x : w.adicCompletion k)) v - (RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) w
          (1 : w.adicCompletion k)) v) =
        RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w x.val v
      have h1v : (1 : FiniteAdeleRing (𝓞 k) k) v = 1 := rfl
      by_cases hv : v = w
      · subst hv; simp [h1v]
      · simp [RestrictedProduct.single_eq_of_ne _ _ hv, RestrictedProduct.mulSingle_eq_of_ne _ _ hv, h1v]
  · simp [hij]

theorem satCen : SatCen := by
  intro k _ n φ ω w a hω hne hsat
  obtain ⟨g0, hg0⟩ : ∃ g, φ g ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  obtain ⟨hcard, hK, hhk⟩ := hsat
  refine ⟨fun ϖ hϖ => ?_, fun x hx => ?_⟩
  · have h1 := hhk ϖ hϖ n le_rfl g0
    have horb : MulAction.orbit (RamanujanSelberg.KO w n) ((RamanujanSelberg.blockScalarDiagonal n ϖ : GL (Fin n) (w.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO w n) =
        {((RamanujanSelberg.blockScalarDiagonal n ϖ : GL (Fin n) (w.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO w n)} := by
      ext q
      simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, rfl⟩
        show ((h.val * RamanujanSelberg.blockScalarDiagonal n ϖ : GL (Fin n) (w.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO w n) = _
        rw [← scalar_comm_generalLinear, QuotientGroup.eq]
        simp
      · rintro rfl
        exact ⟨1, one_smul _ _⟩
    unfold RamanujanSelberg.hecke at h1
    rw [horb, finsum_mem_singleton] at h1
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w n) (RamanujanSelberg.blockScalarDiagonal n ϖ : GL (Fin n) (w.adicCompletion k))
    rw [hh, map_mul, ← mul_assoc, hK _ h.2, finiteInclusion_scalarGL, ← scalar_comm_generalLinear, hω, Nat.sub_self, mul_zero, pow_zero, one_mul,
      ← hcard, Multiset.esymm, Multiset.powersetCard_self] at h1
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at h1
    exact mul_right_cancel₀ hg0 h1
  · have hmem : (x : w.adicCompletion k) ∈ w.adicCompletionIntegers k := WeilDeligneTheory.F.nle.mp hx.le
    have hmem' : ((x⁻¹ : (w.adicCompletion k)ˣ) : w.adicCompletion k) ∈ w.adicCompletionIntegers k := by
      apply WeilDeligneTheory.F.nle.mp
      rw [Units.val_inv_eq_inv_val, norm_inv, hx, inv_one]
    let u : (w.adicCompletionIntegers k)ˣ := ⟨⟨_, hmem⟩, ⟨_, hmem'⟩, Subtype.ext (Units.mul_inv x), Subtype.ext (Units.inv_mul x)⟩
    have hin : (RamanujanSelberg.blockScalarDiagonal n x : GL (Fin n) (w.adicCompletion k)) ∈ RamanujanSelberg.KO w n := by
      refine ⟨RamanujanSelberg.blockScalarDiagonal n u, ?_⟩
      ext i j
      simp [scalar_val_eq_matrix_scalar, Matrix.diagonal_apply]
      split_ifs <;> rfl
    have h1 := hK _ hin g0
    rw [finiteInclusion_scalarGL, ← scalar_comm_generalLinear, hω] at h1
    exact mul_right_cancel₀ hg0 (h1.trans (one_mul _).symm)

end ArtinGaloisProofs.SystemCentralCharacter
