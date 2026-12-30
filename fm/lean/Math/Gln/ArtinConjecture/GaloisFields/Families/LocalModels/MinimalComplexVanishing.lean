import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.UniquenessAndRelations
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolutionOpenLevel
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.DoubleCosetDecomposition
import Gln.ArtinConjecture.GaloisFields.Families.ShapiroLemma.Main
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.Main
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.DistinctRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.BiproductTerms
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.LimitOverOpenIdeals
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.KrullIntersection
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory CategoryTheory.Limits ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalModelRankBound

def bd {B : Base} (D : Datum B) : ℕ := Fintype.card (AutomorphicRepresentationsGL.CP D.K) * D.N ^ 2 - 1

theorem fp {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) (hO : IsOpen (U : Set (FiniteAdelicGL₁₁ D)))
    (hC : IsCompact (U : Set (FiniteAdelicGL₁₁ D))) (hT : HasTorsionFreeLocalFactor U) : ∃ (_ : IntegralDuality.FiniteFreeGroupRingResolution (arithmeticStabiliser D U g) PUnit), ∀ (Λ N : Type) [CommRing Λ]
      [AddCommGroup N] [Module Λ N] (ρ : Representation Λ (arithmeticStabiliser D U g) N) (j : ℕ), bd D < j →
      Subsingleton (groupCohomology (Rep.of ρ) j) := by
  obtain ⟨h, hh⟩ := ArtinGaloisProofs.ArithmeticGroupFiniteComplex.conj_cpt (N := D.N) (K := D.K) U hC
  set K' : Subgroup (FiniteAdelicGL₁₁ D) := U.comap (MulAut.conj h).toMonoidHom with hK'
  have hK'mem : ∀ x, x ∈ K' ↔ h * x * h⁻¹ ∈ U := fun x => by
    rw [hK', Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hK'o : IsOpen (K' : Set (FiniteAdelicGL₁₁ D)) := by
    have e : (K' : Set (FiniteAdelicGL₁₁ D)) = (fun x => h * x * h⁻¹) ⁻¹' (U : Set (FiniteAdelicGL₁₁ D)) := Set.ext fun x => hK'mem x
    rw [e]; exact hO.preimage (by fun_prop)
  have hLev : IntegralDuality.IsGeneralLinearLevel K' := by
    refine ⟨fun x hx => ArtinGaloisProofs.ArithmeticGroupFiniteComplex.mem_prodGL.2 fun w => AutomorphicRepresentationsGL.Loc.mem_Kf.1 ?_ w, ArtinGaloisProofs.ArithmeticGroupFiniteComplex.open_lev K' hK'o⟩
    have := hh _ ((hK'mem x).1 hx)
    have e : h⁻¹ * (h * x * h⁻¹) * h = x := by group
    rwa [e] at this
  have hyp226 : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) K' := by
    intro x γ hx hfin
    refine ArtinGaloisProofs.ArithmeticGroupFiniteComplex.neat_of_hasTorsionFreeLocalFactor D U hT (x * h⁻¹) γ ?_ hfin
    have := (hK'mem _).1 hx
    have e : h * (x⁻¹ * ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * x) * h⁻¹ = (x * h⁻¹)⁻¹ * ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N γ * (x * h⁻¹) := by group
    rwa [e] at this
  have hst : arithmeticStabiliser D U g = arithmeticStabiliser D K' (g * h) := by
    ext γ
    rw [ArtinGaloisProofs.ArithmeticGroupFiniteComplex.mem_arithmetic_stabilizer_iff_conj_mem, ArtinGaloisProofs.ArithmeticGroupFiniteComplex.mem_arithmetic_stabilizer_iff_conj_mem, hK'mem]
    have e : h * ((g * h)⁻¹ * iK D γ * (g * h)) * h⁻¹ = g⁻¹ * iK D γ * g := by group
    rw [e]
  have hN : 0 < D.N := by
    have := B.h7
    show 0 < B.p
    omega
  have := ArtinGaloisProofs.ArithmeticGroupFiniteComplex.totCx D
  obtain ⟨X, -⟩ := ArtinGaloisProofs.ArithmeticGroupFiniteComplex.geoGL' D.K D.N K' hN hLev hyp226
  have hst2 : arithmeticStabiliser D U g =
      MulAction.stabilizer (GL (Fin D.N) D.K) (IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) K' (g * h)) := by
    rw [hst]; ext γ; exact ArtinGaloisProofs.ArithmeticGroupFiniteComplex.mem_stab D K' (g * h) γ
  rw [hst2]
  obtain ⟨⟨Fr⟩, hcd⟩ := ArtinGaloisProofs.ArithmeticGroupFiniteComplex.pt_fin X (IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) K' (g * h))
  exact ⟨Fr, hcd⟩

theorem cc_zero {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : Representation R U M) (hTF : HasTorsionFreeLocalFactor U) (hO : IsOpen (U : Set (FiniteAdelicGL₁₁ D))) (hC : IsCompact (U : Set (FiniteAdelicGL₁₁ D)))
    (k : ℕ) (hk : bd D < k) : IsZero ((LevelCochainComplex₃ D U ρ).homology k) := by
  have : HasFiniteBiproducts (CochainComplex (ModuleCat R) ℕ) := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨r0, g0, hg0⟩ := ArtinGalois.Fam.double_coset_decomposition_holds B D U hO hC
  obtain ⟨r, g, hcov, hdis⟩ := ArtinGaloisProofs.f5lem5.dedup (iK D) U g0 hg0
  obtain ⟨e0⟩ := ArtinGalois.Fam.shapiroStabiliserDecomposition_holds B D U r g ρ hcov hdis
  choose Fr hn using fun i : Fin r => fp D U (g i) hO hC hTF
  choose C hCZ hCX hCE using fun i : Fin r => ArtinGalois.Fam.l5Hom2_holds (arithmeticStabiliser D U (g i)) (Fr i) (bd D) (hn i)
    (stabRep D U ρ (g i))
  have e : HomotopyEquiv (LevelCochainComplex₃ D U ρ) (⨁ C) := e0.trans ((HomotopyEquiv.ofIso (biproduct.isoCoproduct _).symm).trans
    (ArtinGaloisProofs.f5lem5.hequivBiprod fun i => (hCE i).some))
  refine IsZero.of_iso ?_ (e.toHomologyIso k)
  have hX : IsZero ((⨁ C).X k) := ArtinGaloisProofs.f5lem5.deg_zero C k fun i => hCZ i k hk
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ hX

theorem isLocal {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h : IsOpenLevelIdeal n 𝔞) (hne : 𝔞 ≠ ⊤) :
    IsLocalRing (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := by
  obtain ⟨-, j, hj⟩ := h
  have : IsLocalRing c.O := (ArtinGaloisProofs.KrullIntersection.isLocalRing_coefficients_and_prime_mem_nonunits c).1
  have : Nontrivial (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := Ideal.Quotient.nontrivial_iff.2 hne
  let q : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →+* (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ⧸ nilradical (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := Ideal.Quotient.mk _
  have hNne : nilradical (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ≠ ⊤ := (Ideal.ne_top_iff_one _).2 fun h1 => by
    obtain ⟨k, hk⟩ := mem_nilradical.1 h1
    rw [one_pow] at hk
    exact one_ne_zero hk
  have : Nontrivial ((LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ⧸ nilradical (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) := Ideal.Quotient.nontrivial_iff.2 hNne
  let f : c.O →+* (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ⧸ nilradical (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) :=
    q.comp ((Ideal.Quotient.mk 𝔞).comp (algebraMap c.O (LevelWeightDiamondAlgebra D c n)))
  have hf : Function.Surjective f := fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨levelAlgebraAugmentation D c n x, Ideal.Quotient.eq.2 (mem_nilradical.2 ⟨j, ?_⟩)⟩
    rw [RingHom.comp_apply, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine hj (Ideal.pow_mem_pow ?_ j)
    rw [RingHom.mem_ker, map_sub, ArtinGaloisProofs.CochainHomotopyLifting.resS_algebraMap₂, sub_self]
  have : IsLocalRing ((LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ⧸ nilradical (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) := IsLocalRing.of_surjective' f hf
  have : IsLocalHom q := ⟨fun a ha => by
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one q, Ideal.Quotient.eq, mem_nilradical] at hb
    have h1 : IsUnit (a * b) := by simpa using hb.isUnit_one_add
    exact isUnit_of_mul_isUnit_left h1⟩
  exact RingHom.domain_isLocalRing q

theorem rk_zero {A : Type} [CommRing A] [IsLocalRing A] (P : MinimalMatrixComplex A) (d : ℕ)
    (h : ∀ i, d < i → IsZero ((toCC P.rk P.d P.dd).homology i)) : ∀ i, d < i → P.rk i = 0 := by
  obtain ⟨m, hm⟩ := P.rankEventuallyZero
  suffices H : ∀ k i, d < i → m < i + k → P.rk i = 0 from fun i hi => H (m + 1) i hi (by omega)
  intro k
  induction k with
  | zero => exact fun i _ hi => hm i (by omega)
  | succ k ih =>
    intro i hi hik
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have htop : P.rk (j + 1 + 1) = 0 := ih _ (by omega) (by omega)
    by_contra hne
    let a : Fin (P.rk (j + 1)) := ⟨0, Nat.pos_of_ne_zero hne⟩
    have hex := ((toCC P.rk P.d P.dd).exactAt_iff_isZero_homology (j + 1)).2 (h _ hi)
    rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 1 + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hex
    have : IsEmpty (Fin (P.rk (j + 1 + 1))) := by rw [htop]; infer_instance
    have hsub : Subsingleton ((toCC P.rk P.d P.dd).X (j + 1 + 1)) :=
      inferInstanceAs (Subsingleton (Fin (P.rk (j + 1 + 1)) → A))
    obtain ⟨y, hy⟩ := hex (Pi.single a (1 : A) : Fin (P.rk (j + 1)) → A) (hsub.elim _ _)
    have e : (toCC P.rk P.d P.dd).d j (j + 1) = ModuleCat.ofHom (P.d j).mulVecLin := by
      simp [toCC, CochainComplex.of_d]
      try rfl
    let y' : Fin (P.rk j) → A := y
    have h1 : ((P.d j).mulVec y') a = 1 := by
      have h2 := congrFun (show (P.d j).mulVec y' = Pi.single a (1 : A) from
        (show ((toCC P.rk P.d P.dd).d j (j + 1)).hom y = _ by rw [e]; rfl).symm.trans hy) a
      rwa [Pi.single_eq_same] at h2
    have h2 : ((P.d j).mulVec y') a ∈ IsLocalRing.maximalIdeal A := by
      simp only [Matrix.mulVec, dotProduct]
      exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 (P.minimal j a b))
    exact ((IsLocalRing.mem_maximalIdeal _).1 (h1 ▸ h2)) isUnit_one

end ArtinGaloisProofs.LocalModelRankBound
