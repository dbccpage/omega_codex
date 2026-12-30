import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConjugateMultiplicity.LocalSteps
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Transfer.IdentityRestriction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.ConjugateForms
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Places
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.conjMult
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem isobaricData_eq_sum_of_unitary {F : Type} [Field F] [NumberField F] {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    isobaricSumDatum S v m = ∑ i, cuspFormDatum (S.f i) v m := by
  simp [isobaricSumDatum, hU _]

theorem ae_under' {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {P : RamanujanSelberg.Pl F → Prop} (hP : ∀ᶠ v in cofinite, P v) : ∀ᶠ w in cofinite, P ((w : RamanujanSelberg.Pl K).under (𝓞 F)) := by
  rw [Filter.eventually_cofinite] at hP ⊢
  exact hP.preimage' fun v _ => RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v

set_option maxHeartbeats 800000 in
theorem main (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hO : ArtinGalois.E.Ops) : ArtinGalois.CharacterRestrictionTraces.ConjMult := by
  intro a ε r hL F L _ _ h _ _ A _ u M M' _ _ hMF hMF' _ _ σ hσ hmap SM hSM hAE ψ hψ
  subst hmap
  letI := ArtinGalois.alg hMF
  letI := ArtinGalois.alg hMF'
  let τ : M ≃ₐ[ℚ] (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) := IntermediateField.equivMap M _
  letI alg : Algebra M (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) := τ.toRingEquiv.toRingHom.toAlgebra
  have hτ : ∀ y : M, ((algebraMap M (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) y : M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) : DworkFamily.St.Qb) = σ y := fun _ => rfl
  have hfr : Module.finrank M (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) = 1 := ArtinGaloisProofs.BaseChangeFibres.finrank_of_surj τ.surjective
  have hsan : LocalCorrespondence.LocalDataNonempty := hM.llc.2.1
  have hfix : ∀ x : F, σ (x : DworkFamily.St.Qb) = x := fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ x.2
  haveI : IsScalarTower F M (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (hfix x).symm
  have ex : ∀ i, ∃ g : RamanujanSelberg.Form (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)), ExB (SM.f i) (single g) :=
    fun i => hM.one M _ hfr (SM.f i) (hSM.2 i)
  choose g hg using ex
  have hgd := fun i => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.spherical_and_ae_res_of_exactBaseChange_single ArtinGalois.Pair.weakTransferIffDataEq_holds (hSM.2 i) (hg i)
  let SM' : RamanujanSelberg.RealIsobaricSum (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) := ⟨SM.r, g, fun _ => 0⟩
  have hSM' : IsSum SM' := ⟨fun _ => rfl, fun i => (hgd i).1⟩
  obtain ⟨ψ', hres⟩ := ((hO.1 a ε r hL M (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb))).1 ψ ψ).2.2.2.2
  have hof : OfSum r SM' ψ' := by
    refine ArtinGaloisProofs.DegreeOneInductionRestriction.ofSum_res hsan hSM.1 hψ hres g (fun i θ hθ => ?_)
    obtain ⟨φ, θ', h1, h2, h3⟩ := (hg i).2 a ε r hL
    have hc := hM.comp a ε r hL M (single (SM.f i)) (fun _ => hSM.2 i)
    have h4 := (hc.2 φ (ArtinGaloisProofs.LocalParameterResInd.single_iff.2 h1)).2.2.2 θ (ArtinGaloisProofs.LocalParameterResInd.single_iff.2 hθ)
    exact ⟨θ', ArtinGaloisProofs.DegreeOneInductionRestriction.res_congr ⟨h4.1, h4.2⟩ h2, ArtinGaloisProofs.LocalParameterResInd.single_iff.1 h3⟩
  have hae : EqAtAlmostAllPlaces (isobaricSumDatum SM') (res (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) (isobaricSumDatum A)) := by
    have h1 : ∀ᶠ w' : RamanujanSelberg.Pl (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) in cofinite, ∀ i, ∀ m, 0 < m →
        cuspFormDatum (g i) w' m = cuspFormDatum (SM.f i) (w'.under (𝓞 M)) m := by
      rw [Filter.eventually_all]
      intro i
      filter_upwards [(hgd i).2] with w' hw m hm
      rw [hw m hm, ArtinGaloisProofs.BaseChangeFibres.res_one hfr]
    have h2 := ae_under' (K := M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb))
      (P := fun v => ∀ m, 0 < m → isobaricSumDatum SM v m = res M (isobaricSumDatum A) v m) hAE
    filter_upwards [h1, h2] with w' hw1 hw2 m hm
    have hu : (w'.under (𝓞 M)).under (𝓞 F) = w'.under (𝓞 F) :=
      HeightOneSpectrum.ext (Ideal.under_under (B := 𝓞 M) w'.asIdeal)
    have hd : w'.asIdeal.inertiaDeg (𝓞 F) = (w'.under (𝓞 M)).asIdeal.inertiaDeg (𝓞 F) := by
      have : w'.asIdeal.LiesOver (w'.under (𝓞 M)).asIdeal := ⟨rfl⟩
      rw [Ideal.inertiaDeg_tower (R := 𝓞 F) (w'.under (𝓞 M)).asIdeal w'.asIdeal, ArtinGaloisProofs.BaseChangeFibres.fd_self hfr w', mul_one]
    calc isobaricSumDatum SM' w' m = ∑ i, cuspFormDatum (g i) w' m := isobaricData_eq_sum_of_unitary hSM'.1 w' m
      _ = ∑ i, cuspFormDatum (SM.f i) (w'.under (𝓞 M)) m := Finset.sum_congr rfl fun i _ => hw1 i m hm
      _ = isobaricSumDatum SM (w'.under (𝓞 M)) m := (isobaricData_eq_sum_of_unitary hSM.1 _ m).symm
      _ = res M (isobaricSumDatum A) (w'.under (𝓞 M)) m := hw2 m hm
      _ = res (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) (isobaricSumDatum A) w' m := by
        unfold res
        rw [hu, hd]
  obtain ⟨hn, hr1, -, -, -⟩ := hres
  refine ⟨SM', ψ', hSM', hae, hof, hn, ?_⟩
  intro w w' e e' i he he' hi hwi hw'i μ μ₁ μ₂ hμo hμ₁ hμ₂
  have hsig : ∀ y : M, ArtinGaloisProofs.e_conj.sig e y = ArtinGaloisProofs.e_conj.sig e' (algebraMap M _ y) := by
    intro y
    have h1 : e.b (i (σ (y : DworkFamily.St.Qb))) = algebraMap _ _ (algebraMap M (lf w).K y) := hwi y
    have h2 : e'.b (i ((algebraMap M (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) y : M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) : DworkFamily.St.Qb)) =
        algebraMap _ _ (algebraMap _ (lf w').K (algebraMap M (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) y)) := hw'i _
    unfold ArtinGaloisProofs.e_conj.sig
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← h1, ← h2, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, hτ]
  obtain ⟨c, hc⟩ := mkC e e' he (fun y => ⟨_, hsig y⟩)
  have hsub2 : ∀ y' : M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb), ∃ y : M, ArtinGaloisProofs.e_conj.sig e' y' = ArtinGaloisProofs.e_conj.sig e y := by
    intro y'
    have ht : algebraMap M (M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)) (τ.symm y') = y' := τ.apply_symm_apply y'
    refine ⟨τ.symm y', ?_⟩
    rw [hsig, ht]
  obtain ⟨c₂, hc₂⟩ := mkC e' e he' hsub2
  have hco : c.Over := c_over e e' hsig c hc
  have hw := under_eq c hco
  subst hw
  have key := hr1 w' c hco
  have m1 : ∀ g₀ h, c.Im g₀ h → μ₂ g₀ = μ₁ h := by
    intro g₀ h hi0
    have hex := hsan.2.1 _ _ e' g₀
    obtain ⟨g, hg', -⟩ := hex
    have hi : e.Im h g := by
      intro z
      have k : c.b (h.1.1 (e.b z)) = g₀.1.1 (c.b (e.b z)) := hi0 (e.b z)
      have k1 : c.b (e.b z) = e'.b z := by rw [hc, RingEquiv.symm_apply_apply]
      rw [k1, ← hg' z, hc] at k
      have k2 := e'.b.injective k
      rw [← k2, RingEquiv.apply_symm_apply]
    exact (hμ₂ g₀ g hg').trans (hμ₁ h g hi).symm
  have m2 : ∀ h, ∃ g₀, c.Im g₀ h := by
    intro h
    have hex := hsan.2.1 _ _ c₂ h
    obtain ⟨g₀, hg0, -⟩ := hex
    refine ⟨g₀, fun y => ?_⟩
    have k : c₂.b (g₀.1.1 (c.b y)) = h.1.1 (c₂.b (c.b y)) := hg0 (c.b y)
    have k1 : ∀ z, c₂.b (c.b z) = z := fun z => by
      rw [hc₂, hc, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
    have k3 : ∀ z, c.b (c₂.b z) = z := fun z => by
      rw [hc₂, hc, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
    exact (congrArg (fun t => c.b (h.1.1 t)) (k1 y).symm).trans ((congrArg c.b k.symm).trans (k3 _))
  have m3 : ∀ g₀, ∃ h, c.Im g₀ h := fun g₀ => (hsan.2.1 _ _ c g₀).exists
  exact mult_tr c _ _ key μ₁ μ₂ m1 m3 m2

end ArtinGaloisProofs.conjMult
