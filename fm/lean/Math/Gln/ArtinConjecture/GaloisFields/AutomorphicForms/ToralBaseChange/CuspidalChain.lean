import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.IntermediateCuspidal
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open DworkFamily.St (Fld Qb Gal)
open ArtinGalois.Fam (PlaceLiesAbove LiesOverWithResidueDegree SatAt IsAlmostSphericalCuspForm IsCuspidalBaseChange₃ BaseChangeIsobaricSum)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

variable {K : Fld} [NumberField K] {n : ℕ}

def SameSatakeParametersAE (φ φ' : RamanujanSelberg.G K n → ℂ) : Prop :=
  ArtinGalois.Aut.Sph φ ∧ ArtinGalois.Aut.Sph φ' ∧ ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a ↔ RamanujanSelberg.Sat u φ' a

theorem SameSatakeParametersAE.sp {φ φ' : RamanujanSelberg.G K n → ℂ} (h : SameSatakeParametersAE φ φ') : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ' := by
  unfold ArtinGalois.Aut.SatakeSpan
  congr 1
  ext ψ
  constructor
  · rintro ⟨-, hc, hp⟩
    refine ⟨h.2.1, hc, ?_⟩
    filter_upwards [hp, h.2.2] with u h1 h2 a ha
    exact h1 a ((h2 a).2 ha)
  · rintro ⟨-, hc, hp⟩
    refine ⟨h.1, hc, ?_⟩
    filter_upwards [hp, h.2.2] with u h1 h2 a ha
    exact h1 a ((h2 a).1 ha)

theorem SameSatakeParametersAE.symm {φ φ' : RamanujanSelberg.G K n → ℂ} (h : SameSatakeParametersAE φ φ') : SameSatakeParametersAE φ' φ :=
  ⟨h.2.1, h.1, h.2.2.mono fun _ hu a => (hu a).symm⟩

theorem SameSatakeParametersAE.loc {φ φ' : RamanujanSelberg.G K n → ℂ} (h : SameSatakeParametersAE φ φ') {v : RamanujanSelberg.Pl K} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n}
    (hl : ArtinGalois.Aut.Loc v φ σ) : ArtinGalois.Aut.Loc v φ' σ := by
  obtain ⟨-, T, hT, he, hp⟩ := hl
  refine ⟨h.2.1, T, hT, he, fun y hy => ⟨(hp y hy).1, ?_⟩⟩
  filter_upwards [(hp y hy).2, h.2.2] with u h1 h2 a ha
  exact h1 a ((h2 a).2 ha)

theorem SameSatakeParametersAE.parF_of_sameSatakeParametersAE {φ φ' : RamanujanSelberg.G K n → ℂ} (h : SameSatakeParametersAE φ φ') {r : LocalCorrespondence.Rec} {v : RamanujanSelberg.Pl K} {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n}
    (hV : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V) : ArtinGalois.Aut.HasFiniteLocalParameter r v φ' V :=
  let ⟨σ, h1, h2⟩ := hV; ⟨σ, h.loc h1, h2⟩

theorem SameSatakeParametersAE.torAll {φ φ' : RamanujanSelberg.G K n → ℂ} (h : SameSatakeParametersAE φ φ') (ht : ArtinGalois.Fam.TorAll φ) : ArtinGalois.Fam.TorAll φ' :=
  fun v a ε r hL V hV => ht v a ε r hL V (h.symm.parF_of_sameSatakeParametersAE hV)

theorem SameSatakeParametersAE.parE_of_sameSatakeParametersAE {φ φ' : RamanujanSelberg.G K n → ℂ} (h : SameSatakeParametersAE φ φ') {e : K →+* ℂ} {P : Multiset (ℤ × ℂ)}
    (hP : ArtinGalois.Fam.HasEmbeddingParameter e φ P) : ArtinGalois.Fam.HasEmbeddingParameter e φ' P := by
  unfold ArtinGalois.Fam.HasEmbeddingParameter ArtinGalois.Aut.HasComplexLocalParameter at hP ⊢
  rw [← h.sp]; exact hP

theorem isCuspForm_of_wChain {A B : Fld} [NumberField A] [NumberField B] {hn : 0 < n} {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G B n → ℂ}
    (hφ : RamanujanSelberg.IsCuspForm φ) (hc : WChain n hn A φ B φ') : RamanujanSelberg.IsCuspForm φ' := by
  cases hc with
  | refl => exact hφ
  | tail h h1 h2 hd hbc hc => exact h2

theorem numberField_of_le {A B : Fld} [NumberField B] (h : A ≤ B) : NumberField A := by
  have : FiniteDimensional ℚ A := FiniteDimensional.of_injective
    (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion_injective h)
  exact ⟨⟩

theorem chain_aux (hI : BaseChangeIsobaricSum) (hs : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hB : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hC : LocalCorrespondence.LLC)
    {A B : Fld} [NumberField A] [IsTotallyComplex A] [NumberField B] (hn : 0 < n)
    {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G B n → ℂ} (hb : IsCuspidalBaseChange₃ φ φ') {M : Fld} (hAM : IsPrimeDegreeGaloisTower A M) :
    IsPrimeDegreeGaloisTower M B → ∀ [NumberField M], ∃ φM : RamanujanSelberg.G M n → ℂ, WChain n hn A φ M φM ∧ IsCuspidalBaseChange₃ φM φ' := by
  induction hAM with
  | refl => intro _ _; exact ⟨φ, WChain.refl, hb⟩
  | @tail M M' hAM hs' ih =>
    intro hM' _
    obtain ⟨h, hd⟩ := hs'
    have : NumberField M := numberField_of_le h
    obtain ⟨φM, hch, hbM⟩ := ih (Relation.ReflTransGen.head ⟨h, hd⟩ hM')
    have : IsTotallyComplex M := by
      let _ : Algebra A M := (IntermediateField.inclusion (le_of_isPrimeDegreeGaloisTower hAM)).toRingHom.toAlgebra
      exact isTotallyComplex_of_algebra A M
    obtain ⟨ψ, hψ, hψ'⟩ := cuspidal_baseChange_of_cuspidal_composite hI hs hB hC h hd hM' hn hbM
    exact ⟨ψ, WChain.tail h hψ.1 hψ.2.1 hd (weakBaseChange_of_baseChange h hn hψ) hch, hψ'⟩

theorem chain_ex (hI : BaseChangeIsobaricSum) (hs : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hB : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hC : LocalCorrespondence.LLC)
    {A B : Fld} [NumberField A] [IsTotallyComplex A] [NumberField B] (hn : 0 < n) (hT : IsPrimeDegreeGaloisTower A B)
    {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G B n → ℂ} (hb : IsCuspidalBaseChange₃ φ φ') :
    ∃ φ'' : RamanujanSelberg.G B n → ℂ, WChain n hn A φ B φ'' ∧ SameSatakeParametersAE φ'' φ' := by
  obtain ⟨ψ, hch, hψ⟩ := chain_aux hI hs hB hC hn hb hT Relation.ReflTransGen.refl
  refine ⟨ψ, hch, hψ.2.2.1, hψ.2.2.2.1, ?_⟩
  filter_upwards [hψ.2.2.2.2, hψ.2.2.1] with u hu ⟨c, hc⟩ a
  obtain ⟨P, hP, e⟩ := lies_ex u
  have key : ∀ a, RamanujanSelberg.Sat u ψ a → RamanujanSelberg.Sat u φ' a := fun a ha => by
    have := hu u 1 a ⟨⟨P, hP, e, e⟩, (pow_one _).symm⟩ ha
    simpa using this
  refine ⟨key a, fun ha => ?_⟩
  rw [sat_uniq hs hC hn ⟨hψ.2.1, hψ.2.2.2.1⟩ ha (key c hc)]
  exact hc

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
