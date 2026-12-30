import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.BaseChangeOfWeak
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open ArtinGalois.Fam (HasEmbeddingParameter BaseChangeLocallyExact IsCuspidalBaseChange₃ mkF)

theorem mem_gal {A : Fld} {g : AbsGaloisRat} : g ∈ Gal A ↔ ∀ x ∈ A, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff A g

set_option synthInstance.maxHeartbeats 100000 in
theorem cycExt_of_step {A B : Fld} [NumberField A] [NumberField B] (h : A ≤ B)
    (hd : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      FiniteDimensional A B ∧ IsGalois A B ∧ (Module.finrank A B).Prime) :
    ∃ (l : ℕ) (σ : AbsGaloisRat), l.Prime ∧ ArtinGalois.Data.CycExt l A B ∧ σ ∈ Gal A ∧ σ ∉ Gal B := by
  let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨hf, hg, hp⟩ := hd
  have : IsScalarTower ℚ A B := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rfl)
  have : IsScalarTower A B Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Fact (Module.finrank A B).Prime := ⟨hp⟩
  have hc : IsCyclic (B ≃ₐ[A] B) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank A B)
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := B ≃ₐ[A] B)
  obtain ⟨s', hs'⟩ : ∃ s' : Qb ≃ₐ[A] Qb, ∀ x : B, s' (x : Qb) = (s x : Qb) :=
    ⟨s.liftNormal Qb, fun x => s.liftNormal_commutes Qb x⟩
  let σ : AbsGaloisRat := s'.restrictScalars ℚ
  have hσ : ∀ x : B, σ (x : Qb) = (s x : Qb) := hs'
  have hσA : σ ∈ Gal A := mem_gal.2 fun x hx => s'.commutes ⟨x, hx⟩
  have res : ∀ g ∈ Gal A, ∃ t : B ≃ₐ[A] B, ∀ x : B, g (x : Qb) = (t x : Qb) := by
    intro g hg
    let g' : Qb ≃ₐ[A] Qb := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => mem_gal.1 hg x.1 x.2
    exact ⟨g'.restrictNormal B, fun x => (g'.restrictNormal_commutes B x).symm⟩
  refine ⟨Module.finrank A B, σ, hp, ⟨h, inferInstanceAs (FiniteDimensional ℚ B), ?_, ?_, σ, hσA, ?_⟩, hσA, ?_⟩
  · rw [mul_comm]; exact (Module.finrank_mul_finrank ℚ A B).symm
  · intro g hg x hx
    obtain ⟨t, ht⟩ := res g hg
    exact ht ⟨x, hx⟩ ▸ (t ⟨x, hx⟩).2
  · intro g hg
    obtain ⟨t, ht⟩ := res g hg
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers (x := s)).2 (hs t)
    refine ⟨k, fun x hx => ?_⟩
    have key : ∀ (m : ℕ) (y : B), (σ ^ m) (y : Qb) = ((s ^ m) y : Qb) := by
      intro m
      induction m with
      | zero => intro y; rfl
      | succ m ih =>
        intro y
        rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ, ih]
    exact (ht ⟨x, hx⟩).trans ((key k ⟨x, hx⟩).trans (by rw [← hk])).symm
  · intro hB
    have h1 : s = 1 := AlgEquiv.ext fun x => Subtype.ext ((hσ x).symm.trans (mem_gal.1 hB x.1 x.2))
    have hsub : Subsingleton (B ≃ₐ[A] B) := ⟨fun a b => by
      have ha := hs a; have hb := hs b
      rw [h1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at ha hb
      rw [ha, hb]⟩
    have := IsGalois.card_aut_eq_finrank A B
    rw [Nat.card_of_subsingleton (1 : B ≃ₐ[A] B)] at this
    exact hp.one_lt.ne this

set_option synthInstance.maxHeartbeats 100000 in
theorem eta_of_step {A B : Fld} [NumberField A] [NumberField B] (h : A ≤ B)
    (hd : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      FiniteDimensional A B ∧ IsGalois A B ∧ (Module.finrank A B).Prime) :
    ∃ η : Gal A →* ℂˣ, ∀ g : Gal A, η g = 1 ↔ g.1 ∈ Gal B := by
  let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨hf, hg, hp⟩ := hd
  have : IsScalarTower A B Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Fact (Module.finrank A B).Prime := ⟨hp⟩
  have : NeZero (Module.finrank A B) := ⟨hp.ne_zero⟩
  have hc : IsCyclic (B ≃ₐ[A] B) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank A B)
  let E : (B ≃ₐ[A] B) ≃* rootsOfUnity (Module.finrank A B) ℂ := mulEquivOfCyclicCardEq (by
    rw [IsGalois.card_aut_eq_finrank, Complex.card_rootsOfUnity])
  let r : Gal A →* (B ≃ₐ[A] B) :=
    (AlgEquiv.restrictNormalHom B).comp (IntermediateField.fixingSubgroupEquiv A).toMonoidHom
  refine ⟨(rootsOfUnity (Module.finrank A B) ℂ).subtype.comp (E.toMonoidHom.comp r), fun g => ?_⟩
  have he : ∀ x : B, ((r g x : B) : Qb) = g.1 (x : Qb) := fun x =>
    AlgEquiv.restrictNormal_commutes (IntermediateField.fixingSubgroupEquiv A g) B x
  constructor
  · intro hg1
    have h1 : r g = 1 := E.injective (Subtype.ext (hg1.trans (by rw [map_one]; rfl)))
    refine mem_gal.2 fun x hx => ?_
    rw [← he ⟨x, hx⟩, h1]
    rfl
  · intro hB
    have h1 : r g = 1 := AlgEquiv.ext fun x => Subtype.ext ((he x).trans (mem_gal.1 hB x.1 x.2))
    show ((E (r g) : rootsOfUnity (Module.finrank A B) ℂ) : ℂˣ) = 1
    rw [h1, map_one]
    rfl

theorem par_step (hI : BaseChangeLocallyExact) {A B : Fld} [NumberField A] [NumberField B] [IsTotallyComplex A] (h : A ≤ B)
    {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G B n → ℂ} (h1 : RamanujanSelberg.IsCuspForm φ) (h2 : RamanujanSelberg.IsCuspForm φ')
    (hd : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      FiniteDimensional A B ∧ IsGalois A B ∧ (Module.finrank A B).Prime)
    (hbc : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ArtinGalois.Aut.WeakBC (mkF hn φ h1) ⟨1, fun _ => mkF hn φ' h2, fun _ => 0⟩)
    (e' : B →+* ℂ) (P : Multiset (ℤ × ℂ)) : HasEmbeddingParameter (ArtinGalois.Fam.rs h e') φ P ↔ HasEmbeddingParameter e' φ' P := by
  obtain ⟨l, σ, hl, hC, hσ, hσ'⟩ := cycExt_of_step h hd
  obtain ⟨η, hη⟩ := eta_of_step h hd
  exact ((hI A B h l σ η hl hC hσ hσ' hη n).1 φ φ'
    (baseChange_of_weakBaseChange h hn h1 h2 (sph_of_weak h hn h1 h2 hbc) hbc)).2 e' P

theorem le_of_wChain {n : ℕ} {hn : 0 < n} {K K' : Fld} [NumberField K] [NumberField K']
    {φ : RamanujanSelberg.G K n → ℂ} {φ' : RamanujanSelberg.G K' n → ℂ} (hc : WChain n hn K φ K' φ') : K ≤ K' := by
  induction hc with
  | refl => exact le_rfl
  | tail h _ _ _ _ _ ih => exact ih.trans h

theorem par_chain (hI : BaseChangeLocallyExact) {n : ℕ} {hn : 0 < n} {K K' : Fld} [NumberField K] [NumberField K']
    [IsTotallyComplex K] {φ : RamanujanSelberg.G K n → ℂ} {φ' : RamanujanSelberg.G K' n → ℂ} (hc : WChain n hn K φ K' φ')
    (hK : K ≤ K') (e' : K' →+* ℂ) (P : Multiset (ℤ × ℂ)) :
    HasEmbeddingParameter (ArtinGalois.Fam.rs hK e') φ P ↔ HasEmbeddingParameter e' φ' P := by
  induction hc generalizing P with
  | refl => exact Iff.rfl
  | @tail K1 K2 _ _ φ1 φ2 h h1 h2 hd hbc hc ih =>
    have hK1 := le_of_wChain hc
    have : IsTotallyComplex K1 := by
      let _ : Algebra K K1 := (IntermediateField.inclusion hK1).toRingHom.toAlgebra
      exact isTotallyComplex_of_algebra K K1
    exact (ih hK1 (ArtinGalois.Fam.rs h e') P).trans (par_step hI h hn h1 h2 hd hbc e' P)

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
