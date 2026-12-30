import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineCharacter.LubinTateCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.CharacterLocalData
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open scoped Matrix
open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.TameCrystallineCharacter
variable {p : ℕ} [Fact p.Prime]

theorem ch1_pull (j' : Qb →+* Ql p) (ψ : Rep p 1) :
    pullbackToLocalGalois j' ψ = SemistableCompatibility.ch1 (fun γ => Matrix.GeneralLinearGroup.det (ψ (res j' γ))) := by
  funext γ
  apply Units.ext
  ext i k; fin_cases i; fin_cases k
  simp [SemistableCompatibility.ch1, PadicHodge.dgL, pullbackToLocalGalois]

theorem gal_mono {k k' : Fld} (h : k ≤ k') {g : AbsGaloisRat} (hg : g ∈ Gal k') : g ∈ Gal k :=
  (mem_fixingSubgroup_iff _).2 fun x hx => (mem_fixingSubgroup_iff _).1 hg x (h hx)

theorem caseA (Mf : Fld) (fd : FiniteDimensional ℚ Mf) (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (j' : Qb →+* Ql p) (hj : Ind j' P) (w : (Qb →+* Ql p) → ℤ)
    (hw : ∀ σ σ' : Qb →+* Ql p, (∀ x ∈ Mf, σ x = σ' x) → w σ = w σ') (ψ : Rep p 1) (hR : IsRep Mf ψ)
    (hpro : ∀ g ∈ Gal Mf, ‖(ψ g).val 0 0 - 1‖ < 1)
    (hF : ∃ F' : Fld, Mf ≤ F' ∧ FiniteDimensional ℚ F' ∧
      Nat.Coprime ((Ine P ⊓ Gal F').relIndex (Ine P ⊓ Gal Mf)) p ∧
      IsCrystallineRep (localGaloisSubgroup j' F' P) (pullbackToLocalGalois j' ψ) ∧
      ∀ γ : Γ p, HasHodgeTateWeightMultiset (localGaloisSubgroup j' Mf P) (pullbackToLocalGalois j' ψ) γ {-(w ((γ : Ql p →+* Ql p).comp j'))})
    (hK : ∀ ζ : Ql p, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → (∀ γ ∈ localGaloisSubgroup j' Mf P, γ ζ = ζ) → ∀ Sg : Finset (Γ p),
      (∀ γ : Γ p, ∃ γ' ∈ Sg, γ'⁻¹ * γ ∈ localGaloisSubgroup j' Mf P) →
      (∀ γ ∈ Sg, ∀ γ' ∈ Sg, γ'⁻¹ * γ ∈ localGaloisSubgroup j' Mf P → γ = γ') →
        ∏ γ ∈ Sg, (γ ζ) ^ (w ((γ : Ql p →+* Ql p).comp j')) = 1) :
    IsCrystallineRep (localGaloisSubgroup j' Mf P) (pullbackToLocalGalois j' ψ) := by
  obtain ⟨F', hMF, fdF, hcop, hcr, hT⟩ := hF
  obtain ⟨χ, hχ, hχT, hχn⟩ := lt_ex Mf fd P hP hp j' hj w hw hK
  have T := PadicHodge.trans p
  rw [ch1_pull] at hcr hT ⊢
  have rng : ∀ γ : Γ p, res j' γ ∈ DecompositionGroupAt P := fun γ => by
    show PadicHodge.res j' γ ∈ CharactersWithLocalConditions.Dec P
    rw [← T.range P j' hj]; exact ⟨γ, rfl⟩
  let I : Subgroup (Γ p) := (Ine P).comap (res j')
  have eI : ∀ (k : Fld), I ⊓ localGaloisSubgroup j' k P = (Ine P ⊓ Gal k).comap (res j') := fun k => by
    ext γ
    simp only [I, Subgroup.mem_inf, Subgroup.mem_comap]
    show res j' γ ∈ Ine P ∧ (res j' γ ∈ DecompositionGroupAt P ∧ res j' γ ∈ Gal k) ↔ _
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, rng γ, h.2⟩⟩
  have hidx : Nat.Coprime ((I ⊓ localGaloisSubgroup j' F' P).relIndex (I ⊓ localGaloisSubgroup j' Mf P)) p := by
    rw [eI, eI, Subgroup.relIndex_comap, Subgroup.map_comap_eq]
    have : (res j').range ⊓ (Ine P ⊓ Gal Mf) = Ine P ⊓ Gal Mf := by
      show (PadicHodge.res j').range ⊓ (CharactersWithLocalConditions.Ine P ⊓ CharactersWithLocalConditions.Gal Mf) = CharactersWithLocalConditions.Ine P ⊓ CharactersWithLocalConditions.Gal Mf
      rw [T.range P j' hj]
      exact inf_eq_right.2 (le_trans inf_le_left (Ideal.inertia_le_stabilizer (M := AbsGaloisRat) P))
    rw [this]; exact hcop
  have hr : PadicHodge.IsRepL (localGaloisSubgroup j' Mf P) (pullbackToLocalGalois j' ψ) :=
    ⟨(T.op P j' Mf hj fd).1, fun a ha b hb => by
      show ψ (res j' (a * b)) = ψ (res j' a) * ψ (res j' b)
      rw [map_mul]; exact hR.1 _ ha.2 _ hb.2,
     hR.2.comp (T.inj j').2.1.continuousOn fun γ hγ => hγ.2⟩
  rw [ch1_pull] at hr
  refine crys_of_tame (localGaloisSubgroup j' Mf P) (localGaloisSubgroup j' F' P) I _ χ
    (fun γ hγ => ⟨hγ.1, gal_mono hMF hγ.2⟩) (fun g => T.ine P j' g hj) hidx hr hcr hχ
    (fun γ => ⟨_, hT γ, hχT γ⟩) (fun g hg hd => ?_) hχn
  have := hpro (res j' g) hg.2
  simpa [Matrix.det_fin_one] using this

theorem agree_sqrt {a : ℚ} (σ σ' : Qb →+* Ql p) (h : σ (ArtinGalois.Data.sq a) = σ' (ArtinGalois.Data.sq a)) :
    ∀ x ∈ ArtinGalois.Data.sqrtF a, σ x = σ' x := by
  intro x hx
  unfold ArtinGalois.Data.sqrtF at hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) x).1 hx
  have e1 : ∀ q : Polynomial ℚ, σ (Polynomial.aeval (ArtinGalois.Data.sq a) q) = σ' (Polynomial.aeval (ArtinGalois.Data.sq a) q) :=
    fun q => by
      calc σ (Polynomial.aeval (ArtinGalois.Data.sq a) q) = σ.toRatAlgHom (Polynomial.aeval (ArtinGalois.Data.sq a) q) := rfl
        _ = Polynomial.aeval (σ.toRatAlgHom (ArtinGalois.Data.sq a)) q := (Polynomial.aeval_algHom_apply _ _ _).symm
        _ = Polynomial.aeval (σ'.toRatAlgHom (ArtinGalois.Data.sq a)) q := by
          rw [show σ.toRatAlgHom (ArtinGalois.Data.sq a) = σ'.toRatAlgHom (ArtinGalois.Data.sq a) from h]
        _ = σ'.toRatAlgHom (Polynomial.aeval (ArtinGalois.Data.sq a) q) := Polynomial.aeval_algHom_apply _ _ _
        _ = σ' (Polynomial.aeval (ArtinGalois.Data.sq a) q) := rfl
  rw [map_div₀, map_div₀, e1, e1]

theorem other_agree {E : Fld} (hE : ∃ a : ℚ, a < 0 ∧ E = sqrtF a ∧ ¬ ∃ b : ℚ, b ^ 2 = a)
    (j j' : Qb →+* Ql p) (c : AbsGaloisRat) (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hn : ¬ ∀ x ∈ E, j' x = j x) :
    ∀ x ∈ E, (j'.comp (c : Qb →+* Qb)) x = j x := by
  obtain ⟨a, ha, rfl, -⟩ := hE
  have s2 : ∀ σ : Qb →+* Ql p, σ (ArtinGalois.Data.sq a) ^ 2 = algebraMap ℚ (Ql p) a := fun σ => by
    rw [← map_pow, ArtinGaloisProofs.DihedralCharacterConstruction.sq_sq, RingHom.map_rat_algebraMap]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((s2 j').trans (s2 j).symm) with h | h
  · exact absurd (agree_sqrt j' j h) hn
  · refine agree_sqrt _ j ?_
    show j' (c (ArtinGalois.Data.sq a)) = j (ArtinGalois.Data.sq a)
    rw [(ArtinGaloisProofs.DihedralCharacterConstruction.cc_sq hc).2 ha, map_neg, h, neg_neg]

theorem res_conj (j' : Qb →+* Ql p) (c : AbsGaloisRat) (γ : Γ p) :
    res (j'.comp (c : Qb →+* Qb)) γ = c⁻¹ * res j' γ * c := by
  apply AlgEquiv.ext; intro x
  apply (j'.comp (c : Qb →+* Qb)).injective
  have key : ∀ y, c (c⁻¹ y) = y := fun y => by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  calc (j'.comp (c : Qb →+* Qb)) (res (j'.comp (c : Qb →+* Qb)) γ x) = γ ((j'.comp (c : Qb →+* Qb)) x) :=
        PadicHodge.res_spec _ γ x
    _ = γ (j' (c x)) := rfl
    _ = j' (res j' γ (c x)) := (PadicHodge.res_spec j' γ (c x)).symm
    _ = (j'.comp (c : Qb →+* Qb)) ((c⁻¹ * res j' γ * c) x) := by
        show _ = j' (c ((c⁻¹ * res j' γ * c) x))
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, key]

theorem conj_gal {Mf : Fld} (hCM : IsCMSubfield Mf) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (g : AbsGaloisRat) :
    c⁻¹ * g * c ∈ Gal Mf ↔ g ∈ Gal Mf := by
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (ArtinGaloisProofs.DihedralCharacterConstruction.cc_sq_cc hc)
  have cc : ∀ y, c (c y) = y := fun y => by rw [← AlgEquiv.mul_apply, ArtinGaloisProofs.DihedralCharacterConstruction.cc_sq_cc hc]; rfl
  rw [ci]
  constructor
  · intro h
    refine (mem_fixingSubgroup_iff _).2 fun x hx => ?_
    have := (mem_fixingSubgroup_iff _).1 h (c x) (hCM.2.1 c hc x hx)
    change c (g (c (c x))) = c x at this
    rw [cc] at this
    have := congrArg c this
    rwa [cc, cc] at this
  · intro h
    refine (mem_fixingSubgroup_iff _).2 fun x hx => ?_
    change c (g (c x)) = x
    rw [show g (c x) = c x from (mem_fixingSubgroup_iff _).1 h (c x) (hCM.2.1 c hc x hx), cc]

theorem main (h : ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven) : ArtinGalois.BNodes12.CrystallineCharacterUniqueGeSeven := by
  unfold ArtinGalois.BNodes12.CrystallineCharacterUniqueGeSeven LemmaB1_2'
  intro p _ E j h7 hE hs Mf hEM fd hCM hU w hw hKR
  have h' := h p E j h7
  unfold LemmaB1_2 at h'
  obtain ⟨ψ, hB⟩ := h' hE hs Mf hEM fd hCM hU w hw
  refine ⟨ψ, hB, fun P hO j' hj' => ?_⟩
  have cA : ∀ P', Over p P' → ∀ j'' : Qb →+* Ql p, Ind j'' P' → (∀ x ∈ E, j'' x = j x) →
      IsCrystallineRep (localGaloisSubgroup j'' Mf P') (pullbackToLocalGalois j'' ψ) := fun P' hO' j'' hj'' hA =>
    caseA Mf fd P' hO'.1 hO'.2 j'' hj'' w hw ψ hB.1 hB.2.1 (hB.2.2.2.2 P' hO' j'' hj'' hA)
      (fun ζ hm hfix Sg h1 h2 => hKR P' hO' j'' hj'' hA Sg h1 h2 ζ hm hfix)
  by_cases hA : ∀ x ∈ E, j' x = j x
  · exact cA P hO j' hj' hA
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.DihedralCharacterConstruction.exists_cc
  have hA'' := other_agree hE j j' c hc hA
  obtain ⟨P'', hM, hp'', hI''⟩ := (PadicHodge.trans p).ind (j'.comp (c : Qb →+* Qb))
  have cr := cA P'' ⟨hM, hp''⟩ _ hI'' hA''
  have hsub : localGaloisSubgroup (j'.comp (c : Qb →+* Qb)) Mf P'' = localGaloisSubgroup j' Mf P := by
    show PadicHodge.localGaloisComap (j'.comp (c : Qb →+* Qb)) Mf P'' = PadicHodge.localGaloisComap j' Mf P
    rw [((PadicHodge.trans p).op P'' _ Mf hI'' fd).2.1, ((PadicHodge.trans p).op P j' Mf hj' fd).2.1]
    ext γ
    simp only [Subgroup.mem_comap]
    have rc : PadicHodge.res (j'.comp (c : Qb →+* Qb)) γ = c⁻¹ * PadicHodge.res j' γ * c := res_conj j' c γ
    rw [rc]
    exact conj_gal hCM hc _
  rw [hsub] at cr
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (ArtinGaloisProofs.DihedralCharacterConstruction.cc_sq_cc hc)
  have hd : ∀ g ∈ localGaloisSubgroup j' Mf P, (pullbackToLocalGalois j' ψ g).val = (pullbackToLocalGalois (j'.comp (c : Qb →+* Qb)) ψ g)⁻¹.valᵀ := by
    intro g hg
    have e1 : pullbackToLocalGalois (j'.comp (c : Qb →+* Qb)) ψ g = (pullbackToLocalGalois j' ψ g)⁻¹ := by
      show ψ (res (j'.comp (c : Qb →+* Qb)) g) = (ψ (res j' g))⁻¹
      rw [res_conj, ci]
      exact hB.2.2.2.1 c hc (res j' g) hg.2
    rw [e1, inv_inv]
    ext i k; fin_cases i; fin_cases k; rfl
  exact ((PadicHodge.local_admissibility_laws p).dual 1 _ _ _ hd).1 cr

end ArtinGaloisProofs.TameCrystallineCharacter
