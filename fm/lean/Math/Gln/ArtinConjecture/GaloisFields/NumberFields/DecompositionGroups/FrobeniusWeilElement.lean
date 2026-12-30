import Gln.ArtinConjecture.GaloisFields.NumberFields.DecompositionGroups.AlgebraicClosurePlace
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField DworkFamily.St
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.decLayer

variable {F : Fld} [NumberField F]

theorem frob_ex (P : Ideal CharactersWithLocalConditions.Zb) [P.IsMaximal] (hne : P.under (𝓞 F) ≠ ⊥) : ∃ φ, CharactersWithLocalConditions.IsFrob F P φ := by
  have : Finite (𝓞 F ⧸ P.under (𝓞 F)) := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  let _ := Fintype.ofFinite (𝓞 F ⧸ P.under (𝓞 F))
  haveI : (P.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under _ P
  letI := Ideal.Quotient.field (P.under (𝓞 F))
  letI := Ideal.Quotient.field P
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ P.under (𝓞 F)) (CharactersWithLocalConditions.Zb ⧸ P)
  obtain ⟨g, hg, -, h⟩ := CharactersWithLocalConditions.surj_res F P σ.toRingEquiv (fun a => σ.commutes (Ideal.Quotient.mk _ a))
  refine ⟨g, hg, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, h, map_pow, Nat.card_eq_fintype_card]
  rfl

theorem img_frob {u : RamanujanSelberg.Pl F} {i : Qb →+* (lf u).Kb} (hi : RegularReciprocity.St.Over u i) (φ : AbsGaloisRat)
    (hφ : CharactersWithLocalConditions.IsFrob F (AlgebraicClosurePlaceIdeal u i) φ) : ∃ w : (lf u).W, RegularReciprocity.St.IsWeilGroupImage i w φ := by
  haveI := PZ_isMaximal hi
  let pt : WeilDeligneTheory.Pt := ⟨F, inferInstance, u, AlgebraicClosurePlaceIdeal u i, PZ_isMaximal hi, PZ_under_eq_asIdeal hi⟩
  have hpre : LocalCorrespondence.Pre (lf u) pt (RingEquiv.refl _) i :=
    ⟨LocalCorrespondence.model_aux_statement_holds (lf u) (lf u) (RingEquiv.refl _) continuous_id, fun a => hi a, fun z => Iff.rfl⟩
  obtain ⟨θ, hθ, -⟩ := LocalCorrespondence.Fin0.dw3 (lf u) pt (RingEquiv.refl _) i hpre
  have hmem : φ ∈ pt.W := Subgroup.subset_closure hφ
  refine ⟨θ.symm ⟨φ, hmem⟩, fun z => ?_⟩
  have := hθ (θ.symm ⟨φ, hmem⟩) z
  rwa [MulEquiv.apply_symm_apply] at this

theorem inertia_one' {M : Fld} [NumberField M] (hFM : F ≤ M) (P : Ideal CharactersWithLocalConditions.Zb) [P.IsMaximal]
    (hne : P.under (𝓞 F) ≠ ⊥) (φ : AbsGaloisRat) (hφ : CharactersWithLocalConditions.IsFrob F P φ) (hφM : φ ∈ Gal M) :
    letI := ArtinGalois.alg hFM; (P.under (𝓞 M)).inertiaDeg (𝓞 F) = 1 := by
  letI := ArtinGalois.alg hFM
  have hp : (P.under (𝓞 M)).under (𝓞 F) = P.under (𝓞 F) := by ext a; exact Iff.rfl
  haveI hw : (P.under (𝓞 M)).IsMaximal := Ideal.IsMaximal.under (𝓞 M) P
  haveI hpm : ((P.under (𝓞 M)).under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under (𝓞 F) (P.under (𝓞 M))
  rw [Ideal.inertiaDeg_eq_of_isMaximal ((P.under (𝓞 M)).under (𝓞 F)) (P.under (𝓞 M))]
  let _ := Ideal.Quotient.field ((P.under (𝓞 M)).under (𝓞 F))
  let _ := Ideal.Quotient.field (P.under (𝓞 M))
  have hfin : Finite (𝓞 F ⧸ (P.under (𝓞 M)).under (𝓞 F)) := hp ▸ Ideal.finiteQuotientOfFreeOfNeBot _ hne
  let _ := Fintype.ofFinite (𝓞 F ⧸ (P.under (𝓞 M)).under (𝓞 F))
  have hcard : Fintype.card (𝓞 F ⧸ (P.under (𝓞 M)).under (𝓞 F)) = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) := by
    rw [← Nat.card_eq_fintype_card, hp]
  refine le_antisymm (finrank_le_one (1 : 𝓞 M ⧸ P.under (𝓞 M)) fun y => ?_) Module.finrank_pos
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hb : b ^ Nat.card (𝓞 F ⧸ P.under (𝓞 F)) - b ∈ P.under (𝓞 M) := by
    have h1 := hφ.2 (algebraMap (𝓞 M) CharactersWithLocalConditions.Zb b)
    rw [CharactersWithLocalConditions.smul_alg hφM] at h1
    show algebraMap (𝓞 M) CharactersWithLocalConditions.Zb (b ^ _ - b) ∈ P
    rw [map_sub, map_pow]
    have := P.neg_mem h1
    rwa [neg_sub] at this
  have hy : (Ideal.Quotient.mk (P.under (𝓞 M)) b) ^ Fintype.card (𝓞 F ⧸ (P.under (𝓞 M)).under (𝓞 F)) =
      Ideal.Quotient.mk (P.under (𝓞 M)) b := by
    rw [hcard, ← map_pow, Ideal.Quotient.eq]; exact hb
  obtain ⟨a, ha⟩ := mem_range_of_pow _ hy
  exact ⟨a, by rw [Algebra.smul_def, mul_one]; exact ha⟩

theorem ram_one' {M L : Fld} [NumberField M] [NumberField L] (hFM : F ≤ M) (hML : M ≤ L) (h : F ≤ L)
    (u : RamanujanSelberg.Pl F) (hu : ArtinGalois.BrauerParameterFamilies.UnrIn F L h u) (P : Ideal CharactersWithLocalConditions.Zb) [P.IsMaximal]
    (hPu : P.under (𝓞 F) = u.asIdeal) :
    letI := ArtinGalois.alg hFM; (P.under (𝓞 M)).ramificationIdx (𝓞 F) = 1 := by
  letI i1 := ArtinGalois.alg hFM
  letI i2 := ArtinGalois.alg hML
  letI i3 := ArtinGalois.alg h
  haveI : IsScalarTower (𝓞 F) (𝓞 M) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : (P.under (𝓞 L)).LiesOver (P.under (𝓞 M)) := ⟨by ext a; exact Iff.rfl⟩
  have ht := Ideal.ramificationIdx_tower (R := 𝓞 F) (P.under (𝓞 M)) (P.under (𝓞 L))
  haveI : (P.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under _ P
  have hQF : (P.under (𝓞 L)).under (𝓞 F) = u.asIdeal := by
    rw [← hPu]; ext a; exact Iff.rfl
  haveI : (P.under (𝓞 L)).LiesOver u.asIdeal := ⟨hQF.symm⟩
  have hne : P.under (𝓞 L) ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot _
  have hQ : (P.under (𝓞 L)).ramificationIdx (𝓞 F) = 1 := hu ⟨P.under (𝓞 L), inferInstance, hne⟩ hQF
  rw [hQ] at ht
  exact Nat.eq_one_of_mul_eq_one_right ht.symm

theorem deg1 {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K)
    (v : RamanujanSelberg.Pl F) (hv : w.under (𝓞 F) = v) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (hf : w.asIdeal.inertiaDeg (𝓞 F) = 1) (e : LocalCorrespondence.Ext (lf v) (lf w)) (ho : e.Over) :
    Function.Surjective e.f ∧ (lf v).q = (lf w).q := by
  subst hv
  exact ⟨ArtinGaloisProofs.e_s1.surj w he hf e ho, by rw [(ArtinGaloisProofs.e_deg.deg_eq w e ho).2, hf, pow_one]⟩

end ArtinGaloisProofs.decLayer
