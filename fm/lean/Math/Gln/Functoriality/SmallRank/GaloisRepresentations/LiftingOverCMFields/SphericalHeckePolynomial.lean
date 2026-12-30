import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.FrobeniusStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching
namespace PrimesOverSamePlace
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F]

theorem hs_form (s : Multiset ℂ) (c q : ℂ) (hc : s.card = 2) (hp : s.prod = 1) (hq : c * c = q) :
    (s.map fun α => X - C (c * α)).prod = X ^ 2 + C (-(c * s.sum)) * X + C q := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 hc
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton] at hp ⊢
  have e : q = c * a * (c * b) := by rw [← hq]; linear_combination (-c * c) * hp
  rw [e]
  simp only [C_mul, C_add, C_neg]
  ring

theorem one_loc (K : Type) [Field K] [NumberField K] (v : AdelicSymplecticBasics.Pl K) : (AutomorphicRepresentationsGL.Hecke.one K).loc v = 1 := by
  ext x; rw [AutomorphicRepresentationsGL.Hecke.loc_apply]; rfl

theorem hp2_form (π : AutomorphicRepresentationsGL.Cusp F (Fin 2)) (cc : π.IsCC (AutomorphicRepresentationsGL.Hecke.one F)) {P : Ideal Zb} (hP : P.IsMaximal)
    (s : PolarisedDeformation.Sph π P) : ∃ t : ℂ, TotallyRealModularity.hp2 π P hP = X ^ 2 + C t * X + C (GaloisComparison.qq F P : ℂ) := by
  obtain ⟨_, s⟩ := s
  have hp := TotallyRealModularity.NumberFieldModelTransfer.prod_one π cc _ s (one_loc _ _)
  refine ⟨_, hs_form _ ((√(GaloisComparison.qq F P) : ℝ) : ℂ) _ (TotallyRealModularity.Se.sat_card π _ s) hp ?_⟩
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)

theorem frob_poly {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} (cc : π.IsCC (AutomorphicRepresentationsGL.Hecke.one F))
    {P : Ideal Zb} (hP : P.IsMaximal) (s : PolarisedDeformation.Sph π P) (hl : (l : Zb) ∉ P)
    (hd : ∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1) {φ : G} (f : IsFrob F P φ)
    (ht : ι (gen R φ⁻¹).val.trace = -(TotallyRealModularity.hp2 π P hP).coeff 1) :
    (gen R φ⁻¹).val.charpoly.map ι.toRingHom = TotallyRealModularity.hp2 π P hP := by
  obtain ⟨t, e⟩ := hp2_form π cc hP s
  rw [e] at ht ⊢
  have h1 : (X ^ 2 + C t * X + C (GaloisComparison.qq F P : ℂ) : ℂ[X]).coeff 1 = t := by
    simp [coeff_C]
  rw [h1] at ht
  rw [Matrix.charpoly_fin_two, RankTwoModularityLifting.UnitaryGaloisTrace.det_frob hd hP hl f]
  simp [ht]

theorem cg_res {ι : Ql l ≃+* ℂ} {B : Finset ℕ} {U : Set (Ideal Zb)} {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {ρb : Rep 2 (kl l)}
    (cg : ModularityOverCMFields.HeckeCongruentResidual ι B U π ρb) {P : Ideal Zb} (hP : P.IsMaximal) (c : ModularityOverCMFields.Cmp l F B U P) {φ : G} (f : IsFrob F P φ) :
    ∃ o : Ol l, ι (o : Ql l) = -(TotallyRealModularity.hp2 π P hP).coeff 1 ∧ residue (Ol l) o = (ρb φ⁻¹).val.trace := by
  obtain ⟨H, h1, h2⟩ := cg P hP c φ f
  refine ⟨-H.coeff 1, ?_, ?_⟩
  · rw [← h1]; simp [coeff_map]
  · have := congrArg (fun p => p.coeff 1) h2
    simp only [coeff_map, Matrix.charpoly_fin_two] at this
    simp [coeff_C] at this
    rw [map_neg, this, neg_neg]

theorem ex_u {ι : Ql l ≃+* ℂ} {B : Finset ℕ} {U : Set (Ideal Zb)} {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {ρb : Rep 2 (kl l)}
    (cg : ModularityOverCMFields.HeckeCongruentResidual ι B U π ρb) : ∃ u : HeckePolynomialComparisonPlaces l F B U → Ol l,
      (∀ w P (h : TameTaylorWilesSystems.Ov w.1 P), ι (u w : Ql l) = -(TotallyRealModularity.hp2 π P h.1).coeff 1) ∧
      ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → residue (Ol l) (u w) = (ρb φ⁻¹).val.trace := by
  suffices h : ∀ w : HeckePolynomialComparisonPlaces l F B U, ∃ x : Ol l, (∀ P (h : TameTaylorWilesSystems.Ov w.1 P), ι (x : Ql l) = -(TotallyRealModularity.hp2 π P h.1).coeff 1) ∧
      ∀ P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → residue (Ol l) x = (ρb φ⁻¹).val.trace by
    obtain ⟨u, hu⟩ := Classical.skolem.1 h
    exact ⟨u, fun w => (hu w).1, fun w => (hu w).2⟩
  intro w
  obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
  have := o.1
  obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
  obtain ⟨x, e, -⟩ := cg_res cg o.1 (w.2 P o) f
  refine ⟨x, fun P' o' => ?_, fun P' φ' o' f' => ?_⟩
  · rw [e, hecke_polynomial_eq_of_over_same_place π o.1 o'.1 o o']
  · obtain ⟨y, e', r⟩ := cg_res cg o'.1 (w.2 P' o') f'
    rw [← hecke_polynomial_eq_of_over_same_place π o.1 o'.1 o o', ← e] at e'
    rwa [Subtype.ext (ι.injective e') ] at r

theorem close {E : Cf l} {o : Ol l} {a : OE E} (h : residue (Ol l) o = rs E a) : ‖(o : Ql l) - (a : Ql l)‖ < 1 := by
  have ha : (a : Ql l) ∈ Ol l := (mem_coefficientRing_iff.1 a.2).2
  have e : rs E a = residue (Ol l) ⟨a, ha⟩ := rfl
  have : residue (Ol l) (o - ⟨a, ha⟩) = 0 := by rw [map_sub, h, e, sub_self]
  have h2 : ((o - ⟨a, ha⟩ : Ol l) : Ql l) = (o : Ql l) - (a : Ql l) := rfl
  rw [← h2]
  exact res_eq_zero.1 this

theorem gen_tr (R : Rep 2 (Ol l)) (g : G) : (gen R g).val.trace = (((R g).val.trace : Ol l) : Ql l) := by
  simp [gen, Matrix.trace_fin_two]

theorem red_tr (R : Rep 2 (Ol l)) (g : G) : (red R g).val.trace = residue (Ol l) (R g).val.trace := by
  simp [red, Matrix.trace_fin_two]

theorem ex_over {K : Fld} (fK : FiniteDimensional ℚ K) {R : Rep 2 (Ol l)} (rep : IsRep (Gal K) R) (E₁ : Cf l)
    (h₁ : FiniteDimensional ℚ_[l] E₁) : ∃ E : Cf l, E₁ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ Over E (Gal K) (red R) := by
  have hom := rep.1.red
  have sm := PolarisedDeformation.th2.sm_red_of_isRep rep
  have img := PolarisedDeformation.th2.fin_img fK hom sm
  let s : Set (kl l) := ⋃ M ∈ red R '' (Gal K : Set G), Set.range (fun p : Fin 2 × Fin 2 => M.val p.1 p.2)
  have hs : s.Finite := img.biUnion fun M _ => Set.finite_range _
  obtain ⟨E, le, fE, -, sub⟩ := PolarisedDeformation.th2.exE E₁ h₁ ∅ (by simp) s hs
  exact ⟨E, le, fE, hom, sm, fun g hg i j => RingHom.mem_range.2
    (sub (Set.mem_iUnion₂.2 ⟨red R g, ⟨g, hg, rfl⟩, ⟨(i, j), rfl⟩⟩))⟩

theorem prime_ne₂ {E : Cf l} {D : Finset (TameTaylorWilesSystems.Pl F)} {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
    {Y : PGL2IwahoriSystem (OE E) D 1 I ϖ} {m : Ideal (MvPolynomial I (OE E))} {u : I → Ql l} {j : ℕ}
    (h : EigensystemOccursBounded (fun j r => Y.PrimaryCohomologyAnnihilator₂ m (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j) :
    PrimaryPart m (Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E)) j) ≠ ⊥ := fun hb => by
  have key : ∀ 𝔟 : Ideal (OE E), 𝔟 = maximalIdealExtension₂ E (OE E) → PrimaryPart m (Y.H (OE E ⧸ 𝔟) j) = ⊥ := by
    rintro _ rfl; exact hb
  obtain ⟨b, b1, hb'⟩ := h
  have := hb' 1 1 fun x hx => by
    rw [key _ (pow_one _)] at hx
    rw [(Submodule.mem_bot _).1 hx, smul_zero]
  simp at this
  linarith

theorem uEig_of_over_same_place {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {w : TameTaylorWilesSystems.Pl F} {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal)
    (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') {c : ℂ} (h : ModularityOverCMFields.UEig π P hP c) : ModularityOverCMFields.UEig π P' hP' c := by
  unfold ModularityOverCMFields.UEig at h ⊢
  rw [TameTaylorWilesSystems.S1.place_eq_of_over o hP] at h
  rwa [TameTaylorWilesSystems.S1.place_eq_of_over o' hP']

end PrimesOverSamePlace
end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DerivedPatching
namespace PrimesOverSamePlace
theorem inv_gal {l : ℕ} {F : Fld} {U : Set (Ideal Zb)} (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U :=
  fun P h g hg => lv.inv P h g (CharactersWithLocalConditions.Gal_anti inf_le_left hg)
end PrimesOverSamePlace

theorem A.liftM (hS : PGLTwoSystemExists) (hi : A2i) (ho : A2o) (h2 : LocalGlobalTorsionTheorem) (hO : B.OccurrenceTorsionToComplex) (hE : B.EigenvaluesAreAlgebraicIntegers) (hZ : B.Zpt)
    (hSu : A.LiftingSetupExists) (hC : A.Core) : ModularityOverCMFields.Lift' := by
  obtain ⟨C₁, h2⟩ := h2
  obtain ⟨C₂, hC⟩ := hC
  refine ⟨C₁ + C₂ + 11, ?_⟩
  intro l _ F _ ι B U π' R bs lrg lv tg lev cg tmp has
  have l1 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₁ ≤ _) lrg
  have l2 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₂ ≤ _) lrg
  have l11 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 11 ≤ _) lrg
  have l5 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 5 ≤ _) lrg
  obtain ⟨D, und⟩ := PrimesOverSamePlace.ex_D lv
  obtain ⟨ϖ, hϖ⟩ := PrimesOverSamePlace.ex_unif (F := F)
  obtain ⟨u₀, hu₀, hr₀⟩ := PrimesOverSamePlace.ex_u cg
  have hnD : ∀ w : HeckePolynomialComparisonPlaces l F B U, w.1 ∉ D := fun w => PrimesOverSamePlace.not_D und w.2
  have hke : Hke D π' fun w => ι (u₀ w : Ql l) := fun w P h => by
    rw [if_neg (hnD w)]; show _ = -ι (u₀ w : Ql l); rw [hu₀ w P h, neg_neg]
  obtain ⟨Y'⟩ := hS F ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  obtain ⟨j₀, e₀⟩ := hi F U D _ ϖ Y' π' _ bs lv.max (PrimesOverSamePlace.inv_gal lv) und hϖ lev hke
  obtain ⟨E₂, f₂, i₂⟩ := hE l ι F D _ ϖ Y' _ j₀ bs l5 hϖ e₀
  obtain ⟨δ, E₀, f₀, t₀⟩ := h2 l F B U D R bs l1 lv und tg
  have fs : FiniteDimensional ℚ_[l] (E₀ ⊔ E₂ : Cf l) := IntermediateField.finiteDimensional_sup E₀ E₂
  obtain ⟨E, T, τ, ζ, cU, a₀, hle, su⟩ := hSu l F B U D R (E₀ ⊔ E₂) ϖ bs l11 lv und tg hϖ fs
  have t2 : T2 F B U D R δ E := fun q N m Q cU c ϖ a Y ok tm ch pr =>
    t₀ E q N m Q cU c ϖ a Y (le_sup_left.trans hle) su.residualCondition.fd su.residualCondition.ovr ok tm ch pr
  obtain ⟨Y₀⟩ := hS F (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  have ovr := su.residualCondition.ovr
  have cl : ∀ u : HeckePolynomialComparisonPlaces l F B U → Ol l, (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ →
      residue (Ol l) (u w) = (red R φ⁻¹).val.trace) → ∀ w, ‖(u w : Ql l) - (a₀ w : Ql l)‖ < 1 := fun u h w => by
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    have := o.1
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    exact PrimesOverSamePlace.close ((h w P φ o f).trans (su.trc w P φ o f).symm)
  have key : ∀ (u : HeckePolynomialComparisonPlaces l F B U → Ol l) (j : ℕ), (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ →
      residue (Ol l) (u w) = (red R φ⁻¹).val.trace) → IsTemperedAtSomePlace D (fun w => ι (u w : Ql l)) →
      EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) (fun w => (u w : Ql l)) j →
      (Module.finrank ℚ (PolarisedDeformation.kp F) ≤ j ∧ j ≤ 2 * Module.finrank ℚ (PolarisedDeformation.kp F)) ∧
        ∃ π, ModularityOverCMFields.Lev U π ∧ Hke D π fun w => ι (u w : Ql l) := fun u j hr tp oc =>
    ho l F ι B U D ϖ Y' (red R) u j bs lv und hϖ ovr.1 ovr.2.1 su.residualCondition.irr (fun g hg => ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (tg.det g hg)) hr tp
      ((hO l E ι F D _ ϖ Y₀ Y' a₀ _ j su.residualCondition.fd bs l5 (cl u hr)).1 oc)
  have tmp₀ : IsTemperedAtSomePlace D (fun w => ι (u₀ w : Ql l)) := by
    obtain ⟨w, hw, -⟩ := PrimesOverSamePlace.ex_place bs lv B ∅
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w
    obtain ⟨t, ht, hq⟩ := tmp P o.1 (lev.2.1 P o.1 (hw P o).2.1)
    refine ⟨⟨w, hw⟩, hnD ⟨w, hw⟩, t, by show ι (u₀ ⟨w, hw⟩ : Ql l) = _; rw [hu₀ ⟨w, hw⟩ P o, ht, neg_neg], ?_⟩
    rwa [TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ o] at hq
  have fr : ∀ w : HeckePolynomialComparisonPlaces l F B U, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ := fun w => by
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    have := o.1
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    exact ⟨P, φ, o, f⟩
  choose Pw φw ow fw using fr
  let u : HeckePolynomialComparisonPlaces l F B U → Ol l := fun w => (R (φw w)⁻¹).val.trace
  have hrr : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → u w = (R φ⁻¹).val.trace := fun w P φ o f =>
    PrimesOverSamePlace.tr_frob tg.rep.1 (ow w) o (tg.unr P o.1 (w.2 P o).2.1 (w.2 P o).2.2.1) (fw w) f
  have hu : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → (u w : Ql l) = (gen R φ⁻¹).val.trace := fun w P φ o f => by
    rw [PrimesOverSamePlace.gen_tr, hrr w P φ o f]
  have hr : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → residue (Ol l) (u w) = (red R φ⁻¹).val.trace := fun w P φ o f => by
    rw [PrimesOverSamePlace.red_tr, hrr w P φ o f]
  have tmp₁ : IsTemperedAtSomePlace D (fun w => ι (u w : Ql l)) := by
    obtain ⟨B', hB'⟩ := has
    obtain ⟨w, hw, hoff⟩ := PrimesOverSamePlace.ex_place bs lv B B'
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w
    have := o.1
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    obtain ⟨a, ha, hq⟩ := hB' P o.1 (hoff P o) φ f
    refine ⟨⟨w, hw⟩, hnD ⟨w, hw⟩, (a : ℝ), ?_, ?_⟩
    · show ι (u ⟨w, hw⟩ : Ql l) = ((a : ℝ) : ℂ)
      rw [hu ⟨w, hw⟩ P φ o f, ha]; simp
    · rw [← TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ o]; exact_mod_cast hq
  have hmem : ∀ w, (u₀ w : Ql l) ∈ E := fun w => by
    have h := (mem_coefficientRing_iff.1 (i₂ w)).1
    simp only [RingEquiv.symm_apply_apply] at h
    exact hle (le_sup_right (a := E₀) h)
  obtain ⟨j, oc⟩ := hC l E F B U D T R τ ζ cU ϖ a₀ δ Y₀ (fun w => (u₀ w : Ql l)) (fun w => (u w : Ql l)) l2 su t2 hmem
    ⟨j₀, (hO l E ι F D _ ϖ Y₀ Y' a₀ _ j₀ su.residualCondition.fd bs l5 (cl u₀ hr₀)).2 e₀⟩
    (fun j oc => (key u₀ j hr₀ tmp₀ oc).1) hu
  obtain ⟨-, π, lv', hk⟩ := key u j hr tmp₁ oc
  refine ⟨π, lv', fun P hP c => ⟨tg.unr P hP c.2.1 c.2.2.1, fun φ f => ?_⟩⟩
  have o : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt F P hP).v P := ⟨hP, rfl⟩
  have hw := PrimesOverSamePlace.mem_heckePolynomialComparisonPlaces bs lv o c
  refine PrimesOverSamePlace.frob_poly lv'.1.2.2 hP (lv'.2.1 P hP c.2.1) c.2.2.1 tg.det f ?_
  have h := hk ⟨_, hw⟩ P o
  rw [if_neg (hnD ⟨_, hw⟩)] at h
  rw [show TotallyRealModularity.hp2 π P hP = TotallyRealModularity.hp2 π P o.1 from rfl, h, neg_neg, ← hu ⟨_, hw⟩ P φ o f]

theorem A.local_global_compatibility_at_p_of_pglTwo_system (hS : PGLTwoSystemExists) (hi : A2i) (h2 : LocalGlobalModUniformizer) (hO : B.OccurrenceTorsionToComplex) (hE : B.EigenvaluesAreAlgebraicIntegers) : ModularityOverCMFields.LGp := by
  obtain ⟨C₀, h2⟩ := h2
  refine ⟨C₀ + 5, ?_⟩
  intro l _ F _ ι B U π R bs lrg lv tg lev cg P hPU hP c ue
  have l0 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₀ ≤ _) lrg
  have l5 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 5 ≤ _) lrg
  obtain ⟨D, und⟩ := PrimesOverSamePlace.ex_D lv
  obtain ⟨ϖ, hϖ⟩ := PrimesOverSamePlace.ex_unif (F := F)
  obtain ⟨u, hu, hr⟩ := PrimesOverSamePlace.ex_u cg
  obtain ⟨v, o⟩ : ∃ v : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Ov v P := ⟨(PolarisedDeformation.pt F P hP).v, hP, rfl⟩
  have hvD : v ∈ D := (und v).2 ⟨P, hPU, o⟩
  have hI : ∀ w : (insert v (HeckePolynomialComparisonPlaces l F B U) : Set _), w.1 ≠ v → w.1 ∈ HeckePolynomialComparisonPlaces l F B U := fun w h => w.2.resolve_left h
  let u' : (insert v (HeckePolynomialComparisonPlaces l F B U) : Set _) → ℂ := fun w => if h : w.1 = v then c else ι (u ⟨w.1, hI w h⟩ : Ql l)
  have hke : Hke D π u' := fun w P' h => by
    by_cases e : w.1 = v
    · have hwD : w.1 ∈ D := by rw [e]; exact hvD
      rw [if_pos hwD]
      simp only [u', dif_pos e]
      exact PrimesOverSamePlace.uEig_of_over_same_place hP h.1 o (by rw [← e]; exact h) ue
    · rw [if_neg (PrimesOverSamePlace.not_D und (hI w e))]
      simp only [u', dif_neg e]
      rw [hu ⟨w.1, hI w e⟩ P' h, neg_neg]
  obtain ⟨Y'⟩ := hS F ℂ D 1 (insert v (HeckePolynomialComparisonPlaces l F B U)) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  obtain ⟨j, e⟩ := hi F U D _ ϖ Y' π u' bs lv.max (PrimesOverSamePlace.inv_gal lv) und hϖ lev hke
  obtain ⟨E₂, f₂, i₂⟩ := hE l ι F D _ ϖ Y' u' j bs l5 hϖ e
  obtain ⟨E₀, f₀, t₀⟩ := h2 l F B U D R bs l0 lv und tg
  have fs : FiniteDimensional ℚ_[l] (E₀ ⊔ E₂ : Cf l) := IntermediateField.finiteDimensional_sup E₀ E₂
  obtain ⟨E, hle, fE, ov⟩ := PrimesOverSamePlace.ex_over inferInstance tg.rep (E₀ ⊔ E₂) fs
  have ma : ∀ w, ι.symm (u' w) ∈ OE E := fun w =>
    mem_coefficientRing_iff.2 ⟨hle (le_sup_right (a := E₀) (mem_coefficientRing_iff.1 (i₂ w)).1), (mem_coefficientRing_iff.1 (i₂ w)).2⟩
  let a : (insert v (HeckePolynomialComparisonPlaces l F B U) : Set _) → OE E := fun w => ⟨ι.symm (u' w), ma w⟩
  have ea : (fun w => ι (a w : Ql l)) = u' := funext fun w => ι.apply_symm_apply _
  obtain ⟨Y⟩ := hS F (OE E) D 1 (insert v (HeckePolynomialComparisonPlaces l F B U)) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  have occ := (hO l E ι F D _ ϖ Y Y' a (fun w => (a w : Ql l)) j fE bs l5 (fun w => by simp)).2 (ea ▸ e)
  have trc : ∀ w : (insert v (HeckePolynomialComparisonPlaces l F B U) : Set _), w.1 ≠ v → Trc (red R) w.1 (a w) := fun w hw P' φ o' f => by
    rw [← hr ⟨w.1, hI w hw⟩ P' φ o' f]
    have e1 : (⟨(a w : Ql l), (mem_coefficientRing_iff.1 (a w).2).2⟩ : Ol l) = u ⟨w.1, hI w hw⟩ := Subtype.ext (by
      show ι.symm (u' w) = _
      simp only [u', dif_neg hw, RingEquiv.symm_apply_apply])
    exact congrArg (residue (Ol l)) e1
  have root := t₀ E v ϖ a Y j (le_sup_left.trans hle) fE ov hvD hϖ trc (PrimesOverSamePlace.prime_ne₂ occ)
  refine ⟨⟨(a ⟨v, Set.mem_insert _ _⟩ : Ql l), (mem_coefficientRing_iff.1 (a _).2).2⟩, ?_, fun φ f => root P φ o f⟩
  show ι (ι.symm (u' _)) = c
  simp [u']

end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace DerivedPatching
theorem A.lift1M (hS : PGLTwoSystemExists) (hi : A2i) (ho : A2o) (h2 : LocalGlobalTorsionTheorem) (hO : B.OccurrenceTorsionToComplex) (hE : B.EigenvaluesAreAlgebraicIntegers) (hZ : B.Zpt)
    (hSu : A.LiftingSetupExists) (hC : A.Core) : ModularityOverCMFields.ModularityLiftingOnePlaceBound := by
  obtain ⟨C₁, h2⟩ := h2
  obtain ⟨C₂, hC⟩ := hC
  refine ⟨C₁ + C₂ + 11, ?_⟩
  intro l _ F _ ι B U π' R bs lrg lv tg lev cg tmp has
  have l1 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₁ ≤ _) lrg
  have l2 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₂ ≤ _) lrg
  have l11 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 11 ≤ _) lrg
  have l5 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 5 ≤ _) lrg
  obtain ⟨D, und⟩ := PrimesOverSamePlace.ex_D lv
  obtain ⟨ϖ, hϖ⟩ := PrimesOverSamePlace.ex_unif (F := F)
  obtain ⟨u₀, hu₀, hr₀⟩ := PrimesOverSamePlace.ex_u cg
  have hnD : ∀ w : HeckePolynomialComparisonPlaces l F B U, w.1 ∉ D := fun w => PrimesOverSamePlace.not_D und w.2
  have hke : Hke D π' fun w => ι (u₀ w : Ql l) := fun w P h => by
    rw [if_neg (hnD w)]; show _ = -ι (u₀ w : Ql l); rw [hu₀ w P h, neg_neg]
  obtain ⟨Y'⟩ := hS F ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  obtain ⟨j₀, e₀⟩ := hi F U D _ ϖ Y' π' _ bs lv.max (PrimesOverSamePlace.inv_gal lv) und hϖ lev hke
  obtain ⟨E₂, f₂, i₂⟩ := hE l ι F D _ ϖ Y' _ j₀ bs l5 hϖ e₀
  obtain ⟨δ, E₀, f₀, t₀⟩ := h2 l F B U D R bs l1 lv und tg
  have fs : FiniteDimensional ℚ_[l] (E₀ ⊔ E₂ : Cf l) := IntermediateField.finiteDimensional_sup E₀ E₂
  obtain ⟨E, T, τ, ζ, cU, a₀, hle, su⟩ := hSu l F B U D R (E₀ ⊔ E₂) ϖ bs l11 lv und tg hϖ fs
  have t2 : T2 F B U D R δ E := fun q N m Q cU c ϖ a Y ok tm ch pr =>
    t₀ E q N m Q cU c ϖ a Y (le_sup_left.trans hle) su.residualCondition.fd su.residualCondition.ovr ok tm ch pr
  obtain ⟨Y₀⟩ := hS F (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  have ovr := su.residualCondition.ovr
  have cl : ∀ u : HeckePolynomialComparisonPlaces l F B U → Ol l, (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ →
      residue (Ol l) (u w) = (red R φ⁻¹).val.trace) → ∀ w, ‖(u w : Ql l) - (a₀ w : Ql l)‖ < 1 := fun u h w => by
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    have := o.1
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    exact PrimesOverSamePlace.close ((h w P φ o f).trans (su.trc w P φ o f).symm)
  have key : ∀ (u : HeckePolynomialComparisonPlaces l F B U → Ol l) (j : ℕ), (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ →
      residue (Ol l) (u w) = (red R φ⁻¹).val.trace) → IsTemperedAtSomePlace D (fun w => ι (u w : Ql l)) →
      EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) (fun w => (u w : Ql l)) j →
      (Module.finrank ℚ (PolarisedDeformation.kp F) ≤ j ∧ j ≤ 2 * Module.finrank ℚ (PolarisedDeformation.kp F)) ∧
        ∃ π, ModularityOverCMFields.Lev U π ∧ Hke D π fun w => ι (u w : Ql l) := fun u j hr tp oc =>
    ho l F ι B U D ϖ Y' (red R) u j bs lv und hϖ ovr.1 ovr.2.1 su.residualCondition.irr (fun g hg => ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (tg.det g hg)) hr tp
      ((hO l E ι F D _ ϖ Y₀ Y' a₀ _ j su.residualCondition.fd bs l5 (cl u hr)).1 oc)
  have tmp₀ : IsTemperedAtSomePlace D (fun w => ι (u₀ w : Ql l)) := by
    obtain ⟨w, hw, -⟩ := PrimesOverSamePlace.ex_place bs lv B ∅
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w
    obtain ⟨t, ht, hq⟩ := tmp P o.1 (lev.2.1 P o.1 (hw P o).2.1)
    refine ⟨⟨w, hw⟩, hnD ⟨w, hw⟩, t, by show ι (u₀ ⟨w, hw⟩ : Ql l) = _; rw [hu₀ ⟨w, hw⟩ P o, ht, neg_neg], ?_⟩
    rwa [TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ o] at hq
  have fr : ∀ w : HeckePolynomialComparisonPlaces l F B U, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ := fun w => by
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    have := o.1
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    exact ⟨P, φ, o, f⟩
  choose Pw φw ow fw using fr
  let u : HeckePolynomialComparisonPlaces l F B U → Ol l := fun w => (R (φw w)⁻¹).val.trace
  have hrr : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → u w = (R φ⁻¹).val.trace := fun w P φ o f =>
    PrimesOverSamePlace.tr_frob tg.rep.1 (ow w) o (tg.unr P o.1 (w.2 P o).2.1 (w.2 P o).2.2.1) (fw w) f
  have hu : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → (u w : Ql l) = (gen R φ⁻¹).val.trace := fun w P φ o f => by
    rw [PrimesOverSamePlace.gen_tr, hrr w P φ o f]
  have hr : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → residue (Ol l) (u w) = (red R φ⁻¹).val.trace := fun w P φ o f => by
    rw [PrimesOverSamePlace.red_tr, hrr w P φ o f]
  have tmp₁ : IsTemperedAtSomePlace D (fun w => ι (u w : Ql l)) := by
    obtain ⟨P, hP, cP, hb⟩ := has
    have o : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt F P hP).v P := ⟨hP, rfl⟩
    have hw := PrimesOverSamePlace.mem_heckePolynomialComparisonPlaces bs lv o cP
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    obtain ⟨a, ha, hq⟩ := hb φ f
    refine ⟨⟨_, hw⟩, hnD ⟨_, hw⟩, a, ?_, ?_⟩
    · show ι (u ⟨_, hw⟩ : Ql l) = (a : ℂ)
      rw [hu ⟨_, hw⟩ P φ o f, ha]
    · exact hq.trans_eq (congrArg (fun n : ℕ => 4 * (n : ℝ)) (TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ o))
  have hmem : ∀ w, (u₀ w : Ql l) ∈ E := fun w => by
    have h := (mem_coefficientRing_iff.1 (i₂ w)).1
    simp only [RingEquiv.symm_apply_apply] at h
    exact hle (le_sup_right (a := E₀) h)
  obtain ⟨j, oc⟩ := hC l E F B U D T R τ ζ cU ϖ a₀ δ Y₀ (fun w => (u₀ w : Ql l)) (fun w => (u w : Ql l)) l2 su t2 hmem
    ⟨j₀, (hO l E ι F D _ ϖ Y₀ Y' a₀ _ j₀ su.residualCondition.fd bs l5 (cl u₀ hr₀)).2 e₀⟩
    (fun j oc => (key u₀ j hr₀ tmp₀ oc).1) hu
  obtain ⟨-, π, lv', hk⟩ := key u j hr tmp₁ oc
  refine ⟨π, lv', fun P hP c => ⟨tg.unr P hP c.2.1 c.2.2.1, fun φ f => ?_⟩⟩
  have o : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt F P hP).v P := ⟨hP, rfl⟩
  have hw := PrimesOverSamePlace.mem_heckePolynomialComparisonPlaces bs lv o c
  refine PrimesOverSamePlace.frob_poly lv'.1.2.2 hP (lv'.2.1 P hP c.2.1) c.2.2.1 tg.det f ?_
  have h := hk ⟨_, hw⟩ P o
  rw [if_neg (hnD ⟨_, hw⟩)] at h
  rw [show TotallyRealModularity.hp2 π P hP = TotallyRealModularity.hp2 π P o.1 from rfl, h, neg_neg, ← hu ⟨_, hw⟩ P φ o f]

end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace DerivedPatching.U.UnramifiedLiftingTheorem
structure BoundPlaceInput {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ) (U : Set (Ideal Zb))
    (π' : AutomorphicRepresentationsGL.Cusp F (Fin 2)) (R : Rep 2 (Ol l)) (Tp : Finset (TameTaylorWilesSystems.Pl F) → (HeckePolynomialComparisonPlaces l F B U → Ol l) → Prop) : Prop where
  ho : ∀ (D : Finset (TameTaylorWilesSystems.Pl F)) ϖ (Y : PGL2IwahoriSystem ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (u : HeckePolynomialComparisonPlaces l F B U → Ol l) (j : ℕ), IsPlacesUnder U D →
    (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → IsHom (Gal F) (red R) → LocalLiftingRing.Sm (Gal F) (red R) → Irr (Gal F ⊓ Gal (cyc l)) (red R) →
    (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → residue _ (u w) = (red R φ⁻¹).val.trace) → Tp D u →
    Y.Eig (fun w => ι (u w)) j → (Module.finrank ℚ (PolarisedDeformation.kp F) ≤ j ∧ j ≤ 2 * Module.finrank ℚ (PolarisedDeformation.kp F)) ∧
      ∃ π, ModularityOverCMFields.Lev U π ∧ Hke D π fun w => ι (u w)
  t₀ : ∀ (D : Finset (TameTaylorWilesSystems.Pl F)) (u : HeckePolynomialComparisonPlaces l F B U → Ol l), IsPlacesUnder U D →
    (∀ w P (h : TameTaylorWilesSystems.Ov w.1 P), ι (u w : Ql l) = -(TotallyRealModularity.hp2 π' P h.1).coeff 1) → Tp D u
  t₁ : ∀ (D : Finset (TameTaylorWilesSystems.Pl F)) (u : HeckePolynomialComparisonPlaces l F B U → Ol l), IsPlacesUnder U D →
    (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → (u w : Ql l) = (gen R φ⁻¹).val.trace) → Tp D u
theorem core {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {B : Finset ℕ} {U : Set (Ideal Zb)}
    {π' : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {R : Rep 2 (Ol l)} (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (tg : ModularityOverCMFields.IsLiftingTarget F U R) (lev : ModularityOverCMFields.Lev U π')
    (cg : ModularityOverCMFields.HeckeCongruentResidual ι B U π' (red R)) (hS : PGLTwoSystemExists) (hi : A2i) (Tp : Finset (TameTaylorWilesSystems.Pl F) → (HeckePolynomialComparisonPlaces l F B U → Ol l) → Prop)
    (hq : BoundPlaceInput ι B U π' R Tp)
    (hT : ∀ D : Finset (TameTaylorWilesSystems.Pl F), IsPlacesUnder U D → ∃ (δ : ℕ) (E₀ : Cf l), FiniteDimensional ℚ_[l] E₀ ∧ ∀ E : Cf l, E₀ ≤ E →
      FiniteDimensional ℚ_[l] E → Over E (Gal F) (red R) → T2 F B U D R δ E)
    (hO : ∀ (E : Cf l) (D : Finset (TameTaylorWilesSystems.Pl F)) ϖ (Y : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (Y' : PGL2IwahoriSystem ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ)
      (a : HeckePolynomialComparisonPlaces l F B U → OE E) (u : HeckePolynomialComparisonPlaces l F B U → Ql l) (j : ℕ), FiniteDimensional ℚ_[l] E → (∀ w, ‖u w - a w‖ < 1) →
      (EigensystemOccurs₂ (fun j r => Y.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j → Y'.Eig (fun w => ι (u w)) j) ∧
      (Y'.Eig (fun w => ι (u w)) j → EigensystemOccursBounded (fun j r => Y.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j))
    (hE : ∀ (D : Finset (TameTaylorWilesSystems.Pl F)) ϖ (Y' : PGL2IwahoriSystem ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (u : HeckePolynomialComparisonPlaces l F B U → ℂ) (j : ℕ),
      (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → Y'.Eig u j → ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ w, ι.symm (u w) ∈ OE E)
    (hC : ∀ (D : Finset (TameTaylorWilesSystems.Pl F)) ϖ (E₁ : Cf l), IsPlacesUnder U D → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → FiniteDimensional ℚ_[l] E₁ →
      ∃ (E : Cf l) (T : Finset (Ideal Zb)) (a₀ : HeckePolynomialComparisonPlaces l F B U → OE E), E₁ ≤ E ∧ Rsi F T E (red R) ∧
        (∀ w, Trc (red R) w.1 (a₀ w)) ∧ ∀ (δ : ℕ) (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (u₀ u : HeckePolynomialComparisonPlaces l F B U → Ql l),
        T2 F B U D R δ E → (∀ w, u₀ w ∈ E) →
        (∃ j, EigensystemOccursBounded (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u₀ j) →
        (∀ j, EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u₀ j →
          Module.finrank ℚ (PolarisedDeformation.kp F) ≤ j ∧ j ≤ 2 * Module.finrank ℚ (PolarisedDeformation.kp F)) →
        (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → u w = (gen R φ⁻¹).val.trace) →
        ∃ j, EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j) :
    ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin 2), ModularityOverCMFields.Lev U π ∧ ∀ P hP, ModularityOverCMFields.Cmp l F B U P → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι F P R (TotallyRealModularity.hp2 π P hP) := by
  obtain ⟨D, und⟩ := PrimesOverSamePlace.ex_D lv
  obtain ⟨ϖ, hϖ⟩ := PrimesOverSamePlace.ex_unif (F := F)
  obtain ⟨u₀, hu₀, hr₀⟩ := PrimesOverSamePlace.ex_u cg
  have hnD : ∀ w : HeckePolynomialComparisonPlaces l F B U, w.1 ∉ D := fun w => PrimesOverSamePlace.not_D und w.2
  have hke : Hke D π' fun w => ι (u₀ w : Ql l) := fun w P h => by
    rw [if_neg (hnD w)]; show _ = -ι (u₀ w : Ql l); rw [hu₀ w P h, neg_neg]
  obtain ⟨Y'⟩ := hS F ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  obtain ⟨j₀, e₀⟩ := hi F U D _ ϖ Y' π' _ bs lv.max (PrimesOverSamePlace.inv_gal lv) und hϖ lev hke
  obtain ⟨E₂, f₂, i₂⟩ := hE D ϖ Y' _ j₀ hϖ e₀
  obtain ⟨δ, E₀, f₀, h₀⟩ := hT D und
  have fs : FiniteDimensional ℚ_[l] (E₀ ⊔ E₂ : Cf l) := IntermediateField.finiteDimensional_sup E₀ E₂
  obtain ⟨E, T, a₀, hle, residualCondition, trc, cr⟩ := hC D ϖ (E₀ ⊔ E₂) und hϖ fs
  have t2 := h₀ E (le_sup_left.trans hle) residualCondition.fd residualCondition.ovr
  obtain ⟨Y₀⟩ := hS F (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  have ovr := residualCondition.ovr
  have cl : ∀ u : HeckePolynomialComparisonPlaces l F B U → Ol l, (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ →
      residue (Ol l) (u w) = (red R φ⁻¹).val.trace) → ∀ w, ‖(u w : Ql l) - (a₀ w : Ql l)‖ < 1 := fun u h w => by
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    have := o.1
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    exact PrimesOverSamePlace.close ((h w P φ o f).trans (trc w P φ o f).symm)
  have key : ∀ (u : HeckePolynomialComparisonPlaces l F B U → Ol l) (j : ℕ), (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ →
      residue (Ol l) (u w) = (red R φ⁻¹).val.trace) → Tp D u →
      EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) (fun w => (u w : Ql l)) j →
      (Module.finrank ℚ (PolarisedDeformation.kp F) ≤ j ∧ j ≤ 2 * Module.finrank ℚ (PolarisedDeformation.kp F)) ∧
        ∃ π, ModularityOverCMFields.Lev U π ∧ Hke D π fun w => ι (u w : Ql l) := fun u j hr tp oc =>
    hq.ho D ϖ Y' u j und hϖ ovr.1 ovr.2.1 residualCondition.irr hr tp ((hO E D ϖ Y₀ Y' a₀ _ j residualCondition.fd (cl u hr)).1 oc)
  have fr : ∀ w : HeckePolynomialComparisonPlaces l F B U, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ := fun w => by
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    have := o.1
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    exact ⟨P, φ, o, f⟩
  choose Pw φw ow fw using fr
  let u : HeckePolynomialComparisonPlaces l F B U → Ol l := fun w => (R (φw w)⁻¹).val.trace
  have hrr : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → u w = (R φ⁻¹).val.trace := fun w P φ o f =>
    PrimesOverSamePlace.tr_frob tg.rep.1 (ow w) o (tg.unr P o.1 (w.2 P o).2.1 (w.2 P o).2.2.1) (fw w) f
  have hu : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → (u w : Ql l) = (gen R φ⁻¹).val.trace := fun w P φ o f => by
    rw [PrimesOverSamePlace.gen_tr, hrr w P φ o f]
  have hr : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → residue (Ol l) (u w) = (red R φ⁻¹).val.trace := fun w P φ o f => by
    rw [PrimesOverSamePlace.red_tr, hrr w P φ o f]
  have hmem : ∀ w, (u₀ w : Ql l) ∈ E := fun w => by
    have h := (mem_coefficientRing_iff.1 (i₂ w)).1
    simp only [RingEquiv.symm_apply_apply] at h
    exact hle (le_sup_right (a := E₀) h)
  obtain ⟨j, oc⟩ := cr δ Y₀ (fun w => (u₀ w : Ql l)) (fun w => (u w : Ql l)) t2 hmem
    ⟨j₀, (hO E D ϖ Y₀ Y' a₀ _ j₀ residualCondition.fd (cl u₀ hr₀)).2 e₀⟩
    (fun j oc => (key u₀ j hr₀ (hq.t₀ D u₀ und hu₀) oc).1) hu
  obtain ⟨-, π, lv', hk⟩ := key u j hr (hq.t₁ D u und hu) oc
  refine ⟨π, lv', fun P hP c => ⟨tg.unr P hP c.2.1 c.2.2.1, fun φ f => ?_⟩⟩
  have o : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt F P hP).v P := ⟨hP, rfl⟩
  have hw := PrimesOverSamePlace.mem_heckePolynomialComparisonPlaces bs lv o c
  refine PrimesOverSamePlace.frob_poly lv'.1.2.2 hP (lv'.2.1 P hP c.2.1) c.2.2.1 tg.det f ?_
  have h := hk ⟨_, hw⟩ P o
  rw [if_neg (hnD ⟨_, hw⟩)] at h
  rw [show TotallyRealModularity.hp2 π P hP = TotallyRealModularity.hp2 π P o.1 from rfl, h, neg_neg, ← hu ⟨_, hw⟩ P φ o f]
end DerivedPatching.U.UnramifiedLiftingTheorem
end
end
