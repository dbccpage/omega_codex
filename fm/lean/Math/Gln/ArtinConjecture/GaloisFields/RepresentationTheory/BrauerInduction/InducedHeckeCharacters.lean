import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.BrauerInduction.FixedFieldsAndAverages
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BrauerInductionData
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.AutomorphicParameterComparison
open LocalCorrespondence (lf)
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)

theorem deg_pow' {x : LocalCorrespondence.LF} (w : x.W) (m : ℕ) : LocalCorrespondence.LF.deg (w ^ m) = m * LocalCorrespondence.LF.deg w := by
  induction m with
  | zero => simp [LocalCorrespondence.LF.deg]
  | succ m ih =>
    rw [pow_succ, show LocalCorrespondence.LF.deg (w ^ m * w) = LocalCorrespondence.LF.deg (w ^ m) + LocalCorrespondence.LF.deg w from rfl, ih]
    push_cast
    ring

theorem ex_deg (h : LocalCorrespondence.LLC) (x : LocalCorrespondence.LF) (m : ℕ) : ∃ w : x.W, LocalCorrespondence.LF.deg w = -(m : ℤ) := by
  obtain ⟨Φ, hΦ⟩ := (h.2.1.1 x).2.2
  exact ⟨Φ ^ m, by rw [deg_pow', hΦ, mul_neg, mul_one]⟩

theorem ofArtin_congr {M : Fld} [NumberField M] {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ) {A c : Fam M} (hA : OfArtin M ρ A)
    (h : InfEq A c ∧ ∃ h : A.n = c.n, ∀ v, (h ▸ A.fin v : LocalCorrespondence.WD (lf v) c.n).Iso (c.fin v)) : OfArtin M ρ c := by
  obtain ⟨n₁, fA, reA, coA, d1, d2, d3⟩ := A
  obtain ⟨n₂, fc, rec', coc, d4, d5, d6⟩ := c
  obtain ⟨⟨hre, hco⟩, hn, hiso⟩ := h
  dsimp at hn hre hco hiso
  subst hn hre hco
  refine ⟨hA.1, fun v i hi => ?_, hA.2.2⟩
  obtain ⟨X, hN, hX⟩ := hiso v
  obtain ⟨h0, htr⟩ := hA.2.1 v i hi
  constructor
  · have h1 : (fc v).N * X.val = 0 := by
      rw [hN, show (fA v).N = 0 from h0, mul_zero]
    exact (Units.mul_left_eq_zero X).1 h1
  · intro w g hg
    rw [← htr w g hg]
    show ((fc v).ρ w).trace = ((fA v).ρ w).trace
    rw [(Units.eq_mul_inv_iff_mul_eq X).2 (hX w)]
    exact Matrix.trace_units_conj X _

set_option maxHeartbeats 800000 in
theorem piece (hM : Main) (hO : Ops) (hA : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (F L : Fld) [NumberField F] [NumberField L] (hFL : F ≤ L) {Γ : Type} [Group Γ] [Finite Γ] (π : Gal F →* Γ)
    (hs : Function.Surjective π) (hπ : ∀ a, π a = 1 ↔ (a : AbsGaloisRat) ∈ Gal L) (H : Subgroup Γ) (hH : Group.IsNilpotent H)
    (ξ : H →* ℂˣ) :
    ∃ (M : Fld) (_ : NumberField M) (h : F ≤ M) (f : RamanujanSelberg.Form M), ArtinGalois.FieldTowers.ALayer F L M ∧ FinChar f ∧
      (∀ hL : M ≤ L, EqAtAlmostAllPlaces (letI := Top.alg hL; res L (cuspFormDatum f)) 1) ∧
      (letI := Top.alg h; ∃ (c : Fam M) (θ : Fam F), OfForm r f c ∧ Ind c θ ∧ HasDat θ (inductionAlongInclusion h (cuspFormDatum f))) ∧
      ∀ (c : Fam M) (θ : Fam F), (OfForm r f c ∧ letI := Top.alg h; Ind c θ) →
        ∀ (v : RamanujanSelberg.Pl F) (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i → ∀ w g (hg : g ∈ Gal F), RegularReciprocity.St.IsWeilGroupImage i w g →
          (θ.fin v).tr w = (∑ᶠ y : Γ, if h : y⁻¹ * π ⟨g, hg⟩ * y ∈ H then (ξ ⟨_, h⟩ : ℂ) else 0) / (Nat.card H : ℂ) := by
  obtain ⟨M, _, hFM, hlay, hmem⟩ := field F L hFL π hπ H hH
  have hLM : Gal L ≤ Gal M := IntermediateField.fixingSubgroup_le hlay.2.1
  let χ : AbsGaloisRat → ℂˣ := fun g => if h : g ∈ Gal M then ξ ⟨π ⟨g, (hmem g).1 h |>.1⟩, ((hmem g).1 h).2⟩ else 1
  have hχ : ∀ (a : Gal F) (h : π a ∈ H), χ a = ξ ⟨π a, h⟩ := fun a h => dif_pos ((hmem a).2 ⟨a.2, h⟩)
  let ρ : AbsGaloisRat → GL (Fin 1) ℂ := fun g => Units.map (Matrix.scalar (Fin 1)).toMonoidHom (χ g)
  have htr : ∀ g, (ρ g).val.trace = (χ g : ℂ) := fun g => by simp [ρ, Matrix.trace]
  have hρ : ArtinRep M ρ := by
    refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
    · show Units.map _ (χ (x * y)) = Units.map _ (χ x) * Units.map _ (χ y)
      rw [← map_mul]
      congr 1
      obtain ⟨hx', hxH⟩ := (hmem x).1 hx
      obtain ⟨hy', hyH⟩ := (hmem y).1 hy
      have e := hχ (⟨x, hx'⟩ * ⟨y, hy'⟩) (by rw [map_mul]; exact H.mul_mem hxH hyH)
      exact e.trans ((congrArg ξ (show _ = (⟨_, hxH⟩ * ⟨_, hyH⟩ : H) from Subtype.ext (map_mul π _ _))).trans
        ((map_mul ξ _ _).trans (congrArg₂ (· * ·) (hχ ⟨x, hx'⟩ hxH).symm (hχ ⟨y, hy'⟩ hyH).symm)))
    · refine (continuousWithinAt_const (b := (ρ x).val)).congr_of_eventuallyEq ?_ rfl
      have ho : IsOpen {g : AbsGaloisRat | x⁻¹ * g ∈ Gal L} :=
        (IntermediateField.fixingSubgroup_isOpen L).preimage (continuous_const_mul x⁻¹)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (show x⁻¹ * x ∈ Gal L by simp [one_mem])),
        self_mem_nhdsWithin] with g hg hgM
      show (Units.map _ (χ g)).val = (Units.map _ (χ x)).val
      obtain ⟨hx', hxH⟩ := (hmem x).1 hx
      obtain ⟨hg', hgH⟩ := (hmem g).1 hgM
      have e1 : π ((⟨x, hx'⟩ : Gal F)⁻¹ * ⟨g, hg'⟩) = 1 := (hπ _).2 hg
      rw [map_mul, map_inv, inv_mul_eq_one] at e1
      rw [show χ g = χ x from (hχ ⟨g, hg'⟩ hgH).trans ((congrArg ξ (Subtype.ext e1.symm)).trans (hχ ⟨x, hx'⟩ hxH).symm)]
  have hmem' : ∀ a : Gal F, (a : AbsGaloisRat) ∈ Gal M ↔ π a ∈ H := fun a =>
    ⟨fun ha => ((hmem a).1 ha).2, fun ha => (hmem a).2 ⟨a.2, ha⟩⟩
  obtain ⟨f, hf1, hfS, hfA⟩ := (hM.cft M).1 ρ hρ
  obtain ⟨A, hAA, hAf⟩ := hfA a ε r hr
  have hone := fun φ : Fam M => (hO.1 a ε r hr M M).2.2.2.2.2 f φ
  have hcomp := (hM.comp a ε r hr M (single f) (fun _ => hfS)).2
  have hAd : HasDat A (cuspFormDatum f) := by
    have h1 := (hcomp A ((hone A).2 hAf)).2.1
    have e : isobaricSumDatum (single f) = cuspFormDatum f := by
      funext v m
      show ∑ i : Fin 1, _ = _
      simp [single]
    rwa [e] at h1
  refine ⟨M, inferInstance, hFM, f, hlay, ⟨hf1, hfS, Nat.card H, Nat.card_pos, ?_⟩, fun hL => ?_, ?_, ?_⟩
  · filter_upwards [hAd] with v hv m hm
    obtain ⟨w, hw⟩ := ex_deg hM.llc (lf v) m
    obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex v
    obtain ⟨g, hg, hgM⟩ := ArtinGaloisProofs.e_loc3.img_ex hi w
    obtain ⟨hg', hgH⟩ := (hmem g).1 hgM
    show cuspFormDatum f v m ^ Nat.card H = 1
    rw [← hv w m hw hm, (hAA.2.1 v i hi).2 w g hg, htr, hχ ⟨g, hg'⟩ hgH, ← Units.val_pow_eq_pow_val, ← map_pow,
      pow_card_eq_one', map_one, Units.val_one]
  · letI := Top.alg hL
    obtain ⟨A', hA'⟩ := ((hO.1 a ε r hr M L).1 A A).2.2.2.2
    have hA2 := (hO.2.2.2.1 M L hL 1 ρ).1 A A' hρ hAA hA'
    have hd := ((hO.2.1 a ε r hr M L).2.1 A A' hA').2.2.2 _ hAd
    filter_upwards [hd] with v hv m hm
    obtain ⟨w, hw⟩ := ex_deg hM.llc (lf v) m
    obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex v
    obtain ⟨g, hg, hgL⟩ := ArtinGaloisProofs.e_loc3.img_ex hi w
    have hgF : g ∈ Gal F := IntermediateField.fixingSubgroup_le hFL hgL
    have e1 : π ⟨g, hgF⟩ = 1 := (hπ _).2 hgL
    rw [← hv w m hw hm, (hA2.2.1 v i hi).2 w g hg, htr, hχ ⟨g, hgF⟩ (e1 ▸ H.one_mem),
      show (⟨π ⟨g, hgF⟩, e1 ▸ H.one_mem⟩ : H) = 1 from Subtype.ext e1, map_one, Units.val_one]
    rfl
  · letI := Top.alg hFM
    obtain ⟨θ, hθ⟩ := (hO.1 a ε r hr F M).2.1 A
    exact ⟨A, θ, hAf, hθ, ((hO.2.1 a ε r hr F M).1 A θ hθ).2.2.2 _ hAd⟩
  · rintro c θ ⟨hc, hI⟩ v i hi w g hg hgw
    have hcA : OfArtin M ρ c := ofArtin_congr ρ hAA ((hcomp A ((hone A).2 hAf)).2.2.2 c ((hone c).2 hc))
    obtain ⟨ρ₀, -, hθ, -, hsum⟩ := hA F M hFM 1 ρ c θ hρ hcA hI
    haveI := Fintype.ofFinite (Γ ⧸ H)
    rw [avg, (hθ.2.1 v i hi).2 w g hgw]
    let lift : Γ ⧸ H → Gal F := fun x => Function.surjInv hs x.out
    have hlift : ∀ x, π (lift x) = x.out := fun x => Function.surjInv_eq hs _
    have hinj : Function.Injective (fun x => (lift x : AbsGaloisRat)) := fun x y e => by
      rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, ← hlift x, ← hlift y, Subtype.ext e]
    rw [hsum (Finset.univ.image fun x => (lift x : AbsGaloisRat)) ?_ ?_ g hg, Finset.sum_image hinj.injOn]
    · refine Finset.sum_congr rfl fun x _ => ?_
      set t := lift x with ht
      have e : π (t⁻¹ * ⟨g, hg⟩ * t) = x.out⁻¹ * π ⟨g, hg⟩ * x.out := by rw [map_mul, map_mul, map_inv, hlift]
      generalize hu : t⁻¹ * ⟨g, hg⟩ * t = u at e
      have hu' : (t : AbsGaloisRat)⁻¹ * g * t = u := by rw [← hu, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      simp only [hu', htr]
      by_cases h : x.out⁻¹ * π ⟨g, hg⟩ * x.out ∈ H
      · have hu2 : π u ∈ H := e.symm ▸ h
        rw [dif_pos h, if_pos ((hmem' u).2 hu2), hχ u hu2]
        exact congrArg Units.val (congrArg ξ (Subtype.ext e))
      · rw [dif_neg h, if_neg fun hm => h (e ▸ (hmem' u).1 hm)]
    · intro t ht
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ht
      exact (lift x).2
    · intro k hk
      let x : Γ ⧸ H := ((π ⟨k, hk⟩ : Γ) : Γ ⧸ H)
      have hx : x.out⁻¹ * π ⟨k, hk⟩ ∈ H := QuotientGroup.eq.1 (QuotientGroup.out_eq' x)
      refine ⟨lift x, ⟨Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩,
        ?_⟩, ?_⟩
      · have h3 := (hmem' ((lift x)⁻¹ * ⟨k, hk⟩)).2 (by rwa [map_mul, map_inv, hlift])
        rwa [Subgroup.coe_mul, Subgroup.coe_inv] at h3
      · rintro t ⟨ht, htM⟩
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 ht
        have hyH : π ((lift y)⁻¹ * ⟨k, hk⟩) ∈ H := (hmem' _).1 (by rwa [Subgroup.coe_mul, Subgroup.coe_inv])
        have e : π ((lift y)⁻¹ * ⟨k, hk⟩) = y.out⁻¹ * π ⟨k, hk⟩ := by rw [map_mul, map_inv, hlift]
        have h2 : (y.out : Γ ⧸ H) = x := QuotientGroup.eq.2 (e ▸ hyH)
        rw [QuotientGroup.out_eq'] at h2
        rw [h2]

end ArtinGaloisProofs.BrauerInductionData
