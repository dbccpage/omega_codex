import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.TwistedBounds
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.ReductionFormula
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Reduction.EndOperators
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Reduction.SplitKernel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Reduction.TwistAndPush
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.FaceMap
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.InducedFaceModule
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.ReciprocityThroughFace
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.HighQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.Ch ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFieldsProofs.FineGroupModule ArtinAllFieldsProofs.StepFrameModP
variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [NeZero q] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)

theorem hP_final (pos : n ≠ 0) (s : ℕ) : ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (S : Set (Pl K))
      (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R),
      IsChar p S δ → S.ncard ≤ s → IsBasis S u 0 τ ψ → IsClassFn S χ →
      (∃ e, δ (.last n) ^ p ^ e = 1 ∧ χ ^ p ^ e = 1) → δ (.last n) (part S (princ (u 0))) = 1 → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 → (∀ a, (δ (.last n) (part S a) : R) - χ (part S a) ∈ 𝔟) →
      ∃ φ : ∀ V, Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E,
        (∀ V, IsKos (deg K * n : ℕ) (fun a : Fin r => (δ (.last n) (part S (princ (u a.succ))) : R) - 1) (φ V)) ∧
        (∀ V V' (f : V ⟶ V') J i j y, φ V' J i j ((((highChainRestrictionKernel X S B δ).map f).f i).hom y) = (((lowChainFunctor X S B (Fin.init δ)).map f).f j).hom (φ V J i j y)) ∧
        ∀ V, 𝔫.IsBasic S V → ∀ ι (κ' : X.KroneckerData (R ⧸ 𝔟)), IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ' → Nonempty (V ≅ 𝔫.basic R S (ι →₀ R)) →
          PiecesE X 𝔫 κ S δ χ τ 𝔟 ι V (φ V) κ' := by
  intro R _ _ _ κ S δ χ u τ ψ 𝔟 hδ hs ba cl ord root ne hp hb
  have : NeZero n := ⟨pos⟩
  obtain ⟨k, hk, k3, kos, nat⟩ := phi_all (𝔟 := 𝔟) X hδ (subset_of_neat_of_isChar 𝔫 hδ) ba cl ord root hp hb
  refine ⟨fun V => phi X S B δ hδ (subset_of_neat_of_isChar 𝔫 hδ) χ _ k V, kos, nat, fun V hV ι κ' km iso => ?_⟩
  obtain ⟨e⟩ := iso
  have := IsSt.artinian p (R := R)
  have := IsSt.isLocal p (R := R)
  have : Nontrivial (R ⧸ 𝔟) := Ideal.Quotient.nontrivial_iff.2 ne
  have : IsLocalRing (R ⧸ 𝔟) := .of_surjective' (Ideal.Quotient.mk 𝔟) Ideal.Quotient.mk_surjective
  have lev := hδ.lev
  have nil := hδ.nil
  have le := subset_of_neat_of_isChar 𝔫 hδ
  have hδ' : IsChar p S (Fin.init δ) := ⟨lev, nil, fun i => hδ.smooth i.castSucc⟩
  have ch : ((p : ℕ) : R ⧸ 𝔟) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔟)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  have nilQ : IsNilpotent ((p : ℕ) : R ⧸ 𝔟) := ⟨1, by simp [ch]⟩
  have fg : 𝔟.FG := IsNoetherian.noetherian 𝔟
  have ke : RingHom.ker (Ideal.Quotient.mk 𝔟) = 𝔟 := Ideal.mk_ker
  have hπ : piTw X S S ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp χ) (piZero X 𝔫 S (R ⧸ 𝔟) (ι →₀ R ⧸ 𝔟)
      fun x => Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟) (blockDiagonalScalar X 𝔫 S (Fin.init δ) x)) = (hB X 𝔫 S δ 𝔟 χ ι).π :=
    twisted_module_eq_piZero X 𝔫 𝔟 (Fin.init δ) χ cl.smooth nil fun i => hδ.smooth i.castSucc
  have qE := quo_core_gen X 𝔫 pos lev le_rfl hδ' cl ι (Ideal.Quotient.mk 𝔟) Ideal.Quotient.mk_surjective (χ := 1)
    (IsLocallyConstant.of_constant _ fun _ _ => by simp) (fun _ => by simp)
  rw [hπ] at qE
  have qH' := qH X 𝔫 pos lev hδ cl ι 𝔟 ne hp hb
  rw [hπ] at qH'
  have ok : (hB X 𝔫 S δ 𝔟 χ ι).Ok 1 := qH'.tgt
  have e0 : X.allow S ⟨∅, ∅⟩ = ∅ := by simp [Side.allow]
  have sE₀ : X.IsSupp S ∅ := e0 ▸ X.isSupp_allow lev
  have sameE := same X 𝔫 (Fin.init δ) e hδ' lev le_rfl pos
  have tE := ArtinAllFields.EF.Op.DualOperator.tw_tsub X (pi p S S (piZ X 𝔫 S (ι →₀ R) δ)) cl
  obtain ⟨TE, E, fE, hE, zE⟩ := red_of X lev sE₀ (X.isSupp_allow lev) (fun s => by rw [e0]) (evalOneCompIso 𝔫 e) sameE tE qE.goodLow km ke fg
  have ed : (δ ∘ Fin.natAdd n) = fun _ : Fin 1 => δ (.last n) := funext fun i => congrArg δ (Fin.ext (by simp))
  have stH := isStepH X S B δ hδ le V
  have stF : Face.IsStep X S (X.ind S (Face.twSub X S 1 (piZ X 𝔫 S (ι →₀ R) δ)) (δ (.last n)))
      (Face.pair (Face.twSub X S 1 (piZ X 𝔫 S (ι →₀ R) δ)) (X.principalSeriesAt (ι →₀ R) S (δ ∘ Fin.natAdd n))) := by
    rw [ed]; exact isStep_ind lev nil pos
  have sameH := fun 𝔈 => same_step stH stF (same₁ 𝔫 e hδ' pos) 𝔈
  have al : ∀ (𝔈 : Set Bool) (s : List (SubspaceFlagVertex K (n + 1))),
      X.alive (X.allow S (Face.types n 1 𝔈)) s = X.alive (X.allow S (step n ⟨∅, ∅⟩ 𝔈)) s := fun 𝔈 s => by
    simp only [Side.alive, ArtinAllFields.EF.Rat.CompressionRigidity.allows_eq (π := (hB X 𝔫 S δ 𝔟 χ ι).π) ok]
  have tHi := tH X 𝔫 lev nil hδ cl (ι →₀ R)
  obtain ⟨TW, W, fW, hW, zW⟩ := red_of X lev (X.isSupp_allow lev) (X.isSupp_allow lev) (al .univ) (evalOneCompIso 𝔫 e) (sameH .univ) tHi (qH'.goodHigh .univ) km ke fg
  obtain ⟨TY, Y, fY, hY, zY⟩ := red_of X lev (X.isSupp_allow lev) (X.isSupp_allow lev) (al {true}) (evalOneCompIso 𝔫 e) (sameH {true}) tHi (qH'.goodHigh {true}) km ke fg
  have proj : FrameConstruction.Rep W Y 0 (ArtinAllFields.CyclicPatchedModules.mat (chainBoundarySequence X S B δ V).proj) (inc ((hB X 𝔫 S δ 𝔟 χ ι).high 1 .univ) ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true})) := by
    refine FrameConstruction.Rep.mat_iff.2 fun i x => ?_
    refine Eq.symm (((congrArg _ (hW i x)).trans ?_).trans (hY i _).symm)
    rw [map_zsmul]
    refine congrArg _ ?_
    refine Eq.trans ?_ (congrArg TY (val_resT i x)).symm
    generalize IsDifferentialGraded.val _ i x = z
    induction z using Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | of s ne f m =>
      rw [fW s f m, (isMap_high_restrict (X := X) (S := S) (Set.subset_univ _)).map_of m]
      simp only [List.map_id, id]
      rw [fY s f m]
      have mI := (qH'.goodHigh .univ).toIsChange.sub s _ ((tHi.mem _).2 ((sameH .univ).sub f m))
      exact ((FrameConstruction.isMap_res (H := hB X 𝔫 S δ 𝔟 χ ι) (χ := 1) (Set.subset_univ _)).map_of mI).trans (by simp only [List.map_id]; rfl)
  have hsp := split_basic X 𝔫 pos hδ hV
  obtain ⟨Bf, incl⟩ := red_edge (fun b hb => Ideal.Quotient.eq_zero_iff_mem.2 hb) (hB X 𝔫 S δ 𝔟 χ ι) ok W Y ((highChainRestriction X S B δ).app V) proj hsp
  have zB := end_map_comm_zeta_incl κ (hB X 𝔫 S δ 𝔟 χ ι) ok nilQ cl Bf W incl zW
  refine ⟨E, zE, Y, W, Bf, incl, proj, zW, zY, zB, ?_⟩
  let ξ : (Af K)ˣ →* (R ⧸ 𝔟)ˣ := (Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp χ
  have clξ : IsClassFn S ξ := isClassFn_map cl (Ideal.Quotient.mk 𝔟)
  have em : mapRangeQ ι (Ideal.Quotient.mk 𝔟) = mapRangeSL ι (Ideal.Quotient.mk 𝔟) := rfl
  let w : V →ₛₗ[Ideal.Quotient.mk 𝔟] (ι →₀ R ⧸ 𝔟) := (mapRangeSL ι (Ideal.Quotient.mk 𝔟)).comp (evalOneCompIso 𝔫 e)
  have key : ∀ {N : ℕ} (f : GA K N → V), (mapRangeSL ι (Ideal.Quotient.mk 𝔟)) ∘ ArtinAllFields.EF.Op.DualOperator.tf X χ (evalOneCompIso 𝔫 e ∘ f) = ArtinAllFields.EF.Op.DualOperator.tf X ξ (w ∘ f) := fun f => funext fun a => by
    simp only [Function.comp_apply, ArtinAllFields.EF.Op.DualOperator.twistFun_apply, Units.smul_def, map_smulₛₗ, w, LinearMap.comp_apply]; rfl
  have heps : ∀ x, Ideal.Quotient.mk 𝔟 (eps p .univ R x : R) = 1 := fun x => by
    exact (FrameConstruction.eps_map nil (Ideal.Quotient.mk 𝔟) .univ x).trans (by rw [FrameConstruction.eps_one X ch .univ x]; rfl)
  have t₁ := tw_twSub (X := X) lev nil (π0 X S B δ V)
  have etw : Face.tw 1 R X = (ArtinAllFields.EF.Op.DualOperator.tf X (eps p .univ R ^ 1) : (GA K n → V) → GA K n → V) := by
    funext f a; simp [ArtinAllFields.EF.Op.DualOperator.twistFun_apply, Face.tw, Side.twist, Units.smul_def]
  have kt : ∀ f : GA K n → V, (mapRangeSL ι (Ideal.Quotient.mk 𝔟)) ∘ ArtinAllFields.EF.Op.DualOperator.tf X χ (evalOneCompIso 𝔫 e ∘ ArtinAllFields.EF.Op.DualOperator.tf X (eps p .univ R ^ 1) f) = ArtinAllFields.EF.Op.DualOperator.tf X ξ (w ∘ f) := fun f => by
    rw [key]; funext a
    simp only [ArtinAllFields.EF.Op.DualOperator.twistFun_apply, Function.comp_apply, Units.smul_def, map_smulₛₗ, pow_one, heps, one_smul]
  have M0 : ∀ f ∈ coef S (cong p K _) (πH X S B δ V), ArtinAllFields.EF.Op.DualOperator.tf X ξ (w ∘ f) ∈ coef S (cong p K _) (X.ind S (hB X 𝔫 S δ 𝔟 χ ι).π 1) := fun f m => by
    rw [← key]; exact (qH'.goodHigh .univ).toIsChange.sub [] _ ((tHi.mem _).2 ((sameH .univ).sub f m))
  have M1 : ∀ f ∈ coef S (cong p K n) (Face.twSub X S 1 (π0 X S B δ V)), ArtinAllFields.EF.Op.DualOperator.tf X ξ (w ∘ f) ∈ coef S (cong p K n) (hB X 𝔫 S δ 𝔟 χ ι).π := fun f m => by
    rw [← kt]; exact qE.goodLow.toIsChange.sub [] _ ((tE.mem _).2 (sameE.sub _ ((t₁.mem f).2 m)))
  have e2 : δ (.last n) * χ⁻¹ * χ = δ (.last n) := inv_mul_cancel_right _ _
  have mT := isMap_twTwo (X := X) cl e2 (δ ∘ Fin.natAdd n) (fun i => congrFun ed i)
  have okk : RankOneChains.Ok p S (δ (.last n) * χ⁻¹) := ⟨lev, nil, fun _ =>
    (hδ.smooth (Fin.last n)).comp₂ (cl.smooth.comp_continuous (Lc.continuous_part ..)) fun a b => a * b⁻¹⟩
  have hk1 : ∀ x, Ideal.Quotient.mk 𝔟 ((δ (.last n) * χ⁻¹) (part S x) : R) = ((1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ) (part S x) : R ⧸ 𝔟) := fun x => by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, map_mul, Ideal.Quotient.eq.mpr (hb x), ← map_mul, Units.mul_inv, map_one]; simp
  have ch2 := RankOneChains.LatticeCoefficients.isChange X okk hk1
  have ft : ∀ g : GA K 1 → R, (Ideal.Quotient.mk 𝔟).toSemilinearMap ∘ X.twist (fun x => (χ x : R)) g = ArtinAllFields.EF.Op.DualOperator.tf X ξ (Ideal.Quotient.mk 𝔟 ∘ g) := fun g => funext fun a => by
    simp [ArtinAllFields.EF.Op.DualOperator.twistFun_apply, Side.twist, Units.smul_def, ξ]
  have mem2 : ∀ g ∈ coef S (cong p K 1) (π2 X S δ), ∀ s, X.twist (fun x => (χ x : R)) g ∈ (X.one S (δ (.last n) * χ⁻¹)).sub s := fun g m s => by
    have hδ2 : (δ ∘ Fin.natAdd n) = fun _ : Fin 1 => δ (.last n) * χ⁻¹ * χ := funext fun i => (congrFun ed i).trans e2.symm
    have m' : g ∈ coef S (cong p K 1) (X.principalSeriesAt R S (δ ∘ Fin.natAdd n)) := m
    rw [hδ2] at m'
    exact BorelIwasawa.twist_mem X cl m'
  have M2 : ∀ g ∈ coef S (cong p K 1) (π2 X S δ), ArtinAllFields.EF.Op.DualOperator.tf X ξ (Ideal.Quotient.mk 𝔟 ∘ g) ∈ coef S (cong p K 1) (ArtinAllFields.EF.Rat.CompressionRigidity.unit (R ⧸ 𝔟) X S (R ⧸ 𝔟)) := fun g m => by
    rw [← ft]; exact ch2.sub [] _ (mem2 g m [])
  obtain ⟨TB, A, c₀, hA, hc, h3, h4⟩ := exists_face stH (isProdH X S B δ hδ V) (π' := (hB X 𝔫 S δ 𝔟 χ ι).π) ok w clξ M0 M1 M2 false
  have h3' := h3 TW fun s f m => by rw [fW s f m, em, key]
  let T₁ := TE.comp ((Face.low X S (Face.twSub X S 1 (π0 X S B δ V))).map (Face.low X S (π0 X S B δ V)) id (Face.tw 1 R X))
  let T₂ := (RankOneChains.chg X S (δ (.last n) * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1).comp (twTwo X S δ χ (δ (.last n) * χ⁻¹))
  have h4' := h4 T₁ T₂ (fun s f m => by
      simp only [T₁, LinearMap.comp_apply, etw]
      rw [(t₁.sys ∅).map_of m, List.map_id]
      exact (fE s _ ((t₁.mem f).2 m)).trans (congrArg (Sys.of _ s) (kt f)))
    (fun s g m => by
      simp only [T₂, LinearMap.comp_apply]
      rw [show twTwo X S δ χ (δ (.last n) * χ⁻¹) (Sys.of _ s g) = Sys.of _ s (X.twist (fun x => (χ x : R)) g) by
        simpa only [List.map_id] using mT.map_of m]
      exact (ch2.of (mem2 g m s)).trans (congrArg (Sys.of _ s) (ft g)))
  have hface : ∀ y, TensorProduct.map TE T₂ (face X S B δ V y) = A (TB y) := fun y => by
    rw [← h4' y]
    simp only [face, Face.faceMap, LinearMap.comp_apply]
    suffices ∀ z, TensorProduct.map TE T₂ (((Face.low X S (Face.twSub X S 1 (π0 X S B δ V))).map (Face.low X S (π0 X S B δ V)) id (Face.tw 1 R X)).rTensor (Face.low X S (π2 X S δ)).Ch z) = TensorProduct.map T₁ T₂ z from this _
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a a' => simp only [T₁, TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
    | add a a' ha ha' => simp only [map_add, ha, ha']
  refine kos_of (u := u) (τ := τ) (ψ := ψ) X hδ le cl k hk k3 V (hB X 𝔫 S δ 𝔟 χ ι) ?modp E Bf TE TB (fun i => (i / 2).negOnePow) (fun i => (i / 2).negOnePow) (fun J => ⟨((((deg K * n : ℕ) : ℤ) + J.card) / 2).negOnePow * (J.card : ℤ).negOnePow, fun i => ?hsg⟩) ?hE' ?hB' A hA hface c₀ hc
  case hsg =>
    rw [negOnePow_add_div_two, Int.negOnePow_add]
    simp only [mul_assoc]
    rw [← mul_assoc _ _ (J.card : ℤ).negOnePow, Int.units_mul_self, one_mul]
    ac_rfl
  case modp =>
    obtain ⟨_, hf⟩ := comparisonHyp_modp_and_exactAbove_twisted (r := r) (q := q) X 𝔫 pos s
    exact (hf R S δ χ u τ ψ 𝔟 hδ cl hs ba ne hp ι).2.2.1
  case hE' => exact fun i x => (hE i x).trans (Units.smul_def _ _).symm
  case hB' =>
    exact hBf_of hδ le (hB X 𝔫 S δ 𝔟 χ ι) ok Bf W incl (fun i => (i / 2).negOnePow) TW (fun i x => (hW i x).trans (Units.smul_def _ _).symm) TB h3'

example (pos : n ≠ 0) (s : ℕ) : True := by
  have := bridge_fromE (q := q) (r := r) X 𝔫 pos s (hP_final X 𝔫 pos s)
  trivial

end ArtinAllFieldsProofs.StageKoszulMapReduction
