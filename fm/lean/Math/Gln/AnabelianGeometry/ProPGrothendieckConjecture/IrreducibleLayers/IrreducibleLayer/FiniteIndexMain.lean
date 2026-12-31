import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.FieldCaseStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.InnerGroupReducible
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.CurveSecondHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.Part03

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem exists_branchedGaloisCover_over_openSubgroup (jf : SingleIrreducibleLayerTheorem) {K Ω E : Type} [Field K] [CharZero K] (pt : IsFiniteOverPurelyTranscendental₂ K) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    (ι : Nonempty (Ω →+* Qb p)) (Y : ClosedProPSurfaceGroup p) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Y.Q →* E} {π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} {κ} (ex : TowerLevels₃.IsGaloisExtensionBy j π κ)
    (ce : TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n})
    (gl : G1 p ((↑) '' (((Ge _).comap π).map κ : Set (MulAut Y.Q)))) : ∃ T : BranchedGaloisCover Ω Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B := by
  obtain ⟨jc, ji, πc, πo, πk, hκ⟩ := ex
  obtain ⟨B, AB, hs, ic⟩ := exists_integral_element_cutting_open_subgroup A _ πo
  have le : adjoin K (A : Set Ω) ≤ adjoin K (B : Set Ω) := adjoin.mono _ _ _ AB
  have := hs_alg le
  let π' : E →* (Ω ≃ₐ[adjoin K (B : Set Ω)] Ω) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x
  have up : ∀ s : Ω ≃ₐ[adjoin K (B : Set Ω)] Ω, ∃ t ∈ π.range, ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩, (hs _).2 fun x u => s.commutes ⟨x, u⟩, fun _ => rfl⟩
  have su : Function.Surjective π' := fun s => let ⟨_, ⟨e, rfl⟩, u⟩ := up s; ⟨e, AlgEquiv.ext u⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin K (B : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra ic
  have H := jf p K Y.odd pt Ω Y.Q E _ B _ j π' rfl rfl jc ji ct su kr (fun n hn s h => by
    obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := ce t ⟨n.comap φ.symm, Ideal.comap_isMaximal_of_equiv φ.symm, φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _))⟩ v
    refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
    have := hκ e q
    rw [z, MulAut.one_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm) Y.g Y.a Y.b Y.sf Y.pro
  have ge : (Ge _).comap π' = (Ge _).comap π := SetLike.ext fun e => (mem_Ge_iff_fixes_algebraic _ (π' e)).trans (mem_Ge_iff_fixes_algebraic _ (π e)).symm
  exact familyTower_holds p Y Ω _ E j π' κ ι ⟨jc, ji, ct, by rw [π'.range_eq_top.2 su]; exact isOpen_univ, kr, hκ⟩ (H (irreducible_layer_mono (by rintro _ ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨e, ge.ge a, hκ e⟩) gl))
theorem fieldCaseHyperbolicCriterion_of (bj : CofinalLevelsDetermine) (kb : HyperbolicCriterionOneLayer) (jf : SingleIrreducibleLayerTheorem) (pf : FiniteOverTranscendentalClosure) : FieldCaseHyperbolicCriterion := by
  rintro p _ P K _ _ hp hP pt Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 rf kp
  replace pt := pt.elim id (pf K).1
  have sK := subPadic_of_finiteOverPurelyTranscendental p pt
  refine ⟨fun s => ?_, fun c U => ((kb p P K hp hP sK Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 rf kp).2 c U).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : Algebra.EssFiniteType K (adjoin K (A : Set Ω)) := essFiniteType_iff.2 ⟨A, rfl⟩
  have sF : IsSubPadic p (adjoin K (A : Set Ω)) := vs_holds₂ p K _ (fg_top _ _) sK
  have ι := (emb p Ω _ sF).1
  have : j.range.Normal := hk ▸ inferInstance
  let φ := MonoidHom.ofInjective ij
  obtain ⟨κ, hκ⟩ : ∃ κ : E →* MulAut Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have kq : IsStableUnderAction κ (⋃₀ 𝓘) := fun e x hx => by
    obtain ⟨y, a, b⟩ := kp e x hx
    exact ij (b.trans (hκ e x).symm) ▸ a
  have kc := continuous_action_of_isGaloisExtensionBy ex
  suffices key : ∀ l : ProPLevel p (⋃₀ 𝓘), MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup → G1 p {c | ∃ e, π e ∈ Ge _ ∧ InducesOnLevel j l e c} → HasInfiniteOuterImageOnLevel j π l ∧ ∃ T : BranchedGaloisCover Ω l.Y.Q, l.ActsOnLevelTowerNearOne π κ T from
    ⟨bj p Ω Q hp ι _ E j π κ sF ex P 𝓘 hP rf kq sπ fun U => (s U).imp fun l ⟨lU, cr, gl⟩ => ⟨lU, fun e => cr.2 _ (kc e), (key l cr gl).2⟩, (s ⊤).imp fun l h => (key l h.2.1 h.2.2).1⟩
  intro l cr gl
  have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
  obtain ⟨α, a⟩ := exists_action_on_level₂ l kc kq ko
  have ad : ∀ e c, InducesOnLevel j l e c ↔ c = α e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a e).2 d)
  obtain ⟨Ω₀, _, _, _, M, C, h, mc⟩ := rf
  obtain ⟨-, _, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩ ⟨Ω₀, _, _, ‹_›, M, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ => False.elim⟩
  obtain ⟨R, E₁, _, _, _, _, _, m, j1, π1, κ1, mc, ms, ex1, hm, ce⟩ := exists_marked_extension_of_level l ex (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 kq ko
  have km : ∀ e, κ1 (m e) = α e := fun e => DFunLike.coe_injective ((ad _ _).1 ((inducesOnLevel_iff ij hκ _ _).2 (hm e).2))
  let G := ((Ge _).comap π).map α
  let G' := ((Ge _).comap π1).map κ1
  have le : G' ≤ G := by
    rintro _ ⟨e, a, rfl⟩
    obtain ⟨e, rfl⟩ := ms e
    exact ⟨e, show π e ∈ Ge _ from (hm e).1 ▸ a, (km e).symm⟩
  have inn : MulAut.conj.range ≤ G' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨j1 y, show π1 (j1 y) ∈ Ge _ by rw [show π1 (j1 y) = 1 from ex1.2.2.2.2.1.ge ⟨y, rfl⟩]; exact one_mem _, MulEquiv.ext fun x => ex1.2.1 (by rw [ex1.2.2.2.2.2]; simp)⟩
  have ix : G'.relIndex G ≠ 0 := fun z => by
    rw [← Subgroup.relIndex_comap] at z
    have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
    have z' := Subgroup.relIndex_eq_zero_of_le_left (H := R.toSubgroup ⊓ (Ge _).comap π) (K := G'.comap α) (fun e a => ⟨m ⟨e, a.1⟩, show π1 _ ∈ Ge _ from (hm _).1 ▸ a.2, km _⟩) z
    rw [Subgroup.inf_relIndex_right] at z'
    exact Subgroup.FiniteIndex.index_ne_zero z'
  replace gl : G1 p (cs G) := irreducible_layer_mono (by exact fun c ⟨e, x, y⟩ => ⟨_, ⟨e, x, rfl⟩, ((ad e c).1 y).symm⟩) gl
  have cG : ∀ k ∈ G, Continuous k := by rintro _ ⟨e, -, rfl⟩; exact (a e).1
  refine ⟨(hasInfiniteOuterImageOnLevel_iff π ad).2 ⟨cr, by_contra fun z => not_irreducible_layer_conj_range p l.Y.Q _ l.Y.a l.Y.b _ hp (fun U o _ => l.Y.pro ⟨U, o⟩) l.Y.sf le_rfl
    (by rintro _ ⟨q, rfl⟩; exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩) (irreducible_layer_of_relIndex_ne_zero l.Y cG (inn.trans le) le_rfl z gl)⟩, ?_⟩
  obtain ⟨T, t1, t2⟩ := exists_branchedGaloisCover_over_openSubgroup jf pt A ι l.Y ex1 (by
    rintro s ⟨n, a', b⟩ -
    obtain ⟨e, c, d⟩ := ur n a' s b
    have o : κ e = 1 := MulEquiv.ext fun q => ij (by rw [hκ, d, mul_inv_cancel_right]; rfl)
    exact ⟨m ⟨e, ce e o⟩, (hm _).1.trans c, (km _).trans (MulEquiv.ext (l.sur.forall.2 fun u => (((a e).2 _).2 rfl u u (by rw [o]; rfl)).symm))⟩)
    (irreducible_layer_of_relIndex_ne_zero l.Y cG le inn ix gl)
  refine ⟨T, t1, fun B => ?_⟩
  obtain ⟨U, hU⟩ := t2 B
  refine ⟨⟨(U.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage mc)⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨τ, a⟩ := hU _ he
  rw [(hm e).1] at a
  exact ⟨τ, _, a, (hm e).2⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
