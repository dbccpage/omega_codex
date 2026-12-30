import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SmallTowerStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Measures.CocycleBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.UniversalNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.TowerStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection t0_op t0_le frattiniTowerStep_succ_le isLevelTrivialFormCocycle u2_lam corestriction_comap)
open ProPGrothendieck.SO.C (form_comp_conj)
open AbsoluteGrothendieck.SurfaceGroupFreeCover (IsCofinalOpenNormalTower Fam Fix Ext cor)
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k)
theorem pairing_D_pow_right (i : ℕ) (n w : Γ.M) : Γ.I i n ((Γ.D ^ k) w) = (-1) ^ k * Γ.I i ((Γ.D ^ k) n) w := by
  rw [g1_adj, ← mul_assoc, ← mul_pow]
  simp
theorem D_pow_D_eq_zero (w : Γ.M) : (Γ.D ^ k) (Γ.D w) = 0 := by
  rw [← Module.End.mul_apply, ← pow_succ, Γ.du.2.1]
  rfl
theorem topCocycle_pairing_floor_eq_zero (h1 : H1 (p := p) V) (i : ℕ) {v : O} (hv : v ∈ V i) (m : Γ.M) : Γ.I i m ((Γ.D ^ k) (Γ.c v)) = 0 := by
  obtain ⟨μ, hμ, e⟩ := h1 (fun y i x => Γ.I i (Γ.ρ x m) ((Γ.D ^ k) (Γ.c y))) (fun y => Γ.iv.2.1 m _)
    (fun i x => by
      simp only [pairing_D_pow_right]
      exact continuous_const.mul ((Γ.co.2.2.1 i _).comp Γ.co.2.2.2))
    (fun y y' i x => by
      rw [Γ.du.2.2.2.1 y y', map_add, map_add, D_pow_rho_comm, rho_mul_apply₂, g1_mv Γ i y⁻¹, inv_inv])
    (fun y hy => by
      obtain ⟨w, hw⟩ := Γ.du.2.2.2.2 y hy
      funext i x
      rw [← hw, D_pow_D_eq_zero, map_zero]
      rfl)
  have a : Γ.I i (Γ.ρ 1 m) ((Γ.D ^ k) (Γ.c v)) = μ i (v⁻¹ * 1) - μ i 1 := e v i 1
  have b := (hμ i 1).1 v⁻¹ (inv_mem hv)
  rw [one_mul] at b
  rwa [g1_r1, mul_one, b, sub_self] at a
end
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q}
theorem inv_conj_mem_Vn_of_Ch (ch : IsOpenNormalChain p (RelativeTowerStep X O)) (j : ℕ) {z w : Y.Q} (hz : z ∈ FrattiniTowerStep X O j) (hw : w ∈ O) : w⁻¹ * z * w ∈ FrattiniTowerStep X O j :=
  (ch.2.2.2.1 j).1.conj_mem' ⟨z, t0_le j hz⟩ hz ⟨w, hw⟩
theorem inv_conj_mem_Hs_of_Ch (ch : IsOpenNormalChain p (RelativeTowerStep X O)) {z w : Y.Q} (hz : z ∈ FrattiniTowerIntersection X O) (hw : w ∈ O) : w⁻¹ * z * w ∈ FrattiniTowerIntersection X O :=
  Subgroup.mem_iInf.2 fun j => inv_conj_mem_Vn_of_Ch ch j (Subgroup.mem_iInf.1 hz j) hw
theorem twr_comap_Hs_Vn (oO : IsOpen (O : Set Y.Q)) (ch : IsOpenNormalChain p (RelativeTowerStep X O)) :
    IsCofinalOpenNormalTower ((FrattiniTowerIntersection X O).comap O.subtype) fun i => (FrattiniTowerStep X O i).comap O.subtype := by
  have oV := fun i => t0_op (X := X) oO i
  have dir : Antitone fun j => (FrattiniTowerStep X O j : Set Y.Q) := antitone_nat_of_succ_le fun j => SetLike.coe_subset_coe.2 (frattiniTowerStep_succ_le j)
  refine ⟨⟨fun z hz w => ?_⟩, ?_, ch.2.1, fun i => ⟨(ch.2.2.2.1 i).1, (ch.2.2.2.1 i).2, Subgroup.comap_mono (frattiniTowerStep_succ_le i),
    Subgroup.comap_mono (iInf_le _ i)⟩, fun B a b => ?_⟩
  · have := inv_conj_mem_Hs_of_Ch ch (z := z.1) (w := (w⁻¹ : O).1) hz (w⁻¹).2
    have e : ((w⁻¹ : O).1)⁻¹ * z.1 * (w⁻¹ : O).1 = (w * z * w⁻¹ : O).1 := by simp
    show ((w * z * w⁻¹ : O) : Y.Q) ∈ FrattiniTowerIntersection X O
    rw [← e]
    exact this
  · refine IsClosed.preimage continuous_subtype_val (?_ : IsClosed ((FrattiniTowerIntersection X O : Subgroup Y.Q) : Set Y.Q))
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (oV i)
  · exact (CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (FrattiniTowerStep X O i : Set Y.Q)) dir.directed_ge
      (fun i => Subgroup.isClosed_of_isOpen _ (oV i)) fun y w => (oO.isOpenMap_subtype_val _ a).mem_nhds
        ⟨⟨y, t0_le 0 (Set.mem_iInter.1 w 0)⟩, b (Subgroup.mem_iInf.2 (Set.mem_iInter.1 w)), rfl⟩).imp fun i c y w => by
      obtain ⟨z, m, e⟩ := c w
      exact Subtype.ext e ▸ m
theorem topCocycleBound_core {σ : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O (RelativeTowerStep X O) σ k) (π : Y.Q → Γ.M) {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (dp : TwoFormsKillEachFloor X O)
    (h1 : H1 (p := p) (RelativeTowerStep X O)) (dg : FixedFamiliesExtend X O O.subtype) (hI : IsDualityPairingFamily I) (sur : π '' FrattiniTowerIntersection X O = Set.univ)
    (hz : ∀ z : O, z.1 ∈ FrattiniTowerIntersection X O → ∀ y : O, Γ.ρ y (π z) = π (y * z * y⁻¹) ∧ (y.1 ∈ FrattiniTowerIntersection X O → ∀ i, Γ.I i (π y) (π z) = I (FrattiniTowerStep X O i) y z)) :
    ∃ h, Γ.IsPowerCoboundary h := by
  obtain ⟨oO, ch, -⟩ := dp
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := SO.V.profinite_of_isClosed₃ (O.isClosed_of_isOpen oO)
  have oV := fun i => t0_op (X := X) oO i
  have lV := fun i => t0_le (X := X) (V := O) i
  have anti : Antitone fun i => FrattiniTowerStep X O i := antitone_nat_of_succ_le fun i => frattiniTowerStep_succ_le i
  have lH : ∀ i, FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := fun i => iInf_le _ i
  have lO : FrattiniTowerIntersection X O ≤ O := (lH 0).trans (lV 0)
  have ho : ∀ i {w}, w ∈ FrattiniTowerStep X O i → IsZeroExtendedHom (FrattiniTowerStep X O i) (I (FrattiniTowerStep X O i) w) := fun i w hw => ((hI _ (oV i)).1 _).2 ⟨w, hw, rfl⟩
  have K1 : ∀ i {w r}, w ∈ FrattiniTowerIntersection X O → r ∈ FrattiniTowerIntersection X O → I (FrattiniTowerStep X O i) w r = Γ.I i (π w) (π r) := fun i w r hw hr =>
    ((hz ⟨r, lO hr⟩ hr ⟨w, lO hw⟩).2 hw i).symm
  have K2 : ∀ (y : O) {r}, r ∈ FrattiniTowerIntersection X O → Γ.ρ y⁻¹ (π r) = π (y.1⁻¹ * r * y.1) := fun y r hr => by
    have := (hz ⟨r, lO hr⟩ hr y⁻¹).1
    simpa using this
  have sj : ∀ m : Γ.M, ∃ w ∈ FrattiniTowerIntersection X O, π w = m := fun m => sur.ge (Set.mem_univ m)
  choose a ha ea using fun y : O => sj ((Γ.D ^ k) (Γ.c y))
  obtain ⟨f, hf⟩ : ∃ f : ℕ → O → O → ℤ_[p], ∀ i y z, f i y z = I (FrattiniTowerStep X O i) (a y) (O.subtype z) := ⟨_, fun _ _ _ => rfl⟩
  have F1 : ∀ i y (r : O), r.1 ∈ FrattiniTowerIntersection X O → f i y r = Γ.I i ((Γ.D ^ k) (Γ.c y)) (π r) := fun i y r hr => by
    rw [hf, ← ea]
    exact K1 i (ha y) hr
  have hm : ∀ i y, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn ((FrattiniTowerStep X O i).comap O.subtype) (f i y) := fun i y => by
    have h := ho i (lH i (ha y))
    rw [funext (hf i y)]
    exact ⟨(h.1.comp continuous_subtype_val).continuousOn, fun a u b v => h.2.2 _ u _ v⟩
  have cf : isLevelTrivialFormCocycle ((FrattiniTowerIntersection X O).comap O.subtype) (fun i => (FrattiniTowerStep X O i).comap O.subtype) f := by
    refine ⟨hm, fun i y y' r hr => ?_, fun i v hv r hr => ?_, fun i j ij y z hz' => ?_⟩
    · have hr0 : r.1 ∈ FrattiniTowerIntersection X O := hr
      have hr' : ((y⁻¹ * r * y : O) : Y.Q) ∈ FrattiniTowerIntersection X O := inv_conj_mem_Hs_of_Ch ch hr0 y.2
      rw [F1 _ _ _ hr0, F1 _ _ _ hr0, F1 _ _ _ hr', Γ.du.2.2.2.1, map_add, D_pow_rho_comm, map_add, LinearMap.add_apply, g1_mv, K2 y hr0]
      rfl
    · have hr0 : r.1 ∈ FrattiniTowerIntersection X O := hr
      rw [F1 _ _ _ hr0, form_antisymm, topCocycle_pairing_floor_eq_zero Γ h1 i hv, neg_zero]
    · rw [hf, funext (hf j y)]
      exact (((hI _ (oV i)).2.2.2.1 _ (anti ij) (oV j) _ (lH j (ha y))).2.2 _ fun w hw => inv_conj_mem_Vn_of_Ch ch j hz' (lV i hw)).trans
        (corestriction_comap O.subtype (fun a m => ⟨⟨a, lV i m⟩, rfl⟩) fun a _ c w => by
          simpa using congrFun (form_comp_conj (ho j (lH j (ha y))) (inv_mem w)) _).symm
  obtain ⟨β, fam, hβ⟩ := u2_lam (twr_comap_Hs_Vn oO ch) ch.1 (fun i => (ch.2.2.1 (Nat.lt_succ_self i)).ne) cf
  have fix : Fix ((FrattiniTowerIntersection X O).comap O.subtype) (fun i => (FrattiniTowerStep X O i).comap O.subtype) β := fun i y => ⟨f i y⁻¹, hm i y⁻¹, fun r hr => by
    have := hβ i y⁻¹ r hr
    rw [inv_inv] at this
    exact this.symm⟩
  have ext := dg β fam fix
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Set Y.Q, ∀ i w, w ∈ K i ↔ w ∈ FrattiniTowerStep X O i ∧ ∀ r (hr : r ∈ FrattiniTowerIntersection X O), I (FrattiniTowerStep X O i) w r = β i ⟨r, lO hr⟩ :=
    ⟨fun i => {w | w ∈ FrattiniTowerStep X O i ∧ ∀ r (hr : r ∈ FrattiniTowerIntersection X O), I (FrattiniTowerStep X O i) w r = β i ⟨r, lO hr⟩}, fun _ _ => Iff.rfl⟩
  have ne : ∀ i, (K i).Nonempty := fun i => by
    obtain ⟨χ, hχ, eχ⟩ := ext i
    obtain ⟨l, hl, el⟩ := IR.exists_extension_of_additive_on_open (oV i) (fun y : FrattiniTowerStep X O i => χ ⟨y.1, lV i y.2⟩)
      (hχ.1.comp_continuous (continuous_subtype_val.subtype_mk _) fun y => y.2)
      fun a b => hχ.2 ⟨a.1, lV i a.2⟩ a.2 ⟨b.1, lV i b.2⟩ b.2
    obtain ⟨w, hw, ew⟩ := ((hI _ (oV i)).1 l).1 hl
    exact ⟨w, (hK i w).2 ⟨hw, fun r hr => by
      rw [ew, el ⟨r, lH i hr⟩]
      exact eχ ⟨r, lO hr⟩ hr⟩⟩
  have cl : ∀ i, IsClosed (K i) := fun i => by
    have e : K i = (FrattiniTowerStep X O i : Set Y.Q) ∩ ⋂ (r) (hr : r ∈ FrattiniTowerIntersection X O), {w | -I (FrattiniTowerStep X O i) r w = β i ⟨r, lO hr⟩} := by
      ext w
      rw [hK]
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_iInter, Set.mem_setOf_eq]
      exact and_congr_right fun _ => forall₂_congr fun r hr => by rw [(hI _ (oV i)).2.1 w r]
    rw [e]
    exact (Subgroup.isClosed_of_isOpen _ (oV i)).inter (isClosed_iInter fun r => isClosed_iInter fun hr =>
      isClosed_eq (ho i (lH i hr)).1.neg continuous_const)
  have dec : ∀ i, K (i + 1) ⊆ K i := fun i w hw => by
    obtain ⟨wv, hw⟩ := (hK _ _).1 hw
    refine (hK _ _).2 ⟨frattiniTowerStep_succ_le i wv, fun r hr => ?_⟩
    have c1 := ((hI _ (oV i)).2.2.2.1 _ (frattiniTowerStep_succ_le i) (oV (i + 1)) w wv).2.2 r fun y hy => inv_conj_mem_Vn_of_Ch ch (i + 1) (lH _ hr) (lV i hy)
    have c2 := corestriction_comap O.subtype (A := FrattiniTowerStep X O i) (C := FrattiniTowerStep X O (i + 1)) (fun a m => ⟨⟨a, lV i m⟩, rfl⟩)
      (β := I (FrattiniTowerStep X O (i + 1)) w) (z := ⟨r, lO hr⟩) fun a _ c hc => by
        simpa using congrFun (form_comp_conj (ho (i + 1) wv) (inv_mem hc)) _
    rw [c1, fam.2 i ⟨r, lO hr⟩ hr]
    refine c2.symm.trans (finsum_congr fun q => ?_)
    exact hw _ (inv_conj_mem_Hs_of_Ch ch hr q.out.1.2)
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K dec ne (cl 0).isCompact cl
  rw [Set.mem_iInter] at hw
  have wH : w ∈ FrattiniTowerIntersection X O := Subgroup.mem_iInf.2 fun i => ((hK i w).1 (hw i)).1
  have wβ : ∀ i r (hr : r ∈ FrattiniTowerIntersection X O), Γ.I i (π w) (π r) = β i ⟨r, lO hr⟩ := fun i r hr => by
    rw [← K1 i wH hr]
    exact ((hK i w).1 (hw i)).2 r hr
  refine ⟨π w, fun y => sub_eq_zero.1 (Γ.iv.2.2 _ fun i => LinearMap.ext fun m' => ?_)⟩
  obtain ⟨r, hr, rfl⟩ := sj m'
  have hr' := inv_conj_mem_Hs_of_Ch ch hr y.2
  have e1 : β i (y⁻¹ * ⟨r, lO hr⟩ * y) - β i ⟨r, lO hr⟩ = Γ.I i ((Γ.D ^ k) (Γ.c y)) (π r) :=
    (hβ i y ⟨r, lO hr⟩ hr).trans (F1 i y ⟨r, lO hr⟩ hr)
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.zero_apply, g1_mv, K2 y hr, wβ i _ hr', wβ i r hr, ← e1]
  exact sub_self _
end
theorem existsPowerCoboundary_of_rootTowerProperties (_ : AffineActionFrame) (tx : RootTowerProperties) (hh : RelativeTowerConditionsStatement) : ExistsPowerCoboundary := by
  intro p _ Y τ s q u a b c d k bk O σ Γ v π dp nn m dg
  obtain ⟨-, -, -, -, -, sur, -, I, hI, hz⟩ := m
  exact topCocycleBound_core Γ π dp (hh p Y _ O (tx p Y τ s q u a b c d k bk).1 dp nn) dg hI sur fun z h => (hz z h).2.2
end ProPGrothendieck.SO.A.B
