import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.KernelAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.GeometricKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.RestrictedGroup

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter MvPolynomial Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical
open scoped Pointwise Matrix IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {A : Subgroup Z.E}
theorem normaliser_nr (ε : Z.E) (R : Z.E → Prop) : Z.HoldsNearOne (A.map (MulAut.conj ε).toMonoidHom) R ↔ Z.HoldsNearOne A fun a => R (ε * a * ε⁻¹) := by
  have c : ∀ e : Z.E, Continuous (MulAut.conj e).toMonoidHom := fun e => (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨fun ⟨U, hU⟩ => ⟨U.comap _ (c ε), fun a m u => hU _ ⟨a, m, rfl⟩ u⟩, fun ⟨U, hU⟩ => ⟨U.comap _ (c ε⁻¹), ?_⟩⟩
  rintro _ ⟨a, ha, rfl⟩ m
  exact hU a ha (by simpa [mul_assoc] using m)
theorem normaliser_lo (lo : Z.Lo A) {ε : Z.E} (h : Z.pr ε = 1) : Z.Lo (A.map (MulAut.conj ε).toMonoidHom) := by
  have k : ∀ a, Z.pr (ε * a * ε⁻¹) = Z.pr a := fun a => by simp [h]
  refine ⟨(lo.1.isCompact.image ((continuous_const.mul continuous_id).mul continuous_const)).isClosed, fun x m => ⟨ε⁻¹ * x * ε, lo.2.1 ((normal_range_j Z).conj_mem' x m ε), by simp [mul_assoc]⟩, ?_, ?_⟩
  · rw [Subgroup.map_map, show Z.pr.comp (MulAut.conj ε).toMonoidHom = Z.pr from MonoidHom.ext k]; exact lo.2.2.1
  · rintro _ ⟨a, m, rfl⟩ e
    obtain ⟨q, hq⟩ := lo.2.2.2 a m ((k a).symm.trans e)
    refine ⟨Z.κ ε q, MulEquiv.ext fun x => ?_⟩
    show Z.κ (ε * a * ε⁻¹) x = _
    simp [hq]
theorem Wk_map_conj_eq {ε : Z.E} (h : Z.pr ε = 1) (hc : CommutesOnHomology Z A (Z.κ ε)) (N : OpenSubgroup Y.Q) (hN : ∀ κ : MulAut Y.Q, Continuous κ → ∀ u ∈ N, κ u ∈ N) :
    Z.WeightHomSpan₂ (A.map (MulAut.conj ε).toMonoidHom) N 0 = Z.WeightHomSpan₂ A N 0 := by
  unfold Ac.WeightHomSpan₂
  congr 1
  ext l
  refine and_congr_right fun hl => ?_
  rw [normaliser_nr]
  obtain ⟨U', hU'⟩ := hc N hN
  have k : ∀ a ∈ A, a ∈ U' → ∀ u ∈ N, l (Z.κ (ε * a * ε⁻¹) u) = l (Z.κ a u) := fun a m m' u hu => by
    have := hU' a m m' l hl _ (hN _ (continuous_kappa₂ ε⁻¹) u hu)
    simpa using this.symm
  have k' : ∀ a, Z.pr (ε * a * ε⁻¹) = Z.pr a := fun a => by simp [h]
  refine ⟨fun ⟨U, hU⟩ => ⟨U ⊓ U', fun a m n u hu => ⟨hN _ (continuous_kappa₂ _) u hu, ?_⟩⟩, fun ⟨U, hU⟩ => ⟨U ⊓ U', fun a m n u hu => ⟨hN _ (continuous_kappa₂ _) u hu, ?_⟩⟩⟩
  · rw [← k a m n.2 u hu, ← k' a]; exact (hU a m n.1 u hu).2
  · rw [k a m n.2 u hu, k' a]; exact (hU a m n.1 u hu).2
theorem normaliser_w0 [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (lo : Z.Lo A) {A' : Subgroup Z.E} (k : ∀ N : OpenSubgroup Y.Q, ∃ N' ≤ N, Z.WeightHomSpan₂ A N'.toSubgroup 0 = Z.WeightHomSpan₂ A' N'.toSubgroup 0) {h : ℕ} (O) (x : Ix h → Y.Q) (ζ) :
    Z.W0 A O x ζ ≤ Z.W0 A' O x ζ := Submodule.span_mono fun _ ⟨ψ, c, a, b, d, N, m⟩ =>
  have ⟨N', le, e⟩ := k N
  ⟨ψ, c, a, b, d, N', e ▸ ((weightCriterion_wk_holds p Y Z A lo).2 N).2.2.1 N' le 0 m⟩
theorem normaliser_auxiliary_of_Ly_of_Cz [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {G : Type} [Group G] [Fintype G] {h : ℕ} {r : Y.Q →* G} {x : Ix h → Y.Q} (hL : IsDeepLayerWithGenerators p Y.g r x) {S₁ S' : NodalCurveWithGroup p Y.Q Y.g} {ω₁ ω' ρ₁ ρ' F₀ F'} (hC₁ : IsLayerChowData (h := h) S₁ r ω₁ ρ₁ F₀)
    (hC' : IsLayerChowData (h := h) S' r ω' ρ' F') (d₁ : Dim p (S₁.CocycleValueSpan r.ker x)) (f : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, S₁.CocycleValueSpan r.ker x ζ = S'.CocycleValueSpan r.ker x ζ) (κ' : MulAut G) (n : ℕ) :
    GridRelations h (4 * h - 4) (fun q => ρ₁ (κ' q)) F₀ n = GridRelations h (4 * h - 4) (fun q => ρ' (κ' q)) F' n := by
  have jb := tower_gridRelationsBaseChange
  obtain ⟨ρ₀, -, hA⟩ := periodMatrixExists_holds p Y.Q G Y.g h r x Y.pro hL ⟨Y.a, Y.b, Y.sf⟩
  obtain ⟨A₁, F₁, hA₁, hP₁, -, hs₁, -, he₁⟩ := hA S₁ ω₁ ρ₁ _ hC₁
  obtain ⟨A₂, F₂, hA₂, hP₂, -, hs₂, -, he₂⟩ := hA S' ω' ρ' _ hC'
  have h2 : 2 ≤ h := by obtain ⟨x', -, hx⟩ := hL.2.2.1; exact hx.1
  obtain ⟨u, hu, hF⟩ := periodRigidity_holds p Y.Q G Y.g h r x Y.pro hL S₁ S' F₁ F₂ d₁ f ⟨_, _, _, _, hC₁, hA₁, hP₁⟩ ⟨_, _, _, _, hC', hA₂, hP₂⟩
  obtain ⟨c₁, hc₁, hv₁⟩ := eval_eq_mul_eval_of_isNormalisedPullback hP₁
  obtain ⟨c₂, hc₂, hv₂⟩ := eval_eq_mul_eval_of_isNormalisedPullback hP₂
  have J := (jb ℂ_[p] G h (4 * h - 4) h2 (Ix h) (fun q => ρ₀ (κ' q)) F₂ n).2 (Fin h)
  have E₁ := J (fun q => (ρ₁ (κ' q)).map (algebraMap _ ℂ_[p])) _ A₁ (u * c₁) (mul_ne_zero hu hc₁) hs₁ (fun q => he₁ _)
    (fun a b => by rw [hF, smul_eval, hv₁, mul_assoc])
  have E₂ := J (fun q => (ρ' (κ' q)).map (algebraMap _ ℂ_[p])) _ A₂ c₂ hc₂ hs₂ (fun q => he₂ _) hv₂
  have E := E₁.symm.trans E₂
  rw [(jb (Qb p) G h (4 * h - 4) h2 (Fin h) (fun q => ρ₁ (κ' q)) _ n).1 ℂ_[p] (algebraMap _ _),
    (jb (Qb p) G h (4 * h - 4) h2 (Fin h) (fun q => ρ' (κ' q)) _ n).1 ℂ_[p] (algebraMap _ _)] at E
  have E' := le_antisymm (eq_desc_le _ _ E.le) (eq_desc_le _ _ E.ge)
  exact E'
end
theorem ri_of_ua : UniversalActionExists → SmoothFibreRigidity := by
  intro ua p _ Y Z A lo X t S we h2 fi k0
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  obtain ⟨Z', u1, u2⟩ := ua p Y
  obtain ⟨φ, cφ, hφ⟩ := u2 Z
  have fj : ∀ q, φ (Z.j q) = Z'.j q := fun q => (u1 _ 1 (continuous_kappa₂ (Z.j q))).unique ⟨(hφ _).1, (hφ _).2.trans (Z.inn 1 q).2⟩ ⟨by rw [kappa_j_eq_conj, kappa_j_eq_conj], (Z'.inn 1 q).2⟩
  have lo1 : Z'.Lo (A.map φ) := ⟨(lo.1.isCompact.image cφ).isClosed, by rintro _ ⟨q, rfl⟩; exact ⟨_, lo.2.1 ⟨q, rfl⟩, fj q⟩,
    by rw [Subgroup.map_map, show Z'.pr.comp φ = Z.pr from MonoidHom.ext fun e => (hφ e).2]; exact lo.2.2.1,
    by rintro _ ⟨a, m, rfl⟩ e; rw [(hφ a).1]; exact lo.2.2.2 a m ((hφ a).2.symm.trans e)⟩
  obtain ⟨g1, g2⟩ := commonOpenPartGerm_holds p Y Z A lo Z' _ ⊤ (φ.comp (Subgroup.subtype _)) lo1 (by simp) (cφ.comp continuous_subtype_val) (fun q => ⟨⟨_, trivial⟩, rfl, fj q⟩)
    (fun e => (hφ e).symm) (by rintro _ ⟨a, m, rfl⟩; exact ⟨⟨a, trivial⟩, m, rfl⟩) fun e m => ⟨_, m, rfl⟩
  have we1 := we_of_germActsThrough g2 we
  have h21 := near_second_homology_of_germActsThrough g2 h2
  have fi1 := fi_of_germActsThrough g1 fi
  have sg : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  obtain ⟨lev, smt, -⟩ := frattiniTowerStatements_holds p Y
  obtain ⟨G, _, _, r, h, x, fs, dec⟩ := lev sg
  choose ω ρ F hz using fun l => (chx_holds p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 S).1
  have hh : ∀ l, 2 ≤ h l := fun l => by obtain ⟨_, -, k⟩ := (fs.2 l).1.2.2.1; exact k.1
  have fo : ∀ l, C.IsFormWithoutRadical (4 * h l - 4) (F l) := fun l => (chx_holds p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 S).2 _ _ _ (hz l)
  obtain ⟨T, s, hT, hω⟩ := smt sg G r h x _ _ _ fs (fun l => ⟨dec l, _, hz l⟩) k0
  have hi : Nonempty (Qb p →+* PadicAlgCl p) := ⟨.id _⟩
  obtain ⟨N0, hN0⟩ := tower_allTowerPrimeProperty p _ Y.Q _ _ sg T hT
  obtain ⟨N', hN'⟩ := allTowerLevelOne_holds p _ Y.Q _ _ sg hi T hT ⊤
  obtain ⟨M, hM⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one N'.isClopen N'.one_mem
  refine ⟨M.toOpenSubgroup, fun c cc ch hc => ?_⟩
  obtain ⟨ε, ⟨rfl, e1⟩, -⟩ := u1 c 1 cc
  have ch1 : CommutesOnHomology Z' (A.map φ) (Z'.κ ε) := fun O hO => near_relation_of_germActsThrough g2 (fun _ κ => ∀ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → ∀ u ∈ O, l (κ (Z'.κ ε u)) = l (Z'.κ ε (κ u))) (ch O hO)
  have lo2 := normaliser_lo lo1 e1
  obtain ⟨we2, h22⟩ := weights_and_normality_map_conj lo1 e1 ⟨we1, h21⟩
  have wk : ∀ N : OpenSubgroup Y.Q, ∃ N' ≤ N, Z'.WeightHomSpan₂ ((A.map φ).map (MulAut.conj ε).toMonoidHom) N'.toSubgroup 0 = Z'.WeightHomSpan₂ (A.map φ) N'.toSubgroup 0 := fun N =>
    have ⟨l, hl⟩ := (fs.1.2 N).exists
    ⟨⟨(r l).ker, (fs.1.1 l).2⟩, hl, Wk_map_conj_eq e1 ch1 _ fun κ a u m => ((fs.2 l).2.1 κ a u).2 m⟩
  obtain ⟨τ, hτ, -⟩ := aISO_holds₂ p _ Y.Q _ _ sg hi T G r (.refl _) (Z'.κ ε) hT fs.1 (fun l => (fs.2 l).2.1 _ cc) ((fs.1.2 N0).mono fun l hl => by
    have hL := (fs.2 l).1
    obtain ⟨κ', hκ⟩ := exists_mulAut_induced_of_surjective (r l) hL.1 _ ((fs.2 l).2.1 _ cc)
    obtain ⟨_, -, hA⟩ := periodMatrixExists_holds p Y.Q (G l) Y.g _ _ _ Y.pro hL ⟨Y.a, Y.b, Y.sf⟩
    obtain ⟨B, -, hB, -⟩ := hA S _ _ _ (hz l)
    obtain ⟨S₁, ω₁, ρ₁, -, -, -, hS₁, hρ₁, hC₁, -⟩ := trn_holds p Y Z' _ lo1 _ _ _ _ X t S ε κ' _ _ _ B hL fi1 hκ (hz l) hB
    have hsy : Y.IsSurfaceSystemOf (r l).ker (x l) := ⟨hL.2.1, hL.2.2.1⟩
    obtain ⟨f₁, d₁⟩ := fl_holds₃ p Y Z' _ lo2 _ _ _ S₁ hsy we2 h22 hS₁.2.1
    obtain ⟨f₂, -⟩ := fl_holds₃ p Y Z' _ lo1 _ _ _ S hsy we1 h21 fi1.2.1
    have mi : map ((1 : padicAbsGaloisGroup p) : Qb p →+* Qb p) (F l) = F l := MvPolynomial.map_id _
    rw [e1] at hρ₁ hC₁
    rw [mi] at hC₁
    have eq := orb_holds₂ (Qb p) (G l) _ _ (hh l) (ρ l) ((ρ l).comp κ'.toMonoidHom) _ _ (fo l) (fo l) fun n => by
      have := normaliser_auxiliary_of_Ly_of_Cz hL hC₁ (hz l) d₁ (fun m ζ z => by
        rw [f₁ m ζ z, f₂ m ζ z]
        exact le_antisymm (normaliser_w0 lo2 wk _ _ _) (normaliser_w0 lo1 (fun N => (wk N).imp fun _ a => ⟨a.1, a.2.symm⟩) _ _ _)) κ' n
      simp only [hρ₁] at this
      exact this
    obtain ⟨w, w0, w1⟩ := hω l
    have w2 := hN0 _ (r l) _ _ s hL.2.1 hl w0
    obtain ⟨w', v1, v2⟩ := (allTowerFirstProperty_holds _ Y.Q T (G l) (r l) _ w _ _ (hh l) w1).2.2 _ _ (eqv_symm_equiv κ'.toEquiv eq)
    obtain ⟨θ, t1, -⟩ := limitTowerFirstIsomorphism_holds _ Y.Q T (G l) (r l) _ w w' _ _ _ (.refl _) (Z'.κ ε) (hh l) w1 (by convert v1 using 1; exact MvPolynomial.map_id _) w2 (v2.trans w2) fun q => by
      rw [hκ]
      exact congrArg (ρ l) (κ'.symm_apply_apply _)
    exact ⟨θ, t1⟩)
  have k2 : ∀ d, Z'.κ ε d ∈ M.toSubgroup ↔ d ∈ M.toSubgroup := fun d =>
    ⟨fun h => by simpa using M.toSubgroup.mul_mem h (hc d), fun h => by simpa using M.toSubgroup.mul_mem h (M.toSubgroup.inv_mem (hc d))⟩
  obtain ⟨θ, ht⟩ := exists_ringAut_restrict_of_range_stable (fx (Qb p) T.af M.toSubgroup).val.toRingHom τ fun w => by
    have : ∀ w, w ∈ Set.range (fx (Qb p) T.af M.toSubgroup).val.toRingHom ↔ w ∈ fx (Qb p) T.af M.toSubgroup := fun w => ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨w, h⟩, rfl⟩⟩
    rw [this, this, tower_mem_fixedField_iff, tower_mem_fixedField_iff]
    refine ⟨fun h d hd => τ.injective (by rw [hτ.2.1, h _ ((k2 d).2 hd)]), fun h d hd => ?_⟩
    obtain ⟨d, rfl⟩ := (Z'.κ ε).surjective d
    rw [← hτ.2.1, h _ ((k2 d).1 hd)]
  replace ht : ∀ y, (θ y).1 = τ y.1 := ht
  have h3 := hN' M (fun d hd => hM hd) θ ⟨fun a => Subtype.ext ((ht _).trans (hτ.1 a)), fun q y y' hy => by
    have e := (tower_mem_fixedField_iff T _ _).1 (θ y).2 _ (hc q)
    rw [ht, hy, hτ.2.1, ← ht]
    conv_lhs => rw [← e, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
    rfl⟩
  obtain ⟨q, hq⟩ := exists_eq_mul_conj_of_eqOn_generators (T := T) (σ := RingEquiv.refl _) (τ := 1) (κ := 1) (S := fx (Qb p) T.af ⊤) (IntermediateField.adjoin_self _ _).symm ⟨fun _ => rfl, fun _ _ => rfl, by simp⟩ hτ fun z m =>
    have m' : z ∈ fx (Qb p) T.af M.toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun d _ => (tower_mem_fixedField_iff T _ _).1 m d trivial
    ((ht ⟨z, m'⟩).symm.trans (congrArg Subtype.val (h3 ⟨z, m'⟩ m))).symm
  exact ⟨q, by rw [hq, one_mul]⟩
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
