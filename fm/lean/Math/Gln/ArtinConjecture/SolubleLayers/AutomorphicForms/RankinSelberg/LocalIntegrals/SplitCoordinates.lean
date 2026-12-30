import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.Defs
import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingKirillovForms
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Loc.SplitCoordinates₂
open ArtinGalois.AutomorphicAnalyticInputs (cpt)
open ArtinGalois.PW (conjOf places)
open ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation (FixedTimesCentreSubgroup)
open ArtinGaloisProofs.a12_lift (cpt_jFin_self cpt_jFin_ne cpt_bar bar_bar bar_mul bar_jFin jFin_comm trivialInfinitePart_mul trivialInfinitePart_jFin)
open ArtinGaloisProofs.SupercuspidalFixedPlace (InCentralPeriodShell cut)
open SimpleTraceFormula.SupercuspidalOrbitalVanishing (z0)
theorem of_borel {G : Type} [Group G] [TopologicalSpace G] {m : MeasurableSpace G} (b : BorelSpace G) {Z : (G → ℂ) → ℂ} {ρ : Measure G} (h : ρ.IsHaarMeasure)
    (e : ∃ C : ℂ, C ≠ 0 ∧ ∀ F : G → ℂ, Continuous F → HasCompactSupport F → Z F = C * ∫ a, F a ∂ρ) : letI := borel G
    ∃ ρ : Measure G, ρ.IsHaarMeasure ∧ ∃ C : ℂ, C ≠ 0 ∧ ∀ F : G → ℂ, Continuous F → HasCompactSupport F → Z F = C * ∫ a, F a ∂ρ := by
  obtain ⟨rfl⟩ := b; exact ⟨ρ, h, e⟩

attribute [local instance high] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_measurableSpace_gl_adicCompletion ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_borelSpace_gl_adicCompletion
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k)

abbrev GLCompletion (N : ℕ) : Type := GL (Fin N) (w.adicCompletion k)
local instance : SimpleTraceFormula.LG (GLCompletion w N) := SimpleTraceFormula.SpectralComparison.iv w
local instance (priority := high) : SecondCountableTopology (GLCompletion w N) := SimpleTraceFormula.SpectralComparison.iv2 w

theorem c_cpt : Continuous (cpt (N := N) w) :=
  have : Continuous fun a : RamanujanSelberg.Ad k => a.2 w := (RestrictedProduct.continuous_eval w).comp continuous_snd
  Continuous.units_map _ (continuous_id.matrix_map this)

theorem c_bar : Continuous (g.bar (N := N)) := Continuous.units_map _ (continuous_id.matrix_map g.hc.1)

theorem c_single {I : Type} [DecidableEq I] {R S : I → Type} [∀ i, Zero (R i)] [∀ i, TopologicalSpace (R i)] [∀ i, SetLike (S i) (R i)]
    [∀ i, ZeroMemClass (S i) (R i)] (A : ∀ i, S i) (i) : Continuous (RestrictedProduct.single A i) := by
  let f (x : R i) : RestrictedProduct R (fun i => A i) (.principal {i}ᶜ) := ⟨Pi.single i x, fun u (n : u ≠ i) => by simp [n]⟩
  have c : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_single i)
  have := (RestrictedProduct.continuous_inclusion (𝓕 := .cofinite) (by simp)).comp c
  exact this

theorem c_j : Continuous (RamanujanSelberg.finitePlaceEmbedding w : _ → RamanujanSelberg.G k N) := by
  have c : Continuous (RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) w) :=
    c_single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) w
  have e (ι : w.adicCompletion k →ₙ+* RamanujanSelberg.Ad k) (h : Continuous ι) : Continuous (RamanujanSelberg.emb (n := N) ι) :=
    Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map h))
  exact e _ (continuous_const.prodMk c)

theorem exists_iso (N) : ∃ e : GLCompletion (conjOf w) N ≃ₜ* GLCompletion w N, ∀ y, cpt w (g.bar y) = e (cpt _ y) :=
  ⟨{ toFun := fun b => cpt w (g.bar (RamanujanSelberg.finitePlaceEmbedding _ b))
     invFun := fun a => cpt _ (g.bar (RamanujanSelberg.finitePlaceEmbedding w a))
     left_inv := fun b => by beta_reduce; rw [bar_jFin g w, cpt_jFin_self, cpt_bar, cpt_jFin_self, ArtinGaloisProofs.a12_lift.map_symm_map_completionEquiv]
     right_inv := fun a => by beta_reduce; rw [cpt_bar g w, cpt_jFin_self, ← cpt_bar g w, bar_bar, cpt_jFin_self]
     map_mul' := fun a b => by simp only [map_mul, bar_mul]
     continuous_toFun := (c_cpt _).comp ((c_bar g).comp (c_j _))
     continuous_invFun := (c_cpt _).comp ((c_bar g).comp (c_j _)) },
    fun y => show _ = cpt w (g.bar (RamanujanSelberg.finitePlaceEmbedding _ (cpt (conjOf w) y))) by rw [cpt_bar, cpt_bar, cpt_jFin_self]⟩

theorem map_center {G H : Type} [Group G] [Group H] (f : G →* H) (s : Function.Surjective f) {z} (h : z ∈ Subgroup.center G) : f z ∈ Subgroup.center H :=
  Subgroup.mem_center_iff.2 (s.forall.2 fun x => by rw [← map_mul, Subgroup.mem_center_iff.1 h, map_mul])

theorem bar_center {z : RamanujanSelberg.G k N} (h : z ∈ Subgroup.center _) : g.bar z ∈ Subgroup.center _ := map_center _ (fun y => ⟨_, bar_bar g y⟩) h

theorem emb_center {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (z : Aˣ) : RamanujanSelberg.emb ι (GeneralLinearGroup.scalar (Fin N) z) ∈ Subgroup.center _ := by
  have : (RamanujanSelberg.emb ι (GeneralLinearGroup.scalar (Fin N) z)).val = diagonal fun _ => 1 + ι (z - 1) := by
    ext i j; by_cases h : i = j <;> simp [RamanujanSelberg.emb, h]
  exact Subgroup.mem_center_iff.2 fun x => by ext i j; simp [this, mul_comm]

def invMulConjComponent (y : RamanujanSelberg.G k N) : GLCompletion w N := (cpt w y)⁻¹ * cpt w (g.bar y)

theorem act_eq (y : RamanujanSelberg.G k N) : cpt w (g.act 1 y) = invMulConjComponent g w y := by rw [ArtinGalois.SliceCentralCharacter.GlobalChoices.act, mul_one, map_mul, map_inv, invMulConjComponent]
theorem continuous_sw₂ : Continuous (invMulConjComponent (N := N) g w) := (c_cpt w).inv.mul ((c_cpt w).comp (c_bar g))

theorem sw_mem_center {h} (m : h ∈ FixedTimesCentreSubgroup g N) : invMulConjComponent g w h ∈ Subgroup.center _ := by
  let f := (QuotientGroup.mk' (.center (GLCompletion w N))).comp (cpt w)
  have o {z} (m : z ∈ Subgroup.center _) : f z = 1 := (QuotientGroup.eq_one_iff _).2 (map_center (cpt w) (fun a => ⟨_, cpt_jFin_self w a⟩) m)
  have : FixedTimesCentreSubgroup g N ≤ f.eqLocus (f.comp (GeneralLinearGroup.map g.c.toRingHom)) :=
    sup_le (fun x m => congrArg f (Eq.symm m)) fun z m => (o m).trans (o (bar_center g m)).symm
  exact QuotientGroup.eq.1 (this m)

theorem invMulConjComponent_mul {h} (m : h ∈ FixedTimesCentreSubgroup g N) (y) : invMulConjComponent g w (h * y) = invMulConjComponent g w h * invMulConjComponent g w y := by
  rw [invMulConjComponent.eq_1 g w y, ← mul_assoc, ← Subgroup.mem_center_iff.1 (sw_mem_center g w m)]
  simp only [invMulConjComponent, bar_mul, map_mul]; group

def β (y : RamanujanSelberg.G k N) : ℝ := if cpt w y ∈ RamanujanSelberg.KO w N ∧ InCentralPeriodShell (x := LocalCorrespondence.lf w) (invMulConjComponent g w y) then 1 else 0

theorem isOpen_isCompact_integralPoints : IsOpen (RamanujanSelberg.KO w N : Set (GLCompletion w N)) ∧ IsCompact (RamanujanSelberg.KO w N : Set (GLCompletion w N)) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact ⟨SymplecticTransfer.integralGLSubgroup_open, SymplecticTransfer.integralGLSubgroup_compact⟩

theorem c_β : Continuous (β (N := N) g w) := by
  have s : IsClopen {a : GLCompletion w N | InCentralPeriodShell (x := LocalCorrespondence.lf w) a} := by simpa using (ArtinGaloisProofs.SupercuspidalFixedPlace.sd_lc (x := LocalCorrespondence.lf w) (n := N)).isClopen_fiber True
  exact .if (fun _ m => (((IsClopen.preimage ⟨(isOpen_isCompact_integralPoints w).2.isClosed, (isOpen_isCompact_integralPoints w).1⟩ (c_cpt w)).inter (s.preimage (continuous_sw₂ g w))).frontier_eq.le m).elim)
    continuous_const continuous_const

theorem sd_uniq (hN : 0 < N) (a : GLCompletion w N) : ∃! j : ℤ, InCentralPeriodShell (x := LocalCorrespondence.lf w) (z0 w N ^ j * a) := by
  have e (a : GLCompletion w N) : InCentralPeriodShell (x := LocalCorrespondence.lf w) a ↔ a ∈ SimpleTraceFormula.GLUniformizerDomain w N := by
    have q : 1 < SymplecticTransfer.qv w := ArtinGaloisProofs.SupercuspidalFixedPlace.q_gt (LocalCorrespondence.lf w)
    change SymplecticTransfer.qv w ^ (-(N : ℤ)) < ‖a.val.det‖ ∧ ‖a.val.det‖ ≤ 1 ↔ _
    rw [SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff hN, SimpleTraceFormula.SupercuspidalOrbitalVanishing.norm_det_eq_zpow_detValuation, zpow_lt_zpow_iff_right₀ q, zpow_le_one_iff_right₀ q]; omega
  exact (existsUnique_congr fun _ => e _).2 (SimpleTraceFormula.SupercuspidalOrbitalVanishing.existsUnique_z0_zpow_mul_mem_WG hN a)

theorem proper (hN : 0 < N) {C} (c : IsCompact C) : ∃ D : Set (GLCompletion w N), IsCompact D ∧ ∀ h ∈ FixedTimesCentreSubgroup g N, ∀ x ∈ C, InCentralPeriodShell (x := LocalCorrespondence.lf w) (invMulConjComponent g w (h * x)) → invMulConjComponent g w (h * x) ∈ D := by
  refine ⟨_, ArtinGaloisProofs.SupercuspidalFixedPlace.cut_cs (x := LocalCorrespondence.lf w) (f := fun s => if ∃ z : (LocalCorrespondence.lf w).Kˣ, z.1 • s ∈ (Units.val ∘ invMulConjComponent g w) '' C then 1 else 0) hN
    (c.image (Units.continuous_val.comp (continuous_sw₂ g w))) (Set.forall_mem_image.2 fun _ _ => isUnits_det_units _) fun _ n => (ite_ne_right_iff.1 n).1,
    fun h m x hx s => subset_tsupport _ ?_⟩
  obtain ⟨z, e⟩ := GeneralLinearGroup.center_eq_range_scalar.le (sw_mem_center g w m)
  rw [Function.mem_support, cut, if_pos s, if_pos]
  exacts [one_ne_zero, ⟨z⁻¹, x, hx, by rw [invMulConjComponent_mul g w m, ← e]; ext i j : 1; simp⟩]

set_option maxHeartbeats 800000 in
theorem locCut (hN : 0 < N) (v : (places k).V) (ne : conjOf v.1 ≠ v.1) (μ : Measure (GLCompletion v.1 N)) [μ.IsHaarMeasure] (one : μ (RamanujanSelberg.KO v.1 N) = 1) :
    LocCut g v (β (N := N) g v.1) where
  loc y y' a b := by rw [β, β, invMulConjComponent, invMulConjComponent, cpt_bar, cpt_bar, a, b]
  nonneg y := by unfold β; positivity
  cont := c_β g _
  proper C c := by
    rintro _ (rfl | rfl)
    · exact ⟨_, (isOpen_isCompact_integralPoints _).2, fun _ _ _ _ n => (ite_ne_right_iff.1 n).1.1⟩
    obtain ⟨D, c, d⟩ := proper g v.1 hN c
    obtain ⟨e, he⟩ := exists_iso g v.1 N
    refine ⟨_, ((isOpen_isCompact_integralPoints v.1).2.mul c).image (map_continuous e.symm), fun h m x hx n => ?_⟩
    obtain ⟨a, b⟩ := (ite_ne_right_iff.1 n).1
    exact ⟨_, Set.mul_mem_mul a (d h m x hx b), by rw [invMulConjComponent, mul_inv_cancel_left, he, e.symm_apply_apply]⟩
  mean := by
    have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := SimpleTraceFormula.Soft.isTwoSidedHaarMeasure_localGL v.1 μ
    obtain ⟨T, c, h⟩ : ∃ T : ℤ → GLCompletion v.1 N → RamanujanSelberg.G k N, (∀ j, Continuous (T j)) ∧
        ∀ j a, (T j a ∈ FixedTimesCentreSubgroup g N ∧ OnlyAt v (T j a)) ∧ cpt v.1 (T j a) = a ∧ invMulConjComponent g v.1 (T j a) = z0 v.1 N ^ j := by
      have o {u} (n : u ≠ conjOf v.1) (a : GLCompletion v.1 N) : cpt u (g.bar (RamanujanSelberg.finitePlaceEmbedding _ a)) = 1 := by rw [bar_jFin, cpt_jFin_ne n]
      refine ⟨fun j a => RamanujanSelberg.finitePlaceEmbedding v.1 a * g.bar (RamanujanSelberg.finitePlaceEmbedding v.1 a) * g.bar (RamanujanSelberg.finitePlaceEmbedding v.1 (z0 v.1 N ^ j)),
        fun j => ((c_j _).mul ((c_bar g).comp (c_j _))).mul continuous_const, fun j a =>
        ⟨⟨Subgroup.mul_mem_sup (ArtinGaloisProofs.a12_lift.mem_fixedGroup_of_bar_eq g ?_) (bar_center g ?_), ArtinGaloisProofs.a12_lift.infiniteComponent_eq_one_of_trivial ?_, fun u a b => ?_⟩, ?_⟩⟩
      · rw [bar_mul, bar_bar, bar_jFin, jFin_comm ne]
      · rw [map_zpow]; exact zpow_mem (emb_center _ _) j
      · simp only [bar_jFin]; exact trivialInfinitePart_mul (trivialInfinitePart_mul (trivialInfinitePart_jFin _ _) (trivialInfinitePart_jFin _ _)) (trivialInfinitePart_jFin _ _)
      · simp only [map_mul, cpt_jFin_ne a, o b, mul_one]
      · simp only [invMulConjComponent, bar_mul, bar_bar, map_mul, cpt_jFin_self, o ne.symm, mul_one, one_mul, inv_mul_cancel_left, and_self]
    refine ⟨.sum fun j => μ.map (T j), inferInstance, Measure.ae_sum_iff.2 fun j => ?_, fun y => ?_⟩
    · obtain ⟨K, ck, e⟩ := isSigmaCompact_range (c j)
      exact (ae_map_mem_range (f := T j) (e ▸ .iUnion fun n => (ck n).measurableSet) (μ := μ) (c j).measurable.aemeasurable).mono fun _ ⟨a, e⟩ => e ▸ (h j a).1
    have key (f : RamanujanSelberg.G k N → RamanujanSelberg.G k N) (cf : Continuous f) (φ) (p : MeasurePreserving φ μ μ) (i) (a : ∀ j a, cpt v.1 (f (T j a)) = φ a)
        (b : ∀ j a, InCentralPeriodShell (x := LocalCorrespondence.lf v.1) (invMulConjComponent g v.1 (f (T j a))) ↔ j = i) : ∫⁻ t, .ofReal (β g v.1 (f t)) ∂.sum (fun j => μ.map (T j)) = 1 := by
      have m : Measurable fun t => ENNReal.ofReal (β g v.1 (f t)) := ((c_β g _).comp cf).measurable.ennreal_ofReal
      have o := (isOpen_isCompact_integralPoints (N := N) v.1).1.measurableSet
      simp only [lintegral_sum_measure, lintegral_map m (c _).measurable]
      rw [tsum_eq_single i fun j n => by simp [β, b, n], ← one, ← lintegral_indicator_one o, ← p.lintegral_comp (measurable_one.indicator o)]
      exact lintegral_congr fun x => by by_cases m : φ x ∈ RamanujanSelberg.KO v.1 N <;> simp [β, a, b, m]
    obtain ⟨i, s, u⟩ := sd_uniq v.1 hN (invMulConjComponent g v.1 y)
    refine ⟨key (· * y) (continuous_id.mul continuous_const) _ (measurePreserving_mul_right μ (cpt v.1 y)) i (fun j a => by rw [map_mul, (h j a).2.1]) fun j a => ?_,
      key (·⁻¹ * y) (continuous_inv.mul continuous_const) _ ((measurePreserving_mul_right μ (cpt v.1 y)).comp μ.measurePreserving_inv) (-i)
        (fun j a => by rw [map_mul, map_inv, (h j a).2.1]; rfl) fun j a => ?_⟩
    · rw [invMulConjComponent_mul g _ (h j a).1.1, (h j a).2.2]; exact ⟨u j, fun e => e ▸ s⟩
    · rw [← inv_mul_eq_of_eq_mul (invMulConjComponent_mul g v.1 (h j a).1.1 ((T j a)⁻¹ * y)), mul_inv_cancel_left, (h j a).2.2, ← _root_.zpow_neg, ← neg_eq_iff_eq_neg]
      exact ⟨u _, fun e => e ▸ s⟩

theorem integral (ne : conjOf w ≠ w) (μ : Measure (GLCompletion w N)) [μ.IsHaarMeasure] (ν : Measure (GLCompletion (conjOf w) N)) [ν.IsHaarMeasure] (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) :
    ∃ κ : ℂ, ∀ f, Continuous (cut (x := LocalCorrespondence.lf w) (n := N) f) → HasCompactSupport (cut f) →
      ∫ p, β g w (RamanujanSelberg.finitePlaceEmbedding w p.1 * RamanujanSelberg.finitePlaceEmbedding _ p.2) * f (cpt w (g.act 1 (RamanujanSelberg.finitePlaceEmbedding w p.1 * RamanujanSelberg.finitePlaceEmbedding _ p.2))).val ∂μ.prod ν = κ * ArtinGaloisProofs.SupercuspidalFixedPlace.Z D (cut f) := by
  obtain ⟨e, he⟩ := exists_iso g w N
  obtain ⟨ρ, _, C, C0, hC⟩ : ∃ ρ : Measure (GLCompletion w N), ρ.IsHaarMeasure ∧ ∃ C : ℂ, C ≠ 0 ∧ ∀ F : GLCompletion w N → ℂ, Continuous F → HasCompactSupport F →
      ArtinGaloisProofs.SupercuspidalFixedPlace.Z D F = C * ∫ a, F a ∂ρ := by
    refine of_borel ?_ ?_ (ArtinGaloisProofs.SupercuspidalFixedPlace.unipotent_integral_eq_const_mul_haar D N) <;> infer_instance
  obtain ⟨r, hr⟩ : ∃ r : NNReal, ν.map e = r • ρ := ⟨_, Measure.isMulLeftInvariant_eq_smul (ν.map e) ρ⟩
  refine ⟨(∫ a, if a ∈ RamanujanSelberg.KO w N then 1 else 0 ∂μ) * (r : ℝ) / C, fun f c s => ?_⟩
  have p : MeasurePreserving (((MeasurableEquiv.refl (GLCompletion w N)).prodCongr e.toHomeomorph.toMeasurableEquiv).trans (MeasurableEquiv.shearMulRight _).symm)
      (μ.prod ν) (μ.prod (r • ρ)) :=
    (measurePreserving_prod_inv_mul μ (r • ρ)).comp ((MeasurePreserving.id μ).prod ⟨(map_continuous e).measurable, hr⟩)
  refine .trans (integral_congr_ae (.of_forall fun x => ?_)) ((p.integral_comp' _).trans
    ((integral_prod_mul (fun a : GLCompletion w N => if a ∈ RamanujanSelberg.KO w N then (1 : ℂ) else 0) (cut (x := LocalCorrespondence.lf w) f)).trans ?_))
  · change _ = (if x.1 ∈ RamanujanSelberg.KO w N then (1 : ℂ) else 0) * cut (x := LocalCorrespondence.lf w) f (x.1⁻¹ * e x.2)
    have a : cpt w (RamanujanSelberg.finitePlaceEmbedding w x.1 * RamanujanSelberg.finitePlaceEmbedding _ x.2) = x.1 := by rw [map_mul, cpt_jFin_self, cpt_jFin_ne ne.symm, mul_one]
    beta_reduce
    rw [β, act_eq, invMulConjComponent, a, he, map_mul (cpt _), cpt_jFin_self, cpt_jFin_ne ne, one_mul, cut, ite_and]
    split_ifs <;> simp
  · rw [integral_smul_nnreal_measure, hC _ c s, NNReal.smul_def, Complex.real_smul]; field_simp

end ArtinSoluble.X.A12.Loc.SplitCoordinates₂
