import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.FactorizableProduct
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Whittaker
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.X.Kir
open MeasureTheory Filter Topology ComplexConjugate Classical AutomorphicRepresentationsGL A12
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ] {μ : Measure H}
  [μ.IsHaarMeasure] {D : Set H} (fd : IsFundamentalDomain Γ D μ) (f : H → ℂ) (inv : ∀ (γ : Γ) g, f (γ • g) = f g)
include fd inv

theorem fd_right (_ : μ.IsMulRightInvariant) (x) : ∫ g in D, f (g * x) ∂μ = ∫ g in D, f g ∂μ :=
  ((measurePreserving_mul_right μ x).setIntegral_image_emb (measurableEmbedding_mulRight x) f D).symm.trans
    ((fd.image_of_equiv (Equiv.mulRight x) (measurePreserving_mul_right μ x⁻¹).quasiMeasurePreserving (.refl Γ) fun γ g => mul_assoc γ.1 g x).setIntegral_eq fd inv)

theorem fd_zero (c : Continuous f) (m : MemLp f 2 (μ.restrict D)) (h : ∫ g in D, f g * conj (f g) ∂μ = 0) : f = 0 := by
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at h
  have z : ∀ᵐ g ∂μ.restrict D, f g = 0 := ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (m.integrable_norm_pow two_ne_zero)).1 h).mono (by simp)
  rw [ae_iff, Measure.restrict_apply₀' fd.nullMeasurableSet] at z
  exact (c.ae_eq_iff_eq μ continuous_const).1 (fd.measure_zero_of_invariant {g | ¬f g = 0} (fun γ => by ext; simp [Set.mem_smul_set_iff_inv_smul_mem, inv]) z)
end

variable {π : Cusp K (Fin (n + 1))} (u : π.Unitary)
include u

theorem gw (v) : RankinSelbergTheory.IsIrreducibleGeneric₂ (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) :=
  have h := (RankinSelbergTheory.Main.facEx K _ π true n.succ_pos u).1 v
  RankinSelbergTheory.isIrreducibleGeneric_of_generic h.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) h.2.2

theorem exists_unram {W} (h : RankinSelbergTheory.Adm true π W) (v) : ∃ S, v ∈ S ∧ ∃ U : Norm.Unram n S (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K), U.IsCasselmanShalikaOutside W := by
  obtain ⟨S₀, α, s₀⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_ex π
  obtain ⟨S, e⟩ := (eventually_cofinite.1 ((eventually_cofinite_ne v).and (S₀.eventually_cofinite_notMem.and (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram.and h.2)))).exists_finset
  replace e w (m : w ∉ S) := not_not.1 (mt (e w).2 m)
  have sat : RankinSelbergTheory.Sat π S α := fun w m => s₀ w (e w m).2.1
  obtain ⟨β, sat', eq⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_bar sat
  obtain ⟨f, L, d, -, ls, ne, k⟩ := (RankinSelbergTheory.Main.part K _ _ π _ S α β n.succ_pos n.succ_pos u (RankinSelbergTheory.HeckeEigenvalueBound.bar_unitary u) sat sat').2 0
    ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero, RankinSelbergTheory.HeckeEigenvalueBound.bar_dual RankinSelbergTheory.Main.conjugateRankinSelbergEntire₂ RankinSelbergTheory.Main.facEx n.succ_pos u]⟩
  refine ⟨S, not_not.1 fun m => (e v m).1 rfl, ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi, fun w x => ?_, α, fun w m i => ⟨norm_pos_iff.2 (RankinSelbergTheory.hecke_ne (sat w m) i), (RankinSelbergTheory.Main.js K _ π S α n.succ_pos u sat).1 w m i⟩,
    L, fun s h => (ls s h).congr_fun fun w => congrArg _ (RankinSelbergTheory.HeckeEigenvalueBound.eulerFactor_congr_multiset _ (eq _ w.2) _).symm, f 1, ne 1 le_rfl, ?_⟩,
    fun w m => let ⟨_, _, a, b, c⟩ := e w m; RankinSelbergTheory.cs_of_fix (gw u w) (sat w m) a (h.1 w) b c⟩
  · simpa [_root_.CMBaseChange.χa, Per.ψd] using Per.globalCharacter_superdiagonalSum_local (a := 1) w x
  · simp only [Complex.ofReal_zero, zero_mul, sub_zero] at k
    exact tendsto_nhdsWithin_congr (fun (s : ℝ) h => k s h) (d.continuous.comp Complex.continuous_ofReal).continuousWithinAt

theorem exists_cen : ∃ ω : ℝ → Circle, ∀ φ ∈ π.1, ∀ τ g, φ (scA (aI τ) * g) = ω τ * φ g := by
  obtain ⟨t, re, h⟩ := u
  exact ⟨fun τ => Circle.exp (t.im * τ), fun φ m τ g => by rw [h φ m, Circle.coe_exp]; congr 2; simp [Complex.ext_iff, re]⟩

omit u in
theorem eq_of_whittaker_eq₂ {φ φ'} (a : φ ∈ π.1) (b : φ' ∈ π.1) (h : ∀ g, RankinSelbergTheory.PartialWhittakerCoefficient (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K) 1 φ g = RankinSelbergTheory.PartialWhittakerCoefficient (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K) 1 φ' g) : φ = φ' :=
  sub_eq_zero.1 (Norm.eq_zero_of_whittaker_eq_zero₂ LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK (RankinSelbergTheory.A1.cu_of_mem_cusp π (π.1.sub_mem a b)) fun g =>
    (congrArg _ (funext fun _ => sub_mul ..)).trans ((integral_sub (Norm.integrableOn_whittaker_integrand LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK (π.cont a) g) (Norm.integrableOn_whittaker_integrand LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK (π.cont b) g)).trans (sub_eq_zero.2 (h g))))

theorem exists_petersson_eq_mul_prod {S W₀} (U : Norm.Unram n S (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K)) (cs : U.IsCasselmanShalikaOutside W₀) (w) : ∃ (P : (RankinSelbergTheory.G K (n + 1) → ℂ) → (RankinSelbergTheory.G K (n + 1) → ℂ) → ℂ) (c : ℂ),
    (∀ φ, P φ 0 = 0 ∧ P 0 φ = 0) ∧ (∀ {a b x}, RankinSelbergTheory.IsSmoothBoundedCuspidal a → RankinSelbergTheory.IsSmoothBoundedCuspidal b → RankinSelbergTheory.IsSmoothBoundedCuspidal x → P (a + b) x = P a x + P b x) ∧
    (∀ a ∈ π.1, ∀ b ∈ π.1, ∀ g, P (SymplecticTransfer.rt g a) (SymplecticTransfer.rt g b) = P a b) ∧ (∀ a ∈ π.1, RankinSelbergTheory.IsSmoothBoundedCuspidal a → P a a = 0 → a = 0) ∧
    ∀ a ∈ π.1, ∀ b ∈ π.1, RankinSelbergTheory.IsSmoothBoundedCuspidal a → RankinSelbergTheory.IsSmoothBoundedCuspidal b → ∀ {W W'}, Norm.Pure (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K) a w W → Norm.Pure (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K) b w W' → (∀ v ∉ S, W v = W₀ v) → (∀ v ∉ S, W' v = W₀ v) →
      P a b = c * ∏ v ∈ S, ip (W v) (W' v) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (G1 K (Fin (n + 1))), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨D, -, fd⟩ := RankinSelbergTheory.L2.exists_fd (Γ1 K (Fin (n + 1)))
  obtain ⟨c, hc⟩ := Norm.petersson S hμ (fd μ)
  obtain ⟨ω, cen⟩ := exists_cen u
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K _ μ D hμ (fd μ)).1⟩
  have bd {φ : RankinSelbergTheory.G K (n + 1) → ℂ} (h : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) : ∃ B, ∀ g, ‖φ g‖ ≤ B := (h.bd 0).imp fun _ => RankinSelbergTheory.EqualRankIntegral.norm_le_of_rightDerivativesBounded_zero
  have l2 {φ : RankinSelbergTheory.G K (n + 1) → ℂ} (h : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) : MemLp (fun g => φ g.1) 2 (μ.restrict D) :=
    .of_bound (h.cont.comp continuous_subtype_val).aestronglyMeasurable _ (.of_forall fun _ => (bd h).choose_spec _)
  have inv {φ} (h : φ ∈ π.1) (γ : Γ1 K (Fin (n + 1))) (g : G1 K (Fin (n + 1))) : φ (γ • g).1 = φ g.1 := by
    obtain ⟨x, e⟩ := γ.2
    rw [← π.rat h x g.1, e]; rfl
  refine ⟨fun a b => ∫ g in D, a g.1 * conj (b g.1) ∂μ, c w w * U.r, by simp, fun a b x => ?_, fun a ha b hb x => ?_, fun a m s z => funext fun g => ?_, fun a ha b hb s s' W W' p p' o o' => ?_⟩
  · simp only [Pi.add_apply, add_mul]
    exact integral_add ((l2 a).integrable_mul (l2 x).star) ((l2 b).integrable_mul (l2 x).star)
  · refine .trans (congrArg _ (funext fun g => ?_)) (fd_right (fd μ) (fun g => a g.1 * conj (b g.1)) (fun γ g => by rw [inv ha, inv hb]) (RankinSelbergTheory.L2.g1_right μ) (pj x))
    have e : g.1 * x = scA (aI (tG x)) * (g * pj x).1 := by rw [Subgroup.coe_mul, ← mul_assoc, adelicScalar_comm, mul_assoc, adelicScalar_mul_normOneProj]
    show a (g.1 * x) * conj (b (g.1 * x)) = _
    rw [e, cen a ha, cen b hb, map_mul, mul_mul_mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_mul]
  · rw [← adelicScalar_mul_normOneProj g, cen a m]
    exact mul_eq_zero_of_right _ (congrFun (fd_zero (fd μ) (a ·.1) (inv m) (s.cont.comp continuous_subtype_val) (l2 s) z) _)
  obtain ⟨B, k⟩ := bd s
  obtain ⟨B', k'⟩ := bd s'
  exact hc ⟨_, S, W₀, ω, max B B'⟩ rfl U cs ⟨a, w, W, p, fun x => le_max_of_le_left (k x), cen a ha, o⟩ ⟨b, w, W', p', fun x => le_max_of_le_right (k' x), cen b hb, o'⟩

set_option maxHeartbeats 1000000 in
theorem kirillovProduct_invariant_local (v) {ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle} (cψ : Continuous ψ) (nψ : ψ ≠ 1) : Ok (Wh (π.loc v) ψ) := by
  refine Ok.char ?_ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) cψ nψ
  obtain ⟨W, adm, one⟩ := RankinSelbergTheory.CuspidalMatrixCoefficients.ex_one (b := true) (gw u)
  obtain ⟨-, same, w, -, w1, -, fac⟩ := RankinSelbergTheory.Main.facEx K _ π true n.succ_pos u
  obtain ⟨S, mS, U, cs⟩ := exists_unram u adm v
  obtain ⟨P, c, P0, add, inv, zero, hP⟩ := exists_petersson_eq_mul_prod u U cs w
  have ex (X) (h : X ∈ Wh (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)) : ∃ φ ∈ π.1, RankinSelbergTheory.IsSmoothBoundedCuspidal φ ∧ RankinSelbergTheory.PartialWhittakerCoefficient (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K) 1 φ = RankinSelbergTheory.pW w (Function.update W v X) :=
    fac π u same _ ⟨(Function.forall_update_iff W fun v X => X ∈ Wh (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)).2 ⟨h, fun v _ => adm.1 v⟩, Norm.almostEverywhereSpherical_update adm.2 v X⟩
  choose! φ mem sc wk using ex
  have val {X} (h g) := (congrFun (wk X h) g).trans (Norm.productWhittaker_update adm.2 v X g)
  have val' {X} (h : X ∈ Wh (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)) (g x) : RankinSelbergTheory.PartialWhittakerCoefficient (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K) 1 (φ X) (g * finitePlaceEmbeddingGL v x) = Norm.rest v w W g * X (Loc.cp v g.2 * x) := by
    have := Norm.productWhittaker_jF_mul (w := w) (Norm.almostEverywhereSpherical_update adm.2 v X) v 1 g x
    rw [(finitePlaceEmbeddingGL v).map_one, one_mul, one_mul] at this
    rw [wk X h, this, Function.update_self, Norm.rest, Norm.rest]
    exact congrArg (w g.1 * · * X (Loc.cp v g.2 * x)) (finprod_congr fun _ => finprod_congr fun ne => by rw [Function.update_of_ne ne])
  have inj {X} (h : X ∈ Wh (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)) (z : φ X = 0) : X = 0 := funext fun x => by
    have := val' h 1 x
    rw [z, show RankinSelbergTheory.PartialWhittakerCoefficient (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K) 1 0 (1 * finitePlaceEmbeddingGL v x) = 0 from integral_eq_zero_of_ae (.of_forall fun _ => zero_mul _)] at this
    simpa [Norm.rest, w1, one] using this.symm
  obtain ⟨d, hd⟩ : ∃ d, ∀ {X Y}, X ∈ Wh (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) → Y ∈ Wh (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) → P (φ X) (φ Y) = d * ip X Y := by
    refine ⟨c * ∏ v ∈ S.erase v, ip (W v) (W v), fun {X Y} a b => ?_⟩
    by_cases x : φ X = 0
    · rw [x, (P0 _).2, inj a x, show ip 0 Y = 0 by simp [ip, intN], mul_zero]
    by_cases y : φ Y = 0
    · rw [y, (P0 _).1, inj b y, show ip X 0 = 0 by simp [ip, intN], mul_zero]
    have off (X t) (m : t ∉ S) := Function.update_of_ne (ne_of_mem_of_not_mem mS m).symm X W
    rw [hP _ (mem X a) _ (mem Y b) (sc X a) (sc Y b) ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK, (sc X a).toCu, x, Norm.almostEverywhereSpherical_update adm.2 v X, wk X a⟩
      ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK, (sc Y b).toCu, y, Norm.almostEverywhereSpherical_update adm.2 v Y, wk Y b⟩ (off X) (off Y), ← S.prod_erase_mul _ mS, Function.update_self, Function.update_self, ← mul_assoc]
    exact congrArg (c * · * _) (Finset.prod_congr rfl fun t m => by simp only [Function.update_of_ne (Finset.ne_of_mem_erase m)])
  have z {X} (a) (h : d * ip X X = 0) := inj a (zero _ (mem X a) (sc X a) ((hd a a).trans h))
  have d0 : d ≠ 0 := fun h => one_ne_zero ((one v).symm.trans (congrFun (z (adm.1 v) (by rw [h, zero_mul])) 1))
  refine ⟨fun X a Y b Z m s => mul_left_cancel₀ d0 ?_, fun X a Y b x => mul_left_cancel₀ d0 ?_, fun X a h => z a (by rw [h, mul_zero])⟩
  · rw [mul_add, ← hd a m, ← hd b m, ← hd s m, ← add (sc X a) (sc Y b) (sc Z m), eq_of_whittaker_eq₂ (mem _ s) (π.1.add_mem (mem X a) (mem Y b)) fun g => ?_]
    rw [val s, Pi.add_apply, mul_add, ← val a, ← val b]
    exact (integral_add (Norm.integrableOn_whittaker_integrand LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK (sc X a).cont g) (Norm.integrableOn_whittaker_integrand LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK (sc Y b).cont g)).symm.trans (congrArg _ (funext fun _ => (add_mul ..).symm))
  have e {X} (a : X ∈ Wh (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)) : φ (SymplecticTransfer.rt x X) = SymplecticTransfer.rt (finitePlaceEmbeddingGL v x) (φ X) := eq_of_whittaker_eq₂ (mem _ (RankinSelbergTheory.rightTranslate_mem_whittakerModel a x)) (π.rinv _ _ (mem X a)) fun g =>
    (val (RankinSelbergTheory.rightTranslate_mem_whittakerModel a x) g).trans ((val' a g x).symm.trans (integral_congr_ae (.of_forall fun _ => congrArg (φ X · * _) (mul_assoc ..).symm)))
  rw [← hd a b, ← inv _ (mem X a) _ (mem Y b) (finitePlaceEmbeddingGL v x), ← e a, ← e b]
  exact (hd (RankinSelbergTheory.rightTranslate_mem_whittakerModel a x) (RankinSelbergTheory.rightTranslate_mem_whittakerModel b x)).symm

end ArtinSoluble.X.Kir
