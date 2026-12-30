import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.PeriodOnMemberSpace
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.TensorProductTheorem.Main
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Unramified.AsaiPole
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
namespace ArtinSoluble.X.A12.Per.Vec
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory _root_.CMBaseChange _root_.CMBaseChange.AsaiHolomorphy
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)

section compact
variable {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [T2Space C] [MeasurableSpace C] [BorelSpace C] (ν : Measure C) [ν.IsHaarMeasure]

theorem exists_lfin_integral_ne_zero {F : C → ℂ} (c : Continuous F) (ne : F 1 ≠ 0) : ∃ a, Continuous a ∧ SymplecticTransfer.E5.IsLeftFinite a ∧ ∫ k, a k * F k ∂ν ≠ 0 := by
  have I {f : C → ℂ} (c : Continuous f) : Integrable f ν := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have p : 0 < ‖∫ k, starRingEnd ℂ (F k) * F k ∂ν‖ := by
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal, norm_pos_iff, Complex.ofReal_ne_zero]
    exact ((c.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa)).ne'
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt p (∫ k, ‖F k‖ ∂ν)
  obtain ⟨a, ca, near, fin⟩ := WhittakerFunctionals.peterWeylDensity_holds C _ (Complex.continuous_conj.comp c) ε e
  refine ⟨a, ca, Submodule.finiteDimensional_of_le (Submodule.span_mono (t := .range fun (p : C × C) k => a (p.1 * k * p.2))
    (Set.range_subset_iff.2 fun k => ⟨(k, 1), by simp⟩)), fun z => lt.not_ge ?_⟩
  rw [← sub_eq_self (a := ∫ k, starRingEnd ℂ (F k) * F k ∂ν) |>.2 z, ← integral_sub (I (by fun_prop)) (I (by fun_prop)), ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((I c).norm.mul_const _) (.of_forall fun k => by rw [← sub_mul, mul_comm]; exact norm_mul_le_of_le le_rfl (near k).le)

theorem exists_avg [SecondCountableTopology C] {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → C → ℂ)
    (c : Continuous f.uncurry) {B} (bd : ∀ x k, ‖f x k‖ ≤ B) (ne : ∫ x, f x 1 ∂μ ≠ 0) : ∃ a, Continuous a ∧ SymplecticTransfer.E5.IsLeftFinite a ∧ ∫ x, ∫ k, a k * f x k ∂ν ∂μ ≠ 0 := by
  obtain ⟨a, ca, fin, h⟩ := exists_lfin_integral_ne_zero ν (continuous_of_dominated (μ := μ) (fun k => (c.uncurry_right k).aestronglyMeasurable) (fun k => .of_forall (bd · k))
    (integrable_const B) (.of_forall c.uncurry_left)) ne
  refine ⟨a, ca, fin, ?_⟩
  rw [integral_integral_swap]
  · simpa only [integral_const_mul] using h
  · exact ((ca.integrable_of_hasCompactSupport (μ := ν) (.of_compactSpace _)).comp_snd μ).mul_bdd c.aestronglyMeasurable (.of_forall fun _ => bd _ _)
end compact

theorem exists_rightFinite_period_ne_zero {A B X : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (C : Subgroup A) (_ : CompactSpace C) (μ : Measure X) [IsFiniteMeasure μ] (p : X → A × B) (cp : Continuous p)
    (ψ : A × B → ℂ) (c : Continuous ψ) {M} (y) (bd : ∀ g, ‖ψ (g * y)‖ ≤ M) (ne : ∫ x, ψ (p x) ∂μ ≠ 0) (V : Submodule ℂ (A × B → ℂ))
    (h : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] (j : Y → A × B) (a : Y → ℂ),
      Continuous j → Continuous a → (∀ k, (j k).1 ∈ C ∧ (j k).2 = 1) → (fun g => ∫ k, a k * ψ (g * j k) ∂ν) ∈ V) :
    ∃ φ : V, AutomorphicRepresentationsGL.IsRightTranslationFinite ((·, 1) '' (C : Set A)) φ.1 ∧ (∀ u, (∀ g, ψ (g * (1, u)) = ψ g) → ∀ g, φ.1 (g * (1, u)) = φ.1 g) ∧ ∫ x, φ.1 (p x) ∂μ ≠ 0 := by
  have : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  let j : C →* A × B := (MonoidHom.inl _ _).comp C.subtype
  have cj : Continuous j := continuous_subtype_val.prodMk continuous_const
  obtain ⟨a, ca, fin, ne⟩ := exists_avg (SymplecticTransfer.normalizedHaar C .univ) μ (fun x k => ψ (p x * j k)) (c.comp (cp.fst'.mul cj.snd')) (B := M) (fun x k => by simpa using bd (p x * j k * y⁻¹))
    (by simpa only [map_one, mul_one] using ne)
  have fin := SymplecticTransfer.E5.avg_fin j (f := ψ) (fun x => c.comp (continuous_const.mul cj)) ca fin
  exact ⟨⟨_, h C (SymplecticTransfer.normalizedHaar C .univ) j a cj ca fun k => ⟨k.2, rfl⟩⟩,
    WhittakerModels.XArch.rightFinite_iff.2 ⟨_, Module.Finite.iff_fg.1 fin, Set.forall_mem_image.2 fun k h => Submodule.subset_span ⟨⟨k, h⟩, rfl⟩⟩,
    fun x h g => integral_congr_ae (.of_forall fun k => congrArg (a k * ·) ((congrArg ψ ((MonoidHom.commute_inl_inr k.1 x).symm.right_comm g)).trans (h (g * j k)))), ne⟩

theorem exists_null {H X : Type} [MeasurableSpace X] (μ : Measure X) (p : X → H) (V : Submodule ℂ (H → ℂ)) (W : (H → ℂ) → H → ℂ)
    (lin : ∀ g, ∃ l : V →ₗ[ℂ] ℂ, ∀ φ : V, W φ.1 g = l φ) (inj : ∀ φ ∈ V, (∀ g, W φ g = 0) → φ = 0) :
    ∃ Q : Submodule ℂ (H → ℂ), ∀ φ ∈ V, W φ ∈ Q ↔ Integrable (fun x => φ (p x)) μ ∧ ∫ x, φ (p x) ∂μ = 0 := by
  choose l hl using lin
  let Z : Submodule ℂ V :=
    { carrier := {φ | Integrable (fun x => φ.1 (p x)) μ ∧ ∫ x, φ.1 (p x) ∂μ = 0}
      zero_mem' := by simp
      add_mem' := fun a b => ⟨a.1.add b.1, (integral_add a.1 b.1).trans (by rw [a.2, b.2, add_zero])⟩
      smul_mem' := fun c _ a => ⟨a.1.const_mul c, (integral_const_mul c _).trans (mul_eq_zero_of_right c a.2)⟩ }
  refine ⟨Z.map (.pi l), fun φ m => ?_⟩
  rw [show W φ = LinearMap.pi l ⟨φ, m⟩ from funext (hl · ⟨φ, m⟩)]
  exact ((injective_iff_map_eq_zero (LinearMap.pi l)).2 fun φ h => Subtype.ext (inj _ φ.2 fun g => (hl g φ).trans (congrFun h g))).mem_set_image (s := Z)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} {E : Emb K L} {π : Cusp L (Fin (n + 1))} {v : Pl K} {S : Finset (Pl K)} {r : ℂ}
  {W : ∀ w : Pl L, GLv (Fin (n + 1)) w → ℂ}

theorem exists_pure [IsTotallyComplex L] (u : π.Unitary) (h : CyclicBaseChange.A.Per E π) : ∃ (μ : Measure (G1 K (Fin (n + 1)))) (D : _), μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin (n + 1))) D μ ∧
    ∃ w V φ, WhittakerModels.XArch.Occurs π w ∧ RankinSelbergTheory.Adm true π V ∧ φ ∈ π.1 ∧ RamanujanSelberg.Cb φ ∧ (∀ g, PartialWhittakerCoefficient (χb L true) 1 φ g = pW w V g) ∧ ∫ x in D, φ (E.ι x.1) ∂μ ≠ 0 := by
  obtain ⟨μ, D, hμ, fd, ψ, m, sc, ne⟩ := h
  refine ⟨μ, D, hμ, fd, ?_⟩
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K (n + 1) μ D hμ fd).1⟩
  have cpt : IsCompact (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL L (n + 1) : Set (ArchimedeanGL₃ L (n + 1))) := by
    refine (congrArg IsCompact (Set.Subset.antisymm ?_ ?_)).mp ((AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄ (K := L) (n := n + 1)).image continuous_fst)
    exacts [Set.image_subset_iff.2 fun _ h => (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 h).1, fun k h => ⟨(k, 1), LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨h, one_mem _⟩, rfl⟩]
  have ci : Continuous fun x : G1 K (Fin (n + 1)) => E.ι x.1 := (CMBaseChange.cmp K L E (n + 1)).1.comp continuous_subtype_val
  obtain ⟨B, bd⟩ := sc.bd 0
  obtain ⟨U, o, fix⟩ := sc.lev
  have bd := bd 0 le_rfl
  simp only [norm_iteratedFDeriv_zero, RankinSelbergTheory.lc] at bd
  obtain ⟨φ, fin, fx, ne⟩ := exists_rightFinite_period_ne_zero (A := ArchimedeanGL₃ L (n + 1)) (B := GF L (n + 1)) (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL L (n + 1)) (isCompact_iff_compactSpace.1 cpt) (μ.restrict D) (fun x => E.ι x.1) ci ψ sc.cont _ bd ne π.1
    fun Y _ _ _ _ ν _ j a cj ca h => AutomorphicRepresentationsGL.Loc.conv_mem AutomorphicRepresentationsGL.heckeAbs π ν cj (fun k => LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨(h k).1, (h k).2 ▸ one_mem _⟩) ca m
  obtain ⟨Q, hQ⟩ := exists_null (μ.restrict D) (fun x => E.ι x.1) π.1 (PartialWhittakerCoefficient (χb L true) 1) (WhittakerModels.XArch.exists_linear_partialWhittakerCoefficient n.succ_pos u true) fun _ => WhittakerModels.eq_zero_of_WK_eq_zero n.succ_pos (WhittakerModels.additiveCharacter_property true)
  refine by_contra fun z => ne ((hQ _ φ.2).1 (WhittakerModels.XArch.whittaker_mem_of_products_mem RamanujanSelberg.bdd n.succ_pos u φ fin o (fun x h => fx x (fix x h)) fun w V oc adm => ?_)).2
  obtain ⟨φ, mem, e⟩ := oc V adm
  rw [← show PartialWhittakerCoefficient (χb L true) 1 φ = pW w V from funext e, hQ _ mem.1]
  obtain rfl | ne := eq_or_ne φ 0
  · simp
  have cb := RamanujanSelberg.bdd L _ π n.succ_pos u φ mem ne
  obtain ⟨B, bd⟩ := cb.bdd
  exact ⟨Integrable.of_bound (cb.cont.comp ci).aestronglyMeasurable B (.of_forall fun _ => bd _), by_contra fun h => z ⟨w, V, φ, oc, adm, mem.1, cb, e, h⟩⟩

theorem unipotentQuotientIntegral_eq_tsum_coeff {f : GLv (Fin n) v → ℂ} {c : (Fin n → ℤ) → ℂ} (hf : ∀ μ, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), f (SymplecticTransfer.tμ n v μ * k) = SymplecticTransfer.δnh v μ ^ 2 * c μ) : AutomorphicRepresentationsGL.intN f = ∑' μ, c μ := by
  refine tsum_congr fun μ => ?_
  have : (SymplecticTransfer.δnh v μ : ℂ) ≠ 0 := by exact_mod_cast (LocalHarmonicAnalysis.Sph.δnh_pos μ).ne'
  simp only [hf μ _ (Subtype.prop _), integral_const, probReal_univ, one_smul]
  push_cast; field_simp

theorem lastEntry_eq (μ : Fin (n + 1) → ℤ) : SymplecticTransfer.lastZ μ = μ (.last n) := by
  rw [SymplecticTransfer.lastZ, dotProduct, Fintype.sum_eq_single (.last n) fun i h => by simp [SymplecticTransfer.eA, (Fin.val_lt_last h).ne]]; simp [SymplecticTransfer.eA]

theorem schur_add_const {y : Fin (n + 1) → ℂ} (h : ∀ i, y i ≠ 0) (μ : Fin (n + 1) → ℤ) (m : ℤ) : LocalHarmonicAnalysis.Sph.dominantSchur (μ · + m) y = (∏ i, y i) ^ m * LocalHarmonicAnalysis.Sph.dominantSchur μ y := by
  rw [LocalHarmonicAnalysis.Sph.dominantSchur, LocalHarmonicAnalysis.Sph.dominantSchur, mul_ite, mul_zero]
  refine if_congr (by simp [Antitone]) ?_ rfl
  simp only [SymplecticTransfer.schur, lastEntry_eq, add_sub_add_right_eq_sub, zpow_add₀ (Finset.prod_ne_zero_iff.2 fun i _ => h i)]; ring

theorem tsum_snoc {b : (Fin (n + 1) → ℤ) → ℂ} (z : ℤ → ℂ) (h : ∀ μ m, b (μ · + m) = z m * b μ) (e : ∑' μ, b (Fin.snoc μ 0) = 0) :
    ∑' μ, (if 0 ≤ SymplecticTransfer.lastZ μ then 1 else 0) * b μ = 0 := by
  let q : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := ⟨fun p i => Fin.snoc (α := fun _ => ℤ) p.2 0 i + p.1, fun μ => (μ (.last n), fun i => μ i.castSucc - μ (.last n)),
    fun p => by simp, fun μ => funext (Fin.forall_fin_succ'.2 (by simp))⟩
  rw [← q.tsum_eq]
  refine by_cases (fun s => (Summable.tsum_prod s).trans ?_) tsum_eq_zero_of_not_summable
  simp only [q, Equiv.coe_fn_mk, lastEntry_eq, Fin.snoc_last, h, tsum_mul_left, e, mul_zero, tsum_zero]

theorem zeta_ne (hv : Spl L v ∨ Ine L v) {α : Pl L → Fin (n + 1) → ℂ} {ψ : ∀ w : Pl L, AddChar (Fv L w) Circle}
    (cs : ∀ w ∈ placesOver₃ L v, SymplecticTransfer.IsCasselmanShalika (ψ w) (α w) (W w)) (un : ∀ w ∈ placesOver₃ L v, ∀ i, ‖α w i‖ = 1) : Per.zeta (rs W v) 1 ≠ 0 := fun z => by
  have hg : GdU L v := hv.elim Spl.gd Ine.gd
  have ft (μ) {k} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) : rs W v (SymplecticTransfer.tμ _ v μ * k) = SymplecticTransfer.δnh v μ ^ 2 * ∏ w : placesOver₃ L v, LocalHarmonicAnalysis.Sph.dominantSchur μ (α w) := by
    have d : ∏ w : placesOver₃ L v, (SymplecticTransfer.δnh w.1 μ : ℂ) = SymplecticTransfer.δnh v μ ^ 2 := by
      rcases hv with h | h
      · simp only [fun w => modulusNegHalf_eq_of_qv_eq (h.2 w).1 μ]; simp [h.1]
      · simp only [fun w => modulusNegHalf_eq_sq_of_qv_eq_sq (h.2 w).1 μ]; simp [h.1]
    rw [← d, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    obtain ⟨c, hc, e⟩ := CMBaseChange.map_t (CMBaseChange.lcm w) (hg w).2 μ
    rw [map_mul, cs_K (cs _ w.2) (CMBaseChange.map_K _ (hg w).1 hk), e, cs_t (cs _ w.2) _ hc]
  refine inv_ne_zero (Unr.Pole.asaiEulerPolynomial_eval_ne_zero un (x := LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs v 1) (by rw [norm_residueCard_cpow_neg₂]; exact Real.rpow_lt_one_of_one_lt_of_neg (SymplecticTransfer.one_lt_residueCard₇ v) (by simp)))
    ((unramified_integral_eq_asai hv cs un (s := 1) one_pos).symm.trans ((unipotentQuotientIntegral_eq_tsum_coeff fun μ k hk => ?_).trans (tsum_snoc (b := fun μ => (∏ w : placesOver₃ L v, LocalHarmonicAnalysis.Sph.dominantSchur μ (α w)) * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs v 1 ^ ∑ i, μ i)
      (fun m => (∏ w : placesOver₃ L v, (∏ i, α w i) ^ m) * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs v 1 ^ ∑ _ : Fin (n + 1), m) (fun μ m => ?_) 
      ((unipotentQuotientIntegral_eq_tsum_coeff (v := v) (f := fun g => rs W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) * SymplecticTransfer.E2.nd (1 - 1) g) fun μ k hk => ?_).symm.trans z))))
  · show rs W v _ * 1 * _ * SymplecticTransfer.E2.nd 1 (SymplecticTransfer.tμ _ v μ * k) = _
    rw [ft μ hk, one_t μ hk, SymplecticTransfer.E2.normDetPow_mul, SymplecticTransfer.E2.normDetPow_of_mem_integralGL _ hk, normDetPow_torus]; ring
  · simp only [fun w : placesOver₃ L v => schur_add_const (fun i => norm_ne_zero_iff.1 ((un w w.2 i).trans_ne one_ne_zero)) μ m, Finset.prod_mul_distrib, Finset.sum_add_distrib,
      zpow_add₀ (LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero _)]
    ring
  · have d : SymplecticTransfer.E2.nd (-((((n + 1 : ℕ) : ℂ) - n) / 2)) (SymplecticTransfer.tμ n v μ) ^ 2 * SymplecticTransfer.E2.nd 1 (SymplecticTransfer.tμ n v μ) = 1 := by
      rw [sq, ← SymplecticTransfer.E2.normDetPow_add, ← SymplecticTransfer.E2.normDetPow_add]; norm_num [SymplecticTransfer.E2.normDetPow_zero]
    show rs W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ _) * SymplecticTransfer.E2.nd (1 - 1) _ = _
    rw [map_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_t, ft _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_K _ hk), sub_self, SymplecticTransfer.E2.normDetPow_zero, Fin.sum_snoc, add_zero, ← normDetPow_torus, ← RankinSelbergTheory.δ_ext n.le_succ μ,
      show Fin.snoc μ 0 = LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (n + 1) μ from rfl, mul_pow, mul_mul_mul_comm, d]

def Off (S : Finset (Pl K)) (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) : Prop :=
  ∀ w : Pl L, w.under (𝓞 K) ∉ S → W w 1 = 1 ∧ ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), ∀ g, W w (g * κ) = W w g

def HasPole (E : Emb K L) (S : Finset (Pl K)) (π : Cusp L (Fin (n + 1))) (r : ℂ) : Prop :=
  ∃ (α : Pl L → Fin (n + 1) → ℂ) (Λ : ℂ → ℂ), (∀ w : Pl L, w.under (𝓞 K) ∉ S → Per.Unram E w ∧ HeckeM (π.loc w) (α w) ∧ ∀ j, ‖α w j‖ = 1) ∧
    AnalyticOnNhd ℂ Λ {s | 1 ≤ s.re} ∧ Λ 1 = r ∧ ∀ s : ℂ, 2 < s.re → HasProd (fun v : {v // v ∉ S} => asai α s v.1) (Λ s / (s - 1))

theorem HasPole.per (P : HasPole E S π r) (ne : r ≠ 0) : AutomorphicRepresentationsGL.Cen π.1 0 → CyclicBaseChange.A.Per E π :=
  let ⟨_, _, a, b, c, d⟩ := P; Unr.per_of_asai E (fun w h => (a w h).2) b (c.trans_ne ne) d

theorem HasPole.data (P : HasPole E S π r) (u : π.Unitary) (sh : ∀ w, ∀ W ∈ Wh (π.loc w) (ψd E.δ w), Sharp W) (wh : ∀ w, W w ∈ Wh (π.loc w) (ψd E.δ w)) (o : Off S W) : Per.Data E S π r W := ⟨u, sh, P, wh, o⟩

theorem pure_of (d : Per.Data E S π r W) {φ f} (cb : RamanujanSelberg.Cb φ) (e : ∀ x, PartialWhittakerCoefficient (χa E.δ) 1 φ x = pW f W x) : Per.Pure E.δ φ f W := by
  refine ⟨cb, funext e, (S.biUnion (placesOver₃ L)).eventually_cofinite_notMem.mono fun w h => d.sph w fun z => h (Finset.mem_biUnion.2 ⟨_, z, mem_placesOver_iff_under_eq.2 rfl⟩),
    fun w => isOpen_of_hom (W := W w) ?_ (.id _) continuous_id fun _ => rfl⟩
  obtain ⟨l, -, y, e⟩ := d.mem w
  exact mem_of_superset (((d.good w).1 y).mem_nhds (by simp)) fun x (h : _ = y) g => by simp [e, h]

theorem HasPole.exists_ne (P : HasPole E S π r) (u : π.Unitary) (sh : ∀ w, ∀ W ∈ Wh (π.loc w) (ψd E.δ w), Sharp W) (hv : ∀ v : Pl K, Spl L v ∨ Ine L v) (wh : ∀ w, W w ∈ Wh (π.loc w) (ψd E.δ w)) (ne : ∀ w, W w ≠ 0) :
    ∃ W, Per.Data E S π r W ∧ ∀ v : Pl K, Per.zeta (rs W v) 1 ≠ 0 := by
  have ⟨α, _, hα, _⟩ := P
  have good (w) := ((RankinSelbergTheory.Main.facEx L (n + 1) π true n.succ_pos u).1 w).1
  have ex (w : Pl L) : ∃ V ∈ Wh (π.loc w) (ψd E.δ w), V ≠ 0 ∧ (w.under (𝓞 K) ∉ S → SymplecticTransfer.IsCasselmanShalika (ψd E.δ w) (α w) V) := by
    by_cases h : w.under (𝓞 K) ∈ S
    · exact ⟨_, wh w, ne w, absurd h⟩
    obtain ⟨l, -, ws, -⟩ := LocalPeriod₂.exists_whittakerFunctional₂ (good w) (wh w) (ne w)
    obtain ⟨y, -, c⟩ := sph_vec ws (hα w h).2.1 (hα w h).1
    exact ⟨_, ws.wh.2 ⟨y, rfl⟩, fun z => one_ne_zero ((cs_one c).symm.trans (congrFun z 1)), fun _ => c⟩
  choose V wh ne cs using ex
  have ex (v : Pl K) : ∃ x : ∀ w : Pl L, GLv (Fin (n + 1)) w, (v ∉ S → x = 1) ∧ Per.zeta (rs (fun w g => V w (g * x w)) v) 1 ≠ 0 := by
    by_cases h : v ∈ S
    · exact (exists_zeta_ne E (hv v) good sh wh ne).imp fun _ => .intro (absurd h)
    have o (w) (m : w ∈ placesOver₃ L v) : w.under (𝓞 K) ∉ S := mem_placesOver_iff_under_eq.1 m ▸ h
    exact ⟨1, fun _ => rfl, by simpa only [Pi.one_apply, mul_one] using zeta_ne (hv v) (fun w m => cs w (o w m)) fun w m => (hα w (o w m)).2.2⟩
  choose x one z using ex
  refine ⟨fun w g => V w (g * x (w.under (𝓞 K)) w), P.data u sh (fun w => ?_) fun w h => ?_, fun v => ne_of_eq_of_ne ?_ (z v)⟩
  · obtain ⟨l, hl, y, e⟩ := wh w
    exact ⟨l, hl, (π.loc w).π (x (w.under (𝓞 K)) w) y, by simp [e]⟩
  · simp only [one _ h, Pi.one_apply, mul_one]; exact ⟨cs_one (cs w h), fun _ => cs_K (cs w h)⟩
  · exact congrArg (Per.zeta · 1) (funext fun g => Finset.prod_congr rfl fun w _ => by simp only [mem_placesOver_iff_under_eq.1 w.2])

end ArtinSoluble.X.A12.Per.Vec
