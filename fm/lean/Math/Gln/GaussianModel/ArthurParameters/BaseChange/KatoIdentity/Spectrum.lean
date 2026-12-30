import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Spherical
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Eigenvectors
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.NullSequences

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open NumberField Matrix MeasureTheory Filter Topology Chevalley IsDedekindDomain.HeightOneSpectrum
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing ENNReal

section
variable {Γ A X : Type} [Group Γ] [Group A] [MeasurableSpace X] [MulAction A X] [MeasurableConstSMul A X] {m : Measure X} [SMulInvariantMeasure A X m]
  (j : Γ →* A) (I : Subgroup Γ) [Finitary (Γ ⧸ I) I] {f : Lp ℂ 2 m} {φ : X → ℂ}

theorem cosetSum_eq (x : Γ) (F) : Spectrum.cosetSum I x F = (orb I (x : Γ ⧸ I)).card * mean I (x : Γ ⧸ I) (F ·.out) := by
  rw [mean_apply, smul_eq_mul, mul_inv_cancel_left₀ card_orb_ne]
  exact finsum_mem_eq_finite_toFinset_sum _ _

theorem exists_invariant [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] [SFinite m] (c : IsCompact (I : Set Γ))
    (meas : Measurable fun p : X × Γ => (j p.2)⁻¹ • p.1) (fix : f ∈ fixed ((regular A m).comp j) I) :
    ∃ φ, Measurable φ ∧ f =ᵐ[m] φ ∧ ∀ k ∈ I, ∀ ω, φ (j k • ω) = φ ω := by
  have : CompactSpace I := isCompact_iff_compactSpace.1 c
  have : IsProbabilityMeasure (Measure.haarMeasure (G := I) ⊤) := ⟨Measure.haarMeasure_self⟩
  have h : Measurable fun p : X × I => f ((j p.2)⁻¹ • p.1) := (Lp.stronglyMeasurable f).measurable.comp (meas.comp (measurable_id.prodMap measurable_subtype_coe))
  refine ⟨_, (h.stronglyMeasurable.integral_prod_right' (ν := .haarMeasure ⊤)).measurable, ?_, fun k p ω => ?_⟩
  · filter_upwards [(Measure.ae_ae_comm (μ := m) (ν := .haarMeasure ⊤) (p := fun ω (k : I) => f ((j k)⁻¹ • ω) = f ω)
      (measurableSet_eq_fun h ((Lp.stronglyMeasurable f).measurable.comp measurable_fst))).2
      (.of_forall fun k => (coe_regular (j k) f).symm.trans (.of_eq (congrArg _ (congrArg _ (fix k k.2)))))] with ω e
    exact .trans (by simp) (integral_congr_ae e).symm
  · rw [← integral_mul_left_eq_self _ (⟨k, p⟩ : I)]; simp [mul_smul]

variable {j I} in
theorem eLpNorm_error (e : f =ᵐ[m] φ) (fix : ∀ k ∈ I, ∀ ω, φ (j k • ω) = φ ω) (x : Γ) (F) :
    eLpNorm (fun ω => Spectrum.cosetSum I x (fun y => φ (j y⁻¹ • ω)) - Spectrum.cosetSum I x F * φ ω) 2 m =
      .ofReal ((orb I (x : Γ ⧸ I)).card * ‖coset ((regular A m).comp j) I x f - mean I (x : Γ ⧸ I) (F ·.out) • f‖) := by
  have h (y) : (regular A m).comp j y f =ᵐ[m] fun ω => φ (j y⁻¹ • ω) := by
    rw [map_inv]; exact (coe_regular (j y) f).trans ((measurePreserving_smul (j y)⁻¹ m).quasiMeasurePreserving.ae_eq_comp e)
  have p : f ∈ fixed ((regular A m).comp j) I := fun k p => Lp.ext ((h k).trans (by simpa only [fix _ (inv_mem p)] using e.symm))
  rw [← Complex.norm_natCast, ← norm_smul, ofReal_norm, Lp.enorm_def, smul_sub, smul_smul, ← cosetSum_eq, coset_apply, proj_eq_self.2 p, proj_eq_avg p, avg_apply,
    mean_apply, smul_inv_smul₀ card_orb_ne]
  refine eLpNorm_congr_ae (((Lp.coeFn_sub _ _).trans (((Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun p _ => h p.out)).sub
    ((Lp.coeFn_smul _ _).trans (e.const_smul _)))).trans (.of_forall fun ω => ?_)).symm
  simp [cosetSum_eq, mean_apply, mul_inv_cancel_left₀ card_orb_ne]

end

variable {ι n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : Place E) {μ : ι → ℤ} {g : ι → ℂˣ}

local notation "K" => adicCompletion E v
local notation "O" => adicCompletionIntegers E v

theorem exists_twist {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (D : Disc R S) [h : D.IsField] (u : Rˣ) :
    ∃ D' : Disc R S, D'.IsField ∧ D'.τ = D.τ * Units.map (algebraMap R S).toMonoidHom u := by
  refine ⟨⟨D.t * u, _, by simp [D.map_t], D.injective, fun c => mul_assoc D.t u c ▸ D.isUnit _⟩, ⟨by simpa using h.1, fun c ne => ?_⟩, rfl⟩
  obtain ⟨k, w, rfl⟩ := h.2 c ne
  exact ⟨k, (u ^ k)⁻¹ * w, congrArg Units.val (show D.τ ^ k * Units.map (algebraMap R S).toMonoidHom w = _ * Units.map (algebraMap R S).toMonoidHom _ by
    simp [mul_zpow, mul_assoc])⟩

theorem exists_global : ∃ D : Disc O K, D.IsField ∧ Valued.v D.τ.1 = .exp (-1 : ℤ) ∧ ∃ z : Eˣ, Units.map (algebraMap E K).toMonoidHom z = D.τ := by
  obtain ⟨z, e⟩ := v.valuation_exists_uniformizer E
  replace e : Valued.v (algebraMap E K z) = _ := (valuedAdicCompletion_eq_valuation' v z).trans e
  have one : Valued.v (algebraMap E K z / (disc v).τ.1) = 1 := by rw [map_div₀, e, disc_τ, div_self WithZero.exp_ne_zero]
  obtain ⟨D, f, h⟩ := exists_twist (disc v) (adicCompletionIntegers.isUnit_iff_valued_eq_one (a := ⟨_, one.le⟩) |>.2 one).unit
  replace h : D.τ.1 = algebraMap E K z := (congrArg Units.val h).trans (mul_div_cancel₀ _ (disc v).τ.ne_zero)
  exact ⟨D, f, by rw [h, e], .mk0 z fun e => D.τ.ne_zero (by rw [h, e, map_zero]), Units.ext h.symm⟩

@[irreducible] def global : Disc O K := (exists_global v).choose

theorem global_spec : (global v).IsField ∧ Valued.v (global v).τ.1 = .exp (-1 : ℤ) ∧ ∃ z : Eˣ, Units.map (algebraMap E K).toMonoidHom z = (global v).τ := by
  unfold global; exact (exists_global v).choose_spec

theorem global_pow : (global v).pow = (disc v).pow := funext fun _ => AddSubgroup.ext fun _ => (mem_pow_iff' _ (global_spec v).2.1).trans mem_pow_iff.symm

def full : Tame v := ⟨((Valued.v : Valuation K _).toMonoidWithZeroHom.toMonoidHom.comp (Units.coeHom K)).ker, fun _ => id, _, 1, one_pos, (global_spec v).2.1⟩

variable {v} in
theorem mem_iwahori (ℓ : Tame v) (h : ∀ s, Valued.v s.1 = 1 → s ∈ ℓ.S) {x} : x ∈ iwahori G ℓ ↔ x.1 ∈ G.I (disc v) := ⟨iwahori_le G ℓ, fun m => by
  obtain ⟨u, p, z, u', q, e⟩ := factor_points G _ C.isRegular_reg m
  rw [e]
  refine mul_mem (mul_mem (radical_le G ℓ (x := u) p.2) (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ fun i _ => h _ ?_))) (radical_le G ℓ (x := u') q.2)
  exact adicCompletionIntegers.isUnit_iff_valued_eq_one.1 (z i).isUnit⟩

def setting : Setting G O K where
  D := global v
  isField := (global_spec v).1
  I := iwahori G (full v)
  J := G.integral v
  mem_I := (mem_iwahori G (full v) fun _ => id).trans (by simp only [Chevalley.I, Disc.gauge, global_pow])
  mem_J := (G.mem_integral_hyper v).trans (by simp only [hyper, Disc.gauge, global_pow]; rfl)
  q := v.asIdeal.absNorm
  card := by
    have : Ideal.span {(global v).t} = .span {(disc v).t} := Ideal.ext fun c => by
      rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← pow_one (global v).t, ← Disc.map_mem_iff, global_pow, Disc.map_mem_iff, pow_one]
    rw [this]; exact Spectrum.Induce.card_residues v
  ne := Spectrum.absNorm_ne_zero v
  compact := G.isCompact_integral v
  isOpen := isOpen_iwahori G _
  wave := G.planeWave v
  waveRootInvariant g α c x p := by simpa using G.planeWave_mul v g 0 (u := root G α c) (G.x_mem_U α _ p c) x
  waveRightInvariant := G.planeWave_mul_integral v
  waveToralEq g μ := by
    have ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := mod_cast Spectrum.absNorm_ne_zero v
    rw [G.isPlaneWave v g _ 1 μ _ 1 (one_mem _) (G.isUnipotent_iff.2 (one_mem _)) (global_spec v).2.1 (by rw [one_mul, Subgroup.coe_one, mul_one, cochar_eq]; rfl),
      show (v.asIdeal.absNorm : ℂ) ^ ∑ i, μ i = ∏ i, (v.asIdeal.absNorm : ℂ) ^ μ i from Finset.univ.induction (by simp) (by simp +contextual [zpow_add₀ ne]), ← Finset.prod_mul_distrib]
    simp only [← mul_zpow, mul_div_cancel₀ _ ne]; simp [char]

variable {v} in
theorem shift_eq (ℓ : Tame v) (π : G.points K →* H ≃ₗᵢ[ℂ] H) (d : C.IsDominant μ) {y} (fix : y ∈ fixed π (iwahori G (full v))) :
    shift G ℓ π μ y = shift G (full v) π (ℓ.d • μ) y := by
  have key (ℓ : Tame v) {μ} (d : C.IsDominant μ) : coset π (iwahori G ℓ) (step G ℓ μ) y = proj π (unip G v C.reg) (π (step G ℓ μ) y) := by
    have fix : y ∈ fixed π (iwahori G ℓ) := fun k m => fix k ((mem_iwahori G (full v) fun _ => id).2 (iwahori_le G ℓ m))
    rw [coset_apply, proj_eq_self.2 fix, ← (proj_eq_self (I := unip G v C.reg)).2 fun k m => proj_mem π _ _ k (radical_le G ℓ m.2)]
    refine apply_proj (proj π _).toLinearMap fix fun k m => ?_
    obtain ⟨u, p, j, q, e⟩ := mul_step d m
    rw [e]; simp [fix j q, proj_rep p]
  rw [shift, shift, _root_.smul_apply, _root_.smul_apply, ← step, ← step, key ℓ d, key _ fun i => by rw [dotProduct_smul]; exact nsmul_nonneg (d i) _]
  refine congrArg₂ _ (by simp [full, ← Finset.mul_sum, _root_.zpow_mul]) (congrArg _ ?_)
  have := (mem_iwahori G (full v) fun _ => id).2 (step_eq G ℓ (full v) (μ := μ) (one_smul ..).symm)
  generalize step G (full v) (ℓ.d • μ) = a at this ⊢
  simpa using (congrArg (π (step G ℓ μ)) (fix _ this)).symm

abbrev localRep := (automorphic G E).comp (G.place v)

theorem ω_one : (setting G v).ω g 1 = 1 := mean_const (L := G.integral v) (F := fun p : _ ⧸ G.integral v => G.planeWave v g p.out) fun k m =>
  (Spectrum.apply_out (G.planeWave_mul_integral v g (k * 1))).trans (by simpa using G.planeWave_mul_integral v g 1 k m)

theorem inSpectrum_iff : G.InSpectrum v g ↔ (setting G v).ω g ∈ joint (coset (localRep G v) (G.integral v)) := by
  have error {f : Lp ℂ 2 (G.measure E)} {φ} (e : f =ᵐ[G.measure E] φ) (fix : ∀ k ∈ G.integral v, ∀ ω, φ (G.place v k • ω) = φ ω) (x) :
      eLpNorm (Spectrum.error G v (G.planeWave v g) φ x) 2 (G.measure E) =
        .ofReal ((orb (G.integral v) (x : _ ⧸ G.integral v)).card * ‖coset (localRep G v) (G.integral v) x f - (setting G v).ω g x • f‖) :=
    eLpNorm_error e fix x (G.planeWave v g)
  have one := ω_one G v (g := g)
  generalize (setting G v).ω g = z at error one
  refine ⟨fun ⟨m, F, _, _, wave, h⟩ s ε pos => ?_, fun h => Spectrum.inSpectrum_of_lt G v (G.isPlaneWave v g) fun s ε pos => ?_⟩
  · rw [G.eq_measure m, wave.eq] at h
    obtain ⟨φ, meas, one, fix, lt⟩ := h s (.ofReal ε) (by simpa)
    have mem : MemLp φ 2 (G.measure E) := one.trans_lt ENNReal.one_lt_top
    replace one : ‖mem.toLp‖ = 1 := by simp [one]
    refine ⟨mem.toLp, norm_ne_zero_iff.1 (one.trans_ne one_ne_zero), fun x m => ?_⟩
    rw [one, mul_one]
    exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast_iff_ne_zero.2 (Nat.cast_ne_zero.1 card_orb_ne))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff pos).1 ((error mem.coeFn_toLp fix x).symm.trans_lt (lt x m)))
  obtain ⟨δ, pos, small⟩ := ((s.eventually_all).2 fun x _ => ((ENNReal.continuous_ofReal.comp
    (continuous_const_mul ((orb (G.integral v) (x : _ ⧸ G.integral v)).card : ℝ))).tendsto' 0 0 (by simp)).eventually_lt_const pos).exists_gt
  obtain ⟨f, ne, fix, le⟩ := exists_fixed h one s pos
  obtain ⟨φ, meas, e, inv⟩ := exists_invariant (G.place v) _ (G.isCompact_integral v) (Continuous.measurable (by fun_prop)) fix
  refine ⟨φ, meas, ?_⟩
  rw [← eLpNorm_congr_ae e, ← Lp.enorm_def]
  refine ⟨enorm_ne_zero.2 ne, enorm_ne_top, inv, fun x m => ?_⟩
  grw [error e inv, le x m, ← mul_assoc, ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm]
  exact ENNReal.mul_lt_mul_left (enorm_ne_zero.2 ne) enorm_ne_top (small x m)

variable (E) in
theorem exists_isometry (α : G.points 𝔸[E] →* G.points 𝔸[E]) (meas : Measurable α) (onto : Function.Surjective α) (rat : ∀ x ∈ G.rational E, α x ∈ G.rational E) :
    ∃ U : _ →ₗᵢ[ℂ] _, ∀ x f, U (automorphic G E (α x) f) = automorphic G E x (U f) := by
  obtain ⟨ε, mε, equi⟩ : ∃ ε : G.Space E → G.Space E, Measurable ε ∧ ∀ x ω, ε (x • ω) = α x • ε ω := by
    refine ⟨fun ω => α (Arithmetic.sec _ ω), QuotientGroup.continuous_mk.measurable.comp (meas.comp Arithmetic.measurable_sec), fun x ω => ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← map_inv, ← map_mul, ← map_mul]
    refine rat _ ?_
    rw [← QuotientGroup.eq, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, Arithmetic.mk_sec, Arithmetic.mk_sec]
  have : SMulInvariantMeasure (G.points 𝔸[E]) _ ((G.measure E).map ε) := ⟨onto.forall.2 fun x s ms => by
    rw [Measure.map_apply mε ms, Measure.map_apply mε (measurable_const_smul _ ms), ← measure_preimage_smul _ x (ε ⁻¹' s)]
    simp only [Set.preimage_preimage, equi]⟩
  have : IsProbabilityMeasure ((G.measure E).map ε) := ⟨by simp [Measure.map_apply mε]⟩
  have p : MeasurePreserving ε (G.measure E) (G.measure E) := ⟨mε, G.eq_measure _⟩
  refine ⟨Lp.compMeasurePreservingₗᵢ ℂ ε p, fun x f => Lp.ext ?_⟩
  refine (Lp.coeFn_compMeasurePreserving _ p).trans ((p.quasiMeasurePreserving.ae_eq_comp (coe_regular _ f)).trans (((coe_regular x _).trans
    ((measurePreserving_smul x⁻¹ _).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f p))).trans (.of_forall fun ω => ?_)).symm)
  simp only [Function.comp_apply, equi, map_inv]

theorem outer_mem {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (z a) (x : G.points S) (m : x ∈ ((G.points R).map (GeneralLinearGroup.map f)).subgroupOf _) :
    outer G (Units.map f.toMonoidHom z) a x ∈ ((G.points R).map (GeneralLinearGroup.map f)).subgroupOf _ := by
  obtain ⟨y, m, e⟩ := m
  obtain rfl : G.mapPoints f ⟨y, m⟩ = x := Subtype.ext e
  exact ⟨_, (outer G z a ⟨y, m⟩).2, congrArg Subtype.val (map_outer G z a f ⟨y, m⟩)⟩

theorem inSpectrum_of_outer (a) (m : (setting G v).ω g ∈ joint (coset ((localRep G v).comp (outer G (global v).τ a)) (G.integral v))) : G.InSpectrum v g := by
  obtain ⟨z, e⟩ := (global_spec v).2.2
  obtain ⟨U, h⟩ := exists_isometry (E := E) (G := G) (outer G (Units.map (algebraMap E 𝔸[E]).toMonoidHom z) a) (continuous_outer ..).measurable (outerAut G _ (.ofAdd a)).surjective
    (outer_mem G (algebraMap E 𝔸[E]) z a)
  refine (inSpectrum_iff G v).2 (joint_subset (σ := (localRep G v).comp (outer G (global v).τ a)) (π := localRep G v) U (fun x f => ?_) (ω_one G v) m)
  simp only [MonoidHom.comp_apply, ← h]
  refine congrArg (U <| automorphic G E · f) ?_
  refine eq_of_roots ((G.place v).comp (outer G (global v).τ a)) ((outer G (Units.map (algebraMap E 𝔸[E]).toMonoidHom z) a).comp (G.place v)) (fun α c => ?_) x
  simp only [MonoidHom.comp_apply, outer_root, place_root, ← e, ← map_zpow]
  exact congrArg _ (adeleAt_mul v _ c)

end ArthurParameters.Change.KatoIdentity
