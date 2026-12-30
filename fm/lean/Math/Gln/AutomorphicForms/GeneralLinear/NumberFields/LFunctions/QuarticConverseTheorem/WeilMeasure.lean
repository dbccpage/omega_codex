import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.ExplicitFormulaSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesAtOnePrime

open Filter Topology Complex MeasureTheory
open GaussianFoundations QuaternionForms QuaternionForms.Ram QuaternionForms.Local.Fields
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Converse.Prime
open Automorphic (IsChar)
variable {p : Nat.Primes}

instance instSecondCountableTopologyGalPValNatPrime : SecondCountableTopology (PadicAbsoluteGaloisGroup p) :=
  have := Motives.GalQ.secondCountable
  let ι : Motives.Qbar →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  ((Weil.continuous_restrict ι).isClosedEmbedding (Weil.restrict_injective ι)).isEmbedding.secondCountableTopology

instance instSecondCountableTopologySubtypeProdGalPValNatPrimeMultiplicativeIntMemSubgroupWeilGroup : SecondCountableTopology (WeilGroup p) :=
  have : SecondCountableTopology (Multiplicative ℤ) := inferInstanceAs (SecondCountableTopology ℤ)
  TopologicalSpace.Subtype.secondCountableTopology _

abbrev S (p : Nat.Primes) (k : ℤ) : Set (LocalWeilGroupProdSphere p) := {g | WeilGroup.deg g.1 = k}

theorem isOpen_S (k : ℤ) : IsOpen (S p k) :=
  (isOpen_discrete {k}).preimage (Weil.Numbers.continuous_deg.comp continuous_fst)

theorem isCompact_S (k : ℤ) : IsCompact (S p k) := by
  convert (Weil.Numbers.isCompact_deg (p := p) k).prod (isCompact_univ (X := Lie.S3)) using 1
  ext g; simp

theorem meas_S (k : ℤ) : MeasurableSet (S p k) := (isOpen_S k).measurableSet

theorem one_mem_S : (1 : LocalWeilGroupProdSphere p) ∈ S p 0 := deg_one

instance : LocallyCompactSpace (LocalWeilGroupProdSphere p) :=
  (isCompact_S 0).locallyCompactSpace_of_mem_nhds_of_group ((isOpen_S 0).mem_nhds one_mem_S)

theorem volume_spec : (WeilGroup.volume p).IsHaarMeasure ∧ WeilGroup.volume p (S p 0) = 1 :=
  Classical.epsilon_spec (p := fun μ : Measure (LocalWeilGroupProdSphere p) => μ.IsHaarMeasure ∧ μ (S p 0) = 1)
    ⟨Measure.haarMeasure ⟨⟨S p 0, isCompact_S 0⟩, 1, (isOpen_S 0).interior_eq.symm ▸ one_mem_S⟩, inferInstance, Measure.haarMeasure_self⟩

instance instIsHaarMeasureProdSubtypeGalPValNatPrimeMultiplicativeIntMemSubgroupWeilGroupElemQuaternionRealS3Volume : (WeilGroup.volume p).IsHaarMeasure := volume_spec.1

theorem descends : Descends (LocalRamificationGroup p) := by
  convert (Local.isFiltration_ram p).descends.map (MonoidHom.inl _ Lie.S3) (Continuous.prodMk_left 1) using 2 with s
  ext ⟨a, b⟩
  exact ⟨fun h => ⟨a, h.1, Prod.ext rfl (Subgroup.mem_bot.1 h.2).symm⟩, by rintro ⟨c, h, ⟨⟩⟩; exact ⟨h, Subgroup.mem_bot.2 rfl⟩⟩

theorem deg_eq_zero_of_mem_localRamificationGroup {s : ℝ} {x : LocalWeilGroupProdSphere p} (h : x ∈ LocalRamificationGroup p s) : WeilGroup.deg x.1 = 0 ∧ x.2 = 1 := ⟨mem_inertia.1 h.1.1, h.2⟩

def dens (g : LocalWeilGroupProdSphere p) : ℝ≥0∞ := ‖WeilGroup.weilToQuaternion g‖ₑ ^ 2 / ‖1 - WeilGroup.weilToQuaternion g‖ₑ ^ 2

def m (p : Nat.Primes) (k : ℤ) : Measure (LocalWeilGroupProdSphere p) := ((WeilGroup.volume p).withDensity dens).restrict (S p k)

instance (k : ℤ) : SFinite (m p k) := by unfold m; infer_instance

theorem ae_spread (T : Set ℝ) : ∀ᵐ g ∂spread (LocalRamificationGroup p) T, g ∈ S p 0 := by
  rw [ae_iff]
  refine ((descends (p := p)).spread_apply (meas_S 0).compl T).trans ?_
  rw [lintegral_congr (g := fun _ => 0), lintegral_zero]
  exact fun r => ae_iff.1 ((ae_prob ((descends (p := p)).compact r)).mono fun x h => (deg_eq_zero_of_mem_localRamificationGroup h).1)

theorem restrict_zero : (WeilGroup.measure p).restrict (S p 0) = ENNReal.ofReal (Real.log (p : ℕ)) • (m p 0 + spread (LocalRamificationGroup p) (Set.Ioi 1)) := by
  rw [WeilGroup.measure, Measure.restrict_smul, Measure.restrict_add]
  congr 2
  exact Measure.restrict_eq_self_of_ae_mem (ae_spread _)

theorem restrict_ne {k : ℤ} (h : k ≠ 0) : (WeilGroup.measure p).restrict (S p k) = ENNReal.ofReal (Real.log (p : ℕ)) • m p k := by
  have e : (spread (LocalRamificationGroup p) (Set.Ioi 1)).restrict (S p k) = 0 :=
    Measure.restrict_eq_zero.2 (measure_mono_null (fun x hx h0 => h (hx.symm.trans h0)) (ae_iff.1 (ae_spread _)))
  rw [WeilGroup.measure, Measure.restrict_smul, Measure.restrict_add]
  congr 1
  exact (congrArg _ e).trans (add_zero _)

theorem map_m {s : ℝ} {x : LocalWeilGroupProdSphere p} (h : x ∈ LocalRamificationGroup p s) (k : ℤ) : (m p k).map (x * ·) = m p k := by
  obtain ⟨h1, h2⟩ := deg_eq_zero_of_mem_localRamificationGroup h
  have d : ∀ g : LocalWeilGroupProdSphere p, WeilGroup.deg (x * g).1 = WeilGroup.deg g.1 := fun g => by rw [Prod.fst_mul, deg_mul, h1, zero_add]
  ext A hA
  have hB := measurable_const_mul x hA
  rw [Measure.map_apply (measurable_const_mul x) hA, m, Measure.restrict_apply hB, Measure.restrict_apply hA,
    withDensity_apply _ (hB.inter (meas_S k)), withDensity_apply _ (hA.inter (meas_S k)), ← lintegral_indicator (hB.inter (meas_S k)),
    ← lintegral_indicator (hA.inter (meas_S k)), ← lintegral_mul_left_eq_self ((A ∩ S p k).indicator dens) x]
  congr 1; ext g
  have : dens (x * g) = dens g := by simp only [dens, WeilGroup.weilToQuaternion, d, Prod.snd_mul, h2, one_mul]
  have e : g ∈ (x * ·) ⁻¹' A ∩ S p k ↔ x * g ∈ A ∩ S p k := and_congr_right fun _ => (d g).congr_left.symm
  by_cases t : x * g ∈ A ∩ S p k
  · rw [Set.indicator_of_mem t, Set.indicator_of_mem (e.2 t), this]
  · rw [Set.indicator_of_notMem t, Set.indicator_of_notMem (mt e.1 t)]

theorem char_mul {G : Type} [Group G] [TopologicalSpace G] {n} {g : G → ℂ} (h : IsChar n g) {x : G} (hx : g x = g 1) (y : G) : g (x * y) = g y := by
  rw [h.map_one] at hx
  obtain ⟨ρ, -, e⟩ := Automorphic.isChar_iff.1 h
  rw [← e, ← e, map_mul, FiniteCoverTheory.Join.eq_one_of_trace ((e x).trans hx), one_mul]

theorem eq_one {e : LocalWeilGroupProdSphere p → ℂ} (h : IsChar 1 e) (k : Kills e (LocalRamificationGroup p 1)) (x : LocalWeilGroupProdSphere p) (hx : WeilGroup.deg x.1 = 0) : e x = 1 := by
  have o : e 1 = 1 := by simpa using h.map_one
  let f : Lie.S3 →* ℂ := ⟨⟨fun u => e (1, u), o⟩, fun u v => by rw [← h.map_mul]; simp⟩
  have : f.toHomUnits x.2 = 1 := Abelianization.commutator_subset_ker _ (Lie.S3.perfect ▸ Subgroup.mem_top _)
  have e2 : e (1, x.2) = 1 := congrArg Units.val this
  have e1 : e (x.1, 1) = 1 := (k (x.1, 1) ⟨by rw [ram_start le_rfl]; exact mem_inertia.2 hx, rfl⟩).trans o
  rw [show x = (x.1, 1) * (1, x.2) by simp, h.map_mul, e1, e2, one_mul]

theorem integral_eq_zero {μ : Measure (LocalWeilGroupProdSphere p)} {x : LocalWeilGroupProdSphere p} (h : μ.map (x * ·) = μ) {F : LocalWeilGroupProdSphere p → ℂ} {c : ℂ} (hc : c ≠ 1)
    (hF : ∀ y, F (x * y) = c * F y) : ∫ y, F y ∂μ = 0 := by
  have := (measurableEmbedding_mulLeft x).integral_map (μ := μ) F
  simp only [h, hF, integral_const_mul] at this
  exact (mul_left_eq_self₀.1 this.symm).resolve_left hc

theorem log_pos : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.2.one_lt)

end GeneralLinearForms.Converse.Prime
