import Gln.ArtinConjecture.GaloisFields.PadicGroups.SymmetricSpace.WeilFormula
set_option autoImplicit false
open MeasureTheory Matrix Topology
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.NormalisedInvariantMeasureExistence
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {N : ℕ}

abbrev lam (N : ℕ) : Measure (Q.x.G N) := Measure.haar
abbrev nu (N : ℕ) : Measure (Q.y.G N) := Measure.haar

def cv (g : Q.x.G N) : ℝ≥0∞ := nu Q N (T Q g)

theorem cutoffVolume_ne_zero (g : Q.x.G N) : cv Q g ≠ 0 := ((T_open Q g).measure_pos _ ⟨1, one_mem_T Q g⟩).ne'

theorem cutoffVolume_ne_top (g : Q.x.G N) : cv Q g ≠ ⊤ := (T_compact Q g).measure_lt_top.ne

theorem cutoffVolume_mul_integralGL (g k : Q.x.G N) (hk : k ∈ IntegralGLSubgroup₂ Q N) : cv Q (g * k) = cv Q g := by
  rw [cv, T_right Q g k hk]; rfl

theorem cutoffVolume_baseEmbedding_mul (x : Q.y.G N) (g : Q.x.G N) : cv Q (ι Q N x * g) = cv Q g := by
  rw [cv, T_left]
  have e : (fun y => x⁻¹ * y * x) ⁻¹' T Q g = (fun y => x⁻¹ * y) ⁻¹' ((fun y => y * x) ⁻¹' T Q g) := by
    ext y; simp only [Set.mem_preimage]
  rw [e, measure_preimage_mul, measure_preimage_mul_right, cv]

theorem nbhd (g : Q.x.G N) : IsOpen ((fun h => g⁻¹ * h) ⁻¹' (IntegralGLSubgroup₂ Q N : Set (Q.x.G N))) ∧
    g ∈ (fun h => g⁻¹ * h) ⁻¹' (IntegralGLSubgroup₂ Q N : Set (Q.x.G N)) :=
  ⟨(isOpen_integralGLSubgroup Q).preimage (continuous_const_mul _), by
    simp only [Set.mem_preimage, inv_mul_cancel]; exact (IntegralGLSubgroup₂ Q N).one_mem⟩

theorem isOpen_cv_preimage (s : Set ℝ≥0∞) : IsOpen (cv Q (N := N) ⁻¹' s) := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨_, fun h hh => ?_, (nbhd Q g).1, (nbhd Q g).2⟩
  have e : h = g * (g⁻¹ * h) := by group
  rw [Set.mem_preimage, e, cutoffVolume_mul_integralGL Q g _ hh]; exact hg

theorem isOpen_representativeCosetUnion : IsOpen (RepresentativeCosetUnion Q N) := by
  rw [isOpen_iff_forall_mem_open]
  rintro g ⟨k, hk, hg⟩
  refine ⟨_, fun h hh => ?_, (nbhd Q g).1, (nbhd Q g).2⟩
  have e : h = g * (g⁻¹ * h) := by group
  have hr : rep Q h = rep Q g := rep_eq Q 1 _ hh (by rw [map_one, one_mul]; exact e)
  refine ⟨k * (g⁻¹ * h), (IntegralGLSubgroup₂ Q N).mul_mem hk hh, ?_⟩
  rw [hr, ← mul_assoc, ← hg]; exact e

def phi (N : ℕ) : Q.x.G N → ℝ≥0∞ := (RepresentativeCosetUnion Q N).indicator fun g => (cv Q g)⁻¹

theorem phi_meas : Measurable (phi Q N) :=
  Measurable.indicator (fun s _ => (isOpen_cv_preimage Q (Inv.inv ⁻¹' s)).measurableSet) (isOpen_representativeCosetUnion Q).measurableSet

theorem phi_avg (g : Q.x.G N) : ∫⁻ x, phi Q N (ι Q N x * g) ∂nu Q N = 1 := by
  obtain ⟨x0, k0, hk0, e⟩ := rep_rel Q g
  set r := rep Q g with hr
  have hrep : ∀ y, rep Q (ι Q N y * g) = r := fun y =>
    rep_eq Q y 1 (IntegralGLSubgroup₂ Q N).one_mem (by rw [mul_one])
  have hcv : ∀ y, cv Q (ι Q N y * g) = cv Q r := fun y => by
    rw [cutoffVolume_baseEmbedding_mul, e, cutoffVolume_mul_integralGL _ _ _ hk0, cutoffVolume_baseEmbedding_mul]
  have hset : ∀ y, ι Q N y * g ∈ RepresentativeCosetUnion Q N ↔ y * x0 ∈ T Q r := by
    intro y
    simp only [RepresentativeCosetUnion, Set.mem_ofPred_eq, hrep, T]
    constructor
    · rintro ⟨k, hk, hk'⟩
      have h2 : r⁻¹ * ι Q N (y * x0) * r = k * k0⁻¹ := by
        rw [e] at hk'
        calc r⁻¹ * ι Q N (y * x0) * r = r⁻¹ * (ι Q N y * (ι Q N x0 * r * k0)) * k0⁻¹ := by
              rw [map_mul]; group
          _ = r⁻¹ * (r * k) * k0⁻¹ := by rw [hk']
          _ = k * k0⁻¹ := by group
      rw [h2]; exact (IntegralGLSubgroup₂ Q N).mul_mem hk ((IntegralGLSubgroup₂ Q N).inv_mem hk0)
    · intro h
      refine ⟨r⁻¹ * ι Q N (y * x0) * r * k0, (IntegralGLSubgroup₂ Q N).mul_mem h hk0, ?_⟩
      conv_lhs => rw [e]
      rw [map_mul]; group
  have hfun : (fun y => phi Q N (ι Q N y * g)) =
      ((fun y => y * x0) ⁻¹' T Q r).indicator (fun _ => (cv Q r)⁻¹) := funext fun y => by
    by_cases hy : y * x0 ∈ T Q r
    · rw [Set.indicator_of_mem (Set.mem_preimage.2 hy : y ∈ (fun y => y * x0) ⁻¹' T Q r), phi,
        Set.indicator_of_mem ((hset y).2 hy), hcv]
    · rw [Set.indicator_of_notMem (fun h => hy (Set.mem_preimage.1 h) : y ∉ (fun y => y * x0) ⁻¹' T Q r), phi,
        Set.indicator_of_notMem (fun h => hy ((hset y).1 h))]
  rw [hfun, lintegral_indicator_const ((T_open Q r).measurableSet.preimage (measurable_mul_const x0)),
    measure_preimage_mul_right, ← cv, ENNReal.inv_mul_cancel (cutoffVolume_ne_zero Q r) (cutoffVolume_ne_top Q r)]

end ArtinGaloisProofs.NormalisedInvariantMeasureExistence
