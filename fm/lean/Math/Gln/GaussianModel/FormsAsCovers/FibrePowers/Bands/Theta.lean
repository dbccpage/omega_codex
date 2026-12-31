import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Null
import Mathlib.MeasureTheory.Measure.SeparableMeasure
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations Rules Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} {θ θ' ψ : Z → ℝ} {t : ℝ}

def both (Z : GaussianFoundations.Flow) : Measure Z := volume.withDensity fun z => .ofReal (1 + Z.exp z)

instance : SigmaFinite (both Z) := SigmaFinite.withDensity_ofReal _

theorem integrable_both : Integrable θ (both Z) ↔ Integrable fun z => θ z * (1 + Z.exp z) := by
  rw [both, integrable_withDensity_iff (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (add_pos one_pos (Z.exp_pos _)).le]

theorem integral_both (θ : Z → ℝ) : ∫ z, θ z ∂both Z = ∫ z, (1 + Z.exp z) * θ z := by
  rw [both, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (add_pos one_pos (Z.exp_pos _)).le, smul_eq_mul]

theorem integrable_of_both (h : Integrable θ (both Z)) : Integrable θ ∧ Integrable (fun z => Z.exp z * θ z) ∧ Integrable (Z.adj θ) := by
  have a : Integrable θ := h.mono_measure (withDensity_one.ge.trans (withDensity_mono (.of_forall fun z => by simpa using (Z.exp_pos z).le)))
  have b : Integrable fun z => Z.exp z * θ z := ((integrable_both.1 h).sub a).congr (.of_forall fun z => by simp; ring)
  exact ⟨a, b, b.comp_inv.congr (.of_forall (by simp [Flow.adj]))⟩

def size (θ : Z → ℝ) : ℝ := ∫ z, |θ z| ∂both Z

theorem le_size (h : Integrable θ (both Z)) : (∫ z, |θ z|) ≤ size θ ∧ ∫ z, |Z.adj θ z| ≤ size θ := by
  obtain ⟨a, b, -⟩ := integrable_of_both h.abs
  have e : ∫ z, |Z.adj θ z| = ∫ z, Z.exp z * |θ z| := .trans (by simp [mass, Flow.adj, abs_of_pos (Z.exp_pos _)]) (mass_adj (φ := fun z => |θ z|))
  simp only [size, integral_both, add_mul, one_mul]
  rw [integral_add a b, ← e]; constructor <;> simp <;> positivity

theorem size_add_le (a : Integrable θ (both Z)) (b : Integrable θ' (both Z)) : size (θ + θ') ≤ size θ + size θ' :=
  (integral_mono (a.add b).abs (a.abs.add b.abs) fun _ => abs_add_le ..).trans_eq (integral_add a.abs b.abs)

theorem integrable_open (h : IsOpenProfile ψ) : Integrable ψ (both Z) := by
  refine integrable_both.2 ((h.profile.2.add h.adj.profile.2.comp_inv).congr (.of_forall fun z => ?_))
  simp [Flow.adj]; ring

theorem adj_sub (θ θ' : Z → ℝ) : Z.adj (θ - θ') = Z.adj θ - Z.adj θ' := funext fun _ => mul_sub ..

theorem mass_le_add_size (a : Integrable θ (both Z)) (b : Integrable θ' (both Z)) : mass θ' ≤ mass θ + size (θ - θ') ∧ comass θ' ≤ comass θ + size (θ - θ') := by
  have h {f g : Z → ℝ} (a : Integrable f) (b : Integrable g) : mass g ≤ mass f + ∫ z, |(f - g) z| := by
    have := (neg_le_abs _).trans (abs_integral_le_integral_abs (f := f - g) (μ := volume))
    rw [integral_sub' a b] at this; unfold mass; linarith
  have l := le_size (a.sub b)
  have k := h (integrable_of_both a).2.2 (integrable_of_both b).2.2
  rw [mass_adj, mass_adj, ← adj_sub] at k
  exact ⟨by linarith [h (integrable_of_both a).1 (integrable_of_both b).1, l.1], by linarith [l.2]⟩

variable (C) in
structure IsTheta (θ : Z → ℝ) : Prop where
  nonneg : 0 ≤ θ
  continuous : Continuous θ
  integrable : Integrable θ (both Z)
  near : ∀ ε > 0, ∃ ψ, C.Fin ψ ∧ C.E ψ ≤ ε ∧ size (θ - ψ) ≤ ε

variable [C.Wide]
namespace IsTheta
theorem null (h : IsTheta C θ) : Null C θ := by
  have i := integrable_of_both h.integrable
  refine ⟨h.nonneg, h.continuous, i.1, i.2.2, fun {φ a b} o l p q => le_of_forall_pos_le_add fun ε e => ?_⟩
  obtain ⟨δ, d, k⟩ := C.exists_V_le o (mass θ + a) (comass θ + b) (half_pos e)
  obtain ⟨ψ, f, E, s⟩ := h.near _ (lt_min d (half_pos e))
  have j := integrable_open f.isOpen
  have m := mass_le_add_size h.integrable j
  rw [le_min_iff] at E s
  have v := (f.le_V (le_add_of_nonneg_right p.le) (le_add_of_nonneg_right q.le)).trans (k ψ _ _ f.isOpen ?_ (by linarith) (by linarith))
  · rw [add_sub_cancel_left, add_sub_cancel_left] at v; linarith
  refine (mass_sub (f.isOpen.sup o).profile f.profile).ge.trans (le_trans ?_ ((le_size (h.integrable.sub j)).1.trans s.1))
  exact integral_mono ((f.isOpen.sup o).profile.2.sub f.profile.2) (i.1.sub f.profile.2).abs fun z =>
    sub_le_iff_le_add.2 (max_le (by simp) (sub_le_iff_le_add.1 ((sub_le_sub_right (l z) _).trans (le_abs_self _))))

theorem zero : IsTheta C 0 := ⟨le_rfl, continuous_const, integrable_zero .., fun _ p => ⟨0, .zero, by simp [p.le], by simp [size, p.le]⟩⟩

theorem smul (h : IsTheta C θ) (p : 0 ≤ t) : IsTheta C (t • θ) := by
  refine ⟨smul_nonneg p h.nonneg, h.continuous.const_smul t, h.integrable.smul t, fun ε e => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (t ^ 2 + t)
  obtain ⟨ψ, f, a, b⟩ := h.near δ d
  refine ⟨_, (f.smul p).1, ?_, ?_⟩
  · grw [(f.smul p).2, a]; linarith [mul_nonneg p d.le]
  · have : size (t • θ - t • ψ) = t * size (θ - ψ) := by simp [size, ← mul_sub, abs_of_nonneg p, integral_const_mul]
    grw [this, b]; linarith [mul_nonneg (sq_nonneg t) d.le]

theorem add [C.Subadditive] (h : IsTheta C θ) (k : IsTheta C θ') : IsTheta C (θ + θ') := by
  refine ⟨add_nonneg h.nonneg k.nonneg, h.continuous.add k.continuous, h.integrable.add k.integrable, fun ε e => ?_⟩
  obtain ⟨ψ, f, a, b⟩ := h.near (ε / 4) (by positivity)
  obtain ⟨ψ', f', a', b'⟩ := k.near (ε / 4) (by positivity)
  obtain ⟨g, l⟩ := Square.Subadditive.out f f'
  refine ⟨_, g, ?_, ?_⟩
  · grw [a, a'] at l
    exact (Real.sqrt_le_left (by positivity)).1 l |>.trans (by linarith [Real.sq_sqrt (by positivity : 0 ≤ ε / 4)])
  · rw [add_sub_add_comm]; linarith [size_add_le (h.integrable.sub (integrable_open f.isOpen)) (k.integrable.sub (integrable_open f'.isOpen))]
end IsTheta

variable (C) in
def Matched (θ θ' : Z → ℝ) : Prop := IsTheta C θ ∧ IsTheta C θ' ∧ mass θ' = mass θ ∧ comass θ' = comass θ

theorem degrees_add (a : Integrable θ (both Z)) (b : Integrable θ' (both Z)) : mass (θ + θ') = mass θ + mass θ' ∧ comass (θ + θ') = comass θ + comass θ' :=
  ⟨integral_add (integrable_of_both a).1 (integrable_of_both b).1, by simpa [comass, mul_add] using integral_add (integrable_of_both a).2.1 (integrable_of_both b).2.1⟩

variable [C.Subadditive] (C)

def balanced : Submodule ℝ (Z → ℝ) where
  carrier := {f | ∃ θ θ', Matched C θ θ' ∧ θ - θ' = f}
  zero_mem' := ⟨0, 0, ⟨.zero, .zero, rfl, rfl⟩, by simp⟩
  add_mem' := by
    rintro _ _ ⟨_, _, ⟨a, a', m, n⟩, rfl⟩ ⟨_, _, ⟨b, b', m', n'⟩, rfl⟩
    refine ⟨_, _, ⟨a.add b, a'.add b', ?_⟩, add_sub_add_comm ..⟩
    simp only [degrees_add a.integrable b.integrable, degrees_add a'.integrable b'.integrable, m, n, m', n', and_self]
  smul_mem' t := by
    rintro _ ⟨_, _, ⟨a, a', m, n⟩, rfl⟩
    obtain p | p := le_total 0 t
    · exact ⟨_, _, ⟨a.smul p, a'.smul p, by simp [m, n]⟩, (smul_sub ..).symm⟩
    · exact ⟨_, _, ⟨a'.smul (neg_nonneg.2 p), a.smul (neg_nonneg.2 p), by simp only [mass_smul, comass_smul, m, n, and_self]⟩, by module⟩

theorem exists_dense_matched : ∃ a b : ℕ → Z → ℝ, (∀ j, Matched C (a j) (b j)) ∧
    ∀ {θ θ'}, Matched C θ θ' → ∀ ε > 0, ∃ j, size (θ - a j) ≤ ε ∧ size (θ' - b j) ≤ ε := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let f (p : {p : (Z → ℝ) × (Z → ℝ) // Matched C p.1 p.2}) := (p.2.1.integrable.toL1 _, p.2.2.1.integrable.toL1 _)
  have : Nonempty (Set.range f) := ⟨⟨_, ⟨(0, 0), .zero, .zero, rfl, rfl⟩, rfl⟩⟩
  obtain ⟨u, d⟩ := TopologicalSpace.exists_dense_seq (Set.range f)
  choose p e using fun j => (u j).2
  refine ⟨fun j => (p j).1.1, fun j => (p j).1.2, fun j => (p j).2, fun {θ θ'} m ε q => (d.exists_dist_lt ⟨_, ⟨(θ, θ'), m⟩, rfl⟩ q).imp fun j l => ?_⟩
  have s {f g : Z → ℝ} (a : Integrable f (both Z)) (b : Integrable g (both Z)) : dist (a.toL1 f) (b.toL1 g) = size (f - g) := by
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl
  simpa only [← e, f, Prod.dist_eq, s, max_le_iff] using (show dist (f ⟨(θ, θ'), m⟩) (u j).1 < ε from l).le
end FormsAsCovers.Powers.Bands
