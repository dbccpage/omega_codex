import Gln.GaussianModel.AllRanks.Limit.Chains
import Gln.GaussianModel.AllRanks.Limit.IntersectionPositivity

namespace Grand.Limit

open Filter Topology

variable {n : ℕ} {P : Type} {ι T V : Type*} [NormedAddCommGroup V] {R : ι → ℝ}

def IsSymmetry [Divisors P] (f : P → P) : Prop := ∀ ⦃u : P → ℝ⦄, IsConvex u → IsConvex fun p => u (f p)

namespace IsSymmetry
variable [Divisors P] {f : P → P} {u H : P → ℝ}

theorem exists_le (h : IsSymmetry f) : ∃ C > 0, ∀ p, majorant (f p) ≤ C * majorant p :=
  let ⟨C, hC⟩ := (h isConvex_majorant).exists_size; ⟨max C 1, by positivity, (hC.mono (le_max_left ..)).le⟩

theorem dominates (h : IsSymmetry f) (d : Dominates H u) : Dominates (fun p => H (f p)) fun p => u (f p) := ⟨h d.1, h d.2⟩

theorem _root_.Grand.Limit.SizeLE.comp {u : P → V} {M C : ℝ} (s : SizeLE u M) (hC : ∀ p, majorant (f p) ≤ C * majorant p) :
    SizeLE (fun p => u (f p)) (C * M) := fun p => (s _).trans ((mul_le_mul_of_nonneg_left (hC p) s.nonneg).trans_eq (by ring))

theorem tameLE (h : IsSymmetry f) : ∃ C > 0, ∀ {k M} {u : P → ℝ}, TameLE k u M → TameLE k (fun p => u (f p)) (C * M) :=
  let ⟨C, pos, hC⟩ := h.exists_le
  ⟨C, pos, fun t J hJ => let ⟨_, ⟨a, _, b, d⟩, e⟩ := t J hJ
    ⟨_, DominatedSizeLE.mono ⟨a.comp hC, _, b.comp hC, h.dominates d⟩ (mul_assoc ..).ge, (e.comp hC).mono (mul_div_assoc ..).ge⟩⟩

theorem tame [Module ℝ V] {u : P → V} (h : IsSymmetry f) (t : Tame u) : Tame fun p => u (f p) := fun l k =>
  let ⟨_, _, a⟩ := h.tameLE; let ⟨_, b⟩ := t l k; ⟨_, a b⟩

theorem boundedTame [Module ℝ V] {u : ι → P → V} (h : IsSymmetry f) (t : BoundedTame R u) : BoundedTame R fun i p => u i (f p) := fun l k =>
  let ⟨C, _, a⟩ := h.tameLE; let ⟨_, b, c⟩ := t l k; ⟨_, (Bounded.const C).mul b, fun i => a (c i)⟩

theorem boundedSize {u : ι → P → V} (h : IsSymmetry f) (t : BoundedSize R u) : BoundedSize R fun i p => u i (f p) :=
  let ⟨C, _, a⟩ := h.exists_le; let ⟨_, b, c⟩ := t; ⟨_, (Bounded.const C).mul b, fun i => (c i).comp a⟩

theorem negligibleSize {u : ι → P → V} (h : IsSymmetry f) (t : NegligibleSize R u) : NegligibleSize R fun i p => u i (f p) :=
  let ⟨C, _, a⟩ := h.exists_le; let ⟨_, b, c⟩ := t; ⟨_, (Bounded.const C).mul_negligible b, fun i => (c i).comp a⟩

theorem negligibleOn {u : ι → P → V} {S : ι → Set P} (h : IsSymmetry f) (t : NegligibleOn R S u) :
    NegligibleOn R (fun i => f ⁻¹' S i) fun i p => u i (f p) :=
  let ⟨C, _, a⟩ := h.exists_le; let ⟨_, b, pos, c⟩ := t.exists_pos
  ⟨_, b.mul_bounded (.const C), fun i p hp => (c i _ hp).trans ((mul_le_mul_of_nonneg_left (a p) (pos i).le).trans (mul_assoc ..).ge)⟩

end IsSymmetry

section Places
variable [Places n P]

theorem G_mem_units (φ : Test (Fin n) ℝ) : (fun p : P => (chain p).G φ) ∈ units P := mem_units.2 ⟨φ, rfl⟩
theorem sizeLE_G (φ : Test (Fin n) ℝ) : SizeLE (fun p : P => (chain p).G φ) (φ.gauge (order P)) := abs_G_le φ
theorem isConvex_G (φ : Test (Fin n) ℝ) : IsConvex fun p : P => (chain p).G φ := .of_unit (G_mem_units φ)
theorem tame_G (φ : Test (Fin n) ℝ) : Tame fun p : P => (chain p).G φ := (isConvex_G φ).tame

theorem boundedTame_G {φ : ι → Test (Fin n) ℝ} (h : Bounded R fun i => (φ i).gauge (order P)) : BoundedTame R fun i (p : P) => (chain p).G (φ i) :=
  .of_convex (fun _ => isConvex_G _) ⟨_, h, fun _ => sizeLE_G _⟩

theorem sizeContinuousOn_G [TopologicalSpace T] {φ : T → Test (Fin n) ℝ} {K : Set T}
    (h : ∀ t ∈ K, Tendsto (fun t' => (φ t' - φ t).gauge (order P)) (𝓝[K] t) (𝓝 0)) : SizeContinuousOn (fun t (p : P) => (chain p).G (φ t)) K :=
  fun t ht _ hε => ((h t ht).eventually_le_const hε).mono fun _ e => ((sizeLE_G _).mono e).congr fun _ => map_sub ..

theorem IsFiniteMax.convex {H : P → ℝ} (h : IsFiniteMax H) : IsConvex H := let ⟨_, hs, e⟩ := h; e ▸ IsConvex.sup' hs fun φ _ => isConvex_G φ.val

theorem anomaly_mem_units (k : ℚ) : (fun p : P => (chain p).anomaly k) ∈ units P := G_mem_units _

theorem mirror_G_mem_units (φ : Test (Fin n) ℝ) : (fun p : P => (chain p).mirror.G φ) ∈ units P := by
  simpa only [Chain.mirror_G] using G_mem_units (P := P) (Test.mirror φ)

variable (P) in
def Mirrored : Type := P

noncomputable instance Mirrored.places : Places n (Mirrored P) where
  toDivisors := (inferInstance : Divisors P)
  chain p := (chain (P := P) p).mirror
  chain_injective := (Function.Involutive.injective Chain.mirror_mirror).comp (chain_injective P)
  mem_units := ⟨fun h => let ⟨φ, e⟩ := (mem_units (P := P)).1 h; ⟨Test.mirror φ, e.trans (funext fun _ => by rw [← Chain.mirror_G, Chain.mirror_mirror])⟩,
    fun ⟨φ, e⟩ => e ▸ mirror_G_mem_units (P := P) φ⟩
  order := order P
  abs_G_le := abs_mirror_G_le (P := P)
  abs_mirror_G_le := abs_G_le (P := P)

def mirrored (p : P) : Mirrored P := p

@[simp] theorem chain_mirrored (p : P) : chain (mirrored p) = (chain p).mirror := rfl

@[simp] theorem majorant_mirrored (p : P) : majorant (mirrored p) = majorant p := rfl

theorem isConvex_z : IsConvex (z : P → ℝ) := ((IsConvex.of_unit (neg_mem (anomaly_mem_units 2))).max .zero).div_const (Real.log_nonneg one_le_two)
theorem isConvex_z' : IsConvex (z' : P → ℝ) := isConvex_z (P := Mirrored P)
theorem isConvex_fibreWeight (d : ℕ) : IsConvex fun p : P => (chain p).zp d := (IsConvex.of_unit (anomaly_mem_units d)).max .zero
theorem isConvex_zp' (d : ℕ) : IsConvex fun p : P => (chain p).mirror.zp d := isConvex_fibreWeight (P := Mirrored P) d
theorem tame_z : Tame (z : P → ℝ) := isConvex_z.tame
theorem tame_z' : Tame (z' : P → ℝ) := isConvex_z'.tame

theorem boundedTame_z : BoundedTame R fun _ (p : P) => z p := tame_z.bounded
theorem boundedTame_z' : BoundedTame R fun _ (p : P) => z' p := tame_z'.bounded

macro_rules | `(tactic| bounded) => `(tactic| first | bounded_by boundedTame_z | bounded_by boundedTame_z')

end Places

end Grand.Limit
