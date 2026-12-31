import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateImage
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform.MomentFunctionals

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Rows
open Filter Topology PowerSeries Laplace Descent
open AnabelianReciprocityLaw.DeRham (act_one)
open scoped PowerSeries.WithPiTopology Nat

variable {p : ℕ} [Fact p.Prime]

section Series
variable (D : GaussPointField p)

theorem coeff_series (g : D.G) (n : ℕ) (f : D.K⟦X⟧) :
    coeff n (D.series g f) = cyclotomicValue (D.res g) ^ n • g • coeff n f := by
  simp [GaussPointField.series, Algebra.smul_def]

theorem series_expSeries (g : D.G) (a : D.K) :
    D.series g (expSeries a) = expSeries (cyclotomicValue (D.res g) • g • a) := by
  simp [GaussPointField.series, map_expSeries_eq_expSeries_apply, rescale_expSeries_eq_expSeries_mul, Algebra.smul_def]

theorem smul_coeff_expSeries (g : D.G) (n : ℕ) (a : D.K) : g • coeff n (expSeries a) = coeff n (expSeries (g • a)) :=
  congrArg (coeff n) (map_expSeries_eq_expSeries_apply (MulSemiringAction.toRingHom _ _ g) a)

def HasSeriesImage (c : D.G → D.K⟦X⟧) (w : D.K⟦X⟧) : Prop := ∀ n, D.HasImage (fun g => coeff n (c g)) (coeff n w)

variable {D} {c : D.G → D.K⟦X⟧} {f w : D.K⟦X⟧}

theorem hasSeriesImage_iff : HasSeriesImage D c w ↔ ∀ n, D.HasImage (fun g => moment n (c g)) (moment n w) :=
  forall_congr' fun n => ⟨fun h => h.mul_left (natCast_mem _ _), fun h => by
    simpa only [coeff_eq_moment] using h.mul_left (inv_mem (natCast_mem _ n !))⟩

theorem HasSeriesImage.mul_left (h : HasSeriesImage D c w) (hf : ∀ n, coeff n f ∈ D.algebraic) :
    HasSeriesImage D (fun g => f * c g) (f * w) := fun n => by
  simp only [coeff_mul]
  exact .sum fun k _ => (h k.2).mul_left (hf k.1)

theorem HasSeriesImage.conj (h : HasSeriesImage D c w) (g : D.G) :
    HasSeriesImage D (fun h => D.series g (c (g⁻¹ * h * g))) ((cyclotomicValue (D.res g))⁻¹ • D.series g w) := fun n => by
  simp only [coeff_smul, coeff_series]
  rw [smul_comm]
  exact ((h n).conj g).smul _

end Series

variable {P : Type} [Group P] [TopologicalSpace P] {Y : Curve p (PadicAlgCl p) P} {r : ℕ} (L : Leaf Y r) (i : Fin r)
  {ψ : Character p P}

theorem ω_mul (x y : P) : L.ω (x * y) = L.ω x + L.ω y := by
  simp only [Leaf.ω, L.weight₀.1.2 x trivial y trivial, L.weight₁.1.2 x trivial y trivial, map_add]
  ring

theorem continuous_ω : Continuous L.ω :=
  ((continuous_algebraMap _ _).comp (continuousOn_univ.1 L.weight₁.1.1)).sub
    (continuous_const.mul ((continuous_algebraMap _ _).comp (continuousOn_univ.1 L.weight₀.1.1)))

theorem smul_ω {g : L.G} (hg : L.res g = 1) (y : P) : g • L.ω y = L.ω y := by
  simp only [Leaf.ω, smul_sub, smul_mul', L.smul_algebraMap_eq_self hg, L.smul_t]

theorem eventually_smul_ω : ∀ᶠ g in 𝓝 1, ∀ y, cyclotomicValue (L.res g) • g • L.ω y = L.ω (localAut Y (L.res g) y) := by
  have res : Tendsto L.res (𝓝 1) (𝓝 1) := L.map_nhds.le
  filter_upwards [res.eventually L.weight₀.2, res.eventually L.weight₁.2] with g h₀ h₁ y
  rw [← eq_inv_smul_iff₀ (by simp [cyclotomicValue]), Algebra.smul_def]
  simp only [Leaf.ω, smul_sub, smul_mul', L.smul_algebraMap, L.smul_t, h₀ y trivial, h₁ y trivial, map_mul]
  ring

theorem map_eq_self {g : L.G} (hg : L.res g = 1) {f : L.K⟦X⟧} (hf : f ∈ L.rational ψ) :
    PowerSeries.map (MulSemiringAction.toRingHom _ _ g) f = f := by
  have cont : Continuous (PowerSeries.map (MulSemiringAction.toRingHom _ L.K g)) :=
    continuous_pi fun n => (L.continuous_const_smul g).comp (continuous_apply n)
  refine Subring.topologicalClosure_minimal
    (t := (PowerSeries.map (MulSemiringAction.toRingHom _ L.K g)).eqLocus (.id _)) _
    (Subring.closure_le.2 (Set.range_subset_iff.2 fun y => ?_)) (isClosed_eq cont continuous_id) hf
  change PowerSeries.map _ _ = L.character ψ y
  rw [Leaf.character, map_mul, map_C, map_expSeries_eq_expSeries_apply]
  exact congrArg₂ (C · * expSeries ·) (L.smul_algebraMap_eq_self hg _) (smul_ω L hg y)

theorem character_mem (y : P) : L.character ψ y ∈ L.rational ψ :=
  Subring.le_topologicalClosure _ (Subring.subset_closure ⟨y, rfl⟩)

theorem character_eq {y : P} (hy : ψ y = 1) : L.character ψ y = expSeries (L.ω y) := by simp [Leaf.character, hy]

theorem localAut_one : localAut Y 1 = 1 := Y.aut_one

theorem tendsto_κ : Tendsto (L.κ i) (𝓝 1) (𝓝 1) := by
  obtain ⟨U, h⟩ := L.cocycle
  have one := (h i).2 1 U.one_mem 1 U.one_mem
  rw [map_one, localAut_one, mul_one, left_eq_mul, MulAut.one_apply] at one
  exact one ▸ ((h i).1.continuousAt U.mem_nhds_one).tendsto

theorem eventually_apply_κ (hψ : IsOpen (ψ.ker : Set P)) : ∀ᶠ g in 𝓝 1, ψ (L.κ i g) = 1 :=
  (tendsto_κ L i).eventually_mem (hψ.mem_nhds ψ.ker.one_mem)

theorem eventually_κ_conj : ∀ᶠ g in 𝓝 1, ∀ᶠ h in L.geometric,
    L.κ i g * localAut Y (L.res g) (L.κ i (g⁻¹ * h * g)) = L.κ i h * L.κ i g := by
  obtain ⟨U, mul⟩ := L.cocycle
  filter_upwards [U.mem_nhds_one] with g (hg : g ∈ U)
  filter_upwards [L.eventually_mem_level U] with h hh
  rw [← (mul i).2 g hg _ (mul_mem (mul_mem (inv_mem hg) hh.1) hg), show g * (g⁻¹ * h * g) = h * g by group,
    (mul i).2 h hh.1 g hg, show L.res h = 1 from hh.2, localAut_one, MulAut.one_apply]

def IsPrimitive (a : L.K) : Prop := ∀ᶠ g in L.geometric, g • a = a + L.ω (L.κ i g)

theorem exists_isPrimitive {ε : ℝ} (hε : 0 < ε) : ∃ a, IsPrimitive L i a ∧ ‖a‖ ≤ ε := by
  obtain ⟨a, ha⟩ := (L.image₁ i).sub ((L.image₀ i).mul_left L.t_mem_algebraic)
  obtain ⟨b, hb, near⟩ := L.exists_algebraic a hε
  refine ⟨a - b, ?_, near⟩
  filter_upwards [ha, L.mem_algebraic.1 hb] with g ha hb
  simp only [sub_self, smul_zero] at ha
  rw [smul_sub, hb, Leaf.ω]
  linear_combination ha.2

def HasHodgeTateEvaluation (c : P → L.K⟦X⟧) (ρ : L.K⟦X⟧) : Prop :=
  ∃ a, IsPrimitive L i a ∧ HasSeriesImage L.toGaussPointField (fun g => expSeries a * c (L.κ i g)) (expSeries a * ρ)

theorem hasHodgeTateEvaluation_coboundary (hψ : IsOpen (ψ.ker : Set P)) : HasHodgeTateEvaluation L i (fun y => L.character ψ y - 1) 0 := by
  obtain ⟨a, ha, -⟩ := exists_isPrimitive L i one_pos
  refine ⟨a, ha, fun n => ?_⟩
  rw [mul_zero, map_zero]
  refine (L.hasImage_coboundary (coeff n (expSeries a))).congr ?_
  filter_upwards [ha, (eventually_apply_κ L i hψ).filter_mono L.geometric_le_nhds] with g ha one
  rw [smul_coeff_expSeries, ha, character_eq L one, mul_sub_one, map_sub, expSeries_add_eq_mul]

variable {L i} {c c' : P → L.K⟦X⟧} {f ρ ρ' : L.K⟦X⟧} {a : L.K}

namespace HasHodgeTateEvaluation

theorem image (h : HasHodgeTateEvaluation L i c ρ) (ha : IsPrimitive L i a) :
    HasSeriesImage L.toGaussPointField (fun g => expSeries a * c (L.κ i g)) (expSeries a * ρ) := by
  obtain ⟨b, hb, h⟩ := h
  have := h.mul_left (f := expSeries (a - b)) fun n => L.mem_algebraic.2 <| by
    filter_upwards [ha, hb] with g ha hb
    rw [smul_coeff_expSeries, smul_sub, ha, hb, add_sub_add_right_eq_sub]
  simpa only [← mul_assoc, ← expSeries_add_eq_mul, sub_add_cancel] using this

theorem unique (h : HasHodgeTateEvaluation L i c ρ) (h' : HasHodgeTateEvaluation L i c ρ') : ρ = ρ' := h.elim fun a h =>
  mul_left_cancel₀ (expSeries_ne_zero_series a) (PowerSeries.ext fun n => (h.2 n).unique (h'.image h.1 n))

theorem add (h : HasHodgeTateEvaluation L i c ρ) (h' : HasHodgeTateEvaluation L i c' ρ') : HasHodgeTateEvaluation L i (c + c') (ρ + ρ') := h.imp fun a h =>
  ⟨h.1, fun n => by simpa only [Pi.add_apply, mul_add, map_add] using (h.2 n).add (h'.image h.1 n)⟩

theorem mul_left (h : HasHodgeTateEvaluation L i c ρ) (hf : f ∈ L.rational ψ) : HasHodgeTateEvaluation L i (fun y => f * c y) (f * ρ) :=
  h.imp fun a h => ⟨h.1, by
    simpa only [mul_left_comm f] using h.2.mul_left (f := f) fun n =>
      L.mem_algebraic.2 (L.eventually_res_eq_one.mono fun g hg => congrArg (coeff n) (map_eq_self L hg hf))⟩

theorem conj (h : HasHodgeTateEvaluation L i c ρ) (hψ : IsOpen (ψ.ker : Set P)) : ∀ᶠ g in 𝓝 1, L.IsRationalCocycle ψ (L.conj g c) →
    HasHodgeTateEvaluation L i (L.conj g c) ((cyclotomicValue (L.res g))⁻¹ • (expSeries (L.ω (L.κ i g)) * L.series g ρ)) := by
  obtain ⟨a, ha, h⟩ := h
  filter_upwards [eventually_smul_ω L, eventually_κ_conj L i, eventually_apply_κ L i hψ] with g hω hκ one hc
  have moved : HasHodgeTateEvaluation L i (fun y => L.conj g c ((L.κ i g)⁻¹ * (y * L.κ i g)))
      ((cyclotomicValue (L.res g))⁻¹ • L.series g ρ) := by
    refine ⟨cyclotomicValue (L.res g) • g • a, ?_, fun n => ?_⟩
    · filter_upwards [hκ, (L.tendsto_conj g).eventually ha, L.eventually_res_eq_one] with k hκ ha hk
      rw [mul_smul, mul_smul, inv_smul_eq_iff] at ha
      replace hκ := congrArg L.ω hκ
      rw [ω_mul, ω_mul] at hκ
      rw [L.smul_smul_eq, hk, act_one, ha, smul_add, smul_add, hω]
      linear_combination hκ
    · rw [← series_expSeries, mul_smul_comm, ← map_mul]
      refine (h.conj g n).congr (hκ.mono fun k hκ => ?_)
      simp only [← hκ, inv_mul_cancel_left, Leaf.conj, MulAut.inv_apply_self, map_mul (L.series g)]
  convert (moved.mul_left (character_mem (ψ := ψ) L (L.κ i g))).add
    ((hasHodgeTateEvaluation_coboundary L i hψ).mul_left (neg_mem (hc.mem (L.κ i g)))) using 1
  · funext y
    have := hc.map_mul (L.κ i g) ((L.κ i g)⁻¹ * (y * L.κ i g))
    rw [mul_inv_cancel_left, hc.map_mul y] at this
    rw [Pi.add_apply]
    linear_combination this
  · rw [mul_zero, add_zero, mul_smul_comm, character_eq L one]

end HasHodgeTateEvaluation
end MainClauses.AnabelianReciprocity.ProP.Two.Rows
