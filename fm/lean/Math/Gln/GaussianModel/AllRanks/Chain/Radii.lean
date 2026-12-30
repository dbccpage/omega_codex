import Gln.GaussianModel.AllRanks.Chain.SmoothedBall

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Matrix Set

variable {n : ℕ}

variable (n) in
theorem exists_origin : ∃ ψ : Test (Fin n) ℝ, ψ.level = 1 ∧ HasCompactSupport ψ ∧ (∀ x, ψ (-x) = ψ x) ∧ ψ 0 = 1 ∧ (n ≠ 0 → ∫ x, ψ x = 0) ∧
    ∀ x y, ‖real x‖ = ‖real y‖ → (finite x ∈ lattice (Fin n) 1 ↔ finite y ∈ lattice (Fin n) 1) → ψ x = ψ y := by
  classical
  let g : ContDiffBump (0 : ℝ) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩
  let f (u : Euc (Fin n)) := g (‖u‖ ^ 2)
  have fs : HasCompactSupport f := .intro (isCompact_closedBall 0 1) fun u m => g.zero_of_le_dist <| by
    simpa [g] using (not_le.1 (mt mem_closedBall_zero_iff.2 m)).le
  have fd : ContDiff ℝ (⊤ : ℕ∞) f := g.contDiff.comp (contDiff_norm_sq ℝ)
  let F := fs.toSchwartzMap fd
  have k := fs.comp_smul (two_ne_zero (α := ℝ))
  let G := k.toSchwartzMap (fd.comp (contDiff_const_smul _))
  have c : HasCompactSupport ⇑(G + (2 ^ n - 1 : ℝ)⁻¹ • (G - F)) := k.add ((k.sub fs).mul_left (f := fun _ => (2 ^ n - 1 : ℝ)⁻¹))
  refine ⟨Test.cell (G + (2 ^ n - 1 : ℝ)⁻¹ • (G - F)) 0 1, Test.level_cell_one _, ?_, fun x => ?_, ?_, fun z => ?_, fun x y r l => by
    rw [Test.cell_apply _ _ one_ne_zero, Test.cell_apply _ _ one_ne_zero, sub_zero, sub_zero]; exact if_congr l (by simp [F, G, f, norm_smul, r]) rfl⟩
  · refine .intro ((split _).symm.isCompact_preimage.2 (c.prod (isCompact_lattice (q := 1)))) fun x m => ?_
    rw [Test.cell_apply _ _ one_ne_zero, ite_eq_right_iff, sub_zero]
    exact fun l => image_eq_zero_of_notMem_tsupport fun a => m ⟨a, l⟩
  · rw [Test.cell_apply _ _ one_ne_zero, Test.cell_apply _ _ one_ne_zero]; exact if_congr (by simp) (by simp [F, G, f]) rfl
  · simp [Test.cell_apply, F, G, f, g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)]
  have e : ∫ u, G u = (2 ^ n)⁻¹ * ∫ u, F u := by simpa [F, G] using Measure.integral_comp_smul volume f 2
  have p : (2 : ℝ) ^ n - 1 ≠ 0 := sub_ne_zero.2 (one_lt_pow₀ one_lt_two z).ne'
  rw [Test.integral_cell _ _ one_ne_zero]
  refine smul_eq_zero_of_right _ ((integral_add G.integrable ((G.integrable.sub F.integrable).const_mul (2 ^ n - 1 : ℝ)⁻¹)).trans ?_)
  rw [integral_const_mul, integral_sub' G.integrable F.integrable, e]; field_simp; ring

variable (n) in
def origin : Test (Fin n) ℝ := (exists_origin n).choose

@[simp] theorem level_origin : (origin n).level = 1 := (exists_origin n).choose_spec.1
theorem hasCompactSupport_origin : HasCompactSupport (origin n) := (exists_origin n).choose_spec.2.1
@[simp] theorem origin_neg (x) : origin n (-x) = origin n x := (exists_origin n).choose_spec.2.2.1 x
@[simp] theorem origin_zero : origin n 0 = 1 := (exists_origin n).choose_spec.2.2.2.1
theorem integral_origin (h : n ≠ 0) : ∫ x, origin n x = 0 := (exists_origin n).choose_spec.2.2.2.2.1 h
theorem origin_congr {x y : Fin n → 𝔸} (r : ‖real x‖ = ‖real y‖) (l : finite x ∈ lattice (Fin n) 1 ↔ finite y ∈ lattice (Fin n) 1) : origin n x = origin n y :=
  (exists_origin n).choose_spec.2.2.2.2.2 x y r l

@[simp] theorem mirror_mirror_origin : Test.mirror (Test.mirror (origin n)) = origin n := by ext x; simp [Test.mirror_mirror]

def shrink (k : ℚ) : Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℝ :=
  if h : k = 0 then .id else Test.dilate (Units.map (algebraMap ℚ 𝔸).toMonoidHom (Units.mk0 k h))⁻¹

theorem shrink_apply {k : ℚ} (h : k ≠ 0) (φ : Test (Fin n) ℝ) (x) : shrink k φ x = φ (k • x) := by
  rw [shrink, dite_eq_right h, Test.dilate_apply, inv_inv]; exact congrArg φ (algebraMap_smul 𝔸 k x)

def HasRealLine (H : AddSubgroup (Fin n → 𝔸)) : Prop := ∃ u : Euc (Fin n), u ≠ 0 ∧ ∀ a : ℝ, vec (a • u) 0 ∈ H

def IsLocal (p : ℕ) (y : Fin n → 𝔸f) : Prop := Tendsto (fun k : ℕ => p ^ k • y) atTop (𝓝 0)

def HasLineAt (p : ℕ) (H : AddSubgroup (Fin n → 𝔸)) : Prop := ∃ y : Fin n → 𝔸f, y ≠ 0 ∧ IsLocal p y ∧ ∀ a : 𝔸f, vec 0 (a • y) ∈ H

def HasLine (H : AddSubgroup (Fin n → 𝔸)) : Prop := HasRealLine H ∨ ∀ p : ℕ, p.Prime → HasLineAt p H

variable (n) in
structure Radii where
  green : ℝ → ℝ → Measure (Fin n → 𝔸)
  add {s s' s''} : s ≤ s' → s' ≤ s'' → green s s' + green s' s'' = green s s''
  eq_zero {s s'} : s' ≤ s → green s s' = 0
  pos {s s' U} : s < s' → U ∈ 𝓝 0 → green s s' U ≠ 0
  integrable (φ : Test (Fin n) ℝ) (s s') : Integrable φ (green s s')
  continuous (φ : Test (Fin n) ℝ) (s) : Continuous fun s' => ∫ x, φ x ∂green s s'
  scale : ℚ → ℝ ≃o ℝ
  scale_mul {k l} : k ≠ 0 → l ≠ 0 → ∀ s, scale (k * l) s = scale k (scale l s)
  map_smul {k} : k ≠ 0 → ∀ s s', (green s s').map (k • ·) = green (scale k s) (scale k s')
  infinite {U} : U ∈ 𝓝 0 → ⨆ s, green s 0 U = ⊤

namespace Radii

variable (S : Radii n)

def stab (s : ℝ) : AddSubgroup (Fin n → 𝔸) where
  carrier := {u | ∀ a b, s ≤ a → (S.green a b).map (u + ·) = S.green a b}
  zero_mem' := by simp
  add_mem' {u v} h k a b l := by
    conv_rhs => rw [← h a b l, ← k a b l, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, add_assoc]
  neg_mem' {u} h a b l := by
    conv_lhs => rw [← h a b l, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]

def early (s : ℝ) : Measure (Fin n → 𝔸) := .sum fun k : ℕ => S.green (s - (k + 1)) (s - k)

def BeginsSharp : Prop := ∀ s, (∀ p : ℕ, p.Prime → HasLineAt p (S.stab s)) ∨
  (∀ a, ∀ᵐ x ∂S.green a s, x ∈ S.stab s) ∧ ∃ p : ℕ, p.Prime ∧ S.scale p s ≤ s ∧ ∀ d : ℕ, ¬p ∣ d → S.scale d s = s

def BeginsBlurred : Prop := ∃ (j : ℕ) (b : BlurredBall n j) (z : ℝ) (ρ : ℝ → ℝ), 0 < z ∧ b.q' ≠ 0 ∧ StrictMono ρ ∧ IsLowerSet (range ρ) ∧
  (∀ t t', t ≤ t' → ∀ φ : Test (Fin n) ℝ, ∫ x, φ x ∂S.green (ρ t) (ρ t') = ∫ r in t..t', ∫ x, φ x ∂(b.flow (r / z)).measure) ∧
  ∀ s ∉ range ρ, ∀ t t', ∀ᵐ x ∂S.green (ρ t) (ρ t'), x ∈ S.stab s

def Tempered : Prop := ∀ N ≠ 0, ∃ k C, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → φ 0 = 0 → ∀ s, ∫ x, |φ x| ∂S.green s 0 ≤ C * φ.seminorm k

end Radii

variable (n) in
structure Side extends Radii n where
  tempered : toRadii.Tempered
  kind : toRadii.BeginsSharp ∨ toRadii.BeginsBlurred

end Chain

structure Chain (n : ℕ) where
  fwd : Chain.Side n
  bwd : Chain.Side n
  dim_ne_zero : n ≠ 0
  dual (φ : Test (Fin n) ℝ) (s s') : ∫ x, Test.mirror φ x ∂fwd.green s s' = ∫ x, φ x ∂bwd.green (-s') (-s)
  dual' (φ : Test (Fin n) ℝ) (s s') : ∫ x, Test.mirror φ x ∂bwd.green s s' = ∫ x, φ x ∂fwd.green (-s') (-s)

end Grand
