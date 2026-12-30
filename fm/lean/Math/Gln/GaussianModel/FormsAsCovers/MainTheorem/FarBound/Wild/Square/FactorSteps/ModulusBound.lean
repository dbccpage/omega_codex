import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.HodgeConcave

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open RamanujanBound RamanujanBound.Axes Transport Filter Topology Set
open Long (HasModulus₂ Caps IsUnder)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open Fibres.Polytope.Broad (Root root_nonneg)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {t : Test H} {D : Set (P → ℝ)} {h g v : Deg H} {u : P → ℝ} {r : Root} {k a M m : ℝ}

variable (X t D h u k a r) in
def Bound : Prop := ∀ v, IsUnder X h v → u ≤ k • v.1 → Caps X t D h v (k * r.f ·) a

variable (X t D h u k a r) in
def BoundOn (Q : Deg H → ∀ ⦃Y : X.Over⦄, Y.Cx H → ℝ → Prop) : Prop := ∀ v, IsUnder X h v → u ≤ k • v.1 → Caps X t D h v (k * r.f ·) a (Q h)

def IsEven (R : P → ℝ) (δ : ℝ) (h : Deg H) ⦃Y : X.Over⦄ (E : Y.Cx H) (m : ℝ) : Prop := ∀ g : Deg H, g.1 = R → loss h g (Y.all.of g 1) E ≤ δ * m

abbrev root : Root := ⟨Real.sqrt, Real.sqrt_one, fun z l => Real.le_sqrt_of_sq_le (by nlinarith), fun _ => Real.sqrt_le_sqrt,
  fun z l => (Real.sqrt_mul' _ z).trans_le (mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by positivity)).2 (by nlinarith)) (Real.sqrt_nonneg _)),
  tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero)⟩

theorem thin_le_of_le (nef : h ∈ (Y.all.rich H).nef) (le : v.1 ≤ g.1) (dom : Dom (Y.all.rich H) ((1 : ℝ) • h) (g - v)) (E : Y.Cx H) :
    thin (injective Y H) h v E ≤ (1 + cost d 1) * thin (injective Y H) h g E :=
  have i : Y.all.of (g - v) 1 ∈ injective Y H := ⟨_, _, Y.all.one (sub_nonneg.2 le), isUnit_one, rfl⟩
  thin_mono nef dom (Tests.Filtration.of_mem ..) (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (by module) E

theorem modulus_bound_of_le_smul {E : Y.Cx H} (f : HasModulus₂ h g (k * r.f ·) m E) (top : IsUnder X h g) (under : IsUnder X h v) (k1 : 1 ≤ k) (M1 : 1 ≤ M) (le : v.1 ≤ M • g.1) :
    HasModulus₂ h v ((1 + cost d 1) * k * M * r.f ·) m E := ⟨f.1, f.2, fun θ ⟨z, l⟩ => by
  have := cost_twist_constant_pos d 1; have := f.pos; have M0 := one_pos.trans_le M1
  obtain large | small := le_total 1 (M * θ)
  · grw [Long.thin_le_size top.top under ⟨z.le, l⟩, f.small, ← r.le z.le l, mul_assoc _ M, ← large, ← k1]; simp [mul_comm]
  have nef : h ∈ (Y.all.rich H).nef := (top.top (Y := Y)).nef
  have part {v} (u : IsUnder X h v) {x : ℝ} (z : 0 ≤ x) (l : x ≤ 1) : IsConvex (x • v).1 ∧ IsConvex (h - x • v).1 :=
    ⟨IsConvex.const_mul u.1.nef z, ((u.2.const_mul z).add (IsConvex.const_mul nef (sub_nonneg.2 l))).congr fun _ => by dsimp; ring⟩
  obtain ⟨⟨a, b⟩, c, e⟩ := And.intro (part under z.le l) (part top (by positivity) small)
  grw [thin_le_of_le (g := (M * θ) • g) nef ((smul_le_smul_of_nonneg_left le z.le).trans_eq (by push_cast; module))
    ⟨(b.add c).congr fun _ => by dsimp; ring, (a.add e).congr fun _ => by dsimp; ring⟩, f.thin _ ⟨by positivity, small⟩, r.mul z.le M1]
  linarith only⟩

variable (d r) in
theorem exists_bound (k1 : 1 ≤ k) (M1 : 1 ≤ M) : ∃ k' ≥ 1, ∀ ⦃X : Summit.Model P d⦄ ⦃t D u a⦄ ⦃h v : Deg H⦄, Caps X t D h v (k' * r.f ·) a → IsUnder X h v → v.1 ≤ M • u → Bound X t D h u r k a :=
  have one := one_le_mul_of_one_le_of_one_le M1 k1
  ⟨_, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (cost_twist_constant_pos d 1).le) k1) one,
    fun _ _ _ _ _ _ _ caps under le _ top l _ _ _ fine firm => caps fine
      (modulus_bound_of_le_smul firm top under k1 one (le.trans ((smul_le_smul_of_nonneg_left l (zero_le_one.trans M1)).trans (mul_smul ..).ge)))⟩

end FormsAsCovers.Summit.Far.WingBlurStep
