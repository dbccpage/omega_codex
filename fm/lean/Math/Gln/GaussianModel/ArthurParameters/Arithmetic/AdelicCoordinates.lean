import Gln.GaussianModel.ArthurParameters.Arithmetic.Adeles
import Gln.GaussianModel.Ramanujan.Labels.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Arithmetic
open NumberField GaussianFoundations.Ideles RamanujanBound Matrix
open scoped MatrixGroups
variable {n : Type} [Fintype n] [DecidableEq n] {E : Type} [Field E] [NumberField E] {Γ : Type} [Group Γ]

theorem exists_subalgebra [Group.FG Γ] {R : Type} [CommRing R] [Algebra ℚ R] (e : E →+* R) (σ : Γ →* SL[n, R])
    (int : ∀ γ i j, IsIntegral ℚ (σ γ i j)) : ∃ S : Subalgebra ℚ R, S.toSubmodule.FG ∧ (∀ a, e a ∈ S) ∧ ∀ γ i j, σ γ i j ∈ S := by
  obtain ⟨s, gen, fin⟩ := Monoid.fg_iff.1 (inferInstance : Monoid.FG Γ)
  have := fin.to_subtype
  refine ⟨e.toRatAlgHom.range ⊔ Algebra.adjoin ℚ (.range fun x : s × n × n => σ x.1 x.2.1 x.2.2), ?_,
    fun a => Algebra.mem_sup_left ⟨a, rfl⟩, fun γ => ?_⟩
  · rw [← Subalgebra.mul_toSubmodule]
    exact (Submodule.fg_range e.toRatAlgHom.toLinearMap).mul (fg_adjoin_of_finite (Set.finite_range _) (Set.forall_mem_range.2 fun _ => int ..))
  induction γ using Submonoid.dense_induction s gen with
  | mem γ m => exact fun i j => Algebra.mem_sup_right (Algebra.subset_adjoin ⟨(⟨γ, m⟩, i, j), rfl⟩)
  | one => intro i j; by_cases h : i = j <;> simp [h]
  | mul γ δ p q => intro i j; simpa [mul_apply] using sum_mem fun k _ => mul_mem (p i k) (q k j)

theorem exists_linear [Group.FG Γ] {R : Type} [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R] (e : E →+* R)
    (σ : Γ →* SL[n, R]) (int : ∀ γ i j, IsIntegral ℚ (σ γ i j)) :
    ∃ (m : ℕ) (ρ : SL[n, E] × Γ →* Matrix (Fin m) (Fin m) ℚ) (u : SL[n, R] → Fin m → R), Continuous u ∧ Function.Injective u ∧
      ∀ a g i, u (a.1.map e * (g * (σ a.2)⁻¹)) i = ∑ j, e (ρ a i j) * u g j := by
  obtain ⟨S, fg, left, right⟩ := exists_subalgebra e σ int
  let W := S.matrix (n := n)
  have : Module.Finite ℚ S := .of_fg fg
  have : Module.Finite ℚ W := .of_injective (⟨⟨fun x i j => ⟨x.1 i j, x.2 i j⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : W →ₗ[ℚ] n → n → S)
    fun x y h => Subtype.ext (Matrix.ext fun i j => congr(($h i j).1))
  let b := Module.finBasis ℚ W
  let T (a : SL[n, E] × Γ) : W →ₗ[ℚ] W := .mulLeftRight ℚ (⟨σ a.2⁻¹, right _⟩, ⟨a.1.map e, fun _ _ => left _⟩)
  have hT (a x) : (T a x).1 = (σ a.2⁻¹).1 * x.1 * (a.1.map e).1 := rfl
  have expand (x : W) (g) : (x.1 * g).trace = ∑ j, e (b.repr x j) * ((b j).1 * g).trace := by
    conv_lhs => rw [← b.sum_repr x]
    have (r : ℚ) (y) : e r * y = r • y := by rw [Algebra.smul_def, ← e.map_rat_algebraMap, eq_ratCast]
    simp [-Module.Basis.sum_repr, Finset.sum_mul, this]
  refine ⟨_, ⟨⟨fun a => (LinearMap.toMatrix b b (T a))ᵀ, ?_⟩, fun a a' => ?_⟩, fun g i => ((b i).1 * g.1).trace,
    continuous_pi fun i => (continuous_const.matrix_mul continuous_subtype_val).matrix_trace,
    fun g h p => Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_, fun a g i => ?_⟩
  · simp [show T 1 = 1 from LinearMap.ext fun x => Subtype.ext (by simp [hT])]
  · dsimp only
    rw [show T (a * a') = T a' * T a from LinearMap.ext fun x => Subtype.ext (by simp [hT, mul_assoc])]
    simp [LinearMap.toMatrix_mul]
  · have := expand ⟨single j i 1, fun _ _ => by rw [single_apply]; split_ifs <;> simp⟩
    simpa [trace_single_mul] using (this g).trans ((Finset.sum_congr rfl fun j _ => congrArg _ (congrFun p j)).trans (this h).symm)
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, transpose_apply, LinearMap.toMatrix_apply, ← expand, hT, map_inv, mul_assoc]
    rw [trace_mul_comm (σ a.2)⁻¹.1]
    simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]

variable {Ω G : Type} [MulAction Γ Ω] [MeasurableSpace Ω] [Group G] {m : ℕ} {a : Γ → Ω → G} {ρ : G →* Matrix (Fin m) (Fin m) ℚ} {u : Ω → Fin m → Adele E}

theorem exists_coords (c : Measurable u) (h : ∀ γ ω i, u (γ • ω) i = ∑ j, algebraMap E _ (ρ (a γ ω) i j) * u ω j)
    {T F : Type} [Finite T] [NormedField F] [CharZero F] (l : T → Adele E →+ F) (c' : ∀ t, Continuous (l t)) :
    ∃ c : Coords a F, (∀ ω ω', c.u ω = c.u ω' → ∀ i t, l t (u ω i) = l t (u ω' i)) ∧ ∀ g i j, c.ρ g i j = 0 ∨ ∃ i' j', c.ρ g i j = ρ g i' j' := by
  classical
  have := Fintype.ofFinite T
  let := ((algebraMap E (Adele E)).comp (Rat.castHom E)).toAlgebra
  have (t) (r : ℚ) (x) : l t (algebraMap E _ r * x) = r * l t x := (map_rat_smul (l t) r x).trans (Rat.smul_def ..)
  borelize F
  refine ⟨⟨Fin m × T, (blockDiagonalRingHom _ T ℚ).toMonoidHom.comp (MonoidHom.pi fun _ => ρ), fun ω x => l x.2 (u ω x.1),
    fun x => (c' _).measurable.comp c.eval, fun γ ω x => ?_⟩, fun ω ω' e i t => congrFun e (i, t), fun g i j => ?_⟩
  · simp [h, this, blockDiagonal_apply, Fintype.sum_prod_type, apply_ite (Rat.cast (K := F))]
  · by_cases e : i.2 = j.2
    exacts [.inr ⟨i.1, j.1, by simp [blockDiagonal_apply, e]⟩, .inl (by simp [blockDiagonal_apply, e])]

theorem isAdelic_of_adeles [StandardBorelSpace Ω] [MeasurableConstSMul Γ Ω] [Countable G] (meas : ∀ γ g, MeasurableSet {ω | a γ ω = g})
    (cocycle : ∀ γ δ ω, a (γ * δ) ω = a γ (δ • ω) * a δ ω) (c : Measurable u) (inj : Function.Injective u)
    (h : ∀ γ ω i, u (γ • ω) i = ∑ j, algebraMap E _ (ρ (a γ ω) i j) * u ω j) : IsAdelic Γ Ω := by
  classical
  let l := (Module.finBasis ℝ (mixedEmbedding.mixedSpace E)).equivFunL
  obtain ⟨real, sep, -⟩ := exists_coords c h (fun t => .mk' (fun x => l (arch x) t) (by simp))
    fun t => (continuous_apply t).comp (l.continuous.comp continuous_arch)
  have (p : ℕ) [Fact p.Prime] : ∃ c : Coords a ℚ_[p], (∀ ω ω', c.u ω = c.u ω' → ∀ i (v : Place E), (p : 𝓞 E) ∈ v.asIdeal →
      ev v (u ω i) = ev v (u ω' i)) ∧ ∀ g i j, c.ρ g i j = 0 ∨ ∃ i' j', c.ρ g i j = ρ g i' j' := by
    have : Finite {v : Place E // (p : 𝓞 E) ∈ v.asIdeal} :=
      (Ideal.finite_factors (I := .span {(p : 𝓞 E)}) (by simpa using NeZero.ne p)).subset fun v m => Ideal.dvd_span_singleton.2 m
    choose d l c' inj using fun v : {v : Place E // (p : 𝓞 E) ∈ v.asIdeal} => exists_coordinates v.2
    obtain ⟨c, sep, e⟩ := exists_coords c h (fun t : Σ v, Fin (d v) => .mk' (fun x => l t.1 (ev t.1.1 x) t.2) (by simp))
      fun t => (continuous_apply t.2).comp ((c' _).comp (continuous_ev _))
    exact ⟨c, fun ω ω' e i v m => inj ⟨v, m⟩ (funext fun t => sep ω ω' e i ⟨_, t⟩), e⟩
  choose adic k entries using this
  refine ⟨⟨G, a, meas, cocycle, real, adic, fun g => ?_⟩, fun ω ω' p q => inj <| funext fun i =>
    Adele.ext (l.injective (funext (sep ω ω' p i))) fun v => ?_⟩
  · obtain ⟨N, b⟩ := Finite.exists_le fun x : Fin m × Fin m => (ρ g x.1 x.2).den
    refine ⟨N + 1, fun p _ l i j => Padic.norm_rat_le_one (Nat.not_dvd_of_pos_of_lt (Rat.den_pos _) ?_)⟩
    obtain e | ⟨i, j, e⟩ := entries p g i j <;> rw [e]
    exacts [Nat.Prime.one_lt Fact.out, (b (i, j)).trans_lt l]
  · obtain ⟨p, prime, m⟩ := exists_below v
    have := Fact.mk prime
    exact k p ω ω' (q p) i v m

end ArthurParameters.Arithmetic
