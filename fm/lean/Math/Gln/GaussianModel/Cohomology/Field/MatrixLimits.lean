import Gln.GaussianModel.Cohomology.Field.Saturated
import Gln.GaussianModel.Cohomology.Rank.Main
noncomputable section
namespace GaussianCohomology.Limit
open Filter Topology GaussianFoundations.Laurent
variable {R ι m n p q : Type} [OpField R] [Fintype m] [Fintype n] [Fintype p] [Fintype q] (U : Ultrafilter ι)

def mat (L : (ι → R) → R) (A : ι → Matrix m n R) : Matrix m n R := .of fun a b => L (A · a b)

omit [OpField R] [Fintype m] [Fintype n] in
@[simp] theorem mat_apply (L : (ι → R) → R) (A : ι → Matrix m n R) (a b) : mat L A a b = L (A · a b) := rfl

variable {U} in
theorem mat_ext {A B : ((ι → R) → R) → Matrix m n R} (h : ∀ a b, ∀ᶠ L in limits R U, A L a b = B L a b) : ∀ᶠ L in limits R U, A L = B L :=
  (eventually_all.2 fun a => eventually_all.2 (h a)).mono fun _ => Matrix.ext

variable (A A' : ι → Matrix m n R) (B : ι → Matrix n p R)

theorem mat_const (A : Matrix m n R) : ∀ᶠ L in limits R U, mat L (fun _ => A) = A := mat_ext fun _ _ => const ..
theorem mat_add : ∀ᶠ L in limits R U, (mat L fun i => A i + A' i) = mat L A + mat L A' := mat_ext fun _ _ => add ..
theorem mat_sub : ∀ᶠ L in limits R U, (mat L fun i => A i - A' i) = mat L A - mat L A' := mat_ext fun _ _ => sub ..
theorem mat_mul : ∀ᶠ L in limits R U, (mat L fun i => A i * B i) = mat L A * mat L B :=
  mat_ext fun _ _ => by simp only [mat_apply, Matrix.mul_apply]; exact eq_of_eventually (.of_forall fun _ => rfl)

variable {U A} in
theorem mrank_le {D : ι → Matrix p q R} (h : ∀ᶠ i in U, mrank (A i) ≤ mrank (D i)) : ∀ᶠ L in limits R U, mrank (mat L A) ≤ mrank (mat L D) := by
  choose! P Q e using fun i => exists_factor_of_mrank_le (A := A i) (D := D i)
  have : ∀ᶠ L in limits R U, (mat L fun i => P i * D i * Q i) = mat L A :=
    mat_ext fun a b => congr (tendsto_nhds_of_eventually_eq (h.mono fun i l => by simp [e i l]))
  filter_upwards [this, mat_mul U P D, mat_mul U (fun i => P i * D i) Q] with L a b c
  rw [← a, c, b]; exact (mrank_mul_le_left ..).trans (mrank_mul_le_right ..)

variable (R) in
theorem _root_.GaussianCohomology.Fields.exists_mrank {r : ℝ} (h : 0 ≤ r) : ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n) R), mrank D = r := by
  obtain ⟨n, l⟩ := exists_nat_gt r
  have pos := h.trans_lt l
  obtain ⟨e, -, h⟩ := GaussianFoundations.Laurent.exists_idempotent R (r := r / n) (by positivity) ((div_le_one pos).2 l.le)
  exact ⟨n, .diagonal fun _ => e, by simp [h, mul_div_cancel₀ _ pos.ne']⟩

theorem tendsto_mrank : ∀ᶠ L in limits R U, Tendsto (fun i => mrank (A i)) U (𝓝 (mrank (mat L A))) := by
  have (r : ℚ) : ∀ᶠ L in limits R U, 0 ≤ (r : ℝ) → ((∀ᶠ i in U, mrank (A i) ≤ r) → mrank (mat L A) ≤ r) ∧
      ((∀ᶠ i in U, r ≤ mrank (A i)) → r ≤ mrank (mat L A)) := by
    simp only [eventually_imp_distrib_left, eventually_and]
    intro h
    obtain ⟨_, D, e⟩ := Fields.exists_mrank R h
    rw [← e]; constructor <;> exact fun l => ((mrank_le l).and (mat_const U D)).mono fun L h => by simpa only [h.2] using h.1
  filter_upwards [eventually_countable_forall.2 this] with L h
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩ <;> obtain ⟨r, u, v⟩ := exists_rat_btwn l <;> by_contra n <;>
    simp only [← Ultrafilter.eventually_not, not_lt] at n
  · exact v.not_ge ((h r (n.exists.elim fun _ l => (mrank_nonneg _).trans (l.trans u.le))).1 (n.mono fun _ l => l.trans u.le))
  · exact u.not_ge ((h r ((mrank_nonneg _).trans u.le)).2 (n.mono fun _ => v.le.trans))

variable {k E : Type} [Field k] [Algebra k R]

section
variable [AddCommGroup E] [Module k E] [Module.Finite k E]

def linear (L : (ι → R) → R) (f : ι → E →ₗ[k] R) : E →ₗ[k] R := (Module.finBasis k E).constr k fun a => L (f · (Module.finBasis k E a))

theorem linear_apply (f : ι → E →ₗ[k] R) (x) : ∀ᶠ L in limits R U, linear L f x = L (f · x) := by
  simp only [linear, Module.Basis.constr_apply_fintype]
  exact eq_of_eventually (.of_forall fun i => by simp only [← map_smul, ← map_sum, Module.Basis.sum_equivFun])
end

variable {E' : Type} [Ring E] [Algebra k E] [Module.Finite k E] [Ring E'] [Algebra k E'] [Module.Finite k E'] (ρ : ι → E →ₐ[k] R)

open Classical in
def rep (U : Ultrafilter ι) (L : (ι → R) → R) (ρ : ι → E →ₐ[k] R) : E →ₐ[k] R :=
  if h : ∃ σ : E →ₐ[k] R, σ.toLinearMap = linear L fun i => (ρ i).toLinearMap then h.choose else ρ (nonempty_of_neBot U.1).some

theorem rep_apply (x) : ∀ᶠ L in limits R U, rep U L ρ x = L (ρ · x) := by
  obtain ⟨f, eq⟩ : ∃ f : _ → E →ₗ[k] R, ∀ L, f L = linear L fun i => (ρ i).toLinearMap := ⟨_, fun _ => rfl⟩
  have ap (x : E) : ∀ᶠ L in limits R U, f L x = L (ρ · x) := by simp only [eq]; exact linear_apply U (fun i => (ρ i).toLinearMap) x
  have b := Module.finBasis k E
  have m (x y : E) : ∀ᶠ L in limits R U, f L (x * y) = f L x * f L y := by
    filter_upwards [ap x, ap y, ap (x * y), mul U (ρ · x) (ρ · y)] with L a b c d; simp only [a, b, c, d, map_mul]
  filter_upwards [ap x, ap 1, const U (1 : R), eventually_all.2 fun i => eventually_all.2 fun j => m (b i) (b j)] with L e o c m
  have h : ∃ σ : E →ₐ[k] R, σ.toLinearMap = f L :=
    ⟨.ofLinearMap (f L) (by simp only [o, map_one, c]) ((f L).map_mul_iff.2 (b.ext fun i => b.ext fun j => by simpa using m i j)), rfl⟩
  rw [eq] at h e
  rw [rep, dite_eq_left h]; exact (LinearMap.congr_fun h.choose_spec x).trans e

theorem map_rep (A : Matrix m n E) : ∀ᶠ L in limits R U, A.map (rep U L ρ) = mat L fun i => A.map (ρ i) := mat_ext fun _ _ => rep_apply ..

theorem tendsto_rep (A : Matrix m n E) : ∀ᶠ L in limits R U, Tendsto (fun i => mrank (A.map (ρ i))) U (𝓝 (mrank (A.map (rep U L ρ)))) := by
  filter_upwards [map_rep U ρ A, tendsto_mrank U fun i => A.map (ρ i)] with L e h; rwa [e]

theorem rep_const (σ : E →ₐ[k] R) : ∀ᶠ L in limits R U, rep U L (fun _ => σ) = σ :=
  have b := Module.finBasis k E
  (eventually_all.2 fun i => (rep_apply U (fun _ => σ) (b i)).and (const U (σ (b i)))).mono fun _ h =>
    AlgHom.toLinearMap_injective (b.ext fun i => (h i).1.trans (h i).2)

variable {U ρ}

theorem rep_lies {S} (h : ∀ᶠ i in U, ∀ x, Lies S (ρ i x)) : ∀ᶠ L in limits R U, ∀ x, Lies S (rep U L ρ x) := by
  have b := Module.finBasis k E
  filter_upwards [eventually_all.2 fun i => (rep_apply U ρ (b i)).and (lies (h.mono fun _ h => h (b i)))] with L h x
  rw [← b.sum_repr x, map_sum]
  refine (lying R S).sum_mem fun i _ => ?_
  rw [map_smul, (h i).1, Algebra.smul_def]; exact mul_mem (RamanujanBound.lies_algebraMap _) (h i).2

theorem rep_commute {σ : ι → E' →ₐ[k] R} (h : ∀ᶠ i in U, ∀ x y, Commute (ρ i x) (σ i y)) :
    ∀ᶠ L in limits R U, ∀ x y, Commute (rep U L ρ x) (rep U L σ y) := by
  have b := Module.finBasis k E; have c := Module.finBasis k E'
  filter_upwards [eventually_all.2 fun i => rep_apply U ρ (b i), eventually_all.2 fun j => rep_apply U σ (c j),
    eventually_all.2 fun i => eventually_all.2 fun j => commute (h.mono fun _ h => h (b i) (c j))] with L u v h x y
  rw [← b.sum_repr x, ← c.sum_repr y]; simp only [map_sum, map_smul, u, v]
  exact .sum_left _ _ _ fun i _ => .sum_right _ _ _ fun j _ => ((h i j).smul_left _).smul_right _

end GaussianCohomology.Limit
