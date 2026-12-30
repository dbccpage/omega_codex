import Gln.GaussianModel.Arakelov.Currents.CycleModels.Main
import Gln.GaussianModel.Arakelov.RootRings.RegularRing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology Finset MulOpposite GaussianVarieties AddMonoidAlgebra
open GaussianVarieties.Heart (Bundle Toric)
open scoped TensorProduct
variable {R Λ M I I' : Type} [GaussianFoundations.Laurent.OpField R] [Algebra Qbar R] [Ring Λ] [AddCommGroup M] [Module Λ M] [Fintype I] (r : ℕ)

abbrev Roots := AddMonoidAlgebra ℤ (Fin (r + 1) → ℚ≥0)
def weight {r} : (Fin r → ℚ≥0) →+ ℚ := ∑ j, NNRat.coeHom.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ j)
@[simp] theorem weight_single {r} (j : Fin r) (μ) : weight (Pi.single j μ) = μ := by simp [weight, Pi.single_apply, apply_ite]

def roots : Graded ℚ (Roots r) where
  deg d := ⟨⟨⟨{f | ∀ m, weight m ≠ d → f.coeff m = 0}, by simp +contextual⟩, by simp⟩, by simp⟩
  one_mem m n := Finsupp.single_eq_of_ne fun e => n (by simp [e])
  mul_mem' {_ _ f g} h k m n := by
    classical
    exact Finsupp.notMem_support_iff.1 fun i => have ⟨a, x, b, y, e⟩ := mem_add.1 (support_coeff_mul_subset f g i)
      n (by rw [← e, map_add, not_imp_comm.1 (h a) (by simpa using x), not_imp_comm.1 (k b) (by simpa using y)])

theorem single_mem {r} {m : Fin (r + 1) → ℚ≥0} {d} (h : weight m = d) (c) : single m c ∈ (roots r).deg d := fun _ n => Finsupp.single_eq_of_ne fun e => n (e ▸ h)

theorem roots_induction {r} {P : ℚ → Roots r ⊗[ℤ] R → Prop} (zero : ∀ d, P d 0) (const : ∀ x, P 0 (1 ⊗ₜ x)) (add : ∀ d f g, P d f → P d g → P d (f + g))
    (mul : ∀ d f k (μ : ℚ≥0), P d f → P (d + μ) (f * single (Pi.single k μ) 1 ⊗ₜ 1)) {d f} (h : f ∈ ((roots r).tensor R).deg d) : P d f := by
  have one (m) : ∀ d f, P d f → P (d + weight m) (f * single m 1 ⊗ₜ 1) := by
    induction m using Pi.single_induction with
    | zero => simp [← one_def, ← Algebra.TensorProduct.one_def]
    | add _ _ a b => exact fun d f h => by simpa [add_assoc, mul_assoc] using b _ _ (a d f h)
    | single k μ => simpa using (mul · · k μ)
  refine Graded.tensor_induction (fun p m x => ?_) (fun _ _ _ _ => add d _ _) h
  rw [← p.sum_coeff_single, Finsupp.sum, TensorProduct.sum_tmul]
  exact sum_induction _ _ (add d) (zero d) fun k i => by
    have := one k _ _ (const (p.coeff k • x))
    rwa [not_imp_comm.1 (m k) (by simpa using i), zero_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← TensorProduct.smul_tmul, smul_single, smul_eq_mul, mul_one] at this

abbrev axes : (roots r).Axes r := ⟨.nonneg ℚ, 1, by simp, fun j => single (Pi.single j 1) 1, fun _ => single_mem (by simp) _, fun _ => .all _⟩

theorem regular_axes : (axes r).IsRegular := fun a (l : 0 ≤ a - 1) c z => by
  have d (c V) : ((roots r).self.koszul (axes r).form ((axes r).from a) c V).1 = RamanujanBound.Koszul.d (axes r).form (c · |>.1) V := by
    rw [Graded.self_koszul]; simp only [RamanujanBound.Koszul.d_apply, smul_eq_mul, mul_comm]
  obtain ⟨b, e, p⟩ := Round.Toric.monomial_exact (x := id) Function.injective_id (ε := 1) (c := (c · |>.1)) (fun {U m} n => by
    have w : weight (m + ∑ j ∈ Uᶜ, Pi.single j 1) = a + (r + 1 : ℕ) := by
      rw [map_add, map_sum, not_imp_comm.1 ((c U).2 m) n]; simp [-Nat.cast_add, add_assoc, ← Nat.cast_add]
    exact Exists.imp (fun _ => And.right) <| exists_le_of_sum_le (f := fun _ => 1) (g := m + ∑ j ∈ Uᶜ, Pi.single j 1) univ_nonempty (NNRat.coe_le_coe.1 (le_trans (by simp; linarith) (w.ge.trans (by rw [weight, AddMonoidHom.finsetSum_apply]; exact (map_sum NNRat.coeHom ..).ge)))))
    (funext fun V => (d c V).symm.trans congr(($z V).1))
  refine ⟨fun U => ⟨(∑ j, b j) U, ?_⟩, funext fun V => Subtype.ext ((d ..).trans (congrFun e V))⟩
  rw [Finset.sum_apply]; refine sum_mem fun j _ m n => (p j U m).elim id fun ⟨i, e⟩ => e.trans (smul_eq_zero_of_right _ ((c _).2 _ fun k => n ?_))
  simp [i, Graded.Axes.from] at k ⊢; linarith

variable {r} (ρ : (Roots r ⊗[ℤ] R)ᵐᵒᵖ →+* Module.End Λ M) (L : ℚ → Submodule Λ M)

def apply (f : Matrix I I' (Roots r ⊗[ℤ] R)) : (I → M) →ₗ[Λ] I' → M := .pi fun k => ∑ i, ρ (op (f i k)) ∘ₗ .proj i
theorem apply_eq (f : Matrix I I' (Roots r ⊗[ℤ] R)) (v k) : apply ρ f v k = ∑ i, ρ (op (f i k)) (v i) := by simp [apply]
abbrev axis (j) := ρ (op ((axes r).form j ⊗ₜ 1))
abbrev diff (K : Bundle R r) := (Theta.Core.fresh R (roots r)).diff K ((axes r).tensor R)
def solve (P : Theta.Pres ((axes r).tensor R)) (d : ℚ) := Submodule.pi .univ (fun i => L (d + P.src i)) ⊓ (apply ρ P.rel).ker

structure Closure (K : Bundle R r) (w n : ℕ) (o : ℚ) where
  obj : ℚ → Submodule Λ (K.cx.V 1 → M)
  stable {d f} : f ∈ (roots r).deg d → ∀ a, ∀ m ∈ obj a, ρ (op (f ⊗ₜ 1)) ∘ m ∈ obj (a + d)
  le {a} : ∀ m ∈ obj a, (∀ k, m k ∈ L (a + K.tw 1)) ∧ apply ρ (diff K 0) m = 0
  probe {a} : ∀ m ∈ obj a, ∃ (P : _) (g : Matrix _ _ _), (∀ i k, g i k ∈ ((roots r).tensor R).deg (a + K.tw 1 - Theta.Pres.src P i)) ∧ m ∈ (solve ρ L P 0).map (apply ρ g) ∧
    ∀ᶠ d in 𝓝 0, (solve ρ L P d).map (apply ρ g) ≤ obj (a + d)
  cover {a} : |a - o| ≤ n → ∀ j v, (∀ k, v k ∈ L (a + K.tw 2 - w)) → apply ρ (diff K 1) ((axis ρ j ^ w) ∘ v) ∈ obj a
  exact {a} : |a - o| ≤ n → Current.IsExact (axis ρ · |>.compLeft _) obj 1 a

variable (R r) in
theorem exists_closure [Theta.Multipliers R] (n) : ∃ (K : Bundle R r) (w : _), Theta.IsLinear K ∧ ∀ {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] (ρ) (L : ℚ → Submodule Λ M) (o),
    (∀ {d f}, f ∈ ((roots r).tensor R).deg d → ∀ a, ∀ m ∈ L a, (ρ : _ →+* Module.End Λ M) (op f) m ∈ L (a + d)) → (∀ m, (∀ j, axis ρ j m = 0) → m = 0) → Nonempty (Closure ρ L K w n o) := by
  obtain ⟨K, w, lin, h⟩ := Current.exists_pureClosure_data R r n
  refine ⟨K, w, lin, fun {Λ M} _ _ _ ρ L o stable free => ?_⟩
  obtain ⟨T, val, inj, range, act⟩ : ∃ (T : ((roots r).tensor R).Mod Λ) (val : ∀ a, T a →ₗ[Λ] M), (∀ a, Function.Injective (val a)) ∧ (∀ a, (val a).range = L a) ∧
      ∀ {a b f}, f ∈ ((roots r).tensor R).deg (b - a) → ∀ m, val b (T.act a b f m) = ρ (op f) (val a m) :=
    ⟨.ofFamily ρ L fun a _ _ h m i => by simpa using stable h a m i, (L · |>.subtype), fun _ => Subtype.val_injective, (L · |>.range_subtype), fun h _ => by simp [h]⟩
  let x := (axes r).tensor R
  obtain ⟨N, hom, probe, exact⟩ := h (axes r) T o (regular_axes r) rfl rfl fun a _ m z => (map_eq_zero_iff _ (inj a)).1 (free _ fun j => (act (x.maps j rfl) m).symm.trans ((congrArg _ (z j)).trans (map_zero _)))
  let J {I : Type} (s : I → ℚ) := LinearMap.piMap (val <| s ·)
  have mat {I I' : Type} [Fintype I] {s : I → ℚ} {t : I' → ℚ} {f} (h : Theta.Maps ((roots r).tensor R) s t f) (v) : J t (Theta.mat T s t f v) = apply ρ f (J s v) :=
    funext fun _ => by simp [J, Theta.mat_apply, apply_eq, act (h ..)]
  have onto {I : Type} {s : I → ℚ} {v} (h : ∀ i, v i ∈ L (s i)) : ∃ u, J s u = v := (Classical.axiom_of_choice fun i => (range _).ge (h i)).imp fun _ => funext
  refine ⟨fun a => (N a).map (J _), ?_, ?_, ?_, fun {a} l j v m => ?_, fun {a} l => Current.isExact_iff.2 fun z m zero => ?_⟩
  · rintro d f h a _ ⟨m, i, rfl⟩
    refine ⟨_, hom _ _ (Theta.Pres.scalar _ a (a + d) ((Theta.tensorMonomials R (roots r)).ring f) (Graded.tmul_mem (Graded.cast h) 1)) m i, funext fun k => ?_⟩
    rw [mat (by exact Theta.Pres.maps_val (Theta.Pres.scalar ..)), apply_eq, Theta.Pres.val_scalar, Fintype.sum_eq_single k (by simp +contextual), Matrix.diagonal_apply_eq]; rfl
  · rintro a _ ⟨m, i, rfl⟩
    exact ⟨fun k => by simpa using! (range _).le ⟨m k, rfl⟩, (mat ((Theta.system K x (Theta.Core.fresh R _)).twist a).maps m).symm.trans ((congrArg _ (probe a m i).1).trans (map_zero _))⟩
  · rintro a _ ⟨m, i, rfl⟩
    obtain ⟨P, g, k, z, rfl, near⟩ := (probe a m i).2
    refine ⟨P, Theta.Pres.val g, fun i k => by simpa using Theta.Pres.maps_val g i k, ⟨J _ k, ⟨fun i _ => by simpa using! (range _).le ⟨k i, rfl⟩, (mat P.maps k).symm.trans (by simp [z])⟩,
      (mat (Theta.Pres.maps_val g) k).symm⟩, near.mono fun d h _ ⟨v, m, e⟩ => ?_⟩
    obtain ⟨u, rfl⟩ := onto (m.1 · trivial)
    exact ⟨_, h u ((map_eq_zero_iff (J _) (.piMap fun _ => inj _)).1 ((mat P.maps.cast u).trans m.2)), (mat (Theta.Pres.maps_val g).cast u).trans e⟩
  · obtain ⟨u, e⟩ := onto (s := ((Theta.low K x w).twist a).src) (v := fun p => if p.1 = j then v p.2 else 0) fun p => by dsimp only; split_ifs <;> simp [x, ← add_sub_assoc, m]
    refine ⟨_, (exact a l).1 ⟨u, rfl⟩, (mat (Theta.Pres.maps_val (Theta.cover K x _ w)).cast u).trans (funext fun k => ?_)⟩
    rw [e, apply_eq, apply_eq]; refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single j (by simp +contextual)).trans ?_)
    simp [-Algebra.TensorProduct.tmul_pow, Theta.cover, Theta.Pres.val, Theta.Pres.homMk]; rfl
  choose y mem eq using (m · trivial)
  obtain rfl := funext eq
  have key (y : ∀ V, K.cx.V 1 → T (x.from a V + K.tw 1 • 1)) (V k) : Jets.kos (axis ρ · |>.compLeft _) (fun V => J _ (y V)) V k = val _ (T.koszul x.form (x.from a · + K.tw 1 • 1) (y · k) V) := by
    simp only [Jets.kos_apply, T.koszul_apply, map_sum, map_zsmul, Finset.sum_apply]
    exact sum_congr rfl fun j i => by rw [act (x.maps j (by rw [add_right_comm, ← Theta.from_erase x i]))]; rfl
  obtain ⟨b, m, eq⟩ := (exact a l).2 y mem fun k => funext fun V => (map_eq_zero_iff _ (inj _)).1 ((key y V k).symm.trans (congrFun₂ zero V k))
  exact ⟨fun V => J _ (b V), fun V _ => ⟨_, m V, rfl⟩, funext₂ fun V k => (key b V k).trans (congrArg _ (congrFun (eq k) V))⟩

set_option maxHeartbeats 600000 in
theorem exists_twist [Algebra Qbar ℂ] (K : Bundle R r) (c : R →ₐ[Qbar] R) (s : Fin (r + 1) → Rˣ) (h : ∀ j t, Commute (c t) (s j)) (k : ∀ i j, Commute (s i) (s j)) :
    ∃ (θ : Toric R r →+* Toric R r) (maps : ∀ p, (Heart.toric R r).Maps (K.tw (p + 1)) (K.tw p) ((K.cx.d p).map θ)) (dd : _),
      (∀ t, θ (t ⊗ₜ 1) = c t ⊗ₜ 1) ∧ (∀ j, θ (1 ⊗ₜ .X j) = (s j).1 ⊗ₜ .X j) ∧
      ∃ e, ∀ n, (⟨K.cx.V, _, maps, dd⟩ : Jets.Cx (Heart.toric R r) K.tw).Split e n := by
  have tmul {a b : R} (h : Commute a b) (f g) : Commute (a ⊗ₜ f : Toric R r) (b ⊗ₜ g) := h.tmul (Commute.all f g)
  have zero (t) : t ⊗ₜ 1 ∈ (Heart.toric R r).deg 0 := ⟨t ⊗ₜ ⟨1, MvPolynomial.isWeightedHomogeneous_one ..⟩, rfl⟩
  let A := Algebra.adjoin Qbar (.range fun j => ((s j).1 ⊗ₜ .X j : Toric R r))
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin _ (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -; exact tmul (k i j).units_val ..)
  open scoped IsMulCommutative in
  obtain ⟨θ, const, var⟩ : ∃ θ : Toric R r →+* Toric R r, (∀ t, θ (t ⊗ₜ 1) = c t ⊗ₜ 1) ∧ ∀ j, θ (1 ⊗ₜ .X j) = (s j).1 ⊗ₜ .X j :=
    ⟨(Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft.comp c) (A.val.comp (MvPolynomial.aeval fun j => ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩)) fun t _ =>
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute (Subtype.prop _) (Set.forall_mem_range.2 fun j => tmul (h j t) ..)).toRingHom, by simp⟩
  have deg {a f} : f ∈ (Heart.toric R r).deg a → θ f ∈ (Heart.toric R r).deg a := Theta.toric_induction (C := fun a f => θ f ∈ (Heart.toric R r).deg a) (by simp)
    (fun t => const t ▸ zero _) (fun _ _ _ a b => map_add θ .. ▸ add_mem a b) fun a j f m => by
      rw [map_mul, var]; refine (Heart.toric R r).mul_mem m ?_
      simpa using (Heart.toric R r).mul_mem (g := 1 ⊗ₜ .X j) (zero (s j).1) ((Heart.toric R r).axis_mem j)
  have comm (j f) : Commute (θ f) ((s j)⁻¹.1 ⊗ₜ 1) := Current.Infinite.Space.toric_induction (R := R) (P := fun f => Commute (θ f) ((s j)⁻¹.1 ⊗ₜ 1)) (fun t => const t ▸ tmul (h j t).units_inv_right ..)
    (fun _ _ a b => map_add θ .. ▸ a.add_left b) (fun _ i a => map_mul θ .. ▸ a.mul_left (var i ▸ tmul (k i j).inv_right.units_val ..)) f
  refine ⟨θ, fun p i j => deg (K.cx.maps p i j), fun p => by simp [← Matrix.map_mul, K.cx.d_d], const, var, K.split.imp fun e split n j => ?_⟩
  obtain ⟨g, m, eq⟩ := split n j
  let u : Toric R r := (s j)⁻¹.1 ⊗ₜ 1
  replace comm (f) : Commute (θ f) (u ^ e) := (comm j f).pow_right e
  refine ⟨fun p => (g p).map (θ · * u ^ e), fun p a b => by simpa [u] using (Heart.toric R r).mul_mem (deg (m p a b)) (zero ((s j)⁻¹.1 ^ e)), fun p l => Matrix.ext fun a b => ?_⟩
  refine .trans ?_ (.trans congr(θ ($(eq p l) a b) * u ^ e) ?_)
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add, map_sum, map_mul, add_mul, sum_mul, mul_assoc, ← (comm _).eq]
  obtain rfl | n := eq_or_ne a b; swap; simp [Jets.Scale.pow, n]
  simp only [Jets.Scale.pow, Matrix.diagonal_apply_eq, map_pow]; erw [var]
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, pow_mul_pow_eq_one _ (s j).mul_inv]
  exact .trans (by simp) (Algebra.TensorProduct.tmul_pow (1 : R) (MvPolynomial.X j) e).symm

end Arakelov.Arch
