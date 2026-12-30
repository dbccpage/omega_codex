import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.GreenChainRule

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology TensorProduct FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (TheoryConstantsCost Fit)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X aeval)
namespace Scope
open FormsAsCovers.Tests.Space
open FormsAsCovers.Near (prod_null)
variable {P I J : Type} [Divisors P] {S : Scope P I}

structure Hom (S : Scope P I) (S' : Scope P J) (e : J → I) where
  A : S.A →ₐ[ℂ] S'.A
  C : S.C →ₐ[ℂ] S'.C
  cl {u : _} : u ∈ moderate P S.l → A (S.cl u) = S'.cl fun j => u (e j)
  scalar {c : _} : Slow S.l c → A (S.scalar c) = S'.scalar fun j => c (e j)
  co {f : _} : f ∈ S.coords → C (S.co f) = S'.co fun j => f (e j)
  a (f : _) : A (S.greens.a f) = S'.greens.a (C f)

variable {Δ Δ' : ℕ → P → ℝ}

variable (S) in
def pull (e : J → I) : S.normed →ₐ[ℝ] (S.comap e).normed := ⟨⟨⟨⟨fun θ => ⟨_, normed_comap θ.2 e⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

def push (e : J → I) (le : Δ ≤ S.Δ) : S.A →ₐ[ℂ] ((S.comap e).restrict Δ).A := ComplexifiedQuotient.map (S.pull e) fun _ h D g pos low => Eventually.mono (h D g pos (low.trans le)) fun _ h R k =>
  eventually_comap.2 ((eventually_comap.1 (h R k)).mono fun _ h _ => h _)

theorem exists_hom (e : J → I) (le : Δ ≤ S.Δ) : ∃ φ : Hom S ((S.comap e).restrict Δ) e, φ.A = push e le := by
  let S' := (S.comap e).restrict Δ
  let A := push e le
  let C : S.C →ₐ[ℂ] S'.C := ComplexifiedQuotient.map ⟨⟨⟨⟨fun f => ⟨_, reals_comap f.2 e⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩ fun f h k =>
    eventually_iff.2 ((eventually_iff.1 (h k)).mono fun _ h j eq => (h (e j) eq).mono fun _ h p a b => h p a (b.trans_le (le _ p)))
  have co f : C (ComplexifiedQuotient.of _ f) = ComplexifiedQuotient.of _ ⟨_, reals_comap f.2 e⟩ := ComplexifiedQuotient.map_of ..
  have cl {u} (h : u ∈ moderate P S.l) : A (S.cl u) = S'.cl fun j => u (e j) := by rw [cl_eq h, S'.cl_eq (moderate_comp h e)]; exact ComplexifiedQuotient.map_of ..
  refine ⟨⟨A, C, cl, fun s => by rw [scalar_eq s, S'.scalar_eq (s.comp e)]; exact ComplexifiedQuotient.map_of .., fun {f} h => ?_, fun f => ?_⟩, rfl⟩
  · rw [co_eq h, S'.co_eq (f := fun j => f (e j)) ⟨reals_comap h.1 e, reals_comap h.2 e⟩]; simp only [map_add, map_smul, co]
  obtain ⟨a, b, rfl⟩ := ComplexifiedQuotient.exists_eq f
  simp only [greens, map_add, map_smul, co, green_of, cl (moderate_reals a.2), cl (moderate_reals b.2)]
  exact (congrArg₂ (· + Complex.I • ·) (S'.green_of ⟨_, reals_comap a.2 e⟩) (S'.green_of ⟨_, reals_comap b.2 e⟩)).symm

def res (le : Δ ≤ S.Δ) : Hom S (S.restrict Δ) id := (exists_hom id le).choose
variable (S) in
def lift (e : J → I) : Hom S (S.comap e) e := (exists_hom e le_rfl).choose

theorem lift_of (e : J → I) (θ) : (S.lift e).A (ComplexifiedQuotient.of _ θ) = ComplexifiedQuotient.of _ (S.pull e θ) := congr($((exists_hom e le_rfl).choose_spec) _).trans (ComplexifiedQuotient.map_of ..)

theorem res_eq_zero (le : Δ ≤ S.Δ) {θ ξ} (h : (res le).A (ComplexifiedQuotient.of S.null θ + Complex.I • ComplexifiedQuotient.of S.null ξ) = 0) : θ ∈ (S.restrict Δ).null ∧ ξ ∈ (S.restrict Δ).null := by
  have e θ : (res le).A (ComplexifiedQuotient.of _ θ) = ComplexifiedQuotient.of (S.restrict Δ).null θ := congr($((exists_hom id le).choose_spec) _).trans (ComplexifiedQuotient.map_of ..)
  rw [map_add, map_smul, e, e] at h
  exact ComplexifiedQuotient.eq_zero_iff.1 h

theorem eq_zero_of_res (g : Δ ∈ growing P) (pos : 0 ≤ Δ) (a : Δ ≤ S.Δ) (b : Δ' ≤ S.Δ) (p' : 0 ≤ Δ') (le : S.Δ ≤ Δ + Δ') {x} (h : (res a).A x = 0) (k : (res b).A x = 0) : x = 0 := by
  have real {θ : S.normed} (h : θ ∈ (S.restrict Δ).null) (k : θ ∈ (S.restrict Δ').null) : θ ∈ S.null := fun D d p low =>
    have m := growing_inf d g
    (Nil.add (S := S) (h _ m (le_inf p pos) inf_le_right) (k _ (sub_mem d m) (sub_nonneg.2 inf_le_left) (sub_le_comm.2 (le_inf (sub_le_self _ p') (sub_le_iff_le_add.2 (low.trans le)))))).congr fun i E => by
      have e := cls_add (D := E) (moderate_div m (S.l i)) (moderate_div (sub_mem d m) (S.l i))
      rw [← Pi.add_apply, add_sub_cancel] at e
      simp only [Pi.add_apply, ← add_mul, map_mul, map_add]; exact congrArg (· * _) e
  obtain ⟨θ, ξ, rfl⟩ := ComplexifiedQuotient.exists_eq x
  exact ComplexifiedQuotient.eq_zero_iff.2 ((res_eq_zero b k).imp (real (res_eq_zero a h).1) (real (res_eq_zero a h).2))

theorem cl_mul_of_res (g : Δ ∈ growing P) (pos : 0 ≤ Δ) {x} (h : (res (inf_le_left : S.Δ ⊓ Δ ≤ _)).A x = 0) : S.cl (fun i => Δ (S.l i)) * x = 0 := by
  have real {θ : S.normed} (h : θ ∈ (S.restrict (S.Δ ⊓ Δ)).null) : S.cl (fun i => Δ (S.l i)) * ComplexifiedQuotient.of _ θ = 0 := by
    rw [cl_eq (moderate_comp g S.l), ← map_mul]
    refine ComplexifiedQuotient.of_eq_zero.2 fun D d p low => (Nil.mul (S := S) (h _ (growing_inf d g) (le_inf p pos) (inf_le_inf_right _ low)) (normed_X (moderate_comp (growing_sup d g) S.l))).congr fun i E => ?_
    have a := moderate_div d (S.l i); have b := moderate_div g (S.l i); have m := Space.inf_div a b
    have sub {u} (d : u ∈ (whole P).Div) := cls_add (D := E) m (sub_mem d m)
    have zero := mem_null.1 (prod_null (Y := whole P) (D := E) [D (S.l i) - D (S.l i) ⊓ Δ (S.l i), Δ (S.l i) - D (S.l i) ⊓ Δ (S.l i)] (by simp [sub_mem, a, b, m])
      fun p _ => by simpa [sub_eq_zero] using le_total _ _)
    have x := sub a; have y := sub b; have top := cls_add (D := E) m (sup_div a b)
    rw [inf_add_sup, cls_add a b] at top
    simp only [add_sub_cancel, Space.cls, List.map, List.prod_cons, List.prod_nil, mul_one, map_mul] at x y top zero
    simp only [Pi.mul_apply, Subalgebra.coe_mul, var, Pi.inf_apply, Pi.sup_apply, map_mul, eq_sub_of_add_eq' top.symm, x, y]
    linear_combination (whole P).toChow E (θ.1 i) * zero
  obtain ⟨θ, ξ, rfl⟩ := ComplexifiedQuotient.exists_eq x
  rw [mul_add, mul_smul_comm, real (res_eq_zero _ h).1, real (res_eq_zero _ h).2, smul_zero, add_zero]

end Scope
end FormsAsCovers.Summit.Height
