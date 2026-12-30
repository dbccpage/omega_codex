import Gln.GaussianModel.AllRanks.Families.Sections

noncomputable section

namespace Grand

open Finset Toric ParametrisedFamilies Filter Topology

variable {E R M A σ : Type} [AddCommGroup E] [Ring R] [AddCommGroup M] [Module R M] [Ring A] [Module A M] [SMulCommClass A R M] [Fintype σ]

namespace ParametrisedFamilies

section

variable {L : Type} [AddCommGroup L]

variable (R M) in
def times (a : L →₀ A) : (L →₀ M) →ₗ[R] L →₀ M := a.sum fun m x => Finsupp.mapRange.linearMap (DistribSMul.toLinearMap R M x) ∘ₗ shift R M m

theorem times_apply (a : L →₀ A) (f : L →₀ M) : times R M a f = ∑ m ∈ a.support, a m • shift R M m f := by ext; simp [times, Finsupp.sum]

end

variable [Module ℚ M] {c : σ → ℚ}

def eval (c : σ → ℚ) : ((σ → ℤ) →₀ M) →+ M := Finsupp.liftAddHom fun m => DistribSMul.toAddMonoidHom M (∏ j, c j ^ m j)

theorem eval_apply (f : (σ → ℤ) →₀ M) : eval c f = ∑ m ∈ f.support, (∏ j, c j ^ m j) • f m := rfl

@[simp] theorem eval_single (m) (x : M) : eval c (.single m x) = (∏ j, c j ^ m j) • x := Finsupp.liftAddHom_apply_single ..

theorem eval_shift (h : ∀ j, 0 < c j) (n) (f : (σ → ℤ) →₀ M) : eval c (shift R M n f) = (∏ j, c j ^ n j) • eval c f := by
  induction f using Finsupp.induction_linear <;> simp_all [zpow_add₀ (h _).ne', prod_mul_distrib, smul_smul, mul_comm]

theorem eval_times [Algebra ℚ A] (h : ∀ j, 0 < c j) (a : (σ → ℤ) →₀ A) (f : (σ → ℤ) →₀ M) : eval c (times R M a f) = eval c a • eval c f := by
  have (x : A) (f : (σ → ℤ) →₀ M) : eval c (x • f) = x • eval c f := by induction f using Finsupp.induction_linear <;> simp_all [smul_comm x]
  rw [times_apply, map_sum, eval_apply a, sum_smul]
  exact sum_congr rfl fun m _ => by rw [this, eval_shift h, smul_assoc, smul_comm]

end ParametrisedFamilies

namespace Blocks

variable {V : Blocks} {J : Finset V.β} {y : V.ι ⊕ V.β → ℚ} {f : V.Lat →₀ M} {b : V.β}

theorem times_mem_ideal (a : V.Lat →₀ A) (h : f ∈ V.ideal R M J) : ParametrisedFamilies.times R M a f ∈ V.ideal R M J := by
  refine times_apply (R := R) a f ▸ sum_mem fun m _ => ideal_induction (shift_mem_ideal m h) (by simp) (by simp +contextual [add_mem]) fun b j f => ?_
  convert rel_mem (R := R) j (a m • f) using 1
  ext; simp [rel_apply, smul_sum, smul_comm (a m)]

theorem mem_sup_rel [Module ℚ E] {N : (Val E → ℝ) → Submodule R M} {Δ} (h : ExactFrom N Δ) {Λ}
    (p : IsPolytope (Λ - (left V.Lat Δ + ∑ b ∈ J, V.simplex E b))) (t : f ∈ torus N Λ) (m : f ∈ V.ideal R M J) :
    f ∈ J.sup fun b => (torus N (Λ - V.simplex E b)).map (V.rel R M b) := by
  induction J using Finset.induction generalizing f with
  | empty => exact m
  | insert b J new ih =>
    rw [sum_insert new] at p
    obtain ⟨u, hu, _, ⟨a, rfl⟩, e⟩ := Submodule.mem_sup.1 (ideal_insert.le m)
    obtain ⟨c, hc, i, hi, rfl⟩ := Submodule.mem_sup.1 <| mem_of_rel_mem (a := a) (P := Λ - V.simplex E b) h
      ((exact_partly h J).of_sub (by convert p using 1; abel)) new
      (by rw [sub_add_cancel, eq_sub_of_add_eq' e]; exact Submodule.sub_mem_sup t hu)
    rw [sup_insert, ← add_sub_cancel (V.rel R M b c) f]
    have q : IsPolytope (Λ - V.simplex E b) := by convert p.add (exact_partly h J).polytope using 1; abel
    refine Submodule.add_mem_sup ⟨c, hc, rfl⟩ (ih (by convert p.add (isPolytope_simplex b) using 1; abel) (sub_mem t ?_) ?_)
    · simpa [partly, ideal] using rel_mem_partly (b := b) (J := ∅) h q (Submodule.mem_sup_left hc)
    · rw [← e, map_add, add_sub_assoc, add_sub_cancel_left, rel, LinearMap.sum_apply]
      exact add_mem hu (sum_mem fun j _ => zsmul_mem (shift_mem_ideal _ hi) _)

def point (J : Finset V.β) (y : V.ι ⊕ V.β → ℚ) : V.ι ⊕ V.β → ℚ
  | .inl i => y (.inl i)
  | .inr b => if b ∈ J then ∑ i ∈ V.block b, y (.inl i) else y (.inr b)

theorem point_pos (h : ∀ j, 0 < y j) : ∀ j, 0 < point J y j
  | .inl _ => h _
  | .inr b => by rw [point]; split_ifs; exacts [sum_pos (fun _ _ => h _) (V.nonempty b), h _]

variable [Module ℚ M]

theorem eval_rel (h : ∀ j, 0 < y j) : eval y (V.rel R M b f) = (∑ i ∈ V.block b, y (.inl i) - y (.inr b)) • eval y f := by
  simp [rel_eq, eval_shift h, Pi.single_apply, sub_smul, sum_smul]

theorem eval_eq_zero (h : ∀ j, 0 < y j) (m : f ∈ V.ideal R M J) : eval (point J y) f = 0 :=
  ideal_induction m (by simp) (by simp +contextual) fun b j f => by simp [eval_rel (point_pos h), point, j]

theorem mem_ideal_of_eval (h : ∀ j, 0 < y j) (z : ∀ᶠ y in 𝓝 y, (∀ j, 0 < y j) → eval (point J y) f = 0) : f ∈ V.ideal R M J := by
  obtain ⟨n, m⟩ := V.exists_shift_mem R J f
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 m
  suffices a = 0 by simpa [show b = _ by simpa [this] using e] using shift_mem_ideal (-n) hb
  have o : ∀ᶠ y in 𝓝 y, eval y a = 0 := by
    filter_upwards [z, eventually_all.2 fun j => (continuous_apply j).continuousAt.eventually (lt_mem_nhds (h j))] with y z p
    refine Eq.trans ?_ (by simpa [eval_shift (point_pos p), z p, eval_eq_zero p hb] using congrArg (eval (point J y)) e)
    rw [eval_apply, eval_apply]
    refine sum_congr rfl fun m s => congrArg (· • a m) (prod_congr rfl ?_)
    rintro (i | b) -
    · rfl
    · by_cases j : b ∈ J <;> simp [point, j, (ha s).2 b]
  obtain ⟨I, s, near, sub⟩ := mem_pi'.1 (nhds_pi (a := y) ▸ o)
  refine Finsupp.ext fun m => by_contra fun ne => ne <| (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ℓ => ?_
  let d (m : V.Lat) := Finsupp.equivFunOnFinite.symm fun j => (m j).toNat
  have cast {m} (s : m ∈ a.support) (j) : d m j = m j := Int.toNat_of_nonneg ((ha s).1 j)
  have : ∑ m ∈ a.support, MvPolynomial.monomial (d m) (ℓ (a m)) = 0 := MvPolynomial.funext_set s (fun j => infinite_of_mem_nhds _ (near j)) fun y m => by
    rw [map_zero, ← ℓ.map_zero, ← show eval y a = 0 from sub fun j _ => m j trivial, eval_apply, map_sum, map_sum]
    exact sum_congr rfl fun m s => by simp [MvPolynomial.eval_monomial, ← cast s, mul_comm]
  have s := Finsupp.mem_support_iff.2 ne
  have := congrArg (MvPolynomial.lcoeff ℚ (d m)) this
  rw [map_sum, sum_eq_single_of_mem m s fun n t ne => by
    simpa [MvPolynomial.coeff_monomial] using fun e : d n = d m => (ne (funext fun j => by rw [← cast s, ← cast t, e])).elim] at this
  simpa using this

theorem exists_eval_ne (h : f ∉ V.ideal R M J) : ∃ y, (∀ j, 0 < y j) ∧ eval (point J y) f ≠ 0 := by
  contrapose! h
  exact mem_ideal_of_eval (y := 1) (by simp) (.of_forall h)

theorem comap_times [Algebra ℚ A] {a : V.Lat →₀ A} (h : ∀ j, 0 < y j) (u : IsUnit (eval (point J y) a)) :
    (V.ideal R M J).comap (ParametrisedFamilies.times R M a) = V.ideal R M J := by
  classical
  refine le_antisymm (fun f m => mem_ideal_of_eval h ?_) fun _ => times_mem_ideal a
  let W := Submodule.span ℚ (f.support.image f : Set M)
  let F (x : A) : W →ₗ[ℚ] M := DistribSMul.toLinearMap ℚ M x ∘ₗ W.subtype
  obtain ⟨G, e⟩ := (F (eval (point J y) a)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (u.smul_bijective.1.comp Subtype.val_injective))
  let B := Module.finBasis ℚ W
  let T := (AddMonoidHom.mk' (fun x : A => (G ∘ₗ F x).toMatrix B B) fun x y => by rw [← map_add]; congr 1; ext; simp [F, add_smul]).toRatLinearMap
  have c : ContinuousAt (fun y => T (eval (point J y) a)) y := by
    simp only [eval_apply, map_sum, map_smul]
    suffices ∀ j, Continuous fun y => point J y j from tendsto_finsetSum _ fun m _ =>
      (tendsto_finsetProd univ fun j _ => ((this j).tendsto y).zpow₀ (m j) (.inl (point_pos h j).ne')).smul_const (T (a m))
    intro j
    rcases j with i | b <;> simp only [point]
    · fun_prop
    · split_ifs <;> fun_prop
  filter_upwards [(continuous_id.matrix_det.continuousAt.comp c).eventually_ne (y := 0) (by simp [T, e])] with z d p
  have w : eval (point J z) f ∈ W := sum_mem fun m s => W.smul_mem _ (Submodule.subset_span (mem_image_of_mem f s))
  have inj := (LinearEquiv.ofIsUnitDet (f := G ∘ₗ F (eval (point J z) a)) (v := B) (v' := B) d.isUnit).map_eq_zero_iff (x := ⟨_, w⟩)
  simpa [F, ← eval_times (R := R) (point_pos p), eval_eq_zero p m] using inj

theorem exists_filter_notMem (h : f ∉ V.ideal R M J) (b : V.β) : ∃ n : ℤ, f.filter (· (.inr b) = n) ∉ V.ideal R M (insert b J) := by
  obtain ⟨y, p, ne⟩ := exists_eval_ne h
  contrapose! ne
  rw [eval_apply, ← sum_fiberwise_of_maps_to fun m s => mem_image_of_mem (fun m : V.Lat => m (.inr b)) s]
  refine sum_eq_zero fun n _ => ?_
  rw [← smul_zero ((point J y (.inr b) / point (insert b J) y (.inr b)) ^ n), ← eval_eq_zero p (ne n), eval_apply, smul_sum]
  refine sum_congr rfl fun m s => ?_
  obtain ⟨-, rfl⟩ := mem_filter.1 s
  rw [Finsupp.filter_apply_pos (fun k : V.Lat => k (.inr b) = m (.inr b)) _ rfl, smul_smul, ← mul_prod_erase _ _ (mem_univ (.inr b)),
    ← mul_prod_erase univ _ (mem_univ (.inr b)), ← mul_assoc, ← mul_zpow, div_mul_cancel₀ _ (point_pos p _).ne']
  congr! 4 with j s
  cases j <;> simp_all [point]

end Blocks

end Grand
