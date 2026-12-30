import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.Main

noncomputable section

namespace FormsAsCovers.Summit.Height.Metric

open Filter Topology Scope
open Grand.Limit (Divisors)
open scoped ComplexConjugate

variable {P I : Type} [Divisors P] (S : Scope P I) (Ω : Set P)

def Holds : Prop := ∀ n q, 0 < S.Δ n q → 0 < S.z q → q ∈ Ω

def good : StarSubalgebra ℂ (I → Ω → ℂ) := S.coords.map ⟨⟨⟨⟨⟨fun f i q => f i q, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩

open Classical in
def val {Ω : Set P} (f : I → Ω → ℂ) : S.C := if h : f ∈ good S Ω then S.co h.choose else 0

variable {S Ω} {f g : I → Ω → ℂ} {u : I → P → ℂ}

theorem coords_const {c : I → ℂ} {B} (h : ∀ i, ‖c i‖ ≤ B) : (fun i _ => c i) ∈ S.coords :=
  ⟨reals_slow (slow_of_le B 0 fun i => by simpa using (c i).abs_re_le_norm.trans (h i)), reals_slow (slow_of_le B 0 fun i => by simpa using (c i).abs_im_le_norm.trans (h i))⟩

theorem mem_good (h : u ∈ S.coords) (e : ∀ i (q : Ω), u i q = f i q) : f ∈ good S Ω := ⟨u, h, funext₂ e⟩

namespace Holds
variable (on : Holds S Ω)
include on

theorem eventually : ∀ᶠ x in S.filter, 0 < S.z x.2 → x.2 ∈ Ω := Scope.eventually_iff.2 (.of_forall fun _ _ _ => .of_forall fun _ q _ p _ => on _ q p)

theorem val_near (m : f ∈ good S Ω) (h : u ∈ S.coords) (C : ℝ) (e : ∀ᶠ x in S.filter, ∀ o, ‖f x.1 ⟨x.2, o⟩ - u x.1 x.2‖ ≤ C * Real.exp (-S.l x.1)) : val S f = S.co u := by
  rw [val, dite_eq_left m, ← sub_eq_zero, ← map_sub, co_eq_zero (sub_mem m.choose_spec.1 h)]
  exact tiny_of_exp one_pos C 0 ((e.and on.eventually).mono fun x k z => by simpa [← congrFun₂ m.choose_spec.2 x.1 ⟨_, k.2 z⟩] using! k.1 (k.2 z))

theorem val_eq (h : u ∈ S.coords) (e : ∀ i (q : Ω), u i q = f i q) : val S f = S.co u := on.val_near (mem_good h e) h 0 (by simp [← e])

def hom : good S Ω →+* S.C := .mk' ⟨⟨(val S ·.1), (on.val_eq (one_mem _) fun _ _ => rfl).trans co_one⟩, by
  rintro ⟨_, u, x, rfl⟩ ⟨_, v, y, rfl⟩
  exact (on.val_eq (mul_mem x y) fun _ _ => rfl).trans ((co_mul x y).trans (congrArg₂ _ (on.val_eq x fun _ _ => rfl) (on.val_eq y fun _ _ => rfl)).symm)⟩ <| by
  rintro ⟨_, u, x, rfl⟩ ⟨_, v, y, rfl⟩
  exact (on.val_eq (add_mem x y) fun _ _ => rfl).trans ((S.co.map_add u v).trans (congrArg₂ _ (on.val_eq x fun _ _ => rfl) (on.val_eq y fun _ _ => rfl)).symm)

theorem val_star (m : f ∈ good S Ω) : star (val S f) = val S (star f) := by
  obtain ⟨u, x, rfl⟩ := m
  exact (congrArg star (on.val_eq x fun _ _ => rfl)).trans ((co_star x).symm.trans (on.val_eq (star_mem x) fun _ _ => rfl).symm)

theorem exists_real {f : I → Ω → ℝ} (m : (fun i q => (f i q : ℂ)) ∈ good S Ω) :
    ∃ r ∈ S.reals, (∀ i (q : Ω), r i q = f i q) ∧ S.greens.a (val S fun i q => f i q) = S.cl (S.z * r ·) := by
  obtain ⟨u, h, e⟩ := m
  replace e (i) (q : Ω) : (u i q).re = f i q := congr(Complex.re ($e i q))
  exact ⟨_, h.1, e, by rw [on.val_eq (coords_real h.1) (by simp [e]), a_real h.1]⟩

theorem a_const {c : I → ℂ} {B} (h : ∀ i, ‖c i‖ ≤ B) (f) :
    S.greens.a (val S (Ω := Ω) (fun i _ => c i) * f) = (S.scalar (c · |>.re) + Complex.I • S.scalar (c · |>.im)) * S.greens.a f := by
  rw [on.val_eq (coords_const h) fun _ _ => rfl, show (fun i (_ : P) => c i) = (fun i _ => ((c i).re : ℂ)) + Complex.I • fun i _ => ((c i).im : ℂ) by
    ext; simp [mul_comm Complex.I], map_add, map_smul, add_mul, map_add, smul_mul_assoc, map_smul, add_mul, smul_mul_assoc,
    a_scalar (slow_of_le B 0 fun i => by simpa using (c i).abs_re_le_norm.trans (h i)), a_scalar (slow_of_le B 0 fun i => by simpa using (c i).abs_im_le_norm.trans (h i))]

end Holds

theorem isPath_star {f f'} (h : S.IsPath f f') : S.IsPath (star f) (star f') :=
  ⟨star_mem h.1, star_mem h.2, h.3.imp fun _ k i s t p => le_of_eq_of_le (.trans (by simp) (Complex.norm_conj _)) (k i s t p)⟩

variable (S Ω) in
def smooth : StarSubalgebra ℂ (ℝ → I → Ω → ℂ) where
  carrier := {f | ∃ u v, S.IsPath u v ∧ ∀ x (q : Ω), u x q = f x.2 x.1 q ∧ HasDerivAt (f · x.1 q) (v x q) x.2}
  add_mem' := fun ⟨_, _, a, b⟩ ⟨_, _, c, d⟩ => ⟨_, _, a.add c, fun x q => ⟨congrArg₂ (· + ·) (b x q).1 (d x q).1, (b x q).2.add (d x q).2⟩⟩
  mul_mem' := fun ⟨_, _, a, b⟩ ⟨_, _, c, d⟩ => ⟨_, _, a.mul c, fun x q =>
    ⟨congrArg₂ (· * ·) (b x q).1 (d x q).1, ((b x q).2.mul (d x q).2).congr_deriv (by simp [(b x q).1, (d x q).1, add_comm])⟩⟩
  algebraMap_mem' c := ⟨_, _, isPath_const (S.coords.algebraMap_mem c), fun _ _ => ⟨rfl, hasDerivAt_const ..⟩⟩
  star_mem' := fun ⟨_, _, a, b⟩ => ⟨_, _, isPath_star a, fun x q => ⟨congrArg star (b x q).1, (b x q).2.star⟩⟩

theorem smooth_const (h : f ∈ good S Ω) : (fun _ => f) ∈ smooth S Ω := let ⟨_, m, e⟩ := h; ⟨_, _, isPath_const m, fun x q => ⟨congrFun₂ e x.1 q, hasDerivAt_const ..⟩⟩

theorem smooth_time : (fun (t : ℝ) _ _ => (t : ℂ)) ∈ smooth S Ω := ⟨_, _, isPath_time, fun _ _ => ⟨rfl, (hasDerivAt_id _).ofReal_comp⟩⟩

variable {f : ℝ → I → Ω → ℂ} (h : f ∈ smooth S Ω)
include h

theorem smooth_comp {φ : ℝ → ℝ} {K} (d : ContDiffOn ℝ (⊤ : ℕ∞) φ {0}ᶜ) (k : IsCompact K) (ne : 0 ∉ K) (mem : ∀ (t : unitInterval) i q, (f t i q).re ∈ K) :
    (fun t i q => (φ (f t i q).re : ℂ)) ∈ smooth S Ω := by
  obtain ⟨⟨u, v, path, e⟩, ψ, tame, same⟩ := And.intro h (exists_temperate isOpen_compl_singleton d k (Set.subset_compl_singleton_iff.2 ne))
  refine ⟨_, _, IsPath.comp (f := fun x p => (u x p).re) (f' := fun x p => (v x p).re) (by
    convert (path.add (isPath_star path)).smul 2⁻¹ using 3 <;> simp [Complex.re_eq_add_conj, div_eq_inv_mul, mul_add]) tame, fun x q => ?_⟩
  have near := same _ (mem x.2 x.1 q)
  rw [(e x q).1, near.eq_of_nhds]
  have := ((tame.1.differentiable (by simp) _).hasDerivAt.congr_of_eventuallyEq near.symm).comp (h := fun t => (f t x.1 q).re) x.2.1
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (e x q).2)
  exact ⟨rfl, this.ofReal_comp⟩

theorem good_timed : (fun x : I × unitInterval => f x.2 x.1) ∈ good S.timed Ω := let ⟨_, _, p, e⟩ := h; mem_good p.1 (e · · |>.1)

omit h in
theorem coords_at {u} (m : u ∈ S.timed.coords) (t) : (fun i => u (i, t)) ∈ S.coords := ⟨reals_comap m.1 (·, t), reals_comap m.2 (·, t)⟩

theorem good_at (t : unitInterval) : f t ∈ good S Ω := let ⟨_, _, p, e⟩ := h; mem_good (coords_at p.1 t) fun i q => (e (i, t) q).1

theorem Holds.flows (on : Holds S Ω) {f' : I × unitInterval → Ω → ℂ} (d : ∀ x q, HasDerivAt (f · x.1 q) (f' x q) x.2) :
    (S.greens.a (val S (f 0)), S.greens.a (val S (f 1)), .inl (S.timed.greens.a (val S.timed fun x => f x.2 x.1)) + .inr (S.timed.greens.a (val S.timed f'))) ∈ S.flows := by
  obtain ⟨u, v, p, e⟩ := h
  rw [on.val_eq (f := f 0) (coords_at p.1 0) fun i q => (e (i, 0) q).1, on.val_eq (f := f 1) (coords_at p.1 1) fun i q => (e (i, 1) q).1, val_eq (S := S.timed) on p.1 (e · · |>.1),
    val_eq (S := S.timed) on p.2 fun x q => (e x q).2.unique (d x q)]
  simpa using flows_a p.mem

end FormsAsCovers.Summit.Height.Metric
