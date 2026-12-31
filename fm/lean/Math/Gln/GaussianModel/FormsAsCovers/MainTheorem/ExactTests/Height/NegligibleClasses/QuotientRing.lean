import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.Complexification
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.BoundedFamilies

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
variable {P I : Type} [Divisors P] (S : Scope P I) {u v : I → P → ℝ} {c : I → ℝ} {𝔉 : Filter (I × P)}

def null : Ideal S.normed where
  carrier := {θ | ∀ Δ ∈ growing P, 0 ≤ Δ → Δ ≤ S.Δ → S.Nil fun i => X (Δ (S.l i)) * θ.1 i}
  zero_mem' _ _ _ _ := nil_zero.congr (by simp)
  add_mem' h k Δ a b c := ((h Δ a b c).add (k Δ a b c)).congr (by simp [mul_add])
  smul_mem' x _ h Δ a b c := ((h Δ a b c).mul x.2).congr fun _ _ => congrArg _ (mul_left_comm ..)

variable {S} in
theorem tiny_of_slow {f c : I × P → ℝ} (s : Slow (fun x => S.l x.1) c) (h : ∀ k : ℕ, ∀ᶠ x in 𝔉, 0 < S.z x.2 → f x ≤ c x * (1 / (S.l x.1 + 2) ^ k)) (k : ℕ) :
    ∀ᶠ x in 𝔉, 0 < S.z x.2 → f x ≤ 1 / (S.l x.1 + 2) ^ k :=
  s.elim fun j s => (h (j + k)).mono fun x h p => by grw [h p, le_of_abs_le (s x), pow_add]; field_simp; rfl

variable (𝔉) in
def tiny : Ideal S.reals where
  carrier := {f | ∀ k : ℕ, ∀ᶠ x : I × P in 𝔉, 0 < S.z x.2 → |f.1 x.1 x.2| ≤ 1 / (S.l x.1 + 2) ^ k}
  zero_mem' _ := .of_forall fun _ _ => abs_zero.trans_le (by positivity)
  add_mem' h k := tiny_of_slow (.const 2) fun j => ((h j).and (k j)).mono fun _ x p => (abs_add_le ..).trans ((add_le_add (x.1 p) (x.2 p)).trans (two_mul _).ge)
  smul_mem' f _ h := tiny_of_slow f.2.1.abs fun j => (h j).mono fun _ x p => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (x p) (abs_nonneg _))

abbrev A : Type := ComplexifiedQuotient S.null
abbrev C : Type := ComplexifiedQuotient (S.tiny S.filter)

variable {S} in
def var (h : u ∈ moderate P S.l) : S.normed := ⟨_, normed_X h⟩

variable {S} in
theorem of_congr {θ ξ : S.normed} (h : ∀ i D, (whole P).toChow D (θ.1 i) = (whole P).toChow D (ξ.1 i)) : ComplexifiedQuotient.of S.null θ = ComplexifiedQuotient.of _ ξ :=
  ComplexifiedQuotient.of_eq_of.2 fun _ _ _ _ => nil_zero.congr (by simp [h])

theorem exists_cl : ∃ L : (I → P → ℝ) →ₗ[ℝ] S.A, ∀ {u} h, L u = ComplexifiedQuotient.of _ (var (u := u) h) := by
  obtain ⟨L, e⟩ := LinearMap.exists_extend (p := moderate P S.l) ⟨⟨fun u => ComplexifiedQuotient.of S.null (var u.2), fun u v => by
      rw [← map_add]; exact of_congr fun i _ => by simpa [var] using cls_add (moderate_div u.2 i) (moderate_div v.2 i)⟩,
    fun c u => by dsimp only; rw [← map_smul]; exact of_congr fun i _ => by simpa [var, Algebra.smul_def (A := Tests.Poly P)] using Space.cls_smul c (moderate_div u.2 i)⟩
  exact ⟨L, fun h => LinearMap.congr_fun e ⟨_, h⟩⟩

def cl : (I → P → ℝ) →ₗ[ℝ] S.A := S.exists_cl.choose
def clC (u : I → P → ℂ) : S.A := S.cl (fun i p => (u i p).re) + Complex.I • S.cl fun i p => (u i p).im

theorem exists_scalar : ∃ L : (I → ℝ) →ₗ[ℝ] S.A, ∀ {c} h, L c = ComplexifiedQuotient.of _ ⟨_, normed_slow (c := c) h⟩ := by
  obtain ⟨L, e⟩ := LinearMap.exists_extend (p := ⟨⟨⟨{c | Slow S.l c}, Slow.add⟩, Slow.const 0⟩, fun c _ => (Slow.const c).mul⟩) ((ComplexifiedQuotient.of S.null).toLinearMap ∘ₗ
    ⟨⟨fun c => ⟨_, normed_slow c.2⟩, fun _ _ => Subtype.ext (funext fun _ => map_add ..)⟩, fun _ _ => Subtype.ext (funext fun _ => by simp [MvPolynomial.smul_eq_C_mul])⟩)
  exact ⟨L, fun h => LinearMap.congr_fun e ⟨_, h⟩⟩

def scalar : (I → ℝ) →ₗ[ℝ] S.A := S.exists_scalar.choose

def hom : S.coords →ₐ[ℂ] S.C where
  toFun f := ComplexifiedQuotient.of _ ⟨_, f.2.1⟩ + Complex.I • ComplexifiedQuotient.of _ ⟨_, f.2.2⟩
  map_one' := show ComplexifiedQuotient.of (S.tiny S.filter) 1 + Complex.I • ComplexifiedQuotient.of (S.tiny S.filter) 0 = _ by simp
  map_zero' := show ComplexifiedQuotient.of (S.tiny S.filter) 0 + Complex.I • ComplexifiedQuotient.of (S.tiny S.filter) 0 = _ by simp
  map_mul' _ _ := by simp only [mul_parts, ← map_mul, ← map_sub, ← map_add]; rfl
  map_add' _ _ := by rw [add_add_add_comm, ← smul_add, ← map_add, ← map_add]; rfl
  commutes' c := .trans (congrArg₂ (· + Complex.I • ·) ((ComplexifiedQuotient.of _).commutes c.re) ((ComplexifiedQuotient.of _).commutes c.im)) (algebraMap_parts c).symm

theorem exists_co : ∃ L : (I → P → ℂ) →ₗ[ℂ] S.C, ∀ f : S.coords, L f = S.hom f :=
  (LinearMap.exists_extend (p := S.coords.toSubmodule) S.hom.toLinearMap).imp fun _ e f => LinearMap.congr_fun e f

def co : (I → P → ℂ) →ₗ[ℂ] S.C := S.exists_co.choose

variable {S}
theorem cl_eq (h : u ∈ moderate P S.l) : S.cl u = ComplexifiedQuotient.of _ (var h) := S.exists_cl.choose_spec h
theorem scalar_eq (h : Slow S.l c) : S.scalar c = ComplexifiedQuotient.of _ ⟨_, normed_slow h⟩ := S.exists_scalar.choose_spec h
theorem hom_eq (f : S.coords) : S.hom f = S.co f := (S.exists_co.choose_spec f).symm
theorem co_eq {f} (h : f ∈ S.coords) : S.co f = ComplexifiedQuotient.of _ ⟨_, h.1⟩ + Complex.I • ComplexifiedQuotient.of _ ⟨_, h.2⟩ := (hom_eq ⟨f, h⟩).symm
theorem co_real {f} (h : f ∈ S.reals) : S.co (fun i p => f i p) = ComplexifiedQuotient.of _ ⟨f, h⟩ := (co_eq (coords_real h)).trans (show ComplexifiedQuotient.of (S.tiny S.filter) ⟨f, h⟩ + Complex.I • ComplexifiedQuotient.of (S.tiny S.filter) 0 = _ by simp)
theorem hom_surjective : Function.Surjective S.hom := fun x => let ⟨a, b, e⟩ := ComplexifiedQuotient.exists_eq x; ⟨⟨fun i p => ⟨a.1 i p, b.1 i p⟩, a.2, b.2⟩, e.symm⟩
theorem co_one : S.co 1 = 1 := (hom_eq 1).symm.trans (map_one _)
theorem co_mul {f g} (h : f ∈ S.coords) (k : g ∈ S.coords) : S.co (f * g) = S.co f * S.co g := by simpa only [hom_eq, MulMemClass.coe_mul] using map_mul S.hom ⟨f, h⟩ ⟨g, k⟩
theorem co_star {f} (h : f ∈ S.coords) : S.co (star f) = star (S.co f) := by rw [co_eq h, co_eq (star_mem h), ComplexifiedQuotient.star_eq]; rfl

theorem parts_tiny {f} (h : f ∈ S.coords) : ⟨_, h.1⟩ ∈ S.tiny 𝔉 ∧ ⟨_, h.2⟩ ∈ S.tiny 𝔉 ↔ ∀ k : ℕ, ∀ᶠ x in 𝔉, 0 < S.z x.2 → ‖f x.1 x.2‖ ≤ 1 / (S.l x.1 + 2) ^ k :=
  ⟨fun h => tiny_of_slow (.const 2) fun j => ((h.1 j).and (h.2 j)).mono fun _ x p => (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (x.1 p) (x.2 p)).trans (two_mul _).ge),
    fun h => ⟨fun k => (h k).mono fun _ x p => (Complex.abs_re_le_norm _).trans (x p), fun k => (h k).mono fun _ x p => (Complex.abs_im_le_norm _).trans (x p)⟩⟩

theorem co_eq_zero {f} (h : f ∈ S.coords) : S.co f = 0 ↔ S.Tiny f := by rw [co_eq h, ComplexifiedQuotient.eq_zero_iff]; exact parts_tiny h
theorem scalar_one : S.scalar 1 = 1 := (scalar_eq (.const 1)).trans (map_one _)
theorem scalar_mul {b} (s : Slow S.l b) (t : Slow S.l c) : S.scalar (b * c) = S.scalar b * S.scalar c := by
  rw [scalar_eq s, scalar_eq t, ← map_mul]; exact (scalar_eq (s.mul t)).trans (of_congr fun _ _ => congrArg _ (map_mul ..))

theorem cl_smul (s : Slow S.l c) (h : u ∈ moderate P S.l) : S.cl (fun i => c i • u i) = S.scalar c * S.cl u := by
  rw [scalar_eq s, cl_eq h, cl_eq (moderate_smul s h), ← map_mul]
  exact of_congr fun i _ => (Space.cls_smul _ (moderate_div h i)).trans (by simp [var])

theorem Small.within (s : S.Small u) {Z : I → P → Prop} (h : ∀ i p, Z i p → 0 < S.Δ (S.l i) p ∧ u i p = v i p) (k : ℕ) :
    ∀ᶠ i in Filter.comap S.l atTop, Near.Within S.z S.W {p | 0 < S.piece i p ∧ Z i p} (1 / (S.l i + 2) ^ k) (v i) :=
  eventually_comap.2 <| (eventually_iff.1 (s k)).mono fun _ s i e => (s i e).mono fun _ s p m d => (h i p m.2).2 ▸ (s p m.1 (h i p m.2).1 d).trans_eq (one_div_mul_eq_div ..).symm

theorem cl_small (h : u ∈ moderate P S.l) (s : S.Small u) : S.cl u = 0 := (cl_eq h).trans <| ComplexifiedQuotient.of_eq_zero.2 fun Δ g pos le =>
  nil_small (Z := fun i p => Δ (S.l i) p ≠ 0) (normed_X (moderate_comp g S.l)) (moderate_div h)
    (fun i D w d k => by simpa using prod_null [Δ (S.l i), w] (by simp [d, moderate_div g]) fun p q => by simpa using or_iff_not_imp_left.2 (k p q))
    (s.within fun _ p ne => ⟨((pos _ p).lt_of_ne' ne).trans_le (le _ p), rfl⟩)

theorem cl_mul_small (h : u ∈ moderate P S.l) (k : v ∈ moderate P S.l) (s : S.Small fun i p => if v i p = 0 then 0 else u i p) : S.cl u * S.cl v = 0 := by
  rw [cl_eq h, cl_eq k, ← map_mul]
  exact ComplexifiedQuotient.of_eq_zero.2 fun Δ g pos le => (nil_small (Z := fun i p => Δ (S.l i) p ≠ 0 ∧ v i p ≠ 0) (mul_mem (normed_X (moderate_comp g S.l)) (normed_X k)) (moderate_div h)
    (fun i D w d x => by simpa [mul_assoc] using prod_null [Δ (S.l i), v i, w] (by simp [d, moderate_div g, moderate_div k]) fun p q => by have := x p q; simp; tauto)
    (s.within fun _ p ne => ⟨((pos _ p).lt_of_ne' ne.1).trans_le (le _ p), if_neg ne.2⟩)).congr fun _ _ => congrArg _ (by dsimp [var]; ring)

theorem cl_flat {u : P → ℝ} (d : u ∈ (whole P).Div) {Z : Set P} (sub : ∀ n p, 0 < S.Δ n p → p ∈ Z)
    (h : Near.NearConvex (whole P) S.z S.W Z u) (k : Near.NearConvex (whole P) S.z S.W Z (-u)) : S.cl (fun _ => u) = 0 :=
  (cl_eq (moderate_const d)).trans <| ComplexifiedQuotient.of_eq_zero.2 fun _ g pos le => nil_of_tame fun _ _ => eventually_flat S.isBand_whole (moderate_div g _) (pos _) d
    (h.congr fun p q => ⟨sub _ p (lt_of_lt_of_le q (le _ p)), rfl⟩) (k.congr fun p q => ⟨sub _ p (lt_of_lt_of_le q (le _ p)), rfl⟩)

theorem eq_zero_of_bot (h : S.filter = ⊥) (x : S.A) : x = 0 := by
  suffices ComplexifiedQuotient.of S.null 1 = 0 by simpa using congr(x * $this)
  refine ComplexifiedQuotient.of_eq_zero.2 fun Δ g pos le => (nil_small (Z := fun _ _ => True) (one_mem _) (fun i => moderate_div g (S.l i))
    (fun i D w d k => by simpa using prod_null [w] (by simpa) fun p q => by simpa [eq_comm] using k p q) fun k => eventually_comap.2 ?_).congr (by simp)
  refine (eventually_iff.1 (eventually_false_iff_eq_bot.2 h)).mono fun _ h i e => (h i e).mono fun _ h p m d => ?_
  have := S.z_nonneg p
  exact (abs_of_nonneg (pos _ p)).trans_le (((le _ p).trans (not_lt.1 (h p m.1 · d))).trans (by positivity))

variable (S) in
def green : S.C →ₗ[ℂ] S.A := ComplexifiedQuotient.lift (S.cl ∘ₗ LinearMap.mulLeft ℝ (fun _ => S.z) ∘ₗ S.reals.val.toLinearMap) fun f h => cl_small f.2.2.1 fun k => (h k).mono fun x h => by
  obtain e | p := (S.z_nonneg x.2).eq_or_lt
  · simp [← e]
  · change |S.z x.2 * f.1 x.1 x.2| ≤ _
    grw [abs_mul, h p, abs_of_pos p, mul_one_div]

theorem green_of (f) : S.green (ComplexifiedQuotient.of _ f) = S.cl fun i => S.z * f.1 i := ComplexifiedQuotient.lift_of ..

end Scope
end FormsAsCovers.Summit.Height
