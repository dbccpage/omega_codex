import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.Points.Topology

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function
variable {k : Type} [Field k] {X : Variety k}

theorem mul_mem_deg_of_add_eq {G A : Type} [AddCommGroup G] [CommRing A] [Algebra k A] {deg : G → Submodule k A} [SetLike.GradedMonoid deg] {g h l : G} {a b : A}
    (ha : a ∈ deg g) (hb : b ∈ deg h) (e : g + h = l := by first | rfl | abel | module) : a * b ∈ deg l := e ▸ SetLike.mul_mem_graded ha hb

theorem mem_deg_of_eq {G A : Type} [CommRing A] [Algebra k A] {deg : G → Submodule k A} {g l : G} {a : A}
    (ha : a ∈ deg g) (e : g = l := by first | rfl | abel | module) : a ∈ deg l := e ▸ ha

theorem exists_algHom {G A Λ : Type} [AddCommGroup G] [DecidableEq G] [CommRing A] [Algebra k A] (deg : G → Submodule k A) [GradedAlgebra deg]
    [CommRing Λ] [Algebra k Λ] (u : ∀ g, deg g →ₗ[k] Λ) (one : u 0 ⟨1, SetLike.one_mem_graded _⟩ = 1)
    (mul : ∀ g h (a : deg g) (b : deg h), u (g + h) ⟨a * b, mul_mem_deg_of_add_eq a.2 b.2⟩ = u g a * u h b) : ∃ φ : A →ₐ[k] Λ, ∀ {g a} (h : a ∈ deg g), φ a = u g ⟨a, h⟩ :=
  ⟨(DirectSum.toAlgebra k (fun g => deg g) u one (mul _ _)).comp (DirectSum.decomposeAlgEquiv deg).toAlgHom, fun h => by
    simp [DirectSum.decompose_of_mem deg h, DirectSum.toAlgebra]; exact DirectSum.toSemiring_of ..⟩

theorem exists_ringHom {G A Λ : Type} [AddCommGroup G] [DecidableEq G] [CommRing A] [Algebra k A] (deg : G → Submodule k A) [GradedAlgebra deg]
    [CommRing Λ] (u : G → A → Λ) (one : u 0 1 = 1) (add : ∀ g, ∀ a ∈ deg g, ∀ b ∈ deg g, u g (a + b) = u g a + u g b)
    (mul : ∀ g h, ∀ a ∈ deg g, ∀ b ∈ deg h, u (g + h) (a * b) = u g a * u h b) : ∃ φ : A →+* Λ, ∀ {g a}, a ∈ deg g → φ a = u g a := by
  let φ := DirectSum.toSemiring (A := fun g => deg g) (fun g => AddMonoidHom.mk' (fun a : deg g => u g a) fun a b => add g a a.2 b b.2) one
    fun {g h} a b => mul g h a a.2 b b.2
  exact ⟨φ.comp (DirectSum.decomposeRingEquiv deg).toRingHom, fun h => (congrArg φ (DirectSum.decompose_of_mem deg h)).trans (by unfold φ; exact DirectSum.toSemiring_of ..)⟩

theorem exists_scale {G A Λ : Type} [AddCommGroup G] [DecidableEq G] [CommRing A] [Algebra k A] (deg : G → Submodule k A) [GradedAlgebra deg]
    [CommRing Λ] (φ : A →+* Λ) (χ : G → Λ) (one : χ 0 = 1) (mul : ∀ g h, ∀ a ∈ deg g, ∀ b ∈ deg h, a ≠ 0 → b ≠ 0 → χ (g + h) = χ g * χ h) :
    ∃ ψ : A →+* Λ, ∀ {g a}, a ∈ deg g → ψ a = χ g * φ a := by
  let _ := (φ.comp (algebraMap k A)).toAlgebra
  obtain ⟨ψ, e⟩ := exists_algHom deg (fun g => χ g • (AlgHom.mk φ fun _ => rfl).toLinearMap ∘ₗ (deg g).subtype) (by simpa) fun g h a b => by
    change χ _ * φ (a * b) = χ g * φ a * (χ h * φ b)
    by_cases p : a.1 = 0; · simp [p]
    by_cases q : b.1 = 0; · simp [q]
    rw [mul g h a a.2 b b.2 p q, map_mul]; ring
  exact ⟨ψ, e⟩

theorem exists_extension {A B Λ : Type} [CommRing A] [CommRing B] [CommRing Λ] (i : A →+* B) (φ : A →+* Λ) (ker : ∀ a, i a = 0 → φ a = 0)
    (den : ∀ f, ∃ s a, IsUnit (φ s) ∧ i s * f = i a) : ∃ ψ : B →+* Λ, ∀ a, ψ (i a) = φ a := by
  have (f : B) : ∃ z : Λ, ∀ b a, i b * f = i a → φ b * z = φ a := by
    obtain ⟨s, c, u, e⟩ := den f
    obtain ⟨z, hz⟩ := u.dvd (a := φ c)
    refine ⟨z, fun b a q => u.mul_left_cancel ?_⟩
    rw [mul_left_comm, ← hz]
    simpa [sub_eq_zero] using ker (b * c - s * a) (by simp only [map_mul, map_sub, ← e, ← q]; ring)
  choose ψ e using this
  have base (a) : ψ (i a) = φ a := by simpa using e (i a) 1 a (by simp)
  refine ⟨.mk' ⟨⟨ψ, by simpa using base 1⟩, fun f v => ?_⟩ fun f v => ?_, base⟩ <;>
    obtain ⟨⟨s, a, hs, p⟩, t, b, ht, q⟩ := And.intro (den f) (den v) <;>
    refine (show IsUnit (φ (s * t)) from map_mul φ s t ▸ hs.mul ht).mul_left_cancel ?_
  · refine (e _ _ (a * b) ?_).trans ?_ <;> simp only [map_mul, ← p, ← q, ← e _ _ _ p, ← e _ _ _ q] <;> ring
  · refine (e _ _ (a * t + s * b) ?_).trans ?_ <;>
      simp only [map_mul, map_add, ← p, ← q, ← e _ _ _ p, ← e _ _ _ q, MonoidHom.coe_mk, OneHom.coe_mk] <;> ring

theorem mem_of_mul [IsDomain X.A] {g h : X.G} {s a : X.A} (hs : s ∈ X.deg h) (n : s ≠ 0) (e : s * a ∈ X.deg (h + g)) : a ∈ X.deg g :=
  X.O.mem_iff_proj.2 (mul_left_cancel₀ n ((X.O.proj_add_smul hs g a).symm.trans (X.O.proj_of_mem e)))

theorem ne_zero_of_notMem {A : Type} [CommRing A] {I : Ideal A} {a : A} (h : a ∉ I) : a ≠ 0 := fun e => h (e ▸ I.zero_mem)

theorem mem_radical_of_forms {J : Ideal X.A} {t s : X.A} (h : ∀ x : X.Point, t ∉ x.ideal → ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val ∈ J) (hs : s ∈ X.irr) :
    t * s ∈ J.radical := by
  refine Ideal.radical_mono (core_le (X := X)) ((zeros_subset_iff (J := .span {t})).1 (fun x hx => ?_) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hs))
  refine (Ideal.span_singleton_le_iff_mem _).2 (by_contra fun n => ?_)
  obtain ⟨s, a, b⟩ := h x n
  exact a (hx ((mem_core s.mem).2 b))

variable [IsDomain X.A] (θ : X.Form)

namespace Sat
variable (X) in
def forms : Submonoid X.A where
  carrier := {a | a ≠ 0 ∧ ∃ g, a ∈ X.deg g}
  one_mem' := ⟨one_ne_zero, 0, X.one_mem⟩
  mul_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨mul_ne_zero a c, _, X.mul_mem b d rfl⟩

def alg : Subalgebra X.A (Localization (forms X)) where
  carrier := {f | ∀ x : X.Point, θ.val ∉ x.ideal → ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ a : X.A, algebraMap _ _ s.val * f = algebraMap _ _ a}
  algebraMap_mem' a x _ := ⟨1, x.ideal.one_notMem, a, by simp⟩
  mul_mem' p q x h := by
    obtain ⟨⟨s, hs, a, e⟩, t, ht, b, f⟩ := And.intro (p x h) (q x h)
    exact ⟨s * t, x.isPrime.mul_notMem hs ht, a * b, by simp only [Form.val_mul, map_mul, ← e, ← f]; ring⟩
  add_mem' p q x h := by
    obtain ⟨⟨s, hs, a, e⟩, t, ht, b, f⟩ := And.intro (p x h) (q x h)
    exact ⟨s * t, x.isPrime.mul_notMem hs ht, a * t.val + s.val * b, by simp only [Form.val_mul, map_mul, map_add, ← e, ← f]; ring⟩
end Sat

def Sat : Type := Sat.alg θ

namespace Sat
instance instCommRing : CommRing (Sat θ) := inferInstanceAs (CommRing (alg θ))
instance : Algebra X.A (Sat θ) := inferInstanceAs (Algebra X.A (alg θ))
instance instAlgebra : Algebra k (Sat θ) := inferInstanceAs (Algebra k (alg θ))
instance : IsScalarTower k X.A (Sat θ) := inferInstanceAs (IsScalarTower k X.A (alg θ))

theorem forms_le : forms X ≤ nonZeroDivisors X.A := fun _ h => mem_nonZeroDivisors_of_ne_zero h.1

instance instIsDomain : IsDomain (Sat θ) := have := IsLocalization.isDomain_localization (forms_le (X := X)); inferInstanceAs (IsDomain (alg θ))

def of : X.A →ₐ[k] Sat θ := IsScalarTower.toAlgHom ..

theorem of_injective : Injective (of θ) := fun _ _ e => IsLocalization.injective (Localization (forms X)) forms_le (congrArg Subtype.val e)

variable {θ} {f v : Sat θ} {a b : X.A} {g h : X.G} {x : X.Point}

theorem of_ne (h : a ≠ 0) : of θ a ≠ 0 := (map_ne_zero_iff _ (of_injective θ)).2 h

theorem exists_frac (f : Sat θ) : ∃ s : X.Form, s.val ≠ 0 ∧ ∃ a, of θ s.val * f = of θ a := by
  obtain ⟨⟨a, s, n, g, h⟩, e⟩ := IsLocalization.surj (forms X) f.1
  exact ⟨⟨g, s, h⟩, n, a, Subtype.ext ((mul_comm ..).trans e)⟩

theorem exists_den (f : Sat θ) (h : θ.val ∉ x.ideal) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ a, of θ s.val * f = of θ a :=
  let ⟨s, hs, a, e⟩ := f.2 x h; ⟨s, hs, a, Subtype.ext e⟩

theorem of_dvd (hb : b ∈ X.deg g) (n : b ≠ 0) (h : ∀ x : X.Point, θ.val ∉ x.ideal → ∃ s : X.Form, s.val ∉ x.ideal ∧ b ∣ s.val * a) : of θ b ∣ of θ a := by
  let b' : forms X := ⟨b, n, g, hb⟩
  refine ⟨⟨IsLocalization.mk' _ a b', fun x hx => ?_⟩, Subtype.ext (IsLocalization.mk'_spec' _ a b').symm⟩
  obtain ⟨s, hs, c, e⟩ := h x hx
  exact ⟨s, hs, c, by rw [IsLocalization.mul_mk'_eq_mk'_of_mul, e]; exact IsLocalization.mk'_mul_cancel_left c b'⟩

attribute [irreducible] of

variable (θ) in
def deg (g : X.G) : Submodule k (Sat θ) where
  carrier := {f | ∃ s : X.Form, s.val ≠ 0 ∧ ∃ a ∈ X.deg (s.deg + g), of θ s.val * f = of θ a}
  zero_mem' := ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨s, hs, a, ha, e⟩ ⟨t, ht, b, hb, f⟩ => ⟨s * t, mul_ne_zero hs ht, a * t.val + s.val * b,
    add_mem (X.mul_mem ha t.mem (add_right_comm ..)) (X.mul_mem s.mem hb (add_assoc ..).symm), by simp only [Form.val_mul, map_mul, map_add, ← e, ← f]; ring⟩
  smul_mem' c _ := fun ⟨s, hs, a, ha, e⟩ => ⟨s, hs, c • a, Submodule.smul_mem _ c ha, by rw [map_smul, ← e, mul_smul_comm]⟩

theorem of_mem (h : a ∈ X.deg g) : of θ a ∈ deg θ g := ⟨1, one_ne_zero, a, by simpa, by simp⟩

instance : SetLike.GradedMonoid (deg θ) where
  one_mem := map_one (of θ) ▸ of_mem X.one_mem
  mul_mem _ _ _ _ := fun ⟨s, hs, a, ha, e⟩ ⟨t, ht, b, hb, f⟩ =>
    ⟨s * t, mul_ne_zero hs ht, a * b, X.mul_mem ha hb (add_add_add_comm ..), by simp only [Form.val_mul, map_mul, ← e, ← f]; ring⟩

@[simp] theorem of_mem_iff : of θ a ∈ deg θ g ↔ a ∈ X.deg g :=
  ⟨fun ⟨s, hs, _, hb, e⟩ => mem_of_mul s.mem hs (of_injective θ ((map_mul ..).trans e) ▸ hb), of_mem⟩

theorem num_mem (hb : b ∈ X.deg h) (hf : f ∈ deg θ g) (e : of θ b * f = of θ a) : a ∈ X.deg (h + g) := of_mem_iff.1 (e ▸ mul_mem_deg_of_add_eq (of_mem hb) hf)

theorem isInternal : DirectSum.IsInternal (deg θ) := by
  classical
  refine isInternal_of_sum (fun S hS f => ?_) fun t x hx e g hg => ?_
  · obtain ⟨s, n, a, e⟩ := exists_frac f
    have (g : X.G) : of θ s.val ∣ of θ (X.O.proj g a) := of_dvd s.mem n fun x hx => by
      obtain ⟨t, ht, b, q⟩ := exists_den f hx
      have : t.val * a = s.val * b := of_injective θ (by simp only [map_mul, ← e, ← q]; ring)
      exact ⟨t, ht, _, (X.O.proj_add_smul t.mem g a).symm.trans ((congrArg _ this).trans (X.O.proj_smul s.mem _ b))⟩
    choose u hu using this
    rw [show f = ∑ g ∈ X.O.degrees a, u g from mul_left_cancel₀ (of_ne n) (by simp only [e, Finset.mul_sum, ← hu, ← map_sum]; rw [X.O.sum_proj])]
    exact sum_mem fun g _ => hS (g - s.deg) _ ⟨s, n, _, by simpa using X.O.proj_mem g a, (hu g).symm⟩
  · choose s n a q using fun g => exists_frac (x g)
    have (g) (hg : g ∈ t) : ∃ b, of θ (∏ g ∈ t, s g).val * x g = of θ b := by
      obtain ⟨c, e⟩ := t.dvd_prod_of_mem s hg
      exact ⟨c.val * a g, by simp only [e, Form.val_mul, map_mul, ← q]; ring⟩
    choose! b hb using this
    have z : b g = 0 := X.O.mem_of_sum_mem (S := ⊥) (add_right_injective _) (fun g h => num_mem (Form.mem _) (hx g h) (hb g h))
      (of_injective θ (by rw [map_sum, ← Finset.sum_congr rfl hb, ← Finset.mul_sum, e]; simp)) hg
    exact (mul_eq_zero.1 ((hb g hg).trans (by simp [z]))).resolve_left (of_ne (by simp [Finset.prod_ne_zero_iff, n]))

instance : GradedAlgebra (deg θ) := gradedOf ⟨inferInstance, isInternal⟩

variable (θ) in
@[instance_reducible] def variety : Variety k where
  G := X.G
  A := Sat θ
  deg := deg θ
  irr := X.irr.map (of θ).toRingHom * .span {of θ θ.val}
  irr_fg := (X.irr_fg.map _).mul (Submodule.fg_span_singleton (R := Sat θ) (of θ θ.val))
  irr_homog := .mul (X.isHomogeneous_map _ id fun _ _ => of_mem) (Ideal.homogeneous_span _ _ fun _ h => ⟨_, h ▸ of_mem θ.mem⟩)

protected theorem mem_of_mul (hv : v ∈ deg θ h) (n : v ≠ 0) (e : v * f ∈ deg θ (h + g)) : f ∈ deg θ g :=
  @mem_of_mul k _ (variety θ) (inferInstanceAs (IsDomain (Sat θ))) g h v f hv n e

theorem dvd_of_local (hb : b ∈ X.deg g) (n : b ≠ 0) (h : ∀ x : X.Point, θ.val ∉ x.ideal → ∃ s : X.Form, s.val ∉ x.ideal ∧ of θ b ∣ of θ s.val * f) : of θ b ∣ f := by
  obtain ⟨s, hs, a, e⟩ := exists_frac f
  rw [← mul_dvd_mul_iff_left (of_ne hs), e, ← map_mul]
  refine of_dvd (X.mul_mem s.mem hb rfl) (mul_ne_zero hs n) fun x hx => ?_
  obtain ⟨t, ht, u, q⟩ := h x hx
  obtain ⟨r, hr, c, p⟩ := exists_den u hx
  refine ⟨t * r, x.isPrime.mul_notMem ht hr, c, of_injective θ ?_⟩
  simp only [Form.val_mul, map_mul, ← e, ← p]
  linear_combination of θ r.val * of θ s.val * q

theorem exists_pow (f : Sat θ) (hb : b ∈ X.irr) : ∃ (n : ℕ) (a : X.A), of θ ((θ.val * b) ^ n) * f = of θ a :=
  mem_radical_of_forms (J := ⟨⟨⟨{s | ∃ a, of θ s * f = of θ a}, fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by simp [add_mul, p, q]⟩⟩, 0, by simp⟩,
    fun c _ ⟨a, p⟩ => ⟨c * a, by simp [mul_assoc, p]⟩⟩) (fun _ => exists_den f) hb

theorem isUnit_of (n : θ.val ≠ 0) : IsUnit (of θ θ.val) :=
  isUnit_of_dvd_one (map_one (of θ) ▸ of_dvd θ.mem n fun _ h => ⟨θ, h, by simp⟩)

variable (θ x) in
def ideal : Ideal (Sat θ) where
  carrier := {f | ∀ s a, of θ s * f = of θ a → θ.val * a ∈ x.ideal}
  zero_mem' s a e := by simp [show a = 0 from of_injective θ (by simp [← e])]
  add_mem' {f v} p q s a e := x.isPrime.mul_mem_iff_mem_or_mem.2 <| or_iff_not_imp_left.2 fun h => by
    obtain ⟨t, ht, b, r⟩ := exists_den f h
    have := add_mem (q (s * t.val) (t.val * a - s * b) (by simp only [map_mul, map_sub, ← e, ← r]; ring)) (x.ideal.mul_mem_left s (p _ _ r))
    exact (x.isPrime.mem_or_mem (by convert this using 1; ring)).resolve_left (x.isPrime.mul_notMem h ht)
  smul_mem' v f p s a e := x.isPrime.mul_mem_iff_mem_or_mem.2 <| or_iff_not_imp_left.2 fun h => by
    obtain ⟨t, ht, b, r⟩ := exists_den v h
    have := p (s * b) (t.val * a) (by simp only [map_mul, ← e, ← r, smul_eq_mul]; ring)
    exact (x.isPrime.mem_or_mem (mul_assoc _ _ a ▸ this)).resolve_left (x.isPrime.mul_notMem h ht)

theorem mem_ideal (h : θ.val ∉ x.ideal) (hb : b ∉ x.ideal) (e : of θ b * f = of θ a) : f ∈ ideal θ x ↔ a ∈ x.ideal := by
  refine ⟨fun p => (x.isPrime.mem_or_mem (p _ _ e)).resolve_left h, fun p s c q => x.ideal.mul_mem_left _ ((x.isPrime.mem_or_mem ?_).resolve_left hb)⟩
  rw [show b * c = s * a from of_injective θ (by simp only [map_mul, ← e, ← q]; ring)]
  exact x.ideal.mul_mem_left _ p

theorem of_mem_ideal (h : θ.val ∉ x.ideal) : of θ a ∈ ideal θ x ↔ a ∈ x.ideal := mem_ideal h x.ideal.one_notMem (by simp)

theorem isPrime (h : θ.val ∉ x.ideal) : (ideal θ x).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 (map_one (of θ) ▸ mt (of_mem_ideal h).1 x.ideal.one_notMem), fun {f v} m => ?_⟩
  obtain ⟨⟨s, hs, a, e⟩, t, ht, b, q⟩ := And.intro (exists_den f h) (exists_den v h)
  rw [mem_ideal h hs e, mem_ideal h ht q]
  exact x.isPrime.mem_or_mem ((mem_ideal h (x.isPrime.mul_notMem hs ht) (by simp only [map_mul, ← e, ← q]; ring)).1 m)

instance : (ideal 1 x).IsPrime := isPrime x.ideal.one_notMem

@[simp] theorem of_mem_one : of (1 : X.Form) a ∈ ideal 1 x ↔ a ∈ x.ideal := of_mem_ideal x.ideal.one_notMem

theorem ideal_mono {y : X.Point} (h : x ≤ y) : ideal θ x ≤ ideal θ y := fun _ p s a e => h (p s a e)

theorem mem_of_sum_mem (h : θ.val ∉ x.ideal) {ι : Type} {e : ι → X.G} (he : Injective e) {t : Finset ι} {f : ι → Sat θ} (hf : ∀ i ∈ t, f i ∈ deg θ (e i))
    (m : ∑ i ∈ t, f i ∈ ideal θ x) {i : ι} (hi : i ∈ t) : f i ∈ ideal θ x := by
  choose s n a q using fun i => exists_den (f i) h
  have (i : ι) (hi : i ∈ t) : ∃ b, of θ (∏ i ∈ t, s i).val * f i = of θ b := by
    obtain ⟨c, e⟩ := t.dvd_prod_of_mem s hi
    exact ⟨c.val * a i, by simp only [e, Form.val_mul, map_mul, ← q]; ring⟩
  choose! b hb using this
  have n : (∏ i ∈ t, s i).val ∉ x.ideal := by simp [Ideal.IsPrime.prod_mem_iff, n]
  exact (mem_ideal h n (hb i hi)).2 (X.O.mem_of_sum_mem (S := x.ideal) ((add_right_injective _).comp he) (fun i h => num_mem (Form.mem _) (hf i h) (hb i h))
    ((mem_ideal h n (by rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl hb])).1 m) hi)

end Sat
end ArthurParameters.Cut
