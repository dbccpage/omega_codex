import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Span

variable {A R V : Type} [CommRing A] [CommRing R] [AddCommGroup V] [Module A V] {σ : Fin 3 → A →+* R}
  {P : Ideal A} {F : V → V → V → R} {N : Submodule R (V → V → V → R)}

def pullback (f : Module.End A V) (F : V → V → V → R) : V → V → V → R := fun u v w => F (f u) (f v) (f w)

def slot (i : Fin 3) (f : Module.End A V) (F : V → V → V → R) : V → V → V → R := fun u v w =>
  ![F (f u) v w, F u (f v) w, F u v (f w)] i

theorem IsTrilinear.pullback (hF : IsTrilinear σ F) (f : Module.End A V) : IsTrilinear σ (pullback f F) := by
  cases hF
  constructor <;> simp [Span.pullback, *]

theorem IsTrilinear.slot_smul (hF : IsTrilinear σ F) (i : Fin 3) (a : A) (f : Module.End A V) :
    slot i (a • f) F = σ i a • slot i f F := by
  ext
  fin_cases i
  exacts [hF.smul₀ .., hF.smul₁ .., hF.smul₂ ..]

theorem IsTrilinear.of_smul [IsDomain R] {r : R} (hr : r ≠ 0) (hF : IsTrilinear σ (r • F)) :
    IsTrilinear σ F := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hF
  simp only [Pi.smul_apply, smul_eq_mul] at *
  constructor <;> intros <;> apply mul_left_cancel₀ hr <;> simp only [h₁, h₂, h₃, h₄, h₅, h₆] <;> ring

theorem IsTrilinear.map_sum (hF : IsTrilinear σ F) {n : ℕ} (u v w : Fin n → V) :
    F (∑ k, u k) (∑ k, v k) (∑ k, w k) = ∑ k : Fin n × Fin n × Fin n, F (u k.1) (v k.2.1) (w k.2.2) := by
  have key (f : V → R) (hf : ∀ x y, f (x + y) = f x + f y) (x : Fin n → V) :
      f (∑ k, x k) = ∑ k, f (x k) := _root_.map_sum (AddMonoidHom.mk' f hf) _ _
  simp only [Fintype.sum_prod_type]
  refine (key (F · _ _) (fun _ _ => hF.add₀ ..) u).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (key (F _ · _) (fun _ _ => hF.add₁ ..) v).trans
    (Finset.sum_congr rfl fun j _ => key _ (hF.add₂ _ _) w)

def slotAlgebra (hN : N ≤ trilinearForms σ V) (i : Fin 3) : Subalgebra A (Module.End A V) where
  carrier := {f | ∀ F ∈ N, slot i f F ∈ N}
  mul_mem' hf hf' F hF := by
    have := hf' _ (hf F hF)
    fin_cases i <;> exact this
  add_mem' hf hf' F hF := by
    convert N.add_mem (hf F hF) (hf' F hF)
    ext
    fin_cases i
    exacts [(hN hF).add₀ .., (hN hF).add₁ .., (hN hF).add₂ ..]
  algebraMap_mem' a F hF := by
    rw [Algebra.algebraMap_eq_smul_one, IsTrilinear.slot_smul (hN hF)]
    fin_cases i <;> exact N.smul_mem _ hF

theorem IsTrilinear.sum_slot (hF : IsTrilinear σ F) (a : A) (f : Module.End A V) (i : Fin 3) :
    (2 * 6 : R) • (σ i a • slot i f F + σ (i + 1) a • slot (i + 1) f F + σ (i + 2) a • slot (i + 2) f F) =
      (8 : R) • (Span.pullback (1 + ((1 : ℤ) * a) • f) F - Span.pullback (1 + ((-1 : ℤ) * a) • f) F) -
        (Span.pullback (1 + ((2 : ℤ) * a) • f) F - Span.pullback (1 + ((-2 : ℤ) * a) • f) F) := by
  ext u v w
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Span.pullback, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.smul_apply, hF.add₀, hF.add₁, hF.add₂, hF.smul₀, hF.smul₁, hF.smul₂,
    map_mul, map_intCast, smul_eq_mul]
  fin_cases i <;> simp [slot] <;> ring

def saturation [IsDomain R] (N : Submodule R (V → V → V → R)) : Submodule R (V → V → V → R) where
  carrier := {F | ∃ r : R, r ≠ 0 ∧ r • F ∈ N}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨r, hr, h⟩ ⟨r', hr', h'⟩ => ⟨r * r', mul_ne_zero hr hr', by
    convert N.add_mem (N.smul_mem r' h) (N.smul_mem r h') using 1
    module⟩
  smul_mem' c F := fun ⟨r, hr, h⟩ => ⟨r, hr, smul_comm c r F ▸ N.smul_mem c h⟩

omit [AddCommGroup V] in
theorem mem_saturation_of_smul [IsDomain R] {r : R} (hr : r ≠ 0) (h : r • F ∈ saturation N) :
    F ∈ saturation N :=
  let ⟨r', hr', h⟩ := h
  ⟨r' * r, mul_ne_zero hr' hr, mul_smul r' r F ▸ h⟩

variable (V P) in
structure IsotropicForm where
  conj : A →+* A
  conj_conj : ∀ a, conj (conj a) = a
  conj_mem : ∀ a ∈ P, conj a ∈ P
  form : V →+ V →+ A
  smul_left : ∀ (a : A) v w, form (a • v) w = a * form v w
  skew : ∀ v w, form w v = -conj (form v w)
  frame : ∃ d ∉ P, ∃ (n : ℕ) (x y : Fin n → V), ∀ v, d • v = ∑ k, form v (x k) • y k
  isotropic : ∃ u w, form u u = 0 ∧ form w u ∉ P

namespace IsotropicForm

variable (B : IsotropicForm V P) {u w : V} {a z : A}

theorem smul_right (a : A) (v w : V) : B.form v (a • w) = B.conj a * B.form v w := by
  rw [B.skew, B.smul_left, B.skew w v, map_mul, mul_neg]

theorem conj_form (v w : V) : B.conj (B.form v w) = -B.form w v := by rw [B.skew v w, neg_neg]

theorem conj_notMem (h : a ∉ P) : B.conj a ∉ P := fun h' => h (B.conj_conj a ▸ B.conj_mem _ h')

theorem form_notMem (h : B.form w u ∉ P) : B.form u w ∉ P := by
  simpa [B.conj_form] using B.conj_notMem h

@[simps]
def dual (u : V) : Module.Dual A V where
  toFun v := B.form v u
  map_add' := by simp
  map_smul' _ _ := B.smul_left ..

def rankOne (u v : V) : Module.End A V := (B.dual u).smulRight v

@[simp]
theorem rankOne_apply (u v x : V) : B.rankOne u v x = B.form x u • v := rfl

def transvection (a : A) (u : V) : Module.End A V := 1 + a • B.rankOne u u

theorem transvection_apply (a : A) (u v : V) : B.transvection a u v = v + (a * B.form v u) • u := by
  simp [transvection, mul_smul]

theorem form_transvection (ha : B.conj a = a) (hu : B.form u u = 0) (v w : V) :
    B.form (B.transvection a u v) (B.transvection a u w) = B.form v w := by
  simp [transvection_apply, B.smul_left, B.smul_right, B.conj_form, ha, hu]
  ring

theorem induction_isotropic [hP : P.IsPrime] (h2 : 2 ∉ P) (hu : B.form u u = 0) (hw : B.form w u ∉ P)
    {Q : V → Prop} (sub : ∀ v v', Q v → Q v' → Q (v - v')) (smul : ∀ (a : A) v, Q v → Q (a • v))
    (cancel : ∀ a ∉ P, ∀ v, Q (a • v) → Q v) (self : Q u)
    (other : ∀ v, B.form v v = 0 → B.form u v ∉ P → Q v) (v : V) : Q v := by
  have key (v) (hv : B.form v u ∉ P) : Q v := by
    have hc := hP.mul_notMem h2 (B.form_notMem hv)
    have : Q ((2 * B.form u v) • v - B.form v v • u) := by
      refine other _ ?_ (B.form_notMem ?_)
      · simp [B.smul_left, B.smul_right, B.conj_form, hu, map_ofNat]
        ring
      · simpa [B.smul_left, hu] using hP.mul_notMem hc hv
    exact cancel _ hc _ (by simpa using sub _ _ this (smul (-B.form v v) _ self))
  by_cases hv : B.form v u ∈ P
  · simpa using sub _ _ (key (v + w) (by simpa [P.add_mem_iff_right hv] using hw)) (key w hw)
  · exact key v hv

theorem rankOne_mem [P.IsPrime] (h2 : 2 ∉ P) {S : Subalgebra A (Module.End A V)}
    (cancel : ∀ a ∉ P, ∀ f, a • f ∈ S → f ∈ S) (h : ∀ u, B.form u u = 0 → B.rankOne u u ∈ S) (x y : V) :
    B.rankOne x y ∈ S := by
  have left (a : A) (x y) : B.rankOne (a • x) y = B.conj a • B.rankOne x y := by
    ext; simp [B.smul_right, mul_smul]
  have right (a : A) (x y) : B.rankOne x (a • y) = a • B.rankOne x y := by ext; exact smul_comm _ a y
  have key (u w) (hu : B.form u u = 0) (hw : B.form w u ∉ P) : B.rankOne u y ∈ S := by
    refine B.induction_isotropic (Q := (B.rankOne u · ∈ S)) h2 hu hw (fun v v' hv hv' => ?_)
      (fun a v hv => right .. ▸ S.smul_mem hv a) (fun a ha v hv => cancel a ha _ (right .. ▸ hv)) (h u hu)
      (fun v hv huv => cancel _ huv _ ?_) y
    · convert S.sub_mem hv hv'
      ext; simp [smul_sub]
    · convert S.mul_mem (h v hv) (h u hu)
      ext; simp [smul_smul, mul_comm]
  obtain ⟨u, w, hu, hw⟩ := B.isotropic
  refine B.induction_isotropic (Q := (B.rankOne · y ∈ S)) h2 hu hw (fun v v' hv hv' => ?_)
    (fun a v hv => left .. ▸ S.smul_mem hv _) (fun a ha v hv => cancel _ (B.conj_notMem ha) _ (left .. ▸ hv))
    (key u w hu hw) (key · u) x
  convert S.sub_mem hv hv'
  ext; simp [sub_smul]

variable (σ) in
def product (x y z : V) : V → V → V → R := fun u v w =>
  σ 0 (B.form u x) * σ 1 (B.form v y) * σ 2 (B.form w z)

theorem isTrilinear_product (x y z : V) : IsTrilinear σ (B.product σ x y z) := by
  constructor <;> intros <;> simp [product, B.smul_left] <;> ring

variable (σ z) in
structure Separates : Prop where
  map_eq_zero : ∀ i a, σ i a = 0 ↔ a ∈ P
  six_ne_zero : (6 : R) ≠ 0
  conj_eq : B.conj z = z
  notMem : z ∉ P
  injective : Function.Injective (σ · z)

namespace Separates

variable {B} (h : B.Separates σ z)
include h

theorem map_ne_zero (i : Fin 3) (ha : a ∉ P) : σ i a ≠ 0 := mt (h.map_eq_zero i a).1 ha

variable [IsDomain R] [P.IsPrime]

theorem exists_smul_mem (hN : N ≤ trilinearForms σ V) (h0 : N ≠ ⊥) (j : ℕ)
    (hs : ∀ a u, B.conj a = a → z ^ j ∣ a → B.form u u = 0 → ∀ F ∈ N, pullback (B.transvection a u) F ∈ N) :
    ∃ r : R, r ≠ 0 ∧ ∀ F, IsTrilinear σ F → r • F ∈ N := by
  have h2 : (2 : R) ≠ 0 := fun h2 => h.six_ne_zero (by linear_combination 3 * h2)
  have hN' : saturation N ≤ trilinearForms σ V := fun F ⟨r, hr, hF⟩ => IsTrilinear.of_smul hr (hN hF)
  have slots (i x y) : B.rankOne x y ∈ slotAlgebra hN' i := by
    refine B.rankOne_mem (S := slotAlgebra hN' i) (by rwa [← h.map_eq_zero 0, map_ofNat])
      (fun a ha f hf F hF => ?_) (fun u hu F hF => ?_) x y
    · exact mem_saturation_of_smul (h.map_ne_zero i ha) (IsTrilinear.slot_smul (hN' hF) i a f ▸ hf F hF)
    have pull (n : ℕ) (t : ℤ) : pullback (B.transvection (t * z ^ (j + n)) u) F ∈ saturation N :=
      hF.imp fun r hr => ⟨hr.1,
        hs (t * z ^ (j + n)) u (by simp [h.conj_eq]) ⟨t * z ^ n, by ring⟩ hu (r • F) hr.2⟩
    have linear (n : ℕ) := mem_saturation_of_smul (N := N) (mul_ne_zero h2 h.six_ne_zero) <|
      Set.mem_of_eq_of_mem (IsTrilinear.sum_slot (hN' hF) (z ^ (j + n)) (B.rankOne u u) i)
        (sub_mem (Submodule.smul_mem _ _ (sub_mem (pull n _) (pull n _))) (sub_mem (pull n _) (pull n _)))
    have ne (k : Fin 3) (hk : k ≠ 0) : σ i z - σ (i + k) z ≠ 0 :=
      sub_ne_zero.2 (h.injective.ne (by simpa using hk))
    refine mem_saturation_of_smul (mul_ne_zero (pow_ne_zero j (h.map_ne_zero i h.notMem))
      (mul_ne_zero (ne 1 (by decide)) (ne 2 (by decide)))) ?_
    convert add_mem (sub_mem (linear 2) (Submodule.smul_mem _ (σ (i + 1) z + σ (i + 2) z) (linear 1)))
      (Submodule.smul_mem _ (σ (i + 1) z * σ (i + 2) z) (linear 0)) using 1
    simp only [map_pow]
    module
  have products (x y z) : B.product σ x y z ∈ saturation N := by
    obtain ⟨F, hF, hF0⟩ := N.ne_bot_iff.1 h0
    obtain ⟨u, v, w, hF0⟩ : ∃ u v w, F u v w ≠ 0 := by simpa [funext_iff] using hF0
    refine mem_saturation_of_smul hF0 ?_
    convert slots 0 x u _ (slots 1 y v _ (slots 2 z w F ⟨1, by simpa using hF⟩))
    ext
    simp [slot, product, (hN hF).smul₀, (hN hF).smul₁, (hN hF).smul₂]
    ring
  obtain ⟨d, hd, n, x, y, hxy⟩ := B.frame
  choose r hr hrN using fun k : Fin n × Fin n × Fin n => products (x k.1) (x k.2.1) (x k.2.2)
  refine ⟨(∏ k, r k) * (σ 0 d * σ 1 d * σ 2 d), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hr k)
    (by simp [h.map_ne_zero _ hd]), fun F hF => ?_⟩
  have : (σ 0 d * σ 1 d * σ 2 d) • F = ∑ k : Fin n × Fin n × Fin n,
      F (y k.1) (y k.2.1) (y k.2.2) • B.product σ (x k.1) (x k.2.1) (x k.2.2) := by
    ext u v w
    trans F (d • u) (d • v) (d • w)
    · simp [hF.smul₀, hF.smul₁, hF.smul₂]
      ring
    simp only [hxy, hF.map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [product, hF.smul₀, hF.smul₁, hF.smul₂]; ring
  rw [mul_smul, this, Finset.smul_sum]
  refine sum_mem fun k hk => ?_
  rw [smul_comm, ← Finset.prod_erase_mul _ _ hk, mul_smul]
  exact N.smul_mem _ (N.smul_mem _ (hrN k))

theorem exists_isotropic (hF : IsTrilinear σ F) (h0 : F ≠ 0) :
    ∃ u w, B.form u u = 0 ∧ B.form w u ∉ P ∧ F u u u ≠ 0 := by
  by_contra! hF0
  let N : Submodule R (V → V → V → R) :=
    { carrier := {F | ∀ u w, B.form u u = 0 → B.form w u ∉ P → F u u u = 0}
      zero_mem' := by simp
      add_mem' := fun h h' u w hu hw => by simp [h u w hu hw, h' u w hu hw]
      smul_mem' := fun r F h u w hu hw => by simp [h u w hu hw] }
  obtain ⟨r, hr, hN⟩ := h.exists_smul_mem (N := _ ⊓ N) inf_le_left
    ((Submodule.ne_bot_iff _).2 ⟨F, ⟨hF, hF0⟩, h0⟩) 0 fun a v ha _ hv F hF =>
      ⟨IsTrilinear.pullback hF.1 _, fun u w hu hw => hF.2 _ (B.transvection a v w)
        (by rwa [B.form_transvection ha hv]) (by rwa [B.form_transvection ha hv])⟩
  obtain ⟨u, w, hu, hw⟩ := B.isotropic
  simpa [product, hr, h.map_ne_zero _ (B.form_notMem hw)] using
    (hN _ (B.isTrilinear_product w w w)).2 u w hu hw

theorem exists_iterate_ne_zero (hF : IsTrilinear σ F) (h0 : F ≠ 0) (ha : a ∉ P) :
    ∃ u, B.form u u = 0 ∧ (fun F => pullback (B.transvection a u) F - F)^[3] F ≠ 0 := by
  obtain ⟨u, w, hu, hw, hFu⟩ := h.exists_isotropic hF h0
  have : (fun F => pullback (B.transvection a u) F - F)^[3] F w w w =
      6 * σ 0 (a * B.form w u) * σ 1 (a * B.form w u) * σ 2 (a * B.form w u) * F u u u := by
    simp [pullback, transvection_apply, B.smul_left, hu, hF.add₀, hF.add₁, hF.add₂, hF.smul₀, hF.smul₁,
      hF.smul₂]
    ring
  refine ⟨u, hu, fun h3 => ?_⟩
  rw [h3] at this
  simp [h.six_ne_zero, h.map_ne_zero _ ha, h.map_ne_zero _ hw, hFu] at this

end Separates

end IsotropicForm

end MainClauses.AnabelianReciprocity.Tower.Exact.Span
