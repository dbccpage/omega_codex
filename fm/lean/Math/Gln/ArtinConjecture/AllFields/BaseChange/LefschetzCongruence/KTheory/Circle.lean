import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Relative
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.ComplexKTheory.KTheoryExactness
open Function Set unitInterval

variable {X Y Z S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace S]

theorem pull_pull' (f : C(X, Y)) (g : C(Y, Z)) (x : K Z) : pull f (pull g x) = pull (g.comp f) x := K0_map_map _ _ x

theorem pull_pull_of_comm_square {f : C(X, Y)} {g : C(Y, Z)} {f' : C(X, S)} {g' : C(S, Z)} {z} (h : ∀ x, g (f x) = g' (f' x)) :
    pull f (pull g z) = pull f' (pull g' z) := by
  rw [pull_pull', pull_pull', show g.comp f = g'.comp f' from ContinuousMap.ext h]

theorem pull_cancel (f : C(X, Y)) (g : C(Y, X)) (h : ∀ x, g (f x) = x) (x : K X) : pull f (pull g x) = x := by
  rw [pull_pull', show g.comp f = .id X from ContinuousMap.ext h]; exact K0_map_id x

theorem pull_path [CompactSpace X] (F : C(I × X, Y)) {f g : C(X, Y)} (h₀ : ∀ x, F (0, x) = f x) (h₁ : ∀ x, F (1, x) = g x) :
    pull f = pull g := by
  obtain rfl : F.curry 0 = f := ContinuousMap.ext h₀
  obtain rfl : F.curry 1 = g := ContinuousMap.ext h₁
  exact K0_map_eq_of_preconnected Units.isOpen (fun t => co (F.curry t)) (fun b => (b.comp F).curry.continuous) 0 1

theorem point' [Unique X] : Bijective (Int.cast : ℤ → K X) := by
  refine int_bijective (ContinuousMap.evalAlgHom ℂ ℂ (default : X)).toRingHom fun x h => ?_
  have : RingHom.id C(X, ℂ) = (algebraMap ℂ _).comp (ContinuousMap.evalAlgHom ℂ ℂ (default : X)).toRingHom := by
    ext φ x; simp [Unique.eq_default x]
  rw [← K0_map_id x, this, ← K0_map_map, h, map_zero]

def wrap : C(I, Circle) := ⟨fun t => Circle.exp (t * (2 * Real.pi)), by fun_prop⟩

theorem exp_eq {s t : ℝ} : Circle.exp (s * (2 * Real.pi)) = Circle.exp (t * (2 * Real.pi)) ↔ ∃ m : ℤ, s = t + m := by
  simp only [Circle.exp_eq_exp, ← add_mul, mul_left_inj' Real.two_pi_pos.ne']

theorem wrap_surjective : Surjective wrap := fun z => by
  refine ⟨⟨Int.fract (Complex.arg z / (2 * Real.pi)), fract_mem _⟩, Eq.trans (exp_eq.2 ⟨-⌊Complex.arg z / (2 * Real.pi)⌋, ?_⟩)
    (?_ : Circle.exp (Complex.arg z / (2 * Real.pi) * _) = z)⟩
  · push_cast; rfl
  · rw [div_mul_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

theorem eq_of_wrap_eq_of_not_endpoint {s t : I} (hs : ¬(s = 0 ∨ s = 1)) (h : wrap s = wrap t) : s = t := by
  obtain ⟨m, hm⟩ := exp_eq.1 h
  have h0 : 0 < s.1 := s.2.1.lt_of_ne' fun e => hs (.inl (Subtype.ext e))
  have h1 : s.1 < 1 := s.2.2.lt_of_ne fun e => hs (.inr (Subtype.ext e))
  have k0 : m < 1 := by rify; linarith [t.2.1]
  have k1 : -1 < m := by rify; linarith [t.2.2]
  obtain rfl : m = 0 := by omega
  exact Subtype.ext (by simpa using hm)

theorem wrap_eq_one_iff {t : I} : wrap t = 1 ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun h => by_contra fun k => k (.inl (eq_of_wrap_eq_of_not_endpoint k (h.trans (by simp [wrap])))), ?_⟩
  rintro (rfl | rfl) <;> simp [wrap]

theorem exists_path {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    ∃ γ : C(I, Matrix (Fin n) (Fin n) ℂ), γ 0 = a ∧ γ 1 = b ∧ ∀ t, (γ t).det ≠ 0 := by
  let p : Polynomial ℂ := (a.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (b - a).map Polynomial.C).det
  have hp z : p.eval z = (a + z • (b - a)).det := ((Polynomial.evalRingHom z).map_det _).trans (congrArg _ (by ext; simp))
  have h0 : p ≠ 0 := fun e => ha (by simpa [e] using (hp 0).symm)
  obtain ⟨γ, hγ⟩ := ((Polynomial.finite_setOf_isRoot h0).countable.isPathConnected_compl_of_one_lt_rank (by simp)).joinedIn 0
    (by simpa [hp]) 1 (by simpa [hp])
  exact ⟨⟨fun t => a + γ t • (b - a), by fun_prop⟩, by simp, by simp, fun t => by simpa [hp] using hγ t⟩

theorem circle' : Bijective (Int.cast : ℤ → K Circle) := by
  let f : C(Bool, I) := ⟨fun b => cond b 1 0, continuous_of_discreteTopology⟩
  have hf t : t ∈ range f ↔ t = 0 ∨ t = 1 := by simp [f, eq_comm]
  have s : IsGlue f (.const _ ()) wrap (.const _ 1) := ⟨fun b => wrap_eq_one_iff.2 ((hf _).1 ⟨b, rfl⟩), by simp [Injective, f],
    fun _ _ _ => rfl, fun z => .inl (wrap_surjective z), fun t _ h => (hf t).2 (wrap_eq_one_iff.1 h), fun s hs _ _ => eq_of_wrap_eq_of_not_endpoint ((hf s).not.1 hs)⟩
  have hl : LiftsGL (co f) := fun n x y h => by
    have hd {X : Type} [TopologicalSpace X] (x : Matrix (Fin n) (Fin n) C(X, ℂ)) (t : X) : x.det t = (x.map (· t)).det :=
      (ContinuousMap.evalAlgHom ℂ ℂ t).map_det x
    have hx := (ContinuousMap.isUnit_iff_forall_ne_zero _).1 (Matrix.isUnit_det_of_right_inverse h)
    simp only [hd] at hx
    obtain ⟨γ, h0, h1, hγ⟩ := exists_path _ _ (hx false) (hx true)
    let x' : Matrix (Fin n) (Fin n) C(I, ℂ) := .of fun i j => ⟨fun t => γ t i j, γ.continuous.matrix_elem i j⟩
    refine ⟨x', _, Matrix.mul_nonsing_inv _ ((ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun t => by rw [hd]; exact hγ t), ?_⟩
    ext i j (_ | _)
    exacts [congrFun₂ h0 i j, congrFun₂ h1 i j]
  have key (x : K Circle) (h : pull (.const Unit 1) x = 0) : x = 0 := by
    refine (milnor_of_glue s).k_inj hl x (?_ : pull wrap x = 0) h
    rw [← pull_path (f := (ContinuousMap.const Unit 1).comp (.const I ())) (g := wrap) ⟨fun z => wrap (min z.1 z.2), by fun_prop⟩
      (fun t => by simp [wrap_eq_one_iff]) (fun t => by simp [le_one']), ← pull_pull', h, map_zero]
  refine ⟨fun m n e => (point' (X := Unit)).1 (by simpa using congrArg (pull (.const Unit 1)) e), fun x => ?_⟩
  obtain ⟨n, hn⟩ := point'.2 (pull (.const Unit 1) x)
  exact ⟨n, sub_eq_zero.1 (key _ (by rw [map_sub, map_intCast, hn, sub_self]))⟩

instance (A : Set X) : Module (K X) (RelativeKTheory.loop.H A) := Module.compHom (RelativeKTheory.H (bd A)) (pull (.snd : C(I × X, X)))

theorem loop_smul (f : C(X, Y)) (A B h) (ξ : K Y) (y) : RelativeKTheory.loop.map f A B h (ξ • y) = pull f ξ • RelativeKTheory.loop.map f A B h y := by
  have := relativeKTheory_map_smul (cylinderMap₂ f) _ _ (mapsTo_bd h) (pull .snd ξ) y
  rwa [show pull (cylinderMap₂ f) (pull .snd ξ) = pull .snd (pull f ξ) from pull_pull_of_comm_square fun _ => rfl] at this

variable (X) in
def slice (s : S) : C(X, X × S) := ⟨fun x => (x, s), by fun_prop⟩

theorem mem_slice {s : S} {z : X × S} : z ∈ range (slice X s) ↔ z.2 = s :=
  ⟨by rintro ⟨x, rfl⟩; rfl, fun h => ⟨z.1, Prod.ext rfl h.symm⟩⟩

theorem mapsTo_slice (f : C(X, Y)) (s : S) : MapsTo (f.prodMap (.id S)) (range (slice X s)) (range (slice Y s)) :=
  mapsTo_of_comm (a := f) fun _ => rfl

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

section
variable (X)
def roll : C(I × X, X × Circle) := ⟨fun z => (z.2, wrap z.1), by fun_prop⟩

theorem mapsTo_roll : MapsTo (roll X) (bd ∅) (range (slice X 1)) := fun _ h => mem_slice.2 (wrap_eq_one_iff.2 (Or.resolve_right h id))

def unroll : RelativeKTheory.H (range (slice X (1 : Circle))) ≃+ RelativeKTheory.loop.Abs X :=
  AddEquiv.ofBijective (N := RelativeKTheory.H (bd ∅)) (RelativeKTheory.map _ _ _ (mapsTo_roll X)) <| RelativeKTheory.excision
    ⟨(isCompact_range (map_continuous _)).isClosed, fun _ h => .inl (wrap_eq_one_iff.1 (mem_slice.1 h)),
    fun _ _ h e => Prod.ext (eq_of_wrap_eq_of_not_endpoint (fun k => h (.inl k)) (congrArg (·.2) e)) (congrArg (·.1) e),
    fun z _ => let ⟨t, h⟩ := wrap_surjective z.2; ⟨(t, z.1), Prod.ext rfl h⟩⟩

def circleSuspensionHom : RelativeKTheory.loop.Abs X →+ K (X × Circle) := fg.comp (unroll X).symm.toAddMonoidHom

theorem suspension_unroll (r) : circleSuspensionHom X (unroll X r) = fg r := congrArg fg ((unroll X).symm_apply_apply r)

theorem sus_injective : Injective (circleSuspensionHom X) := fun x y h => by
  obtain ⟨x, rfl⟩ := (unroll X).surjective x
  obtain ⟨y, rfl⟩ := (unroll X).surjective y
  rw [suspension_unroll, suspension_unroll] at h
  rw [fg_inj (slice X (1 : Circle)) .fst (fun _ => rfl) h]
end

theorem pull_slice_sus_eq_zero (x) : pull (slice X 1) (circleSuspensionHom X x) = 0 := pull_fg _ _

theorem exists_sus_eq_of_pull_slice_eq_zero (ξ : K (X × Circle)) (h : pull (slice X 1) ξ = 0) : ∃ x, circleSuspensionHom X x = ξ := by
  obtain ⟨r, rfl⟩ := exists_fg (slice X 1) (fun _ _ => congrArg Prod.fst) ξ h
  exact ⟨_, suspension_unroll X r⟩

theorem suspension_out (f : C(X, Y)) (y : RelativeKTheory.loop.Abs Y) : circleSuspensionHom X (RelativeKTheory.loop.out f y) = pull (f.prodMap (.id _)) (circleSuspensionHom Y y) := by
  obtain ⟨r, rfl⟩ := (unroll Y).surjective y
  rw [suspension_unroll, ← fg_map _ _ _ (mapsTo_slice f 1), ← suspension_unroll]
  exact congrArg (circleSuspensionHom X) (RelativeKTheory.square (hf := mapsTo_bd (mapsTo_empty f ∅)) (hg := mapsTo_roll Y) (hf' := mapsTo_roll X) fun _ => rfl)

theorem suspension_smul (ξ : K X) (x : RelativeKTheory.loop.Abs X) : circleSuspensionHom X (ξ • x) = pull .fst ξ * circleSuspensionHom X x := by
  obtain ⟨r, rfl⟩ := (unroll X).surjective x
  rw [suspension_unroll, ← fg_smul, ← suspension_unroll]
  have := relativeKTheory_map_smul _ _ _ (mapsTo_roll X) (pull .fst ξ) r
  rw [pull_pull'] at this
  exact congrArg (circleSuspensionHom X) this.symm

theorem loop_eq_zero (h : NoOdd X) (x : RelativeKTheory.loop.Abs X) : x = 0 := by
  obtain ⟨ξ, hξ⟩ := h (circleSuspensionHom X x)
  obtain rfl : ξ = 0 := by rw [← pull_slice_sus_eq_zero x, ← hξ, pull_cancel _ _ fun _ => rfl]
  exact sus_injective X (by simp [← hξ])

theorem d_smul {f : C(X, Y)} (hf : Injective f) (ξ : K Y) (x : RelativeKTheory.loop.Abs X) : RelativeKTheory.d hf (pull f ξ • x) = ξ • RelativeKTheory.d hf x := by
  obtain ⟨c, rfl⟩ := (RelativeKTheory.α_bij hf).2 x
  have : RelativeKTheory.α f (pull (Cone.proj f) ξ • c) = pull f ξ • RelativeKTheory.α f c := by
    have := relativeKTheory_map_smul (Cone.side f) (bd ∅) (Cone.ends f) (fun _ h => Or.resolve_right h id) (pull (Cone.proj f) ξ) c
    rwa [show pull (Cone.side f) (pull (Cone.proj f) ξ) = pull .snd (pull f ξ) from pull_pull_of_comm_square fun _ => rfl] at this
  apply (RelativeKTheory.γ_bij hf).1
  rw [← this, RelativeKTheory.γ_d, relativeKTheory_map_smul, RelativeKTheory.γ_d]
  exact (relativeKTheory_map_smul (.id (Cone f)) (Cone.tip f) (Cone.ends f) _ _ c).trans (congrArg (· • RelativeKTheory.β f c) (K0_map_id (pull (Cone.proj f) ξ)))

theorem prod_eq_zero' {ι : Type} (A : ι → Set Z) (hA : ∀ i, IsClosed (A i)) (ξ : ι → K Z)
    (h : ∀ i, pull (⟨Subtype.val, continuous_subtype_val⟩ : C(A i, Z)) (ξ i) = 0) (s : Finset ι) (f : C(X, Z))
    (hf : ∀ x, ∃ i ∈ s, f x ∈ A i) : pull f (∏ i ∈ s, ξ i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    obtain ⟨y, hy⟩ := (fg_bij X).2 (pull f (∏ i ∈ ∅, ξ i))
    rw [← hy, RelativeKTheory.eq_zero (by simpa using hf) y, map_zero]
  | insert i s hi ih =>
    have := isCompact_iff_compactSpace.1 ((hA i).preimage f.continuous).isCompact
    have := isCompact_iff_compactSpace.1 ((isClosed_biUnion_finset (s := s) fun i _ => hA i).preimage f.continuous).isCompact
    rw [Finset.prod_insert hi, map_mul]
    refine mul_eq_zero_of_cover (X := f ⁻¹' A i) (Z := f ⁻¹' ⋃ i ∈ s, A i) ⟨_, continuous_subtype_val⟩ ⟨_, continuous_subtype_val⟩
      Subtype.val_injective Subtype.val_injective (fun x => by simpa using hf x) _ _ ?_ ?_
    · have := congrArg (pull (f.restrictPreimage (A i))) (h i)
      rw [pull_pull'] at this ⊢
      exact this.trans (map_zero _)
    · rw [pull_pull']
      exact ih _ fun ⟨x, hx⟩ => by simpa using hx

end ArtinAllFields.ComplexKTheory.KTheoryExactness
