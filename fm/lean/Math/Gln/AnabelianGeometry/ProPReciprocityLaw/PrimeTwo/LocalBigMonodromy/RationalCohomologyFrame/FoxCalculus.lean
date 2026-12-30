import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.CrossedHoms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.FoxCalculus₂
open Filter Topology Function
open Forms.Rigidity (IsProPGroup IsProPresentation map_surfaceWord)
open AnabelianReciprocityLaw (surfaceWord)

variable {p g r : ℕ} {P R : Type} [Group P] [CommRing R] {χ : P →* R} {c : P → R}

def IsCrossed (χ : P →* R) (c : P → R) : Prop := ∀ x y, c (x * y) = c x + χ x * c y

def surfaceRelationFoxDerivative (χ : P →* R) (a b : Fin g → P) : Fin g ⊕ Fin g → R :=
  Sum.elim (fun i => 1 - χ (b i)) fun i => χ (a i) - 1

theorem exists_surfaceRelationFoxDerivative_swap_mul_eq (χ : P →* R) (a b : Fin g → P) (j : Fin g ⊕ Fin g) :
    ∃ u, surfaceRelationFoxDerivative χ a b j.swap * u = χ (Sum.elim a b j) - 1 := by
  cases j
  exacts [⟨1, by simp [surfaceRelationFoxDerivative]⟩, ⟨-1, by simp [surfaceRelationFoxDerivative]⟩]

theorem apply_eq_one (χ : P →* R) {x : P} (hx : x ∈ commutator P) : χ x = 1 :=
  congrArg Units.val (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker χ.toHomUnits hx))

theorem commutator_mem (x y : P) : x * y * x⁻¹ * y⁻¹ ∈ commutator P :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

theorem IsCrossed.apply_one (hc : IsCrossed χ c) : c 1 = 0 := by simpa using hc 1 1

theorem IsCrossed.apply_commutator (hc : IsCrossed χ c) (x y : P) :
    c (x * y * x⁻¹ * y⁻¹) = (1 - χ y) * c x + (χ x - 1) * c y := by
  have := hc (x * y * x⁻¹ * y⁻¹) (y * x)
  rw [show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by group, apply_eq_one χ (commutator_mem x y), hc x y, hc y x] at this
  linear_combination -this

theorem IsCrossed.apply_surfaceWord (hc : IsCrossed χ c) (a b : Fin g → P) :
    c (surfaceWord a b ![]) = ∑ j, surfaceRelationFoxDerivative χ a b j * c (Sum.elim a b j) := by
  simp only [Fintype.sum_sum_type, surfaceRelationFoxDerivative, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  induction g with
  | zero => simp [surfaceWord, hc.apply_one]
  | succ g ih =>
    rw [Forms.Prym.surfaceWord_succ, hc, ih, commutatorElement_def, hc.apply_commutator,
      apply_eq_one χ (commutator_mem _ _)]
    simp [Fin.sum_univ_succ, Fin.tail]

theorem IsCrossed.sum {c : Fin r → P → R} (hc : ∀ k, IsCrossed χ (c k)) (u : Fin r → R) :
    IsCrossed χ fun x => ∑ k, u k * c k x := fun x y => by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, fun k => hc k x y, mul_add, mul_left_comm]

def Affine (_ : P →* R) : Type := R × P

namespace Affine

instance instMul : Mul (Affine χ) := ⟨fun x y => (x.1 + χ x.2 * y.1, x.2 * y.2)⟩
instance instOne : One (Affine χ) := ⟨(0, 1)⟩
instance instInv : Inv (Affine χ) := ⟨fun x => (-(χ x.2⁻¹ * x.1), x.2⁻¹)⟩

instance instGroup : Group (Affine χ) :=
  .ofLeftAxioms
    (fun x y z => Prod.ext (show x.1 + χ x.2 * y.1 + χ (x.2 * y.2) * z.1 =
      x.1 + χ x.2 * (y.1 + χ y.2 * z.1) by rw [map_mul]; ring) (mul_assoc x.2 y.2 z.2))
    (fun x => Prod.ext (show 0 + χ 1 * x.1 = x.1 by simp) (one_mul x.2))
    fun x => Prod.ext (neg_add_cancel (χ x.2⁻¹ * x.1)) (inv_mul_cancel x.2)

variable (χ)

def proj : Affine χ →* P := .mk' (·.2) fun _ _ => rfl

def inr : P →* Affine χ := .mk' (fun x => (0, x)) fun x _ => Prod.ext (show 0 = 0 + χ x * 0 by simp) rfl

def inl (u : R) : Affine χ := (u, 1)

theorem inl_pow (u : R) (n : ℕ) : inl χ u ^ n = inl χ (n * u) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, ih]
    exact Prod.ext (show n * u + χ 1 * u = (n + 1 : ℕ) * u by simp [add_mul]) (one_mul (1 : P))

theorem inl_mul_inr (x : Affine χ) : inl χ x.1 * inr χ (proj χ x) = x :=
  Prod.ext (show x.1 + χ 1 * 0 = x.1 by simp) (one_mul x.2)

theorem isCrossed : IsCrossed (χ.comp (proj χ)) fun x : Affine χ => x.1 := fun _ _ => rfl

variable {χ} [TopologicalSpace P] [TopologicalSpace R]

instance instTopologicalSpace : TopologicalSpace (Affine χ) := inferInstanceAs (TopologicalSpace (R × P))

instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (Affine χ) :=
  inferInstanceAs (TotallyDisconnectedSpace (R × P))

instance instCompactSpace [CompactSpace P] [CompactSpace R] : CompactSpace (Affine χ) := inferInstanceAs (CompactSpace (R × P))

variable [IsTopologicalRing R]

theorem isTopologicalGroup [IsTopologicalGroup P] (h : Continuous χ) : IsTopologicalGroup (Affine χ) :=
  have h₁ : Continuous fun x : (R × P) × R × P => (x.1.1 + χ x.1.2 * x.2.1, x.1.2 * x.2.2) := by fun_prop
  have h₂ : Continuous fun x : R × P => (-(χ x.2⁻¹ * x.1), x.2⁻¹) := by fun_prop
  { continuous_mul := h₁, continuous_inv := h₂ }

theorem isProPGroup (hP : IsProPGroup p P) (hR : Tendsto ((p : R) ^ ·) atTop (𝓝 0)) : IsProPGroup p (Affine χ) := by
  refine fun N => QuotientGroup.forall_mk.2 fun x => ?_
  have hr : Continuous (inr χ) := Continuous.prodMk_right (Y := P) (0 : R)
  have hl : Continuous (inl χ) := Continuous.prodMk_left (X := R) (1 : P)
  obtain ⟨n, hn⟩ := hP ⟨⟨N.toSubgroup.comap (inr χ), N.isOpen.preimage hr⟩, N.isNormal'.comap _⟩ (proj χ x : P)
  have hn : inr χ (proj χ (x ^ p ^ n)) ∈ N.toSubgroup := by
    rw [map_pow]
    exact (QuotientGroup.eq_one_iff (N := N.toSubgroup.comap (inr χ)) _).1 hn
  have small := hR.mul_const (x ^ p ^ n).1
  rw [zero_mul] at small
  obtain ⟨m, hm⟩ := (((hl.tendsto' 0 1 rfl).comp small).eventually_mem N.mem_nhds_one).exists
  refine ⟨n + m, ?_⟩
  rw [pow_add, pow_mul, ← QuotientGroup.mk_pow, ← inl_mul_inr χ (x ^ p ^ n), QuotientGroup.mk_mul_of_mem _ hn,
    ← QuotientGroup.mk_pow, inl_pow, Nat.cast_pow]
  exact (QuotientGroup.eq_one_iff _).2 hm

end Affine

variable [TopologicalSpace P] [TopologicalSpace R]

structure IsDual (χ : P →* R) (y : P) (z : Fin r → P) (c : Fin r → P → R) : Prop where
  continuous (k) : Continuous (c k)
  isCrossed (k) : IsCrossed χ (c k)
  apply_baseElement (k) : c k y = 0
  apply_eq (k l) : c l (z k) = if k = l then (χ y - 1) ^ 2 else 0

theorem IsDual.map {y : P} {z : Fin r → P} {c : Fin r → P → R} (h : IsDual χ y z c) {S : Type} [CommRing S]
    [TopologicalSpace S] (f : R →+* S) (hf : Continuous f) {χ' : P →* S} (e : ∀ x, f (χ x) = χ' x) :
    IsDual χ' y z fun k x => f (c k x) :=
  ⟨fun k => hf.comp (h.continuous k), fun k x y => by simp [h.isCrossed k x y, e], by simp [h.apply_baseElement],
    by simp [h.apply_eq, apply_ite f, e]⟩

structure IsCoordinates (p : ℕ) (y : P) (z : Fin r → P) : Prop where
  mem_commutator (k) : z k ∈ commutator P
  eq_zero {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [T2Space R] {χ : P →* R} {f : P → R} :
    χ y ≠ 1 → Continuous f → IsCrossed χ f → f y = 0 → (∀ k, f (z k) = 0) → ∀ x, f x = 0
  exists_isDual {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
    [TotallyDisconnectedSpace R] {χ : P →* R} : Tendsto ((p : R) ^ ·) atTop (𝓝 0) → Continuous χ → ∃ c, IsDual χ y z c

theorem IsCoordinates.expand [IsDomain R] [IsTopologicalRing R] [T2Space R] {y : P} {z : Fin r → P}
    {c : Fin r → P → R} {f : P → R} (h : IsCoordinates p y z) (hc : IsDual χ y z c) (hχ : Continuous χ)
    (ne : χ y ≠ 1) (cont : Continuous f) (hf : IsCrossed χ f) (x : P) :
    (χ y - 1) ^ 2 * f x = ∑ k, f (z k) * c k x + (χ y - 1) * f y * (χ x - 1) := by
  have := hc.continuous
  rw [← sub_eq_zero]
  revert x
  refine h.eq_zero ne (by fun_prop) (fun u v => ?_) ?_ fun k => ?_
  · have := IsCrossed.sum hc.isCrossed (fun k => f (z k)) u v
    dsimp only at this ⊢
    rw [this, hf, map_mul]
    ring
  · simp only [hc.apply_baseElement, mul_zero, Finset.sum_const_zero]
    ring
  · simp [hc.apply_eq, apply_eq_one χ (h.mem_commutator k), mul_comm]

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {a b : Fin g → P}

theorem exists_isCrossed [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R] (hP : IsProPGroup p P)
    (h : IsProPresentation p a b) (hR : Tendsto ((p : R) ^ ·) atTop (𝓝 0)) (hχ : Continuous χ)
    (u : Fin g ⊕ Fin g → R) (fox : surfaceRelationFoxDerivative χ a b ⬝ᵥ u = 0) :
    ∃ c, Continuous c ∧ IsCrossed χ c ∧ ∀ j, c (Sum.elim a b j) = u j := by
  have := Affine.isTopologicalGroup hχ
  let a' (i) : Affine χ := (u (.inl i), a i)
  let b' (i) : Affine χ := (u (.inr i), b i)
  have : surfaceWord a' b' ![] = 1 :=
    Prod.ext (((Affine.isCrossed χ).apply_surfaceWord a' b').trans
      (.trans (Finset.sum_congr rfl fun j _ => by cases j <;> rfl) fox))
      ((map_surfaceWord (Affine.proj χ) ..).trans h.1)
  obtain ⟨f, ha, hb⟩ : ∃ f : P →ₜ* Affine χ, f ∘ a = a' ∧ f ∘ b = b' :=
    h.exists_lift (P := .of (Affine χ)) (Affine.isProPGroup hP hR) this
  have cont : Continuous (Y := R × P) fun x => f x := map_continuous f
  have proj : ∀ x, (f x).2 = x :=
    mem_of_generators hP h (((Affine.proj χ).comp f.toMonoidHom).eqLocus (.id P))
      (isClosed_eq cont.snd continuous_id) (fun i => congrArg (fun x : Affine χ => x.2) (congrFun ha i))
      fun i => congrArg (fun x : Affine χ => x.2) (congrFun hb i)
  exact ⟨fun x => (f x).1, cont.fst, fun x y => (congrArg (·.1) (map_mul f x y)).trans
    (congrArg ((f x).1 + χ · * (f y).1) (proj x)),
    Sum.rec (fun i => congrArg (·.1) (congrFun ha i)) fun i => congrArg (·.1) (congrFun hb i)⟩

theorem exists_isCoordinates_generator (hP : IsProPGroup p P) (h : IsProPresentation p a b) (j : Fin g ⊕ Fin g) :
    ∃ z : Fin (2 * g - 2) → P, IsCoordinates p (Sum.elim a b j) z := by
  have hj : j ≠ j.swap := by cases j <;> simp
  let e : Fin (2 * g - 2) ≃ ({j, j.swap}ᶜ : Finset _) :=
    (Finset.equivFinOfCardEq (by rw [Finset.card_compl, Finset.card_pair hj]; simp [two_mul])).symm
  have he (k) : (e k).1 ≠ j ∧ (e k).1 ≠ j.swap := by simpa [-SetLike.coe_mem] using (e k).2
  refine ⟨_, fun k => commutator_mem (Sum.elim a b j) (Sum.elim a b (e k).1), ?_, ?_⟩
  · intro R _ _ _ _ χ f ne cont hf hy hz
    have others (i) (hi : i ≠ j.swap) : f (Sum.elim a b i) = 0 := by
      obtain rfl | hij := eq_or_ne i j
      · exact hy
      simpa [hf.apply_commutator, hy, sub_eq_zero, ne] using hz (e.symm ⟨i, by simp [hi, hij]⟩)
    have all (i) : f (Sum.elim a b i) = 0 := by
      obtain hi | rfl := ne_or_eq i j.swap
      · exact others i hi
      obtain ⟨u, hu⟩ := exists_surfaceRelationFoxDerivative_swap_mul_eq χ a b j
      have fox := hf.apply_surfaceWord a b
      rw [h.1, hf.apply_one, Fintype.sum_eq_single j.swap fun i hi => by rw [others i hi, mul_zero]] at fox
      exact (zero_eq_mul.1 fox).resolve_left (left_ne_zero_of_mul (hu.trans_ne (sub_ne_zero.2 ne)))
    exact mem_of_generators hP h
      { carrier := {x | f x = 0}
        one_mem' := hf.apply_one
        mul_mem' := by simp +contextual [hf _ _]
        inv_mem' := fun {x} (hx : f x = 0) => by simpa [hx, hf.apply_one] using (hf x⁻¹ x).symm }
      (isClosed_eq cont continuous_const) (fun i => all (.inl i)) fun i => all (.inr i)
  · intro R _ _ _ _ _ χ hR hχ
    obtain ⟨u, hu⟩ := exists_surfaceRelationFoxDerivative_swap_mul_eq χ a b j
    choose c cont hc val using fun l => exists_isCrossed hP h hR hχ
      (Pi.single (e l).1 (χ (Sum.elim a b j) - 1) - Pi.single j.swap (u * surfaceRelationFoxDerivative χ a b (e l).1))
      (by rw [dotProduct_sub, dotProduct_single, dotProduct_single, ← hu]; ring)
    have base (l) : c l (Sum.elim a b j) = 0 := by simp [val, hj, (he l).1.symm]
    refine ⟨c, cont, hc, base, fun k l => ?_⟩
    rw [(hc l).apply_commutator, base, val]
    simp [Pi.single_apply, (he k).2, sq]

theorem exists_isCoordinates [Fact p.Prime] (hP : IsProSurfaceGroup p g P) {ψ : Character p P}
    (hψ : IsOpen (ψ.ker : Set P)) (ne : ψ ≠ 1) : ∃ y, ψ y ≠ 1 ∧ ∃ z : Fin (2 * g - 2) → P, IsCoordinates p y z := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  obtain ⟨j, hj⟩ : ∃ j, ψ (Sum.elim a b j) ≠ 1 := by
    contrapose! ne
    exact MonoidHom.ext (mem_of_generators hP.1 h ψ.ker (ψ.ker.isClosed_of_isOpen hψ) (fun i => ne (.inl i))
      fun i => ne (.inr i))
  exact ⟨_, hj, exists_isCoordinates_generator hP.1 h j⟩

end MainClauses.AnabelianReciprocity.ProP.Two.FoxCalculus₂
