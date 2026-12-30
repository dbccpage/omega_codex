import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Blocks

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Boundary
open Matrix MvPolynomial

variable {g : ℕ} {R S : Type} [CommRing R] [CommRing S] {c χ c' χ' : Fin g → ZMod 2}

def reduce : Level g (2 * 16) →+ Level g 16 :=
  (ZMod.castHom (dvd_mul_left 16 2) (ZMod 16)).toAddMonoidHom.compLeft (Fin g)

@[simp]
theorem reduce_toLevel (m : Fin g → ℤ) : reduce (toLevel (2 * 16) m) = toLevel 16 m :=
  _root_.funext fun i => map_intCast (ZMod.castHom (dvd_mul_left 16 2) (ZMod 16)) (m i)

theorem reduce_surjective : Function.Surjective (reduce (g := g)) :=
  (toLevel_surjective 16).forall.2 fun m => ⟨_, reduce_toLevel m⟩

theorem parity_reduce (s : Level g (2 * 16)) : parity (reduce s) = parity s := by
  obtain ⟨m, rfl⟩ := toLevel_surjective _ s
  rw [reduce_toLevel, parity_toLevel (by norm_num), parity_toLevel (by norm_num)]

def half (u : Level g (2 * 16) → R) (a : Level g 16) : R := ∑ s with reduce s = a, u s

theorem map_half (f : R →+* S) (u : Level g (2 * 16) → R) : f ∘ half u = half (f ∘ u) :=
  _root_.funext fun _ => map_sum f _ _

theorem classPart_zero_eq_half (u : Level g (2 * 16) → R) (s : Level g (2 * 16)) :
    classPart u c 0 s = if parity (reduce s) = c then half u (reduce s) else 0 := by
  have hker (t : Level g (2 * 16)) : reduce t = 0 ↔ ∃ η, shift (2 * 16) (2 * 16 / 2) η = t := by
    have (x : ZMod (2 * 16)) : (x.cast : ZMod 16) = 0 ↔
        ∃ e : ZMod 2, ((2 * 16 / 2 * e.val : ℕ) : ZMod (2 * 16)) = x := by decide +revert
    simp only [_root_.funext_iff]
    exact (forall_congr' fun i => this (t i)).trans Classical.skolem
  have hinj : ∀ e e' : ZMod 2,
      ((2 * 16 / 2 * e.val : ℕ) : ZMod (2 * 16)) = (2 * 16 / 2 * e'.val : ℕ) → e = e' := by decide
  rw [classPart_apply, parity_reduce]
  refine if_congr .rfl (Finset.sum_bij (fun η _ => s + shift _ (2 * 16 / 2) η) (fun η _ => ?_)
    (fun η _ ε _ h => _root_.funext fun i => hinj _ _ (congrFun (add_left_cancel h) i))
    (fun t ht => ?_) fun η _ => by rw [charSign_zero_left, one_mul]) rfl
  · rw [Finset.mem_filter_univ, map_add, (hker _).2 ⟨η, rfl⟩, add_zero]
  · obtain ⟨η, hη⟩ := (hker (t - s)).1 (by rw [map_sub, (Finset.mem_filter.1 ht).2, sub_self])
    exact ⟨η, Finset.mem_univ η, by rw [hη, add_sub_cancel]⟩

theorem half_thetaSeries {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : IsPeriodMatrix Ω) :
    half (thetaSeries (2 * 16) Ω 0) = thetaSeries 16 ((2⁻¹ : ℂ) • Ω) 0 := by
  ext a
  rw [half, ← (hasSum_sum fun s _ => hasSum_thetaSeries (by norm_num) hΩ 0 s).tsum_eq,
    thetaSeries_eq_tsum]
  refine tsum_congr fun m => ?_
  rw [Finset.sum_ite_eq]
  refine if_congr (by rw [Finset.mem_filter_univ, reduce_toLevel]) ?_ rfl
  simp only [thetaTerm, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  push_cast
  ring

theorem isNull_half {u : Level g (2 * 16) → R} (hu : IsNull u) : IsNull (half u) := by
  intro P hP
  have key {A : Type} [CommRing A] (v : Level g (2 * 16) → A) :
      aeval v (bind₁ (half X) P) = aeval (half v) P := by
    simp only [aeval_bind₁, half, map_sum, aeval_X]
    rfl
  refine key u ▸ hu _ fun Ω c hΩ => (key _).trans ?_
  have hsmul (v : Level g (2 * 16) → ℂ) : half (c • v) = c • half v :=
    _root_.funext fun a => (Finset.mul_sum _ _ _).symm
  rw [hsmul, half_thetaSeries hΩ]
  refine hP _ c ⟨hΩ.1.smul _, ?_⟩
  rw [show ((2⁻¹ : ℂ) • Ω).map Complex.im = (2⁻¹ : ℝ) • Ω.map Complex.im by ext; norm_num]
  exact hΩ.2.smul (by norm_num)

def IsLift (θ : Level g 16 → R) (u : Level g (2 * 16) → R) : Prop :=
  ∀ a b, θ (toLevel 16 a) * θ (toLevel 16 b) = productSum 16 u u a b

section
variable {θ : Level g 16 → R} {u : Level g (2 * 16) → R}

theorem IsLift.map (h : IsLift θ u) (f : R →+* S) : IsLift (f ∘ θ) (f ∘ u) := fun a b => by
  simpa only [productSum, map_sum, map_mul, Function.comp_apply] using congrArg f (h a b)

theorem IsLift.of_map {f : R →+* S} (h : IsLift (f ∘ θ) (f ∘ u)) (hf : Function.Injective f) :
    IsLift θ u := fun a b => hf <| by
  simpa only [productSum, map_sum, map_mul, Function.comp_apply] using h a b

theorem IsLift.block_eq (h : IsLift θ u) (s t) :
    block (fun a b => θ a * θ b) c χ s t = classPart u c χ s * classPart u c χ t :=
  block_eq_mul (T := fun a b => θ a * θ b) (by norm_num) h c χ s t

theorem IsLift.mul_mem (h : IsLift θ u) (N : AddSubgroup R)
    (hN : ∀ s t, classPart u (c + c') (χ + χ') s * classPart u (c + c') (χ + χ') t ∈ N) (a b) :
    classPart θ c χ a * classPart θ c' χ' b ∈ N := by
  refine (Submodule.span_le (p := N.toIntSubmodule)).2 ?_
    (classPart_mul_mem_span c χ (by norm_num) θ θ c' χ' a b)
  rintro _ ⟨⟨s, t⟩, rfl⟩
  rw [Function.uncurry_apply_pair, h.block_eq]
  exact hN s t

theorem IsLift.isIntegral [Algebra S R] (h : IsLift θ u) (h2 : IsUnit (2 : S))
    (hu : ∀ a, IsIntegral S (half u a)) (a) : IsIntegral S (θ a) := by
  have hzero (c s) : IsIntegral S (classPart u c 0 s) := by
    rw [classPart_zero_eq_half]
    split_ifs
    exacts [hu _, isIntegral_zero]
  have hpart (χ) : IsIntegral S (classPart θ (parity a) χ a) := by
    refine .of_pow two_pos ?_
    rw [sq]
    refine h.mul_mem (integralClosure S R).toSubring.toAddSubgroup (fun s t => ?_) a a
    rw [ZModModule.add_self χ]
    exact (hzero _ s).mul (hzero _ t)
  refine ((integralClosure S R).toSubmodule.smul_mem_iff_of_isUnit (h2.pow g)).1 ?_
  rw [Algebra.smul_def, map_pow, map_ofNat, ← sum_classPart]
  exact IsIntegral.sum _ fun χ _ => hpart χ

end

variable {k : Type} [Field k] {θ : Level g 16 → k} {u : Level g (2 * 16) → k}

theorem eq_zero_of_convolution_self {G : Type} [AddCommGroup G] [Fintype G]
    (hG : (Fintype.card G : k) ≠ 0) {F : G → k} (h : ∀ x, ∑ t, F t * F (x - t) = 0) : F 0 = 0 := by
  classical
  have : IsNilpotent (circulant F) := ⟨2, by
    rw [sq, circulant_mul]
    ext i j
    simpa [mulVec, dotProduct, mul_comm] using h (i - j)⟩
  simpa [trace, hG] using (isNilpotent_trace_of_isNilpotent this).eq_zero

theorem IsLift.classPart_eq_zero (h : IsLift θ u) (h2 : (2 : k) ≠ 0)
    (h0 : ∀ a, classPart θ c χ a = 0) (s) : classPart u c χ s = 0 := by
  obtain ⟨s, rfl⟩ := toLevel_surjective _ s
  by_cases hs : parity (toLevel (2 * 16) s) = c
  swap
  · exact ite_eq_right hs
  rw [parity_toLevel (by norm_num)] at hs
  have hcard : (Fintype.card (Level g (2 * 16)) : k) ≠ 0 := by
    rw [Fintype.card_fun, ZMod.card, show 2 * 16 = 2 ^ 5 from rfl, Nat.cast_pow, Nat.cast_pow]
    exact pow_ne_zero _ (pow_ne_zero _ (by simpa))
  have hsmul (n j : ℕ) (m : Fin g → ℤ) : toLevel n (j • m) = j • toLevel n m := by
    ext; simp [toLevel]
  suffices H : ∀ x, ∑ t, classPart u c χ (toLevel _ s + 4 • t) *
      classPart u c χ (toLevel _ s + 4 • (x - t)) = 0 by
    simpa only [smul_zero, add_zero] using eq_zero_of_convolution_self hcard H
  refine (toLevel_surjective _).forall.2 fun x => ?_
  have hblock (t) : classPart u c χ (toLevel _ s + 4 • t) *
      classPart u c χ (toLevel _ s + 4 • (toLevel _ x - t)) =
      ∑ η, charSign χ η * θ (toLevel 16 (s + 2 • x) + shift 16 (16 / 2) η) *
        θ (4 • reduce t - toLevel 16 (2 • x) + shift 16 (16 / 2) η) := by
    obtain ⟨t, rfl⟩ := toLevel_surjective _ t
    have := block_toLevel χ (fun a b => θ a * θ b) (s + 2 • x) (4 • t - 2 • x)
    rw [h.block_eq, show s + 2 • x + (4 • t - 2 • x) = s + 4 • t by abel,
      show s + 2 • x - (4 • t - 2 • x) = s + 4 • (x - t) by abel,
      show toLevel 2 (s + 4 • t) = c from (toLevel_eq_iff.2 ⟨2 • t, by abel⟩).trans hs] at this
    simpa only [toLevel_add, toLevel_sub, hsmul, reduce_toLevel, mul_assoc] using this
  have hshift (b η) : ∑ t, θ (4 • reduce t - b + shift 16 (16 / 2) η) = ∑ t, θ (4 • reduce t - b) := by
    obtain ⟨m, rfl⟩ := toLevel_surjective 2 η
    refine Fintype.sum_equiv (.addRight (toLevel _ (2 • m))) _ _ fun t => congrArg θ ?_
    rw [shift_toLevel (by norm_num), Equiv.coe_addRight, map_add, reduce_toLevel, hsmul, hsmul,
      show 16 / 2 = 8 from rfl]
    abel
  have hθ := h0 (toLevel 16 (s + 2 • x))
  rw [classPart_apply, parity_toLevel (by norm_num),
    ite_eq_left ((toLevel_eq_iff.2 ⟨x, rfl⟩).trans hs)] at hθ
  simp only [hblock]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hshift]
  rw [← Finset.sum_mul, hθ, zero_mul]

theorem IsLift.exists_classPart_add (h : IsLift θ u) (h2 : (2 : k) ≠ 0) :
    (∃ a, classPart θ c χ a ≠ 0) → (∃ a, classPart θ c' χ' a ≠ 0) →
      ∃ a, classPart θ (c + c') (χ + χ') a ≠ 0 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  by_contra! h0
  exact mul_ne_zero ha hb (h.mul_mem ⊥ (fun s t => by simp [h.classPart_eq_zero h2 h0]) a b)

theorem IsLift.exists_classPart_zero (h : IsLift θ u) (h2 : (2 : k) ≠ 0) {a} (ha : θ a ≠ 0) :
    ∃ b, classPart θ 0 0 b ≠ 0 := by
  obtain ⟨χ, -, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_classPart θ a).trans_ne (mul_ne_zero (pow_ne_zero g h2) ha))
  simpa only [ZModModule.add_self] using h.exists_classPart_add h2 ⟨a, hχ⟩ ⟨a, hχ⟩

theorem IsLift.isNondegenerate (h : IsLift θ u) (h2 : (2 : k) ≠ 0) {a} (ha : θ a ≠ 0)
    (H : ∀ c ≠ 0, ∀ χ, ∃ a, classPart θ c χ a ≠ 0) : IsNondegenerate θ := by
  refine isNondegenerate_iff.2 fun c χ => ?_
  rcases ne_or_eq c 0 with hc | rfl
  · exact H c hc χ
  rcases ne_or_eq χ 0 with hχ | rfl
  · simpa only [ZModModule.add_self, add_zero] using h.exists_classPart_add h2 (H χ hχ χ) (H χ hχ 0)
  · exact h.exists_classPart_zero h2 ha

end MainClauses.AnabelianReciprocity.ProP.Family.Boundary
