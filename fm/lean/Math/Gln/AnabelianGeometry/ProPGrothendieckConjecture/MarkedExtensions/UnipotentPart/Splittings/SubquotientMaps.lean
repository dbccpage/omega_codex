import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module Submodule
section
variable {K V M : Type} [Field K] [AddCommGroup V] [Module K V] (ρ : M → End K V)
def isEquivariantSubquotientMap (Z B Z' B' : Submodule K V) (s : End K V) : Prop := (∀ b ∈ Z, s b ∈ Z' ∧ ∀ u, s (ρ u b) - ρ u (s b) ∈ B') ∧ ∀ b ∈ B, s b ∈ B'
def actionSpansSubquotientEnd (Z B : Submodule K V) : Prop := B ≤ Z ∧ (∀ u, (∀ z ∈ Z, ρ u z ∈ Z) ∧ ∀ z ∈ B, ρ u z ∈ B) ∧
  ∀ f : End K V, (∀ z ∈ Z, f z ∈ Z) → (∀ z ∈ B, f z ∈ B) → ∃ A ∈ span K (Set.range ρ), ∀ z ∈ Z, f z - A z ∈ B
variable {ρ} {Z B Z' B' Z'' B'' : Submodule K V} {s t : End K V}
theorem mapsTo_of_mem_span_range {A : End K V} (a : A ∈ span K (Set.range ρ)) (h : ∀ u, ∀ z ∈ Z, ρ u z ∈ Z) : ∀ z ∈ Z, A z ∈ Z := fun z m =>
  span_induction (p := fun A _ => A z ∈ Z) (by rintro _ ⟨u, rfl⟩; exact h u z m) (zero_mem _) (fun _ _ _ _ => add_mem) (fun c _ _ => smul_mem _ c) a
theorem map_sub_mem_of_isEquivariantSubquotientMap {A : End K V} (a : A ∈ span K (Set.range ρ)) (h : isEquivariantSubquotientMap ρ Z B Z' B' s) : ∀ z ∈ Z, s (A z) - A (s z) ∈ B' := fun z m =>
  span_induction (p := fun A _ => s (A z) - A (s z) ∈ B') (by rintro _ ⟨u, rfl⟩; exact (h.1 z m).2 u) (by simp)
    (fun _ _ _ _ x y => by convert add_mem x y using 1; simp only [LinearMap.add_apply, map_add]; abel)
    (fun c _ _ x => by convert smul_mem _ c x using 1; simp [smul_sub]) a
theorem exists_dual_rank_one_of_actionSpansSubquotientEnd (h : actionSpansSubquotientEnd ρ Z B) {b : V} (n : b ∉ B) : ∃ φ : Dual K V, φ b = 1 ∧ ∀ w ∈ Z, ∃ A ∈ span K (Set.range ρ), ∀ z ∈ Z, φ z • w - A z ∈ B := by
  obtain ⟨φ, a, c⟩ := B.exists_dual_map_eq_bot_of_notMem n inferInstance
  refine ⟨(φ b)⁻¹ • φ, by simp [a], fun w m => h.2.2 (((φ b)⁻¹ • φ).smulRight w) (fun z _ => smul_mem _ _ m) fun z k => ?_⟩
  have : φ z = 0 := (mem_bot K).1 (c ▸ mem_map_of_mem k)
  simp [this]
theorem mem_of_map_mem_of_isEquivariantSubquotientMap (h : actionSpansSubquotientEnd ρ Z B) (h' : actionSpansSubquotientEnd ρ Z' B') (e : isEquivariantSubquotientMap ρ Z B Z' B' s) (n : ∃ z ∈ Z, s z ∉ B') {b : V} (m : b ∈ Z) (k : s b ∈ B') : b ∈ B := by
  by_contra q
  obtain ⟨z, zm, n⟩ := n
  obtain ⟨φ, a, c⟩ := exists_dual_rank_one_of_actionSpansSubquotientEnd h q
  obtain ⟨A, am, c⟩ := c z zm
  have := add_mem (add_mem (e.2 _ (c b m)) (map_sub_mem_of_isEquivariantSubquotientMap am e b m)) (mapsTo_of_mem_span_range am (fun u => (h'.2.1 u).2) _ k)
  simp [a, n] at this
theorem exists_dual_forall_smul_sub_map_mem (h : actionSpansSubquotientEnd ρ Z B) (h' : actionSpansSubquotientEnd ρ Z' B') {b : V} (m : b ∈ Z) (n : s b ∉ B') : ∃ φ : Dual K V, φ (s b) = 1 ∧ ∀ w ∈ Z', ∃ z ∈ Z,
    ∀ t, isEquivariantSubquotientMap ρ Z B Z' B' t → φ (t b) • w - t z ∈ B' := by
  obtain ⟨φ, a, c⟩ := exists_dual_rank_one_of_actionSpansSubquotientEnd h' n
  refine ⟨φ, a, fun w wm => ?_⟩
  obtain ⟨A, am, c⟩ := c w wm
  exact ⟨A b, mapsTo_of_mem_span_range am (fun u => (h.2.1 u).1) _ m, fun t e => by simpa using sub_mem (c _ (e.1 b m).1) (map_sub_mem_of_isEquivariantSubquotientMap am e b m)⟩
theorem isEquivariantSubquotientMap_smul (e : isEquivariantSubquotientMap ρ Z B Z' B' s) (c : K) : isEquivariantSubquotientMap ρ Z B Z' B' (c • s) :=
  ⟨fun b m => ⟨smul_mem _ c (e.1 b m).1, fun u => by simpa [smul_sub] using smul_mem _ c ((e.1 b m).2 u)⟩, fun b m => smul_mem _ c (e.2 b m)⟩
theorem isEquivariantSubquotientMap_mul (e : isEquivariantSubquotientMap ρ Z B Z' B' s) (e' : isEquivariantSubquotientMap ρ Z' B' Z'' B'' t) : isEquivariantSubquotientMap ρ Z B Z'' B'' (t * s) :=
  ⟨fun b m => ⟨(e'.1 _ (e.1 b m).1).1, fun u => by simpa using add_mem (e'.2 _ ((e.1 b m).2 u)) ((e'.1 _ (e.1 b m).1).2 u)⟩, fun b m => e'.2 _ (e.2 b m)⟩
theorem exists_sub_smul_mem_of_isEquivariantSubquotientMap (h : actionSpansSubquotientEnd ρ Z B) (h' : actionSpansSubquotientEnd ρ Z' B') (e : isEquivariantSubquotientMap ρ Z B Z' B' s) (n : ∃ z ∈ Z, s z ∉ B') (e' : isEquivariantSubquotientMap ρ Z B Z' B' t) : ∃ c : K, ∀ z ∈ Z, t z - c • s z ∈ B' := by
  obtain ⟨b, m, n⟩ := n
  obtain ⟨φ, a, c⟩ := exists_dual_forall_smul_sub_map_mem h h' m n
  obtain ⟨z, zm, c⟩ := c _ (e.1 b m).1
  have k := isEquivariantSubquotientMap_smul e (φ (t b))
  have e'' : isEquivariantSubquotientMap ρ Z B Z' B' (t - φ (t b) • s) := ⟨fun b m => ⟨sub_mem (e'.1 b m).1 (k.1 b m).1, fun u => by
    convert sub_mem ((e'.1 b m).2 u) ((k.1 b m).2 u) using 1; simp only [LinearMap.sub_apply, map_sub]; abel⟩, fun b m => sub_mem (e'.2 b m) (k.2 b m)⟩
  refine ⟨φ (t b), by_contra fun q => n ?_⟩
  push Not at q
  simpa [a] using add_mem (c s e) (e.2 _ (mem_of_map_mem_of_isEquivariantSubquotientMap h h' e'' q zm (by simpa [a] using neg_mem (c _ e''))))
theorem exists_isEquivariantSubquotientMap_symm (h : actionSpansSubquotientEnd ρ Z B) (h' : actionSpansSubquotientEnd ρ Z' B') (e : isEquivariantSubquotientMap ρ Z B Z' B' s) (n : ∃ z ∈ Z, s z ∉ B') : ∃ t, isEquivariantSubquotientMap ρ Z' B' Z B t ∧ ∃ z ∈ Z', t z ∉ B := by
  obtain ⟨b, m, q⟩ := id n
  obtain ⟨φ, a, c⟩ := exists_dual_forall_smul_sub_map_mem h h' m q
  obtain ⟨π, hπ⟩ := Z'.subtype.exists_leftInverse_of_injective Z'.ker_subtype
  obtain ⟨g, hg⟩ := projective_lifting_property (((s ∘ₗ Z.subtype).coprod B'.subtype).codRestrict Z' fun y => add_mem (e.1 _ y.1.2).1 (h'.1 y.2.2)) π fun w => by
    obtain ⟨z, zm, c⟩ := c w w.2
    exact ⟨(⟨z, zm⟩, ⟨_, c s e⟩), Subtype.ext (show s z + (φ (s b) • w.1 - s z) = w by simp [a])⟩
  let t : End K V := Z.subtype ∘ₗ .fst _ _ _ ∘ₗ g
  have tm : ∀ w, t w ∈ Z := fun w => (g w).1.2
  have st : ∀ w ∈ Z', w - s (t w) ∈ B' := fun w wm => by
    have : s (t w) + (g w).2 = w := (congrArg Subtype.val (LinearMap.congr_fun hg w)).trans (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨w, wm⟩))
    rw [sub_eq_of_eq_add' this.symm]; exact (g w).2.2
  refine ⟨t, ⟨fun w wm => ⟨tm w, fun u => mem_of_map_mem_of_isEquivariantSubquotientMap h h' e n (sub_mem (tm _) ((h.2.1 u).1 _ (tm _))) ?_⟩, fun w wm => mem_of_map_mem_of_isEquivariantSubquotientMap h h' e n (tm w) ?_⟩, s b, (e.1 b m).1, fun k => q ?_⟩
  · convert sub_mem (sub_mem ((h'.2.1 u).2 _ (st w wm)) (st _ ((h'.2.1 u).1 _ wm))) ((e.1 _ (tm w)).2 u) using 1
    simp only [map_sub]; abel
  · simpa using sub_mem wm (st w (h'.1 wm))
  · simpa using add_mem (st _ (e.1 b m).1) (e.2 _ k)
end
theorem exists_common_divisor_mul_mem_range_algebraMap {R K : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K] (T : Set R) (n : ∃ t ∈ T, t ≠ 0) :
    ∃ g ≠ 0, (∀ t ∈ T, g ∣ t) ∧ ∀ c : K, (∀ t ∈ T, c * algebraMap R K t ∈ (algebraMap R K).range) → c * algebraMap R K g ∈ (algebraMap R K).range := by
  obtain ⟨t, m, n⟩ := n
  obtain ⟨_⟩ : Nonempty (GCDMonoid R) := ⟨UniqueFactorizationMonoid.toGCDMonoid R⟩
  obtain ⟨g, ⟨a, b⟩, c⟩ := (wellFounded_dvdNotUnit (α := R)).has_min {g | g ≠ 0 ∧ ∀ d, (∀ t ∈ T, d ∣ t) → d ∣ g} ⟨t, n, fun d h => h t m⟩
  refine ⟨g, a, fun t m => by_contra fun q => c (gcd g t) ⟨by simp [a], fun d h => dvd_gcd (b d h) (h t m)⟩
    (dvdNotUnit_of_dvd_of_not_dvd (gcd_dvd_left _ _) fun k => q (k.trans (gcd_dvd_right _ _))), fun x h => ?_⟩
  have e : x * algebraMap R K (IsFractionRing.den R x) = algebraMap R K (IsFractionRing.num R x) := by
    conv_lhs => enter [1]; rw [← IsFractionRing.mk'_num_den R x]
    exact IsLocalization.mk'_spec _ _ _
  obtain ⟨r, rfl⟩ := b (IsFractionRing.den R x) fun t m => by
    obtain ⟨r, k⟩ := h t m
    refine (IsFractionRing.num_den_reduced R x).symm.dvd_of_dvd_mul_left ⟨r, IsFractionRing.injective R K ?_⟩
    rw [map_mul, map_mul, ← e, k]; ring
  exact ⟨IsFractionRing.num R x * r, by rw [map_mul, map_mul, ← mul_assoc, e]⟩
section
variable {A : Type} [CommRing A] {g : ℕ}
def alternatingDualBasis : Fin g ⊕ Fin g → Fin g ⊕ Fin g → A := Sum.elim (fun i => Pi.single (.inr i) 1) fun i => -Pi.single (.inl i) 1
def dualBasisCoordinates (v : Fin g ⊕ Fin g → A) : Fin g ⊕ Fin g → A := Sum.elim (fun i => v (.inr i)) fun i => -v (.inl i)
def koszulVector (x : Fin g ⊕ Fin g → A) (i j : Fin g ⊕ Fin g) : Fin g ⊕ Fin g → A := x j • alternatingDualBasis i - x i • alternatingDualBasis j
theorem mu_eq_sum_dualBasisCoordinates (y v : Fin g ⊕ Fin g → A) : mu y v = ∑ i, dualBasisCoordinates v i * y i := by simp [mu, dualBasisCoordinates, sub_eq_add_neg, Finset.sum_add_distrib, mul_comm]
theorem sum_dualBasisCoordinates_smul_alternatingDualBasis (v : Fin g ⊕ Fin g → A) : ∑ i, dualBasisCoordinates v i • alternatingDualBasis i = v := by
  funext j; cases j <;> simp [dualBasisCoordinates, alternatingDualBasis, Pi.single_apply, Finset.sum_apply]
theorem mu_koszulVector (y x : Fin g ⊕ Fin g → A) (i j) : mu y (koszulVector x i j) = y i * x j - y j * x i := by
  cases i <;> cases j <;> simp [mu, koszulVector, alternatingDualBasis, Pi.single_apply, mul_sub, mul_add, Finset.sum_add_distrib] <;> ring
theorem sum_dualBasisCoordinates_smul_koszulVector (x w : Fin g ⊕ Fin g → A) (h : mu x w = 0) (k) : ∑ i, dualBasisCoordinates w i • koszulVector x i k = x k • w := by
  simp only [koszulVector, smul_sub, Finset.sum_sub_distrib, smul_comm _ (x k), ← Finset.smul_sum, sum_dualBasisCoordinates_smul_alternatingDualBasis]
  simp only [smul_smul, ← Finset.sum_smul, ← mu_eq_sum_dualBasisCoordinates, h, zero_smul, sub_zero]
theorem comp_koszulVector {A' : Type} [CommRing A'] (a : A →+* A') (x : Fin g ⊕ Fin g → A) (i j) : a ∘ koszulVector x i j = koszulVector (a ∘ x) i j := by
  funext l; cases i <;> cases j <;> simp [koszulVector, alternatingDualBasis, Pi.single_apply, apply_ite a]
theorem mu_comp_ringHom {A' : Type} [CommRing A'] (a : A →+* A') (x y : Fin g ⊕ Fin g → A) : mu (a ∘ x) (a ∘ y) = a (mu x y) := by simp [mu]
end
end ProPGrothendieck.MarkedExtensions₂.B
