import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem newton_multiset_eq_of_card_eq_of_powerSums_eq [CharZero Om] {A B : Multiset Om} (hc : A.card = B.card) (h : ∀ j, psm A (j + 1) = psm B (j + 1)) : A = B := by
  have h0 : ∀ j, psm A j = psm B j := fun j => by
    cases j with
    | zero => simp [psm, hc]
    | succ j => exact h j
  have h1 : ∀ f : Om[X], (A.map f.eval).sum = (B.map f.eval).sum := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add, Multiset.sum_map_add, hp, hq]
    | monomial n a => simp only [eval_monomial, Multiset.sum_map_mul_left]; exact congrArg _ (h0 n)
  ext a
  let s := (A + B).toFinset.erase a
  have h2 : ∀ M : Multiset Om, M ≤ A + B → (M.map (∏ b ∈ s, (X - C b)).eval).sum = M.count a * ∏ b ∈ s, (a - b) := fun M hM => by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih ((Multiset.le_cons_self _ _).trans hM), eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      by_cases e : x = a
      · subst e; simp [add_mul, add_comm]
      · rw [Finset.prod_eq_zero (i := x) (Finset.mem_erase.2 ⟨e, Multiset.mem_toFinset.2 (Multiset.mem_of_le hM (Multiset.mem_cons_self _ _))⟩) (sub_self _),
          Multiset.count_cons_of_ne (Ne.symm e), zero_add]
  have h3 := h1 (∏ b ∈ s, (X - C b))
  rw [h2 A (Multiset.le_add_right _ _), h2 B (Multiset.le_add_left _ _)] at h3
  exact_mod_cast mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun b hb => sub_ne_zero.2 (Finset.mem_erase.1 hb).1.symm) h3

theorem exists_eq_of_isolated_term (hI : EigenvalueFamilyIndependence) {I J R R' : Type} [Fintype R] [Fintype R'] [Nonempty J] (la : R → I → J → Om) (la' : R' → I → J → Om) (c : R → Om) (c' : R' → Om) (r₀ : R)
    (h : ∀ (T : Finset I) (j : I → J), ∑ r, c' r * ∏ i ∈ T, la' r i (j i) = ∑ r, c r * ∏ i ∈ T, la r i (j i)) (h0 : c r₀ ≠ 0)
    (h1 : ∀ r, {i | la r i ≠ la r₀ i}.Finite → r = r₀) (h2 : ∀ r s, {i | la' r i ≠ la' s i}.Finite → r = s) : ∃ r, la' r = la r₀ := by
  have key : ∀ (μ : R → I → J → Om) (μ' : R' → I → J → Om) (d : R → Om) (d' : R' → Om),
      (∀ (T : Finset I) (j : I → J), ∑ r, d' r * ∏ i ∈ T, μ' r i (j i) = ∑ r, d r * ∏ i ∈ T, μ r i (j i)) →
      (∀ r, {i | μ r i ≠ μ r₀ i}.Finite → r = r₀) → ∑ r, (if {i | μ' r i ≠ μ r₀ i}.Finite then d' r else 0) = d r₀ := fun μ μ' d d' e e1 => by
    have := hI I J (R ⊕ R') Om (Sum.elim μ μ') (Sum.elim (-d) d') (Sum.inl r₀) fun T j => by
      simp [Fintype.sum_sum_type, e T j]
    rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_eq_single r₀ (fun r _ hr => by exact if_neg fun H => hr (e1 r H)) (by simp)] at this
    simp only [Sum.elim_inl, Sum.elim_inr, ne_eq, not_true_eq_false, Set.setOf_false, Set.finite_empty, if_true, Pi.neg_apply] at this
    exact (neg_add_eq_zero.1 this).symm
  have k1 := key la la' c c' h h1
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (k1 ▸ h0)
  have hr' : {i | la' r i ≠ la r₀ i}.Finite := by by_contra e; exact hr (if_neg e)
  have hu : ∀ s, {i | la' s i ≠ la r₀ i}.Finite → s = r := fun s hs => h2 _ _ ((hs.union hr').subset fun i hi => by
    by_contra e; simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at e; exact hi (e.1.trans e.2.symm))
  rw [Finset.sum_eq_single r (fun s _ hs => if_neg fun H => hs (hu s H)) (by simp), if_pos hr'] at k1
  refine ⟨r, funext fun x => funext fun y => ?_⟩
  have hf : ∀ f g : I → J → Om, {i | (if i = x then 1 else f i) ≠ (if i = x then 1 else g i)}.Finite → {i | f i ≠ g i}.Finite := fun f g H =>
    (H.insert x).subset fun i hi => by
      by_cases e : i = x
      · exact Or.inl e
      · exact Or.inr (by simpa [e] using hi)
  have hp : ∀ (f : I → J → Om) (T : Finset I) (j : I → J), f x y * ∏ i ∈ T, (if i = x then 1 else f i) (j i) = ∏ i ∈ insert x (T.erase x), f i (Function.update j x y i) := fun f T j => by
    rw [Finset.prod_insert (Finset.notMem_erase _ _), Function.update_self, ← Finset.prod_erase T (a := x) (by simp)]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.1 hi).1]
  have k2 := key (fun s i => if i = x then 1 else la s i) (fun s i => if i = x then 1 else la' s i) (fun s => c s * la s x y) (fun s => c' s * la' s x y)
    (fun T j => by simp only [mul_assoc, hp, h]) fun s hs => h1 s (hf _ _ hs)
  rw [Finset.sum_eq_single r (fun s _ hs => if_neg fun H => hs (hu s (hf _ _ H))) (by simp), if_pos, k1] at k2
  · exact mul_left_cancel₀ h0 k2
  · exact hr'.subset fun i hi e => hi (by simp only [e])

theorem exists_addChar_ne_one (ka Om : Type) [Field ka] [Finite ka] [Field Om] [CharZero Om] [IsAlgClosed Om] : ∃ ψ : AddChar ka Om, ψ ≠ 1 := by
  haveI : NeZero ((Monoid.exponent (Multiplicative ka) : ℕ) : Om) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative ka) Om (a := Multiplicative.ofAdd (1 : ka)) (by simp)
  refine ⟨AddChar.toMonoidHomEquiv.symm ((Units.coeHom Om).comp φ), fun e => hφ ?_⟩
  have := DFunLike.congr_fun e 1
  ext; simpa using this

theorem cusp_mono₂ {sq : Om} {S S' : ValuationSubringSet K} {A : Sat ka K Om} (h : ∀ V : P ka K, V.1 ∈ S → V.1 ∈ S') (H : Cusp k sq S A) : Cusp k sq S' A := by
  obtain ⟨h1, φ, N, h2, h3, h4⟩ := H
  exact ⟨h1, φ, N, h2, h3, fun V hV => h4 V fun e => hV (h V e)⟩

theorem cusp_satake_card {sq : Om} {S : ValuationSubringSet K} {A : Sat ka K Om} (H : Cusp k sq S A) {V : P ka K} (hV : V.1 ∉ S) : (A V).card = k := by
  obtain ⟨h1, φ, N, h2, h3, h4⟩ := H
  exact (h4 V hV).2.1

theorem es_congr_of_eq_off_support (X : Ce ka K) (D : WeightData ka K Om k) (N' : B.HDiv X.kb X.L) (sq : Om) {A A' : Sat X.kb X.L Om} (h : ∀ V, N' V = 0 → A V = A' V) :
    HeckeEigenspace X D N' sq A = HeckeEigenspace X D N' sq A' := by
  unfold HeckeEigenspace
  congr 1
  funext φ
  exact propext (forall_congr' fun V => forall_congr' fun hV => by rw [h V hV])

theorem prod_ev_twist (sq : Om) {c : Om} (hc : c ≠ 0) (A A' : Sat ka K Om) (l : List (P ka K × ℤ)) (h : ∀ a ∈ l, A' a.1 = A.tw c a.1) :
    (l.map (ev k sq A')).prod = c ^ dl l * (l.map (ev k sq A)).prod := by
  induction l with
  | nil => simp [dl]
  | cons a l ih =>
    have e : ev k sq A' a = c ^ ((a.1.deg : ℤ) * a.2) * ev k sq A a := by
      simp only [ev, h a (by simp), Sat.tw, Multiset.map_map, Function.comp_def, mul_zpow, Multiset.sum_map_mul_left, _root_.zpow_mul, _root_.zpow_natCast]; ring
    rw [List.map_cons, List.prod_cons, ih fun a ha => h a (by simp [ha]), e]
    simp only [dl, List.map_cons, List.sum_cons, List.prod_cons, zpow_add₀ hc]; ring

theorem trace_sum_eq_zero_of_not_dvd [CharZero Om] [IsAlgClosed Om] (hT : TwistsShareCoefficient) (X : Ce ka K) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (D : WeightData ka K Om k) (N' : B.HDiv X.kb X.L) (hD : D.IsValidWeightData) (hN : IsPullbackDivisor X D.N N') (hb : 1 ≤ D.b)
    {sq : Om} (hs : sq ^ 2 = Nat.card X.kb) {Φ₀ : ExtendedMatrixFamily X k → Om} (hΦ : IsShiftedBaseKernel X D 0 Φ₀) {n : ℕ} {A : Fin n → Sat X.kb X.L Om}
    (h2 : ∀ A' : Sat X.kb X.L Om, HeckeEigenspace X D N' sq A' ≠ ⊥ ↔ ∃ i, ∀ V, N' V = 0 → A' V = A i V) (h3 : ∀ i i', (∀ V, N' V = 0 → A i V = A i' V) → i = i')
    (l : List (P X.kb X.L × ℤ)) (hl : ∀ a ∈ l, N' a.1 = 0) (hd : ¬ (D.b : ℤ) ∣ dl l) :
    ∑ i, trc X (HeckeEigenspace X D N' sq (A i)) (Rop X N' Φ₀) * (l.map (ev k sq (A i))).prod = 0 := by
  haveI : NeZero ((D.b : ℕ) : Om) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨c, hc⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Om D.b
  have hc0 : c ≠ 0 := hc.ne_zero (by omega)
  have t := fun i => hT ka K X Om k hX hk ‹_› D N' hD hN sq c (A i) Φ₀ hs hΦ ((h2 _).2 ⟨i, fun _ _ => rfl⟩)
  choose σ hσ using fun i => (h2 _).1 ((t i).1.2 hc.pow_eq_one)
  have hi : Function.Injective σ := fun i i' e => h3 i i' fun V hV => by
    have := (hσ i V hV).trans (e ▸ (hσ i' V hV).symm)
    exact Multiset.map_injective (mul_right_injective₀ (pow_ne_zero _ hc0)) this
  have e := (Finite.injective_iff_bijective.1 hi).sum_comp fun i => trc X (HeckeEigenspace X D N' sq (A i)) (Rop X N' Φ₀) * (l.map (ev k sq (A i))).prod
  have e2 : ∀ i, trc X (HeckeEigenspace X D N' sq (A (σ i))) (Rop X N' Φ₀) * (l.map (ev k sq (A (σ i)))).prod =
      c ^ dl l * (trc X (HeckeEigenspace X D N' sq (A i)) (Rop X N' Φ₀) * (l.map (ev k sq (A i))).prod) := fun i => by
    rw [← es_congr_of_eq_off_support X D N' sq (hσ i), (t i).2 hc.pow_eq_one, prod_ev_twist sq hc0 (A i) _ l fun a ha => (hσ i _ (hl a ha)).symm]; ring
  simp only [e2, ← Finset.mul_sum] at e
  by_contra h
  exact hd ((hc.zpow_eq_one_iff_dvd _).1 (mul_right_cancel₀ h (e.trans (one_mul _).symm)))
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
