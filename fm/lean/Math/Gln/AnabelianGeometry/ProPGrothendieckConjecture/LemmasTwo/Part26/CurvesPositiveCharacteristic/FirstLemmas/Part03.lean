import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res PowerSeries ProPGrothendieck.CurveTowers.S AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
open scoped IntermediateField
theorem hs_lift {K F S : Type} [Field K] [Field F] [Algebra K F] [Algebra.IsSeparable K F] [CommRing S] (φ : K →+* S) (I : Ideal S) [IsAdicComplete I S] (f : F →+* S ⧸ I)
    (h : ∀ a, f (algebraMap K F a) = Ideal.Quotient.mk I (φ a)) : ∃ g : F →+* S, (∀ a, Ideal.Quotient.mk I (g a) = f a) ∧ ∀ a, g (algebraMap K F a) = φ a := by
  let _ := φ.toAlgebra
  have := Algebra.FormallyEtale.of_isSeparable K F
  obtain ⟨g, e⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := K) (I := I) ⟨f, h⟩
  exact ⟨g, DFunLike.congr_fun e, g.commutes⟩
variable (p : ℕ) [hp : Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F]
def hsS (s : F) : Prop := ∀ a, ∃ b : Fin p → F, a = ∑ i, b i ^ p * s ^ i.1
def hsG (q : ℕ) (W : Subring F) (s : F) : Prop := ∀ S : Subring F, s ∈ S → (∀ c ∈ W, c ^ q ∈ S) → W ≤ S
variable {p}
theorem hs_ind [CharP F p] {W : Subring F} {s : F} (h : hsG p W s) (j : ℕ) : hsG (p ^ j) W s := by
  induction j with
  | zero => exact fun S _ b c m => by simpa using b c m
  | succ j ih => exact fun S a b => h S a (ih (S.comap (frobenius F p)) (pow_mem a p) fun c m => show (c ^ p ^ j) ^ p ∈ S by rw [← pow_mul, ← pow_succ]; exact b c m)
omit hp in
theorem hs_g {W : Subring F} {s : F} (h : hsS p s) (e : ∀ b : Fin p → F, ∑ i, b i ^ p * s ^ i.1 ∈ W → ∀ i, b i ∈ W) : hsG p W s := fun S m o a w => by
  obtain ⟨b, rfl⟩ := h a
  exact sum_mem fun i _ => mul_mem (o _ (e b w i)) (pow_mem m _)
variable [CharP k p] {d : Derivation k F F} {x : F}
theorem hs_x (dx : d x = 1) {u : F} (h : hsS p u) : hsS p x := fun a => by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let A := (frobenius F p).fieldRange
  have sp : Submodule.span A (Set.range fun i : Fin p => u ^ i.1) = ⊤ := eq_top_iff.2 fun a _ => by
    obtain ⟨b, rfl⟩ := h a
    exact sum_mem fun i _ => Submodule.smul_mem _ (⟨_, b i, rfl⟩ : A) (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional A F := ⟨sp ▸ Submodule.fg_span (Set.finite_range _)⟩
  have ir := X_pow_sub_C_irreducible_of_prime hp.out (a := (⟨_, x, rfl⟩ : A)) (by
    rintro ⟨_, b, rfl⟩ e
    have : b ^ p = x := frobenius_inj F p (congrArg Subtype.val e)
    simp [← this, Derivation.leibniz_pow] at dx)
  have li := linearIndependent_pow (K := A) x
  rw [← minpoly.eq_of_irreducible_of_monic ir (by rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _) (Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero),
    Polynomial.natDegree_X_pow_sub_C] at li
  obtain ⟨g, e⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
    ((li.span_eq_top_of_card_eq_finrank' (le_antisymm li.fintype_card_le_finrank (finrank_le_of_span_eq_top sp))).ge (Submodule.mem_top (x := a)))
  choose b hb using fun i => (g i).2
  exact ⟨b, e ▸ Finset.sum_congr rfl fun j _ => congrArg (· * _) (hb j).symm⟩
section
variable {L : Type} [Field L] [Algebra k L]
include k in
theorem hs_q {f g : L⟦X⟧} (h : constantCoeff f = constantCoeff g) (j : ℕ) : X ^ p ^ j ∣ f ^ p ^ j - g ^ p ^ j := by
  have : CharP L⟦X⟧ p := charP_of_injective_algebraMap (algebraMap k L⟦X⟧).injective p
  rw [← sub_pow_char_pow]
  exact pow_dvd_pow_of_dvd (X_dvd_iff.2 (by rw [map_sub, h, sub_self])) _
theorem algHom_powerSeries_ext_constantCoeff (h : hsS p x) (A B : F →ₐ[k] L⟦X⟧) (c : ∀ a, constantCoeff (A a) = constantCoeff (B a)) (e : A x = B x) : A = B := AlgHom.ext fun a => PowerSeries.ext fun j => by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let π := Ideal.Quotient.mk (Ideal.span {(X : L⟦X⟧) ^ p ^ j})
  have := hs_ind (hs_g (W := ⊤) h fun _ _ _ => trivial) j ((π.comp A).eqLocus (π.comp B)) (congrArg π e) (fun z _ => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
    simpa using hs_q (k := k) (c z) j))) (Subring.mem_top a)
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 this)) j (Nat.lt_pow_self hp.out.one_lt)
theorem derivation_algHom_chain_rule (dx : d x = 1) (h : hsS p x) (ψ : F →ₐ[k] L) (δ : Derivation k L L) (a : F) : δ (ψ a) = ψ (d a) * δ (ψ x) := by
  obtain ⟨b, rfl⟩ := h a
  rw [p2L.der, dx, mul_one]
  simp only [map_sum ψ, map_mul, map_pow, map_natCast]
  exact p2L.der δ _
end
omit hp in
theorem hs_co (dx : d x = 1) (h : hsS p x) {t : F →ₐ[k] F⟦X⟧} (ht : IsDiagonalExpansion x t) (a : F) (r : ℕ) : d (coeff r (t a)) = (r + 1) * coeff (r + 1) (t a) := by
  have : CharP F⟦X⟧ p := charP_of_injective_algebraMap (algebraMap k F⟦X⟧).injective p
  let D : Derivation ℤ F⟦X⟧ F⟦X⟧ := .mk' (AddMonoidHom.mk' (fun f => mk (fun r => d (coeff r f)) - CompatibilityTheory.PowerSeries.derivative F f) fun f g => by ext; simp; ring).toIntLinearMap fun f g => by
    have : (mk fun r => d (coeff r (f * g))) = f * (mk fun r => d (coeff r g)) + (mk fun r => d (coeff r f)) * g := by
      ext n
      simp only [coeff_mk, map_add, coeff_mul, map_sum, d.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change _ - CompatibilityTheory.PowerSeries.derivative F (f * g) = f * (_ - CompatibilityTheory.PowerSeries.derivative F g) + g * (_ - CompatibilityTheory.PowerSeries.derivative F f)
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have D1 : ∀ f r, coeff r (D f) = d (coeff r f) - coeff (r + 1) f * (r + 1) := fun f r => (map_sub _ _ _).trans (by rw [coeff_mk, coeff_derivative])
  have D2 : D (t x) = 0 := PowerSeries.ext fun r => by
    rw [D1, ht.2]
    rcases r with _ | _ | r <;> simp [dx, coeff_X]
  obtain ⟨b, rfl⟩ := h a
  have := D1 (t (∑ i, b i ^ p * x ^ i.1)) r
  rw [show D _ = 0 by simp [D2, Derivation.leibniz_pow], map_zero, eq_comm, sub_eq_zero, mul_comm] at this
  exact this
variable [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
omit hp [CharP k p] in
theorem hs_L {V : Place k F} {u : F} (h : IsUnif V u) : ∃ r : F →ₗ[k] k, p2L V.1 u r := by
  have n : u⁻¹ ∉ V.1 := by rw [mem_iff_ord, ord_inv, ord_unif V h]; simp
  obtain ⟨r, a, b, c⟩ := p2_ex V.2.1 n
  refine ⟨r, V.2.1, n, fun z m => ?_, fun z m => (exists_value_thm V m).imp fun c e => ?_, a, b, c⟩
  · have : z ≠ 0 := fun e => m (e ▸ zero_mem _)
    rw [mem_iff_ord] at m ⊢
    rw [ord_inv, ord_mul V this h.1, ord_unif V h]
    omega
  · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (h.2.2 _ e) zero_le
omit hp [CharP k p] in
theorem essFiniteType_and_trdeg_eq_one₂ : Algebra.EssFiniteType k F ∧ Algebra.trdeg k F = 1 := by
  obtain ⟨x, ht⟩ := exists_transcendental_functionField (k := k) (F := F)
  have := finiteDimensional_adjoin_of_transcendental₅ ht
  constructor
  · have := IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (F := k) (Set.finite_singleton x))
    exact .comp _ k⟮x⟯ _
  · have := IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors (Polynomial k))
    rw [← trdeg_add_eq k k⟮x⟯, trdeg_eq_zero (A := F), add_zero, ← (RatFunc.algEquivOfTranscendental _ ht).trdeg_eq, ← trdeg_add_eq k (Polynomial k), trdeg_eq_zero (R := Polynomial k)]
    simp
theorem hs_u {V : Place k F} {u : F} (h : IsUnif V u) : hsS p u := fun a => by
  obtain ⟨r, l⟩ := hs_L h
  have := (essFiniteType_and_trdeg_eq_one₂ (k := k) (F := F)).1
  exact ((exists_pow_mul_mem_and_eq_sum_pow_prime (E := F) (p := p) F essFiniteType_and_trdeg_eq_one₂.2).2 V.1 u r l a).2
theorem hs_t (dx : d x = 1) (h : hsS p x) : ∃ t : F →ₐ[k] _, IsDiagonalExpansion x t := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have ht : Transcendental k x := fun a => by
    obtain ⟨c, rfl⟩ := const_of_algebraic a
    simp at dx
  have := finiteDimensional_adjoin_of_transcendental₅ ht
  have : Algebra.IsSeparable k⟮x⟯ F := (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun a _ => hs_ind (hs_g (W := ⊤) h fun _ _ _ => trivial) _ (separableClosure k⟮x⟯ F).toSubring
    ((separableClosure k⟮x⟯ F).algebraMap_mem (IntermediateField.AdjoinSimple.gen k x)) (fun c _ => by
      obtain ⟨z, e⟩ := IsPurelyInseparable.exponent_def' (separableClosure k⟮x⟯ F) p c
      exact Set.mem_of_eq_of_mem e.symm z.2) (Subring.mem_top a))
  let ε : F⟦X⟧ →ₐ[k] F := ⟨constantCoeff, fun _ => by simp [PowerSeries.algebraMap_apply]⟩
  let φ : k⟮x⟯ →ₐ[k] F⟦X⟧ := (IsLocalization.liftAlgHom (M := nonZeroDivisors (Polynomial k)) (f := Polynomial.aeval (C x + X)) fun y => isUnit_iff_constantCoeff.2 (Ne.isUnit fun e =>
    nonZeroDivisors.coe_ne_zero y (transcendental_iff.1 ht _ (by simpa [ε] using (Polynomial.aeval_algHom_apply ε (C x + X) y).trans e)))).comp (RatFunc.algEquivOfTranscendental x ht).symm.toAlgHom
  have φx : φ (IntermediateField.AdjoinSimple.gen k x) = C x + X := by
    have := RatFunc.algEquivOfTranscendental_algebraMap x ht Polynomial.X
    rw [Polynomial.aeval_X] at this
    rw [← this]
    simp [φ, -RatFunc.algebraMap_X, -RatFunc.algEquivOfTranscendental_algebraMap]
  have e : ε.comp φ = k⟮x⟯.val := IntermediateField.adjoin_algHom_ext k (by
    rintro _ rfl
    exact (congrArg ε φx).trans (by simp [ε]))
  have q : ∀ f g : F⟦X⟧, Ideal.Quotient.mk (Ideal.span {X}) f = Ideal.Quotient.mk _ g ↔ constantCoeff f = constantCoeff g := fun f g => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero]
  obtain ⟨g, g1, g2⟩ := hs_lift φ.toRingHom (Ideal.span {X}) ((Ideal.Quotient.mk _).comp C) fun a => (q _ _).2 (DFunLike.congr_fun e a).symm
  exact ⟨⟨g, fun c => (g2 (algebraMap k _ c)).trans (φ.commutes c)⟩, fun a => (q _ _).1 (g1 a), (g2 (IntermediateField.AdjoinSimple.gen k x)).trans φx⟩
theorem hs_fin (dx : d x = 1) (h : hsS p x) : {V : Place k F | ¬ ∃ c, IsUnif V (x - algebraMap k _ c)}.Finite := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨Y, hY⟩ := IntermediateField.fg_top_iff.2 (essFiniteType_and_trdeg_eq_one₂ (k := k) (F := F)).1
  choose P p1 Q q1 e using fun a => IntermediateField.mem_adjoin_iff_div.1 (hY.ge (IntermediateField.mem_top (x := a)))
  choose b hb using h
  let Z : Set F := insert x (Y ∪ Set.range fun z : Y × Fin p => (Q (b z.1 z.2))⁻¹)
  have le : Algebra.adjoin k (Y : Set F) ≤ Algebra.adjoin k Z := Algebra.adjoin_mono fun _ m => .inr (.inl m)
  have G : hsG p (Algebra.adjoin k Z).toSubring x := fun S m o => by
    let S' : Subalgebra k F := { S.toSubsemiring with
      algebraMap_mem' := fun c => by
        obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
        rw [map_pow]
        exact o _ (Subalgebra.algebraMap_mem _ c) }
    have l1 : Algebra.adjoin k (Y : Set F) ≤ S' := Algebra.adjoin_le fun y w => (hb y).symm ▸ S.sum_mem fun i _ => S.mul_mem (o _ (by
      rw [e (b y i), div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le (p1 _)) (Algebra.subset_adjoin (.inr (.inr ⟨(⟨y, w⟩, i), rfl⟩))))) (pow_mem m _)
    refine Algebra.adjoin_le (S := S') ?_
    rintro z (rfl | w | ⟨y, w⟩)
    exacts [m, l1 (Algebra.subset_adjoin w), by
      have := S.mul_mem (pow_mem (show z⁻¹ ∈ S from l1 (by simpa [← w] using q1 _)) (p - 1)) (o z (Algebra.subset_adjoin (.inr (.inr ⟨y, w⟩))))
      obtain rfl | z0 := eq_or_ne z 0
      · exact zero_mem _
      rwa [← pow_sub_one_mul hp.out.ne_zero z, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ z0, one_pow, one_mul] at this]
  refine (((Y.finite_toSet.union (Set.finite_range _)).insert x : Z.Finite).biUnion fun z _ => finite_setOf_poles₃ (k := k) z).subset fun V n => by_contra fun m => n ?_
  have zv : Algebra.adjoin k Z ≤ { V.1.toSubring.toSubsemiring with algebraMap_mem' := V.2.1 } := Algebra.adjoin_le fun z w => by_contra fun o => m (Set.mem_biUnion w o)
  obtain ⟨c, hc⟩ := exists_value_thm V (zv (Algebra.subset_adjoin (.inl rfl)))
  obtain ⟨u, hu⟩ := exists_isUnif_thm V
  obtain ⟨r, l⟩ := hs_L hu
  set w := x - algebraMap k F c with hw
  have w1 := ((val_lt_one_iff V w).1 hc).resolve_left fun z => by simpa [dx, hw] using congrArg d z
  have wv := aeval_mem_place₁₀ V ((mem_iff_ord V w).2 (by omega))
  have dv : ∀ a ∈ Algebra.adjoin k Z, a ≠ 0 → ord V w ∣ ord V a := fun a m a0 => by
    let j := (ord V a).toNat
    let S : Subring F :=
      { carrier := {a | ∃ P : Polynomial k, ∃ z ∈ V.1, a = Polynomial.aeval w P + u ^ p ^ j * z}
        mul_mem' := by
          rintro _ _ ⟨P, y, a, rfl⟩ ⟨Q, z, b, rfl⟩
          exact ⟨P * Q, _, add_mem (add_mem (mul_mem (wv P) b) (mul_mem (wv Q) a)) (mul_mem (pow_mem l.s1 (p ^ j)) (mul_mem a b)), by rw [map_mul]; ring⟩
        one_mem' := ⟨1, 0, zero_mem _, by simp⟩
        add_mem' := by
          rintro _ _ ⟨P, y, a, rfl⟩ ⟨Q, z, b, rfl⟩
          exact ⟨P + Q, _, add_mem a b, by rw [map_add]; ring⟩
        zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
        neg_mem' := by
          rintro _ ⟨P, y, a, rfl⟩
          exact ⟨-P, _, neg_mem a, by rw [map_neg]; ring⟩ }
    obtain ⟨P, z, zm, ez⟩ := hs_ind G j S ⟨Polynomial.X + Polynomial.C c, 0, zero_mem _, by simp [hw]⟩ (fun y o => by
      obtain ⟨β, t⟩ := l.ev y (zv o)
      exact ⟨Polynomial.C β ^ p ^ j, _, pow_mem t (p ^ j), by rw [map_pow, Polynomial.aeval_C, ← mul_pow, ← add_pow_char_pow, mul_comm u, inv_mul_cancel_right₀ hu.1, add_sub_cancel]⟩) m
    have := ord_add_of_lt V (g := -(u ^ p ^ j * z)) a0 (or_iff_not_imp_left.2 fun n => by
      rw [ord_neg, ord_mul V (pow_ne_zero _ hu.1) (fun e => n (by simp [e])), ord_pow, ord_unif V hu]
      have := (mem_iff_ord V z).1 zm
      have := Nat.lt_pow_self hp.out.one_lt (n := j)
      omega)
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add.2 ez] at this
    obtain ⟨n, t⟩ := exists_ord_aeval_eq_mul_ord (F := F) P fun e => this.1 (by simp [e])
    exact ⟨n, by rw [← this.2, (t V w (by omega)).2, mul_comm]⟩
  have u0 := div_ne_zero_iff.1 (e u ▸ hu.1)
  have := dvd_sub (dv _ (le (p1 u)) u0.1) (dv _ (le (q1 u)) u0.2)
  rw [← ord_div V u0.1 u0.2, ← e, ord_unif V hu] at this
  exact ⟨c, isUnif_of_ord V (Int.eq_one_of_dvd_one (zero_le_one.trans w1) this)⟩
theorem hs_K (dx : d x = 1) (h : hsS p x) : ∃ K, IsDivisorOfDualForm d K := by
  have n : ∀ (V : Place k F) u, IsUnif V u → d u ≠ 0 := fun V u o z => by
    obtain ⟨b, e⟩ := hs_u (p := p) o x
    rw [e, p2L.der, z, mul_zero] at dx
    exact zero_ne_one dx
  have le : ∀ (V : Place k F) u u', IsUnif V u → IsUnif V u' → ord V (d u) ≤ ord V (d u') := fun V u u' o o' => by
    obtain ⟨r, l⟩ := hs_L o
    obtain ⟨r', l'⟩ := hs_L o'
    have := (mem_iff_ord V _).1 (l.reg d l'.s1 (hs_u (p := p) o u'))
    rw [ord_div V (n V _ o') (n V _ o)] at this
    omega
  choose u hu using exists_isUnif_thm (k := k) (F := F)
  have e : ∀ V u', IsUnif V u' → -ord V (d (u V)) = -ord V (d u') := fun V u' o => congrArg _ (le_antisymm (le V _ _ (hu V) o) (le V _ _ o (hu V)))
  exact ⟨.ofSupportFinite (fun V => -ord V (d (u V))) ((hs_fin dx h).subset fun V m ⟨c, o⟩ => m ((e V _ o).trans (by simp [dx, ord_one]))), fun V u' o => ⟨n V _ o, e V _ o⟩⟩
include hp in
theorem hs_V {t : F →ₐ[k] F⟦X⟧} {V : Place k F} {u : F} (ht : IsDiagonalExpansion u t) (hu : IsUnif V u) : ∀ a ∈ V.1, (∀ r, coeff r (t a) ∈ V.1) ∧ ∀ m : ℕ, OrderAtPlaceBound V m a ↔ ∀ r < m, HasValueAtPlace₉ V (coeff r (t a)) 0 := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨ρ, l⟩ := hs_L hu
  have cC : ∀ a ∈ V.1, ∀ r, coeff r (C a) ∈ V.1 := fun a m r => by rw [coeff_C]; split_ifs; exacts [m, zero_mem _]
  have c1 : ∀ a ∈ V.1, ∀ r, coeff r (t a) ∈ V.1 := fun a m j => by
    let S : Subring F :=
      { carrier := {a | ∀ r < p ^ j, coeff r (t a) ∈ V.1}
        mul_mem' := fun a b r o => by
          rw [map_mul, coeff_mul]
          exact sum_mem fun z w => have := Finset.HasAntidiagonal.mem_antidiagonal.1 w; mul_mem (a _ (by omega)) (b _ (by omega))
        one_mem' := fun r _ => by simpa only [map_one] using cC 1 (one_mem _) r
        add_mem' := fun a b r o => by rw [map_add, map_add]; exact add_mem (a r o) (b r o)
        zero_mem' := fun r _ => by simp
        neg_mem' := fun a r o => by rw [map_neg, map_neg]; exact neg_mem (a r o) }
    refine hs_ind (hs_g (W := V.1.toSubring) (hs_u hu) fun b => l.bas) j S (fun r _ => ?_) (fun c w r o => ?_) m j (Nat.lt_pow_self hp.out.one_lt)
    · rw [ht.2, map_add, coeff_X]
      exact add_mem (cC u l.s1 r) (by split_ifs; exacts [one_mem _, zero_mem _])
    · have := X_pow_dvd_iff.1 (hs_q (k := k) (f := t c) (g := C c) (ht.1 c) j) r o
      rw [map_sub, sub_eq_zero, ← map_pow, ← map_pow] at this
      exact this ▸ cC _ (pow_mem w _) r
  refine fun a w => ⟨c1 a w, fun m => ?_⟩
  simp only [HasValueAtPlace₉, map_zero, sub_zero]
  induction m generalizing a with
  | zero => exact iff_of_true (Or.inr ((mem_iff_ord V a).1 w)) (by simp)
  | succ m ih =>
    rw [Nat.forall_lt_succ_left, coeff_zero_eq_constantCoeff, ht.1]
    by_cases v : V.1.valuation a < 1
    · obtain ⟨a, rfl⟩ : ∃ a', a = u * a' := ⟨a / u, (mul_div_cancel₀ a hu.1).symm⟩
      obtain rfl | a0 := eq_or_ne a 0
      · simp [OrderAtPlaceBound]
      have o := ord_mul V hu.1 a0
      rw [ord_unif V hu] at o
      have := ((val_lt_one_iff V _).1 v).resolve_left (mul_ne_zero hu.1 a0)
      have w' := (mem_iff_ord V a).2 (by omega)
      refine .trans (by simp only [OrderAtPlaceBound, a0, mul_ne_zero hu.1 a0, false_or]; omega) ((ih a w').trans (.trans (forall₂_congr fun r _ => ?_) (and_iff_right v).symm))
      have s : V.1.valuation (u * coeff (r + 1) (t a)) < 1 := by
        rw [map_mul]
        exact (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 (c1 a w' _))).trans_lt hu.2.1
      rw [map_mul, ht.2, add_mul, map_add, coeff_C_mul, coeff_succ_X_mul]
      exact ⟨V.1.valuation.map_add_lt s, fun z => by simpa using V.1.valuation.map_sub_lt z s⟩
    · exact iff_of_false (fun g => v ((val_lt_one_iff V a).2 (g.imp_right fun _ => by omega))) fun g => v g.1
theorem hs_holds : HS := by
  intro p _ k _ _ _ Y d x dx
  obtain ⟨V⟩ := nonempty_place₃ (k := k) (F := Y.F)
  obtain ⟨u, hu⟩ := exists_isUnif_thm V
  have h := hs_x dx (hs_u (p := p) hu)
  exact ⟨hs_t dx h, hs_K dx h, hs_fin dx h, fun L _ _ => ⟨algHom_powerSeries_ext_constantCoeff h, derivation_algHom_chain_rule dx h⟩, fun t ht => ⟨hs_co dx h ht, fun V c o => hs_V (p := p) ⟨ht.1, by
    rw [map_sub, ht.2, AlgHom.commutes, map_sub, add_sub_right_comm, PowerSeries.algebraMap_apply]⟩ o⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
