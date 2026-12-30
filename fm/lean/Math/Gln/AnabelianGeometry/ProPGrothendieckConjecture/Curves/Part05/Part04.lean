import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part06
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)

theorem a3_prod {F I : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (S : Finset I) {e : I → F} (h : ∀ i ∈ S, v (1 - e i) < 1) : v (1 - ∏ i ∈ S, e i) < 1 :=
  Finset.prod_induction e (fun a => v (1 - a) < 1) (fun a b i j => by
    rw [show 1 - a * b = 1 - a + (1 - b) - (1 - a) * (1 - b) by ring]
    exact abv_sub_lt_of_lt_of_lt na (abv_add_lt_of_lt_of_lt na i j) (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) i j.le)) (by simp) h
theorem a3_ext {L F : Type} [Field L] [Field F] [Algebra L F] {y a : F} {f g : F →+* F} (h : ∀ c, f (algebraMap L F c) = g (algebraMap L F c)) (e : f y = g y) (m : a ∈ L⟮y⟯) : f a = g a :=
  (adjoin_simple_le_iff (K := (f.eqLocusField g).toIntermediateField h)).2 e m

theorem a3_alg {p : ℕ} [Fact p.Prime] {M F : Type} [Field M] [Field F] [Algebra (Qb p) M] [Algebra (Qb p) F] [Algebra M F] [IsScalarTower (Qb p) M F] [Algebra.IsAlgebraic M F] [Algebra ℚ_[p] F]
    [IsScalarTower ℚ_[p] (Qb p) F] {n : ℕ} (h : IsFunctionFieldOfGenus (Qb p) M n) {x : F} (hx : Transcendental ℚ_[p] x) : Algebra.IsAlgebraic ℚ_[p]⟮x⟯ F := by
  obtain ⟨_, _, _, -⟩ := h
  have := IsLocalization.isAlgebraic (RatFunc (Qb p)) (nonZeroDivisors (Qb p)[X])
  have e : Algebra.trdeg ℚ_[p] F = 1 := by
    rw [← trdeg_add_eq ℚ_[p] (Qb p), ← trdeg_add_eq (Qb p) M, ← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Qb p)[X], Polynomial.trdeg_of_isDomain]
    simp only [trdeg_eq_zero, zero_add, add_zero]
  have := (((algebraicIndependent_unique_type_iff (x := fun _ : Unit => x)).2 hx).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [e])).isAlgebraic_field
  rwa [Set.range_const] at this

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
  {L : IntermediateField (Qb p) F} {y : F} {ρ : ZMod p → F →+* F} {ω : ZMod p → Qb p} (hL : ∀ i, ∀ a ∈ L, ρ i a = a) (hy : ∀ i, ρ i y = algebraMap _ F (ω i) * y) (hω : ∀ i, ω i ^ p = 1) (h0 : ∀ a, ρ 0 a = a)
  (tr : ∀ a ∈ L⟮y⟯, ∑ i, ρ i a ∈ L) [Algebra ℚ_[p] F] [IsScalarTower ℚ_[p] (Qb p) F] {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra K F] [IsScalarTower ℚ_[p] K F] (kl : ∀ r, algebraMap K F r ∈ L)
include na vc hL hy hω h0 tr kl
theorem a3_app {t : K} (h : ∀ i ≠ 0, ∃ e ∈ L⟮y⟯, IsIntegral (Algebra.adjoin (Qb p) {algebraMap K F t}) e ∧ (∀ j, v (ρ j e) ≤ 1) ∧ v (1 - e) < 1 ∧ v (ρ i e) < 1) :
    ∃ S : Set F, S.Finite ∧ ∀ ε > 0, ∃ s ∈ adjoin K S, s ∈ L ∧ v (y - s) < ε ∧ ∀ r : K, IsIntegral (Algebra.adjoin ℚ_[p] {t}) (r • y) → IsIntegral (Algebra.adjoin ℚ_[p] {t}) (r • s) := by
  choose! e m ie b d s using h
  set f := ∏ i ∈ Finset.univ.erase 0, e i with hf
  obtain ⟨δ, δ1, d1, d2⟩ := a3_del (ρ := ρ) (e := f) (a3_prod na _ fun i o => d i (Finset.ne_of_mem_erase o)) fun i o => by
    rw [hf, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨o, Finset.mem_univ i⟩), map_mul, map_mul, map_prod, map_prod]
    exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) (s i o) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun j q => b j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase q)) i)
  have mf : f ∈ L⟮y⟯ := prod_mem fun i o => m i (Finset.ne_of_mem_erase o)
  have fi : IsIntegral (Algebra.adjoin ℚ_[p] {t}) f := a3_dn (IsIntegral.prod _ fun i o => ie i (Finset.ne_of_mem_erase o))
  refine ⟨Set.range (ρ · f) ∪ Set.range (ρ · y), (Set.finite_range _).union (Set.finite_range _), fun ε ε0 => ?_⟩
  have y1 : 0 < v y + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ε0 y1) δ1
  obtain ⟨k1, k2⟩ := a3_pow na δ1.le d1 d2 n
  refine ⟨∑ i, ρ i ((1 - (1 - f ^ n) ^ n) * y), sum_mem fun i _ => ?_, tr _ (mul_mem (sub_mem (one_mem _) (pow_mem (sub_mem (one_mem _) (pow_mem mf n)) n)) (mem_adjoin_simple_self L y)),
    (a3_tr na h0 k1 k2 (r := v y + 1) fun i => ?_).trans_lt ((lt_div_iff₀ y1).1 hn), fun r o => ?_⟩
  · simp only [map_mul, map_sub, map_pow, map_one]
    exact mul_mem (sub_mem (one_mem _) (pow_mem (sub_mem (one_mem _) (pow_mem (subset_adjoin _ _ (.inl ⟨i, rfl⟩)) n)) n)) (subset_adjoin _ _ (.inr ⟨i, rfl⟩))
  · rw [hy, map_mul, vc, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rw [← norm_pow, hω, norm_one])]
    simp
  · rw [Finset.smul_sum]
    refine IsIntegral.sum _ fun i _ => a3_eq (((isIntegral_one.sub ((isIntegral_one.sub (fi.pow n)).pow n)).mul o).map_of_comp_eq (RingHom.id (Algebra.adjoin ℚ_[p] {t})) (ρ i) (RingHom.ext fun u => (hL i _ (kl u.1)).symm)) ?_
    rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm, map_mul (ρ i) (algebraMap K F r), hL i _ (kl r)]
omit vc hL hy hω h0 tr kl [Algebra ℚ_[p] F] [IsScalarTower ℚ_[p] (Qb p) F] in
theorem gauss_part05_lemma1 {x : F} (h : ResidueNotPthPower v L x) : v x = 1 ∧ isGaussNormValuation (Qb p) v x ∧ isGaussNormValuation (Qb p) v x⁻¹ := by
  obtain ⟨xL, x1, rd⟩ := h
  have g : isGaussNormValuation (Qb p) v x := a3_low na x1 fun c => by
    obtain ⟨b, q⟩ := IsAlgClosed.exists_pow_nat_eq (-c) hp.out.pos
    simpa [← map_pow, q] using rd _ (L.algebraMap_mem b)
  replace x1 : v x = 1 := le_antisymm x1 (by have := g X 1; simpa using this)
  have x0 : x ≠ 0 := fun u => by simp [u] at x1
  refine ⟨x1, g, a3_low na (by simp [x1]) fun c => ?_⟩
  have := g (1 + C c * X) 0
  rw [show x⁻¹ + algebraMap _ _ c = (1 + algebraMap _ _ c * x) / x by field_simp, map_div₀, x1, div_one]
  simpa using this
theorem a3_fin [Algebra.IsAlgebraic K F] {t : K} {x : F} (hx : algebraMap K F t = x) (ht : ℚ_[p]⟮t⟯ = ⊤) {D : Derivation (Qb p) F F} (gd : Gd v D L x) {ζ : Qb p} (z : IsPrimitiveRoot ζ p)
    (sp : ∀ a ∈ L⟮y⟯, (∀ i, v (ρ i a) ≤ 1) → ∃ b ∈ L, v (a - b) < 1) (a1 : ∀ W, IsSpecialFibrePoint₂ p v W → ∃ g ∈ L, ∃ G ∈ ModelLocalRing L x W, y ^ p = g ^ p * (1 + (ζ - 1) ^ p • G)) (y0 : y ≠ 0) (wi : ∀ i ≠ 0, ω i ≠ 1) : y ∈ L := by
  subst hx
  obtain ⟨x1, g, g'⟩ := gauss_part05_lemma1 na gd.1.1
  have xL := kl t
  let u := v.comp (algebraMap K F).injective
  have tw : ∀ c : ℚ_[p], algebraMap _ F c = algebraMap (Qb p) F (algebraMap _ _ c) := IsScalarTower.algebraMap_apply _ _ _
  have gt : isGaussNormValuation ℚ_[p] u t := fun P k => by
    have := g (P.map (algebraMap _ _)) k
    rwa [coeff_map, ← a3_ev, ← tw, IsScalarTower.algebraMap_apply _ K] at this
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  obtain ⟨V, hV, -⟩ := exists_valuationSubring_of_isNonarchimedean u fun a b => (congrArg v (map_add (algebraMap K F) a b)).trans_le (na _ _)
  obtain ⟨S, fS, hS⟩ := a3_app na vc hL hy hω h0 tr kl (t := t) fun i o => a3_sep na vc z hL hy hω sp gd.2.2 a1 y0 xL (.inl rfl) (wi i o) x1 g h0
  obtain ⟨S', fS', hS'⟩ := a3_app na vc hL hy hω h0 tr kl (t := t⁻¹) fun i o => by
    rw [map_inv₀]
    exact a3_sep na vc z hL hy hω sp gd.2.2 a1 y0 (inv_mem xL) (.inr rfl) (wi i o) (by simp [x1]) g' h0
  have := (fS.union fS').to_subtype
  have := finiteDimensional_adjoin (K := K) (S := S ∪ S') fun a _ => Algebra.IsIntegral.isIntegral a
  let N := adjoin K (S ∪ S') ⊓ L.toSubfield.toIntermediateField kl
  have : FiniteDimensional K N := .of_injective (inclusion (show N ≤ adjoin K (S ∪ S') from inf_le_left)).toLinearMap (inclusion_injective inf_le_left)
  refine (mem_field_of_limit_of_regular_on_charts na (w := u) (fun c => by rw [tw, vc, norm_algebraMap']) (fun _ => rfl) x1 gt ht (fun r => (hV r).1) N
    (fun a m => a3_one na vc (w := u) (fun _ => rfl) x1 gt ht (fun r => (hV r).2) xL (gd.2.1 _ (.inl rfl)) m.2) (Algebra.IsAlgebraic.isAlgebraic y) fun ε ε0 => ?_).2
  obtain ⟨s, m, l, q, i⟩ := hS ε ε0
  obtain ⟨s', m', l', q', i'⟩ := hS' ε ε0
  exact ⟨s, ⟨adjoin.mono _ _ _ Set.subset_union_left m, l⟩, s', ⟨adjoin.mono _ _ _ Set.subset_union_right m', l'⟩, q, q', i, i'⟩
end

theorem a3_main {p : ℕ} [hp : Fact p.Prime] {F Q : Type} [Field F] [Algebra (Qb p) F] [Group Q] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
    {L : IntermediateField (Qb p) F} [Algebra ℚ_[p] F] [IsScalarTower ℚ_[p] (Qb p) F] {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra K F] [IsScalarTower ℚ_[p] K F] [Algebra.IsAlgebraic K F] {t : K} {x y : F}
    (hx : algebraMap K F t = x) (ht : ℚ_[p]⟮t⟯ = ⊤) {D : Derivation (Qb p) F F} (gd : Gd v D L x) {ζ : Qb p} (z : IsPrimitiveRoot ζ p) {af : Q →* RingAut F} {O : Subgroup Q}
    (fxL : ∀ a, a ∈ L ↔ ∀ c ∈ O, af c a = a) (yp : y ^ p ∈ L) (a1 : ∀ W, IsSpecialFibrePoint₂ p v W → ∃ g ∈ L, ∃ G ∈ ModelLocalRing L x W, y ^ p = g ^ p * (1 + (ζ - 1) ^ p • G)) {d : Q} (hd : d ∈ O) {a : F} (ha : a ∈ L⟮y⟯) : v (af d a) = v a := by
  by_contra n
  have ny : af d y ≠ y := fun u => n (congrArg v (a3_ext (f := af d) (g := RingHom.id _) (fun c => (fxL _).1 c.2 d hd) u ha))
  have y0 : y ≠ 0 := fun u => ny (by simp [u])
  have rt : ∀ {w : Qb p}, IsPrimitiveRoot w p → ∀ c ∈ O, ∃ j < p, af c y = algebraMap _ F (w ^ j) * y := fun u c o => by
    obtain ⟨j, l, q⟩ := (u.map_of_injective (algebraMap _ F).injective).eq_pow_of_pow_eq_one (ξ := af c y / y) (by rw [div_pow, ← map_pow, (fxL _).1 yp c o, div_self (pow_ne_zero _ y0)])
    exact ⟨j, l, by rw [map_pow, q, div_mul_cancel₀ _ y0]⟩
  obtain ⟨j, -, hw⟩ := rt z d hd
  have pw : IsPrimitiveRoot (ζ ^ j) p := a3_prim (by rw [← pow_mul, mul_comm, pow_mul, z.pow_eq_one, one_pow]) fun u => ny (by simp [hw, u])
  generalize ζ ^ j = w at hw pw
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ZMod p → F →+* F, ∀ i a, ρ i a = af (d ^ i.val) a := ⟨fun i => af (d ^ i.val), fun _ _ => rfl⟩
  have hL : ∀ i, ∀ a ∈ L, ρ i a = a := fun i a m => (hρ i a).trans ((fxL a).1 m _ (pow_mem hd _))
  have hy : ∀ i, ρ i y = algebraMap _ F (w ^ i.val) * y := fun i => by
    rw [hρ]
    induction i.val with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, RingAut.mul_apply, hw, map_mul, ih, (fxL _).1 (L.algebraMap_mem w) _ (pow_mem hd k), pow_succ', map_mul, mul_assoc]
  have hω : ∀ i : ZMod p, (w ^ i.val) ^ p = 1 := fun i => by rw [← pow_mul, mul_comm, pow_mul, pw.pow_eq_one, one_pow]
  have h0 : ∀ a, ρ 0 a = a := fun a => by simp [hρ]
  have hM : ∀ i, ∀ a ∈ L⟮y⟯, ρ i a ∈ L⟮y⟯ := fun i a m => (adjoin_simple_le_iff (K := (L⟮y⟯.toSubfield.comap (ρ i)).toIntermediateField fun c : L =>
      show ρ i c ∈ L⟮y⟯ by rw [hL i _ c.2]; exact L⟮y⟯.algebraMap_mem c)).2
    (show ρ i y ∈ L⟮y⟯ by rw [hy]; exact mul_mem (L⟮y⟯.algebraMap_mem ⟨_, L.algebraMap_mem _⟩) (mem_adjoin_simple_self L y)) m
  have ad : ∀ i j, ∀ a ∈ L⟮y⟯, ρ (i + j) a = ρ i (ρ j a) := fun i j a m => a3_ext (f := ρ (i + j)) (g := (ρ i).comp (ρ j))
    (fun c : L => (hL _ _ c.2).trans ((congrArg (ρ i) (hL j _ c.2)).trans (hL i _ c.2)).symm)
    (by rw [RingHom.comp_apply, hy, hy, map_mul, hy, hL _ _ (L.algebraMap_mem _), ZMod.val_add, ← pow_eq_pow_mod _ pw.pow_eq_one, pow_add, map_mul, mul_left_comm, mul_assoc]) m
  have tr : ∀ a ∈ L⟮y⟯, ∑ i, ρ i a ∈ L := fun a m => (fxL _).2 fun c o => by
    obtain ⟨j, l, q⟩ := rt pw c o
    rw [map_sum]
    refine .trans (b := ∑ i, ρ (j + i) a) ?_ (Equiv.sum_comp (Equiv.addLeft (j : ZMod p)) fun l => ρ l a)
    refine Finset.sum_congr rfl fun i _ => (a3_ext (f := af c) (g := ρ j) (fun u => ((fxL _).1 u.2 c o).trans (hL _ _ u.2).symm) ?_ (hM i a m)).trans (ad _ _ a m).symm
    rw [hy, ZMod.val_cast_of_lt l]
    exact q
  obtain ⟨f, mf, f1, f2⟩ := a3_split na h0 (M := L⟮y⟯.toSubfield) hM ad ha (k := 1) (by simpa [hρ, ZMod.val_one] using n)
  obtain ⟨δ, δ1, d1, d2⟩ := a3_del f1 f2
  have sp : ∀ a ∈ L⟮y⟯, (∀ i, v (ρ i a) ≤ 1) → ∃ b ∈ L, v (a - b) < 1 := fun a m b => ⟨_, tr _ (mul_mem mf m), (a3_tr na h0 d1 d2 b).trans_lt (by rwa [mul_one])⟩
  have wi : ∀ i : ZMod p, i ≠ 0 → w ^ i.val ≠ 1 := fun i o => pw.pow_ne_one_of_pos_of_lt ((ZMod.val_eq_zero i).not.2 o) i.val_lt
  exact ny ((fxL y).1 (a3_fin na vc hL hy hω h0 tr (a3_kl ht (hx ▸ gd.1.1.1)) hx ht gd z sp a1 y0 wi) d hd)
theorem a3_top {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) : K⟮AdjoinSimple.gen K x⟯ = ⊤ := lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)
theorem part05_lemma2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] [Algebra ℚ_[p] F] [IsScalarTower ℚ_[p] (Qb p) F] {v : AbsoluteValue F ℝ} {x : F} (g : isGaussNormValuation (Qb p) v x) : Transcendental ℚ_[p] x :=
  fun ⟨P, o, q⟩ => o (Polynomial.ext fun k => by
    have := g (P.map (algebraMap _ _)) k
    rw [aeval_map_algebraMap, q, coeff_map, map_zero] at this
    simpa using le_antisymm this (v.nonneg _))

theorem a3_of (_ : ResidueDiscLemma) (hA : A1) : A3 := by
  intro p hp Y T v D x hF na vc xT Dx O gd ζ η G y z mG G1 e hη d hd a ha
  subst hη
  let _ : Algebra ℚ_[p] T.KK := ((algebraMap (Qb p) T.KK).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) T.KK := .of_algebraMap_eq fun _ => rfl
  have := tower_isGalois_fixedField_top T
  have := a3_alg hF.1 (part05_lemma2 (gauss_part05_lemma1 na gd.1.1).2.1)
  exact a3_main na vc (AdjoinSimple.algebraMap_gen ℚ_[p] x) (a3_top x) gd z (tower_mem_fixedField_iff T _) (by rw [e]; exact add_mem (one_mem _) (IntermediateField.smul_mem _ mG))
    (fun W h => ((hA p Y T v D x hF na vc xT Dx O gd ζ _ G y z mG G1 e).2 rfl W h).1) hd ha
end ProPGrothendieck.CurveTowers.G
