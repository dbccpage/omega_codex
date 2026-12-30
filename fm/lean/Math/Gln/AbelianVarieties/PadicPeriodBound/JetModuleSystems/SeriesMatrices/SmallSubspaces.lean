import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.LaurentMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.SectionBound

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section
variable {k K σ τ J E : Type} [Field k] [Field K] [Fintype σ] [Fintype τ] [AddCommGroup E] [Module K E]
def cod (U : Submodule k (σ → k)) : ℝ := card σ - finrank k U
theorem cod_top : cod (⊤ : Submodule k (σ → k)) = 0 := by simp [cod]
theorem cod_anti {U U' : Submodule k (σ → k)} (h : U ≤ U') : cod U' ≤ cod U := sub_le_sub_left (Nat.cast_le.2 (Submodule.finrank_mono h)) _
theorem cod_nn (U : Submodule k (σ → k)) : 0 ≤ cod U := cod_top.ge.trans (cod_anti le_top)
theorem cod_inf (U U' : Submodule k (σ → k)) : cod (U ⊓ U') ≤ cod U + cod U' := by
  have := congrArg (Nat.cast (R := ℝ)) (Submodule.finrank_sup_add_finrank_inf_eq U U')
  have c := cod_nn (U ⊔ U')
  simp only [cod, Nat.cast_add] at *; linarith
theorem cod_ker {F : Type} [AddCommGroup F] [Module k F] (f : (σ → k) →ₗ[k] F) : cod (LinearMap.ker f) = finrank k (LinearMap.range f) := by
  have := congrArg (Nat.cast (R := ℝ)) f.finrank_range_add_finrank_ker
  simp only [cod, Nat.cast_add, finrank_fintype_fun_eq_card] at *; linarith
theorem cod_comap (f : (σ → k) →ₗ[k] τ → k) (U : Submodule k (τ → k)) : cod (U.comap f) ≤ cod U := by
  rw [← U.ker_mkQ, ← LinearMap.ker_comp, cod_ker, cod_ker]
  exact Nat.cast_le.2 (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
theorem cod_iInf [Fintype J] (U : J → Submodule k (σ → k)) : cod (⨅ q, U q) ≤ ∑ q, cod (U q) := by
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp [cod_top]
  | insert a s h i => rw [Finset.inf_insert, Finset.sum_insert h]; linarith [cod_inf (U a) (s.inf U)]
theorem rank_le_cod {θ : Matrix τ σ k} {U : Submodule k (σ → k)} {U' : Submodule k (τ → k)} (h : ∀ x ∈ U, θ *ᵥ x ∈ U') :
    (θ.rank : ℝ) ≤ cod U + finrank k U' := by
  have a := cod_anti (U := U ⊓ LinearMap.ker θ.mulVecLin) inf_le_right
  have c := congrArg (Nat.cast (R := ℝ)) (θ.mulVecLin.domRestrict U).finrank_range_add_finrank_ker
  have d : finrank k (LinearMap.range (θ.mulVecLin.domRestrict U)) ≤ finrank k U' := Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact h _ x.2)
  have e : finrank k (LinearMap.ker (θ.mulVecLin.domRestrict U)) = finrank k (U ⊓ LinearMap.ker θ.mulVecLin :) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq, LinearMap.ker_domRestrict]
  rw [cod_ker] at a
  have := (Nat.cast_le (α := ℝ)).2 d
  simp only [cod, e, Nat.cast_add, Matrix.rank] at *; linarith
def zc (k : Type) [Field k] (B : σ → Prop) : Submodule k (σ → k) := LinearMap.ker (LinearMap.funLeft k k (Subtype.val : {a // B a} → σ))
theorem mem_zeroCoordinates_iff {B : σ → Prop} {x : σ → k} : x ∈ zc k B ↔ ∀ a, B a → x a = 0 := ⟨fun h a b => congrFun h ⟨a, b⟩, fun h => funext fun a => h a a.2⟩
theorem codim_zeroCoordinates_le_card (B : σ → Prop) : cod (zc k B) ≤ card {a // B a} := by
  rw [zc, cod_ker, ← finrank_fintype_fun_eq_card k]; exact Nat.cast_le.2 (Submodule.finrank_le _)
def IsSmallSubspace (w : ℝ) (W : Submodule K E) : Prop := W.FG ∧ finrank K W ≤ w
variable {w w' : ℝ} {W W' : Submodule K E}
theorem IsSmallSubspace.bot : IsSmallSubspace 0 (⊥ : Submodule K E) := ⟨Submodule.fg_bot, by simp⟩
theorem IsSmallSubspace.le (h : IsSmallSubspace w W) (l : w ≤ w') : IsSmallSubspace w' W := ⟨h.1, h.2.trans l⟩
theorem IsSmallSubspace.nn (h : IsSmallSubspace w W) : 0 ≤ w := (Nat.cast_nonneg _).trans h.2
theorem IsSmallSubspace.sup (h : IsSmallSubspace w W) (h' : IsSmallSubspace w' W') : IsSmallSubspace (w + w') (W ⊔ W') := ⟨h.1.sup h'.1, by
  have := Module.Finite.iff_fg.2 h.1; have := Module.Finite.iff_fg.2 h'.1
  exact le_trans (by exact_mod_cast Submodule.finrank_add_le_finrank_add_finrank W W') (add_le_add h.2 h'.2)⟩
theorem IsSmallSubspace.map {F : Type} [AddCommGroup F] [Module K F] (h : IsSmallSubspace w W) (f : E →ₗ[K] F) : IsSmallSubspace w (W.map f) := ⟨h.1.map f, by
  have := Module.Finite.iff_fg.2 h.1
  exact le_trans (Nat.cast_le.2 (Submodule.finrank_map_le f W)) h.2⟩
theorem IsSmallSubspace.span [Fintype J] (f : J → E) : IsSmallSubspace (card J) (Submodule.span K (Set.range f)) :=
  ⟨Submodule.fg_span (Set.finite_range f), Nat.cast_le.2 (finrank_range_le_card f)⟩
theorem IsSmallSubspace.ex (h : IsSmallSubspace w W) : ∃ (d : ℕ) (f : Fin d → E), d ≤ w ∧ W = Submodule.span K (Set.range f) := by
  have := Module.Finite.iff_fg.2 h.1
  refine ⟨_, W.subtype ∘ finBasis K W, h.2, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]
theorem IsSmallSubspace.exists_finset_card_le_forms_vanish {I : Type} (h : IsSmallSubspace w W) (l : I → E →ₗ[K] K) : ∃ s : Finset I, s.card ≤ w ∧ ∀ x ∈ W, (∀ i ∈ s, l i x = 0) → ∀ i, l i x = 0 := by
  have := Module.Finite.iff_fg.2 h.1
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' K fun i => (l i).domRestrict W
  have := li.finite
  have := Fintype.ofFinite κ
  refine ⟨Finset.univ.image a, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans (li.fintype_card_le_finrank.trans_eq Subspace.dual_finrank_eq))) h.2,
    fun x hx z i => ?_⟩
  exact Submodule.span_induction (p := fun (f : W →ₗ[K] K) _ => f ⟨x, hx⟩ = 0) (by rintro _ ⟨c, rfl⟩; exact z _ (by simp)) rfl
    (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) (sp.ge (Submodule.subset_span ⟨i, rfl⟩))
end
variable {V k : Type} [Field k]
def SeriesOrderGe (n : ℤ) (f : LL V k) : Prop := ∀ r < n, f.coeff r = 0
section
variable {n m : ℤ} {f g : LL V k}
theorem SeriesOrderGe.zero : SeriesOrderGe n (0 : LL V k) := fun _ _ => rfl
theorem SeriesOrderGe.le (h : SeriesOrderGe n f) (l : m ≤ n) : SeriesOrderGe m f := fun r a => h r (a.trans_le l)
theorem SeriesOrderGe.add (h : SeriesOrderGe n f) (h' : SeriesOrderGe n g) : SeriesOrderGe n (f + g) := fun r a => by simp [h r a, h' r a]
theorem SeriesOrderGe.sub (h : SeriesOrderGe n f) (h' : SeriesOrderGe n g) : SeriesOrderGe n (f - g) := fun r a => by simp [h r a, h' r a]
theorem SeriesOrderGe.mul (h : SeriesOrderGe n f) (h' : SeriesOrderGe m g) : SeriesOrderGe (n + m) (f * g) := fun r a => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have := (Finset.mem_antidiagonal.1 hp).2.2
  by_cases l : p.1 < n
  · rw [h _ l, zero_mul]
  · rw [h' p.2 (by omega), mul_zero]
theorem SeriesOrderGe.sum {J : Type} {s : Finset J} {f : J → LL V k} (h : ∀ i ∈ s, SeriesOrderGe n (f i)) : SeriesOrderGe n (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => SeriesOrderGe.add) .zero h
theorem SeriesOrderGe.single (c) : SeriesOrderGe n (HahnSeries.single n c : LL V k) := fun _ a => HahnSeries.coeff_single_of_ne a.ne
theorem SeriesOrderGe.pow (h : SeriesOrderGe n f) : ∀ q : ℕ, SeriesOrderGe (q * n) (f ^ q)
  | 0 => by simpa using SeriesOrderGe.single (n := 0) 1
  | q + 1 => by rw [pow_succ]; exact ((h.pow q).mul h).le (by push_cast; linarith)
theorem ge_order (f : LL V k) : SeriesOrderGe f.order f := fun _ => HahnSeries.coeff_eq_zero_of_lt_order
theorem ex_ge {J : Type} [Fintype J] (f : J → LL V k) : ∃ P : ℕ, ∀ i, SeriesOrderGe (-P) (f i) :=
  ⟨Finset.univ.sup fun i => (f i).order.natAbs, fun i => (ge_order _).le (by
    have := Finset.le_sup (f := fun i => (f i).order.natAbs) (Finset.mem_univ i); omega)⟩
theorem SeriesOrderGe.cut (h : SeriesOrderGe n f) (P : ℕ) : SeriesOrderGe (n + P) (f - ∑ i : Fin P, f.coeff (n + i) • HahnSeries.single (n + i) 1) := fun r a => by
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases l : r < n
  · rw [h r l, Finset.sum_eq_zero fun i _ => if_neg (by omega), sub_zero]
  · rw [Finset.sum_eq_single ⟨(r - n).toNat, by omega⟩ (fun i _ e => if_neg fun z => e (Fin.ext (by simp only; omega))) (by simp),
      show n + ((r - n).toNat : ℕ) = r by omega, if_pos rfl, sub_self]
theorem SeriesOrderGe.inv {d : ℤ} (h : f.coeff d ≠ 0) : SeriesOrderGe (-d) f⁻¹ := by
  have z : f ≠ 0 := fun e => h (by simp [e])
  have := HahnSeries.order_mul z (inv_ne_zero z)
  rw [mul_inv_cancel₀ z, HahnSeries.order_one] at this
  exact (ge_order _).le (by have := HahnSeries.order_le_of_coeff_ne_zero h; omega)
end
variable (V k) in
def pl : MvPolynomial (Option V) k →+* LL V k := eval₂Hom (cst V k) (xv V k)
theorem polynomialSeries_C (c : k) : pl V k (C c) = cst V k c := eval₂Hom_C _ _ _
theorem polynomialSeries_X (v) : pl V k (X v) = xv V k v := eval₂Hom_X' _ _ _
theorem polynomialSeries_eq_comp : pl V k = ((HahnSeries.ofPowerSeries ℤ _).comp Polynomial.coeToPowerSeries.ringHom).comp
    ((Polynomial.mapRingHom (algebraMap (MvPolynomial V k) (LevelCoefficients V k))).comp (optionEquivLeft k V).toAlgHom.toRingHom) :=
  ringHom_ext (fun c => by simp [polynomialSeries_C, cst]; rfl) fun v => by cases v <;> simp [polynomialSeries_X, xv]
theorem polynomialSeries_coeff (p) (r : ℕ) : (pl V k p).coeff r = algebraMap _ _ ((optionEquivLeft k V p).coeff r) := by simp [polynomialSeries_eq_comp]
theorem polynomialSeries_orderGe_zero (p) : SeriesOrderGe 0 (pl V k p) := fun r a => by rw [polynomialSeries_eq_comp]; exact (PowerSeries.coeff_coe _ r).trans (if_pos a)
theorem polynomialToSeries_rename_some (D : MvPolynomial V k) : pl V k (rename some D) = HahnSeries.C (algebraMap _ _ D) :=
  DFunLike.congr_fun (ringHom_ext (f := (pl V k).comp (rename some).toRingHom) (g := HahnSeries.C.comp (algebraMap _ _))
    (fun c => by simp [polynomialSeries_C, cst]; rfl) fun v => by simp [polynomialSeries_X, xv]) D
theorem polynomialSeries_X_none_pow (n : ℕ) : pl V k (X none ^ n) = HahnSeries.single (n : ℤ) 1 := by simp [polynomialSeries_X, xv]
theorem polynomialSeries_coeff_eq_zero_iff {p : MvPolynomial (Option V) k} {r : ℕ} : (pl V k p).coeff r = 0 ↔ ∀ m : Option V →₀ ℕ, m none = r → p.coeff m = 0 := by
  rw [polynomialSeries_coeff, FaithfulSMul.algebraMap_eq_zero_iff]
  refine ⟨fun h m e => by rw [← optionEquivLeft_coeff_some_coeff_none, e, h]; rfl, fun h => MvPolynomial.ext _ _ fun d => ?_⟩
  rw [optionEquivLeft_coeff_coeff]; exact h _ (by simp)
theorem order_ge_polynomialToSeries_iff {p : MvPolynomial (Option V) k} {n : ℕ} : SeriesOrderGe n (pl V k p) ↔ ∀ m : Option V →₀ ℕ, m none < n → p.coeff m = 0 :=
  ⟨fun h m l => polynomialSeries_coeff_eq_zero_iff.1 (h _ (Nat.cast_lt.2 l)) m rfl, fun h r l => (lt_or_ge r 0).elim (polynomialSeries_orderGe_zero p r) fun z => by
    lift r to ℕ using z; exact polynomialSeries_coeff_eq_zero_iff.2 fun m e => h m (by omega)⟩
theorem polynomialSeries_ne_zero_and_orderGe_inv {p : MvPolynomial (Option V) k} (h : p ≠ 0) : pl V k p ≠ 0 ∧ SeriesOrderGe (-p.degreeOf none) (pl V k p)⁻¹ := by
  obtain ⟨m, hm⟩ := support_nonempty.2 h
  have : (pl V k p).coeff (m none) ≠ 0 := fun z => mem_support_iff.1 hm (polynomialSeries_coeff_eq_zero_iff.1 z m rfl)
  exact ⟨fun z => this (by simp [z]), (SeriesOrderGe.inv this).le (by have := monomial_le_degreeOf none hm; omega)⟩
variable [Fintype V] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Option V → ℕ} {n : ℕ}
theorem monomial_case₂ (e : Box s) (c) : pl V k (monomial (mon e) c) = cst V k c * ∏ v, xv V k v ^ (e v : ℕ) := by
  rw [pl, eval₂Hom_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
def pol (x : ι × Box s → k) (i : ι) : MvPolynomial (Option V) k := ∑ e, monomial (mon e) (x (i, e))
theorem emb_eq (x : ι × Box s → k) (i) : emb x i = pl V k (pol x i) := by simp only [emb, pol, map_sum, monomial_case₂]
theorem pol_mon (x : ι × Box s → k) (i e) : (pol x i).coeff (mon e) = x (i, e) := by simp [pol, coeff_sum, coeff_monomial, mon_inj]
theorem pol_ne {x : ι × Box s → k} {i m} (h : (pol x i).coeff m ≠ 0) : ∃ e, mon e = m ∧ x (i, e) ≠ 0 := by
  rw [pol, coeff_sum] at h
  obtain ⟨e, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨e, by simpa [coeff_monomial] using h⟩
theorem emb_add (x y : ι × Box s → k) : emb (x + y) = emb x + emb y := by ext1; simp [emb, add_mul, Finset.sum_add_distrib]
theorem emb_sub (x y : ι × Box s → k) : emb (x - y) = emb x - emb y := by ext1; simp [emb, sub_mul]
theorem emb_smul (c : k) (x : ι × Box s → k) : emb (c • x) = algebraMap k (LevelCoefficients V k) c • emb x := by
  ext1; simp only [emb, Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, Finset.mul_sum, smul_eq_mul, map_mul, mul_assoc]; rfl
theorem emb_zero : emb (0 : ι × Box s → k) = 0 := by ext1; simp [emb]
theorem emb_lat (x : ι × Box s → k) : emb x ∈ Lat V k ι 0 := fun i => emb_eq x i ▸ polynomialSeries_orderGe_zero _
variable (s) in
def pre (W : Submodule (LevelCoefficients V k) (ι → LL V k)) : Submodule k (ι × Box s → k) where
  carrier := {x | emb x ∈ W}
  add_mem' a b := (emb_add _ _).symm.subst (motive := (· ∈ W)) (W.add_mem a b)
  zero_mem' := emb_zero.symm.subst (motive := (· ∈ W)) W.zero_mem
  smul_mem' _ _ a := (emb_smul _ _).symm.subst (motive := (· ∈ W)) (W.smul_mem _ a)
def bv (s : Option V → ℕ) : ℝ := (∏ v, s (some v) : ℕ)
theorem card_box : (card (Box s) : ℝ) = s none * bv s := by simp [bv, Fintype.prod_option]
theorem boxVolume_nonneg : 0 ≤ bv s := Nat.cast_nonneg _
theorem pre_le {w} {W : Submodule (LevelCoefficients V k) (ι → LL V k)} (h : IsSmallSubspace w W) : finrank k (pre s (Lat V k ι (s none) ⊔ W)) ≤ w * bv s := by
  obtain ⟨J, c, z⟩ := h.exists_finset_card_le_forms_vanish fun a : ι × Fin (s none) => HahnSeries.coeff.linearMap (a.2 : ℤ) ∘ₗ LinearMap.proj a.1
  have := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.funLeft k k fun a : J × ∀ v, Fin (s (some v)) =>
      ((a.1.1.1, fun v => Option.casesOn v a.1.1.2 a.2) : ι × Box s)).domRestrict (pre s (Lat V k ι (s none) ⊔ W)))
    ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (funext fun a => ?_))
  · rw [finrank_fintype_fun_eq_card, card_prod, card_coe] at this
    refine ((Nat.cast_le.2 this).trans_eq (by simp [bv])).trans (mul_le_mul_of_nonneg_right c boxVolume_nonneg)
  obtain ⟨l, hl, y, hy, e⟩ := Submodule.mem_sup.1 x.2
  have q : ∀ a : ι × Fin (s none), (y a.1).coeff a.2 = (pl V k (pol x.1 a.1)).coeff a.2 := fun a => by
    rw [← emb_eq, ← e, Pi.add_apply, HahnSeries.coeff_add, hl _ _ (Nat.cast_lt.2 a.2.2), zero_add]
  refine (pol_mon _ _ _).symm.trans (polynomialSeries_coeff_eq_zero_iff.1 ((q (a.1, a.2 none)).symm.trans (z y hy (fun i hi => (q i).trans (polynomialSeries_coeff_eq_zero_iff.2 fun m em => ?_))
    (a.1, a.2 none))) _ rfl)
  by_contra n
  obtain ⟨e, rfl, n'⟩ := pol_ne n
  refine n' (Eq.trans (congrArg (fun e => x.1 (i.1, e)) (funext fun v => ?_)) (congrFun hx (⟨i, hi⟩, fun v => e (some v))))
  cases v; exacts [Fin.ext em, rfl]

end JetModuleSystems.S
