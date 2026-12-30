module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Taylor
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.ProductSpan
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

theorem exists_independent_of_span_eq_top {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (hspan : Submodule.span K (Set.range v) = ⊤) :
    ∃ γ : κ → L, ∀ u : κ → K, ∑ j, u j • v (γ j) = 0 → u = 0 := by
  classical
  obtain ⟨t, ht, hts, hti⟩ := exists_linearIndependent K (Set.range v)
  let B := Module.Basis.mk hti (by rw [Subtype.range_coe, hts, hspan])
  let _ := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card κ = Fintype.card t := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ t := Fintype.equivOfCardEq hcard
  choose γ hγ using fun j => ht (e j).2
  refine ⟨γ, fun u hu => funext fun j => Fintype.linearIndependent_iff.1 (hti.comp e e.injective) u ?_ j⟩
  simpa only [Function.comp_apply, ← hγ] using hu

theorem exists_relation_of_span_ne_top {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (hspan : Submodule.span K (Set.range v) ≠ ⊤) :
    ∃ a : κ → K, a ≠ 0 ∧ ∀ l, ∑ i, a i * v l i = 0 := by
  classical
  obtain ⟨f, hf0, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hspan) inferInstance
  let a : κ → K := fun i => f fun j => if i = j then 1 else 0
  have hfa : ∀ u : κ → K, f u = ∑ i, a i * u i := fun u => by
    rw [LinearMap.pi_apply_eq_sum_univ f u]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨a, fun ha0 => hf0 (LinearMap.ext fun u => ?_), fun l => ?_⟩
  · rw [hfa u, ha0]
    simp
  · rw [← hfa]
    have hm : f (v l) ∈ (Submodule.span K (Set.range v)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, rfl⟩)
    rwa [hf, Submodule.mem_bot] at hm

theorem exists_relation_of_forall_value {κ L : Type} [Fintype κ] (w : κ → L → BaseRing g)
    (h : ∀ y : baseOpen g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l, ∑ i, c i * (w i l).1 y = 0) :
    ∃ q : κ → BaseRing g, q ≠ 0 ∧ ∀ l, ∑ i, q i * w i l = 0 := by
  classical
  have inj : Function.Injective (algebraMap (BaseRing g) (FractionRing (BaseRing g))) :=
    IsFractionRing.injective _ _
  by_cases hspan : Submodule.span (FractionRing (BaseRing g))
      (Set.range fun l i => algebraMap (BaseRing g) (FractionRing (BaseRing g)) (w i l)) = ⊤
  · exfalso
    obtain ⟨γ, hγ⟩ := exists_independent_of_span_eq_top _ hspan
    let A : Matrix κ κ (BaseRing g) := Matrix.of fun i j => w i (γ j)
    have hA : A.det ≠ 0 := by
      intro h0
      obtain ⟨u, hu0, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hsum : ∑ j, algebraMap (BaseRing g) (FractionRing (BaseRing g)) (u j) •
          (fun i => algebraMap (BaseRing g) (FractionRing (BaseRing g)) (w i (γ j))) = 0 := by
        funext i
        have hi := congrArg (algebraMap (BaseRing g) (FractionRing (BaseRing g))) (congrFun hAu i)
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, map_sum, map_mul,
          map_zero] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hi]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hu := hγ _ hsum
      refine hu0 (funext fun j => inj ?_)
      rw [Pi.zero_apply, map_zero]
      exact congrFun hu j
    obtain ⟨y, hy⟩ : ∃ y : baseOpen g, A.det.1 y ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hA (Subtype.ext ?_)
      funext y
      rw [hno y]
      rfl
    obtain ⟨c, hc, hcl⟩ := h y
    have hdet : (A.map fun f => f.1 y).det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hc, funext fun j => ?_⟩
      simpa [Matrix.vecMul, dotProduct, A] using hcl (γ j)
    have hy' : A.det.1 y = (A.map fun f => f.1 y).det := by
      have := AlgHom.map_det (smoothRing.value y) A
      rw [AlgHom.mapMatrix_apply] at this
      exact this
    exact hy (hy'.trans hdet)
  · obtain ⟨a, ha, hrel⟩ := exists_relation_of_span_ne_top _ hspan
    have hrel' : ∀ l, ∑ i, a i * algebraMap (BaseRing g) (FractionRing (BaseRing g)) (w i l) = 0 := hrel
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (BaseRing g)) Finset.univ a
    choose q hq using fun i => hb i (Finset.mem_univ i)
    have hb0 : algebraMap (BaseRing g) (FractionRing (BaseRing g)) (b : BaseRing g) ≠ 0 :=
      (map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero b)
    refine ⟨q, fun hq0 => ha (funext fun i => ?_), fun l => inj ?_⟩
    · have hqi := hq i
      rw [hq0, Pi.zero_apply, map_zero, Algebra.smul_def] at hqi
      exact (mul_eq_zero.1 hqi.symm).resolve_left hb0
    · rw [map_sum, map_zero]
      simp only [map_mul, hq, Algebra.smul_def, mul_assoc]
      rw [← Finset.mul_sum, hrel' l, mul_zero]

theorem foldr_fibreDerivation_sum {κ : Type} [Fintype κ] (l : List (Fin g)) (a : κ → BaseRing g)
    (G : κ → TotalRing g) :
    l.foldr (fun j G => fibreDerivation j G) (∑ i, baseToTotal g (a i) * G i) =
      ∑ i, baseToTotal g (a i) * l.foldr (fun j G => fibreDerivation j G) (G i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, ih, map_sum, Derivation.leibniz, fibreDerivation_baseToTotal, mul_zero,
      add_zero, smul_eq_mul]

theorem fibreDerivation_apply_eq_zero {G : TotalRing g} {y : BaseIndex g → ℂ}
    (hG : ∀ x : totalOpen g, (fun s => x.1 (.inl s)) = y → G.1 x = 0) (j : Fin g) (x : totalOpen g)
    (hx : (fun s => x.1 (.inl s)) = y) : (fibreDerivation j G).1 x = 0 := by
  have hl : ∀ t : ℂ, (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : TotalIndex g → ℂ) (.inl s)) =
      fun s => x.1 (.inl s) := fun t => funext fun s => by simp
  have hmem : ∀ t : ℂ, x.1 + t • Pi.single (.inr (some j)) 1 ∈ totalOpen g := fun t => by
    show (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : TotalIndex g → ℂ) (.inl s)) ∈ baseOpen g
    rw [hl]
    exact x.2
  have hD : (smoothRing.derivation (totalOpen g) (Pi.single (.inr (some j)) 1) G).1 x = 0 := by
    refine smoothRing.derivation_apply_of_hasDerivAt _ G (F := smoothRing.extend G)
      (fun z => (smoothRing.extend_coe G z).symm) x ?_
    have hc : (fun t : ℂ => smoothRing.extend G (x.1 + t • Pi.single (.inr (some j)) 1)) = fun _ => 0 := by
      funext t
      rw [show x.1 + t • Pi.single (.inr (some j)) 1 = (⟨_, hmem t⟩ : totalOpen g).1 from rfl,
        smoothRing.extend_coe]
      refine hG _ ?_
      rw [← hx]
      exact hl t
    rw [hc]
    exact hasDerivAt_const _ _
  show (2 * Real.pi * I : ℂ)⁻¹ * (smoothRing.derivation (totalOpen g) (Pi.single (.inr (some j)) 1) G).1 x = 0
  rw [hD, mul_zero]

theorem value_prod_thetaCoordinate {M m : ℕ} (β : Fin m → Characteristic g M) (x : totalOpen g) :
    smoothRing.value x (∏ j, thetaCoordinate M (β j)) = x.1 (.inr none) ^ m *
      ∏ j, levelMoment 0 M (baseMatrix fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k)))
        (β j) := by
  have hθ : ∀ c : Characteristic g M, smoothRing.value x (thetaCoordinate M c) = x.1 (.inr none) *
      levelMoment 0 M (baseMatrix fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k))) c :=
    fun _ => rfl
  rw [map_prod]
  simp only [hθ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem exists_relation_thetaCoordinate {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {κ : Type} [Fintype κ]
    (hκ : (m * M ^ 2) ^ g < Fintype.card κ) (β : κ → Fin m → Characteristic g M) :
    ∃ q : κ → BaseRing g, q ≠ 0 ∧ ∑ i, baseToTotal g (q i) * ∏ j, thetaCoordinate M (β i j) = 0 := by
  classical
  have hzero : ∀ (a : κ → BaseRing g) (l : List (Fin g)),
      zeroSection g (l.foldr (fun j G => fibreDerivation j G)
        (∑ i, baseToTotal g (a i) * ∏ j, thetaCoordinate M (β i j))) =
        ∑ i, a i * zeroSection g (l.foldr (fun j G => fibreDerivation j G) (∏ j, thetaCoordinate M (β i j))) := by
    intro a l
    rw [foldr_fibreDerivation_sum, map_sum]
    simp only [map_mul, zeroSection_baseToTotal]
  have hpt : ∀ y : baseOpen g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l : List (Fin g), ∑ i, c i *
      (zeroSection g (l.foldr (fun j G => fibreDerivation j G) (∏ j, thetaCoordinate M (β i j)))).1 y = 0 := by
    intro y
    have hτ : Siegel (baseMatrix y.1) := y.2
    choose lc hlc using fun i => exists_prod_levelMoment_eq_sum hM hm hτ (β i)
    have hdep : ¬ LinearIndependent ℂ lc := by
      intro hli
      have h1 := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
    have hcu : ∀ u, ∑ i, c i * lc i u = 0 := fun u => by
      simpa [Finset.sum_apply] using congrFun hc u
    refine ⟨c, fun h => hi₀ (by simp [h]), fun l => ?_⟩
    have hH : ∀ x : totalOpen g, (fun s => x.1 (.inl s)) = y.1 →
        (∑ i, baseToTotal g (algebraMap ℂ (BaseRing g) (c i)) * ∏ j, thetaCoordinate M (β i j)).1 x = 0 := by
      intro x hx
      have hv : ∀ G : TotalRing g, G.1 x = smoothRing.value x G := fun _ => rfl
      have ha : ∀ i, smoothRing.value x (baseToTotal g (algebraMap ℂ (BaseRing g) (c i))) = c i := fun _ => rfl
      rw [hv, map_sum]
      simp only [map_mul, ha, value_prod_thetaCoordinate]
      rw [hx]
      simp only [hlc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h2 := congrArg (fun s => x.1 (.inr none) ^ m * s *
        classMoment 0 (m * M) ((m : ℂ)⁻¹ • baseMatrix y.1) (fun j => ((u j : ℕ) : ℝ) / M)
          ((1 : ℂ) • fun k => x.1 (.inr (some k)))) (hcu u)
      simp only [zero_mul, mul_zero, Finset.mul_sum, Finset.sum_mul] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hD : ∀ l : List (Fin g), ∀ x : totalOpen g, (fun s => x.1 (.inl s)) = y.1 →
        (l.foldr (fun j G => fibreDerivation j G)
          (∑ i, baseToTotal g (algebraMap ℂ (BaseRing g) (c i)) * ∏ j, thetaCoordinate M (β i j))).1 x = 0 := by
      intro l
      induction l with
      | nil => exact hH
      | cons j l ih => exact fibreDerivation_apply_eq_zero ih j
    have h1 : (zeroSection g (l.foldr (fun j G => fibreDerivation j G)
        (∑ i, baseToTotal g (algebraMap ℂ (BaseRing g) (c i)) * ∏ j, thetaCoordinate M (β i j)))).1 y = 0 :=
      hD l ⟨Sum.elim y.1 fun t => t.elim (y.1 none) fun _ => 0, y.2⟩ rfl
    have hv : ∀ G : BaseRing g, G.1 y = smoothRing.value y G := fun _ => rfl
    rw [hzero, hv, map_sum] at h1
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  obtain ⟨q, hq0, hq⟩ := exists_relation_of_forall_value _ hpt
  refine ⟨q, hq0, eq_zero_of_forall_zeroSection (m := m) ?_ fun l => ?_⟩
  · intro x x' hxx'
    have hl : (fun s => x.1 (.inl s)) = fun s => x'.1 (.inl s) := funext fun s => hxx' _ (by simp)
    have hz : (fun k => x.1 (.inr (some k))) = fun k => x'.1 (.inr (some k)) :=
      funext fun k => hxx' _ (by simp)
    have hv : ∀ (z : totalOpen g) (G : TotalRing g), G.1 z = smoothRing.value z G := fun _ _ => rfl
    have hb : ∀ (z : totalOpen g) (G : BaseRing g),
        smoothRing.value z (baseToTotal g G) = smoothRing.extend G fun s => z.1 (.inl s) :=
      fun z G => (smoothRing.extend_coe G ⟨_, z.2⟩).symm
    rw [hv x, hv x', map_sum, map_sum]
    simp only [map_mul, hb, value_prod_thetaCoordinate]
    rw [hl, hz, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [hzero]
    exact hq l

end AbcNumberFields.ThetaHeights
