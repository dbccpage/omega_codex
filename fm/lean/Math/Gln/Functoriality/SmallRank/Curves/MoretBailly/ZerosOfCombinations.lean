import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Curves.MoretBailly.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlaceEvaluation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.AdelicIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.Constants
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.ZeroIffOrderPositive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Places.RationalIffDegreeOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.MemOfNonnegative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.NonnegativeOfMem
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Places.DegreePositive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Divisors.DegreeSum
import Gln.Functoriality.SmallRank.Curves.MoretBailly.ResidueFields
section
open Filter Topology
noncomputable section
namespace MoretBaillyTheory.ZerosOfLinearCombinations
variable {k : Type} [NontriviallyNormedField k] {ι : Type} [Fintype ι]

theorem eventually_linear_combination_ne_zero (f : ι → k → k) (c₀ : ι → k) (τ₀ : k) (hf : ∀ a, ContinuousAt (f a) τ₀)
    (h : ∑ a, c₀ a * f a τ₀ ≠ 0) :
    ∃ U ∈ 𝓝 τ₀, ∀ᶠ c in 𝓝 c₀, ∀ τ ∈ U, ∑ a, c a * f a τ ≠ 0 := by
  have hc : ContinuousAt (fun p : (ι → k) × k => ∑ a, p.1 a * f a p.2) (c₀, τ₀) := by
    refine tendsto_finsetSum _ fun a _ => ?_
    refine ContinuousAt.mul ?_ ?_
    · exact ((continuous_apply a).comp continuous_fst).continuousAt
    · exact ContinuousAt.comp (f := Prod.snd) (g := f a) (hf a) continuous_snd.continuousAt
  have he := hc.eventually_ne h
  rw [nhds_prod_eq, eventually_prod_iff] at he
  obtain ⟨pa, ha, pb, hb, hab⟩ := he
  refine ⟨{τ | pb τ}, hb, ?_⟩
  filter_upwards [ha] with c hc τ hτ using hab hc hτ

variable [CompleteSpace k]

theorem eventually_exists_zero_linear_combination (f : ι → k → k) (f' : ι → k) (c₀ : ι → k) (τ₀ : k)
    (hf : ∀ a, HasStrictDerivAt (f a) (f' a) τ₀) (h0 : ∑ a, c₀ a * f a τ₀ = 0)
    (hD : ∑ a, c₀ a * f' a ≠ 0) (U : Set k) (hU : U ∈ 𝓝 τ₀) :
    ∀ᶠ c in 𝓝 c₀, ∃ τ ∈ U, ∑ a, c a * f a τ = 0 := by
  let fs : ((ι → k) × k) →L[k] (ι → k) := ContinuousLinearMap.fst k (ι → k) k
  let sn : ((ι → k) × k) →L[k] k := ContinuousLinearMap.snd k (ι → k) k
  let g : (ι → k) × k → k := fun p => ∑ a, p.1 a * f a p.2
  let g' : ((ι → k) × k) →L[k] k := ∑ a, (c₀ a • ((ContinuousLinearMap.smulRight (1 : k →L[k] k) (f' a)).comp sn)
    + f a τ₀ • ((ContinuousLinearMap.proj a : (ι → k) →L[k] k).comp fs))
  have h1 : ∀ a, HasStrictFDerivAt (fun p : (ι → k) × k => p.1 a)
      ((ContinuousLinearMap.proj a : (ι → k) →L[k] k).comp fs) (c₀, τ₀) := fun a =>
    ((ContinuousLinearMap.proj a : (ι → k) →L[k] k).comp fs).hasStrictFDerivAt
  have h2 : ∀ a, HasStrictFDerivAt (fun p : (ι → k) × k => f a p.2)
      ((ContinuousLinearMap.smulRight (1 : k →L[k] k) (f' a)).comp sn) (c₀, τ₀) := fun a =>
    HasStrictFDerivAt.comp (g := f a) (f := Prod.snd) (c₀, τ₀) (hf a).hasStrictFDerivAt sn.hasStrictFDerivAt
  have hs : HasStrictFDerivAt g g' (c₀, τ₀) :=
    HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun a _ => (h1 a).mul (h2 a))
  set D := ∑ a, c₀ a * f' a with hDdef
  have hgl : ∀ e x, g' (e, x) = g' (e, 0) + x * D := by
    intro e x
    simp only [g', _root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, hDdef, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [fs, sn]
    ring
  let T1 : ((ι → k) × k) →L[k] ((ι → k) × k) := fs.prod g'
  let T2 : ((ι → k) × k) →L[k] ((ι → k) × k) :=
    fs.prod (D⁻¹ • (sn - (g'.comp (ContinuousLinearMap.inl k (ι → k) k)).comp fs))
  have hl : Function.LeftInverse T2 T1 := by
    rintro ⟨e, x⟩
    show (e, D⁻¹ • (g' (e, x) - g' (e, 0))) = (e, x)
    rw [hgl e x, add_sub_cancel_left, smul_eq_mul, mul_comm x, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
  have hr : Function.RightInverse T2 T1 := by
    rintro ⟨e, w⟩
    show (e, g' (e, D⁻¹ • (w - g' (e, 0)))) = (e, w)
    have h3 : D⁻¹ * (w - g' (e, 0)) * D = w - g' (e, 0) := by field_simp
    rw [hgl e, smul_eq_mul, h3, add_sub_cancel]
  let T := ContinuousLinearEquiv.equivOfInverse T1 T2 hl hr
  let G : (ι → k) × k → (ι → k) × k := fun p => (p.1, g p)
  have hG : HasStrictFDerivAt G (T : ((ι → k) × k) →L[k] ((ι → k) × k)) (c₀, τ₀) :=
    (fs.hasStrictFDerivAt (x := (c₀, τ₀))).prodMk hs
  have hm := hG.map_nhds_eq_of_equiv
  have hG0 : G (c₀, τ₀) = (c₀, 0) := by simp [G, g, h0]
  have hS : G '' (Set.univ ×ˢ U) ∈ 𝓝 (c₀, (0 : k)) := by
    rw [← hG0, ← hm]
    exact image_mem_map (prod_mem_nhds univ_mem hU)
  have ht : Tendsto (fun c : ι → k => (c, (0 : k))) (𝓝 c₀) (𝓝 (c₀, (0 : k))) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [ht hS] with c hc
  obtain ⟨⟨c', τ⟩, ⟨-, hτ⟩, e⟩ := hc
  have e1 : c' = c := congrArg Prod.fst e
  have e2 : g (c', τ) = 0 := congrArg Prod.snd e
  subst e1
  exact ⟨τ, hτ, e2⟩

end MoretBaillyTheory.ZerosOfLinearCombinations
end
end
section
open Filter Topology AlgebraicCurve Module
noncomputable section
namespace MoretBaillyTheory.ZerosOfLinearCombinations
variable {k L I : Type} [NontriviallyNormedField k] [CompleteSpace k] [Field L] [Algebra k L] {t : L}

theorem core (A : Arc k t) {τ₀ : k} (h₀ : τ₀ ∈ A.B) (V : Submodule k L) [FiniteDimensional k V]
    (hV : ∀ x ∈ V, x ∈ (A.P τ₀).toValuationSubring) {s : L} (hs : s ∈ V) (𝓕 : Filter I)
    (v : I → L) (hv : ∀ i, v i ∈ V)
    (lim : ∀ φ : L →ₗ[k] k, Tendsto (fun i => φ (v i)) 𝓕 (𝓝 (φ s))) :
    ((A.P τ₀).evalAt s ≠ 0 → ∃ U ∈ 𝓝 τ₀, ∀ᶠ i in 𝓕, ∀ τ ∈ U, τ ∈ A.B ∧
        v i ∈ (A.P τ).toValuationSubring ∧ (A.P τ).evalAt (v i) ≠ 0) ∧
    ((A.P τ₀).evalAt s = 0 → (∀ D, HasDerivAt (fun τ => (A.P τ).evalAt s) D τ₀ → D ≠ 0) →
      ∀ U ∈ 𝓝 τ₀, ∀ᶠ i in 𝓕, ∃ τ ∈ U, τ ∈ A.B ∧
        v i ∈ (A.P τ).toValuationSubring ∧ (A.P τ).evalAt (v i) = 0) := by
  let b := Module.finBasis k V
  let e : Fin (finrank k V) → L := fun a => (b a : L)
  have hrep : ∀ x (hx : x ∈ V), x = ∑ a, b.repr ⟨x, hx⟩ a • e a := by
    intro x hx
    have := congrArg V.subtype (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  let c : I → Fin (finrank k V) → k := fun i a => b.repr ⟨v i, hv i⟩ a
  let c₀ : Fin (finrank k V) → k := fun a => b.repr ⟨s, hs⟩ a
  have hc : Tendsto c 𝓕 (𝓝 c₀) := by
    refine tendsto_pi_nhds.2 fun a => ?_
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.coord a)
    have hφ' : ∀ x (hx : x ∈ V), φ x = b.repr ⟨x, hx⟩ a := fun x hx => by
      simpa using LinearMap.congr_fun hφ ⟨x, hx⟩
    have := lim φ
    rw [hφ' s hs] at this
    exact this.congr fun i => hφ' _ (hv i)
  have he : ∀ a, e a ∈ (A.P τ₀).toValuationSubring := fun a => hV _ (b a).2
  have reg : ∀ᶠ τ in 𝓝 τ₀, τ ∈ A.B ∧ ∀ a, e a ∈ (A.P τ).toValuationSubring :=
    (show ∀ᶠ τ in 𝓝 τ₀, τ ∈ A.B from A.op.mem_nhds h₀).and (eventually_all.2 fun a => (A.dif τ₀ h₀ _ (he a)).1)
  let f : Fin (finrank k V) → k → k := fun a τ => (A.P τ).evalAt (e a)
  choose f' hf' using fun a => (A.dif τ₀ h₀ _ (he a)).2
  have gen : ∀ τ, τ ∈ A.B → (∀ a, e a ∈ (A.P τ).toValuationSubring) → ∀ x (hx : x ∈ V),
      x ∈ (A.P τ).toValuationSubring ∧ (A.P τ).evalAt x = ∑ a, b.repr ⟨x, hx⟩ a * f a τ := by
    intro τ hB hτ x hx
    have := sum_mem_eval Finset.univ (A.P τ) (rat A hB) (fun a => b.repr ⟨x, hx⟩ a) e hτ
    rwa [← hrep x hx] at this
  have gen₀ := gen τ₀ h₀ he s hs
  have regU : {τ | τ ∈ A.B ∧ ∀ a, e a ∈ (A.P τ).toValuationSubring} ∈ 𝓝 τ₀ := reg
  constructor
  · intro hne
    rw [gen₀.2] at hne
    obtain ⟨U, hU, hev⟩ := eventually_linear_combination_ne_zero f c₀ τ₀ (fun a => (hf' a).hasDerivAt.continuousAt) hne
    refine ⟨U ∩ _, inter_mem hU regU, ?_⟩
    filter_upwards [hc.eventually hev] with i hi τ hτ
    have g := gen τ hτ.2.1 hτ.2.2 (v i) (hv i)
    exact ⟨hτ.2.1, g.1, by rw [g.2]; exact hi τ hτ.1⟩
  · intro h0 hD U hU
    rw [gen₀.2] at h0
    have hS : HasStrictDerivAt (fun τ => ∑ a, c₀ a * f a τ) (∑ a, c₀ a * f' a) τ₀ :=
      HasStrictDerivAt.fun_sum (fun a _ => (hf' a).const_mul (c₀ a))
    have heq : (fun τ => (A.P τ).evalAt s) =ᶠ[𝓝 τ₀] fun τ => ∑ a, c₀ a * f a τ := by
      filter_upwards [reg] with τ hτ using (gen τ hτ.1 hτ.2 s hs).2
    have hDne := hD _ (hS.hasDerivAt.congr_of_eventuallyEq heq)
    have := eventually_exists_zero_linear_combination f f' c₀ τ₀ hf' h0 hDne _ (inter_mem hU regU)
    filter_upwards [hc.eventually this] with i hi
    obtain ⟨τ, hτ, hz⟩ := hi
    have g := gen τ hτ.2.1 hτ.2.2 (v i) (hv i)
    exact ⟨τ, hτ.1, hτ.2.1, g.1, by rw [g.2]; exact hz⟩

end MoretBaillyTheory.ZerosOfLinearCombinations
end
end
section
open Filter Topology AlgebraicCurve Module
noncomputable section
namespace MoretBaillyTheory
open ZerosOfLinearCombinations in
theorem zer (cv : MoretBaillyTheory.T.LimitCalculus) : MoretBaillyTheory.T.ArcZerosUnderPerturbation := by
  intro k L I _ _ _ _ t A
  refine ⟨⟨injOn A, infinite A, fun τ h => t_mem A h, arc_sm_degree_eq_card A, fun G hG τ h => arcDivisor_apply_place A G hG h⟩, ?_⟩
  intro 𝓕 u s τ₀ μ h₀ hCv hs0 hu
  rcases 𝓕.eq_or_neBot with rfl | hNB
  · exact ⟨fun _ => ⟨Set.univ, univ_mem, by simp⟩, fun _ U _ => by simp⟩
  obtain ⟨-, -, -, -, hcl, hne, -, -⟩ := cv k L I 𝓕
  have hune : ∀ᶠ i in 𝓕, u i ≠ 0 := hne u s hCv hs0
  obtain ⟨⟨V, hVfd, huV⟩, hlim⟩ := hCv
  have hw0 := (A.ord τ₀ h₀).1
  have hw1 := (A.ord τ₀ h₀).2
  set w := t - algebraMap k L τ₀ with hw
  set r := w ^ (-μ) with hr
  have hr0 : r ≠ 0 := zpow_ne_zero _ hw0
  have hord : ∀ (τ : k) (x : L), x ≠ 0 →
      (A.P τ).ord (r * x) = -μ * (A.P τ).ord w + (A.P τ).ord x := by
    intro τ x hx
    rw [Place.ord_mul _ hr0 hx, hr, Place.ord_zpow]
  let v : I → L := fun i => r * u i
  let s' : L := r * s
  let V' : Submodule k L := Submodule.span k (Set.range v)
  have hle : V' ≤ V.map (LinearMap.mulLeft k r) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨u i, huV i, rfl⟩
  have hfd : FiniteDimensional k V' := Submodule.finiteDimensional_of_le hle
  have hO : ∀ x ∈ V', x ∈ (A.P τ₀).toValuationSubring := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases h : u i = 0
      · simp [v, h]
      · refine FermatLemmas.Dup.AlgebraicCurve.Place.mem_of_ord_nonneg _ (mul_ne_zero hr0 h) ?_
        rw [hord _ _ h, hw1]
        rcases hu i with h' | h'
        · exact absurd h' h
        · omega
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact smul_mem _ c hx
  have hvV : ∀ i, v i ∈ V' := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hlim' : ∀ φ : L →ₗ[k] k, Tendsto (fun i => φ (v i)) 𝓕 (𝓝 (φ s')) :=
    fun φ => hlim (φ.comp (LinearMap.mulLeft k r))
  have hsV : s' ∈ V' := hcl v s' V' hNB ⟨⟨V', hfd, hvV⟩, hlim'⟩ (Eventually.of_forall hvV)
  have co := core A h₀ V' hO hsV 𝓕 v hvV hlim'
  have hs'0 : s' ≠ 0 := mul_ne_zero hr0 hs0
  have hR := rat A h₀
  constructor
  · intro ho
    have ho' : (A.P τ₀).ord s' = 0 := by
      rw [hord _ _ hs0, hw1, ho]; ring
    obtain ⟨U, hU, hev⟩ := co.1 ((A.P τ₀).evalAt_ne_zero hR hs'0 ho')
    refine ⟨U, hU, ?_⟩
    filter_upwards [hune, hev] with i hi he
    have hvi : v i ≠ 0 := mul_ne_zero hr0 hi
    have key : ∀ τ ∈ U, (A.P τ).ord (v i) = 0 := fun τ hτ =>
      ord_eq_zero_of_eval_ne _ (rat A (he τ hτ).1) hvi (he τ hτ).2.1 (he τ hτ).2.2
    refine ⟨hi, ?_, ?_⟩
    · have := key τ₀ (mem_of_mem_nhds hU)
      rw [hord _ _ hi, hw1] at this
      omega
    · intro τ hτ hn
      have := key τ hτ
      rw [hord _ _ hi, (sub_ne A (he τ hτ).1 hn.symm).2] at this
      simpa using this
  · intro ho U hU
    have ho' : (A.P τ₀).ord s' = 1 := by
      rw [hord _ _ hs0, hw1, ho]; ring
    have hz : (A.P τ₀).evalAt s' = 0 :=
      ((A.P τ₀).evalAt_eq_zero_iff_one_le_ord hR hs'0 (hO _ hsV)).mpr (by omega)
    let σ : L := w⁻¹ * s'
    have hσ0 : σ ≠ 0 := mul_ne_zero (inv_ne_zero hw0) hs'0
    have hσo : (A.P τ₀).ord σ = 0 := by
      rw [Place.ord_mul _ (inv_ne_zero hw0) hs'0, Place.ord_inv, hw1, ho']; ring
    have hσm : σ ∈ (A.P τ₀).toValuationSubring :=
      FermatLemmas.Dup.AlgebraicCurve.Place.mem_of_ord_nonneg _ hσ0 (by omega)
    have hgne := (A.P τ₀).evalAt_ne_zero hR hσ0 hσo
    obtain ⟨hreg, g', hg⟩ := A.dif τ₀ h₀ σ hσm
    have hs'e : s' = w * σ := by
      simp only [σ]; field_simp
    have hdiff : ∀ D, HasDerivAt (fun τ => (A.P τ).evalAt s') D τ₀ → D ≠ 0 := by
      intro D hD
      have hh : HasDerivAt (fun τ => (τ - τ₀) * (A.P τ).evalAt σ)
          (1 * (A.P τ₀).evalAt σ + (τ₀ - τ₀) * g') τ₀ :=
        ((hasDerivAt_id τ₀).sub_const τ₀).mul hg.hasDerivAt
      have heq : (fun τ => (A.P τ).evalAt s') =ᶠ[𝓝 τ₀] fun τ => (τ - τ₀) * (A.P τ).evalAt σ := by
        filter_upwards [A.op.mem_nhds h₀, hreg] with τ hB hσ
        rw [hs'e, (A.P τ).evalAt_mul (rat A hB) (eval_sub A hB).1 hσ, (eval_sub A hB).2]
      have := (hh.congr_of_eventuallyEq heq).unique hD
      simp only [sub_self, zero_mul, add_zero, one_mul] at this
      rwa [← this]
    filter_upwards [hune, co.2 hz hdiff U hU] with i hi he
    obtain ⟨τ, hτU, hB, hm, hz'⟩ := he
    refine ⟨hi, τ, hτU, hB, ?_⟩
    have hvi : v i ≠ 0 := mul_ne_zero hr0 hi
    have h1 : 1 ≤ (A.P τ).ord (v i) :=
      ((A.P τ).evalAt_eq_zero_iff_one_le_ord (rat A hB) hvi hm).mp hz'
    rw [hord _ _ hi] at h1
    split_ifs with hh
    · rw [hh, hw1] at h1
      rw [hh]
      omega
    · rw [(sub_ne A hB (Ne.symm hh)).2] at h1
      simpa using h1
end MoretBaillyTheory
end
end
section
open AlgebraicCurve IsLocalRing
noncomputable section
namespace MoretBaillyTheory.AnalyticArcBranch
variable {k L R : Type} [Field k] [Field L] [Algebra k L] [CommRing R] [Algebra k R]

lemma exS [IsNoetherianRing R] (e : R →ₐ[k] L) (ε : R →ₐ[k] k) (hk : ∀ g, e g = 0 → ε g = 0) :
    ∃ S : Subring L, IsNoetherianRing S ∧ IsLocalRing S ∧ ∀ x, x ∈ S ↔ ∃ g h, ε h ≠ 0 ∧ x = e g / e h := by
  let I : Ideal R := RingHom.ker ε.toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  have hu : ∀ m : I.primeCompl, IsUnit (e.toRingHom m) := fun m =>
    Ne.isUnit fun h => m.2 (hk _ h)
  let φ : Localization.AtPrime I →+* L := IsLocalization.lift (M := I.primeCompl) hu
  refine ⟨φ.range, isNoetherianRing_range φ, IsLocalRing.of_surjective' φ.rangeRestrict
    φ.rangeRestrict_surjective, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨g, h⟩, rfl⟩ := IsLocalization.mk'_surjective I.primeCompl z
    refine ⟨g, h, h.2, ?_⟩
    have h0 : e h ≠ 0 := (hu h).ne_zero
    rw [eq_div_iff h0, mul_comm]
    exact ((IsLocalization.lift_mk'_spec hu g _ h).1 rfl).symm
  · rintro ⟨g, h, hh, rfl⟩
    have h0 : e h ≠ 0 := fun h' => hh (hk _ h')
    refine ⟨IsLocalization.mk' _ g (⟨h, hh⟩ : I.primeCompl), ?_⟩
    refine (IsLocalization.lift_mk'_spec hu g _ _).2 ?_
    change e g = e h * (e g / e h)
    field_simp

lemma unit_iff (e : R →ₐ[k] L) (ε : R →ₐ[k] k) (hk : ∀ g, e g = 0 → ε g = 0) (S : Subring L)
    (hS : ∀ x, x ∈ S ↔ ∃ g h, ε h ≠ 0 ∧ x = e g / e h) (x : S) (g h : R) (hh : ε h ≠ 0)
    (hx : x.1 = e g / e h) : IsUnit x ↔ ε g ≠ 0 := by
  have h0 : e h ≠ 0 := fun h' => hh (hk _ h')
  constructor
  · intro hu hg
    obtain ⟨z, hz⟩ := hu.exists_right_inv
    obtain ⟨g', h', hh', hz'⟩ := (hS _).1 z.2
    have h0' : e h' ≠ 0 := fun h'' => hh' (hk _ h'')
    have h1 : x.1 * z.1 = 1 := congrArg Subtype.val hz
    rw [hx, hz'] at h1
    field_simp at h1
    have := hk (g * g' - h * h') (by simp [h1])
    simp [hg, hh, hh'] at this
  · intro hg
    have g0 : e g ≠ 0 := fun h' => hg (hk _ h')
    refine IsUnit.of_mul_eq_one (⟨e h / e g, (hS _).2 ⟨h, g, hg, rfl⟩⟩ : S) (Subtype.ext ?_)
    change x.1 * (e h / e g) = 1
    rw [hx]; field_simp

theorem exPlace [IsNoetherianRing R] (e : R →ₐ[k] L) (ε : R →ₐ[k] k) (hk : ∀ g, e g = 0 → ε g = 0)
    (hfr : ∀ x : L, ∃ g h, x = e g / e h) (p : R) (hp : e p ≠ 0) (hp0 : ε p = 0)
    (hm : ∀ g, ε g = 0 → ∃ g' h, ε h ≠ 0 ∧ e g * e h = e p * e g') :
    ∃ P : Place k L, P.deg = 1 ∧ P.ord (e p) = 1 ∧
      (∀ x ∈ P.toValuationSubring, ∃ g h, ε h ≠ 0 ∧ x = e g / e h) ∧
      ∀ g h, ε h ≠ 0 → e g / e h ∈ P.toValuationSubring ∧ P.evalAt (e g / e h) = ε g / ε h := by
  obtain ⟨S, hN, hL, hS⟩ := exS e ε hk
  have hu := unit_iff e ε hk S hS
  have m1 : ∀ g, e g ∈ S := fun g => (hS _).2 ⟨g, 1, by simp, by simp⟩
  have hmax : maximalIdeal S = Ideal.span {(⟨e p, m1 p⟩ : S)} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨g, h, hh, hx'⟩ := (hS _).1 x.2
      have hg : ε g = 0 := by
        by_contra hg
        exact hx ((hu x g h hh hx').2 hg)
      obtain ⟨g', h', hh', hq⟩ := hm g hg
      have h0 : e h ≠ 0 := fun h' => hh (hk _ h')
      have h0' : e h' ≠ 0 := fun h'' => hh' (hk _ h'')
      refine Ideal.mem_span_singleton'.2 ⟨⟨e g' / e (h * h'), (hS _).2 ⟨g', h * h', by simp [hh, hh'], rfl⟩⟩,
        Subtype.ext ?_⟩
      change e g' / e (h * h') * e p = x.1
      rw [hx', map_mul]; field_simp; linear_combination -hq
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      intro h
      exact (hu _ p 1 (by simp) (by simp)).1 h hp0
  have hpr : (maximalIdeal S).IsPrincipal := ⟨⟨_, hmax⟩⟩
  have hPID : IsPrincipalIdealRing S :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 1 5).2 hpr
  have hV : ValuationRing S :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 2 5).2 hpr
  let O : ValuationSubring L := ⟨S, fun x => by
    obtain ⟨g, h, rfl⟩ := hfr x
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨e g, m1 g⟩ : S) ⟨e h, m1 h⟩
    · have hc' : e g * c.1 = e h := congrArg Subtype.val hc
      by_cases hg : e g = 0
      · left; rw [hg, zero_div]; exact S.zero_mem
      · right
        have : (e g / e h)⁻¹ = c.1 := by rw [inv_div, ← hc']; field_simp
        rw [this]; exact c.2
    · have hc' : e h * c.1 = e g := congrArg Subtype.val hc
      by_cases hg : e h = 0
      · left; rw [hg, div_zero]; exact S.zero_mem
      · left
        have : (e g / e h) = c.1 := by rw [← hc']; field_simp
        rw [this]; exact c.2⟩
  have hnu : ¬ IsUnit (⟨e p, m1 p⟩ : S) := fun h => (hu _ p 1 (by simp) (by simp)).1 h hp0
  obtain ⟨P, rfl⟩ : ∃ P : Place k L, P.toValuationSubring.toSubring = S := ⟨⟨O, fun a => by
      have := m1 (algebraMap k R a)
      rw [AlgHom.commutes] at this
      exact this, fun h => by
      have h1 : (e p)⁻¹ ∈ O := by rw [h]; trivial
      exact hnu (IsUnit.of_mul_eq_one (⟨(e p)⁻¹, h1⟩ : S) (Subtype.ext (mul_inv_cancel₀ hp))), hPID⟩, rfl⟩
  have hres : ∀ g h, ε h ≠ 0 → ∀ hx : e g / e h ∈ P.toValuationSubring,
      residue P.toValuationSubring ⟨e g / e h, hx⟩ = algebraMap k P.ResidueField (ε g / ε h) := by
    intro g h hh hx
    have h0 : e h ≠ 0 := fun h' => hh (hk _ h')
    change _ = residue P.toValuationSubring (algebraMap k P.toValuationSubring _)
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    intro hun
    refine (hu _ (g - algebraMap k R (ε g / ε h) * h) h hh ?_).1 hun ?_
    · change e g / e h - algebraMap k L (ε g / ε h) = _
      rw [map_sub, map_mul, AlgHom.commutes]; field_simp
    · rw [map_sub, map_mul, AlgHom.commutes]; simp [hh]
  refine ⟨P, ?_, ?_, fun x hx => (hS x).1 hx, fun g h hh => ?_⟩
  · refine Algebra.finrank_eq_one_iff_bijective_algebraMap.2 ⟨(algebraMap k _).injective, fun z => ?_⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective z
    obtain ⟨g, h, hh, rfl⟩ := (hS _).1 hx
    exact ⟨_, (hres g h hh hx).symm⟩
  · have : Irreducible (⟨e p, m1 p⟩ : P.toValuationSubring) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hmax
    exact P.ord_coe_irreducible this
  · have hx : e g / e h ∈ P.toValuationSubring := (hS _).2 ⟨g, h, hh, rfl⟩
    exact ⟨hx, by rw [P.evalAt_of_mem hx, hres g h hh hx, P.residueInv_algebraMap]⟩
end MoretBaillyTheory.AnalyticArcBranch
end
end
section
open Polynomial Filter Topology AlgebraicCurve
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory.AnalyticArcBranch
section alg
variable {k L : Type} [Field k] [Field L] [Algebra k L]

lemma aevalAeval_eq_evalEval_map (t y : L) (g : k[X][Y]) :
    aevalAeval t y g = (g.map (mapRingHom (algebraMap k L))).evalEval t y := by
  have : (aevalAeval t y : k[X][Y] →ₐ[k] L).toRingHom =
      (evalEvalRingHom t y).comp (mapRingHom (mapRingHom (algebraMap k L))) := by
    ext <;> simp
  exact congrArg (fun f : k[X][Y] →+* L => f g) this

lemma ker_dvd {Φ : k[X][Y]} {t y : L} (M : Mod Φ t y) (g : k[X][Y]) (hg : aevalAeval t y g = 0) : Φ ∣ g := by
  let : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap k[X] L) := transcendental_iff_injective.1 M.tr
  have : FaithfulSMul k[X] L := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have he : ∀ g : k[X][Y], aevalAeval t y g = aeval y g := fun g => by
    have : (aevalAeval t y : k[X][Y] →ₐ[k] L).toRingHom = (aeval y : k[X][Y] →ₐ[k[X]] L).toRingHom := by
      ext <;> simp [RingHom.algebraMap_toAlgebra]
    exact congrArg (fun f : k[X][Y] →+* L => f g) this
  have h0 : aeval y Φ = 0 := by rw [← he, aevalAeval_eq_evalEval_map]; exact M.root
  have hi : IsIntegral k[X] y := ⟨Φ, M.monic, h0⟩
  have h1 := minpoly.isIntegrallyClosed_dvd hi h0
  have h2 := minpoly.isIntegrallyClosed_dvd hi (p := g) (by rw [← he, hg])
  exact (((M.irr.dvd_iff.1 h1).resolve_left (minpoly.not_isUnit _ _)).dvd).trans h2

lemma split (a b : k) (g : k[X][Y]) (hg : g.evalEval a b = 0) :
    ∃ p q : k[X][Y], p * C (X - C a) + q * (Y - C (C b)) = g := by
  rw [← Ideal.mem_span_pair]
  exact mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero.2 hg

theorem exPt {Φ : k[X][Y]} {t y : L} (M : Mod Φ t y) (a b : k) (h0 : Φ.evalEval a b = 0)
    (h1 : (derivative Φ).evalEval a b ≠ 0) :
    ∃ P : Place k L, P.deg = 1 ∧ P.ord (t - algebraMap k L a) = 1 ∧
      (∀ x ∈ P.toValuationSubring, ∃ g h : k[X][Y], h.evalEval a b ≠ 0 ∧ x = aevalAeval t y g / aevalAeval t y h) ∧
      ∀ g h : k[X][Y], h.evalEval a b ≠ 0 → aevalAeval t y g / aevalAeval t y h ∈ P.toValuationSubring ∧
        P.evalAt (aevalAeval t y g / aevalAeval t y h) = g.evalEval a b / h.evalEval a b := by
  have hp : aevalAeval t y (C (X - C a) : k[X][Y]) = t - algebraMap k L a := by simp
  have hΦ : aevalAeval t y Φ = 0 := by rw [aevalAeval_eq_evalEval_map]; exact M.root
  have := exPlace (aevalAeval t y : k[X][Y] →ₐ[k] L) (aevalAeval a b) ?_ ?_ (C (X - C a)) ?_ ?_ ?_
  · rw [hp, coe_aevalAeval_eq_evalEval] at this
    exact this
  · intro g hg
    obtain ⟨q, rfl⟩ := ker_dvd M g hg
    rw [coe_aevalAeval_eq_evalEval, evalEval_mul, h0, zero_mul]
  · intro x
    have hx : x ∈ IntermediateField.adjoin k ({t, y} : Set L) := by rw [M.gen]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    have : Algebra.adjoin k ({t, y} : Set L) ≤ (aevalAeval t y : k[X][Y] →ₐ[k] L).range := by
      rw [Algebra.adjoin_le_iff]
      rintro _ (rfl | rfl)
      · exact ⟨C X, aevalAeval_X _ _⟩
      · exact ⟨Y, aevalAeval_Y _ _⟩
    obtain ⟨g, rfl⟩ := this hr
    obtain ⟨h, rfl⟩ := this hs
    exact ⟨g, h, rfl⟩
  · rw [hp, sub_ne_zero]
    rintro rfl
    exact M.tr (isAlgebraic_algebraMap a)
  · simp
  · intro g hg
    rw [coe_aevalAeval_eq_evalEval] at hg ⊢
    obtain ⟨p, q, rfl⟩ := split a b Φ h0
    obtain ⟨g₁, g₂, rfl⟩ := split a b g hg
    refine ⟨g₁ * q - p * g₂, q, ?_, ?_⟩
    · simpa [evalEval_add, evalEval_mul, evalEval_sub, evalEval_C] using h1
    · simp only [map_add, map_mul, map_sub] at hΦ ⊢
      linear_combination (aevalAeval t y g₂) * hΦ
end alg

section ana
variable {k : Type} [NontriviallyNormedField k]

lemma analyticAt_evalEval (g : k[X][Y]) (p : k × k) : AnalyticAt k (fun q : k × k => g.evalEval q.1 q.2) p := by
  have h1 : ∀ c : k[X], AnalyticAt k (fun q : k × k => c.eval q.1) p := fun c => by
    induction c using Polynomial.induction_on' with
    | add a b ha hb => simp only [eval_add]; exact ha.add hb
    | monomial n a =>
      simp only [eval_monomial]
      exact analyticAt_const.mul (analyticAt_fst.pow n)
  induction g using Polynomial.induction_on' with
  | add a b ha hb => simp only [evalEval_add]; exact ha.add hb
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]
    exact (h1 a).mul (analyticAt_snd.pow n)

lemma der_ev (g : k[X][Y]) (a b : k) :
    HasDerivAt (fun w => g.evalEval a w) ((derivative g).evalEval a b) b := by
  have := (g.map (evalRingHom a)).hasDerivAt b
  rw [derivative_map] at this
  simpa only [map_evalRingHom_eval] using this

theorem branch [CompleteSpace k] (Φ : k[X][Y]) (p : k × k) (h0 : Φ.evalEval p.1 p.2 = 0)
    (h1 : (derivative Φ).evalEval p.1 p.2 ≠ 0) :
    ∃ η : k → k, AnalyticAt k η p.1 ∧ η p.1 = p.2 ∧ ∀ᶠ s in 𝓝 p.1, Φ.evalEval s (η s) = 0 := by
  let G : k × k → k := fun q => Φ.evalEval q.1 q.2
  let F : k × k → k × k := fun q => (q.1, G q)
  have hG : AnalyticAt k G p := analyticAt_evalEval Φ p
  have hF : AnalyticAt k F p := analyticAt_fst.prod hG
  let D := fderiv k G p
  have hD : HasFDerivAt G D p := hG.differentiableAt.hasFDerivAt
  have hD1 : D (0, 1) = (derivative Φ).evalEval p.1 p.2 := by
    have h2 : HasDerivAt (fun w : k => (p.1, w)) ((0, 1) : k × k) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (HasFDerivAt.comp_hasDerivAt p.2 (l := G) hD h2).unique (der_ev Φ p.1 p.2)
  let E : k × k →L[k] k × k := (ContinuousLinearMap.fst k k k).prod D
  have hE : HasFDerivAt F E p := hasFDerivAt_fst.prodMk hD
  have hinj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, w⟩ h
    have hu : u = 0 := congrArg Prod.fst h
    subst hu
    have hw : D (0, w) = 0 := congrArg Prod.snd h
    have : ((0, w) : k × k) = w • ((0, 1) : k × k) := by simp
    rw [this, map_smul, hD1, smul_eq_mul] at hw
    simp [(mul_eq_zero.1 hw).resolve_right h1]
  have hsurj : Function.Surjective E := LinearMap.injective_iff_surjective (f := E.toLinearMap).1 hinj
  let i : (k × k) ≃L[k] (k × k) := (LinearEquiv.ofBijective E.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hi : fderiv k F p = i := by rw [hE.fderiv]; ext <;> rfl
  have hs : HasStrictFDerivAt F (i : k × k →L[k] k × k) p := hi ▸ hF.hasStrictFDerivAt
  let H := hs.toOpenPartialHomeomorph F
  have hp : p ∈ H.source := hs.mem_toOpenPartialHomeomorph_source
  have hH : AnalyticAt k H.symm (F p) := H.analyticAt_symm' hp hF hi
  have hFp : F p = (p.1, 0) := Prod.ext rfl h0
  have hc : AnalyticAt k (fun s : k => ((s, 0) : k × k)) p.1 := analyticAt_id.prod analyticAt_const
  refine ⟨fun s => (H.symm (s, 0)).2, ?_, ?_, ?_⟩
  · rw [hFp] at hH
    exact analyticAt_snd.comp (hH.comp (f := fun s : k => ((s, 0) : k × k)) hc)
  · beta_reduce; rw [← hFp]; exact congrArg Prod.snd (H.left_inv hp)
  · have ht : H.target ∈ 𝓝 ((p.1, 0) : k × k) := H.open_target.mem_nhds (hFp ▸ H.map_source hp)
    filter_upwards [hc.continuousAt.preimage_mem_nhds ht] with s hs'
    have h3 : F (H.symm (s, 0)) = (s, 0) := H.right_inv hs'
    have h4 : (H.symm (s, 0)).1 = s := congrArg Prod.fst h3
    have h5 : Φ.evalEval (H.symm (s, 0)).1 (H.symm (s, 0)).2 = 0 := congrArg Prod.snd h3
    rwa [h4] at h5
end ana
end MoretBaillyTheory.AnalyticArcBranch
end
end
section
open Polynomial Filter Topology AlgebraicCurve
open scoped Polynomial.Bivariate
namespace MoretBaillyTheory
theorem arc : T.SmoothPointArc := by
  intro k L _ _ _ _ _ Φ t y M U hU ⟨p, hpU, h0, h1⟩
  obtain ⟨η, hη, hp, hz⟩ := AnalyticArcBranch.branch Φ p h0 h1
  have han : ∀ (g : k[X][Y]) τ, AnalyticAt k η τ → AnalyticAt k (fun s => g.evalEval s (η s)) τ := fun g τ h =>
    (AnalyticArcBranch.analyticAt_evalEval g (τ, η τ)).comp (f := fun s => (s, η s)) (analyticAt_id.prod h)
  let Q : k → Prop := fun s => AnalyticAt k η s ∧ Φ.evalEval s (η s) = 0 ∧
    (derivative Φ).evalEval s (η s) ≠ 0 ∧ (s, η s) ∈ U
  have hQ : ∀ᶠ s in 𝓝 p.1, Q s := by
    refine hη.eventually_analyticAt.and (hz.and (Eventually.and ?_ ?_))
    · exact (han _ _ hη).continuousAt.eventually_ne (by rw [hp]; exact h1)
    · refine (continuousAt_id.prodMk hη.continuousAt).eventually (hU.mem_nhds ?_)
      change (p.1, η p.1) ∈ U
      rw [hp]; exact hpU
  obtain ⟨B, hB, hBo, hpB⟩ := eventually_nhds_iff.1 hQ
  obtain ⟨P₀, -⟩ := AnalyticArcBranch.exPt M p.1 p.2 h0 h1
  have : Nonempty (Place k L) := ⟨P₀⟩
  choose! P hd ho hm he using fun s (hs : s ∈ B) => AnalyticArcBranch.exPt M s (η s) (hB s hs).2.1 (hB s hs).2.2.1
  refine ⟨⟨B, hBo, ⟨_, hpB⟩, P, hd, fun τ hτ => ⟨?_, ho τ hτ⟩, fun τ hτ f hf => ?_⟩, fun τ hτ => ?_⟩
  · intro h
    have := ho τ hτ
    rw [h] at this
    simp at this
  · obtain ⟨g, h, hh, rfl⟩ := hm τ hτ f hf
    have ha := (hB τ hτ).1
    have hev : ∀ᶠ s in 𝓝 τ, s ∈ B ∧ h.evalEval s (η s) ≠ 0 :=
      Eventually.and (hBo.mem_nhds hτ) ((han h τ ha).continuousAt.eventually_ne hh)
    refine ⟨hev.mono fun s hs => (he s hs.1 g h hs.2).1, _,
      (((han g τ ha).div (han h τ ha) hh).hasStrictDerivAt).congr_of_eventuallyEq
        (hev.mono fun s hs => (he s hs.1 g h hs.2).2.symm)⟩
  · have := he τ hτ Y 1 (by simp)
    rw [aevalAeval_Y, map_one, div_one, evalEval_X, evalEval_one, div_one] at this
    refine ⟨this.1, ?_⟩
    change (τ, (P τ).evalAt y) ∈ U
    rw [this.2]
    exact (hB τ hτ).2.2.2
end MoretBaillyTheory
end
section
open Polynomial Filter Topology AlgebraicCurve Module
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory
namespace MoretBaillyLocalStep

section place
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem sub_mem (P : Place k L) {t : L} {τ : k} (h0 : t - algebraMap k L τ ≠ 0)
    (h1 : P.ord (t - algebraMap k L τ) = 1) : t - algebraMap k L τ ∈ P.toValuationSubring :=
  FermatLemmas.Dup.AlgebraicCurve.Place.mem_of_ord_nonneg P h0 (by omega)

theorem t_mem (P : Place k L) {t : L} {τ : k} (h0 : t - algebraMap k L τ ≠ 0)
    (h1 : P.ord (t - algebraMap k L τ) = 1) : t ∈ P.toValuationSubring := by
  have := add_mem (sub_mem P h0 h1) (P.algebraMap_mem' τ)
  simpa using this

theorem evalAt_t (P : Place k L) (hd : P.deg = 1) {t : L} {τ : k} (h0 : t - algebraMap k L τ ≠ 0)
    (h1 : P.ord (t - algebraMap k L τ) = 1) : P.evalAt t = τ := by
  have hr : P.IsRational := P.isRational_iff_deg_eq_one.2 hd
  have hm := sub_mem P h0 h1
  have ht := t_mem P h0 h1
  have hc := P.algebraMap_mem' τ
  have hz : P.evalAt (t - algebraMap k L τ) = 0 :=
    (P.evalAt_eq_zero_iff_one_le_ord hr h0 hm).2 (by omega)
  have a1 := P.algebraMap_evalAt hr hm
  have a2 := P.algebraMap_evalAt hr ht
  have a3 := P.algebraMap_evalAt hr hc
  rw [P.evalAt_algebraMap] at a3
  rw [hz, map_zero] at a1
  apply P.algebraMap_residueField_injective
  have e : (⟨t, ht⟩ : P.toValuationSubring) = ⟨_, hm⟩ + ⟨_, hc⟩ := Subtype.ext (by simp)
  rw [a2, a3, e, map_add, ← a1, zero_add]

theorem mem_of_integral (P : Place k L) {t x : L} (ht : t ∈ P.toValuationSubring)
    (hx : IsIntegral (Algebra.adjoin k ({t} : Set L)) x) : x ∈ P.toValuationSubring := by
  have hle : ∀ z ∈ Algebra.adjoin k ({t} : Set L), z ∈ P.toValuationSubring := by
    let O' : Subalgebra k L :=
      { P.toValuationSubring.toSubring with
        algebraMap_mem' := P.algebraMap_mem' }
    have : Algebra.adjoin k ({t} : Set L) ≤ O' := Algebra.adjoin_le (Set.singleton_subset_iff.2 (show t ∈ O' from ht))
    exact fun z hz => this hz
  let ρ : Algebra.adjoin k ({t} : Set L) →+* P.toValuationSubring :=
    { toFun := fun z => ⟨z.1, hle _ z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 : IsIntegral P.toValuationSubring x :=
    IsIntegral.map_of_comp_eq (φ := ρ) (ψ := RingHom.id L) (by ext; rfl) hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  exact y.2

theorem not_integral_inv (P : Place k L) {t f : L} (ht : t ∈ P.toValuationSubring)
    (hpos : 0 < P.ord f) : ¬ IsIntegral (Algebra.adjoin k ({t} : Set L)) f⁻¹ := by
  intro h
  have := FermatLemmas.Dup.AlgebraicCurve.Place.ord_nonneg_of_mem P (mem_of_integral P ht h)
  rw [P.ord_inv] at this
  omega
end place

section fnf
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem isFunctionFieldOver_inv {t : L} (h : IsFunctionFieldOver K t) : IsFunctionFieldOver K t⁻¹ := by
  have hne : IntermediateField.adjoin K ({t⁻¹} : Set L) = IntermediateField.adjoin K ({t} : Set L) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.2
      rintro _ rfl
      exact inv_mem (IntermediateField.mem_adjoin_simple_self K t)
    · apply IntermediateField.adjoin_le_iff.2
      intro x hx
      have h1 := inv_mem (IntermediateField.mem_adjoin_simple_self K t⁻¹)
      rw [inv_inv] at h1
      rw [Set.mem_singleton_iff.1 hx]
      exact h1
  refine ⟨fun ha => h.tr ?_, ?_⟩
  · have h2 := ha.inv
    rwa [inv_inv] at h2
  · rw [hne]; exact h.fd

theorem int_lin {J : Type} [Fintype J] (S : Set L) (c : J → K) (φ : J → L)
    (h : ∀ j, IsIntegral (Algebra.adjoin K S) (φ j)) :
    IsIntegral (Algebra.adjoin K S) (∑ j, c j • φ j) := by
  refine IsIntegral.sum _ fun j _ => ?_
  have : c j • φ j = (algebraMap K (Algebra.adjoin K S) (c j)) • φ j := by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  rw [this]
  exact (h j).smul _

theorem hasPoleOrderLe_sum_smul {J : Type} [Fintype J] {t : L} {m : ℕ} (c : J → K) (φ : J → L)
    (h : ∀ j, HasPoleOrderLe K t m (φ j)) : HasPoleOrderLe K t m (∑ j, c j • φ j) := by
  refine ⟨int_lin _ c φ fun j => (h j).1, ?_⟩
  have : (∑ j, c j • φ j) / t ^ m = ∑ j, c j • (φ j / t ^ m) := by
    simp only [Finset.sum_div, smul_div_assoc]
  rw [this]
  exact int_lin _ c _ fun j => (h j).2
end fnf

section base
variable {K k L L' : Type} [Field K] [CharZero K] [Field k] [Algebra K k] [Field L] [Algebra K L]
  [Field L'] [Algebra k L']

theorem hasPoleOrderLe_descent (baseChangeInput : T.IntegralityDescendsConstantExtension) {ι : L →+* L'} (hLD : T.LinearlyDisjointExtension K k ι) {t : L} (hF : IsFunctionFieldOver K t)
    {m n : ℕ} (e : Fin n → k) (f : Fin n → L) (hli : LinearIndependent K e)
    (hV : HasPoleOrderLe k (ι t) m (∑ j, algebraMap k L' (e j) * ι (f j))) (j : Fin n) : HasPoleOrderLe K t m (f j) := by
  refine ⟨(baseChangeInput K k L L' ι hLD t hF).2 n e f hli hV.1 j, ?_⟩
  refine (baseChangeInput K k L L' ι hLD t⁻¹ (isFunctionFieldOver_inv hF)).2 n e (fun j => f j / t ^ m) hli ?_ j
  have h2 := hV.2
  have e1 : (∑ j, algebraMap k L' (e j) * ι (f j)) / ι t ^ m =
      ∑ j, algebraMap k L' (e j) * ι (f j / t ^ m) := by
    simp only [Finset.sum_div, map_div₀, map_pow, mul_div_assoc]
  rw [e1] at h2
  rwa [map_inv₀]

theorem hasPoleOrderLe_map (baseChangeInput : T.IntegralityDescendsConstantExtension) {ι : L →+* L'} (hLD : T.LinearlyDisjointExtension K k ι) {t : L} (hF : IsFunctionFieldOver K t)
    {m : ℕ} {f : L} (hV : HasPoleOrderLe K t m f) : HasPoleOrderLe k (ι t) m (ι f) := by
  refine ⟨(baseChangeInput K k L L' ι hLD t hF).1 f hV.1, ?_⟩
  have := (baseChangeInput K k L L' ι hLD t⁻¹ (isFunctionFieldOver_inv hF)).1 _ hV.2
  rw [map_inv₀, map_div₀, map_pow] at this
  exact this
end base

end MoretBaillyLocalStep
end MoretBaillyTheory
end
end
section
open Polynomial Filter Topology AlgebraicCurve Module
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory
namespace MoretBaillyLocalStep

def GeneralPositionClause (K Kb : Type) {L : Type} [Field K] [Field Kb] [Algebra K Kb] [Field L] [Algebra K L] (t f : L)
    (ψ : integralClosure (Algebra.adjoin K ({t} : Set L)) L →+* Kb) : Prop :=
  ∀ (k L' M : Type) [Field k] [Algebra K k] [Field L'] [Algebra k L'] [Field M] [Algebra k M]
    (ι : L →+* L') (σ : Kb →+* M), T.LinearlyDisjointExtension K k ι → IsFunctionFieldOver k (ι t) →
    (∀ x : K, σ (algebraMap K Kb x) = algebraMap k M (algebraMap K k x)) →
    ∃ Q : Place k L', 0 < Q.ord (ι f) ∧ ∀ z, ι z.1 ∈ Q.toValuationSubring ∧
      (Q.deg = 1 → σ (ψ z) = algebraMap k M (Q.evalAt (ι z.1)))

def Good (K Kb k : Type) {L : Type} [Field K] [Field Kb] [Algebra K Kb] [Field k] [Algebra K k]
    [Field L] [Algebra K L] (U : Set (k × k)) (t y f : L) : Prop :=
  f ≠ 0 ∧ ¬ IsIntegral (Algebra.adjoin K ({t} : Set L)) f⁻¹ ∧
  ∀ ψ : integralClosure (Algebra.adjoin K ({t} : Set L)) L →+* Kb, GeneralPositionClause K Kb t f ψ →
    ∀ zt zy : integralClosure (Algebra.adjoin K ({t} : Set L)) L, zt.1 = t → zy.1 = y →
    ∀ (M : Type) [Field M] [Algebra k M] (σ : Kb →+* M),
      (∀ x : K, σ (algebraMap K Kb x) = algebraMap k M (algebraMap K k x)) →
      ∃ p ∈ U, σ (ψ zt) = algebraMap k M p.1 ∧ σ (ψ zy) = algebraMap k M p.2

theorem good_of {K Kb k L L' : Type} [Field K] [CharZero K] [Field Kb] [Algebra K Kb]
    [NontriviallyNormedField k] [Algebra K k] [Field L] [Algebra K L] [Field L'] [Algebra k L']
    (baseChangeInput : T.IntegralityDescendsConstantExtension) {ι : L →+* L'} (hLD : T.LinearlyDisjointExtension K k ι) {t y f : L} (hF : IsFunctionFieldOver K t) (hFk : IsFunctionFieldOver k (ι t))
    (A : Arc k (ι t)) {U : Set (k × k)}
    (hA : ∀ τ ∈ A.B, ι y ∈ (A.P τ).toValuationSubring ∧ (τ, (A.P τ).evalAt (ι y)) ∈ U)
    (hi : ι f ≠ 0 ∧ (∃ τ ∈ A.B, 0 < (A.P τ).ord (ι f)) ∧ ∀ Q : Place k L', 0 < Q.ord (ι f) →
      ι t ∈ Q.toValuationSubring → ∃ τ ∈ A.B, Q = A.P τ) : Good K Kb k U t y f := by
  obtain ⟨h0, ⟨τ, hτ, hp⟩, hQ⟩ := hi
  refine ⟨fun h => h0 (by rw [h, map_zero]), ?_, ?_⟩
  · intro hint
    have h1 := (baseChangeInput K k L L' ι hLD t hF).1 _ hint
    rw [map_inv₀] at h1
    exact not_integral_inv (A.P τ) (t_mem _ (A.ord τ hτ).1 (A.ord τ hτ).2) hp h1
  · intro ψ hψ zt zy ht hy M _ _ σ hσ
    obtain ⟨Q, hQ0, hQ1⟩ := hψ k L' M ι σ hLD hFk hσ
    obtain ⟨τ', hτ', rfl⟩ := hQ Q hQ0 (by have := (hQ1 zt).1; rwa [ht] at this)
    have hd := A.deg τ' hτ'
    have e1 := (hQ1 zt).2 hd
    have e2 := (hQ1 zy).2 hd
    rw [ht, evalAt_t _ hd (A.ord τ' hτ').1 (A.ord τ' hτ').2] at e1
    rw [hy] at e2
    exact ⟨(τ', (A.P τ').evalAt (ι y)), (hA τ' hτ').2, e1, e2⟩

theorem converges_sum_smul (cv : T.LimitCalculus) {k L' I J : Type} [NontriviallyNormedField k] [ProperSpace k] [Field L']
    [Algebra k L'] [Fintype J] (𝓕 : Filter I) (c : I → J → k) (c₀ : J → k) (w : J → L')
    (h : ∀ j, Tendsto (fun i => c i j) 𝓕 (𝓝 (c₀ j))) :
    Cv k 𝓕 (fun i => ∑ j, c i j • w j) (∑ j, c₀ j • w j) := by
  obtain ⟨hc, ha, hs, -⟩ := cv k L' I 𝓕
  have key : ∀ s : Finset J, Cv k 𝓕 (fun i => ∑ j ∈ s, c i j • w j) (∑ j ∈ s, c₀ j • w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hc 0
    | insert a s ha' ih =>
      simp only [Finset.sum_insert ha']
      exact (ha _ _ _ _ (hs _ _ _ _ (h a) (hc (w a))) ih).1
  exact key Finset.univ

theorem local_step (cv : T.LimitCalculus) (md : T.MOD) (arc : T.SmoothPointArc) (locm : T.LocalMoretBaillyStable) (baseChangeInput : T.IntegralityDescendsConstantExtension)
    {K Kb L : Type} [Field K] [CharZero K] [Field Kb] [Algebra K Kb] [Field L] [Algebra K L]
    {Φ : K[X][Y]} {t y : L} (hM : Mod Φ t y)
    (k : Type) [NontriviallyNormedField k] [ProperSpace k] [Algebra K k]
    (hirr : Irreducible (Φ.map (mapRingHom (algebraMap K k))))
    (U : Set (k × k)) (hU : IsOpen U)
    (hp : ∃ p ∈ U, (Φ.map (mapRingHom (algebraMap K k))).evalEval p.1 p.2 = 0 ∧
      (derivative (Φ.map (mapRingHom (algebraMap K k)))).evalEval p.1 p.2 ≠ 0) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m, 0 < m → m₀ ∣ m →
      ∃ (n : ℕ) (e : Fin n → k) (φ : Fin n → L), (∀ j, HasPoleOrderLe K t m (φ j)) ∧
      ∀ (J I : Type) [Fintype J] (g : Fin n → J) (φ' : J → L) (𝓕 : Filter I) (c : I → J → K),
        Function.Injective g → (∀ j, HasPoleOrderLe K t m (φ' j)) → (∀ j, φ' (g j) = φ j) →
        (∀ j, Tendsto (fun i => algebraMap K k (c i j)) 𝓕 (𝓝 (Function.extend g e 0 j))) →
        ∀ᶠ i in 𝓕, Good K Kb k U t y (∑ j, c i j • φ' j) := by
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hmon : (Φ.map (mapRingHom (algebraMap K k))).Monic := hM.monic.map _
  obtain ⟨L', _, _, t', y', hM'⟩ := (md k (Φ.map (mapRingHom (algebraMap K k)))).1 hmon hirr
  obtain ⟨ι, hit, hiy, hcomm, hind, hdesc⟩ := ((md K Φ).2.2 k).2 L L' t y t' y' hM hM'
  subst hit hiy
  have hLD : T.LinearlyDisjointExtension K k ι := ⟨hcomm, hind⟩
  have hF : IsFunctionFieldOver K t := ((md K Φ).2.1 L t y hM).1
  have hFk : IsFunctionFieldOver k (ι t) := ((md k _).2.1 L' _ _ hM').1
  obtain ⟨A, hA⟩ := arc k L' _ _ _ hM' U hU hp
  obtain ⟨m₀, hm₀, hloc⟩ := locm k L' _ A hFk
  refine ⟨m₀, hm₀, fun m hm hdvd => ?_⟩
  obtain ⟨f', hV, hst⟩ := hloc m hm hdvd
  obtain ⟨n, e, φ, hli, hz⟩ := hdesc inferInstance f' hV.1
  refine ⟨n, e, φ, hasPoleOrderLe_descent baseChangeInput hLD hF e φ hli (hz ▸ hV), ?_⟩
  intro J I _ g φ' 𝓕 c hg hφ' hφg hlim
  have hsum : ∑ j, Function.extend g e 0 j • ι (φ' j) = f' := by
    rw [hz]
    symm
    apply Fintype.sum_of_injective g hg
    · intro j hj
      rw [Function.extend_apply' _ _ _ (by simpa using hj)]
      simp
    · intro j
      rw [hg.extend_apply, hφg, Algebra.smul_def]
  have hcv : Cv k 𝓕 (fun i => ι (∑ j, c i j • φ' j)) f' := by
    have h := converges_sum_smul cv 𝓕 (fun i j => algebraMap K k (c i j)) (Function.extend g e 0)
      (fun j => ι (φ' j)) hlim
    rw [hsum] at h
    have e2 : (fun i => ι (∑ j, c i j • φ' j)) =
        fun i => ∑ j, algebraMap K k (c i j) • ι (φ' j) := by
      funext i
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, hcomm, Algebra.smul_def]
    rw [e2]
    exact h
  have hVu : ∀ i, HasPoleOrderLe k (ι t) m (ι (∑ j, c i j • φ' j)) :=
    fun i => hasPoleOrderLe_map baseChangeInput hLD hF (hasPoleOrderLe_sum_smul _ _ hφ')
  filter_upwards [hst I 𝓕 _ hVu hcv] with i hi
  exact good_of baseChangeInput hLD hF hFk A hA hi

end MoretBaillyLocalStep
end MoretBaillyTheory
end
end
section
open Polynomial Filter Topology AlgebraicCurve Module
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory
namespace MoretBaillyLocalStep

theorem eqn {K Kb L : Type} [Field K] [Field Kb] [Algebra K Kb] [Field L] [Algebra K L]
    {Φ : K[X][Y]} {t y : L} (hM : (Φ.map (mapRingHom (algebraMap K L))).evalEval t y = 0)
    (ψ : integralClosure (Algebra.adjoin K ({t} : Set L)) L →+* Kb)
    (h1 : ∀ x : K, ∀ h, ψ ⟨algebraMap K L x, h⟩ = algebraMap K Kb x)
    (zt zy : integralClosure (Algebra.adjoin K ({t} : Set L)) L) (ht : zt.1 = t) (hy : zy.1 = y) :
    (Φ.map (mapRingHom (algebraMap K Kb))).evalEval (ψ zt) (ψ zy) = 0 := by
  have hmem : ∀ x : K, algebraMap K L x ∈ integralClosure (Algebra.adjoin K ({t} : Set L)) L :=
    fun x => isIntegral_algebraMap (R := Algebra.adjoin K ({t} : Set L))
      (x := ⟨algebraMap K L x, Subalgebra.algebraMap_mem _ x⟩)
  let κ : K →+* integralClosure (Algebra.adjoin K ({t} : Set L)) L :=
    { toFun := fun x => ⟨algebraMap K L x, hmem x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let j : integralClosure (Algebra.adjoin K ({t} : Set L)) L →+* L :=
    (integralClosure (Algebra.adjoin K ({t} : Set L)) L).val.toRingHom
  have hj : Function.Injective j := Subtype.val_injective
  have c1 : j.comp κ = algebraMap K L := by ext x; rfl
  have c2 : ψ.comp κ = algebraMap K Kb := by ext x; exact h1 x _
  have e0 : (Φ.map (mapRingHom κ)).evalEval zt zy = 0 := by
    apply hj
    rw [map_zero, ← map_mapRingHom_evalEval, Polynomial.map_map, mapRingHom_comp, c1]
    have a : j zt = t := ht
    have b : j zy = y := hy
    rw [a, b]
    exact hM
  have e1 := map_mapRingHom_evalEval (f := ψ) (p := Φ.map (mapRingHom κ)) zt zy
  rw [e0, map_zero, Polynomial.map_map, mapRingHom_comp, c2] at e1
  exact e1

end MoretBaillyLocalStep

theorem moretBailly_of (cv : T.LimitCalculus) (md : T.MOD) (arc : T.SmoothPointArc) (locm : T.LocalMoretBaillyStable) (baseChangeInput : T.IntegralityDescendsConstantExtension) (gp : T.GlobalFunctionZeros) :
    MoretBaillyPop := by
  intro K _ _ Kb _ _ _ S _ _ k _ _ _ hd Φ hmon hirr U hU hpt
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨v₀⟩ := ‹Nonempty S›
  have hΦ : Irreducible Φ := ((md K Φ).2.2 (k v₀)).1 hmon (hirr v₀)
  obtain ⟨L, _, _, t, y, hM⟩ := (md K Φ).1 hmon hΦ
  obtain ⟨hF, hy⟩ := (md K Φ).2.1 L t y hM
  have hloc := fun v => MoretBaillyLocalStep.local_step (Kb := Kb) cv md arc locm baseChangeInput hM (k v) (hirr v) (U v)
    (hU v) (hpt v)
  choose m₀ hm₀ hl using hloc
  have hm : 0 < ∏ v, m₀ v := Finset.prod_pos fun v _ => hm₀ v
  have hdvd : ∀ v, m₀ v ∣ ∏ v, m₀ v := fun v => Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
  choose n e φ hφ hgood using fun v => hl v _ hm (hdvd v)
  let φ' : (Σ v, Fin (n v)) → L := fun j => φ j.1 j.2
  have hφ' : ∀ j, HasPoleOrderLe K t (∏ v, m₀ v) (φ' j) := fun j => hφ j.1 j.2
  let g : ∀ v, Fin (n v) → (Σ v, Fin (n v)) := fun v j => ⟨v, j⟩
  have hg : ∀ v, Function.Injective (g v) := fun v a b h => eq_of_heq (Sigma.mk.inj h).2
  let c₀ : (Σ v, Fin (n v)) → ∀ v, k v := fun j v => Function.extend (g v) (e v) 0 j
  let F : ((Σ v, Fin (n v)) → K) → (Σ v, Fin (n v)) → ∀ v, k v :=
    fun c j v => algebraMap K (k v) (c j)
  have hne : (comap F (𝓝 c₀)).NeBot := by
    have hdr : DenseRange F := DenseRange.piMap (fun _ => hd)
    refine comap_neBot fun s hs => ?_
    obtain ⟨u, hus, huo, hu⟩ := mem_nhds_iff.1 hs
    obtain ⟨a, ha⟩ := hdr.exists_mem_open huo ⟨_, hu⟩
    exact ⟨a, hus ha⟩
  have hlim : ∀ v j, Tendsto (fun c : (Σ v, Fin (n v)) → K => algebraMap K (k v) (c j))
      (comap F (𝓝 c₀)) (𝓝 (Function.extend (g v) (e v) 0 j)) := fun v j => by
    have h1 : Tendsto (fun x : (Σ v, Fin (n v)) → ∀ v, k v => x j v) (𝓝 c₀) (𝓝 (c₀ j v)) :=
      ((continuous_apply v).comp (continuous_apply j)).tendsto c₀
    exact h1.comp tendsto_comap
  have hev : ∀ v, ∀ᶠ c in comap F (𝓝 c₀), MoretBaillyLocalStep.Good K Kb (k v) (U v) t y (∑ j, c j • φ' j) :=
    fun v => hgood v _ _ (g v) φ' _ id (hg v) hφ' (fun j => rfl) (hlim v)
  obtain ⟨c, hc⟩ := (eventually_all.2 hev).exists
  obtain ⟨ψ, h1, -, h3⟩ := gp K Kb L t (∑ j, c j • φ' j) hF (hc v₀).1
    (MoretBaillyLocalStep.hasPoleOrderLe_sum_smul c φ' hφ').1 (hc v₀).2.1
  let zt : integralClosure (Algebra.adjoin K ({t} : Set L)) L :=
    ⟨t, (Algebra.subset_adjoin rfl : t ∈ Algebra.adjoin K ({t} : Set L)) |> fun h =>
      isIntegral_algebraMap (R := Algebra.adjoin K ({t} : Set L)) (x := ⟨t, h⟩)⟩
  let zy : integralClosure (Algebra.adjoin K ({t} : Set L)) L := ⟨y, hy⟩
  refine ⟨ψ zt, ψ zy, MoretBaillyLocalStep.eqn hM.root ψ h1 zt zy rfl rfl, ?_⟩
  intro v M _ _ σ hσ
  exact (hc v).2.2 ψ h3 zt zy rfl rfl M σ hσ

end MoretBaillyTheory
end
end
section
open Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory.MinpolyIntegrality

theorem minpoly_eq {R M : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field M] [Algebra R M]
    [FaithfulSMul R M] (Φ : R[X]) (hm : Φ.Monic) (hi : Irreducible Φ) (y : M) (h : aeval y Φ = 0) :
    IsIntegral R y ∧ minpoly R y = Φ := by
  have hs : IsIntegral R y := ⟨Φ, hm, by simpa [aeval_def] using h⟩
  refine ⟨hs, ?_⟩
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hs h
  rcases hi.isUnit_or_isUnit hc with h1 | h1
  · exact absurd h1 (minpoly.not_isUnit R y)
  · exact eq_of_monic_of_associated (minpoly.monic hs) hm
      (hc ▸ (associated_mul_unit_right _ _ h1))

theorem dvd_of_eval {R M : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field M]
    (i : R →+* M) (hi : Function.Injective i) (Φ : R[X]) (hm : Φ.Monic) (hirr : Irreducible Φ) (y : M)
    (h : eval₂ i y Φ = 0) {g : R[X]} (hg : eval₂ i y g = 0) : Φ ∣ g := by
  let _ : Algebra R M := i.toAlgebra
  have : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).2 hi
  obtain ⟨hs, he⟩ := minpoly_eq Φ hm hirr y (by rw [aeval_def]; exact h)
  rw [← he]
  exact minpoly.isIntegrallyClosed_dvd hs (by rw [aeval_def]; exact hg)

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def ev (t y : L) : k[X][Y] →+* L := eval₂RingHom (aeval t : k[X] →ₐ[k] L).toRingHom y

theorem ev_apply (t y : L) (g : k[X][Y]) : ev t y g = eval₂ (aeval t : k[X] →ₐ[k] L).toRingHom y g := rfl

theorem evalEval_map_eq (t y : L) (p : k[X][Y]) :
    (p.map (mapRingHom (algebraMap k L))).evalEval t y = ev t y p := by
  have : (evalEvalRingHom t y).comp (mapRingHom (mapRingHom (algebraMap k L))) = ev t y := by
    ext <;> simp [ev]
  exact congrArg (fun f => f p) this

theorem ev_mem (t y : L) (S : Subring L) (hc : ∀ c : k, algebraMap k L c ∈ S) (ht : t ∈ S) (hy : y ∈ S)
    (g : k[X][Y]) : ev t y g ∈ S := by
  have h1 : ∀ p : k[X], aeval t p ∈ S := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | monomial n c => rw [aeval_monomial]; exact S.mul_mem (hc c) (S.pow_mem ht n)
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial n c =>
    rw [ev_apply, eval₂_monomial]; exact S.mul_mem (h1 c) (S.pow_mem hy n)

variable {Φ : k[X][Y]} {t y : L}

theorem Mod_ev (h : Mod Φ t y) : ev t y Φ = 0 := by
  rw [← evalEval_map_eq]; exact h.root

theorem Mod_inj (h : Mod Φ t y) : Function.Injective (aeval t : k[X] →ₐ[k] L).toRingHom :=
  (transcendental_iff_injective).1 h.tr

theorem Mod_dvd (h : Mod Φ t y) {g : k[X][Y]} (hg : ev t y g = 0) : Φ ∣ g :=
  dvd_of_eval _ (Mod_inj h) Φ h.monic h.irr y (Mod_ev h) hg

theorem Mod_div (h : Mod Φ t y) (x : L) : ∃ g g' : k[X][Y], ev t y g' ≠ 0 ∧ x = ev t y g / ev t y g' := by
  let B : Subalgebra k L := { (ev (k := k) t y).range with
    algebraMap_mem' := fun r => ⟨C (C r), by simp [ev]⟩ }
  have hB : Algebra.adjoin k ({t, y} : Set L) ≤ B := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl)
    · exact ⟨C X, by simp [ev]⟩
    · exact ⟨X, by simp [ev]⟩
  have hx : x ∈ IntermediateField.adjoin k ({t, y} : Set L) := by rw [h.gen]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨g, rfl⟩ := hB hr
  obtain ⟨g', rfl⟩ := hB hs
  by_cases h0 : ev t y g' = 0
  · exact ⟨0, 1, by simp, by simp [h0]⟩
  · exact ⟨g, g', h0, rfl⟩

theorem Mod_int (h : Mod Φ t y) {A : Type} [CommRing A] [Algebra A L] (φ : k[X] →+* A)
    (hφ : ∀ p, algebraMap A L (φ p) = aeval t p) : IsIntegral A y := by
  refine ⟨Φ.map φ, h.monic.map φ, ?_⟩
  rw [eval₂_map]
  have : (algebraMap A L).comp φ = (aeval t : k[X] →ₐ[k] L).toRingHom := RingHom.ext hφ
  rw [this]; exact Mod_ev h

theorem fd_of {E : Type} [Field E] [Algebra E L] {y : L} (hy : IsIntegral E y)
    (hall : ∀ x : L, x ∈ IntermediateField.adjoin E ({y} : Set L)) : FiniteDimensional E L := by
  have h1 : FiniteDimensional E (IntermediateField.adjoin E ({y} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional hy
  have h2 : IntermediateField.adjoin E ({y} : Set L) = ⊤ := by
    ext x; simp [hall x]
  rw [h2] at h1
  exact (IntermediateField.topEquiv (F := E) (E := L)).toLinearEquiv.finiteDimensional

theorem isFunctionFieldOver_and_isIntegral_of_model (h : Mod Φ t y) : IsFunctionFieldOver k t ∧ IsIntegral (Algebra.adjoin k ({t} : Set L)) y := by
  constructor
  · refine ⟨h.tr, ?_⟩
    set E := IntermediateField.adjoin k ({t} : Set L) with hE
    have ht : t ∈ E := IntermediateField.mem_adjoin_simple_self k t
    have hy : IsIntegral E y := Mod_int h (aeval (⟨t, ht⟩ : E) : k[X] →ₐ[k] E).toRingHom (fun p => by
      have := aeval_algHom_apply (E.val) (⟨t, ht⟩ : E) p
      simpa using this.symm)
    refine fd_of hy (fun x => ?_)
    obtain ⟨g, g', -, rfl⟩ := Mod_div h x
    set F := IntermediateField.adjoin E ({y} : Set L) with hF
    have key : ∀ g : k[X][Y], ev t y g ∈ F := fun g =>
      ev_mem t y F.toSubfield.toSubring
        (fun c => F.algebraMap_mem (algebraMap k E c))
        (F.algebraMap_mem (⟨t, ht⟩ : E))
        (IntermediateField.mem_adjoin_simple_self E y) g
    exact F.div_mem (key g) (key g')
  · have ht : t ∈ Algebra.adjoin k ({t} : Set L) := Algebra.self_mem_adjoin_singleton k t
    exact Mod_int h (aeval (⟨t, ht⟩ : Algebra.adjoin k ({t} : Set L))).toRingHom (fun p => by
      have := aeval_algHom_apply (Algebra.adjoin k ({t} : Set L)).val ⟨t, ht⟩ p
      simpa using this.symm)

end MoretBaillyTheory.MinpolyIntegrality
end
end
section
open Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory.MinpolyIntegrality

theorem model_aux {K L : Type} [Field K] [Field L] [Algebra K L] (Φ : K[X][Y]) (hm : Φ.Monic)
    (hi : Irreducible Φ) (m : AdjoinRoot Φ →+* L) (hinj : Function.Injective m)
    (hc : ∀ c : K, algebraMap K L c = m (AdjoinRoot.of Φ (C c)))
    (hs : ∀ x : L, ∃ a b, x = m a / m b) :
    Mod Φ (m (AdjoinRoot.of Φ X)) (m (AdjoinRoot.root Φ)) := by
  set t := m (AdjoinRoot.of Φ X) with ht
  set y := m (AdjoinRoot.root Φ) with hy
  have hev : (ev t y : K[X][Y] →+* L) = m.comp (AdjoinRoot.mk Φ) := by
    have e1 : ∀ c : K, ev t y (C (C c) : K[X][Y]) = m (AdjoinRoot.mk Φ (C (C c))) := fun c => by
      have : ev t y (C (C c) : K[X][Y]) = algebraMap K L c := by simp [ev]
      rw [this, hc]; rfl
    have e2 : ev t y (C X : K[X][Y]) = m (AdjoinRoot.mk Φ (C X)) := by
      have : ev t y (C X : K[X][Y]) = t := by simp [ev]
      rw [this]; rfl
    have e3 : ev t y (X : K[X][Y]) = m (AdjoinRoot.mk Φ X) := by
      have : ev t y (X : K[X][Y]) = y := by simp [ev]
      rw [this]; rfl
    ext
    · exact e1 _
    · exact e2
    · exact e3
  have hev' : ∀ g : K[X][Y], ev t y g = m (AdjoinRoot.mk Φ g) := fun g => congrArg (fun f => f g) hev
  refine ⟨hm, hi, ?_, ?_, ?_⟩
  · refine transcendental_iff_injective.2 ((injective_iff_map_eq_zero _).2 fun p hp => ?_)
    have h1 : ev t y (C p : K[X][Y]) = 0 := by simpa [ev] using hp
    rw [hev'] at h1
    have h2 : Φ ∣ C p := AdjoinRoot.mk_eq_zero.1 (hinj (h1.trans (map_zero m).symm))
    by_contra h0
    have h3 : Φ.natDegree ≤ (C p : K[X][Y]).natDegree :=
      natDegree_le_of_dvd h2 (by simpa using h0)
    rw [natDegree_C] at h3
    exact hi.ne_one (eq_one_of_monic_natDegree_zero hm (by omega))
  · rw [evalEval_map_eq, hev', AdjoinRoot.mk_self, map_zero]
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, b, rfl⟩ := hs x
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨g', rfl⟩ := AdjoinRoot.mk_surjective b
    set F := IntermediateField.adjoin K ({t, y} : Set L) with hF
    have key : ∀ g : K[X][Y], m (AdjoinRoot.mk Φ g) ∈ F := fun g => by
      rw [← hev']
      exact ev_mem t y F.toSubfield.toSubring (fun c => F.algebraMap_mem c)
        (IntermediateField.subset_adjoin K _ (by simp))
        (IntermediateField.subset_adjoin K _ (by simp)) g
    exact F.div_mem (key g) (key g')

theorem exists_model (K : Type) [Field K] (Φ : K[X][Y]) (hm : Φ.Monic) (hi : Irreducible Φ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (t y : L), Mod Φ t y := by
  have : IsDomain (AdjoinRoot Φ) := AdjoinRoot.isDomain_of_prime hi.prime
  refine ⟨FractionRing (AdjoinRoot Φ), inferInstance, inferInstance, _, _,
    model_aux Φ hm hi (algebraMap (AdjoinRoot Φ) (FractionRing (AdjoinRoot Φ)))
      (IsFractionRing.injective _ _) (fun c => ?_) (fun x => ?_)⟩
  · rw [IsScalarTower.algebraMap_apply K (AdjoinRoot Φ) (FractionRing (AdjoinRoot Φ)),
      AdjoinRoot.algebraMap_eq']
    rfl
  · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := AdjoinRoot Φ) x
    exact ⟨a, b, rfl⟩

section iota
variable {K k L L' : Type} [Field K] [Field k] [Algebra K k] [Field L] [Algebra K L] [Field L'] [Algebra k L']
  {Φ : K[X][Y]} {t y : L} {t' y' : L'}

abbrev bc (K k : Type) [Field K] [Field k] [Algebra K k] (g : K[X][Y]) : k[X][Y] :=
  g.map (mapRingHom (algebraMap K k))

theorem dvd_of_bc_dvd_of_monic {g : K[X][Y]} (hm : Φ.Monic) (h : bc K k Φ ∣ bc K k g) : Φ ∣ g := by
  have hinj : Function.Injective (mapRingHom (algebraMap K k)) :=
    Polynomial.map_injective _ (algebraMap K k).injective
  have hm' : (bc K k Φ).Monic := hm.map _
  have h0 : (bc K k g) %ₘ (bc K k Φ) = 0 := (modByMonic_eq_zero_iff_dvd hm').2 h
  rw [← map_modByMonic _ hm] at h0
  have h1 : g %ₘ Φ = 0 := (Polynomial.map_eq_zero_iff hinj).1 h0
  exact (modByMonic_eq_zero_iff_dvd hm).1 h1

theorem exists_iota (h : Mod Φ t y) (h' : Mod (bc K k Φ) t' y') :
    ∃ ι : L →+* L', ∀ g : K[X][Y], ι (ev t y g) = ev t' y' (bc K k g) := by
  let i' : K[X] →+* L' := (aeval t' : k[X] →ₐ[k] L').toRingHom.comp (mapRingHom (algebraMap K k))
  have hbc : ∀ g : K[X][Y], eval₂ i' y' g = ev t' y' (bc K k g) := fun g => by
    rw [ev_apply, eval₂_map]
  let a : AdjoinRoot Φ →+* L := AdjoinRoot.lift _ y (Mod_ev h)
  let a' : AdjoinRoot Φ →+* L' := AdjoinRoot.lift i' y' (by rw [hbc]; exact Mod_ev h')
  have ha : ∀ g, a (AdjoinRoot.mk Φ g) = ev t y g := fun g => AdjoinRoot.lift_mk _ _
  have ha' : ∀ g, a' (AdjoinRoot.mk Φ g) = ev t' y' (bc K k g) := fun g =>
    (AdjoinRoot.lift_mk _ _).trans (hbc g)
  have hinj : Function.Injective a := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [ha] at hx
    exact AdjoinRoot.mk_eq_zero.2 (Mod_dvd h hx)
  have hinj' : Function.Injective a' := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [ha'] at hx
    exact AdjoinRoot.mk_eq_zero.2 (dvd_of_bc_dvd_of_monic h.monic (Mod_dvd h' hx))
  have : IsDomain (AdjoinRoot Φ) := hinj.isDomain a
  let _ : Algebra (AdjoinRoot Φ) L := a.toAlgebra
  have : FaithfulSMul (AdjoinRoot Φ) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsFractionRing (AdjoinRoot Φ) L := IsFractionRing.of_field _ _ fun x => by
    obtain ⟨g, g', -, rfl⟩ := Mod_div h x
    exact ⟨AdjoinRoot.mk Φ g, AdjoinRoot.mk Φ g', by
      change _ = a _ / a _
      rw [ha, ha]⟩
  refine ⟨IsFractionRing.lift hinj', fun g => ?_⟩
  rw [← ha, ← ha']
  exact IsFractionRing.lift_algebraMap hinj' _

end iota
end MoretBaillyTheory.MinpolyIntegrality
end
end
section
open Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory.MinpolyIntegrality

theorem ev_CC {k L : Type} [Field k] [Field L] [Algebra k L] (t y : L) (c : k) :
    ev t y (C (C c) : k[X][Y]) = algebraMap k L c := by simp [ev]

theorem common_denom {k L J : Type} [Field k] [Field L] [Algebra k L] [Fintype J] {Φ : k[X][Y]} {t y : L}
    (h : Mod Φ t y) (f : J → L) : ∃ d : k[X][Y], ev t y d ≠ 0 ∧
      ∀ j, ∃ u : k[X][Y], u.degree < Φ.degree ∧ f j * ev t y d = ev t y u := by
  classical
  choose g g' hg' hf using fun j => Mod_div h (f j)
  refine ⟨∏ j, g' j, ?_, fun j => ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hg' j
  · let u := g j * ∏ i ∈ Finset.univ.erase j, g' i
    refine ⟨u %ₘ Φ, degree_modByMonic_lt _ h.monic, ?_⟩
    have e : ev t y (u %ₘ Φ) = ev t y u := by
      conv_rhs => rw [← modByMonic_add_div u Φ]
      simp [Mod_ev h]
    rw [e, ← Finset.mul_prod_erase Finset.univ g' (Finset.mem_univ j), hf j, map_mul, map_mul]
    have := hg' j
    field_simp

theorem indep {K k L L' J : Type} [Field K] [Field k] [Algebra K k] [Field L] [Algebra K L] [Field L']
    [Algebra k L'] [Fintype J] {Φ : K[X][Y]} {t y : L} {t' y' : L'}
    (h : Mod Φ t y) (h' : Mod (bc K k Φ) t' y') (ι : L →+* L')
    (hι : ∀ g : K[X][Y], ι (ev t y g) = ev t' y' (bc K k g)) (e : J → k) (f : J → L)
    (he : LinearIndependent K e) (hs : ∑ j, algebraMap k L' (e j) * ι (f j) = 0) (j : J) : f j = 0 := by
  obtain ⟨d, hd, hu⟩ := common_denom h f
  choose u hdeg hfu using hu
  have h1 : ∑ j, algebraMap k L' (e j) * ev t' y' (bc K k (u j)) = 0 := by
    have : (∑ j, algebraMap k L' (e j) * ι (f j)) * ι (ev t y d) = 0 := by rw [hs, zero_mul]
    rw [Finset.sum_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← map_mul, hfu, hι]
  let G : k[X][Y] := ∑ j, C (C (e j)) * bc K k (u j)
  have hG : ev t' y' G = 0 := by
    rw [← h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ev_CC]
  have hΦ0 : ⊥ < Φ.degree := bot_lt_iff_ne_bot.2 (degree_ne_bot.2 h.monic.ne_zero)
  have hdeg' : G.degree < (bc K k Φ).degree := by
    rw [Monic.degree_map h.monic]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hΦ0).2 fun j _ => ?_)
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt ((degree_map_le).trans_lt (hdeg j))
  have G0 : G = 0 := eq_zero_of_dvd_of_degree_lt (Mod_dvd h' hG) hdeg'
  have hc : ∀ j b a, ((u j).coeff b).coeff a = 0 := by
    intro j b a
    have e0 : (G.coeff b).coeff a = 0 := by simp [G0]
    have e1 : (G.coeff b).coeff a = ∑ j, ((u j).coeff b).coeff a • e j := by
      simp [G, Algebra.smul_def, mul_comm]
    exact Fintype.linearIndependent_iff.1 he _ (e1.symm.trans e0) j
  have hu0 : u j = 0 := by
    ext b a; simpa using hc j b a
  have := hfu j
  rw [hu0, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right hd

theorem span_form {K k L L' : Type} [Field K] [Field k] [Algebra K k] [Field L] [Algebra K L] [Field L']
    [Algebra k L'] (ι : L →+* L')
    (hc : ∀ x : K, ι (algebraMap K L x) = algebraMap k L' (algebraMap K k x)) {z : L'}
    (hz : z ∈ Submodule.span k (Set.range ι)) :
    ∃ (n : ℕ) (e : Fin n → k) (f : Fin n → L), LinearIndependent K e ∧
      z = ∑ j, algebraMap k L' (e j) * ι (f j) := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  let W : Submodule K k := Submodule.span K (↑(c.support.image c) : Set k)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
  let b := Module.finBasis K W
  have hmem : ∀ x, c x ∈ W := fun x => by
    by_cases hx : x ∈ c.support
    · exact Submodule.subset_span (by simpa using ⟨x, by simpa using hx, rfl⟩)
    · rw [Finsupp.notMem_support_iff.1 hx]; exact zero_mem _
  have hrep : ∀ x, c x = ∑ j, b.repr ⟨c x, hmem x⟩ j • (b j : k) := fun x => by
    have := congrArg W.subtype (b.sum_repr ⟨c x, hmem x⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at this
    exact this.symm
  refine ⟨_, fun j => (b j : k), fun j => ∑ x ∈ c.support, b.repr ⟨c x, hmem x⟩ j • x,
    b.linearIndependent.map' W.subtype W.ker_subtype, ?_⟩
  rw [Finsupp.sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [hrep x, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def (b.repr _ j) x, map_mul, hc, Algebra.smul_def (_ : k), Algebra.smul_def (b.repr _ j),
    map_mul]
  ring

theorem int_conv {A B M : Type} [CommRing A] [CommRing B] [Nontrivial B] [CommRing M] [Algebra A M] [Algebra B M]
    (φ : A →+* B) (hφ : Function.Surjective φ) (hc : ∀ a, algebraMap B M (φ a) = algebraMap A M a) {z : M}
    (hz : IsIntegral B z) : IsIntegral A z := by
  obtain ⟨p, pm, hp⟩ := hz
  obtain ⟨q, hq, -, qm⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts _).2 (Polynomial.map_surjective φ hφ p)) pm
  refine ⟨q, qm, ?_⟩
  rw [← hq, eval₂_map] at hp
  have : (algebraMap B M).comp φ = algebraMap A M := RingHom.ext hc
  rwa [this] at hp

section diff
variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] {Ψ : k[X][Y]} {t y : L}

theorem diff_mul (h : Mod Ψ t y) {z : L} (hz : IsIntegral (Algebra.adjoin k ({t} : Set L)) z) :
    ev t y (derivative Ψ) ≠ 0 ∧ ∃ g : k[X][Y], ev t y (derivative Ψ) * z = ev t y g := by
  let _ : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  have hmap : ∀ p : k[X], algebraMap k[X] L p = aeval t p := fun _ => rfl
  have hev : ∀ g : k[X][Y], aeval y g = ev t y g := fun _ => rfl
  have : FaithfulSMul k[X] L := (faithfulSMul_iff_algebraMap_injective _ _).2 (Mod_inj h)
  let F := FractionRing k[X]
  let _ : Algebra F L := FractionRing.liftAlgebra k[X] L
  have : IsScalarTower k[X] F L := FractionRing.isScalarTower_liftAlgebra k[X] L
  obtain ⟨hs, hmin⟩ := minpoly_eq Ψ h.monic h.irr y (by rw [hev]; exact Mod_ev h)
  have hminF : minpoly F y = Ψ.map (algebraMap k[X] F) := by
    rw [← hmin]; exact minpoly.isIntegrallyClosed_eq_field_fractions' F hs
  have hyF : IsIntegral F y := hs.tower_top
  have hall : ∀ x : L, x ∈ IntermediateField.adjoin F ({y} : Set L) := fun x => by
    obtain ⟨g, g', -, rfl⟩ := Mod_div h x
    set E := IntermediateField.adjoin F ({y} : Set L) with hE
    have hA : ∀ p : k[X], aeval t p ∈ E := fun p => by
      rw [← hmap, IsScalarTower.algebraMap_apply k[X] F L]
      exact E.algebraMap_mem _
    have key : ∀ g : k[X][Y], ev t y g ∈ E := fun g =>
      ev_mem t y E.toSubfield.toSubring (fun c => by simpa using hA (C c))
        (by simpa using hA X) (IntermediateField.mem_adjoin_simple_self F y) g
    exact E.div_mem (key g) (key g')
  have : FiniteDimensional F L := fd_of hyF hall
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hx : Algebra.adjoin F {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyF.isAlgebraic]
    exact eq_top_iff.2 fun x _ => hall x
  have hdual := traceForm_dualSubmodule_adjoin k[X] F hx hs
  have ht : t ∈ Algebra.adjoin k ({t} : Set L) := Algebra.self_mem_adjoin_singleton k t
  have hzi : IsIntegral k[X] z := by
    refine int_conv (aeval (⟨t, ht⟩ : Algebra.adjoin k ({t} : Set L))).toRingHom ?_ (fun p => ?_) hz
    · rintro ⟨x, hx⟩
      have hx' := hx
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
      obtain ⟨p, rfl⟩ := hx'
      refine ⟨p, Subtype.ext ?_⟩
      simp
    · rw [hmap]; simp
  have hzd : z ∈ (Algebra.traceForm F L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin k[X] {y})) := by
    intro w hw
    have hwi : IsIntegral k[X] w := adjoin_le_integralClosure hs hw
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := F) (hzi.mul hwi))
    exact Submodule.mem_one.2 ⟨a, by simpa using ha⟩
  rw [hdual] at hzd
  have hD : aeval y (derivative (minpoly F y)) = ev t y (derivative Ψ) := by
    rw [hminF, derivative_map, aeval_map_algebraMap, hev]
  have hD0 : ev t y (derivative Ψ) ≠ 0 := by
    rw [← hD]
    exact (Algebra.IsSeparable.isSeparable F y).aeval_derivative_ne_zero (minpoly.aeval F y)
  refine ⟨hD0, ?_⟩
  obtain ⟨w, hw, hwz⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.1 hzd
  have hw' : w ∈ Algebra.adjoin k[X] {y} := hw
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hw'
  obtain ⟨g, rfl⟩ := hw'
  refine ⟨g, ?_⟩
  rw [← hwz, hD, smul_eq_mul, ← hev g]
  change _ * (_ * aeval y g) = _
  field_simp
end diff

end MoretBaillyTheory.MinpolyIntegrality
end
end
section
open Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory
open MinpolyIntegrality

theorem mod : MoretBaillyTheory.T.MOD := by
  intro K _ Φ
  refine ⟨exists_model K Φ, fun L _ _ t y h => isFunctionFieldOver_and_isIntegral_of_model h, fun k _ _ =>
    ⟨fun hm hi => hm.irreducible_of_irreducible_map _ _ hi, ?_⟩⟩
  intro L L' _ _ _ _ t y t' y' h h'
  obtain ⟨ι, hι⟩ := exists_iota (k := k) h h'
  have ht : ι t = t' := by
    have := hι (C X)
    simpa [ev] using this
  have hy : ι y = y' := by
    have := hι X
    simpa [ev] using this
  have hc : ∀ x : K, ι (algebraMap K L x) = algebraMap k L' (algebraMap K k x) := fun x => by
    have := hι (C (C x))
    simpa [ev] using this
  refine ⟨ι, ht, hy, hc, fun J _ e f he hs j => indep h h' ι hι e f he hs j, fun hK z hz => ?_⟩
  have : CharZero K := hK
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨hD0, g, hg⟩ := diff_mul h' hz
  have hder : ev t' y' (derivative (bc K k Φ)) = ι (ev t y (derivative Φ)) := by
    rw [hι, derivative_map]
  rw [hder] at hD0 hg
  have hne : ev t y (derivative Φ) ≠ 0 := fun e => hD0 (by rw [e, map_zero])
  apply span_form ι hc
  have hgS : ev t' y' g ∈ Algebra.adjoin k (Set.range ι) :=
    ev_mem t' y' (Algebra.adjoin k (Set.range ι)).toSubring
      (fun c => (Algebra.adjoin k (Set.range ι)).algebraMap_mem c)
      (Algebra.subset_adjoin ⟨t, ht⟩) (Algebra.subset_adjoin ⟨y, hy⟩) g
  have hz' : z = ι (ev t y (derivative Φ))⁻¹ * ev t' y' g := by
    rw [← hg, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  have hzS : z ∈ Subalgebra.toSubmodule (Algebra.adjoin k (Set.range ι)) := by
    rw [hz']
    exact (Algebra.adjoin k (Set.range ι)).mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) hgS
  have hcl : ((Submonoid.closure (Set.range ι) : Submonoid L') : Set L') = Set.range ι := by
    have := Submonoid.closure_eq (MonoidHom.mrange ι)
    rw [MonoidHom.coe_mrange] at this
    rw [this, MonoidHom.coe_mrange]
  rwa [Algebra.adjoin_eq_span, hcl] at hzS

end MoretBaillyTheory
end
end
section
open Polynomial Filter Topology AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory
namespace EffectiveDivisorLocal
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem eff_zero [IsCurveOver k L] (E : Divisor k L) (h0 : ∀ v, 0 ≤ E v) (hd : E.degree = 0) : E = 0 := by
  rw [Divisor.degree_eq_sum] at hd
  have hnn : ∀ v ∈ E.support, 0 ≤ E v * (v.deg : ℤ) := fun v _ => mul_nonneg (h0 v) (by positivity)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hd
  ext v
  by_contra hv
  have hm : v ∈ E.support := Finsupp.mem_support_iff.2 hv
  have h1 : (1 : ℤ) ≤ v.deg := by exact_mod_cast one_le_deg v
  rcases mul_eq_zero.1 (hz v hm) with h | h
  · exact hv h
  · omega
end EffectiveDivisorLocal

section arc
variable {k L : Type} [NontriviallyNormedField k] [Field L] [Algebra k L] {t : L}

theorem EffectiveDivisorLocal.arcReducedDivisor_apply_eq_sum (A : Arc k t) (T : Finset k) (v : Place k L) :
    A.sm T v = ∑ τ ∈ T, if A.P τ = v then (1 : ℤ) else 0 := by
  unfold Arc.sm
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_congr rfl fun τ _ => Finsupp.single_apply

theorem EffectiveDivisorLocal.zero_le_arcReducedDivisor_apply (A : Arc k t) (T : Finset k) (v : Place k L) : 0 ≤ A.sm T v := by
  rw [EffectiveDivisorLocal.arcReducedDivisor_apply_eq_sum]
  exact Finset.sum_nonneg fun τ _ => by split_ifs <;> norm_num

theorem EffectiveDivisorLocal.arcReducedDivisor_eq_one_of_mem (A : Arc k t) (hinj : Set.InjOn A.P A.B) (T : Finset k) (hT : (T : Set k) ⊆ A.B)
    {τ : k} (hτ : τ ∈ T) : A.sm T (A.P τ) = 1 := by
  rw [EffectiveDivisorLocal.arcReducedDivisor_apply_eq_sum, Finset.sum_eq_single τ]
  · simp
  · intro b hb hne
    rw [if_neg]
    exact fun h => hne (hinj (hT hb) (hT hτ) h)
  · exact fun h => absurd hτ h

theorem EffectiveDivisorLocal.arc_sm_eq_zero_of_forall_ne (A : Arc k t) (T : Finset k) (v : Place k L) (hv : ∀ τ ∈ T, v ≠ A.P τ) :
    A.sm T v = 0 := by
  rw [EffectiveDivisorLocal.arcReducedDivisor_apply_eq_sum]
  exact Finset.sum_eq_zero fun τ hτ => if_neg fun h => hv τ hτ h.symm

theorem EffectiveDivisorLocal.arcDivisor_nsmul_eq (A : Arc k t) (G : k →₀ ℕ) (r : ℕ) : A.dv (r • G) = (r : ℤ) • A.dv G := by
  unfold Arc.dv
  rw [Finsupp.sum_smul_index' (fun τ => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun τ _ => ?_
  simp [Finsupp.smul_single]

theorem EffectiveDivisorLocal.core (A : Arc k t) [IsCurveOver k L] (hinj : Set.InjOn A.P A.B)
    (hdeg : ∀ T : Finset k, ↑T ⊆ A.B → (A.sm T).degree = T.card)
    (T T' : Finset k) (hT : (T : Set k) ⊆ A.B) (hT' : (T' : Set k) ⊆ A.B) (hc : T'.card = T.card)
    (D : Divisor k L) (hD : ∀ τ ∈ A.B, D (A.P τ) = 0) (f w : L) (hf : IsDiv f (A.sm T - D))
    (hw : w ≠ 0) (hwL : w ∈ LSpace D) (hz : ∀ τ ∈ T', 1 ≤ (A.P τ).ord w)
    (Q : Place k L) (hQ : 0 < Q.ord w) (hQD : 0 ≤ D Q) : ∃ τ ∈ T', Q = A.P τ := by
  obtain ⟨Df, hDf, hDf0⟩ := HasPrincipalDivisors.exists_divisor (K := k) f hf.1
  obtain ⟨Dw, hDw, hDw0⟩ := HasPrincipalDivisors.exists_divisor (K := k) w hw
  have e1 : Df = A.sm T - D := by
    ext v
    rw [hDf v, ← hf.2 v]
  have hdD : D.degree = T.card := by
    have := hDf0
    rw [e1, map_sub, hdeg T hT] at this
    omega
  have hge : ∀ v, -D v ≤ v.ord w := (mem_lSpace_iff_ord.1 hwL).resolve_left hw
  set E : Divisor k L := Dw + D - A.sm T' with hE
  have hEv : ∀ v, E v = v.ord w + D v - A.sm T' v := fun v => by
    simp [hE, hDw v]
  have hE0 : ∀ v, 0 ≤ E v := by
    intro v
    rw [hEv]
    by_cases hv : ∃ τ ∈ T', v = A.P τ
    · obtain ⟨τ, hτ, rfl⟩ := hv
      rw [EffectiveDivisorLocal.arcReducedDivisor_eq_one_of_mem A hinj T' hT' hτ, hD τ (hT' hτ)]
      have := hz τ hτ
      omega
    · push_neg at hv
      rw [EffectiveDivisorLocal.arc_sm_eq_zero_of_forall_ne A T' v hv]
      have := hge v
      omega
  have hEd : E.degree = 0 := by
    rw [hE, map_sub, map_add, hDw0, hdD, hdeg T' hT', hc]
    simp
  have hEz := EffectiveDivisorLocal.eff_zero E hE0 hEd
  by_contra hne
  push_neg at hne
  have h1 := hEv Q
  rw [hEz, EffectiveDivisorLocal.arc_sm_eq_zero_of_forall_ne A T' Q hne] at h1
  simp at h1
  omega
end arc

theorem localMoretBaillyStable_of_parts (cv : MoretBaillyTheory.T.LimitCalculus) (riemannTheta₂ : MoretBaillyTheory.T.RiemannTheoremSections) (zer : MoretBaillyTheory.T.ArcZerosUnderPerturbation) (auxiliary_statement_holds₄ : MoretBaillyTheory.T.ArcAuxiliaryStatement) (stc : MoretBaillyTheory.T.MultiplePointsSeparate) : MoretBaillyTheory.T.LocalMoretBaillyStable := by
  intro k L _ _ _ _ _ t A hF
  obtain ⟨hinj, -, htB, hdeg, -⟩ := (zer k L Unit t A).1
  obtain ⟨⟨D₀, polarization_condition, hpos, hL⟩, hrr, -⟩ := riemannTheta₂ k L t hF
  obtain ⟨τ₀, hτ₀⟩ := A.ne
  obtain ⟨g, c, rr⟩ := hrr ⟨A.P τ₀, A.deg τ₀ hτ₀⟩
  haveI : IsCurveOver k L := rr.cur
  have hD0 : ∀ v, 0 ≤ D₀ v := fun v => by rw [polarization_condition v]; exact le_max_left _ _
  have hDB : ∀ τ ∈ A.B, D₀ (A.P τ) = 0 := fun τ hτ => by
    have := FermatLemmas.Dup.AlgebraicCurve.Place.ord_nonneg_of_mem (A.P τ) (htB τ hτ)
    rw [polarization_condition]
    omega
  obtain ⟨m₀, f₀, G, hm₀, hGs, hGc, hdiv⟩ := auxiliary_statement_holds₄ k L t A g c hF rr D₀ (fun v => hD0 v) hpos hDB (c + 1)
  refine ⟨m₀, hm₀, ?_⟩
  rintro m hm ⟨r, rfl⟩
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hm
  set m := m₀ * r with hmdef
  have hsup : (r • G).support = G.support := by
    ext τ
    simp [hr]
  have hdiv' : IsDiv (f₀ ^ r) (A.dv (r • G) - ((m : ℕ) : ℤ) • D₀) := by
    refine ⟨pow_ne_zero _ hdiv.1, fun v => ?_⟩
    have h1 : v.ord (f₀ ^ r) = r * v.ord f₀ := by
      rw [← zpow_natCast, v.ord_zpow]
    rw [h1, ← hdiv.2 v, EffectiveDivisorLocal.arcDivisor_nsmul_eq]
    simp [hmdef]
    ring
  obtain ⟨f, T, hTB, hTne, hfd⟩ := stc k L t A g c rr (((m : ℕ) : ℤ) • D₀)
    (fun τ hτ => by simp [hDB τ hτ]) (f₀ ^ r) (r • G) (by rwa [hsup]) (by rwa [hsup]) hdiv'
  have hDm : ∀ τ ∈ A.B, (((m : ℕ) : ℤ) • D₀) (A.P τ) = 0 := fun τ hτ => by simp [hDB τ hτ]
  have hfL : f ∈ LSpace (((m : ℕ) : ℤ) • D₀) := by
    refine mem_lSpace_iff_ord.2 (Or.inr fun v => ?_)
    rw [← hfd.2 v]
    have := EffectiveDivisorLocal.zero_le_arcReducedDivisor_apply A T v
    simp only [Finsupp.sub_apply]
    omega
  refine ⟨f, (hL m f).1 hfL, ?_⟩
  intro I 𝓕 u hu hcv
  obtain ⟨U, hU, hdisj⟩ := (T.finite_toSet).t2_separation
  have hall : ∀ τ ∈ T, ∀ᶠ i in 𝓕, u i ≠ 0 ∧ ∃ τ' ∈ U τ, τ' ∈ A.B ∧ 1 ≤ (A.P τ').ord (u i) := by
    intro τ hτ
    have hτB := hTB hτ
    have ho : (A.P τ).ord f = 0 + 1 := by
      rw [← hfd.2, Finsupp.sub_apply, EffectiveDivisorLocal.arcReducedDivisor_eq_one_of_mem A hinj T hTB hτ, hDm τ hτB]
      norm_num
    have h2 := ((zer k L I t A).2 𝓕 u f τ 0 hτB hcv hfd.1 (fun i => ?_)).2 ho (U τ)
      ((hU τ).2.mem_nhds (hU τ).1)
    · filter_upwards [h2] with i hi
      obtain ⟨h0, τ', h1, h3, h4⟩ := hi
      refine ⟨h0, τ', h1, h3, ?_⟩
      split_ifs at h4 <;> simpa using h4
    · rcases mem_lSpace_iff_ord.1 ((hL m (u i)).2 (hu i)) with h | h
      · exact Or.inl h
      · right
        have := h (A.P τ)
        rw [hDm τ hτB] at this
        simpa using this
  filter_upwards [(Filter.eventually_all_finset T).2 hall] with i hi
  have hi' : ∀ τ ∈ T, ∃ τ', τ' ∈ U τ ∧ τ' ∈ A.B ∧ 1 ≤ (A.P τ').ord (u i) := fun τ hτ => (hi τ hτ).2
  choose! φ hφU hφB hφo using hi'
  obtain ⟨τ₁, hτ₁⟩ := hTne
  have hφinj : Set.InjOn φ (T : Set k) := by
    intro a ha b hb hab
    by_contra hne
    exact Set.disjoint_left.1 (hdisj ha hb hne) (hφU a ha) (hab ▸ hφU b hb)
  have hwne := (hi τ₁ hτ₁).1
  refine ⟨hwne, ⟨φ τ₁, hφB τ₁ hτ₁, by have := hφo τ₁ hτ₁; omega⟩, fun Q hQ _ => ?_⟩
  obtain ⟨τ, hτ, hQτ⟩ := EffectiveDivisorLocal.core A hinj hdeg T (T.image φ) hTB
    (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact hφB a ha)
    (Finset.card_image_of_injOn hφinj) _ hDm f (u i) hfd hwne ((hL m (u i)).2 (hu i))
    (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact hφo a ha)
    Q hQ (by have := hD0 Q; simp; positivity)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hτ
  exact ⟨φ a, hφB a ha, hQτ⟩
end MoretBaillyTheory
end
end
section
open Filter Topology AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.MovingMultiplePoints
variable {k L : Type} [NontriviallyNormedField k] [ProperSpace k] [Field L] [Algebra k L] {t : L}

theorem sub_single_le (E : Divisor k L) (P : Place k L) : E - Finsupp.single P (1 : ℤ) ≤ E := fun Q => by
  simp only [Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

theorem approx (gr : T.GrassmannianCompactness) (zer : T.ArcZerosUnderPerturbation) (A : Arc k t) {g : ℤ} {c : ℕ} (rr : RR k L g c)
    (E : Divisor k L) (hE : Divisor.degree E = c + 1) (τ₀ : k) (h₀ : τ₀ ∈ A.B)
    (hEB : ∀ τ ∈ A.B, E (A.P τ) ≤ 0) (f : L)
    (hf : f ∈ LSpace (E - Finsupp.single (A.P τ₀) (1 : ℤ))) :
    ∃ (𝒰 : Ultrafilter k) (w : k → L), (𝒰 : Filter k) ≤ 𝓝[≠] τ₀ ∧ (∀ i, w i ∈ LSpace E) ∧
      (∀ i ∈ A.B, w i ∈ LSpace (E - Finsupp.single (A.P i) (1 : ℤ))) ∧ Cv k (𝒰 : Filter k) w f := by
  haveI := rr.cur
  set q : k → k := fun i => if i ∈ A.B then i else τ₀ with hq
  have hqB : ∀ i, q i ∈ A.B := fun i => by
    by_cases h : i ∈ A.B <;> simp [hq, h, h₀]
  set 𝒰 : Ultrafilter k := Ultrafilter.of (𝓝[≠] τ₀) with h𝒰
  have hle : (𝒰 : Filter k) ≤ 𝓝[≠] τ₀ := Ultrafilter.of_le _
  set X : k → Submodule k L := fun i => LSpace (E - Finsupp.single (A.P (q i)) (1 : ℤ)) with hX
  set Y := LSpace (E - Finsupp.single (A.P τ₀) (1 : ℤ)) with hY
  have hdegX : ∀ τ ∈ A.B, Divisor.degree (E - Finsupp.single (A.P τ) (1 : ℤ)) = c := fun τ hτ => by
    rw [map_sub, Divisor.degree_single, A.deg τ hτ, hE]
    simp
  have hellX : ∀ τ ∈ A.B, (ell (E - Finsupp.single (A.P τ) (1 : ℤ)) : ℤ) = c + 1 - g := fun τ hτ => by
    rw [rr.eq _ (hdegX τ hτ).ge, hdegX τ hτ]
  have hfr : ∀ i, finrank k (X i) = finrank k Y := fun i => by
    have h1 := hellX _ (hqB i)
    have h2 := hellX _ h₀
    have : ell (E - Finsupp.single (A.P (q i)) (1 : ℤ)) = ell (E - Finsupp.single (A.P τ₀) (1 : ℤ)) := by
      omega
    exact this
  have hXE : ∀ i, X i ≤ LSpace E := fun i => lSpace_mono (sub_single_le _ _)
  haveI : FiniteDimensional k (LSpace E) := rr.fin E
  haveI : FiniteDimensional k Y := rr.fin _
  obtain ⟨W, hWV, hWr, hAp⟩ := (gr k L k (LSpace E) X (rr.fin E) hXE).1 𝒰 _ hfr
  have hWY : W ≤ Y := by
    intro x hx
    by_cases x0 : x = 0
    · rw [x0]; exact Y.zero_mem
    obtain ⟨u, hu, hcv⟩ := hAp x hx
    have xE := hWV hx
    have hμ := (mem_riemannRochSpace_iff.1 xE (A.P τ₀)).resolve_left x0
    have hne : (A.P τ₀).ord x ≠ -E (A.P τ₀) := by
      intro heq
      obtain ⟨U, hU, hev⟩ := ((zer k L k t A).2 (𝒰 : Filter k) u x τ₀ (-E (A.P τ₀)) h₀ hcv x0
        (fun i => by
          have := mem_riemannRochSpace_iff.1 (hXE i (hu i)) (A.P τ₀)
          exact this)).1 heq
      have e1 : ∀ᶠ i in (𝒰 : Filter k), i ∈ U := hle (mem_nhdsWithin_of_mem_nhds hU)
      have e2 : ∀ᶠ i in (𝒰 : Filter k), i ∈ A.B :=
        hle (mem_nhdsWithin_of_mem_nhds (A.op.mem_nhds h₀))
      have e3 : ∀ᶠ i in (𝒰 : Filter k), i ≠ τ₀ := hle self_mem_nhdsWithin
      obtain ⟨i, ⟨hi0, -, hi1⟩, hiU, hiB, hine⟩ := (hev.and (e1.and (e2.and e3))).exists
      have hqi : q i = i := by simp [hq, hiB]
      have h1 := hu i
      simp only [hX, hqi] at h1
      have h2 := (mem_riemannRochSpace_iff.1 h1 (A.P i)).resolve_left hi0
      have h3 := hi1 i hiU hine
      have h4 := hEB i hiB
      simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at h2
      omega
    refine mem_riemannRochSpace_iff.2 fun Q => Or.inr ?_
    have hQ := (mem_riemannRochSpace_iff.1 xE Q).resolve_left x0
    simp only [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · omega
  have hWeq : W = Y := Submodule.eq_of_le_of_finrank_eq hWY hWr
  obtain ⟨w, hw, hcv⟩ := hAp f (hWeq ▸ hf)
  refine ⟨𝒰, w, hle, fun i => hXE i (hw i), fun i hi => ?_, hcv⟩
  have h1 := hw i
  simpa only [hX, hq, hi, if_true] using h1
end MoretBaillyTheory.MovingMultiplePoints
end
end
section
open Filter Topology AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.MovingMultiplePoints
variable {k L : Type} [NontriviallyNormedField k] [ProperSpace k] [Field L] [Algebra k L] {t : L}

theorem step (cv : T.LimitCalculus) (gr : T.GrassmannianCompactness) (zer : T.ArcZerosUnderPerturbation) (A : Arc k t) {g : ℤ} {c : ℕ} (rr : RR k L g c)
    (D₁ : Divisor k L) (hD : ∀ τ ∈ A.B, D₁ (A.P τ) = 0) (f : L) (G : k →₀ ℕ)
    (hGB : ↑G.support ⊆ A.B) (hc : c + 1 ≤ G.support.card) (hf : IsDiv f (A.dv G - D₁))
    (τ₀ : k) (h₂ : 2 ≤ G τ₀) :
    ∃ (G' : k →₀ ℕ) (f' : L), ↑G'.support ⊆ A.B ∧ G.support.card < G'.support.card ∧
      IsDiv f' (A.dv G' - D₁) := by
  have := rr.cur
  obtain ⟨-, -, -, hsm, hval⟩ := (zer k L k t A).1
  have hZ := (zer k L k t A).2
  have hτ : τ₀ ∈ G.support := Finsupp.mem_support_iff.2 (by omega)
  have h₀ : τ₀ ∈ A.B := hGB hτ
  have hdeg : Divisor.degree (A.dv G) = Divisor.degree D₁ := by
    have := deg_of_isDiv _ f hf
    rw [map_sub] at this
    omega
  obtain ⟨R₀, hR₀, hR₀c⟩ := Finset.exists_subset_card_eq (s := G.support.erase τ₀) (n := c)
    (by rw [Finset.card_erase_of_mem hτ]; omega)
  have hτR₀ : τ₀ ∉ R₀ := fun h => Finset.notMem_erase τ₀ G.support (hR₀ h)
  set R := insert τ₀ R₀ with hRdef
  have hR : R ⊆ G.support := Finset.insert_subset hτ (hR₀.trans (Finset.erase_subset _ _))
  have hRc : R.card = c + 1 := by rw [hRdef, Finset.card_insert_of_notMem hτR₀, hR₀c]
  have hRB : (↑R : Set k) ⊆ A.B := fun τ h => hGB (Finset.mem_coe.2 (hR h))
  set G₂ := G - ind R with hG₂
  have hsplit : G = G₂ + ind R := (tsub_add_cancel_of_le (ind_le G R hR)).symm
  have hG₂a : ∀ τ, G₂ τ = G τ - (if τ ∈ R then 1 else 0) := fun τ => by
    rw [hG₂, Finsupp.tsub_apply, ind_apply]
  have hG₂B : ↑G₂.support ⊆ A.B := fun τ hτ' => by
    refine hGB (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 fun h => ?_))
    have := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hτ')
    rw [hG₂a, h] at this
    simp at this
  have hdvG : A.dv G = A.dv G₂ + A.sm R := by
    conv_lhs => rw [hsplit]
    rw [arcDivisor_add_eq, arcDivisor_indicator_eq]
  set E := D₁ - A.dv G₂ with hEdef
  have hE : Divisor.degree E = c + 1 := by
    have h1 := hsm R hRB
    rw [hdvG, map_add, h1, hRc] at hdeg
    rw [hEdef, map_sub, ← hdeg]
    push_cast
    ring
  have hEP : ∀ τ ∈ A.B, E (A.P τ) = -(G₂ τ : ℤ) := fun τ h => by
    rw [hEdef, Finsupp.sub_apply, hD τ h, hval G₂ hG₂B τ h]
    simp
  have hsmR : A.sm R = Finsupp.single (A.P τ₀) (1 : ℤ) + A.sm R₀ := by
    simp [Arc.sm, hRdef, Finset.sum_insert hτR₀]
  have hfY : f ∈ LSpace (E - Finsupp.single (A.P τ₀) (1 : ℤ)) := by
    refine mem_riemannRochSpace_iff.2 fun Q => Or.inr ?_
    have h1 := hf.2 Q
    have h2 := arcReducedDivisor_apply_nonneg A R₀ Q
    rw [hdvG, hsmR] at h1
    simp only [hEdef, Finsupp.sub_apply, Finsupp.add_apply] at h1 ⊢
    omega
  obtain ⟨𝒰, w, hle, hwE, hwi, hcv⟩ := approx gr zer A rr E hE τ₀ h₀
    (fun τ h => by rw [hEP τ h]; omega) f hfY
  obtain ⟨U, hU, hdis⟩ := Set.Finite.t2_separation (Finset.finite_toSet G.support)
  have hne : ∀ᶠ i in (𝒰 : Filter k), w i ≠ 0 := (cv k L k 𝒰).2.2.2.2.2.1 w f hcv hf.1
  have hμ : ∀ ρ ∈ R₀, ∀ᶠ i in (𝒰 : Filter k), ∃ τ ∈ U ρ, τ ∈ A.B ∧
      (if τ = ρ then (G₂ ρ : ℤ) + 1 else 1) ≤ (A.P τ).ord (w i) := fun ρ hρ => by
    have hρR : ρ ∈ R := Finset.mem_insert_of_mem hρ
    have hρB : ρ ∈ A.B := hRB hρR
    have hs : (A.P ρ).ord f = (G₂ ρ : ℤ) + 1 := by
      have h1 := hf.2 (A.P ρ)
      rw [Finsupp.sub_apply, hval G hGB ρ hρB, hD ρ hρB] at h1
      have h2 := Finsupp.mem_support_iff.1 (hR hρR)
      have h3 := hG₂a ρ
      simp only [hρR, if_true] at h3
      omega
    have hb : ∀ i, w i = 0 ∨ (G₂ ρ : ℤ) ≤ (A.P ρ).ord (w i) := fun i => by
      have := mem_riemannRochSpace_iff.1 (hwE i) (A.P ρ)
      rwa [hEP ρ hρB, neg_neg] at this
    exact (((hZ (𝒰 : Filter k) w f ρ (G₂ ρ) hρB hcv hf.1 hb).2 hs) (U ρ)
      ((hU ρ).2.mem_nhds (hU ρ).1)).mono fun i h => h.2
  have hall := (Filter.eventually_all_finset R₀).2 hμ
  have e1 : ∀ᶠ i in (𝒰 : Filter k), i ∈ U τ₀ :=
    hle (mem_nhdsWithin_of_mem_nhds ((hU τ₀).2.mem_nhds (hU τ₀).1))
  have e2 : ∀ᶠ i in (𝒰 : Filter k), i ∈ A.B :=
    hle (mem_nhdsWithin_of_mem_nhds (A.op.mem_nhds h₀))
  have e3 : ∀ᶠ i in (𝒰 : Filter k), i ≠ τ₀ := hle self_mem_nhdsWithin
  obtain ⟨i, hi, hi0, hiU, hiB, hine⟩ := (hall.and (hne.and (e1.and (e2.and e3)))).exists
  choose! θ hθU hθB hθo using hi
  set φ : k → k := fun ρ => if ρ = τ₀ then i else θ ρ with hφdef
  have hφτ : φ τ₀ = i := by simp [hφdef]
  have hφR : ∀ ρ ∈ R₀, φ ρ = θ ρ := fun ρ hρ => by
    have : ρ ≠ τ₀ := fun h => hτR₀ (h ▸ hρ)
    simp [hφdef, this]
  have hφU : ∀ ρ ∈ R, φ ρ ∈ U ρ := fun ρ hρ => by
    rcases Finset.mem_insert.1 hρ with rfl | h
    · rw [hφτ]; exact hiU
    · rw [hφR ρ h]; exact hθU ρ h
  have hφB : ∀ ρ ∈ R, φ ρ ∈ A.B := fun ρ hρ => by
    rcases Finset.mem_insert.1 hρ with rfl | h
    · rw [hφτ]; exact hiB
    · rw [hφR ρ h]; exact hθB ρ h
  have hsep : ∀ a ∈ G.support, ∀ b ∈ G.support, ∀ x, x ∈ U a → x ∈ U b → a = b := by
    intro a ha b hb x hxa hxb
    by_contra hab
    exact Set.disjoint_left.1 (hdis (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) hab) hxa hxb
  have hinj : Set.InjOn φ R := fun a ha b hb hab =>
    hsep a (hR ha) b (hR hb) (φ a) (hφU a ha) (hab ▸ hφU b hb)
  have hφ : ∀ ρ ∈ R, φ ρ = ρ ∨ φ ρ ∉ G.support := fun ρ hρ => by
    by_cases h : φ ρ ∈ G.support
    · exact Or.inl (hsep _ h ρ (hR hρ) _ (hU _).1 (hφU ρ hρ))
    · exact Or.inr h
  have hord : ∀ ρ ∈ R, (((G - ind R) (φ ρ) + 1 : ℕ) : ℤ) ≤ (A.P (φ ρ)).ord (w i) := fun ρ hρ => by
    rw [← hG₂]
    rcases Finset.mem_insert.1 hρ with rfl | h
    · rw [hφτ]
      have h1 := (mem_riemannRochSpace_iff.1 (hwi i hiB) (A.P i)).resolve_left hi0
      simp only [Finsupp.sub_apply, Finsupp.single_eq_same, hEP i hiB] at h1
      push_cast
      omega
    · rw [hφR ρ h]
      have h1 := hθo ρ h
      by_cases h2 : θ ρ = ρ
      · rw [h2] at h1 ⊢
        simp only [if_true] at h1
        push_cast
        exact h1
      · simp only [h2, if_false] at h1
        have h3 : θ ρ ∉ G.support := by
          rcases hφ ρ hρ with h4 | h4
          · rw [hφR ρ h] at h4; exact absurd h4 h2
          · rwa [hφR ρ h] at h4
        have h4 : G (θ ρ) = 0 := Finsupp.notMem_support_iff.1 h3
        have h5 := hG₂a (θ ρ)
        rw [h4] at h5
        have h6 : G₂ (θ ρ) = 0 := by simpa using h5
        rw [h6]
        simpa using h1
  obtain ⟨G', h1, h2, h3⟩ := core A D₁ hsm hval hD G hGB hdeg R hR φ hinj hφB hφ (w i) hi0 (hwE i)
    hord τ₀ (Finset.mem_insert_self _ _) h₂ (by rw [hφτ]; exact hine)
  exact ⟨G', w i, h1, h2, h3⟩
end MoretBaillyTheory.MovingMultiplePoints
end
end
section
open Filter Topology AlgebraicCurve Module
open scoped Classical
noncomputable section
namespace MoretBaillyTheory

theorem conclusion_of_three_conditions (cv : T.LimitCalculus) (gr : T.GrassmannianCompactness) (zer : T.ArcZerosUnderPerturbation) : T.MultiplePointsSeparate := by
  intro k L _ _ _ _ _ t A g c rr D₁ hD f G hGB hc hf
  have := rr.cur
  have hcardN : ∀ (G : k →₀ ℕ) (f : L), ↑G.support ⊆ A.B → IsDiv f (A.dv G - D₁) →
      (G.support.card : ℤ) ≤ Divisor.degree D₁ := fun G f hB h => by
    have h1 := MovingMultiplePoints.deg_of_isDiv _ f h
    rw [map_sub, MovingMultiplePoints.degree_arcDivisor A G hB] at h1
    have h2 := MovingMultiplePoints.card_le_sum G
    omega
  have key : ∀ (n : ℕ) (G : k →₀ ℕ) (f : L), ↑G.support ⊆ A.B → c + 1 ≤ G.support.card →
      IsDiv f (A.dv G - D₁) → Divisor.degree D₁ - G.support.card < (n : ℤ) →
      ∃ (f' : L) (T : Finset k), ↑T ⊆ A.B ∧ T.Nonempty ∧ IsDiv f' (A.sm T - D₁) := by
    intro n
    induction n with
    | zero =>
      intro G f hB _ h hn
      have := hcardN G f hB h
      push_cast at hn
      omega
    | succ n ih =>
      intro G f hB hc h hn
      by_cases h2 : ∃ τ₀, 2 ≤ G τ₀
      · obtain ⟨τ₀, hτ₀⟩ := h2
        obtain ⟨G', f', h3, h4, h5⟩ := MovingMultiplePoints.step cv gr zer A rr D₁ hD f G hB hc h τ₀ hτ₀
        refine ih G' f' h3 (by omega) h5 ?_
        push_cast at hn
        omega
      · have hG : MovingMultiplePoints.ind G.support = G := by
          refine Finsupp.ext fun τ => ?_
          rw [MovingMultiplePoints.ind_apply]
          have h3 : G τ < 2 := not_le.1 fun h => h2 ⟨τ, h⟩
          split_ifs with h4
          · have := Finsupp.mem_support_iff.1 h4
            omega
          · exact (Finsupp.notMem_support_iff.1 h4).symm
        refine ⟨f, G.support, hB, Finset.card_pos.1 (by omega), ?_⟩
        rw [← MovingMultiplePoints.arcDivisor_indicator_eq, hG]
        exact h
  exact key (Divisor.degree D₁ - G.support.card + 1).toNat G f hGB hc hf (by omega)

end MoretBaillyTheory
end
end
section
namespace MoretBaillyTheory
theorem mb : MoretBaillyPop :=
  moretBailly_of cv mod arc (localMoretBaillyStable_of_parts cv riemannTheta₂ (zer cv) (auxiliary_statement_holds₄ cv gr riemannTheta₂ (zer cv) (clo cv gr)) (conclusion_of_three_conditions cv gr (zer cv))) baseChangeInput gp
end MoretBaillyTheory
end
