import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleClassRepresentatives.CongruenceSubgroup
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K] (w₀ : FinitePlaceType K)

lemma princ_apply (k : Kˣ) (w : FinitePlaceType K) : (princ K k).val w = algebraMap K (w.adicCompletion K) k := rfl

lemma torsion_bound : ∃ γ : WithZero (Multiplicative ℤ), (∃ m : K, m ≠ 0 ∧ γ = w₀.valuation K m) ∧
    γ < 1 ∧ ∀ v : (𝓞 K)ˣ, v ∈ Units.torsion K → w₀.valuation K ((v : K) - 1) ≤ γ → v = 1 := by
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w₀.ne_bot
  let f : Units.torsion K → 𝓞 K := fun v => if v.1 = 1 then 1 else (v.1 : 𝓞 K) - 1
  have hf : ∀ v, f v ≠ 0 := fun v => by
    by_cases h : v.1 = 1
    · simp only [f, h, if_true]; exact one_ne_zero
    · simp only [f, h, if_false, ne_eq, sub_eq_zero]
      exact fun e => h (Units.ext e)
  haveI : Fintype (Units.torsion K) := Fintype.ofFinite _
  have hmem : π * ∏ v, f v ≠ 0 := mul_ne_zero hπ0 (Finset.prod_ne_zero_iff.2 fun v _ => hf v)
  have hπv : w₀.valuation K (algebraMap (𝓞 K) K π) < 1 := (w₀.valuation_lt_one_iff_mem π).2 hπ
  refine ⟨_, ⟨algebraMap (𝓞 K) K (π * ∏ v, f v), (map_ne_zero_iff _ RingOfIntegers.coe_injective).2 hmem, rfl⟩, ?_, ?_⟩
  · rw [map_mul, map_mul]
    exact mul_lt_one_of_lt_of_le hπv (w₀.valuation_le_one _)
  · intro v hv hle
    by_contra h1
    have h2 : π * f ⟨v, hv⟩ ∣ π * ∏ v, f v := mul_dvd_mul_left π (Finset.dvd_prod_of_mem f (Finset.mem_univ _))
    have h3 : w₀.valuation K ((v : K) - 1) ≤ w₀.valuation K (algebraMap (𝓞 K) K π * ((v : K) - 1)) := by
      refine hle.trans ((ArtinSoluble.Z.K.Ad.v_dvd (w := w₀) h2).trans (le_of_eq ?_))
      simp [f, h1]
    have hne : w₀.valuation K ((v : K) - 1) ≠ 0 := by
      rw [Valuation.ne_zero_iff, sub_ne_zero]
      exact fun e => h1 (Units.ext (RingOfIntegers.ext e))
    rw [map_mul] at h3
    exact absurd h3 (not_le.2 (mul_lt_of_lt_one_left (zero_lt_iff.2 hne) hπv))

lemma isCompact_scalar_image_unitIdeles : IsCompact ((sc : (FiniteAdeles₆ K)ˣ → ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) ''
    (ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.units K : Set (FiniteAdeles₆ K)ˣ)) :=
  (ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.isCompact_units K).image continuous_sc

variable {γ : WithZero (Multiplicative ℤ)}

lemma finite_quot {m : K} (hm : m ≠ 0) (hγ : γ = w₀.valuation K m) :
    Finite (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ ((ArtinGalois.Z.iK K 1).range ⊔ uA w₀ γ)) := by
  set H := (ArtinGalois.Z.iK K 1).range ⊔ uA w₀ γ
  have hH : IsOpen (H : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) := Subgroup.isOpen_mono le_sup_right (isOpen_congruenceSubgroup₃ w₀ hm hγ)
  have : DiscreteTopology (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ H) := QuotientGroup.discreteTopology hH
  obtain ⟨X, hX⟩ := ComplementsTheory.IdelicClassFields.B.idele_fin' (E := K)
  have hc : IsCompact ((fun p : (FiniteAdeles₆ K)ˣ × (FiniteAdeles₆ K)ˣ => ((sc (p.1 * p.2) : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ H)) ''
      ((ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.units K : Set (FiniteAdeles₆ K)ˣ) ×ˢ (X : Set (FiniteAdeles₆ K)ˣ))) :=
    ((ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.isCompact_units K).prod X.finite_toSet.isCompact).image
      (QuotientGroup.continuous_mk.comp (continuous_sc.comp continuous_mul))
  refine Set.finite_univ_iff.1 (hc.finite_of_discrete.subset fun q _ => ?_)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, hz, a, e⟩ := hX (Matrix.GeneralLinearGroup.det g)
    refine ⟨(Matrix.GeneralLinearGroup.det g * (FiniteAdeleRing.unitEmbedding (𝓞 K) K a * z)⁻¹, z),
      ⟨(mem_units _).2 fun w => e w, hz⟩, ?_⟩
    rw [QuotientGroup.eq]
    refine Subgroup.mem_sup_left ⟨ArtinAllFieldsProofs.Z.X.gl1 a, ?_⟩
    have hu : (princ K a) = FiniteAdeleRing.unitEmbedding (𝓞 K) K a := rfl
    rw [iK_gl1_eq_sc_princ, hu]
    conv_rhs => arg 2; rw [← sc_det g]
    rw [← map_inv, ← map_mul]
    congr 1
    simp [mul_comm, mul_left_comm]

lemma exists_rep {S : Set (FinitePlaceType K)} (hS : S.Finite) {m : K} (hm : m ≠ 0) (hγ : γ = w₀.valuation K m) (hγ1 : γ < 1)
    (g : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : ∃ a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, (∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) ∧
      (QuotientGroup.mk a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ ((ArtinGalois.Z.iK K 1).range ⊔ uA w₀ γ)) = QuotientGroup.mk g := by
  set y : (FiniteAdeles₆ K)ˣ := Matrix.GeneralLinearGroup.det g
  choose π hπ hπ0 using fun w : FinitePlaceType K => Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let B : ∀ w : FinitePlaceType K, Set (w.adicCompletion K) := fun w =>
    {x | Valued.v x ≤ w.valuation K (algebraMap (𝓞 K) K (π w))} ∩ {x | w = w₀ → Valued.v x ≤ γ}
  have hB : ∀ w, IsOpen (B w) := fun w => by
    refine (ArtinSoluble.Z.K.Ad.isClopen_v w (by simpa using hπ0 w)).2.inter ?_
    by_cases h : w = w₀
    · subst h; simpa [hγ] using (ArtinSoluble.Z.K.Ad.isClopen_v w hm).2
    · simp [h]
  have hO : IsOpen (⋂ w ∈ S, (fun z : FiniteAdeles₆ K => (z * y.val) w - 1) ⁻¹' B w) :=
    hS.isOpen_biInter fun w _ => (hB w).preimage
      (((RestrictedProduct.continuous_eval w).comp (continuous_mul_const y.val)).sub continuous_const)
  have hy : (y⁻¹).val ∈ ⋂ w ∈ S, (fun z : FiniteAdeles₆ K => (z * y.val) w - 1) ⁻¹' B w := by
    simp only [Set.mem_iInter, Set.mem_preimage, Units.inv_mul, B]
    intro w _
    have : (1 : FiniteAdeles₆ K) w - 1 = 0 := sub_self _
    rw [this]
    simp
  obtain ⟨k, hk⟩ := ArtinSoluble.Z.K.Ad.denseRange_algebraMap.exists_mem_open hO ⟨_, hy⟩
  simp only [Set.mem_iInter, Set.mem_preimage] at hk
  have hc : ∀ w ∈ S, cong w₀ γ w (algebraMap K (w.adicCompletion K) k * y.val w) := fun w hw => by
    have h := hk w hw
    refine ⟨?_, h.2⟩
    have hlt := lt_of_le_of_lt (show Valued.v (algebraMap K (w.adicCompletion K) k * y.val w - 1) ≤ _ from h.1)
      ((w.valuation_lt_one_iff_mem (π w)).2 (hπ w))
    have := Valued.v.map_one_add_of_lt hlt
    rwa [add_sub_cancel] at this
  by_cases hk0 : k = 0
  · rcases S.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨g, fun w h => h.elim, rfl⟩
    · have := (hc w hw).1
      simp [hk0] at this
  let kU : Kˣ := Units.mk0 k hk0
  have hyv : ∀ w, y.val w * (y⁻¹).val w = 1 := fun w => congrArg (fun x : FiniteAdeles₆ K => x w) y.mul_inv
  let t : ∀ w : FinitePlaceType K, w.adicCompletion K := fun w => if w ∈ S then ((princ K kU * y)⁻¹).val w else 1
  let t' : ∀ w : FinitePlaceType K, w.adicCompletion K := fun w => if w ∈ S then (princ K kU * y).val w else 1
  have hev : ∀ s : ∀ w : FinitePlaceType K, w.adicCompletion K, (∀ w, w ∉ S → s w = 1) →
      ∀ᶠ w in cofinite, s w ∈ w.adicCompletionIntegers K := fun s hs =>
    hS.eventually_cofinite_notMem.mono fun w hw => by rw [hs w hw]; exact one_mem _
  let u : (FiniteAdeles₆ K)ˣ := ⟨⟨t, hev t fun w h => if_neg h⟩, ⟨t', hev t' fun w h => if_neg h⟩,
    RestrictedProduct.ext _ _ fun w => by
      show t w * t' w = 1
      by_cases h : w ∈ S
      · simp only [t, t', h, if_true]; exact congrArg (fun x : FiniteAdeles₆ K => x w) (princ K kU * y).inv_mul
      · simp [t, t', h],
    RestrictedProduct.ext _ _ fun w => by
      show t' w * t w = 1
      by_cases h : w ∈ S
      · simp only [t, t', h, if_true]; exact congrArg (fun x : FiniteAdeles₆ K => x w) (princ K kU * y).mul_inv
      · simp [t, t', h]⟩
  have hu : sc u ∈ uA w₀ γ := by
    rw [mem_uA', det_sc]
    intro w
    show cong w₀ γ w (t w)
    by_cases h : w ∈ S
    · have hci := cong_inv w₀ (hc w h)
      have e : t w = (algebraMap K (w.adicCompletion K) k * y.val w)⁻¹ := by
        simp only [t, h, if_true]
        refine eq_inv_of_mul_eq_one_left ?_
        exact congrArg (fun x : FiniteAdeles₆ K => x w) (princ K kU * y).inv_mul
      rwa [e]
    · simp only [t, h, if_false]; exact cong_one w₀ w
  refine ⟨sc (princ K kU * y * u), fun w hw => ?_, ?_⟩
  · refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i; fin_cases j
    show (princ K kU * y).val w * t w = 1
    simp only [t, hw, if_true]
    exact congrArg (fun x : FiniteAdeles₆ K => x w) (princ K kU * y).mul_inv
  · rw [QuotientGroup.eq, show g = sc y from (sc_det g).symm, ← map_inv, ← map_mul]
    have e : (princ K kU * y * u)⁻¹ * y = (princ K kU)⁻¹ * u⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, mul_right_comm (princ K kU) y u, mul_right_comm (princ K kU * u) y,
        ← mul_inv, mul_inv_cancel, one_mul]
    rw [e, map_mul, map_inv, map_inv, ← iK_gl1_eq_sc_princ]
    exact mul_mem (Subgroup.mem_sup_left (inv_mem ⟨_, rfl⟩)) (Subgroup.mem_sup_right (inv_mem hu))

end ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃
