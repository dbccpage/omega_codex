import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Exponent
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Order

noncomputable section

namespace PadicSections
namespace G

open Classical

theorem constantsEmbedding_pow {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K}
    (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (z : D.Om) (hz : z ∈ HE.algebraicConstants p D) :
    ∀ j : ℕ, z ^ j ∈ HE.algebraicConstants p D ∧ e1 (z ^ j) = e1 z ^ j := by
  obtain ⟨n, hn, hzn⟩ := hz
  intro j
  induction j with
  | zero => exact ⟨⟨1, le_refl _, by rw [pow_zero, one_pow]⟩, by rw [pow_zero, pow_zero, he1.2.2.1]⟩
  | succ j ih =>
    refine ⟨⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, hzn]⟩, ?_⟩
    rw [pow_succ, (he1.2.2.2 _ ih.1 _ ⟨n, hn, hzn⟩).2, ih.2, pow_succ]

theorem exists_unit_constantsEmbedding_eq_rootOfUnity {p l : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K}
    (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (b : ℕ) (hp0 : (p : D.Om) = 0)
    (hQ : 2 ≤ HE.Qb l D b) (r : HE.RatFuncZModClosure p) (hr : r ^ (HE.Qb l D b - 1) = 1) :
    ∃ u : (HE.rootsField D.Om l b)ˣ, e1 ((u : HE.rootsField D.Om l b) : D.Om) = r := by
  have hfin := finite_rootsField_of_two_le_card D b hQ
  let _ := Fintype.ofFinite (HE.rootsField D.Om l b)
  have h0 : 0 < HE.Qb l D b - 1 := by omega
  set f : (HE.rootsField D.Om l b)ˣ → HE.RatFuncZModClosure p := fun u => e1 ((u : HE.rootsField D.Om l b) : D.Om)
  have hinj : Function.Injective f := by
    intro u v huv
    have := he1.1 (rootsField_mem_algebraicConstants D b hp0 hQ _) (rootsField_mem_algebraicConstants D b hp0 hQ _) huv
    exact Units.ext (Subtype.ext this)
  set T : Set (HE.RatFuncZModClosure p) := {r | r ^ (HE.Qb l D b - 1) = 1}
  have hT : T = ((Polynomial.nthRoots (HE.Qb l D b - 1) (1 : HE.RatFuncZModClosure p)).toFinset : Set (HE.RatFuncZModClosure p)) := by
    ext x; simp [T, Polynomial.mem_nthRoots h0]
  have hTfin : T.Finite := by rw [hT]; exact Finset.finite_toSet _
  have hTcard : T.ncard ≤ HE.Qb l D b - 1 := by
    rw [hT, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hST : Set.range f ⊆ T := by
    rintro _ ⟨u, rfl⟩
    have hu0 : (u : HE.rootsField D.Om l b) ≠ 0 := u.ne_zero
    have h1 := rootsField_pow_card_sub_one D b hQ _ hu0
    have h2 := (constantsEmbedding_pow e1 he1 _ (rootsField_mem_algebraicConstants D b hp0 hQ (u : HE.rootsField D.Om l b))
      (HE.Qb l D b - 1)).2
    show f u ^ (HE.Qb l D b - 1) = 1
    simp only [f]
    rw [← h2]
    have h3 : ((u : HE.rootsField D.Om l b) : D.Om) ^ (HE.Qb l D b - 1) = 1 := by
      have := congrArg (fun z : HE.rootsField D.Om l b => (z : D.Om)) h1
      simpa using this
    rw [h3, he1.2.2.1]
  have hScard : (Set.range f).ncard = HE.Qb l D b - 1 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_units, HE.Qb, Nat.card_eq_fintype_card]
  have heq : Set.range f = T := Set.eq_of_subset_of_ncard_le hST (by omega) hTfin
  have hrT : r ∈ T := hr
  rw [← heq] at hrT
  obtain ⟨u, hu⟩ := hrT
  exact ⟨u, hu⟩

theorem kummerValuesInConstantUnits_holds : KummerValuesInConstantUnits := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hRD io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hco hBne
    y hy e w hw
  have hQ := two_le_card_rootsField hKo b hb
  have hp0 := datum_natCast_char_eq_zero (ka := ka) D hRD
  have hye : y ^ e ∈ HE.LevelConstantsFixingSubgroup p l D e1 m' b := pow_mem hy e
  have hfixB : ∀ α, (bivariateTransport e1 Bp).eval ((y ^ e) α) = (y ^ e) ((bivariateTransport e1 Bp).eval α) := by
    intro α
    have hmap : (bivariateTransport e1 Bp).map ((y ^ e : HE.RatFuncZModGaloisGroup p) : HE.RatFuncZModClosure p →+* HE.RatFuncZModClosure p) = bivariateTransport e1 Bp := by
      ext n
      rw [Polynomial.coeff_map, coeff_bivariateTransport]
      exact level_group_fixes_polynomial_eval e1 m' b (y ^ e) hye _ (fun i => (hco n i).2)
    have h := Polynomial.eval₂_at_apply (p := bivariateTransport e1 Bp) ((y ^ e : HE.RatFuncZModGaloisGroup p) : HE.RatFuncZModClosure p →+* HE.RatFuncZModClosure p) α
    rw [← Polynomial.eval_map, hmap] at h
    exact h
  have key : ∀ α, (bivariateTransport e1 P₀).eval α = 0 → (y ^ e) α = α →
      ∃ u : (HE.rootsField D.Om l b)ˣ, e1 ((u : HE.rootsField D.Om l b) : D.Om) = (y ^ e) (w α) / w α := by
    intro α hα hfx
    apply exists_unit_constantsEmbedding_eq_rootOfUnity e1 he1 b hp0 hQ
    have hB := hw α hα
    have hwne : w α ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hB
      exact hBne α hα hB.symm
    rw [div_pow, ← map_pow, hB, ← hfixB, hfx]
    exact div_self (hBne α hα)
  refine ⟨fun α => if h : (bivariateTransport e1 P₀).eval α = 0 ∧ (y ^ e) α = α then Classical.choose (key α h.1 h.2)
    else 1, fun α hα hfx => ?_⟩
  show e1 ((((if h : (bivariateTransport e1 P₀).eval α = 0 ∧ (y ^ e) α = α then Classical.choose (key α h.1 h.2)
    else 1 : (HE.rootsField D.Om l b)ˣ) : HE.rootsField D.Om l b) : D.Om)) = _
  rw [dif_pos ⟨hα, hfx⟩]
  exact Classical.choose_spec (key α hα hfx)

end G
end PadicSections

end
