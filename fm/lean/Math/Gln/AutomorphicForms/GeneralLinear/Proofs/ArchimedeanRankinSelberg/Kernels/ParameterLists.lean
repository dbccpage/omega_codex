import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.WeakIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterLists
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem eq_ofFn_getD {r : ℕ} (X : List CharacterEntry) (hX : X.length = r) : X = List.ofFn fun i : Fin r => X.getD i.val 0 := by
  apply List.ext_getElem
  · simp [hX]
  · intro i h1 h2
    simp [List.getElem?_eq_getElem h1]

theorem zsI (β : List CharacterEntry) {ι : Type} (I : List ι) (ξ : ι → CharacterEntry) (v : ι → ℂ) (z : ℂ) :
    zs (I.flatMap fun i => β.map (· + ξ i)) (I.flatMap fun i => β.map fun _ => v i) z = I.flatMap fun i => β.map (· + ((ξ i).1, (ξ i).2 + z * v i)) := by
  induction I with
  | nil => simp [zs]
  | cons i I ih =>
    simp only [List.flatMap_cons]
    unfold zs at ih ⊢
    rw [List.zipWith_append (by simp), ih]
    congr 1
    rw [List.zipWith_map, List.zipWith_self]
    apply List.map_congr_left
    intro b _
    ext <;> simp [add_assoc]

theorem coe_tensorList_eq_tensor (β X : List CharacterEntry) : ((tl β X : List CharacterEntry) : Multiset CharacterEntry) = entrySums β X := by
  induction X with
  | nil => simp [tl, entrySums]
  | cons x X ih =>
    have h1 : tl β (x :: X) = β.map (· + x) ++ tl β X := by simp [tl]
    have h2 : entrySums (β : Multiset CharacterEntry) ((x :: X : List CharacterEntry) : Multiset CharacterEntry) = (β : Multiset CharacterEntry).map (· + x) + entrySums β X := by
      simp only [entrySums, ← Multiset.cons_coe, Multiset.product_cons, Multiset.map_add, Multiset.map_map]
      rfl
    rw [h1, h2, ← ih]; simp

theorem ofFn_reverseIndex_eq_reverse {r : ℕ} (X : List CharacterEntry) (hX : X.length = r) : List.ofFn (xr r X) = X.reverse := by
  apply List.ext_getElem
  · simp [hX]
  · intro i h1 h2
    have hi : i < r := by simpa using h1
    have h3 : r - 1 - i < X.length := by omega
    simp only [List.getElem_ofFn, xr, List.getElem_reverse, List.getD_eq_getElem _ _ h3]
    congr 1; omega

theorem character_neg_one_eq_of_fst {𝕜 : Type} [RCLike 𝕜] (x : CharacterEntry) (w : ℂ) : ch (x.1, w) (-1 : 𝕜ˣ) = ch x (-1 : 𝕜ˣ) := by
  simp [ArchimedeanWhittaker.ch, md]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → TensorListIdentities := by
  intro hch 𝕜 _ n r β X v z hX
  obtain ⟨-, -, -, hc4, -⟩ := hch 𝕜
  have hXo := eq_ofFn_getD X hX
  have htl : tl β X = (List.finRange r).flatMap fun i => β.map (· + X.getD i.val 0) := by
    conv_lhs => rw [hXo]
    simp [tl, List.ofFn_eq_map, List.flatMap_map]
  refine ⟨?_, ?_, coe_tensorList_eq_tensor β X, ?_, ?_, ?_⟩
  · rw [htl]
    unfold cT
    rw [zsI]
    simp [tl, auxiliaryItem₄, List.ofFn_eq_map, List.flatMap_map]
  · rw [htl]; simp [cT, List.length_flatMap]
  · rw [ofFn_reverseIndex_eq_reverse X hX]
    exact (List.reverse_perm X).flatMap_right _
  · unfold characterSignPow
    congr 2
    conv_rhs => rw [hXo]
    simp only [auxiliaryItem₄, List.map_ofFn, Function.comp_def, character_neg_one_eq_of_fst]
  · have hp : ∀ (x : CharacterEntry) (m : ℕ), ch x ((-1 : 𝕜ˣ) ^ m) = ch x (-1 : 𝕜ˣ) ^ m := by
      intro x m
      induction m with
      | zero => simpa using (hc4 x).2.1
      | succ m ih => rw [pow_succ, pow_succ, ((hc4 x).2.2 _ _).1, ih]
    unfold characterSignPow ArchimedeanWhittakerIntegrals.eps
    simp only [hp]
    rw [Finset.prod_pow, ← List.prod_ofFn]
    congr 1
    have : (List.ofFn fun a : Fin r => ch (xr r X a) (-1 : 𝕜ˣ)) = (List.ofFn (xr r X)).map fun x => ch x (-1 : 𝕜ˣ) := by
      rw [List.map_ofFn]; rfl
    rw [this, ofFn_reverseIndex_eq_reverse X hX]
    exact ((List.reverse_perm X).map _).prod_eq

end GeneralLinearForms.Proofs₂.ParameterLists
