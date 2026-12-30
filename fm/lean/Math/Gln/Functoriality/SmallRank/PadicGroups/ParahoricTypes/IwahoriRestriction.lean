import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace TameTaylorWilesSystems.ParahoricCharacters
noncomputable section

theorem det_upper {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ)
    {n : Type} [Fintype n] [LinearOrder n] {x : Matrix n n F} (hx : ∀ i j, w (x i j) ≤ 1)
    (hl : ∀ i j, j < i → w (x i j) < 1) : w (x.det - ∏ i, x i i) < 1 := by
  let y : Matrix n n F := Matrix.of fun i j => if j < i then 0 else x i j
  have hy : y.det = ∏ i, x i i := by
    rw [Matrix.det_of_isUpperTriangular (fun i j h => by simp [y, show j < i from h])]
    exact Finset.prod_congr rfl fun i _ => by simp [y]
  rw [← hy]
  refine ParahoricHeckeTheory.det_congr hx (fun i j => ?_) fun i j => ?_
  · by_cases h : j < i <;> simp [y, h, hx]
  · by_cases h : j < i
    · simpa [y, h] using hl i j h
    · simp [y, h]

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem blockDet_eq_diag_entry (g : Gv v a) (i : Fin a) : blockDet v (fun i => i.val) i.val g = g.val i i := by
  unfold blockDet
  let u : Unique {k : Fin a // k.val = i.val} := ⟨⟨⟨i, rfl⟩⟩, fun x => Subtype.ext (Fin.ext x.2)⟩
  rw [Matrix.det_unique]
  rfl

theorem tame_prod {A : Type} [CommRing A] {χ : Fv v → A} (hχ : IsTameChar v χ) {ι : Type}
    (s : Finset ι) (f : ι → Fv v) (h : ∀ i ∈ s, Valued.v (f i) = 1) :
    Valued.v (∏ i ∈ s, f i) = 1 ∧ χ (∏ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hχ.1]
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, h1, h3, hχ.2.1 _ _ h3 h1, h2]
    simp

theorem blkIw : IwahoriBlockCharacter := by
  intro K _ _ v a b hb A _ χ hm hχ g hg
  rw [show IwahoriSubgroup₃ v a = _ from ParahoricHeckeTheory.par_eq _] at hg
  have hg' := ParahoricHeckeTheory.mem_Pb'.1 hg
  have hd : ∀ i, Valued.v (g.val i i) = 1 := fun i => by
    rw [← blockDet_eq_diag_entry]; exact ParahoricHeckeTheory.valued_blockDet_eq_one hg _
  have hgb : g ∈ ParahoricHeckeTheory.ParahoricUnitGroup Valued.v b := ParahoricHeckeTheory.Pb_le_Pb_of_lt_imp_lt (fun i j h => by
    by_contra e
    exact absurd (hm (Fin.le_def.2 (not_lt.1 e))) (not_le.2 h)) hg
  have key : ∀ j : Fin a, χ j (blockDet v b j g) =
      ∏ i with (⟨b i, hb i⟩ : Fin a) = j, χ ⟨b i, hb i⟩ (g.val i i) := fun j => by
    have hs : ∀ i, i ∈ Finset.univ.filter (fun i => b i = j.val) ↔ b i = j.val := by simp
    have e1 : ∏ i ∈ Finset.univ.filter (fun i => b i = j.val), g.val i i =
        ∏ i : {i // b i = j.val}, g.val i.1 i.1 := Finset.prod_subtype _ hs fun i => g.val i i
    have h1 := tame_prod (hχ j) (Finset.univ.filter fun i => b i = j.val) (fun i => g.val i i)
      fun i _ => hd i
    have h2 : Valued.v (blockDet v b j g - ∏ i ∈ Finset.univ.filter (fun i => b i = j.val), g.val i i) < 1 := by
      rw [e1]
      refine det_upper _ (fun i k => (hg'.1 _ _).1) fun i k h => hg'.2 _ _ ?_
      exact h
    rw [ParahoricHeckeTheory.tame_congr (hχ j) (ParahoricHeckeTheory.valued_blockDet_eq_one hgb _) h1.1 h2, h1.2]
    refine Finset.prod_congr (by ext i; simp [Fin.ext_iff]) fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  unfold chB
  simp only [key, blockDet_eq_diag_entry]
  exact Finset.prod_fiberwise _ _ _

end
end TameTaylorWilesSystems.ParahoricCharacters
