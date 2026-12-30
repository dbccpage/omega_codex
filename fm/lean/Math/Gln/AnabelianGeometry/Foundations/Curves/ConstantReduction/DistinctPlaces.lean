import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Degree

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def placeReductionInjectiveOnFinite : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ T : Finset (B.HPlace κ F), ∃ S : Finset κ,
  0 ∉ S ∧ ∀ (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L)
    (rp : B.HPlace κ F → B.HPlace k L), IsConstantReduction (k := k) (L := L) w u rd rp →
    (∀ a ∈ S, w.valuation a = 1) → Set.InjOn rp (T : Set (B.HPlace κ F))

theorem gen_of_placeReductionInjectiveOnFinite (hsep : placeReductionInjectiveOnFinite) : GenericConstantReduction := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp htop hex E
  obtain ⟨⟨g, hgL⟩, huL, hdL, -, -, hdegL, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨-, huF, hdF, -, hinfF, hdegF, -⟩ := PadicSections.V.CBaseT_base κ F hF
  have hFC : IsConstantCompositum k L κ F := ⟨hL, hF, hcomp, htop⟩
  have htop' : IntermediateField.adjoin κ (Set.range (algebraMap L F)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (⊤ : Subfield F) := trivial
    rw [← htop] at hz
    have hle : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) ≤
        (IntermediateField.adjoin κ (Set.range (algebraMap L F))).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
      · exact IntermediateField.algebraMap_mem _ c
    exact hle hz
  have hgF : B.IsGenus κ F (g : ℤ) := genusInvariantUnderConstantExtension_main k κ L F (fun c => (hcomp c).symm)
    (fun ι b hb => linearIndependent_constantExtension hFC ι b hb) htop' hL g hgL
  have := hinfF
  obtain ⟨x⟩ := (inferInstance : Nonempty (B.HPlace κ F))
  have hfin : ∀ D' : B.HDiv κ F, FiniteDimensional κ (B.LSp D') := fun D' => (hgF.1 D').1
  have hfinL : ∀ D' : B.HDiv k L, FiniteDimensional k (B.LSp D') := fun D' => (hgL.1 D').1
  set N : ℕ := (2 * (g : ℤ) - 1 - E.deg).toNat with hN
  have hN1 : 2 * (g : ℤ) - 1 - E.deg ≤ N := Int.self_le_toNat _
  set M : ℕ := N + (E.deg + N).toNat + 1 with hM
  have hM1 : E.deg + N ≤ ((E.deg + N).toNat : ℤ) := Int.self_le_toNat _
  have hM2 : (M : ℤ) = N + ((E.deg + N).toNat : ℤ) + 1 := by rw [hM]; push_cast; ring
  let D : ℕ → B.HDiv κ F := fun j => E + Finsupp.single x ((N : ℤ) - j)
  have hD : ∀ j, D (j + 1) = D j - Finsupp.single x 1 := fun j => by
    simp only [D]
    rw [add_sub_assoc, ← Finsupp.single_sub]
    congr 2
    push_cast; ring
  let fj : ℕ → F := fun j => if h : ∃ f ∈ B.LSp (D j), f ∉ B.LSp (D (j + 1)) then h.choose else 0
  let T : Finset (B.HPlace κ F) :=
    E.support ∪ {x} ∪ (Finset.range M).biUnion fun j => (dvF κ (fj j)).support
  obtain ⟨S, hS0, hS⟩ := hsep k L κ F hL hF htr hcomp htop hex T
  refine ⟨S, hS0, fun w u rd rp hRd hSu => ?_⟩
  have hinj := hS w u rd rp hRd hSu
  have hDT : ∀ j, ((D j).support : Set (B.HPlace κ F)) ⊆ (T : Set (B.HPlace κ F)) := fun j z hz => by
    rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
    · simp [T, h]
    · have := Finsupp.support_single_subset h
      simp at this
      simp [T, this]
  have hxT : x ∈ (T : Set (B.HPlace κ F)) := by simp [T]
  let a : ℕ → ℕ := fun j => Module.finrank κ (B.LSp (D j))
  let b : ℕ → ℕ := fun j => Module.finrank k (B.LSp (Finsupp.mapDomain rp (D j) : B.HDiv k L))
  have hDm : ∀ j, (Finsupp.mapDomain rp (D (j + 1)) : B.HDiv k L) =
      Finsupp.mapDomain rp (D j) - Finsupp.single (rp x) 1 := fun j => by
    rw [hD, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  have hsub : ∀ {ka K : Type} [Field ka] [Field K] [Algebra ka K] (X : B.HDiv ka K) (y : B.HPlace ka K),
      X - Finsupp.single y 1 ≤ X := fun X y => sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  have ha : ∀ j, a j ≤ a (j + 1) + 1 := fun j => by
    have := RiemannRochSpaceDimensionCount.step hgF hdegF huF x (D (j + 1))
    rw [hD, sub_add_cancel] at this
    show _ ≤ Module.finrank κ (B.LSp (D (j + 1))) + 1
    rw [hD]
    exact this
  have ha' : ∀ j, a (j + 1) ≤ a j := fun j => by
    have := hfin (D j)
    show Module.finrank κ _ ≤ Module.finrank κ _
    rw [hD]
    exact Submodule.finrank_mono (riemannRochSpace_mono₄ (hsub _ _))
  have hb : ∀ j, b (j + 1) ≤ b j := fun j => by
    have := hfinL (Finsupp.mapDomain rp (D j))
    show Module.finrank k _ ≤ Module.finrank k _
    rw [hDm]
    exact Submodule.finrank_mono (riemannRochSpace_mono₄ (hsub _ _))
  have htr : ∀ j < M, a (j + 1) < a j → b (j + 1) < b j := by
    intro j hj hlt
    have hex' : ∃ f ∈ B.LSp (D j), f ∉ B.LSp (D (j + 1)) := by
      by_contra hne
      push Not at hne
      have := hfin (D (j + 1))
      exact absurd (Submodule.finrank_mono (show B.LSp (D j) ≤ B.LSp (D (j + 1)) from hne))
        (not_le.2 hlt)
    have hfj : fj j = hex'.choose := dif_pos hex'
    obtain ⟨hf1, hf2⟩ := hex'.choose_spec
    rw [← hfj] at hf1 hf2
    rw [hD] at hf2
    have hfT : ((dvF κ (fj j)).support : Set (B.HPlace κ F)) ⊆ (T : Set (B.HPlace κ F)) :=
      fun z hz => by
        simp only [T, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
          Finset.mem_coe, Finset.mem_range]
        exact Or.inr ⟨j, hj, hz⟩
    obtain ⟨h, hh1, hh2⟩ :=
      constantReduction_sections hRd huF hdF huL hdL (D j) x (fj j) hf1 hf2 (T : Set _) (hDT j) hxT hfT hinj
    have := hfinL (Finsupp.mapDomain rp (D j))
    show Module.finrank k _ < Module.finrank k _
    rw [hDm]
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_of_ne (riemannRochSpace_mono₄ (hsub _ _)) (fun heq => hh2 (heq ▸ hh1))
  have hdegD : ∀ j : ℕ, (D j).deg = E.deg + N - j := fun j => by
    rw [deg_add_of_forall_deg_eq_one hdegF, deg_single_of_forall_deg_eq_one₂ hdegF]; ring
  have h0 : b 0 ≤ a 0 := by
    have h1 := riemannRoch_finrank_LSp_of_isGenus hF hgF (D 0) (by rw [hdegD]; push_cast; omega)
    have h2 := riemannRoch_finrank_LSp_of_isGenus hL hgL (Finsupp.mapDomain rp (D 0))
      (by rw [deg_mapDomain_of_forall_deg_eq_one hdegF hdegL, hdegD]; push_cast; omega)
    rw [deg_mapDomain_of_forall_deg_eq_one hdegF hdegL] at h2
    have : (b 0 : ℤ) = a 0 := by
      show (Module.finrank k _ : ℤ) = (Module.finrank κ _ : ℤ)
      rw [h1, h2]
    omega
  have hMz : a M = 0 := by
    show Module.finrank κ _ = 0
    rw [PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hF (D M) (by rw [hdegD]; omega)]
    exact finrank_bot κ F
  have hfinal := eq_of_drop_imp_drop_of_eq_zero a b N M (by omega) ha ha' hb htr h0 hMz
  have hDN : D N = E := by simp [D]
  simp only [a, b] at hfinal
  rw [hDN] at hfinal
  exact hfinal

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
