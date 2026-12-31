import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.PoleOrderFamily

noncomputable section

open Classical

namespace PadicSections.G.PoleOrderFamilySpans

open PadicSections.B PadicSections.G.DefinableFunctionsPart1 PadicSections.G.OnePlaceRiemannRochSpace PadicSections.G.ExactPoleOrder₂ PadicSections.G.LargePoleOrderExistence PadicSections.G.PoleOrderFamily

variable {k Fk : Type} [Field k] [Field Fk] [Algebra k Fk] {v : HPlace k Fk} {π : Fk}
variable {n : ℕ} {t : Fk} {mi : ℕ → ℕ} {b : ℕ → Fk}

theorem W_span (hK : IsAlgClosed k) (hF : IsFunField k Fk) (hπ : IsUnif v π) (hn : 0 < n)
    (ht : HasExactPoleOrder v π t n) (hb : ∀ i, HasExactPoleOrder v π (b i) (mi i)) (hmod : ∀ i, mi i % n = i % n)
    (hmin : ∀ i m, (∃ f, HasExactPoleOrder v π f m) → m % n = i % n → mi i ≤ m) (hb0 : b 0 = 1) :
    ∀ (N : ℕ) (f : Fk), f ∈ LSp ((N : ℤ) • Finsupp.single v (1 : ℤ) : HDiv k Fk) →
      f ∈ Submodule.span k (PoleOrderFamily₂ n t b '' {j | odf n mi j ≤ N}) := by
  have := hK
  obtain ⟨-, hu, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k Fk hF
  intro N
  induction N with
  | zero =>
    intro f hf
    have hle : ∀ W : HPlace k Fk, W.1.valuation f ≤ 1 := by
      intro W
      obtain ⟨t', ht'⟩ := hu W
      by_cases hW : W = v
      · subst hW
        have := ((mem_L_iff _ _ _).1 hf).2 t' ht'
        simpa using this
      · exact ((mem_L_iff _ _ _).1 hf).1 W t' ht' hW
    obtain ⟨c, rfl⟩ := const_of_noPole hK hF hle
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨0, ?_, W_zero hb0⟩)
    show odf n mi 0 ≤ 0
    simp [odf, mi_zero_eq_zero hmin]
  | succ N ih =>
    intro f hf
    have hmono : Submodule.span k (PoleOrderFamily₂ n t b '' {j | odf n mi j ≤ N}) ≤
        Submodule.span k (PoleOrderFamily₂ n t b '' {j | odf n mi j ≤ N + 1}) :=
      Submodule.span_mono (Set.image_mono fun j (hj : odf n mi j ≤ N) =>
        (show odf n mi j ≤ N + 1 by omega))
    have hcast : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by push_cast; ring
    by_cases hf' : f ∈ LSp ((((N + 1 : ℕ) : ℤ) - 1) • Finsupp.single v (1 : ℤ) : HDiv k Fk)
    · rw [hcast] at hf'
      exact hmono (ih f hf')
    · have hex := (ex_iff hK hF hπ f (N + 1)).2 ⟨hf, hf'⟩
      obtain ⟨j, hj⟩ := hit hn hmod hmin hex
      have hWj : HasExactPoleOrder v π (PoleOrderFamily₂ n t b j) (N + 1) := hj ▸ W_ex hπ ht hb j
      obtain ⟨c, hc⟩ := resid_step hK hF hπ hex hWj
      rw [hcast] at hc
      have h1 := hmono (ih _ hc)
      have h2 : PoleOrderFamily₂ n t b j ∈ Submodule.span k (PoleOrderFamily₂ n t b '' {j | odf n mi j ≤ N + 1}) :=
        Submodule.subset_span ⟨j, (show odf n mi j ≤ N + 1 from hj.le), rfl⟩
      have := Submodule.add_mem _ h1 (Submodule.smul_mem _ c h2)
      rwa [sub_add_cancel] at this

end PadicSections.G.PoleOrderFamilySpans
