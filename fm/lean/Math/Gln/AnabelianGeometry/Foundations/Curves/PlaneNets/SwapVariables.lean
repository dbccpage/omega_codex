import Gln.AnabelianGeometry.Foundations.Curves.Nets.BihomogeneousZeros
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G

open MvPolynomial

theorem productFormVanishesAt_rename_swap {k : Type} [Field k] (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (s s' : NetPlanePoint k) :
    ProductFormVanishesAt (rename Sum.swap H) s s' ↔ ProductFormVanishesAt H s' s := by
  unfold ProductFormVanishesAt
  rw [eval_rename]
  have e : (Sum.elim s.rep s'.rep ∘ Sum.swap) = Sum.elim s'.rep s.rep := by
    funext x; cases x <;> rfl
  rw [e]

theorem bihomog_rename_swap {k : Type} [Field k] (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : IsBihomogeneousForm H) :
    IsBihomogeneousForm (rename Sum.swap H) := by
  classical
  obtain ⟨a, b, hab⟩ := hH
  refine ⟨b, a, fun d hd => ?_⟩
  rw [support_rename_of_injective (Sum.swap_leftInverse (α := Fin 3) (β := Fin 3)).injective, Finset.mem_image] at hd
  obtain ⟨e, he, rfl⟩ := hd
  have key : ∀ x, Finsupp.mapDomain Sum.swap e (Sum.swap x) = e x := fun x =>
    Finsupp.mapDomain_apply_of_injective (Sum.swap_leftInverse (α := Fin 3) (β := Fin 3)).injective e x
  obtain ⟨h1, h2⟩ := hab e he
  have kl : ∀ i : Fin 3, Finsupp.mapDomain Sum.swap e (Sum.inl i) = e (Sum.inr i) :=
    fun i => key (Sum.inr i)
  have kr : ∀ i : Fin 3, Finsupp.mapDomain Sum.swap e (Sum.inr i) = e (Sum.inl i) :=
    fun i => key (Sum.inl i)
  simp only [kl, kr]
  exact ⟨h2, h1⟩

theorem componentOnPlaneProdLine_of_lineProdPlane (k : Type) [Field k] (hB : ComponentOnLineProdPlane k) : ComponentOnPlaneProdLine k := by
  intro l H T Bad D p hl hH hT hBad hD hDf hp hne hnp hall hTz h hh s hs
  have t1 : ∀ g ∈ (rename Sum.swap) '' T, IsBihomogeneousForm g := by
    rintro _ ⟨g, hg, rfl⟩; exact bihomog_rename_swap g (hT g hg)
  have t2 : ∃ s s', PlanePointOnLine l s ∧ PlanePointOnLine l s' ∧ ¬ ProductFormVanishesAt (rename Sum.swap H) s s' := by
    obtain ⟨a, b, ha, hb, hn⟩ := hne
    exact ⟨b, a, hb, ha, by rwa [productFormVanishesAt_rename_swap]⟩
  have t3 : ∃ s', ¬ ProductFormVanishesAt (rename Sum.swap H) p s' := by
    obtain ⟨a, ha⟩ := hnp
    exact ⟨a, by rwa [productFormVanishesAt_rename_swap]⟩
  have t4 : ∀ s', PlanePointOnLine l s' → ProductFormVanishesAt (rename Sum.swap H) p s' := by
    intro s' hs'; rw [productFormVanishesAt_rename_swap]; exact hall s' hs'
  have t5 : ∀ s s', PlanePointOnLine l s → s ∉ Bad → ¬ TernaryFormVanishesAt D s' → ProductFormVanishesAt (rename Sum.swap H) s s' →
      ∀ g ∈ (rename Sum.swap) '' T, ProductFormVanishesAt g s s' := by
    rintro a b ha hab hDb hH' _ ⟨g, hg, rfl⟩
    rw [productFormVanishesAt_rename_swap] at hH' ⊢
    exact hTz b a ha hab hDb hH' g hg
  have := hB l (rename Sum.swap H) ((rename Sum.swap) '' T) Bad D p hl (bihomog_rename_swap H hH) t1
    hBad hD hDf hp t2 t3 t4 t5 (rename Sum.swap h) ⟨h, hh, rfl⟩ s hs
  exact (productFormVanishesAt_rename_swap h p s).1 this

end G
end PadicSections
