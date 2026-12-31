import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.TheoryDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.LayeredMaps
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
open CategoryTheory Limits Opposite MonoidalCategory ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

theorem isEqv_borelMap₂ (Λ : Type) [CommRing Λ] {G : Type} [Group G] {E E' : Action GSp G} (f : E ⟶ E') (h : IsEqv Λ f.hom) :
    IsEqv Λ (borelMap f) := LayeredBorel.isEqv_borelMap Λ f h

theorem exists_mark {p n : ℕ} [Fact p.Prime] (S : StableTheory p) (j : ℤ) {P X P' X' : Action GSp (Cyc p n)} {R : GSp}
    (hR : ∀ m K, Nonempty (GammaElement R m K)) {a : P ⟶ X} {a' : P' ⟶ X'} (ha : Layered (powMonoidHom (p ^ n)) a)
    (ha' : Layered (powMonoidHom (p ^ n)) a') (u : P ⟶ P') (v : X ⟶ X') (w : a ≫ v = u ≫ a') (e : X.V ⟶ R) (e' : P'.V ⟶ R)
    (he : ∀ g, X.ρ g ≫ e = e) (he' : ∀ g, P'.ρ g ≫ e' = e') (w' : a.hom ≫ e = u.hom ≫ e') :
    ∃ d, ∀ x y, (S.H j).map (borelMap v) x = (S.H j).map (borelMap a') y →
      ∃ z, (S.H j).map (borelOut X e he) x - (S.H j).map (borelOut P' e' he') y = (S.H j).map (cst.map (proper p n d).ι ▷ R) z := by
  refine ⟨ha.top + ha'.top + 1, fun x y h => ?_⟩
  let i : _ ⟶ cst.obj (nerve (SingleObj (Cyc p n))) ⊗ R := cst.map (proper p n (ha.top + ha'.top + 1)).ι ▷ R
  have s := collapse.isPushout i
  refine (LayeredBorel.exact S j (Formal.mono_cst_whisker (proper p n _).ι R) s _ ?_).imp fun _ => Eq.symm
  refine (map_sub _ _ _).trans (sub_eq_zero.2 ((LayeredBorel.map_map S j _ _ _).trans (Eq.trans ?_ (LayeredBorel.map_map S j _ _ _).symm)))
  have w₁ : borelMap a ≫ borelOut X e he = borelMap u ≫ borelOut P' e' he' := ap_ext fun _ _ z => Prod.ext rfl (ap_congr w' z.2)
  exact LayeredBorel.agree ha S j ha' u v w (collapse.pt i) (borelOut X e he ≫ collapse.π i) (borelOut P' e' he' ≫ collapse.π i) (w₁ =≫ collapse.π i)
    (fun m K z hz => ap_congr (n := m) (K := K) s.w (⟨z.1, hz.mem⟩, ap e z.2)) (fun m K z hz => ap_congr (n := m) (K := K) s.w (⟨z.1, hz.mem⟩, ap e' z.2)) x y h

end ArtinAllFields.GammaSpaceModel.Dual
