import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.IntegralModel
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
open IntegralLifts
variable {p j : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I] {X N : Cx p I} {E : Cx (p ^ j) I}

theorem GammaIntegralModel.exists_weakEquiv_isDiagramQuasiIso {a : GammaLift X} {r f} (h : GammaIntegralModel a E N r f) (q : ∀ i, IsQuasiIsomorphism (f i)) :
    ∃ (A : I ⥤ GSp) (ε : A ⟶ a.sp) (g : _), stableHomologyEquivalences (p ^ j) I ε ∧ IsDiagramQuasiIso (stableChainComplex (p ^ j) A) E g := by
  obtain ⟨A, t, c, ht, qt, ε, w⟩ := exists_model a
  obtain rfl | n := eq_or_ne j 0
  · have s (P : Cx 1 I) (i) (x y : P.M i) : x = y := (Module.subsingleton (ZMod 1) (P.M i)).elim x y
    exact ⟨A, ε, fun _ _ => 0, w _, .zero, fun i => ⟨fun _ _ _ _ => ⟨0, s _ i _ _⟩, fun _ _ => ⟨0, 0, s _ i _ _, s _ i _ _⟩⟩⟩
  have σ := ZMod.castHom (dvd_pow_self p n) (ZMod p)
  obtain ⟨g, cg, e⟩ := h.at σ c ht
  have k := IsDiagramQuasiIso.comp ⟨ht.isMap, qt⟩ ⟨h.2, q⟩
  exact ⟨A, ε, _, w _, cg.isMap, fun i => quasiIso_of_quasiIso_reduction (f := (GradedNaturalMap.ofNat k.1.1).f i) (red_red σ A) (red_of h.1) cg
    (fun k l => (red_facts σ A i).2.2 _ (NeZero.ne _) (pow_dvd_pow p l)) (flat_pow h.1 i) (e i) (k.2 i)⟩

end ArtinAllFields.GammaSpaceModel
