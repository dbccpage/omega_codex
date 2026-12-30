import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.ZeroFibre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.FiniteExtension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open IntermediateField
theorem mc_in {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω] (h1 : Algebra.trdeg ℚ_[p] Ω = 1) (S : Finset Ω) :
    ∃ x, ¬ IsOfFinOrder (cy p (adjoin ℚ_[p] (S : Set Ω)) Ω x) := by
  obtain ⟨u, ht⟩ := (trdeg_ne_zero_iff.1 (h1 ▸ one_ne_zero : Algebra.trdeg ℚ_[p] Ω ≠ 0)).transcendental
  have ha := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 ℚ_[p]⟮u⟯ (mem_adjoin_simple_self _ u) ht).2
  have : FiniteDimensional ℚ_[p]⟮u⟯ (adjoin ℚ_[p]⟮u⟯ (S : Set Ω)) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨c, hc⟩ := exists_finset_lift_constants_mem_openSubgroup ℚ_[p]⟮u⟯ (algebraicClosure_adjoin_transcendental_eq_bot ht) ⟨_, (adjoin ℚ_[p]⟮u⟯ (S : Set Ω)).fixingSubgroup_isOpen⟩
  let ε := IsAlgClosure.equiv ℚ_[p] (PadicAlgCl p) (algebraicClosure ℚ_[p] Ω)
  have := (c.finite_toSet.image ε.symm).to_subtype
  have : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (ε.symm '' c)) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨_, k⟩ := SenTheoryCharts.tb_holds₃ p hp ⟨_, (adjoin ℚ_[p] (ε.symm '' c)).fixingSubgroup_isOpen⟩
  obtain ⟨γ, ⟨a, -⟩, b, d, -⟩ := k ((p : ℝ) ^ (-((2 : ℕ) : ℤ))) (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)
  obtain ⟨s, hs, e⟩ := hc (ε.autCongr γ) fun y hy => by
    simp [(IntermediateField.mem_fixingSubgroup_iff _ _).1 a _ (subset_adjoin _ _ ⟨y, hy, rfl⟩)]
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  obtain ⟨l, -, hl⟩ := KummerCharacters₂.E.exists_continuous_hom_units_torsion_ker (p := p)
  refine ⟨AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun x => ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv S (s.restrictScalars ℚ_[p]).commutes
    (fun y hy => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs y (subset_adjoin _ _ hy)) x x.2, fun h => b ((hl _).2 ?_ ?_)⟩
  · refine (l.isOfFinOrder ?_).eq_one'
    exact (CurvesBelowTowersStatements.chi_eq p ((algebraMap _ Ω).comp ε.toRingEquiv.toRingHom) γ.toRingEquiv s.toRingEquiv fun c => by simpa using (e (ε c)).symm) ▸ (h : IsOfFinOrder (cyclotomicCharacter Ω p s.toRingEquiv))
  · exact ((toZModPow_eq_iff_norm_sub_le₃ 2 _ 1).2 d.le).trans (map_one _)
theorem mc_holds : DenseExampleOverPadics := by
  intro p _ r hp hr H
  refine SurfaceZariskiDensity.surfaceZariskiDensity_and_denseImageMembers.2 p r 1 hp hr le_rfl ?_
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π rfl h2 ⟨-, s1, s2⟩ h4 h5 h6 h7 h8 h9 h0 rfl e hx ⟨l, l1, l2⟩
  have : T2Space Q := T2Space.of_injective_continuous h6 h5
  have := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension j π h5 h6 h7 h9
  have := isGalois_of_isAlgClosed_of_charZero (adjoin ℚ_[p] (A : Set Ω))
  have : Pf Q := {}
  have : Pf E := {}
  have : Pf (Ω ≃ₐ[adjoin ℚ_[p] (A : Set Ω)] Ω) := {}
  refine H Ω _ A R ⟨_, Q, E, cy p _ Ω, ⟨⟨a, b, Fin.elim0, h4, by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using s1, fun D _ _ d u v w h => by
      simpa [funext_iff] using s2 D d u v (by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using h)⟩, ⟨j, h5⟩, ⟨π, h7⟩, h6, h8, SetLike.ext_iff.1 h9, fun e σ h => ⟨fun i => i.elim0, fun l m _ _ =>
      hx e σ h l.toMonoidHom m.toMonoidHom l.continuous m.continuous⟩⟩, by omega, cyclotomicCharacter.continuous p _ Ω⟩ (.refl _) rfl h2 (fun _ => rfl) h0 (mc_in hp ?_ A)
    ⟨fun k => ⟨l k, (l1 k).1⟩, fun k => (l1 k).2, fun f h => l2 f fun e c a => h e a c⟩
  rw [← trdeg_add_eq ℚ_[p] (adjoin ℚ_[p] (A : Set Ω)) (A := Ω), e, trdeg_eq_zero (A := Ω)]; simp
end ProPGrothendieck.MarkedExtensions₂
