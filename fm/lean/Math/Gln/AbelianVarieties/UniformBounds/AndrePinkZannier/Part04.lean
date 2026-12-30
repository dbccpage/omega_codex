import Gln.AbelianVarieties.UniformBounds.Part01
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.FormalTheorem
set_option autoImplicit false

open SiegelZilberPink SiegelEffective
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem AndrePinkZannierTheory.P.cxf (f : SiegelEffective.SiegelBackgroundResults) (l4 : SiegelZilberPink.L4) (c0 : AndrePinkZannierTheory.CX0) : AndrePinkZannierTheory.CXF := by
  intro g M R D d K lv sc MR fg x hx hd
  obtain ⟨r, t, K₀, ht, k1, k2, k3⟩ := fg
  have hM := f.firstAuxiliaryFact g M _ lv.1
  have hS := f.fTS g M _ lv.1 lv.2
  have ad := (l4 g).2.2.2.2
  have hS' : SiegelZilberPink.F.Spec (siegel g) (thetaNull₂ M) (Special (stab g M)) (spA M) (fun S N => ∃ p ∈ siegel g, S = spA M p ∧ Den (SiegelZilberPink.mt p : Set (Mat g ℚ)) N) (zt M) :=
    ⟨hS.top, hS.sub, hS.least, hS.gal, fun N => (hS.fin N).subset fun S ⟨a, p, hp, e, dn⟩ => ⟨a, SiegelZilberPink.mt p, p, (ad p hp).1, dn, e⟩⟩
  have hG : SiegelEffective.IsFiniteOverPurelyTranscendental.Gen (IntermediateField.adjoin ℚ (Set.range t)) D K.toSubfield := ⟨K₀, k1, k2, fun y hy => k3.ge hy⟩
  obtain ⟨N, hN, p, hp, e, dn⟩ := SiegelEffective.LeastSpecialComplexity.complexity_le_of_degLe f.fK2 f.fK3 f.fP2 hM hS' (n := D * d) (d := d) (E := K.toSubfield)
    (fun p hp h => (c0 g M R (D * d) lv sc MR p hp h).imp fun N a => ⟨a.1, p, hp, rfl, a.2⟩) (fun x c G h1 ⟨L, a1, a2, a3⟩ h2 h3 => by
      obtain ⟨b1, b2⟩ := (SiegelEffective.FT.gen_tower (B := Set.range x) hG ⟨L, a1, a2, by
        rintro _ ⟨i, rfl⟩
        simpa [h1] using a3 c i⟩).adjoin
      exact SiegelEffective.BoundedDegreeSpecialisation.spec f.specializationFact ht x _ G b1 b2 h2 h3) hx hd
  have key : ∀ a ∈ siegel g, ∀ b ∈ siegel g, spA M a = spA M b → ∃ q : Pt g, SiegelZilberPink.mt q ≤ SiegelZilberPink.mt b ∧ Module.finrank ℚ (SiegelZilberPink.mt a) = Module.finrank ℚ (SiegelZilberPink.mt q) ∧
      ∀ N, Den (SiegelZilberPink.mt q : Set (Mat g ℚ)) N → Den (SiegelZilberPink.mt a : Set (Mat g ℚ)) N := fun a ha b hb e => by
    obtain ⟨γ, -, q, hq, rfl⟩ := e.le (hS.least a ha).1.2
    have l := f.lieTransportOfStructure₂ g _ ((f.fL2 g).2.1 γ).1
    have c := l.2.2 _ _ (l.2.1 q hq.1).1
    rw [(f.fL2 g).1]
    exact ⟨q, (ad q hq.1).2 _ ((((f.specialDomainsAdmissible₂ g b).2.1 _ (ad b hb).1).2.2.2.1 q).1 hq).2.2, c.1, c.2.1 γ rfl⟩
  obtain ⟨q, q1, q2, q3⟩ := key x hx p hp e
  obtain ⟨q', r1, r2, -⟩ := key p hp x hx e.symm
  have le : Module.finrank ℚ (SiegelZilberPink.mt q').toSubmodule ≤ Module.finrank ℚ (SiegelZilberPink.mt x).toSubmodule := Submodule.finrank_mono r1
  have : SiegelZilberPink.mt q = SiegelZilberPink.mt p := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le q1 (r2.trans_le (le.trans_eq q2)))
  exact ⟨N, hN, q3 N (this ▸ dn)⟩
