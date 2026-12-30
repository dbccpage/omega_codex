import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.FieldAction.ExtensionAction

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ac_act (hUp : Up_Cut) (malnormal_quotientKernel : Mal_Cut p) (hPl : ProPCurveIsomorphisms.Plc_Cut p) (hTr : Tr_Cut p) : Act_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π n x U EU Γ1 E1 _ _ _ _ _ _ π1 Q q g1 n1 α1 β1 y cb tb hπ hK hN hQ hL hI hM hC
  obtain ⟨hE, hm, q3, q4, q5, q6, q7, q8, q9, hq⟩ := hQ
  have := TowerChain.as_cpt p hπ
  have := TowerChain.as_cpt p q4
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen hE).isCompact
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -, c13, c14⟩ := hC
  let af : π1.ker →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ ρ) := Φ.comp π1.ker.subtype
  obtain ⟨p1, -, p3, p4, p5, p6⟩ := (hPl M π1.ker n1 y b S ρ ε
    ⟨c4, c5, fun γ => (c6 γ).trans ⟨fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O hV hO δ hδ => h4 V O δ hV ⟨hO, hδ⟩,
      fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O δ hV hδ => h4 V O hV hδ.1 δ hδ.2⟩⟩ c13
    ⟨c2, c3, fun c => by
      obtain ⟨O, γ, d1, d2, d3, d4⟩ := c14 c
      exact ⟨γ, ⟨O, ⟨d1, d2⟩, d4⟩, d3⟩⟩).2 af c10
  have hlin : Lin (Qb p) af := ⟨fun f s => (p3 _).2 ⟨algebraMap (Qb p) M s, rfl⟩ f,
    fun z => (c9 z).preimage continuous_subtype_val⟩
  have hO : ∀ c : Fin n1, ∃ O : Place (Qb p) (ProPCurveIsomorphisms.KernelFixedField₃ ρ), O.1.comap (algebraMap M (ProPCurveIsomorphisms.KernelFixedField₃ ρ)) = (b c).1 ∧
      ∀ f : π1.ker, MapsPlaceTo af f O O ↔ f ∈ Cyc (y c) ⊔ ⊥ := fun c => by
    obtain ⟨O, hO⟩ := p4 (b c)
    obtain ⟨V, v1, -, v3⟩ := p6 O
    obtain ⟨t, ht⟩ := v3 c (Subtype.ext (v1.symm.trans hO))
    obtain ⟨O', hO'⟩ := ac_mv hlin O t
    refine ⟨O', ValuationSubring.ext _ _ fun m => ?_, ac_st hO' ht⟩
    rw [ValuationSubring.mem_comap, hO', (p3 _).2 ⟨m, rfl⟩ t, ← hO, ValuationSubring.mem_comap]
  choose O hO1 hO2 using hO
  have hG : IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1 := by
    refine ⟨hlin, fun f => (map_eq_one_iff af p1).trans Subgroup.mem_bot.symm,
      ⟨M, _, _, inferInstance, _, inferInstance, IsScalarTower.toAlgHom (Qb p) M (ProPCurveIsomorphisms.KernelFixedField₃ ρ), p3, c1⟩, O, hO2,
      fun O' => ?_⟩
    obtain ⟨V, v1, v2, -⟩ := p6 O'
    by_cases hV : V ∈ S
    · obtain ⟨c, rfl⟩ := (c3 V).1 hV
      exact Or.inl ⟨c, p5 _ _ ((hO1 c).trans v1.symm)⟩
    · exact Or.inr fun f hf => Subgroup.mem_bot.2 (v2 hV f hf)
  have ho : IsOpen ((subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p)) := by
    convert q3 using 2
    refine le_antisymm ?_ fun σ hσ => ?_
    · rintro _ ⟨e, rfl⟩
      change ((π e : Γ) : padicAbsGaloisGroup p) ∈ Γ1
      rw [← q8]
      exact (π1 (Q e)).2
    · obtain ⟨e, he⟩ := q5 ⟨σ, hσ⟩
      obtain ⟨d, rfl⟩ := q7 e
      exact ⟨d, (q8 d).symm.trans (congrArg Subtype.val he)⟩
  have a1 : ∀ u : U, (Φ.comp Q) ⟨_, (hm u).2 u.2⟩ = af (q u) := fun u => congrArg Φ (q9 u _ rfl)
  have s1 : ∀ d : EU, ProPCurveIsomorphisms.Semi p (π d : padicAbsGaloisGroup p) ((Φ.comp Q) d : ProPCurveIsomorphisms.KernelFixedField₃ ρ ≃+* ProPCurveIsomorphisms.KernelFixedField₃ ρ) := fun d s => by
    rw [← q8]
    exact (c11 (Q d) (algebraMap (Qb p) M s)).trans (congrArg (algebraMap M (ProPCurveIsomorphisms.KernelFixedField₃ ρ)) ((c7 _).1 s))
  obtain ⟨ac, h⟩ := ac_core p hUp malnormal_quotientKernel hTr hp hπ hK hN hE hm hq hL hI hM ho hG (Φ.comp Q) s1
    (fun z => (c9 z).preimage q6) a1
  exact ⟨ProPCurveIsomorphisms.KernelFixedField₃ ρ, inferInstance, inferInstance, ac, af, h.1, h.2.1, h.2.2, hG⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂
