import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.OpenSubgroupCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaImages

namespace AbsoluteGrothendieck.CurveGroupType.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section

theorem procyclic_map_of_compact {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] [Group F']
    [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] (q : F' →* F) (hq : Continuous q) (x : F') :
    (Cyc x).map q = Cyc (q x) := by
  apply SetLike.coe_injective
  show q '' closure (Subgroup.zpowers x : Set F') = closure (Subgroup.zpowers (q x) : Set F)
  rw [← MonoidHom.map_zpowers, Subgroup.coe_map, hq.isClosedMap.closure_image_eq_of_continuous hq]

theorem openCurveCuspQuotient_statement : OpenCurveCuspQuotient := by
  intro k _ _ _ M _ _ _ _ _ F _ _ _ _ _ _ F' _ _ _ _ _ _ S S' ρ ρ' n n' b x ⟨c1, s1, k1⟩ ⟨c2, s2, k2⟩ hb hb1 hx
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  have hSS : ∀ V ∈ S, V ∈ S' := fun V hV => by
    obtain ⟨c, rfl⟩ := (hb1.2 V).1 hV
    exact (hb.2 _).2 ⟨_, rfl⟩
  obtain ⟨q, q1, q2⟩ := CurveSurfaceGroup.as_lift ρ' ρ c2 s2 c1 fun γ hγ => (k1 γ).2 fun N hN hO hI =>
    (k2 γ).1 hγ N hN hO fun V O δ hV hδ => hI V O δ (fun h => hV (hSS V h)) hδ
  have hn : ∀ c : Fin n', b (Fin.natAdd n c) ∉ S := fun c h => by
    obtain ⟨c', hc⟩ := (hb1.2 _).1 h
    have h1 := congrArg Fin.val (hb.1 hc)
    have h2 := c'.2
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  have hm : ∀ z : F', z ∈ Cyc z := fun z => Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers z)
  refine ⟨q, q2, ⟨q1, fun f => ?_, ?_, fun P _ _ t ht htx f hf => ?_⟩, fun c => ?_⟩
  · obtain ⟨γ, rfl⟩ := s1 f
    exact ⟨ρ' γ, q2 γ⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨O, -, hO⟩ := hx (Fin.natAdd n c)
    obtain ⟨γ, g1, g2⟩ := (hO _).2 (hm _)
    show q (x (Fin.natAdd n c)) = 1
    rw [← g2, q2]
    exact (k1 γ).2 fun N _ _ hI => hI _ O γ (hn c) g1
  · obtain ⟨γ, rfl⟩ := s2 f
    rw [q2] at hf
    refine (k1 γ).1 hf (t.comp ρ').ker inferInstance ((ht.comp_continuous c2).isOpen_fiber 1) fun V O δ hV hδ => ?_
    by_cases hV' : V ∈ S'
    · obtain ⟨c, rfl⟩ := (hb.2 V).1 hV'
      induction c using Fin.addCases with
      | left c => exact absurd ((hb1.2 _).2 ⟨c, rfl⟩) hV
      | right c =>
        obtain ⟨O', h1, h2⟩ := hx (Fin.natAdd n c)
        obtain ⟨g, hg⟩ := valuationSubring_conj_of_isGalois (L := M) O O' fun z => by
          rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, hδ.1, h1]
        have hI : CurveSurfaceGroup.Ine (b (Fin.natAdd n c)) O' (g * δ * g⁻¹) := ⟨h1, fun z => by
          obtain ⟨z, rfl⟩ := g.surjective z
          show _ ↔ g (δ (g.symm (g z))) ∈ O'
          rw [g.symm_apply_apply, ← hg, ← hg]
          exact hδ.2 z⟩
        have h3 : Cyc (x (Fin.natAdd n c)) ≤ t.ker :=
          Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le (H := t.ker)).2 (htx _ ⟨c, rfl⟩))
            (ht.isClosed_fiber 1)
        have h4 : g * δ * g⁻¹ ∈ (t.comp ρ').ker := h3 ((h2 _).1 ⟨_, hI, rfl⟩)
        have h5 := (t.comp ρ').normal_ker.conj_mem _ h4 g⁻¹
        rwa [show g⁻¹ * (g * δ * g⁻¹) * g⁻¹⁻¹ = δ by group] at h5
    · show t (ρ' δ) = 1
      rw [(k2 δ).2 fun N _ _ hI => hI V O δ hV' hδ, map_one]
  · obtain ⟨O, h1, h2⟩ := hx (Fin.castAdd n' c)
    refine ⟨O, h1, fun f => ?_⟩
    show _ ↔ f ∈ Cyc (q (x (Fin.castAdd n' c)))
    rw [← procyclic_map_of_compact q q1, Subgroup.mem_map]
    constructor
    · rintro ⟨γ, g1, rfl⟩
      exact ⟨ρ' γ, (h2 _).1 ⟨γ, g1, rfl⟩, q2 γ⟩
    · rintro ⟨z, g1, rfl⟩
      obtain ⟨γ, g2, rfl⟩ := (h2 z).2 g1
      exact ⟨γ, g2, (q2 γ).symm⟩

end
end AbsoluteGrothendieck.CurveGroupType.Cv
