import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ResidueFieldExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ResidueMapFactorisation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.KummerTowerDown
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem residue_from_finite_layer (hUnr : TrivialInertiaIffUnramified) (hDir : TowerLayersDirected)
    {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    {l : ℕ} (hb : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) (halg : Algebra.IsAlgebraic F AA)
    (hl : l.Prime) (hl0 : (l : k) ≠ 0) {S : Set (HPlace k L)} {z : HPlace k L}
    {O : ValuationSubring A} [Algebra (IsLocalRing.ResidueField O) L]
    (hO : O.comap (algebraMap L A) = z.1)
    {G : GoodRed A O F L} (hG : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S)) (hRG : R.Gr = G)
    (B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)))
    (hB : B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A) (b : B) :
    ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra L Fb')
      (_ : Algebra (IsLocalRing.ResidueField O) Fb')
      (_ : IsScalarTower (IsLocalRing.ResidueField O) L Fb'),
      FiniteDimensional L Fb' ∧ IsGalois L Fb' ∧ (∃ a : ℕ, Module.finrank L Fb' = l ^ a) ∧
      IsUnramifiedOffPlaces R.redSet Fb' ∧
      ∃ ψ : Fb' →+* IsLocalRing.ResidueField B,
        (∀ a : L, ψ (algebraMap L Fb' a) = ResidueCompRingHom B _
          (comp_algebraMap_mem_of_comap_eq B hB (fun a => (hG a).1)) a) ∧
        IsLocalRing.residue B b ∈ ψ.range := by
  classical
  obtain ⟨hkc0, hLf, hAc, hLA, hkc, hli, hgen⟩ := hb
  obtain ⟨hset, hkO, hres⟩ := rank_one_over_place k L A hkc0 hLf hAc hLA O z hO
  have hlA : (l : A) ≠ 0 := by
    intro h; apply hl0
    have : algebraMap k A (l : k) = 0 := by rw [map_natCast]; exact h
    exact (map_eq_zero_iff _ (algebraMap k A).injective).1 this
  have hlR : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h; apply hl0
    have : algebraMap k L (l : k) = 0 := by
      rw [map_natCast, ← map_natCast (algebraMap (IsLocalRing.ResidueField O) L), h, map_zero]
    exact (map_eq_zero_iff _ (algebraMap k L).injective).1 this
  let _ : Algebra A AA := ((algebraMap F AA).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F AA := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hbase : twBase A F AA l := ⟨hAc, G.fun_F, hAA, halg, hl, hlA⟩
  obtain ⟨E, hEfin, hEgal, hEdeg, hEunr, hbE⟩ :=
    hDir A F AA l hbase (ConstantAndGenericPlaces k L A F S) {((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA)} (fun x hx => by
      rw [Finset.mem_singleton] at hx; rw [hx]; exact (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)).2)
  have := hEfin
  have := hEgal
  have hbE' : ((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA) ∈ E := hbE _ (Finset.mem_singleton_self _)
  have hunr : IsUnramifiedOffPlaces (ConstantAndGenericPlaces k L A F S) E :=
    (hUnr A F AA l hAc G.fun_F hl hlA (ConstantAndGenericPlaces k L A F S) E hEfin hEgal hEdeg).1 hEunr
  have hEM : E ≤ twT A F AA l (ConstantAndGenericPlaces k L A F S) := by
    unfold twT
    exact le_iSup_of_le ⟨E, hEfin, hEgal, hEdeg, hEunr⟩ le_rfl
  obtain ⟨Fb', _, _, _, _, R', hcomap, -, -, huniq, hcompat, hfin, hgal, hdeg', hunr', -, -⟩ :=
    unramifiedTowerHasGoodReduction_holds A O F L (ConstantAndGenericPlaces k L A F S) l hset hl hlR R E hEdeg hunr
  let j : E →+* twT A F AA l (ConstantAndGenericPlaces k L A F S) := (IntermediateField.inclusion hEM).toRingHom
  have hjF : j.comp (algebraMap F E) = algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := by
    ext a; rfl
  have hCD : B.comap j = R'.Gr.A := by
    apply huniq
    rw [ValuationSubring.comap_comap, hjF, hB, hRG]
  obtain ⟨ψ, hψ⟩ := exists_hom_residueField_comp_res R'.Gr.A B j hCD R'.Gr.res R'.Gr.res_surj R'.Gr.res_eq_zero
  refine ⟨Fb', inferInstance, inferInstance, inferInstance, inferInstance, hfin, hgal,
    ⟨hEdeg.choose, hdeg'.trans hEdeg.choose_spec⟩, hunr', ψ, fun a => ?_, ?_⟩
  · have hmem : algebraMap L F a ∈ R.Gr.A := hRG ▸ (hG a).1
    have hmem' : algebraMap F E (algebraMap L F a) ∈ R'.Gr.A := by
      have : algebraMap L F a ∈ R'.Gr.A.comap (algebraMap F E) := hcomap ▸ hmem
      exact this
    have h1 := hcompat _ hmem
    have h2 : R.Gr.red (algebraMap L F a) = a := by
      rw [Defs_red_mem _ hmem]
      subst hRG
      exact (hG a).2
    rw [h2, Defs_red_mem _ hmem'] at h1
    rw [← h1, hψ]
    rfl
  · have hc : (⟨((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA), hbE'⟩ : E) ∈ R'.Gr.A := by
      rw [← hCD]
      show j ⟨((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA), hbE'⟩ ∈ B
      exact b.2
    refine ⟨R'.Gr.res ⟨_, hc⟩, ?_⟩
    rw [hψ]
    rfl

end G
end PadicSections
