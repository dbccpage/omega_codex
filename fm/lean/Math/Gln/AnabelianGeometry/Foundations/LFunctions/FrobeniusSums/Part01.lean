import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldEulerCharacteristic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Residues.ExactDifferentialDivisor
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.SeparableExtension
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius FieldOfCover IntegralDerivations DifferentAndSwanConductor SeparableExtension FunctionFieldLFunctionRoots
theorem exists_wDat_and_dd (hD : DD) (hI : FieldOfCoverExists) {l p : ℕ} [Fact l.Prime] {ka K ka' K' : Type} [Field ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K']
    (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hB' : IsFunctionFieldCharPrimeToEll l p ka' K') {H : Subgroup (GK K)} {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (φ : K' →+* Cl K)
    (h : ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y ↔ ∃ x, y = φ x) (h3 : ∀ s : ClosureValuationSubring K, s ≠ ⊤ → B.HPlace ka' K') : ∃ g K0 om, WeilDifferentialData ka' K' g K0 om ∧
      ∀ (v : B.HPlace ka' K') (s : ClosureValuationSubring K), s.comap φ = v.1 → IsOrderOfDifferential H (algebraMap K _ t) s (K0 v) := by
  obtain ⟨s, hs⟩ := RankOneTwistsMain.up1 V.1
  have s0 := RankOneTwistsMain.nt (hs ▸ V.2.2)
  obtain ⟨d, L, hd⟩ := der hI hB hD s0
  have n := (hd ⊤ isOpen_univ _ ((uf_map_iff_isUnif _ ft V hs t).2 ht)).1
  obtain ⟨a, ha⟩ := (h _).1 (fixedBy_of_le le_top ((ft _).2 ⟨t, rfl⟩))
  rw [ha] at n ⊢
  obtain ⟨hp, -, _, _, hK⟩ := id hB'
  have := Fact.mk hp
  choose u hu using (base_holds ka' K' hK).1
  obtain ⟨δ, -, -, c⟩ := line hD hB' φ h (hu (h3 s s0))
  obtain ⟨τ, hτ⟩ := FunctionFieldResidues₂.exists_res hK
  obtain ⟨g, K0, om, hW, -, hK0⟩ := ExactWeilDifferential.diff p hK hτ a ⟨δ, fun e => n (by rw [c d L, e, map_zero, zero_mul])⟩
  exact ⟨g, K0, om, hW, fun v s e => dd hD hB' φ h e (hu v) fun δ e _ => hK0 v _ δ (hu v) e⟩
theorem frobeniusSum_base_lemma_of_derivations (hI : FieldOfCoverExists) (hD : DD) (hF : DifferentInCovers) : X0 := by
  intro l p _ ka K _ _ _ hB V t H ht hH
  obtain ⟨ka', K', _, _, _, φ, b, hB', h2, h3⟩ := fld hI hB hH
  obtain ⟨g, K0, om, -, k⟩ := exists_wDat_and_dd hD hI hB hB' ht φ h2 fun s hs => b.symm ⟨mk H s, out_ne hs⟩
  have f : ProductFormulaTraceTheory.IsSeparableFixedBy H (algebraMap K _ t) := fixedBy_of_le le_top ((ft _).2 ⟨t, rfl⟩)
  refine ⟨fun s hs => ⟨⟨_, k _ s (h3 s hs), fun n hn => ?_⟩, fun g hg n => ⟨fun h => act_inv g s ▸ isOrderOfDifferential_act_of_mem (H.inv_mem hg) f h, isOrderOfDifferential_act_of_mem hg f⟩⟩,
    (K0.support.finite_toSet.image fun x => (b x).1).subset fun o ho => ⟨b.symm ⟨mk H o.out, out_ne ho.1⟩, ?_, ?_⟩⟩
  · obtain ⟨c, a, -⟩ := (hF l p ka K hB H s hH hs).2 H le_rfl 1 hH (one_mul _).symm
    have := fun n => a _ _ n f (k _ s (h3 s hs))
    exact ((this _).1 hn).trans ((this _).1 (k _ s (h3 s hs))).symm
  · exact Finsupp.mem_support_iff.2 fun e => ho.2 (e ▸ k _ _ (h3 _ ho.1))
  · simp only [b.apply_symm_apply]; exact Quot.out_eq o
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
