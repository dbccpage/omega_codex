import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
theorem exists_standard_additive_character (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) :
    ∃ ψ : GlobalAddCharacter F S0, (∀ w, ψ.α w = 1) ∧ (∀ v, ψ.ψS v = psi v.1) ∧ ∀ v, ψ.loc v = psi v.1 := by
  classical
  refine ⟨{ α := fun _ => 1, ψS := fun v => psi v.1, cont := fun v => psi_cont _, triv := fun q hq => ?_,
            loc := fun v => psi v.1, loc_cont := fun v => psi_cont _, loc_triv := fun v => psi_triv _,
            prod := fun q => ?_, ne := fun v => psi_ne _, neR := fun _ => one_ne_zero,
            neS := fun v => psi_ne _,
            unram := Subtype.val_injective.tendsto_cofinite.eventually psi_unram },
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · rw [eT_coe, ← coe_prod, Finset.prod_coe_sort S0 (fun v => psi v (toV v q)),
      psi_prod S0 q fun v hv => GlobalWeilRepresentation.mem_sIntegers_iff₂.1 hq ⟨v, hv⟩, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]; simp
  · let T := (poles q).toFinset \ S0
    have h := psi_prod (S0 ∪ T) q fun v hv => by
      by_contra e
      by_cases s : v ∈ S0
      · exact hv (Finset.mem_union_left _ s)
      · exact hv (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨(Set.Finite.mem_toFinset _).2 e, s⟩))
    rw [Finset.prod_union Finset.disjoint_sdiff] at h
    rw [finprod_eq_prod_of_mulSupport_subset (s := T.subtype _) _ fun v hv => by
      by_contra e
      have : ‖toV v.1 q‖ ≤ 1 := by
        by_contra e'
        exact e (Finset.mem_subtype.2 (Finset.mem_sdiff.2 ⟨(Set.Finite.mem_toFinset _).2 e', v.2⟩))
      simp [psi_triv _ _ this] at hv]
    rw [Psi.f, eT_coe, ← h, ← coe_prod, ← coe_prod, Finset.prod_coe_sort S0 (fun v => psi v (toV v (-q))),
      Finset.prod_subtype_of_mem (fun v => psi v (toV v q)) (fun v hv => (Finset.mem_sdiff.1 hv).2), ← Circle.coe_mul,
      mul_right_comm, ← Finset.prod_mul_distrib]
    simp [← AddChar.map_add_eq_mul]
theorem std_eq (x : WeilDeligneTheory.Pt) [IsTotallyReal x.k] : WeilDeligneTheory.psi x = psi x.v := by
  have e : ∀ a : x.k, eT (-a) = Circle.exp (-(2 * Real.pi * (Algebra.trace ℚ x.k a : ℚ))) := fun a => by
    change Circle.exp _ = _
    congr 1; simp
  have h : WeilDeligneTheory.IsStd x (WeilDeligneTheory.psi x) := Classical.epsilon_spec ⟨psi x.v, fun y hy => psi_triv _ _ ((mem_int_iff _).1 hy),
    fun a ha => by
      rw [← e]; exact psi_eq ⟨by simp [toV], fun w hw => (norm_toV_le_one_iff w a).2 (ha w hw)⟩⟩
  ext y
  obtain ⟨q, hq⟩ := exists_ap x.v y
  have a := h.1 (y - toV x.v q) ((mem_int_iff _).2 (by rw [norm_sub_rev]; exact hq.1))
  have b := h.2 q fun w hw => (norm_toV_le_one_iff w q).1 (hq.2 w hw)
  rw [psi_eq hq, e, ← b, show y = (y - toV x.v q) + toV x.v q by ring, AddChar.map_add_eq_mul, a, one_mul]; rfl
end LocalHarmonicAnalysis.WeilRepresentationPresentation
namespace LocalHarmonicAnalysis
theorem stdPsi (K : SymmetricPowerDeduction.TotallyRealSubfield) [IsTotallyReal K.K] (S0 : Finset (SymmetricPowerDeduction.TotallyRealFieldFinitePlace K)) : ∃ ψ : SymplecticTransfer.GlobalAddCharacter K.K S0, (∀ w, ψ.α w = 1) ∧
    (∀ v, ψ.ψS v = WeilDeligneTheory.psi (WeilDeligneTheory.pt K v.1)) ∧ ∀ v, ψ.loc v = WeilDeligneTheory.psi (WeilDeligneTheory.pt K v.1) :=
  have : ∀ v, IsTotallyReal (WeilDeligneTheory.pt K v).k := fun _ => K.tr
  let ⟨ψ, a, b, c⟩ := WeilRepresentationPresentation.exists_standard_additive_character K.K S0
  ⟨ψ, a, fun v => (b v).trans (WeilRepresentationPresentation.std_eq (WeilDeligneTheory.pt K v.1)).symm, fun v => (c v).trans (WeilRepresentationPresentation.std_eq (WeilDeligneTheory.pt K v.1)).symm⟩
end LocalHarmonicAnalysis
