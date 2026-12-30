import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge
open scoped Classical
namespace ArtinGaloisProofs.CharacterWeightGaloisCosets
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lt_wt (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    ∃ μ : Γ p → (Qp p)ˣ, ArtinSoluble.P.IsChar H μ ∧ (∀ g ∈ H, ∀ t ∈ H, t (μ g : Qp p) = μ g) ∧
      ∀ s, ArtinSoluble.P.wt μ s = if s ∈ H then 1 else 0 := by
  obtain ⟨x, j, e, h, rfl⟩ := PeriodModule.OpenSubgroupDecompositionGroup.setup H hH
  obtain ⟨π, ψ, f, w, c, rc, -, -, w2⟩ := LocalCoefficients.Gal.lt_char h
  have rc' := PeriodModule.OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia rc
  have hB : PeriodModule.Big (localGaloisComap j x.k x.P) (⊤ : PadicCoeffField p) := fun _ _ _ => IntermediateField.mem_top
  set χ := PeriodModule.CrystallineCharacterPower.chi h c hB 1 with hχ
  let μ : Γ p → (Qp p)ˣ := fun g => Units.map (OE (⊤ : PadicCoeffField p)).val.toMonoidHom (χ g)
  have μv : ∀ g ∈ localGaloisComap j x.k x.P, (μ g : Qp p) = e (ψ g) := fun g hg => by
    have := PeriodModule.CrystallineCharacterPower.chi_val h c hB 1 hg
    simpa [μ] using this
  have ch : ArtinSoluble.P.IsChar (localGaloisComap j x.k x.P) μ := by
    refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
    · rw [Units.val_mul, μv _ (mul_mem ha hb), μv _ ha, μv _ hb, c.mul a ha b hb]
    · exact c.cont.congr fun g hg => μv g hg
  refine ⟨μ, ch, fun g hg t ht => by rw [μv g hg]; exact (mem_decompositionSubgroup_iff_fixes h).1 ht _, fun s => ?_⟩
  have cr := PeriodModule.CrystallineCharacterPower.chi_crys h c hB 1 w w2
  have dr := (local_admissibility_laws p).cris_dR _ _ _ cr
  have hv : ∀ g ∈ localGaloisComap j x.k x.P, ((PeriodModule.chL χ g).val 0 0 : Qp p) = (1 : Γ p) (e (ψ g)) := fun g hg => by
    rw [PeriodModule.CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq, PeriodModule.CrystallineCharacterPower.chi_val h c hB 1 hg]
  have ht := PeriodModule.OpenSubgroupDecompositionGroup.htC h c rc' 1 s ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ dr) hv
  have := ArtinSoluble.P.weight_eq_neg_of_hodgeTateWeight (ClassFieldsTheory.LA.opH h) ch (fun g hg => by rw [hv g hg]; exact (μv g hg).symm) ht
  rw [this]
  have key : (∀ a, (s⁻¹ * 1) (e a) = e a) ↔ s ∈ localGaloisComap j x.k x.P := by
    rw [mul_one, ← inv_mem_iff (x := s), mem_decompositionSubgroup_iff_fixes h]
  by_cases k : s ∈ localGaloisComap j x.k x.P
  · rw [if_pos (key.2 k), if_pos k]; simp
  · rw [if_neg (fun a => k (key.1 a)), if_neg k]; simp

end
end ArtinGaloisProofs.CharacterWeightGaloisCosets
