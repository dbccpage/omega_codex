import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.Connectedness
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGaloisProofs.IdentityTheoremBalls
noncomputable section
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements

theorem common_ball (χ χ₁ : Chars p σ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ χ ∈ ball r ∧ χ₁ ∈ ball r := by
  have h : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 ∧ χ ∈ ball r ∧ χ₁ ∈ ball r := by
    refine (Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)).and
      ((eventually_mem_nhdsWithin).and (.and ?_ ?_))
    · exact eventually_all.2 fun i => Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_ge_nhds (Disc.coord_lt χ i))
    · exact eventually_all.2 fun i => Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_ge_nhds (Disc.coord_lt χ₁ i))
  exact h.exists

omit [Fintype σ] in
theorem mem_ball_of_near {r : ℝ} {χ χ₁ : Chars p σ} (h₁ : χ₁ ∈ ball r)
    (h : ∀ i, ‖coord χ i - coord χ₁ i‖ ≤ r) : χ ∈ ball r := fun i => by
  have := PadicAlgCl.isNonarchimedean p (coord χ i - coord χ₁ i) (coord χ₁ i)
  rw [sub_add_cancel] at this
  exact this.trans (max_le (h i) (h₁ i))

theorem identity_theorem_of_connY (hY : @ArtinGalois.PadicLogIdentityTheorem.WeightSpaceBallConnected p _) : @ArtinGalois.PadicLogIdentityTheorem.IdentityTheoremCosetConjugates p _ := by
  intro f C _ _ _ σ _ L J χ₀ y hf hJ hy E hE hG χ₁ h₁ hE₁ hv χ hχ
  obtain ⟨ε, ε0, hv⟩ := hv
  obtain ⟨r, r0, r1, hr, hr₁⟩ := common_ball χ χ₁
  obtain ⟨r', le, r'1, hc⟩ := hY f C σ L J χ₀ E hf hJ hE hG χ₁ h₁ hE₁ r r0 r1 hr₁
  obtain ⟨a, ha, hya⟩ := hy r' (r0.trans_le le) r'1
  rw [hya χ hχ fun i => (hr i).trans le]
  refine hc a ha ⟨min ε r, lt_min ε0 r0, fun χ' hχ' hE' hn => ?_⟩ χ ⟨hχ, hr⟩
  have hb : χ' ∈ ball r := mem_ball_of_near hr₁ fun i => ((hn i).trans_le (min_le_right _ _)).le
  rw [← hya χ' hχ' fun i => (hb i).trans le]
  exact hv χ' hχ' hE' fun i => (hn i).trans_le (min_le_left _ _)

theorem idZS2 (hY : @ArtinGalois.PadicLogIdentityTheorem.WeightSpaceBallConnected p _) : @ArtinGalois.PadicLogIdentityTheorem.IdentityTheoremSubsetConjugates p _ := by
  intro f C _ _ _ σ _ L J χ₀ V hf hJ hV hcut E hE hG χ₁ h₁ hE₁ hv
  obtain ⟨ε, ε0, hv⟩ := hv
  refine hV.antisymm fun χ hχ => ?_
  obtain ⟨r, r0, r1, hr, hr₁⟩ := common_ball χ χ₁
  obtain ⟨r', le, r'1, hc⟩ := hY f C σ L J χ₀ E hf hJ hE hG χ₁ h₁ hE₁ r r0 r1 hr₁
  obtain ⟨M, a, ha, hVa⟩ := hcut r' (r0.trans_le le) r'1
  refine (hVa χ ⟨hχ, fun i => (hr i).trans le⟩).2 fun k => ?_
  refine hc (a k) (ha k) ⟨min ε r, lt_min ε0 r0, fun χ' hχ' hE' hn => ?_⟩ χ ⟨hχ, hr⟩
  have hb : χ' ∈ ball r := mem_ball_of_near hr₁ fun i => ((hn i).trans_le (min_le_right _ _)).le
  exact (hVa χ' ⟨hχ', fun i => (hb i).trans le⟩).1
    (hv χ' hχ' hE' fun i => (hn i).trans_le (min_le_left _ _)) k

end
end ArtinGaloisProofs.IdentityTheoremBalls

theorem ArtinGalois.PadicLogIdentityTheorem.identityTheoremOfConnectedness_holds : ArtinGalois.PadicLogIdentityTheorem.IdentityTheoremOfConnectedness := by
  unfold ArtinGalois.PadicLogIdentityTheorem.IdentityTheoremOfConnectedness
  exact fun h q _ => ⟨ArtinGaloisProofs.IdentityTheoremBalls.identity_theorem_of_connY (h q), ArtinGaloisProofs.IdentityTheoremBalls.idZS2 (h q)⟩
