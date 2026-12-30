import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.AbelianRestriction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterLocalExtension
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL
open LocalCorrespondence (lf WD)

theorem isSum_two {x : LocalCorrespondence.LF} {n : ℕ} {d : Bool → ℕ} {V : ∀ b, WD x (d b)} {s : Bool → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) : WD.IsSum (fun i : Fin 2 => V (finTwoEquiv i)) (fun i => s (finTwoEquiv i)) U := by
  obtain ⟨hn, j, hs, hj⟩ := h
  refine ⟨by rw [hn]; exact (Fintype.sum_equiv finTwoEquiv _ _ fun _ => rfl).symm, fun i => j (finTwoEquiv i), ?_,
    fun i => hj _⟩
  rw [← hs]
  exact finTwoEquiv.iSup_comp (g := fun b => LinearMap.range (j b).mulVecLin)

section fam
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F]

theorem add_tr (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {φ ψ η : Fam F} (h : Add φ ψ η) (v : RamanujanSelberg.Pl F) :
    (η.fin v).tr = (φ.fin v).tr + (ψ.fin v).tr := by
  have := (hR.2.2.1 (lf v) 2 η.n _ _ _ (η.fin v) (isSum_two (h.1 v))).2
  rw [this, Fin.sum_univ_two]
  funext w
  simp [finTwoEquiv, LocalCorrespondence.LF.nrm, add_comm]
  all_goals (first | (simp_all; done) | measurability | linarith | (push_cast; ring1) | (field_simp; done) | (field_simp; ring1) | (simp; ring1) | (norm_cast; done) | (congr 2; done) | (congr!; done) | (ext; rfl) | (funext; simp; done) | (dsimp only; rfl) | cat_disch | tauto | grind | aesop | with_unfolding_all rfl)

theorem poly_add (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {φ ψ η : Fam F} (h : Add φ ψ η) (hφ : Poly φ) (hψ : Poly ψ) : Poly η := by
  obtain ⟨B1, h1⟩ := hφ
  obtain ⟨B2, h2⟩ := hψ
  refine ⟨max B1 B2, ?_⟩
  have hn := (hR.2.1 F φ ψ η).2 h
  filter_upwards [h1, h2] with v hv1 hv2 w
  rw [add_tr hR h v, hn]
  have hq : (1 : ℝ) ≤ RamanujanSelberg.q v := (ArtinGaloisProofs.e_adj.one_lt_residueCard₁₈ v).le
  have e1 : RamanujanSelberg.q v ^ (B1 * |(LocalCorrespondence.LF.deg w : ℝ)|) ≤ RamanujanSelberg.q v ^ (max B1 B2 * |(LocalCorrespondence.LF.deg w : ℝ)|) :=
    Real.rpow_le_rpow_of_exponent_le hq (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have e2 : RamanujanSelberg.q v ^ (B2 * |(LocalCorrespondence.LF.deg w : ℝ)|) ≤ RamanujanSelberg.q v ^ (max B1 B2 * |(LocalCorrespondence.LF.deg w : ℝ)|) :=
    Real.rpow_le_rpow_of_exponent_le hq (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  calc ‖(φ.fin v).tr w + (ψ.fin v).tr w‖ ≤ ‖(φ.fin v).tr w‖ + ‖(ψ.fin v).tr w‖ := norm_add_le _ _
    _ ≤ φ.n * RamanujanSelberg.q v ^ (B1 * |(LocalCorrespondence.LF.deg w : ℝ)|) + ψ.n * RamanujanSelberg.q v ^ (B2 * |(LocalCorrespondence.LF.deg w : ℝ)|) :=
        add_le_add (hv1 w) (hv2 w)
    _ ≤ φ.n * RamanujanSelberg.q v ^ (max B1 B2 * |(LocalCorrespondence.LF.deg w : ℝ)|) + ψ.n * RamanujanSelberg.q v ^ (max B1 B2 * |(LocalCorrespondence.LF.deg w : ℝ)|) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
    _ = ((φ.n + ψ.n : ℕ) : ℝ) * RamanujanSelberg.q v ^ (max B1 B2 * |(LocalCorrespondence.LF.deg w : ℝ)|) := by push_cast; ring

theorem poly_char (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hOE : OpsEx) (hOK : OpsKeep) (hNP : NearPar) (hSm : SmallSum)
    {χ : RamanujanSelberg.Form F} {c : Fam F} (hc : OfForm r χ c) : Poly c := by
  obtain ⟨h1, -, -, g, hg, hnear, -⟩ := hNP a ε r hL F χ c hc
  have hs : OfSum r (single g) c := ((hOE a ε r hL F F).2.2.2.2.2 g c).2 (h1 g hg hnear)
  have hsm := hSm a ε r hL F (single g) c ⟨fun _ => rfl, fun _ => hg⟩ hs
  exact ((hOK a ε r hL F F).2.2.2.2.1 c c).2.2 hsm

theorem fun_add (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hOE : OpsEx) (hOK : OpsKeep) (hOP : OpsProj)
    (hOF : FunctionalEquationOperations₂) (hNP : NearPar) (hSm : SmallSum) {φ ψ η : Fam F} (hA : Add φ ψ η)
    (hφ : Functional ε r φ) (hψ : Functional ε r ψ) (pφ : Poly φ) (pψ : Poly ψ) : Functional ε r η := by
  rintro η' ⟨χ, c, hχ1, hc, hT⟩
  obtain ⟨φ', hφ'⟩ := ((hOE a ε r hL F F).1 φ c).1
  obtain ⟨ψ', hψ'⟩ := ((hOE a ε r hL F F).1 ψ c).1
  have hA' : Add φ' ψ' η' := (hOP F F).2.2.2.1 φ ψ η c φ' ψ' η' hA hφ' hψ' hT
  have pc : Poly c := poly_char hL hOE hOK hNP hSm hc
  have pφ' := ((hOK a ε r hL F F).2.2.1 φ c φ' hφ').2.1 pφ pc
  have pψ' := ((hOK a ε r hL F F).2.2.1 ψ c ψ' hψ').2.1 pψ pc
  have pη' := ((hOK a ε r hL F F).2.2.1 η c η' hT).2.1 (poly_add hR hA pφ pψ) pc
  have fφ' := hφ φ' ⟨χ, c, hχ1, hc, hφ'⟩
  have fψ' := hψ ψ' ⟨χ, c, hχ1, hc, hψ'⟩
  refine (hOF a ε r hL F F).1 2 0 η' ![φ', ψ'] Fin.elim0 ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩ pη'
    (fun i => by fin_cases i <;> simp [pφ', pψ', fφ', fψ']) (fun j => j.elim0)
  · rw [Fintype.sum_option, Fin.sum_univ_two]
    simp only [Option.elim, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [add_tr hR hA' v]; rfl
  · rw [Fintype.sum_option, Fin.sum_univ_two]
    simp only [Option.elim, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [hA'.2.1 w hw]; rfl
  · rw [Fintype.sum_option, Fin.sum_univ_two]
    simp only [Option.elim, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [hA'.2.2 w hw]; rfl

theorem fold (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hOE : OpsEx) (hOK : OpsKeep) (hOP : OpsProj)
    (hOF : FunctionalEquationOperations₂) (hNP : NearPar) (hSm : SmallSum) : ∀ (k : ℕ) (ψ : Fin (k + 1) → Fam F),
    (∀ i, Functional ε r (ψ i) ∧ Poly (ψ i) ∧ HasAutomorphicDeterminant r (ψ i)) →
    ∃ η : Fam F, Functional ε r η ∧ Poly η ∧ HasAutomorphicDeterminant r η ∧ ∀ v, (η.fin v).tr = ∑ i, ((ψ i).fin v).tr := by
  intro k
  induction k with
  | zero => intro ψ h; exact ⟨ψ 0, (h 0).1, (h 0).2.1, (h 0).2.2, fun v => by simp⟩
  | succ k ih =>
    intro ψ h
    obtain ⟨η₀, f0, p0, d0, t0⟩ := ih (fun i => ψ i.castSucc) fun i => h _
    obtain ⟨η, hA⟩ := ((hOE a ε r hL F F).1 η₀ (ψ (Fin.last _))).2.2.1
    refine ⟨η, fun_add hL hR hOE hOK hOP hOF hNP hSm hA f0 (h _).1 p0 (h _).2.1, poly_add hR hA p0 (h _).2.1,
      ((hOK a ε r hL F F).2.2.2.1 _ _ _ hA).1 d0 (h _).2.2, fun v => ?_⟩
    rw [add_tr hR hA v, t0 v]
    conv_rhs => rw [Fin.sum_univ_castSucc]
end fam
end ArtinGaloisProofs.AbelianParameterLocalExtension
