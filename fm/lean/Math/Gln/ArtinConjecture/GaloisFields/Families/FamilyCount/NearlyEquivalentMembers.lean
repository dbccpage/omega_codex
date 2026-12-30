import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ConductorExponent
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

def qInf (Tw : Tower2 k) : ℝ := ∏ τ : k →+* ℂ, (((Tw.l τ).map (fun m : ℤ => (m : ℂ))).map (fun z => 1 + ‖z‖)).prod

theorem one_le_prod_one_add_norm (m : Multiset ℂ) : 1 ≤ (m.map (fun z => 1 + ‖z‖)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have : (1 : ℝ) ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
    nlinarith

theorem one_le_qInf (Tw : Tower2 k) : 1 ≤ qInf Tw := by
  unfold qInf
  calc (1 : ℝ) = ∏ _τ : k →+* ℂ, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun τ _ => one_le_prod_one_add_norm _)

def conductorBound (Tw : Tower2 k) (e : ℕ) : ℝ :=
  (∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * e)) * (∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ Tw.e₀) * qInf Tw

theorem one_le_qBd (Tw : Tower2 k) (e : ℕ) : 1 ≤ conductorBound Tw e := by
  unfold conductorBound
  have h1 : (1 : ℝ) ≤ ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * e) := by
    calc (1 : ℝ) = ∏ _v ∈ Tw.Sd, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun v _ => one_le_pow₀ (one_le_q v))
  have h2 : (1 : ℝ) ≤ ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ Tw.e₀ := by
    calc (1 : ℝ) = ∏ _v ∈ Tw.Sf, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun v _ => one_le_pow₀ (one_le_q v))
  have h3 := one_le_qInf Tw
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

theorem member_cond (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) : cond f ≤ conductorBound Tw e := by
  have tr := pr.tree
  have hfp : (∏ᶠ v, RamanujanSelberg.q v ^ aExp f v) = ∏ v ∈ Tw.S, RamanujanSelberg.q v ^ aExp f v := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra hn
    apply hv
    show RamanujanSelberg.q v ^ aExp f v = 1
    rw [member_aExp_out tr hm v hn, pow_zero]
  have hsplit : ∏ v ∈ Tw.S, RamanujanSelberg.q v ^ aExp f v =
      (∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ aExp f v) * ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ aExp f v :=
    Finset.prod_union Tw.disj
  have hinf : (∏ τ, ((formInfinitesimalCharacter f τ).map (fun z => 1 + ‖z‖)).prod) = qInf Tw := by
    unfold qInf
    exact Finset.prod_congr rfl fun τ _ => by rw [infinitesimalChar_of_member tr hm]
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond conductorBound
  rw [hfp, hsplit, hinf]
  have hq0 : ∀ v : RamanujanSelberg.Pl k, (0 : ℝ) ≤ RamanujanSelberg.q v := fun v => by unfold RamanujanSelberg.q; positivity
  have a1 : ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ aExp f v ≤ ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * e) :=
    Finset.prod_le_prod₀ (fun v _ => pow_nonneg (hq0 v) _)
      (fun v hv => pow_le_pow_right₀ (one_le_q v) (member_aExp_d pr hk hm v hv))
  have a2 : ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ aExp f v ≤ ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ Tw.e₀ :=
    Finset.prod_le_prod₀ (fun v _ => pow_nonneg (hq0 v) _)
      (fun v hv => pow_le_pow_right₀ (one_le_q v) (member_aExp_f pr hm v hv))
  have a3 : (0 : ℝ) ≤ ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ aExp f v := Finset.prod_nonneg fun v _ => pow_nonneg (hq0 v) _
  have a4 : (0 : ℝ) ≤ ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * e) := Finset.prod_nonneg fun v _ => pow_nonneg (hq0 v) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul a1 a2 a3 a4) (le_trans zero_le_one (one_le_qInf Tw))

theorem near_eq (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {e : ℕ} {t t' : Tw.Dat} {f f' : RamanujanSelberg.Form k}
    (hm : Tw.Member e t f) (hm' : Tw.Member e t' f') (hn : ArtinGalois.Pair.Near f f') : t = t' := by
  have tr := pr.tree
  obtain ⟨a, ε, r, hL⟩ := tr.llc.2.2.1
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex tr.comp hL (member_sph hm)
  have h1 := pr.nearPar a ε r hL k f φ hφ
  have hφ' := h1.1 f' (member_sph hm') hn
  have h2 := pr.nearPar a ε r hL k f' φ hφ'
  funext w
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.BaseChangeGaloisConductor.exists_deg tr.llc (LocalCorrespondence.lf w.1) 1
  have a1 := (h1.2.1 w.1 (t w) (hm.2.2.1 w)).2 Φ (by simpa using hΦ)
  have a2 := (h2.2.1 w.1 (t' w) (hm'.2.2.1 w)).2 Φ (by simpa using hΦ)
  exact a1.symm.trans a2

end ArtinGaloisProofs.FamilyCount
