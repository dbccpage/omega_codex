import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.NearlyEquivalentMembers
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.NearlyEquivalentFormsConductor
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyMemberCuspidalLift
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.FamilyCount

variable {k : Fld} [NumberField k] [IsCMField k]

theorem ell_of (sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (spanLoc : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hf : f.n = Tw.N) (hm : Tw.Member e t f) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sd)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (hl : ArtinGalois.Aut.Loc w f.φ σ) : ArtinGalois.EllipticPrimeRank.Ell e (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) := by
  obtain ⟨he, ϖ, ψ₀, β, φ', hϖ, hψ, hβ, ⟨s, c, hs⟩, hne, hlaw⟩ := hm.2.2.2.1 w hw
  have hsp := mem_space_of_sum_right_translates sphericalCuspFormTranslate_holds (member_sph hm) f.cusp s c hs
  have hopen : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    have : ((fixSub w φ' : Subgroup _) : Set _) = {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (cong_nhds (ϖ ^ e)) ?_)
    intro g hg
    exact cong_fix hϖ he ψ₀ β φ' hlaw g hg
  obtain ⟨a, ha, hact⟩ := spanLoc k f w σ (eigSub w φ' hne) (eigVal w φ') φ' hl hsp hne hopen
    (fun g hg h => eigVal_spec w φ' hne g hg h)
  have hell : ArtinGalois.EllipticPrimeRank.Ell e σ := ⟨he, ϖ, ψ₀, β, a, hϖ, hψ, hβ, ha, fun X g hg => by
    have hin : g ∈ eigSub w φ' hne := ⟨_, hlaw X g hg⟩
    rw [hact g hin, eigVal_eq w φ' hne g (hlaw X g hg)]⟩
  exact ell_cast hf σ hell

theorem aExp_d (ep : ArtinGalois.BaseChangeLemmaOfInputs.EllPar) (sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (spanLoc : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {Tw : Tower2 k}
    {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (v : RamanujanSelberg.Pl k) (hv : v ∈ Tw.Sd) :
    aExp f v ≤ Tw.N * e := by
  apply Nat.sInf_le
  intro a ε r hL V hV
  obtain ⟨σ, hl, hi⟩ := hV
  have hell := ell_of sphericalCuspFormTranslate_holds spanLoc (member_n hm) hm v hv σ hl
  have hf := member_n hm
  have ho : Odd Tw.N := Tw.odd
  obtain ⟨n1, p1, φ1, c1⟩ := f
  simp only at hf σ hl hi hell V ⊢
  subst hf
  exact aW_eq_mul_of_ell ep hL Tw.prime ho hell hi

theorem aExp_f (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (v : RamanujanSelberg.Pl k) (hv : v ∈ Tw.Sf) : aExp f v ≤ Tw.e₀ := by
  obtain ⟨ϖ, φ', hϖ, ⟨s, c, hs⟩, hne, hfix⟩ := (hm.2.2.2.2 v hv).1
  exact (tr.newform k f v Tw.e₀ (member_sph hm)).1
    ⟨ϖ, φ', hϖ, mem_space_of_sum_right_translates sphericalCuspFormTranslate_holds (member_sph hm) f.cusp s c hs, hne, hfix⟩

theorem cond_le (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (ep : ArtinGalois.BaseChangeLemmaOfInputs.EllPar) (sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate)
    (spanLoc : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) : cond f ≤ conductorBound Tw e := by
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
      (fun v hv => pow_le_pow_right₀ (one_le_q v) (aExp_d ep sphericalCuspFormTranslate_holds spanLoc hm v hv))
  have a2 : ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ aExp f v ≤ ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ Tw.e₀ :=
    Finset.prod_le_prod₀ (fun v _ => pow_nonneg (hq0 v) _)
      (fun v hv => pow_le_pow_right₀ (one_le_q v) (aExp_f tr sphericalCuspFormTranslate_holds hm v hv))
  have a3 : (0 : ℝ) ≤ ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ aExp f v := Finset.prod_nonneg fun v _ => pow_nonneg (hq0 v) _
  have a4 : (0 : ℝ) ≤ ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * e) := Finset.prod_nonneg fun v _ => pow_nonneg (hq0 v) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul a1 a2 a3 a4) (le_trans zero_le_one (one_le_qInf Tw))

theorem cond_near (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (np : ArtinGalois.BaseChangeIntermediate.NearPar) (f g : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ)
    (hg : ArtinGalois.Aut.Sph g.φ) (hfg : ArtinGalois.Pair.Near f g) : cond f = cond g := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  simp only [ArtinGaloisProofs.a12_b41.aExp_near tr np f g hf hg hfg, ArtinGaloisProofs.a12_b41.infinitesimalCharacter_eq_of_near tr np f g hf hg hfg]

theorem roots_of_sat (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (np : ArtinGalois.BaseChangeIntermediate.NearPar) (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ)
    (w : RamanujanSelberg.Pl k) (a : Multiset ℂ) (ha : RamanujanSelberg.Sat w f.φ a) : ArtinGalois.PW.roots f w = a := by
  obtain ⟨a', ε, r, hL⟩ := tr.llc.2.2.1
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.a12_b41.fam_ex tr hL f hs
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.BaseChangeGaloisConductor.exists_deg tr.llc (LocalCorrespondence.lf w) 1
  have h1 := ((np a' ε r hL k f φ hφ).2.1 w a ha).2 Φ (by simpa using hΦ)
  have hex : ∃ b, RamanujanSelberg.Sat w f.φ b := ⟨a, ha⟩
  unfold ArtinGalois.PW.roots
  rw [dif_pos hex]
  have h2 := ((np a' ε r hL k f φ hφ).2.1 w _ hex.choose_spec).2 Φ (by simpa using hΦ)
  exact h2.symm.trans h1

end ArtinGaloisProofs.FamilyMemberCuspidalLift
