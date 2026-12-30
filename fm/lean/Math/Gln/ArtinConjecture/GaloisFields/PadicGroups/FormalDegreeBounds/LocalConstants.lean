import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.MemberComponents
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.FixedVector
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

def SupercuspidalSchurConstantBound : Prop := ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k]
  [Algebra F k] (G : Glob F k) (Q : QS G) (m e₀ : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∃ c C : ℝ, 0 < c ∧ ∀ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.SC → (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) →
    WeilDeligneDictionary.fixed σ₁ e₀ ≠ ⊥ → σ₁.IsDual σ₂ → ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 →
    ∀ b : ℝ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b → c ≤ b ∧ b ≤ C

section
variable {k : Fld} [NumberField k] [IsCMField k]

def lo (Tw : Tower2 k) (n : ℕ) (v : (places k).V) (e : ℕ) : ℝ :=
  if v.1 ∈ Tw.Sd then RamanujanSelberg.q v.1 ^ (-((e * (2 * n + 1) * (2 * n) : ℕ) / 2 : ℝ)) else 1

theorem lo_nonneg (Tw : Tower2 k) (n : ℕ) (v : (places k).V) (e : ℕ) : 0 ≤ lo Tw n v e := by
  unfold lo
  split_ifs
  · exact Real.rpow_nonneg (q_nonneg _) _
  · exact zero_le_one

theorem residueCard_splitDatum_eq (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) :
    (((g.Qs v h).x.q : ℕ) : ℝ) = RamanujanSelberg.q v.1 := by
  have e1 : (((g.Qs v h).x.q : ℕ) : ℝ) = RamanujanSelberg.q (g.Qs v h).w := rfl
  rw [e1, (g.hs v h).1]

theorem fixed_of_member (hSphericalCuspFormTranslate : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sf) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n)
    (hl : ArtinGalois.Aut.Loc w f.φ σ) : WeilDeligneDictionary.fixed σ Tw.e₀ ≠ ⊥ := by
  obtain ⟨ϖ, φ', hϖ, ⟨s, c, hs⟩, hne, hfix⟩ := (hm.2.2.2.2 w hw).1
  have hsp := ArtinGaloisProofs.FamilyCount.mem_space_of_sum_right_translates hSphericalCuspFormTranslate (ArtinGaloisProofs.FamilyCount.member_sph hm) f.cusp s c hs
  have hcond : ∀ g : GL (Fin f.n) (w.adicCompletion k), g ∈ RamanujanSelberg.KO w f.n →
      (∀ i j : Fin f.n, i.val + 1 = f.n → Valued.v (g.val i j - (1 : Matrix (Fin f.n) (Fin f.n) _) i j) ≤
        Valued.v (ϖ.val ^ Tw.e₀)) → g ∈ ArtinGaloisProofs.FamilyCount.fixSub w φ' := by
    intro g hg hc h
    refine hfix g hg (fun i j hi => ?_) h
    have := hc i j hi
    rw [Matrix.one_apply] at this
    by_cases hij : i = j
    · subst hij; simpa using this
    · rw [if_neg hij] at this; rw [if_neg (fun h => hij h.symm)]; exact this
  have hopen : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    have : ((ArtinGaloisProofs.FamilyCount.fixSub w φ' : Subgroup _) : Set _) = {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset (ArtinGaloisProofs.FamilyCount.cong_nhds (ϖ ^ (Tw.e₀ + 1))) ?_)
    intro g hg
    have hv1 : Valued.v (((ϖ ^ (Tw.e₀ + 1) : (w.adicCompletion k)ˣ)) : w.adicCompletion k) < 1 := by
      rw [Units.val_pow_eq_pow_val, ArtinGaloisProofs.FamilyCount.v_unif_pow hϖ, ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.2 (by omega)
    have hv2 : Valued.v (((ϖ ^ (Tw.e₀ + 1) : (w.adicCompletion k)ˣ)) : w.adicCompletion k) ≤
        Valued.v (ϖ.val ^ Tw.e₀) := by
      rw [Units.val_pow_eq_pow_val, ArtinGaloisProofs.FamilyCount.v_unif_pow hϖ, ArtinGaloisProofs.FamilyCount.v_unif_pow hϖ]
      exact WithZero.exp_le_exp.2 (by omega)
    exact hcond g (ArtinGaloisProofs.FamilyCount.mem_maximalCompact_of_close_to_one g fun i j => (hg i j).trans_lt hv1)
      (fun i j _ => (hg i j).trans hv2)
  obtain ⟨a, ha, hact⟩ := hSL k f w σ (ArtinGaloisProofs.FamilyCount.fixSub w φ') (fun _ => 1) φ' hl hsp hne hopen
    (fun g hg h => by rw [one_mul]; exact hg h)
  intro hbot
  apply ha
  have ha' : a ∈ WeilDeligneDictionary.fixed σ Tw.e₀ := by
    unfold WeilDeligneDictionary.fixed
    simp only [Submodule.mem_iInf]
    intro kk hk
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    have := hact kk (hcond kk hk.1 (fun i j hi => ArtinGaloisProofs.FamilyCount.val_le_of_norm hϖ Tw.e₀ (hk.2 i j hi)))
    rw [one_smul] at this
    exact this
  rw [hbot] at ha'
  exact (Submodule.mem_bot ℂ).1 ha'

theorem consts_v2 (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS) (hTr : Tree) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hSphericalCuspFormTranslate : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate)
    (hEP : ArtinGalois.BaseChangeLemmaOfInputs.EllPar) (hSCF : ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform) (hSf : SupercuspidalSchurConstantBound) (hLoc : LocalWhittakerBounds₂)
    (g : GlobalChoices k) (Tw : Tower2 k) (n : ℕ) (hN : Tw.N = 2 * n + 1) (v : (places k).V) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (h : (places k).split v), v ∈ PlacesOfRealSubfield Tw → ∀ (e : ℕ) (t : Tw.Dat)
      (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ), Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
      ∀ σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ →
      ∀ W₁ ∈ σ₁.Wh (g.Qs v h).D.ψ, ∀ W₂ ∈ σ₂.Wh (g.Qs v h).D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 →
      ∀ b : ℝ, (g.Qs v h).Bv ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b → c * lo Tw n v e ≤ b ∧ b ≤ C * lo Tw n v e := by
  by_cases hs : (places k).split v
  · have hQ := g.hs v hs
    by_cases hd : v.1 ∈ Tw.Sd
    · have hodd : Odd (2 * n + 1) := odd_two_mul_add_one n
      obtain ⟨c, C, hc, hC, hbd⟩ := inverseFormalDegree_bound_deepPlace hSch (hLoc.deep _ _) g.G (g.Qs v hs) (2 * n) hodd hQ.2.1 hQ.2.2.1
      refine ⟨c, C, hc, hC, fun h hv e t φ hφ hm σ₁ σ₂ hL hdu W₁ hW₁ W₂ hW₂ h1 h2 b hb => ?_⟩
      have hw : (g.Qs v h).w ∈ Tw.Sd := by rw [(g.hs v h).1]; exact hd
      have hwS : (g.Qs v h).w ∈ Tw.S := Finset.mem_union_left _ hw
      have hSC := sc_of_member hTr hSL hSphericalCuspFormTranslate hEP hm _ hwS σ₁ hL
      obtain ⟨ω, hω, hωu⟩ := exists_unitary_centralCharacter_component (⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ : RamanujanSelberg.Form k) _ σ₁ hL
      have hE := ell_of_member hSL hSphericalCuspFormTranslate hm _ hw σ₁ hL
      have hG1 : σ₁.Generic := generic_of_whittaker_ne_zero₂ σ₁ _ (g.Qs v h).D.cont (g.Qs v h).D.ne W₁ hW₁
        (fun h0 => by rw [h0] at h1; exact zero_ne_one h1)
      have hG2 : σ₂.Generic := generic_of_whittaker_ne_zero₂ σ₂ _ (inv_cont _ (g.Qs v h).D.cont) (inv_ne _ (g.Qs v h).D.ne) W₂ hW₂
        (fun h0 => by rw [h0] at h2; exact zero_ne_one h2)
      have hb' := hbd e σ₁ σ₂ ω⁻¹ hE hSC hdu ⟨ω, hω, hωu⟩ hG1 hG2 (centralCharacter_dual_inv hdu hω) W₁ hW₁ W₂ hW₂ h1 h2 b hb
      unfold lo
      rw [if_pos hd, ← residueCard_splitDatum_eq g v h]
      exact hb'
    · by_cases hf : v.1 ∈ Tw.Sf
      · obtain ⟨c, C, hc, hbd⟩ := hSf hSch hSCF (maximalRealSubfield k) k g.G (g.Qs v hs) (2 * n) Tw.e₀ hQ.2.1 hQ.2.2.1
        refine ⟨c, max C 1, hc, lt_max_of_lt_right one_pos,
          fun h hv e t φ hφ hm σ₁ σ₂ hL hdu W₁ hW₁ W₂ hW₂ h1 h2 b hb => ?_⟩
        have hw : (g.Qs v h).w ∈ Tw.Sf := by rw [(g.hs v h).1]; exact hf
        have hwS : (g.Qs v h).w ∈ Tw.S := Finset.mem_union_right _ hw
        have hSC := sc_of_member hTr hSL hSphericalCuspFormTranslate hEP hm _ hwS σ₁ hL
        obtain ⟨ω, hω, hωu⟩ := exists_unitary_centralCharacter_component (⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ : RamanujanSelberg.Form k) _ σ₁ hL
        have hfx := fixed_of_member hSphericalCuspFormTranslate hSL hm _ hw σ₁ hL
        have hb' := hbd σ₁ σ₂ hSC ⟨ω, hω, hωu⟩ hfx hdu W₁ hW₁ W₂ hW₂ h1 h2 b hb
        unfold lo
        rw [if_neg hd, mul_one, mul_one]
        exact ⟨hb'.1, hb'.2.trans (le_max_left _ _)⟩
      · refine ⟨1, 1, one_pos, one_pos, fun h hv => ?_⟩
        exfalso
        unfold PlacesOfRealSubfield at hv
        rcases Finset.mem_union.1 (Finset.mem_subtype.1 hv) with h' | h'
        · exact hd h'
        · exact hf h'
  · exact ⟨1, 1, one_pos, one_pos, fun h => absurd h hs⟩
end

end ArtinGaloisProofs.SplitPlacesMass
