import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCount
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.WeightGaps
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.RealInequality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.EllipticComponent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.ConductorMonotone
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.LinkedForms
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open NumberField ArtinGalois.Data ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData DworkFamily.St

namespace ArtinGaloisProofs.B3low

theorem main (hcl : BaseFieldDataClaims) (hAD : AutomorphicFormsCorrespondence) (hRL : RecLoc) (hES : EllipticIsSupercuspidal) (hBA : UnramifiedSatakeCompatibility) (hSH : StepHodgeTateWeights)
    (hrec : RegularReciprocity.St.ReciprocityCompatibleEverywhere) (hcheb : CharactersWithLocalConditions.Chebotarev) (hE1 : ArtinGalois.EllipticPrimeRank.E1)
    (hbu : BreakUnit) (hB32 : LemmaB3_2) (hgl : GLCount2) (hff : FloorFin) : ArtinGalois.BEx.TheoremB0_2V := by
  intro p _ d1 d2 d3 κ hκ hdvd _
  obtain ⟨Sf, f₀, r₀, hB⟩ := hB32 p d1 d2 d3 κ hκ hdvd
  have hp : p.Prime := Fact.out
  obtain ⟨w₀, hw₀⟩ := exists_place_under_of_prime_mem (K := d2.k) p hp d3.o0.1 d3.o0.2
  obtain ⟨w₁, hw₁⟩ := exists_place_under_of_prime_mem (K := d2.k) p hp d3.o1.1 d3.o1.2
  obtain ⟨w₁', hconj⟩ := conj_exists w₁
  obtain ⟨e₀', C, hC⟩ := hgl p d1 d2 d3 κ Sf f₀ r₀ w₀ w₁ w₁' hκ hB hw₀ hw₁ hconj
  have he₀p : p ≤ max e₀' p := le_max_right _ _
  have hne : w₁ ≠ w₁' := fun h => not_self_conj d3 hconj d3.o1.1 d3.o1.2 hw₁.symm h.symm
  have hpw₁ : (p : 𝓞 d2.k) ∈ w₁.asIdeal := by
    rw [hw₁, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact d3.o1.2
  have hSd : ∀ w ∈ ({w₁, w₁'} : Finset (RamanujanSelberg.Pl d2.k)), ArtinGalois.FieldTowers.IsSplitPlace d2.k w ∧
      ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w' ∈ ({w₁, w₁'} : Finset (RamanujanSelberg.Pl d2.k)) := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨fun w' h => not_self_conj d3 h d3.o1.1 d3.o1.2 hw₁.symm,
        fun w' h => by rw [conj_unique h hconj]; simp⟩
    · rw [Finset.mem_singleton] at hw; subst hw
      exact ⟨fun w' h => by rw [conj_unique h (conj_symm hconj)]; exact hne,
        fun w' h => by rw [conj_unique h (conj_symm hconj)]; simp⟩
  have hSf : ∀ w ∈ Sf, ArtinGalois.FieldTowers.IsSplitPlace d2.k w ∧ ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w' ∈ Sf :=
    fun w hw => ⟨fun w' h => conjugatePlace_ne_of_split h (hB.split w hw), fun w' h => hB.conj w hw w' h⟩
  have hdisj : Disjoint ({w₁, w₁'} : Finset (RamanujanSelberg.Pl d2.k)) Sf := by
    rw [Finset.disjoint_left]
    intro w hw hwS
    apply hB.off w hwS
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hpw₁
    · rw [Finset.mem_singleton] at hw; subst hw; exact (natCast_mem_conj hconj p).1 hpw₁
  have hp7 : 7 ≤ p := d3.ge7
  have hκ2 : 2 ≤ κ := by
    have h1 := Nat.le_of_dvd hκ hdvd
    have h2 : 49 ≤ p ^ 2 := by nlinarith
    omega
  let Tw : ArtinGalois.FieldTowers.Tower2 d2.k :=
    { N := p
      odd := ⟨d3.b, d3.hb⟩
      l := fun _ => stepWeights d3.b κ
      card := fun _ => by rw [card_stepWeights, ← d3.hb]
      nodup := fun _ => nodup_stepWeights _ _ hκ
      conj := fun _ => (map_neg_stepWeights₂ _ _).symm
      Sd := {w₁, w₁'}
      Sf := Sf
      e₀ := max e₀' p
      ne := Finset.insert_nonempty _ _
      disj := hdisj
      splitD := hSd
      splitF := hSf
      prime := Fact.out
      gap2 := fun _ => le_abs_sub_of_mem_stepWeights _ _ 2 hκ2
      e0 := he₀p }
  obtain ⟨c1, C', hc1, hC', hE⟩ := hE1 p (by omega) (LocalCorrespondence.lf w₁)
  have hq1 : ((LocalCorrespondence.lf w₁).q : ℝ) = (p ^ 2 : ℝ) := by
    have : (LocalCorrespondence.lf w₁).q = p ^ 2 := (absNorm_eq_residueCard hw₁).trans d3.deg1
    rw [this]; push_cast; ring
  have hT : ∀ e : ℕ, Tw.T e = (p ^ 2 : ℝ) ^ e * (p ^ 2 : ℝ) ^ e := by
    intro e
    show ∏ w ∈ ({w₁, w₁'} : Finset (RamanujanSelberg.Pl d2.k)), RamanujanSelberg.q w ^ e = _
    rw [Finset.prod_pair hne]
    have h1 : RamanujanSelberg.q w₁ = (p ^ 2 : ℝ) := hq1
    have h2 : RamanujanSelberg.q w₁' = (p ^ 2 : ℝ) := by
      unfold RamanujanSelberg.q; rw [absNorm_conj hconj]; exact hq1
    rw [h1, h2]
  have hQ : (0 : ℝ) < (p ^ 2 : ℝ) := by
    have : (0:ℝ) < p := by exact_mod_cast hp.pos
    positivity
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨⟨ϖ, hϖ⟩, ⟨ψ₀, hψ₀⟩, ⟨β, hβ⟩⟩ := exists_choices w₁ p
  have hCpos : (0 : ℝ) < C := by
    obtain ⟨ι, _, φ, hφ, σ, t, -, -, hcnt⟩ := hC 2 ϖ ψ₀ β le_rfl hϖ hψ₀ hβ
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · rw [h0] at hcnt; simp at hcnt
    · exact_mod_cast h0
  refine ⟨Tw, rfl, fun _ => rfl, (p ^ 2 : ℝ) ^ (-(2 * (p : ℝ) ^ 2)) / (C * C'), ?_, 2, fun e he => ?_⟩
  · exact div_pos (Real.rpow_pos_of_pos hQ _) (mul_pos hCpos hC')
  obtain ⟨ι, _, φ, hφ, σ, t, hall, hinj, hcnt⟩ := hC e ϖ ψ₀ β he hϖ hψ₀ hβ
  let f : ι → RamanujanSelberg.Form d2.k := fun y => ⟨p, (Fact.out : p.Prime).pos, φ y, hφ y⟩
  let dat : ι → Tw.Dat := fun y w => t y w.1
  have hS : ∀ w : RamanujanSelberg.Pl d2.k, w ∉ Tw.S → w ∉ Sf ∧ w ≠ w₁ ∧ w ≠ w₁' := by
    intro w hw
    change w ∉ ({w₁, w₁'} : Finset (RamanujanSelberg.Pl d2.k)) ∪ Sf at hw
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨hw.2, hw.1.1, hw.1.2⟩
  have hlink : ∀ y, ∃ r : Rep p (f y).n, Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 (f y) r := by
    intro y
    obtain ⟨polarization_condition, hstep, -, -, hel1, hel1', -, hsf, hoff⟩ := hall y
    exact linked_of hRL hES hBA hSH hrec hcheb hbu d3 hκ hB hw₀ hw₁ hconj (φ y) (hφ y) e (t y) polarization_condition hstep hel1 hel1'
      (fun w hw => (hsf w hw).1) hoff
  have hmem : ∀ y, dat y ∈ {t ∈ Tw.Floor e | ∃ f, Tw.Member e t f ∧ ∃ r : Rep p f.n,
        Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 f r} := by
    intro y
    obtain ⟨polarization_condition, -, -, -, hel1, hel1', hwt, hsf, hoff⟩ := hall y
    have hM : Tw.Member e (dat y) (f y) := by
      refine ⟨⟨rfl, ⟨d3.b, d3.hb⟩, polarization_condition⟩, hwt, fun w => ?_, fun w hw => ?_, fun w hw => ⟨condLe_mono (hsf w hw).2 (le_max_left _ _), (hsf w hw).1⟩⟩
      · obtain ⟨h1, h2, h3⟩ := hS w.1 w.2
        exact (hoff w.1 h1 h2 h3).1
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hel1
        · rw [Finset.mem_singleton] at hw; subst hw; exact hel1'
    exact ⟨⟨f y, hM⟩, f y, hM, hlink y⟩
  have hdinj : Function.Injective dat := by
    intro y y' h
    apply hinj
    intro w h1 h2 h3
    have hw : w ∉ Tw.S := by
      change w ∉ ({w₁, w₁'} : Finset (RamanujanSelberg.Pl d2.k)) ∪ Sf
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨h2, h3⟩, h1⟩
    exact congrFun h ⟨w, hw⟩
  have hfin : {t ∈ Tw.Floor e | ∃ f, Tw.Member e t f ∧ ∃ r : Rep p f.n,
        Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 f r}.Finite :=
    (hff d2.k Tw e).subset (fun _ h => h.1)
  have hK : Fintype.card ι ≤ {t ∈ Tw.Floor e | ∃ f, Tw.Member e t f ∧ ∃ r : Rep p f.n,
        Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 f r}.ncard := by
    calc Fintype.card ι = (Set.range dat).ncard := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hdinj, Set.ncard_univ, Nat.card_eq_fintype_card]
      _ ≤ _ := Set.ncard_le_ncard (Set.range_subset_iff.2 hmem) hfin
  have hmult : ∀ y, (ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ y) : ℝ) ≤ C' * (p ^ 2 : ℝ) ^ ((e * p * (p - 1) / 2 : ℝ)) := by
    intro y
    have hm := (hall y).2.2.2.1
    have hell := ell_of_mult (x := LocalCorrespondence.lf w₁) (n := p) (σ := σ y) he hϖ hψ₀ hβ hm
    rcases (hE.1 e (σ y) hell).2 ϖ ψ₀ β hϖ hψ₀ hβ with h0 | ⟨-, hle⟩
    · exact absurd h0 hm
    · rw [hq1] at hle; exact hle
  have h2 : ((∑ y, ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ y) : ℕ) : ℝ) ≤ (Fintype.card ι : ℕ) * (C' * (p ^ 2 : ℝ) ^ ((e * p * (p - 1) / 2 : ℝ))) := by
    push_cast
    calc (∑ y, (ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ y) : ℝ)) ≤ ∑ _y : ι, C' * (p ^ 2 : ℝ) ^ ((e * p * (p - 1) / 2 : ℝ)) :=
          Finset.sum_le_sum fun y _ => hmult y
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h1 : (p ^ 2 : ℝ) ^ (p ^ 2 * (e - 2)) ≤ C * ((∑ y, ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ y) : ℕ) : ℝ) := by
    exact_mod_cast hcnt
  have := count_real (p ^ 2 : ℝ) hQ p e he C C' hC' _ _ h1 h2
  rw [hT]
  exact this.trans (by exact_mod_cast hK)

end ArtinGaloisProofs.B3low

theorem ArtinGalois.AutomorphyLiftingGlobalData.g_low_holds : ArtinGalois.AutomorphyLiftingGlobalData.G_low := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.G_low
  exact ArtinGaloisProofs.B3low.main
