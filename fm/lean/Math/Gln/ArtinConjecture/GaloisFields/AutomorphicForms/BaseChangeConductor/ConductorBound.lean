import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.FamilyConductorBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeConductor.RankBound
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.BaseChangeConductorBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par

theorem one_le_q (x : LocalCorrespondence.LF) : (1 : ℝ) ≤ x.q := by
  have h : x.q ≠ 0 := by
    unfold LocalCorrespondence.LF.q
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h

theorem one_le_X {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) : (1 : ℝ) ≤ Tw.X e := by
  unfold ArtinGalois.FieldTowers.Tower.X ArtinGalois.FieldTowers.Tower.T
  have hq : ∀ w ∈ Tw.Sd, (1 : ℝ) ≤ RamanujanSelberg.q w ^ e := by
    intro w _
    refine one_le_pow₀ ?_
    have h : Ideal.absNorm w.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact w.ne_bot
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  refine one_le_pow₀ ?_
  have := Finset.prod_le_prod₀ (s := Tw.Sd) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hq
  simpa using this

theorem tensor_conductor_le (hCT : ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {x : LocalCorrespondence.LF} {n m l : ℕ} (V : LocalCorrespondence.WD x n) (V' : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD x l) (h : V.IsTensorProductWD V' U) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U ≤ m * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V + n * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V' := by
  obtain rfl : l = n * m := h.1
  exact (hCT a ε r hL x n m V V' U h).1

theorem main (hW : ArtinGalois.FamilyConductorBounds.CondWF) (hF : ArtinGalois.FamilyConductorBounds.FixCondF) : ArtinGalois.FamilyConductorBounds.BCCondBd := by
  unfold ArtinGalois.FamilyConductorBounds.BCCondBd
  intro htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K _ _ _ _ hS T Tw hBF hd a ε r hL Bv hBv hBn hAE
  obtain ⟨κ, e₁, hκ⟩ := hW ⟨hSubgroupTreeOfCharts, hMain, hGW, hMS, hCT, hE2, hA12⟩ k k' L K hS T Tw hBF hd a ε r hL
  obtain ⟨C, hC⟩ := hF a ε r hL K Bv hBv
  refine ⟨max κ 1 ^ Bv.n * max C 1 ^ Tw.N, Tw.N * Bv.n, e₁, fun e he t ht SK m c η SKp hc hbc hη _ Φ _ _ =>
    ⟨rank_half hS Tw e t ht SK m c η r Bv hc hbc (fun i => (hη i).2), fun S => ?_⟩⟩
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  choose φ ψ ψ' hφ hψ hD hT using fun i => (hη i).2
  have hterm : ∀ i u, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin u) ≤
      (((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u)) ^ Bv.n *
        (((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((ψ' i).fin u)) ^ (SK.f (c i)).n := by
    intro i u
    have h1 := tensor_conductor_le hCT hL ((φ i).fin u) ((ψ' i).fin u) ((η i).fin u) ((hT i).1 u)
    have en1 : (ψ' i).n = Bv.n := ((hψ i).1.trans (hD i).1).symm
    have en2 : (φ i).n = (SK.f (c i)).n := (hφ i).1.symm
    generalize ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u) = A at h1 ⊢
    generalize ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((ψ' i).fin u) = B at h1 ⊢
    rw [en1, en2] at h1
    calc _ ≤ ((LocalCorrespondence.lf u).q : ℝ) ^ (Bv.n * A + (SK.f (c i)).n * B) := pow_le_pow_right₀ (one_le_q _) h1
      _ = _ := by rw [pow_add, mul_comm Bv.n, mul_comm (SK.f (c i)).n, pow_mul, pow_mul]
  have hq0 : ∀ u : RamanujanSelberg.Pl K, (0 : ℝ) ≤ ((LocalCorrespondence.lf u).q : ℝ) := fun u => Nat.cast_nonneg _
  have hA := hκ e he t ht SK hbc m c φ hc hφ S
  have hA0 : (0 : ℝ) ≤ ∏ i, ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun u _ => pow_nonneg (hq0 u) _
  have hX := one_le_X Tw e
  have hB : ∀ i, (∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((ψ' i).fin u)) ^ (SK.f (c i)).n ≤
      max C 1 ^ (SK.f (c i)).n := fun i =>
    pow_le_pow_left₀ (Finset.prod_nonneg fun u _ => pow_nonneg (hq0 u) _)
      ((hC (ψ i) (ψ' i) (hψ i) (hD i) S).trans (le_max_left _ _)) _
  have hsum := (sum_comp_injective_le_sum SK m c hc (fun j => (SK.f j).n)).trans (rank_sum hS Tw e t ht SK hbc).le
  have hexp : Module.finrank k K * Bv.n ≤ T.d * Module.finrank ℚ k := by
    have : 1 ≤ Module.finrank ℚ k := Module.finrank_pos
    unfold ArtinGalois.TwistedNonvanishingTowers₂.Twist.d
    rw [hBn]
    exact Nat.le_mul_of_pos_right _ this
  calc ∏ i, ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin u)
      ≤ ∏ i, ∏ u ∈ S, ((((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u)) ^ Bv.n *
        (((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((ψ' i).fin u)) ^ (SK.f (c i)).n) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun u _ => pow_nonneg (hq0 u) _)
          fun i _ => Finset.prod_le_prod₀ (fun u _ => pow_nonneg (hq0 u) _) fun u _ => hterm i u
    _ = (∏ i, ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u)) ^ Bv.n *
        ∏ i, (∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((ψ' i).fin u)) ^ (SK.f (c i)).n := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ (max κ 1 * Tw.X e ^ Module.finrank k K) ^ Bv.n * ∏ i, max C 1 ^ (SK.f (c i)).n := by
      refine mul_le_mul (pow_le_pow_left₀ hA0 (hA.trans ?_) _)
        (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (Finset.prod_nonneg fun u _ => pow_nonneg (hq0 u) _) _)
          fun i _ => hB i) (Finset.prod_nonneg fun i _ => pow_nonneg
            (Finset.prod_nonneg fun u _ => pow_nonneg (hq0 u) _) _)
        (pow_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
          (pow_nonneg (le_trans zero_le_one hX) _)) _)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_trans zero_le_one hX) _)
    _ ≤ (max κ 1 ^ Bv.n * max C 1 ^ Tw.N) * Tw.X e ^ (T.d * Module.finrank ℚ k) := by
      rw [Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul]
      have h1 : max C 1 ^ (∑ i, (SK.f (c i)).n) ≤ max C 1 ^ Tw.N := pow_le_pow_right₀ (le_max_right _ _) hsum
      have h2 : Tw.X e ^ (Module.finrank k K * Bv.n) ≤ Tw.X e ^ (T.d * Module.finrank ℚ k) :=
        pow_le_pow_right₀ hX hexp
      have p1 : (0 : ℝ) ≤ max κ 1 ^ Bv.n := pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
      have p2 : (0 : ℝ) ≤ max C 1 ^ (∑ i, (SK.f (c i)).n) := pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
      have p3 : (0 : ℝ) ≤ Tw.X e ^ (Module.finrank k K * Bv.n) := pow_nonneg (le_trans zero_le_one hX) _
      calc max κ 1 ^ Bv.n * Tw.X e ^ (Module.finrank k K * Bv.n) * max C 1 ^ (∑ i, (SK.f (c i)).n)
          ≤ max κ 1 ^ Bv.n * Tw.X e ^ (T.d * Module.finrank ℚ k) * max C 1 ^ Tw.N :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 p1) h1 p2 (mul_nonneg p1 (le_trans p3 h2))
        _ = _ := by ring

end ArtinGaloisProofs.BaseChangeConductorBound
