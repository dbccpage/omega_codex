import Gln.ArtinConjecture.GaloisFields.Families.Counting.MassPigeonhole
import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.OftenStatement
import Gln.ArtinConjecture.GaloisFields.Assembly.InducedRepresentations.InducedFromBorel
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.oftenTrue
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

theorem often_of (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw)
    (hfin : ∀ e, (Tw.Floor e).Finite) (C : ℝ)
    (hC : ∀ e, {i : Fam Tw | i.1 = e}.Finite ∧ ({i : Fam Tw | i.1 = e}.ncard : ℝ) ≤ C * Tw.T e ^ ((Tw.N : ℝ) / 2))
    (δ : ℝ) (hδ : 0 < δ) (x₀ : ℝ)
    (hx : ∀ x ≥ x₀, ∃ e : ℕ, x ≤ e ∧ (e : ℝ) ≤ 2 * x ∧ δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) ≤
      {t ∈ Tw.Floor e | ArtinGalois.TwistedNonvanishingTowers₂.Good Tw.toTower T.Sig T.φd gc e t}.ncard)
    (hm : ∀ ε > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ i (t : Mem Tw i),
        c * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ) - ε) ≤ D.mass i t) :
    (worldOfWeightMass T Tw n gc D).Often := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨cm, hcm, hmass⟩ := hm (ε / 2) hε2
  have hQ : 1 < DeepPlaceNormProduct Tw := one_lt_Qd Tw
  have hlQ : 0 < Real.log (DeepPlaceNormProduct Tw) := Real.log_pos hQ
  have hC' : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK : 0 < δ * cm / max C 1 := by positivity
  refine ⟨max (x₀ * Real.log (DeepPlaceNormProduct Tw)) (max 0 (2 / ε * (-Real.log (δ * cm / max C 1)))), fun x hx' => ?_⟩
  have hxa : x₀ * Real.log (DeepPlaceNormProduct Tw) ≤ x := le_of_max_le_left hx'
  have hxb : 2 / ε * (-Real.log (δ * cm / max C 1)) ≤ x := (le_max_right _ _).trans (le_of_max_le_right hx')
  obtain ⟨e, he1, he2, hcount⟩ := hx (x / Real.log (DeepPlaceNormProduct Tw)) ((le_div_iff₀ hlQ).2 hxa)
  have hTe : Tw.T e = DeepPlaceNormProduct Tw ^ e := T_eq Tw e
  have hlog : Real.log (Tw.T e) = e * Real.log (DeepPlaceNormProduct Tw) := by rw [hTe, Real.log_pow]
  have hParameterPos : 0 < Tw.T e := by rw [hTe]; exact pow_pos (zero_lt_one.trans hQ) e
  have hGpos : 0 < {t ∈ Tw.Floor e | ArtinGalois.TwistedNonvanishingTowers₂.Good Tw.toTower T.Sig T.φd gc e t}.ncard := by
    have h0 : (0 : ℝ) < δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) := by positivity
    exact_mod_cast h0.trans_le hcount
  obtain ⟨hfam, hcnt⟩ := hC e
  have hB : ({i : Fam Tw | i.1 = e}.ncard : ℝ) ≤ max C 1 * Tw.T e ^ ((Tw.N : ℝ) / 2) :=
    hcnt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨i, hie, hi⟩ := pigeon hT Tw e _ (hfin e) _ hfam hB hGpos
  subst hie
  have hx1 : x ≤ Real.log (Tw.T i.1) := by
    rw [hlog]; exact (div_le_iff₀ hlQ).1 he1
  have hx2 : Real.log (Tw.T i.1) ≤ 2 * x := by
    rw [hlog]
    have h3 := mul_le_mul_of_nonneg_right he2 hlQ.le
    rwa [mul_assoc, div_mul_cancel₀ _ hlQ.ne'] at h3
  refine ⟨i, hx1, hx2, ?_⟩
  have hN1 : 1 ≤ Tw.N := Tw.prime.one_lt.le
  set Te := Tw.T i.1 with hTe_def
  set a : ℝ := ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) with ha
  set b : ℝ := ((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ) with hb
  set h : ℝ := (Tw.N : ℝ) / 2 with hh
  have hexp : a + (-b - ε / 2) = h + -(ε / 2) := by
    rw [ha, hb, hh]; push_cast [Nat.cast_sub hN1]; ring
  have hpow : Te ^ a * Te ^ (-b - ε / 2) = Te ^ h * Te ^ (-(ε / 2)) := by
    rw [← Real.rpow_add hParameterPos, ← Real.rpow_add hParameterPos, hexp]
  have hm0 : 0 ≤ cm * Te ^ (-b - ε / 2) := by positivity
  have hmi : ∀ τ : Mem Tw i, cm * Te ^ (-b - ε / 2) ≤ D.mass i τ := fun τ => hmass i τ
  have hfi : i.2.1.Finite := (hfin i.1).subset (fam_sub Tw i)
  have hsum := @sum_ge k _ _ Tw i hfi (fun t => ArtinGalois.TwistedNonvanishingTowers₂.Good Tw.toTower T.Sig T.φd gc i.1 t) (D.mass i) _ hm0 hmi
    ((worldOfWeightMass T Tw n gc D).fin i)
  set F : ℝ := ({t ∈ i.2.1 | ArtinGalois.TwistedNonvanishingTowers₂.Good Tw.toTower T.Sig T.φd gc i.1 t}.ncard : ℝ)
  set Eg := (worldOfWeightMass T Tw n gc D).TotalGoodMass i with hEg
  have hEg' : F * (cm * Te ^ (-b - ε / 2)) ≤ Eg := hsum
  have hTh : 0 < max C 1 * Te ^ h := by positivity
  have hmain : max C 1 * Te ^ h * (δ * cm / max C 1 * Te ^ (-(ε / 2))) ≤ max C 1 * Te ^ h * Eg := by
    calc max C 1 * Te ^ h * (δ * cm / max C 1 * Te ^ (-(ε / 2)))
        = δ * cm * (Te ^ h * Te ^ (-(ε / 2))) := by field_simp
      _ = δ * Te ^ a * (cm * Te ^ (-b - ε / 2)) := by rw [← hpow]; ring
      _ ≤ ({t ∈ Tw.Floor i.1 | ArtinGalois.TwistedNonvanishingTowers₂.Good Tw.toTower T.Sig T.φd gc i.1 t}.ncard : ℝ) * (cm * Te ^ (-b - ε / 2)) :=
          mul_le_mul_of_nonneg_right hcount hm0
      _ ≤ max C 1 * Te ^ h * F * (cm * Te ^ (-b - ε / 2)) := mul_le_mul_of_nonneg_right hi hm0
      _ = max C 1 * Te ^ h * (F * (cm * Te ^ (-b - ε / 2))) := by ring
      _ ≤ max C 1 * Te ^ h * Eg := mul_le_mul_of_nonneg_left hEg' hTh.le
  have hlow := le_of_mul_le_mul_left hmain hTh
  have h2 : -Real.log (δ * cm / max C 1) ≤ ε / 2 * x := by
    have h4 := mul_le_mul_of_nonneg_left hxb hε2.le
    rwa [← mul_assoc, show ε / 2 * (2 / ε) = 1 by field_simp, one_mul] at h4
  have hsmall : Te ^ (-(ε / 2)) ≤ δ * cm / max C 1 := by
    rw [Real.rpow_def_of_pos hParameterPos, ← Real.exp_log hK]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hx1 hε2.le]
  calc Te ^ (-ε) = Te ^ (-(ε / 2)) * Te ^ (-(ε / 2)) := by rw [← Real.rpow_add hParameterPos]; ring_nf
    _ ≤ δ * cm / max C 1 * Te ^ (-(ε / 2)) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ Eg := hlow

end ArtinGaloisProofs.oftenTrue

theorem ArtinGalois.OftenGoodConclusion.oftenTrueN2_holds : ArtinGalois.OftenGoodConclusion.OftenTrueN2 := by
  unfold ArtinGalois.OftenGoodConclusion.OftenTrueN2
  intro hT _ _ hA _ hFC
  unfold ArtinGalois.PW.OftenTrue
  intro k k' L K _ _ _ _ hS hb hH T N₀
  obtain ⟨N, hN, hNp, hg⟩ := hA k k' L K hS hb hH T (max N₀ 3)
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  obtain ⟨n, hn⟩ : Odd N := hNp.eq_two_or_odd'.resolve_left (by omega)
  refine ⟨n, by omega, fun g₀ => ?_⟩
  obtain ⟨Tw, hTwN, hgap, c, hc0, hcd, δ, hδ, x₀, hx⟩ := hg g₀
  obtain ⟨C, hC⟩ := hFC k (ArtinGaloisProofs.CMBaseFieldCondition.base_of_base' k hb) Tw
  refine ⟨Tw, c, by omega, hgap, hc0, hcd, fun D hm => ?_⟩
  exact ArtinGaloisProofs.oftenTrue.often_of hT T Tw n c D (fun e => (hC e).1) C (fun e => (hC e).2) δ hδ x₀ hx hm
