import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.AlexanderWhitney.BaseCase
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.AlexanderWhitneyInduction
open ArtinGalois.Z ArtinGalois.StokesWedgeAlexanderWhitney

theorem step (hS : StokesStraightSimplex) (hW : WedgeLeibnizRule) (hR : RadialHomotopyFormula) (q' r : ℕ) (ih : P q' r) : P q' (r + 1) := by
  intro E V W F _ _ _ _ _ _ _ _ _ _ _ _ B s ho hc
  obtain ⟨Tr, tloc, tnat, tzero, tadd, tid⟩ := ih E V W F B s ho hc
  have hA : ∀ (η : E → E [⋀^Fin (r + 1)]→L[ℝ] W) (p : E), ∃ α : E → E [⋀^Fin r]→L[ℝ] W, Good s η → p ∈ s →
      ContDiffOn ℝ ∞ α s ∧
      (∀ x ∈ s, ∀ v, α x v = ∫ t in (0 : ℝ)..1, t ^ r • η (p + t • (x - p)) (Fin.cons (x - p) v)) ∧
      ∀ x ∈ s, extDeriv α x = η x := by
    intro η p
    by_cases h : Good s η ∧ p ∈ s
    · obtain ⟨α, h1, h2, h3⟩ := hR E W s ho hc r η h.1 p h.2
      exact ⟨α, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose al hal using hA
  have gθ : ∀ η, Good s η → ∀ a ∈ s, ∀ b ∈ s, Good s (fun x => al η b x - al η a x) := fun η hη a ha b hb =>
    good_sub ho (hal η b hη hb).1 (hal η a hη ha).1
      (fun x hx => by rw [(hal η b hη hb).2.2 x hx, (hal η a hη ha).2.2 x hx])
  have gint : ∀ β : E → E [⋀^Fin q']→L[ℝ] V, Good s β → ∀ γ : E → E [⋀^Fin r]→L[ℝ] W, ContDiffOn ℝ ∞ γ s →
      ∀ z : Fin (q' + r + 1) → E, (∀ i, z i ∈ s) →
      IntegrableOn (fun t => gw B (β (associatedPoint z t)) (γ (associatedPoint z t)) (fun i => z i.succ - z 0))
        (Setup.simp (q' + r)) := by
    intro β hβ γ hγ z hz
    obtain ⟨om, hom1, hom2, -⟩ := hW E V W F B q' r s ho β γ hβ.1 hγ
    simp_rw [← hom2]
    exact intg hc hom1.continuousOn z hz _
  refine ⟨TT B Tr al, ?_, ?_, fun h => absurd h (Nat.succ_ne_zero r), ?_, ?_⟩
  · rintro β η (z : Fin (q' + r + 1) → E) hβ hη (hz : ∀ i, z i ∈ s) h0
    have hKs := hull_sub hc hz
    have hal0 : ∀ i, ∀ x ∈ convexHull ℝ (range z), al η (z i) x = 0 := fun i x hx =>
      rad_zero_on (hal η (z i) hη (hz i)).2.1 (convex_convexHull ℝ _) hKs
        (subset_convexHull ℝ _ (mem_range_self i)) h0 hx
    have e1 : wedgeSimplexIntegral B β (al η (z 0)) z = 0 := by
      unfold wedgeSimplexIntegral
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      rw [hal0 0 _ (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull ht), bilinearWedge_zero_right]
    have e2 : Tr β (fun x => al η (z 1) x - al η (z 0) x) (z ∘ Fin.succ) = 0 := by
      refine tloc β _ _ hβ (gθ η hη _ (hz 0) _ (hz 1)) (fun i => hz _) fun x hx => ?_
      have hx' : x ∈ convexHull ℝ (range z) := convexHull_mono (range_comp_subset_range _ _) hx
      rw [hal0 1 x hx', hal0 0 x hx', sub_zero]
    simp only [TT, e1, e2, add_zero, smul_zero]
  · rintro β β' η η' A Mv Mw hβ hβ' hη hη' hA hβA hηA hB (z : Fin (q' + r + 1) → E) (hz : ∀ i, z i ∈ s)
    have aln : ∀ p ∈ s, ∀ x ∈ s, ∀ v, al η' (A p) (A x) (fun i => A (v i)) = Mw (al η p x v) := by
      intro p hp x hx v
      rw [(hal η' (A p) hη' (hA p hp)).2.1 _ (hA x hx), (hal η p hη hp).2.1 x hx,
        ← Mw.intervalIntegral_comp_comm (intervalIntegrable_radial_integrand hc hη.1.continuousOn hp hx v)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have e : A p + t • (A x - A p) = A (p + t • (x - p)) := by simp [map_add, map_smul, map_sub]
      have e2 : (Fin.cons (A x - A p) (fun i => A (v i)) : Fin (r + 1) → E) =
          fun i => A ((Fin.cons (x - p) v : Fin (r + 1) → E) i) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [map_sub]
      rw [e, e2, hηA _ (hc.add_smul_sub_mem hp hx ht) (Fin.cons (x - p) v), map_smul]
    have e1 : wedgeSimplexIntegral B β' (al η' (A (z 0))) (fun i => A (z i)) = wedgeSimplexIntegral B β (al η (z 0)) z := by
      unfold wedgeSimplexIntegral
      refine setIntegral_congr_fun (simp_meas _) fun t ht => ?_
      have hg : associatedPoint (fun i => A (z i)) t = A (associatedPoint z t) := by simp [associatedPoint, map_add, map_sum, map_smul, map_sub]
      have hw : (fun i : Fin (q' + r) => A (z i.succ) - A (z 0)) = fun i => A (z i.succ - z 0) := by funext i; simp
      simp only [hg, hw]
      exact wedge_naturality B A Mv Mw hB _ _ _ _ (hβA _ (gpt_mem_of_convex hc hz ht)) (aln _ (hz 0) _ (gpt_mem_of_convex hc hz ht)) _
    have e2 : Tr β' (fun x => al η' (A (z 1)) x - al η' (A (z 0)) x) ((fun i => A (z i)) ∘ Fin.succ) =
        Tr β (fun x => al η (z 1) x - al η (z 0) x) (z ∘ Fin.succ) := by
      refine tnat β β' _ _ A Mv Mw hβ hβ' (gθ η hη _ (hz 0) _ (hz 1))
        (gθ η' hη' _ (hA _ (hz 0)) _ (hA _ (hz 1))) hA hβA ?_ hB (z ∘ Fin.succ) (fun i => hz _)
      intro x hx v
      simp only [ContinuousAlternatingMap.sub_apply]
      rw [aln _ (hz 1) x hx, aln _ (hz 0) x hx, map_sub]
    show TT B Tr al β' η' (fun i : Fin (q' + r + 1) => A (z i)) = TT B Tr al β η z
    unfold TT
    rw [e1, e2]
  · rintro β η₁ η₂ (z : Fin (q' + r + 1) → E) hβ h1 h2 (hz : ∀ i, z i ∈ s)
    have h12 : Good s (fun x => η₁ x + η₂ x) := good_add ho h1 h2
    have ala : ∀ p ∈ s, ∀ x ∈ s, al (fun x => η₁ x + η₂ x) p x = al η₁ p x + al η₂ p x := by
      intro p hp x hx; ext v
      rw [ContinuousAlternatingMap.add_apply, (hal _ p h12 hp).2.1 x hx, (hal η₁ p h1 hp).2.1 x hx,
        (hal η₂ p h2 hp).2.1 x hx, ← intervalIntegral.integral_add (intervalIntegrable_radial_integrand hc h1.1.continuousOn hp hx v)
        (intervalIntegrable_radial_integrand hc h2.1.continuousOn hp hx v)]
      congr 1; funext t; simp [smul_add]
    have e1 : wedgeSimplexIntegral B β (al (fun x => η₁ x + η₂ x) (z 0)) z =
        wedgeSimplexIntegral B β (al η₁ (z 0)) z + wedgeSimplexIntegral B β (al η₂ (z 0)) z := by
      unfold wedgeSimplexIntegral
      rw [← integral_add (gint β hβ _ (hal η₁ _ h1 (hz 0)).1 z hz) (gint β hβ _ (hal η₂ _ h2 (hz 0)).1 z hz)]
      refine setIntegral_congr_fun (simp_meas _) fun t ht => ?_
      rw [ala _ (hz 0) _ (gpt_mem_of_convex hc hz ht), wedge_add_right₂]
    have e2 : Tr β (fun x => al (fun x => η₁ x + η₂ x) (z 1) x - al (fun x => η₁ x + η₂ x) (z 0) x)
        (z ∘ Fin.succ) = Tr β (fun x => al η₁ (z 1) x - al η₁ (z 0) x) (z ∘ Fin.succ) +
        Tr β (fun x => al η₂ (z 1) x - al η₂ (z 0) x) (z ∘ Fin.succ) := by
      rw [← tadd β _ _ (z ∘ Fin.succ) hβ (gθ η₁ h1 _ (hz 0) _ (hz 1)) (gθ η₂ h2 _ (hz 0) _ (hz 1)) (fun i => hz _)]
      have := tnat β β (fun x => (al η₁ (z 1) x - al η₁ (z 0) x) + (al η₂ (z 1) x - al η₂ (z 0) x))
        (fun x => al (fun x => η₁ x + η₂ x) (z 1) x - al (fun x => η₁ x + η₂ x) (z 0) x)
        (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ V) (ContinuousLinearMap.id ℝ W) hβ hβ
        (good_add ho (gθ η₁ h1 _ (hz 0) _ (hz 1)) (gθ η₂ h2 _ (hz 0) _ (hz 1))) (gθ _ h12 _ (hz 0) _ (hz 1))
        (fun x hx => by simpa using hx) (fun x _ v => by simp) ?_ (fun a b => by simp) (z ∘ Fin.succ)
        (fun i => hz _)
      · exact this
      · intro x hx v
        simp only [ContinuousLinearMap.id_apply, ContinuousAlternatingMap.sub_apply,
          ContinuousAlternatingMap.add_apply]
        rw [ala _ (hz 1) x hx, ala _ (hz 0) x hx]
        simp only [ContinuousAlternatingMap.add_apply]
        abel
    unfold TT
    rw [e1, e2]
    simp only [smul_add]
    abel
  · intro β η hβ hη
    suffices key : ∀ y : Fin (q' + r + 2) → E, (∀ i, y i ∈ s) →
        wedgeSimplexIntegral B β η y = ((-1 : ℝ) ^ (q' * (r + 1))) • genericCapTerm B β η y +
          ∑ k : Fin (q' + r + 2), ((-1 : ℝ) ^ k.val) • TT B Tr al β η (y ∘ k.succAbove) by
      intro y hy; exact key y hy
    intro y hy
    obtain ⟨om, hom1, hom2, hom3⟩ := hW E V W F B q' r s ho β (al η (y 0)) hβ.1 (hal η (y 0) hη (hy 0)).1
    have hst := hS E F s (q' + r) om ho (hom1.of_le (by simp)) y (hull_sub hc hy)
    have s1 : ∀ z : Fin (q' + r + 1) → E, gI om z = wedgeSimplexIntegral B β (al η (y 0)) z := by
      intro z; unfold gI wedgeSimplexIntegral; simp_rw [hom2]
    have s2 : gI (extDeriv om) y = ((-1 : ℝ) ^ q') • wedgeSimplexIntegral B β η y := by
      unfold gI wedgeSimplexIntegral
      rw [← integral_smul]
      refine setIntegral_congr_fun (simp_meas _) fun t ht => ?_
      have hx := gpt_mem_of_convex hc hy ht
      rw [hom3 _ hx, hβ.2 _ hx, (hal η (y 0) hη (hy 0)).2.2 _ hx, bilinearWedge_zero_left, zero_add]
      rfl
    have st : ∑ k : Fin (q' + r + 2), ((-1 : ℝ) ^ k.val) • wedgeSimplexIntegral B β (al η (y 0)) (y ∘ k.succAbove) =
        ((-1 : ℝ) ^ q') • wedgeSimplexIntegral B β η y := by
      rw [← s2, ← hst]; simp only [s1]
    have tl := alternating_face_sum_telescope (fun p (z : Fin (q' + r + 1) → E) => wedgeSimplexIntegral B β (al η p) z) y
    have d3 : wedgeSimplexIntegral B β (al η (y 1)) (y ∘ Fin.succ) - wedgeSimplexIntegral B β (al η (y 0)) (y ∘ Fin.succ) =
        wedgeSimplexIntegral B β (fun x => al η (y 1) x - al η (y 0) x) (y ∘ Fin.succ) := by
      unfold wedgeSimplexIntegral
      rw [← integral_sub (gint β hβ _ (hal η _ hη (hy 1)).1 (y ∘ Fin.succ) (fun i => hy _))
        (gint β hβ _ (hal η _ hη (hy 0)).1 (y ∘ Fin.succ) (fun i => hy _))]
      congr 1; funext t
      rw [← wedge_sub_right₃]
    have ih1 := tid β (fun x => al η (y 1) x - al η (y 0) x) hβ (gθ η hη _ (hy 0) _ (hy 1)) (y ∘ Fin.succ)
      (fun i => hy _)
    have fr : ∀ Y : Fin (r + 2) → E, (∀ i, Y i ∈ s) →
        gI (fun x => al η (Y 1) x - al η (Y 0) x) (Y ∘ Fin.succ) = -gI η Y := by
      intro Y hYs
      rw [simplexIntegral_sub hc (hal η _ hη (hYs 1)).1.continuousOn (hal η _ hη (hYs 0)).1.continuousOn (Y ∘ Fin.succ) (fun i => hYs _)]
      have z1 : gI (al η (Y 1)) (Y ∘ Fin.succ) = 0 :=
        rad_first hc (Y ∘ Fin.succ) (fun i => hYs _) (by simpa using (hal η (Y 1) hη (hYs 1)).2.1)
      have hst2 := hS E W s r (al η (Y 0)) ho ((hal η _ hη (hYs 0)).1.of_le (by simp)) Y (hull_sub hc hYs)
      rw [Fin.sum_univ_succ] at hst2
      have zr : ∀ j : Fin (r + 1), gI (al η (Y 0)) (Y ∘ (Fin.succ j).succAbove) = 0 := fun j =>
        rad_first hc (Y ∘ (Fin.succ j).succAbove) (fun i => hYs _) (by simpa [Fin.succ_succAbove_zero] using (hal η (Y 0) hη (hYs 0)).2.1)
      simp only [zr, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_smul,
        Fin.succAbove_zero] at hst2
      have e3 : gI (extDeriv (al η (Y 0))) Y = gI η Y := by
        unfold gI
        exact setIntegral_congr_fun (simp_meas _) fun t ht => by
          rw [(hal η _ hη (hYs 0)).2.2 _ (gpt_mem_of_convex hc hYs ht)]
      rw [z1, hst2, e3, zero_sub]
    have d5 : genericCapTerm B β (fun x => al η (y 1) x - al η (y 0) x) (y ∘ Fin.succ) = -genericCapTerm B β η y := by
      unfold genericCapTerm
      have hb : (fun b : Fin (q' + 1) => (y ∘ Fin.succ) ⟨r + b.val, by have := b.isLt; omega⟩) =
          fun b => y ⟨r + 1 + b.val, by have := b.isLt; omega⟩ := by
        funext b; simp only [Function.comp_apply]; congr 1; ext; simp; omega
      have hf : (fun i : Fin (r + 1) => (y ∘ Fin.succ) ⟨i.val, by have := i.isLt; omega⟩) =
          (fun i : Fin (r + 2) => y ⟨i.val, by have := i.isLt; omega⟩) ∘ Fin.succ := by
        funext i; simp only [Function.comp_apply]; congr 1
      have h1 : ∀ h, y ⟨((1 : Fin (r + 2)) : ℕ), h⟩ = y 1 := fun h => by congr 1
      have h0 : ∀ h, y ⟨((0 : Fin (r + 2)) : ℕ), h⟩ = y 0 := fun h => rfl
      have := fr (fun i : Fin (r + 2) => y ⟨i.val, by have := i.isLt; omega⟩) (fun i => hy _)
      rw [h1, h0] at this
      rw [hb, hf, this, map_neg]
    have cb := comb s (fun a b (w : Fin (q' + r) → E) => Tr β (fun x => al η b x - al η a x) w)
      (fun a b c w ha hb hc' hw => by
        show Tr β (fun x => al η c x - al η a x) w =
          Tr β (fun x => al η b x - al η a x) w + Tr β (fun x => al η c x - al η b x) w
        rw [← tadd β _ _ w hβ (gθ η hη a ha b hb) (gθ η hη b hb c hc') hw]
        congr 1; funext x; abel)
      (fun h a b w => tzero (by omega) _ _ _) y hy
    try simp only at cb
    have hsum : ∑ k : Fin (q' + r + 2), ((-1 : ℝ) ^ k.val) • TT B Tr al β η (y ∘ k.succAbove) =
        ((-1 : ℝ) ^ q') • (∑ k : Fin (q' + r + 2), ((-1 : ℝ) ^ k.val) •
          wedgeSimplexIntegral B β (al η ((y ∘ k.succAbove) 0)) (y ∘ k.succAbove) +
          ∑ k : Fin (q' + r + 2), ((-1 : ℝ) ^ k.val) • Tr β (fun x => al η ((y ∘ k.succAbove) 1) x -
            al η ((y ∘ k.succAbove) 0) x) ((y ∘ k.succAbove) ∘ Fin.succ)) := by
      rw [smul_add, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [TT, smul_add]
      rw [smul_comm ((-1 : ℝ) ^ k.val) ((-1 : ℝ) ^ q'), smul_comm ((-1 : ℝ) ^ k.val) ((-1 : ℝ) ^ q')]
    have hp : ((-1 : ℝ) ^ q') * (-1) ^ q' = 1 := by rw [← mul_pow]; norm_num
    have hq : ((-1 : ℝ) ^ (q' * (r + 1))) = (-1) ^ q' * (-1) ^ (q' * r) := by
      rw [mul_add, mul_one, pow_add]; ring
    rw [hsum, tl, st, d3, ih1, d5, cb, hq]
    simp only [smul_add, smul_neg, smul_smul, hp, one_smul]
    abel

end ArtinGaloisProofs.AlexanderWhitneyInduction
