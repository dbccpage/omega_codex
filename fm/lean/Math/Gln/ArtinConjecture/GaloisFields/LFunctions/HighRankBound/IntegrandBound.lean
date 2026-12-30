import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.IntegrandRegularity
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def particleCount (gs : List (Grp B)) : ℕ := (gs.map fun g => g.2.length).sum

lemma lprod_le_pow {ι : Type*} (l : List ι) (f : ι → ℂ) (e : ι → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ l, ‖f x‖ ≤ M ^ e x) : ‖(l.map f).prod‖ ≤ M ^ (l.map e).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul, pow_add]
    exact mul_le_mul (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
      (norm_nonneg _) (pow_nonneg hM _)

lemma lsum_le {ι : Type*} (l : List ι) (f : ι → ℂ) {M : ℝ} (h : ∀ x ∈ l, ‖f x‖ ≤ M) :
    ‖(l.map f).sum‖ ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 := h x (List.mem_cons_self ..)
    calc ‖f x + (l.map f).sum‖ ≤ ‖f x‖ + ‖(l.map f).sum‖ := norm_add_le _ _
      _ ≤ M + l.length * M := add_le_add h1 this
      _ = ((l.length + 1 : ℕ) : ℝ) * M := by push_cast; ring

lemma cross_le {M : ℝ} (hM : 1 ≤ M) (gs : List (Grp B))
    (h : ∀ g ∈ gs, ∀ g' ∈ gs.tail, ∀ ξ ∈ g.2, ∀ ξ₁ ∈ g'.2, ‖W.pf (g.1 + g'.1) ξ ξ₁‖ ≤ M) :
    ‖cross W gs‖ ≤ M ^ (particleCount gs ^ 2) := by
  induction gs with
  | nil => simp [cross, particleCount]
  | cons g gs ih =>
    have hM0 : 0 ≤ M := by linarith
    simp only [cross, norm_mul]
    have h1 : ‖(gs.map fun g' => (g.2.map fun ξ => (g'.2.map fun ξ₁ => W.pf (g.1 + g'.1) ξ ξ₁).prod).prod).prod‖
        ≤ M ^ (gs.map fun g' => g.2.length * g'.2.length).sum := by
      apply lprod_le_pow _ _ _ hM0
      intro g' hg'
      have : ‖(g.2.map fun ξ => (g'.2.map fun ξ₁ => W.pf (g.1 + g'.1) ξ ξ₁).prod).prod‖ ≤
          M ^ (g.2.map fun _ => g'.2.length).sum := by
        apply lprod_le_pow _ _ _ hM0
        intro ξ hξ
        have := lprod_le_pow g'.2 (fun ξ₁ => W.pf (g.1 + g'.1) ξ ξ₁) (fun _ => 1) hM0 (fun ξ₁ hξ₁ => by
          simpa using h g (List.mem_cons_self ..) g' (by simpa using hg') ξ hξ ξ₁ hξ₁)
        simpa using this
      simpa [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm] using this
    have h2 := ih fun g₁ hg₁ g₂ hg₂ => h g₁ (List.mem_cons_of_mem _ hg₁) g₂
      (by simp only [List.tail_cons]; exact List.mem_of_mem_tail hg₂)
    have e : (gs.map fun g' => g.2.length * g'.2.length).sum = g.2.length * particleCount gs := by
      simp [particleCount, List.sum_map_mul_left]
    rw [e] at h1
    calc ‖_‖ * ‖cross W gs‖ ≤ M ^ (g.2.length * particleCount gs) * M ^ (particleCount gs ^ 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hM0 _)
      _ = M ^ (g.2.length * particleCount gs + particleCount gs ^ 2) := by rw [pow_add]
      _ ≤ M ^ (particleCount (g :: gs) ^ 2) := by
          apply pow_le_pow_right₀ hM
          simp only [particleCount, List.map_cons, List.sum_cons]
          generalize g.2.length = a
          generalize (List.map (fun g : Grp B => g.2.length) gs).sum = b
          nlinarith [Nat.zero_le (a * a), Nat.zero_le (a * b)]

lemma lsum_le' {ι : Type*} (l : List ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ x ∈ l, ‖f x‖ ≤ b x) :
    ‖(l.map f).sum‖ ≤ (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy)))

lemma len_le_particleCount {gs : List (Grp B)} {g : Grp B} (hg : g ∈ gs) : g.2.length ≤ particleCount gs := by
  unfold particleCount
  exact List.le_sum_of_mem (List.mem_map_of_mem hg)

theorem norm_integrand_le₂ (hB : B.toPlaces.HasBoundedNormMultiplicity)
    (hΓ : ∀ gs : List (Grp B), ∫ o, (gs.map fun g => W.Γs i g.1 g.2 o).prod ∂W.μΩ i = 1)
    {M Km x δ : ℝ} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hδ : 0 ≤ δ)
    {F : Finset B.P} {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)}
    (hF : ∀ p ∉ F, a₀ p = 0 ∧ (∀ l ∈ la, l p = 0) ∧ ∀ l ∈ lo, l p = 0)
    (u : ℂ) (cf₀ : List (Ptc B)) (gs' : List (Grp B))
    (hP : ∀ g ∈ ((0 : ℂ), cf₀) :: gs', ∀ ξ ∈ g.2, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ x)
    (hα : ∀ g ∈ gs', 2 * x + δ ≤ g.1.re)
    (pairFactor_bound : ∀ (γ : ℂ) (ξ ξ₁ : Ptc B), W.Pool c i ξ.1 → W.Pool c i ξ₁.1 → |ξ.2.re| ≤ x → |ξ₁.2.re| ≤ x →
      2 * x + δ ≤ γ.re → ‖W.pf γ ξ ξ₁‖ ≤ M)
    (leg_bound : ∀ l ∈ la ++ lo, ∀ β : ℂ, u.re ≤ β.re → ∀ ξ : Ptc B, W.Pool c i ξ.1 → |ξ.2.re| ≤ x →
      ‖pr l (sh (W.chg ξ) β)‖ ≤ M)
    (source_bound : ∀ β : ℂ, u.re ≤ β.re → ∀ ξ : Ptc B, W.Pool c i ξ.1 → |ξ.2.re| ≤ x →
      ‖src W a₀ β (Sum.inl ξ.1, ξ.2)‖ ≤ M)
    (hmB : ‖W.placewiseMean i 1 (sh a₀ u + TotalGroupData W (((0 : ℂ), cf₀) :: gs'))‖ ≤ Km)
    {P₀ nla nlo : ℕ} (hnp : particleCount (((0 : ℂ), cf₀) :: gs') ≤ P₀) (hla : la.length ≤ nla) (hlo : lo.length ≤ nlo) :
    ‖HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), cf₀) :: gs')‖ ≤ Km * (((P₀ : ℝ) + 1) * M) ^ (P₀ ^ 2 + P₀ + nla + nlo) := by
  set gs := ((0 : ℂ), cf₀) :: gs' with hgs
  have hKm : 0 ≤ Km := (norm_nonneg _).trans hmB
  have hM0 : 0 ≤ M := by linarith
  set M' := ((P₀ : ℝ) + 1) * M with hM'
  have hMM' : M ≤ M' := by rw [hM']; nlinarith [(Nat.cast_nonneg P₀ : (0 : ℝ) ≤ P₀)]
  have hM'1 : 1 ≤ M' := hM.trans hMM'
  have hPM : (P₀ : ℝ) * M ≤ M' := by rw [hM']; nlinarith
  have hre : ∀ g ∈ gs, 0 ≤ g.1.re := by
    intro g hg
    rcases List.mem_cons.1 hg with h | h
    · rw [h]; simp
    · have := hα g h; linarith
  unfold HighRankIntegrand
  split_ifs with hR
  swap
  · rw [norm_zero]; positivity
  unfold integrand
  simp only [norm_mul]
  have hcr : ‖cross W gs‖ ≤ M' ^ (P₀ ^ 2) := by
    refine (cross_le hM gs fun g hg g' hg' ξ hξ ξ₁ hξ₁ => ?_).trans ?_
    · have h1 := hP g hg ξ hξ
      have h2 := hP g' (List.mem_of_mem_tail hg') ξ₁ hξ₁
      refine pairFactor_bound _ _ _ h1.1 h2.1 h1.2 h2.2 ?_
      have h3 := hα g' hg'
      have h4 := hre g hg
      rw [Complex.add_re]; linarith
    · calc M ^ (particleCount gs ^ 2) ≤ M' ^ (particleCount gs ^ 2) := pow_le_pow_left₀ hM0 hMM' _
        _ ≤ M' ^ (P₀ ^ 2) := pow_le_pow_right₀ hM'1 (Nat.pow_le_pow_left hnp 2)
  have hD : ‖D (sh a₀ u) (TotalGroupData W gs)‖ ≤ M' ^ P₀ := by
    rw [D_TotalGroupData (fun p hp => (hF p hp).1) hB]
    refine (lprod_le_pow _ _ (fun g => g.2.length) hM0 fun g hg => ?_).trans ?_
    · have := lprod_le_pow g.2 (fun ξ => src W a₀ (g.1 + u) (Sum.inl ξ.1, ξ.2)) (fun _ => 1) hM0
        (fun ξ hξ => by
          have h1 := hP g hg ξ hξ
          simpa using source_bound _ (by rw [Complex.add_re]; linarith [hre g hg]) ξ h1.1 h1.2)
      simpa [List.map_const', List.sum_replicate] using this
    · calc M ^ (gs.map fun g => g.2.length).sum ≤ M' ^ (gs.map fun g => g.2.length).sum :=
            pow_le_pow_left₀ hM0 hMM' _
        _ ≤ M' ^ P₀ := pow_le_pow_right₀ hM'1 hnp
  have hΓ1 : ‖∫ o, (gs.map fun g => W.Γs i g.1 g.2 o).prod ∂W.μΩ i‖ = 1 := by rw [hΓ]; simp
  have hla' : ‖(((la.map (sh · u)).zip gs.tail).map fun x => pr x.1 (W.J x.2.2)).prod‖ ≤ M' ^ nla := by
    refine (lprod_le_pow (M := M') _ _ (fun _ => 1) (by linarith) fun y hy => ?_).trans ?_
    · obtain ⟨l, hl, hly⟩ := List.mem_map.1 (List.of_mem_zip hy).1
      have hg : y.2 ∈ gs' := (List.of_mem_zip hy).2
      have hlF : ∀ p ∉ F, l p = 0 := fun p hp => (hF p hp).2.1 l hl
      rw [← hly, pairing_shift_left_eq_shift_right, dataPairing_shift_configurationSum hlF]
      refine (lsum_le _ _ fun ξ hξ => leg_bound l (List.mem_append_left _ hl) u le_rfl ξ
        (hP y.2 (List.mem_cons_of_mem _ hg) ξ hξ).1 (hP y.2 (List.mem_cons_of_mem _ hg) ξ hξ).2).trans ?_
      have : (y.2.2.length : ℝ) ≤ P₀ := by
        exact_mod_cast (len_le_particleCount (List.mem_cons_of_mem _ hg)).trans hnp
      simp only [pow_one]
      calc (y.2.2.length : ℝ) * M ≤ P₀ * M := by gcongr
        _ ≤ M' := hPM
    · simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
      apply pow_le_pow_right₀ hM'1
      rw [List.length_zip, List.length_map]; exact (min_le_left _ _).trans hla
  have hlo' : ‖((lo.map (sh · u)).map fun a => pr a (TotalGroupData W gs)).prod‖ ≤ M' ^ nlo := by
    refine (lprod_le_pow (M := M') _ _ (fun _ => 1) (by linarith) fun y hy => ?_).trans ?_
    · obtain ⟨l, hl, hly⟩ := List.mem_map.1 hy
      have hlF : ∀ p ∉ F, l p = 0 := fun p hp => (hF p hp).2.2 l hl
      rw [← hly, pairing_shift_left_eq_shift_right]
      have e := pr_total_eq_sum_groups (W := W) hlF hB gs u
      have e2 : pr l (sh (TotalGroupData W gs) u) = _ := e
      rw [e2]
      refine (lsum_le' _ _ (fun g => g.2.length * M) fun g hg => ?_).trans ?_
      · exact lsum_le _ _ fun ξ hξ => leg_bound l (List.mem_append_right _ hl) _
          (by rw [Complex.add_re]; linarith [hre g hg]) ξ (hP g hg ξ hξ).1 (hP g hg ξ hξ).2
      · rw [List.sum_map_mul_right]
        simp only [pow_one]
        have : ((gs.map fun g => (g.2.length : ℝ)).sum) ≤ P₀ := by
          have : ((gs.map fun g => (g.2.length : ℝ)).sum) = (particleCount gs : ℝ) := by
            simp [particleCount, Nat.cast_list_sum, List.map_map, Function.comp_def]
          rw [this]; exact_mod_cast hnp
        calc (gs.map fun g => (g.2.length : ℝ)).sum * M ≤ P₀ * M := by gcongr
          _ ≤ M' := hPM
    · simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_map]
      exact pow_le_pow_right₀ hM'1 hlo
  rw [hΓ1]
  calc ‖cross W gs‖ * ‖D (sh a₀ u) (TotalGroupData W gs)‖ * ‖W.placewiseMean i 1 (sh a₀ u + TotalGroupData W gs)‖ * 1 *
        ‖(((la.map (sh · u)).zip gs.tail).map fun x => pr x.1 (W.J x.2.2)).prod‖ *
        ‖((lo.map (sh · u)).map fun a => pr a (TotalGroupData W gs)).prod‖ ≤
        M' ^ (P₀ ^ 2) * M' ^ P₀ * Km * 1 * M' ^ nla * M' ^ nlo := by gcongr
    _ = Km * M' ^ (P₀ ^ 2 + P₀ + nla + nlo) := by rw [pow_add, pow_add, pow_add]; ring

end ArtinGaloisProofs.A6High
