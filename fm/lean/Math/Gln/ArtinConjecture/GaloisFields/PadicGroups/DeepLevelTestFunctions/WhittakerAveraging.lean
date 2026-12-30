import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.MirabolicStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5_avg
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF}

def stage (D : LocalCorrespondence.Ms x) {r' : ℕ} (m : Fin (r' + 1) → ℕ) (W : x.G (r' + 1) → ℂ) (i : ℕ) : x.G (r' + 1) → ℂ :=
  ((List.finRange (r' + 1)).take (i + 1)).foldl (fun V j => if 0 < j.val then colAvg D j (m j) V else V) W

theorem stage_zero (D : LocalCorrespondence.Ms x) {r' : ℕ} (m : Fin (r' + 1) → ℕ) (W : x.G (r' + 1) → ℂ) : stage D m W 0 = W := by
  simp [stage, List.finRange_succ]

theorem stage_succ (D : LocalCorrespondence.Ms x) {r' : ℕ} (m : Fin (r' + 1) → ℕ) (W : x.G (r' + 1) → ℂ) (i : ℕ)
    (h : i + 1 < r' + 1) :
    stage D m W (i + 1) = colAvg D ⟨i + 1, h⟩ (m ⟨i + 1, h⟩) (stage D m W i) := by
  have e : (List.finRange (r' + 1)).take (i + 1 + 1) = (List.finRange (r' + 1)).take (i + 1) ++ [⟨i + 1, h⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]
    simp
  unfold stage
  rw [e, List.foldl_append]
  simp

theorem stages (D : LocalCorrespondence.Ms x) {r' : ℕ} {σ : LocalCorrespondence.Irr x (r' + 1)} {W : x.G (r' + 1) → ℂ} (hW : W ∈ σ.Wh D.ψ⁻¹)
    {t0 : x.K} (ht : D.ψ t0 ≠ 1) (hq : 1 < (x.q : ℝ)) (c c0 : ℕ) (hc : 1 ≤ c) (hc0 : ‖t0‖ ≤ (x.q : ℝ) ^ c0)
    (hI : Inv W ((x.q : ℝ)⁻¹ ^ c)) (m : Fin (r' + 1) → ℕ) (hm0 : ∀ j : Fin (r' + 1), 1 ≤ j.val → c + c0 ≤ m j)
    (hm : ∀ j : Fin (r' + 1), ∀ hj : j.val + 1 < r' + 1, 1 ≤ j.val → (r' + 2) * m j + (c + c0) ≤ m ⟨j.val + 1, hj⟩) :
    ∀ i, i ≤ r' → ∃ e, c ≤ e ∧ stage D m W i ∈ σ.Wh D.ψ⁻¹ ∧ Inv (stage D m W i) ((x.q : ℝ)⁻¹ ^ e) ∧
      (∀ h : i + 1 < r' + 1, e + c0 ≤ m ⟨i + 1, h⟩) ∧
      ∀ g, Q i g → stage D m W i g ≠ 0 → ∃ u k, g = u * k ∧ IsUpperUnitriangularElement₂ u ∧ Near k ((x.q : ℝ)⁻¹ ^ c) := by
  have q0 : (0 : ℝ) < x.q := one_pos.trans hq
  have qi : (0 : ℝ) ≤ (x.q : ℝ)⁻¹ := inv_nonneg.2 q0.le
  have qi1 : (x.q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  intro i
  induction i with
  | zero =>
    intro _
    rw [stage_zero]
    refine ⟨c, le_rfl, hW, hI, fun h => hm0 _ le_rfl, fun g hg _ => ⟨1, g, by simp, isUpperUnitriangularElement_one, ?_⟩⟩
    intro a b
    rw [Matrix.sub_apply, hg a (Nat.zero_le _) b, sub_self, norm_zero]
    exact pow_nonneg qi c
  | succ i ih =>
    intro hi
    obtain ⟨e, hce, hV, hVI, hm', hS⟩ := ih (by omega)
    have h : i + 1 < r' + 1 := by omega
    rw [stage_succ D m W i h]
    set M := m ⟨i + 1, h⟩ with hM
    have heM : e + c0 ≤ M := hm' h
    refine ⟨e + 2 * M, by omega, col_mem D hV _ _ (Nat.succ_pos i),
      col_inv D hVI _ _ (Nat.succ_pos i) (pow_nonneg qi _) hq.le (pow_nonneg qi _) (le_of_eq ?_), fun h' => ?_,
      fun g hg hne => ?_⟩
    · rw [pow_add, pow_mul']
      simp only [inv_pow]
      field_simp
    · have := hm ⟨i + 1, h⟩ h' (by simp)
      have h3 : 3 * M ≤ (r' + 2) * M := Nat.mul_le_mul_right M (by omega)
      rw [← hM] at this
      show e + 2 * M + c0 ≤ _
      refine le_trans ?_ this
      omega
    · have e1 : (x.q : ℝ)⁻¹ ^ e < 1 := pow_lt_one₀ qi qi1 (by omega)
      have hd : ‖t0‖ / (x.q : ℝ) ^ M ≤ (x.q : ℝ)⁻¹ ^ e := by
        rw [inv_pow, div_le_iff₀ (pow_pos q0 M), inv_mul_eq_div, le_div_iff₀ (pow_pos q0 e)]
        calc ‖t0‖ * (x.q : ℝ) ^ e ≤ (x.q : ℝ) ^ c0 * (x.q : ℝ) ^ e :=
              mul_le_mul_of_nonneg_right hc0 (pow_nonneg q0.le e)
          _ = (x.q : ℝ) ^ (c0 + e) := (pow_add _ _ _).symm
          _ ≤ _ := pow_le_pow_right₀ hq.le (by omega)
      obtain ⟨u, g₂, k, rfl, hu, hk, hg₂, hne'⟩ := step D hV ht q0 ⟨i + 1, h⟩ ⟨i, by omega⟩ rfl M
        (pow_nonneg qi e) e1 hVI hd g hg hne
      obtain ⟨u', k', rfl, hu', hk'⟩ := hS g₂ hg₂ hne'
      refine ⟨u * u', k' * k, by group, hu.mul hu', hk'.mul ?_ (pow_nonneg qi c) (pow_le_one₀ qi qi1.le)⟩
      exact Bd.mono hk (pow_le_pow_of_le_one qi qi1.le hce)

theorem avg : AvgSt := by
  intro x D r' σ _ P0 hP ⟨O, hO, hPO⟩ μ hμp hμ hμinv W hW
  have : BorelSpace (x.G (r' + 1)) := ⟨rfl⟩
  have hq : 1 < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ (v := x.v)
  obtain ⟨t0, ht⟩ : ∃ t0, D.ψ t0 ≠ 1 := by
    by_contra h; push Not at h; exact D.ne (DFunLike.ext _ _ fun a => by simpa using h a)
  have hmem : ∀ p, p ∈ P0 ↔ p ∈ O ∧ ∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0 :=
    fun p => Set.ext_iff.1 hPO p
  obtain ⟨εO, hεO, hOsub⟩ := radius hO ((hmem 1).1 P0.one_mem).1
  obtain ⟨U, hU, hU1, hWU⟩ := (good_of_mem hW).2
  obtain ⟨εW, hεW, hUsub⟩ := radius hU hU1
  obtain ⟨c', hc'⟩ := exists_pow_lt_of_lt_one (lt_min hεO hεW) (inv_lt_one_of_one_lt₀ hq)
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt ‖t0‖ hq
  have hcl : (x.q : ℝ)⁻¹ ^ (c' + 1) ≤ min εO εW :=
    (pow_le_pow_of_le_one (inv_nonneg.2 (Nat.cast_nonneg _)) (inv_lt_one_of_one_lt₀ hq).le (Nat.le_succ c')).trans
      hc'.le
  have hI : Inv W ((x.q : ℝ)⁻¹ ^ (c' + 1)) :=
    fun g k hk => hWU g k (hUsub k (Bd.mono hk (hcl.trans (min_le_right _ _))))
  refine ⟨c' + 1 + c0, fun m hm0 hm => ?_⟩
  obtain ⟨e, -, hV, -, -, hS⟩ := stages D hW ht hq (c' + 1) c0 (by omega) hc0.le hI m hm0 hm r' le_rfl
  set V := stage D m W r' with hVd
  have eA : latticeAveragedWhittaker D μ m W = pAvg μ V := by
    unfold latticeAveragedWhittaker
    rw [List.foldr_reverse, hVd, stage, List.take_of_length_le (by simp)]
  rw [eA]
  have hmemW : pAvg μ V ∈ σ.Wh D.ψ⁻¹ := by
    have := int_mem hV μ hP hμ (h := fun p => p) continuous_id (c := fun _ => 1) continuous_const (fun _ => by simp)
    simp only [one_mul] at this
    exact this
  have hsupp : ∀ g : x.G (r' + 1), (∀ i, g.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
      pAvg μ V g ≠ 0 → ∃ u p, IsUpperUnitriangularElement₂ u ∧ p ∈ P0 ∧ g = u * p := by
    intro g hg hne
    obtain ⟨p, hp, hVp⟩ : ∃ p ∈ P0, V (g * p) ≠ 0 := by
      by_contra hh
      push Not at hh
      refine hne (integral_eq_zero_of_ae ?_)
      filter_upwards [mem_ae_iff.2 hμ] with p hp using hh p hp
    have hrow : ∀ i, (g * p).val (Fin.last r') i = if i = Fin.last r' then 1 else 0 := fun i => by
      rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last r'), hg, if_pos rfl, one_mul,
        ((hmem p).1 hp).2 i]
      · intro t _ ht
        rw [hg, if_neg ht, zero_mul]
      · simp
    have hQ : Q r' (g * p) := fun a ha b => by
      have : a = Fin.last r' := Fin.ext (by rw [Fin.val_last]; omega)
      subst this
      rw [hrow, Matrix.one_apply]
      simp only [eq_comm]
    obtain ⟨u, k, e1, hu, hk⟩ := hS _ hQ hVp
    have hk0 : k ∈ P0 := (hmem k).2 ⟨hOsub k (Bd.mono hk (hcl.trans (min_le_left _ _))), fun i => by
      rw [← hrow i, e1, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last r'), hu.2, one_mul]
      · intro t _ ht
        have hz : u.val (Fin.last r') t = 0 := hu.1 (show t < Fin.last r' from lt_of_le_of_ne (Fin.le_last t) ht)
        rw [hz, zero_mul]
      · simp⟩
    exact ⟨u, k * p⁻¹, hu, P0.mul_mem hk0 (P0.inv_mem hp), by rw [← mul_assoc, ← e1, mul_inv_cancel_right]⟩
  have hconst : ∀ p ∈ P0, pAvg μ V p = pAvg μ V 1 := fun p hp => by
    have hc := (good_of_mem hV).cont
    simp only [pAvg, one_mul]
    conv_rhs => rw [← hμinv p hp]
    rw [integral_map (continuous_const_mul p).measurable.aemeasurable hc.aestronglyMeasurable]
  have hmir : ∀ (h : x.G r') (c : Fin r' → x.K), LocalCorrespondence.ev (pAvg μ V) (mirabolicMatrix h.val c) ≠ 0 →
      ∃ u p : x.G (r' + 1), IsUpperUnitriangularElement₂ u ∧ p ∈ P0 ∧ mirabolicMatrix h.val c = u.val * p.val ∧
        LocalCorrespondence.ev (pAvg μ V) (mirabolicMatrix h.val c) = pAvg μ V (u * p) := by
    intro h c hne
    have hd : (mirabolicMatrix h.val c).det ≠ 0 := fun e => hne (dif_neg (not_not.2 e))
    obtain ⟨g, hg⟩ : ∃ g : x.G (r' + 1), g.val = mirabolicMatrix h.val c := ⟨GeneralLinearGroup.mkOfDetNeZero _ hd, rfl⟩
    rw [← hg, ev_val] at hne
    obtain ⟨u, p, hu, hp, e1⟩ := hsupp g (fun i => by
      rw [hg]; simp [mirabolicMatrix, eq_comm]) hne
    exact ⟨u, p, hu, hp, by rw [← hg, e1, Units.val_mul], by rw [← hg, ev_val, e1]⟩
  refine ⟨hmemW, fun h c hne => ?_, hconst, ?_⟩
  · obtain ⟨u, p, hu, hp, e1, -⟩ := hmir h c hne
    exact ⟨u, p, hu, hp, e1⟩
  · by_cases h1 : pAvg μ V 1 = 0
    · refine Or.inl fun h c => ?_
      by_contra hne
      obtain ⟨u, p, hu, hp, -, e2⟩ := hmir h c hne
      refine hne ?_
      rw [e2, (good_of_mem hmemW).1 u hu.1 hu.2, hconst p hp, h1, mul_zero]
    · exact Or.inr h1

end ArtinGaloisProofs.a5_avg

theorem ArtinGalois.EllipticWhittakerLocal.avg_holds : ArtinGalois.EllipticWhittakerLocal.Avg := by
  unfold ArtinGalois.EllipticWhittakerLocal.Avg
  exact ArtinGaloisProofs.a5_avg.avg
