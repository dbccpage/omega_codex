import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.IntermediateStatements

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
open AbsoluteGrothendieck.SecondMomentDistributions Matrix
noncomputable section
variable {R : Type} [CommRing R] {g n : ℕ}

theorem map_surfaceRelator₅ {G H : Type} [Group G] [Group H] (f : G →* H) (s : Gen g n → G) :
    f (surfaceRelator₄ s) = surfaceRelator₄ (f ∘ s) := by
  unfold surfaceRelator₄
  rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  simp [Function.comp_def]

theorem surfaceRelator_inv_eq_one (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) : surfaceRelator₄ u⁻¹ = 1 := by
  have h := map_surfaceRelator₅ (invMonoidHom : Rˣ →* Rˣ) u
  rw [hu, map_one] at h
  exact h.symm

theorem underlyingCochain_coboundary (u : Gen g n → Rˣ) : UnderlyingCochain u (cb u) = bd u⁻¹ := by
  funext s
  rcases s with i | i | c <;> simp [UnderlyingCochain, jd, cb, bd]

theorem form_mulVec_cupProductMatrix_mulVec (hD : Det_Cut) (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) (w : Gen g n → R) :
    ChainToCochainMatrix u *ᵥ (CupProductMatrix u *ᵥ w) = UnderlyingCochain u w := by
  rw [ChainToCochainMatrix, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (hD R g n u hu), Matrix.mul_one]
  funext s
  simp [mulVec_diagonal, UnderlyingCochain]

theorem as_surj (hD : Det_Cut) (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) (h : Gen g n → R) :
    ∃ w : Gen g n → R, CupProductMatrix u *ᵥ w = h :=
  ⟨(CupProductMatrix u)⁻¹ *ᵥ h, by rw [mulVec_mulVec, mul_nonsing_inv _ (hD R g n u hu), one_mulVec]⟩

theorem as_inj (hD : Det_Cut) (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) : Function.Injective (CupProductMatrix u).mulVec := by
  intro w w' h
  have h2 := congrArg (fun v : Gen g n → R => (CupProductMatrix u)⁻¹ *ᵥ v) h
  simpa only [mulVec_mulVec, nonsing_inv_mul _ (hD R g n u hu), one_mulVec] using h2

theorem as_Gcb (hA : Alg_Cut) (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) : CupProductMatrix u *ᵥ cb u = rho u := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hA R g n u hu
  funext s
  have h := h4 (Pi.single s 1) (cb u)
  rw [h5, single_one_dotProduct] at h
  exact h.symm

theorem boundary_dotProduct_cupProductMatrix_mulVec (hA : Alg_Cut) (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) (w : Gen g n → R) :
    bd u ⬝ᵥ (CupProductMatrix u *ᵥ w) = -foxRelatorValue u⁻¹ (UnderlyingCochain u w) := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ := hA R g n u hu
  rw [← h4, h6]

theorem as_skew (hA : Alg_Cut) (hD : Det_Cut) (u : Gen g n → Rˣ) (hu : surfaceRelator₄ u = 1) (h h' : Gen g n → R) :
    bf u h h' + bf u⁻¹ h' h = -((bd u ⬝ᵥ h) * (bd u⁻¹ ⬝ᵥ h')) := by
  have hu' := surfaceRelator_inv_eq_one u hu
  obtain ⟨w, rfl⟩ := as_surj hD u hu h
  obtain ⟨w', rfl⟩ := as_surj hD u⁻¹ hu' h'
  have e1 := boundary_dotProduct_cupProductMatrix_mulVec hA u hu w
  have e2 := boundary_dotProduct_cupProductMatrix_mulVec hA u⁻¹ hu' w'
  rw [inv_inv] at e2
  have h7 := (hA R g n u hu).2.2.2.2.2.2.1 w w'
  rw [(hA R g n u hu).2.2.2.1, (hA R g n u⁻¹ hu').2.2.2.1] at h7
  rw [e1, e2, bf, bf, form_mulVec_cupProductMatrix_mulVec hD u hu, form_mulVec_cupProductMatrix_mulVec hD u⁻¹ hu', dotProduct_comm, dotProduct_comm (CupProductMatrix u *ᵥ w)]
  linear_combination h7

theorem as_form (hA : Alg_Cut) (hD : Det_Cut) : FormStatement := by
  intro R _ g n u hu
  have hu' := surfaceRelator_inv_eq_one u hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hA R g n u hu
  refine ⟨h1, h2, h3, h4, hD R g n u hu, fun h' => ?_, fun h => ?_, as_skew hA hD u hu, fun hn => ?_,
    fun h1u h h' => ?_⟩
  · rw [bf, ← as_Gcb hA u hu, form_mulVec_cupProductMatrix_mulVec hD u hu, underlyingCochain_coboundary, dotProduct_comm]
  · obtain ⟨w, rfl⟩ := as_surj hD u hu h
    rw [bf, form_mulVec_cupProductMatrix_mulVec hD u hu, boundary_dotProduct_cupProductMatrix_mulVec hA u hu, neg_neg, (hA R g n u⁻¹ hu').1, dotProduct_comm]
  · subst hn
    have : jd u = fun _ => 1 := by
      funext s
      rcases s with i | i | c
      · rfl
      · rfl
      · exact c.elim0
    rw [ChainToCochainMatrix, this, diagonal_one, Matrix.one_mul]
    exact isUnit_nonsing_inv_det _ (hD R g 0 u hu)
  · obtain ⟨w, rfl⟩ := as_surj hD u hu h
    have key : ∀ s : Gen g n, (CupProductMatrix u *ᵥ w) s = cup u (Pi.single s 1) w := fun s => by
      rw [h4, single_one_dotProduct]
    have ka : ∀ i : Fin g, (CupProductMatrix u *ᵥ w) (ga i) = w (gb i) := fun i => by
      rw [key, h9 h1u]
      simp [Pi.single_apply]
    have kb : ∀ i : Fin g, (CupProductMatrix u *ᵥ w) (gb i) = -w (ga i) := fun i => by
      rw [key, h9 h1u]
      simp [Pi.single_apply]
    rw [bf, form_mulVec_cupProductMatrix_mulVec hD u hu]
    simp only [ka, kb]
    subst h1u
    simp only [dotProduct, Fintype.sum_sum_type, UnderlyingCochain, jd, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, inv_one,
      Units.val_one, sub_self, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, one_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem as_cone (hA : Alg_Cut) (hD : Det_Cut) : CompactSupportCohomologyCone := by
  intro R _ g n u hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hA R g n u hu
  have hker : ∀ h : Gen g n → R, ChainToCochainMatrix u *ᵥ h = 0 ↔ AtCusps u h := by
    intro h
    have hx : ∀ w : Gen g n → R, UnderlyingCochain u w = 0 → CupProductMatrix u *ᵥ w = w := by
      intro w hw
      funext s
      have e := h4 (Pi.single s 1) w
      rw [single_one_dotProduct, h8 _ _ hw] at e
      rw [← e]
      rcases s with i | i | c
      · have := congrFun hw (ga i)
        simp only [UnderlyingCochain, jd, Sum.elim_inl, one_mul, Pi.zero_apply] at this
        simp [Pi.single_apply, this]
      · have := congrFun hw (gb i)
        simp only [UnderlyingCochain, jd, Sum.elim_inl, Sum.elim_inr, one_mul, Pi.zero_apply] at this
        simp [Pi.single_apply, this]
      · simp [Pi.single_apply]
    have hj : ∀ w : Gen g n → R, UnderlyingCochain u w = 0 ↔ AtCusps u w := by
      intro w
      have hc : ∀ c : Fin n, jd u (gx c) * w (gx c) = 0 ↔ bd u (gx c) * w (gx c) = 0 := by
        intro c
        have e := (u (gx c)).inv_mul
        simp only [jd, bd, Sum.elim_inr]
        constructor
        · intro h0
          linear_combination (-(u (gx c) : R)) * h0 + (w (gx c)) * e
        · intro h0
          linear_combination (-(((u (gx c))⁻¹ : Rˣ) : R)) * h0 + (w (gx c)) * e
      constructor
      · intro hw
        exact ⟨fun i => by simpa [UnderlyingCochain, jd] using congrFun hw (ga i),
          fun i => by simpa [UnderlyingCochain, jd] using congrFun hw (gb i), fun c => (hc c).1 (congrFun hw (gx c))⟩
      · rintro ⟨ha, hb, hc'⟩
        funext s
        rcases s with i | i | c
        · simp [UnderlyingCochain, ha]
        · simp [UnderlyingCochain, hb]
        · exact (hc c).2 (hc' c)
    constructor
    · intro h0
      obtain ⟨w, rfl⟩ := as_surj hD u hu h
      rw [form_mulVec_cupProductMatrix_mulVec hD u hu] at h0
      rw [hx w h0]
      exact (hj w).1 h0
    · intro h0
      have hw := (hj h).2 h0
      rw [← hx h hw, form_mulVec_cupProductMatrix_mulVec hD u hu, hw]
  refine ⟨⟨as_inj hD u hu, as_surj hD u hu⟩, as_Gcb hA u hu, underlyingCochain_coboundary u, boundary_dotProduct_cupProductMatrix_mulVec hA u hu, form_mulVec_cupProductMatrix_mulVec hD u hu,
    fun b => ⟨?_, ?_⟩, fun h lam => ?_⟩
  · rintro ⟨h, h0, rfl⟩
    obtain ⟨w, rfl⟩ := as_surj hD u hu h
    rw [boundary_dotProduct_cupProductMatrix_mulVec hA u hu, neg_eq_zero] at h0
    rw [form_mulVec_cupProductMatrix_mulVec hD u hu]
    exact ⟨h0, fun c => ⟨w (gx c), rfl⟩⟩
  · rintro ⟨h0, hc⟩
    choose m hm using hc
    have hw : UnderlyingCochain u (Sum.elim (fun i => b (ga i)) (Sum.elim (fun i => b (gb i)) m)) = b := by
      funext s
      rcases s with i | i | c
      · simp [UnderlyingCochain, jd]
      · simp [UnderlyingCochain, jd]
      · exact (hm c).symm
    exact ⟨CupProductMatrix u *ᵥ _, by rw [boundary_dotProduct_cupProductMatrix_mulVec hA u hu, hw, h0, neg_zero], by rw [form_mulVec_cupProductMatrix_mulVec hD u hu, hw]⟩
  · rw [← hker, mulVec_sub, mulVec_smul, ← as_Gcb hA u hu, form_mulVec_cupProductMatrix_mulVec hD u hu, underlyingCochain_coboundary, sub_eq_zero]
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
