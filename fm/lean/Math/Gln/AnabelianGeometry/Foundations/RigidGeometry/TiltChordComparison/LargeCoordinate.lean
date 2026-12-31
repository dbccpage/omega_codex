import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.DistanceBound
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

section MK
variable {S₀ : Type} [NormedField S₀] [IsUltrametricDist S₀] {la : S₀}

theorem norm_add_eq_one_of_norm_sub_lt_one₂ (h2 : ‖(2 : S₀)‖ = 1) {y₀ y₁ : S₀} (h0 : ‖y₀‖ = 1) (h1 : ‖y₁ - y₀‖ < 1) :
    ‖y₁ + y₀‖ = 1 := by
  have e : y₁ + y₀ = (y₁ - y₀) + 2 * y₀ := by ring
  have h3 : ‖2 * y₀‖ = 1 := by rw [norm_mul, h2, h0, one_mul]
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h3]; exact h1.ne), h3]
  exact max_eq_right h1.le

theorem eq_of_sq_eq_of_norm_sub_lt_one (h2 : ‖(2 : S₀)‖ = 1) {y y' z : S₀} (hy : ‖y‖ = 1) (hyy : ‖y' - y‖ < 1) (e : y ^ 2 = z) (e' : y' ^ 2 = z) :
    y' = y := by
  have hs := norm_add_eq_one_of_norm_sub_lt_one₂ h2 hy hyy
  have hs0 : y' + y ≠ 0 := fun h => by rw [h, norm_zero] at hs; exact zero_ne_one hs
  have h3 : (y' - y) * (y' + y) = 0 := by linear_combination e' - e
  rcases mul_eq_zero.1 h3 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hs0

theorem ultrametric_norm_add_le_of_le₁₂ {x y : S₀} {δ : ℝ} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x + y‖ ≤ δ :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem norm_eq_one_of_norm_sub_lt_one₃ {a b : S₀} (hb : ‖b‖ = 1) (hab : ‖a - b‖ < 1) : ‖a‖ = 1 := by
  have e : a = b + (a - b) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hb]; exact hab.ne'), hb]
  exact max_eq_left hab.le

theorem norm_one_add_eq_one_of_norm_lt_one₂ {a : S₀} (ha : ‖a‖ < 1) : ‖1 + a‖ = 1 :=
  norm_eq_one_of_norm_sub_lt_one₃ norm_one (by rwa [add_sub_cancel_left])

theorem norm_one_add_mul_sq_eq_one {c α : S₀} (hc : ‖c‖ ≤ 1) (hα : ‖α‖ < 1) : ‖1 + c * α ^ 2‖ = 1 := by
  refine norm_one_add_eq_one_of_norm_lt_one₂ (lt_of_le_of_lt ?_ (pow_lt_one₀ (norm_nonneg α) hα two_ne_zero))
  rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) hc

theorem norm_one_add_sq_add_cube_eq_one {c y α : S₀} (hc : ‖c‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hα : ‖α‖ < 1) : ‖1 + α ^ 2 * c + y * α ^ 3‖ = 1 := by
  rw [add_assoc]
  refine norm_one_add_eq_one_of_norm_lt_one₂ (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_))
  · rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hc) (pow_lt_one₀ (norm_nonneg α) hα two_ne_zero)
  · rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hy) (pow_lt_one₀ (norm_nonneg α) hα (by norm_num))

theorem exists_point_of_legendre_equation {la : S₀} (h2 : ‖(2 : S₀)‖ = 1) (hla1 : ‖la‖ = 1) (hla2 : ‖la - 1‖ = 1) {x y : S₀}
    (h : y ^ 2 = x * (x - 1) * (x - la)) : ∃ p : Pt la, HasAffineCoordinates₂ p x y := by
  have h2ne : (2 : S₀) ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hla0 : la ≠ 0 := fun h => by rw [h, norm_zero] at hla1; exact zero_ne_one hla1
  have hla1' : la ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hla2; exact zero_ne_one hla2
  exact ⟨_, ⟨legendre_nonsingular_of_equation₂ h2ne hla0 hla1' h, rfl⟩⟩

theorem exists_sqrt_norm_sub_le [IsAlgClosed S₀] {ρ : ℝ} (h2 : ‖(2 : S₀)‖ = 1) {z y₀ : S₀} (hy : ‖y₀‖ = 1) (hz : ‖z - y₀ ^ 2‖ ≤ ρ) :
    ∃ y, y ^ 2 = z ∧ ‖y - y₀‖ ≤ ρ := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  have hp : ‖w - y₀‖ * ‖w + y₀‖ ≤ ρ := by
    rw [← norm_mul, show (w - y₀) * (w + y₀) = w ^ 2 - y₀ ^ 2 by ring, hw]; exact hz
  by_cases ha : ‖w - y₀‖ < 1
  · have hb : ‖w + y₀‖ = 1 := by
      have e : w + y₀ = (w - y₀) + 2 * y₀ := by ring
      have h3 : ‖2 * y₀‖ = 1 := by rw [norm_mul, h2, hy, one_mul]
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h3]; exact ha.ne), h3]
      exact max_eq_right ha.le
    exact ⟨w, hw, by rw [hb, mul_one] at hp; exact hp⟩
  · push Not at ha
    refine ⟨-w, by rw [neg_sq]; exact hw, ?_⟩
    rw [show -w - y₀ = -(w + y₀) by ring, norm_neg]
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) ha) hp
theorem exists_norm_sub_eq_one_of_finset₃ [IsAlgClosed S₀] (s : Finset S₀) (hs : ∀ c ∈ s, ‖c‖ ≤ 1) :
    ∃ x₀ : S₀, ‖x₀‖ ≤ 1 ∧ ∀ c ∈ s, ‖x₀ - c‖ = 1 := by
  classical
  have hs' : ∀ c ∈ insert (0 : S₀) s, ‖c‖ ≤ 1 := by
    intro c hc
    rcases Finset.mem_insert.1 hc with h | h
    · rw [h, norm_zero]; exact zero_le_one
    · exact hs c h
  have hmon : (∏ c ∈ insert (0 : S₀) s, (X - C c)).Monic := monic_prod_of_monic _ _ fun c _ => monic_X_sub_C c
  have hnd : (∏ c ∈ insert (0 : S₀) s, (X - C c)).natDegree = (insert (0 : S₀) s).card := by
    rw [natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C c]; simp
  have hpos : 0 < (∏ c ∈ insert (0 : S₀) s, (X - C c)).degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hnd]
    exact_mod_cast Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root ((∏ c ∈ insert (0 : S₀) s, (X - C c)) - C 1)
    (by rw [degree_sub_C hpos]; exact hpos.ne')
  have hev : ∏ c ∈ insert (0 : S₀) s, (x₀ - c) = 1 := by
    have h3 := hx₀
    simp only [IsRoot, eval_sub, eval_C, eval_prod, eval_X] at h3
    exact sub_eq_zero.1 h3
  have hnorm : ∏ c ∈ insert (0 : S₀) s, ‖x₀ - c‖ = 1 := by rw [← norm_prod, hev, norm_one]
  have hx1 : ‖x₀‖ ≤ 1 := by
    by_contra hc
    push Not at hc
    have hge : ∀ c ∈ insert (0 : S₀) s, 1 ≤ ‖x₀ - c‖ := fun c hc' => by
      have h3 := IsUltrametricDist.norm_add_le_max (x₀ - c) c
      rw [sub_add_cancel] at h3
      rcases le_max_iff.1 h3 with h | h
      · linarith
      · linarith [hs' c hc']
    have h4 : 1 ≤ ∏ c ∈ (insert (0 : S₀) s).erase 0, ‖x₀ - c‖ := by
      have := Finset.prod_le_prod₀ (s := (insert (0 : S₀) s).erase 0) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
        fun c hc' => hge c (Finset.mem_of_mem_erase hc')
      simpa using this
    have h5 : (1 : ℝ) < ∏ c ∈ insert (0 : S₀) s, ‖x₀ - c‖ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_insert_self 0 s), sub_zero]
      calc (1 : ℝ) < ‖x₀‖ := hc
        _ ≤ ‖x₀‖ * ∏ c ∈ (insert (0 : S₀) s).erase 0, ‖x₀ - c‖ := le_mul_of_one_le_right (norm_nonneg _) h4
    rw [hnorm] at h5
    exact lt_irrefl _ h5
  refine ⟨x₀, hx1, fun c hc => ?_⟩
  have hle : ∀ c ∈ insert (0 : S₀) s, ‖x₀ - c‖ ≤ 1 := fun c hc' => by
    rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₁₂ hx1 (by rw [norm_neg]; exact hs' c hc')
  have hcs : c ∈ insert (0 : S₀) s := Finset.mem_insert_of_mem hc
  by_contra hne
  have hlt : ‖x₀ - c‖ < 1 := lt_of_le_of_ne (hle c hcs) hne
  have h6 : ∏ c' ∈ insert (0 : S₀) s, ‖x₀ - c'‖ < 1 := by
    rw [← Finset.mul_prod_erase _ _ hcs]
    calc ‖x₀ - c‖ * ∏ c' ∈ (insert (0 : S₀) s).erase c, ‖x₀ - c'‖ ≤ ‖x₀ - c‖ * 1 :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
            fun c' hc' => hle c' (Finset.mem_of_mem_erase hc')) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  rw [hnorm] at h6
  exact lt_irrefl _ h6

theorem point_eq_of_parameter_eq {lam : S₀} (hlam : ‖lam‖ = 1) {P P' : Pt lam} {x y x' y' t : S₀}
    (hP : HasAffineCoordinates₂ P x y) (hP' : HasAffineCoordinates₂ P' x' y') (ht : t ≠ 0) (hx : x = -t * y) (hx' : x' = -t * y') (h1 : 1 < ‖x‖) (h1' : 1 < ‖x'‖) :
    P = P' := by
  have e := legendre_equation_of_coords₂ hP
  have e' := legendre_equation_of_coords₂ hP'
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
  have hx0' : x' ≠ 0 := by intro h; rw [h, norm_zero] at h1'; linarith
  have q : x = t ^ 2 * ((x - 1) * (x - lam)) := by
    have h2 : x * (x - t ^ 2 * ((x - 1) * (x - lam))) = 0 := by
      have : x ^ 2 = t ^ 2 * y ^ 2 := by rw [hx]; ring
      rw [e] at this; linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hx0
    · linear_combination h
  have q' : x' = t ^ 2 * ((x' - 1) * (x' - lam)) := by
    have h2 : x' * (x' - t ^ 2 * ((x' - 1) * (x' - lam))) = 0 := by
      have : x' ^ 2 = t ^ 2 * y' ^ 2 := by rw [hx']; ring
      rw [e'] at this; linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hx0'
    · linear_combination h
  have hxx : x = x' := by
    by_contra hne
    have hs : t ^ 2 * (x + x' - 1 - lam) = 1 := by
      have h3 : (x - x') * (t ^ 2 * (x + x' - 1 - lam) - 1) = 0 := by linear_combination q' - q
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd (sub_eq_zero.1 h) hne
      · linear_combination h
    have hp : x * x' = lam := by
      have h4 : t ^ 2 * (x * x' - lam) = 0 := by linear_combination q + x * hs
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h) ht
      · linear_combination h
    have h5 : ‖x * x'‖ = 1 := by rw [hp, hlam]
    rw [norm_mul] at h5
    nlinarith
  have hyy : y = y' := by
    have h6 : t * (y - y') = 0 := by linear_combination hx - hx' - hxx
    rcases mul_eq_zero.1 h6 with h | h
    · exact absurd h ht
    · exact sub_eq_zero.1 h
  exact point_eq_of_coords_eq₂ hP (by rw [hxx, hyy]; exact hP')
theorem two_torsion_not_mem_nearOriginSubgroup (hD : ∀ δ < (1 : ℝ), ∀ (p p' : Pt la) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup la δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ))
    {e₁ e₂ : S₀} (h12 : e₁ ≠ e₂) (he1 : ‖e₁‖ ≤ 1) (hd : ‖e₁ - e₂‖ = 1) {P₁ P₂ T : Pt la} (hP1 : HasAffineCoordinates₂ P₁ e₁ 0)
    (hP2 : HasAffineCoordinates₂ P₂ e₂ 0) (hT : HasAffineCoordinates₂ T (1 + la - e₁ - e₂) 0) {δ : ℝ} (hδ : δ < 1) (hδ0 : 0 ≤ δ) : T ∉ NearOriginSubgroup la δ := by
  have hc := coords_sub_chord hP1 hP2 h12
  have hc' : HasAffineCoordinates₂ (P₁ - P₂) (1 + la - e₁ - e₂) 0 := coords_congr hc (by first | (simp; done) | (simp; ring)) (by simp)
  have hTe : T = P₁ - P₂ := point_eq_of_coords_eq₂ hT hc'
  intro hTm
  rw [hTe] at hTm
  have h3 := ((hD δ hδ P₁ P₂ e₁ 0 e₂ 0 hP1 hP2 he1 hδ0).1 hTm).1
  linarith
theorem exists_co_two_torsion_of_root (h2 : ‖(2 : S₀)‖ = 1) (hla1 : ‖la‖ = 1) (hla2 : ‖la - 1‖ = 1) (e₀ : S₀)
    (he : e₀ = 0 ∨ e₀ = 1 ∨ e₀ = la) : ∃ T : Pt la, HasAffineCoordinates₂ T e₀ 0 := by
  have h2ne : (2 : S₀) ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hla0 : la ≠ 0 := fun h => by rw [h, norm_zero] at hla1; exact zero_ne_one hla1
  have hla1' : la ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hla2; exact zero_ne_one hla2
  exact ⟨Point.some e₀ 0 (legendre_nonsingular_of_equation₂ h2ne hla0 hla1' (by rcases he with h | h | h <;> subst h <;> ring)), ⟨_, rfl⟩⟩

theorem one_lt_norm_x_of_mem_nearOriginSubgroup₂ (hD : ∀ δ < (1 : ℝ), ∀ (p p' : Pt la) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup la δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ))
    (h2 : ‖(2 : S₀)‖ = 1) (hla1 : ‖la‖ = 1) (hla2 : ‖la - 1‖ = 1) {δ : ℝ} (hδ : δ < 1) {D : Pt la} {x y : S₀}
    (hDe : D ∈ NearOriginSubgroup la δ) (hC : HasAffineCoordinates₂ D x y) : 1 < ‖x‖ := by
  have hla1' : la ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hla2; exact zero_ne_one hla2
  have hδ' : max δ 0 < 1 := max_lt hδ zero_lt_one
  have hDe' : D ∈ NearOriginSubgroup la (max δ 0) := nearOriginSubgroup_mono₂ _ (le_max_left _ _) hDe
  by_contra hx
  push Not at hx
  have hneg := coords_neg₂ hC
  have h2D : D - (-D) ∈ NearOriginSubgroup la (max δ 0) := by rw [sub_neg_eq_add]; exact add_mem hDe' hDe'
  have hy := ((hD (max δ 0) hδ' D (-D) x y x (-y) hC hneg hx (le_max_right _ _)).1 h2D).2
  rw [show y - -y = 2 * y by ring, norm_mul, h2, one_mul] at hy
  have e := legendre_equation_of_coords₂ hC
  have hprod : ‖x‖ * ‖x - 1‖ * ‖x - la‖ < 1 := by
    rw [← norm_mul, ← norm_mul, ← e, norm_pow]
    have hy1 : ‖y‖ < 1 := lt_of_le_of_lt hy hδ'
    nlinarith [norm_nonneg y]
  have hx1 : ‖x - 1‖ ≤ 1 := by rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₁₂ hx (by rw [norm_neg, norm_one])
  obtain ⟨e₀, he₀, hxe⟩ : ∃ e₀ : S₀, (e₀ = 0 ∨ e₀ = 1 ∨ e₀ = la) ∧ ‖x - e₀‖ < 1 := by
    by_cases h0 : ‖x‖ < 1
    · exact ⟨0, Or.inl rfl, by rwa [sub_zero]⟩
    by_cases h1 : ‖x - 1‖ < 1
    · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
    have e1 : ‖x‖ = 1 := le_antisymm hx (not_lt.1 h0)
    have e2 : ‖x - 1‖ = 1 := le_antisymm hx1 (not_lt.1 h1)
    refine ⟨la, Or.inr (Or.inr rfl), ?_⟩
    rw [e1, e2, one_mul, one_mul] at hprod
    exact hprod
  obtain ⟨T, hT⟩ := exists_co_two_torsion_of_root h2 hla1 hla2 e₀ he₀
  have hδ2 : max ‖x - e₀‖ ‖y‖ < 1 := max_lt hxe (lt_of_le_of_lt hy hδ')
  have hDT : D - T ∈ NearOriginSubgroup la (max ‖x - e₀‖ ‖y‖) :=
    (hD _ hδ2 D T x y e₀ 0 hC hT hx (le_max_of_le_left (norm_nonneg _))).2 ⟨le_max_left _ _, by rw [sub_zero]; exact le_max_right _ _⟩
  have hTm : T ∈ NearOriginSubgroup la (max (max δ 0) (max ‖x - e₀‖ ‖y‖)) := by
    have h3 := sub_mem (nearOriginSubgroup_mono₂ _ (le_max_left _ _) hDe') (nearOriginSubgroup_mono₂ _ (le_max_right _ _) hDT)
    rwa [sub_sub_cancel] at h3
  have hm1 : max (max δ 0) (max ‖x - e₀‖ ‖y‖) < 1 := max_lt hδ' hδ2
  have hm0 : 0 ≤ max (max δ 0) (max ‖x - e₀‖ ‖y‖) := le_max_of_le_left (le_max_right _ _)
  obtain ⟨P0, hP0⟩ := exists_co_two_torsion_of_root h2 hla1 hla2 0 (Or.inl rfl)
  obtain ⟨P1, hP1⟩ := exists_co_two_torsion_of_root h2 hla1 hla2 1 (Or.inr (Or.inl rfl))
  obtain ⟨Pl, hPl⟩ := exists_co_two_torsion_of_root h2 hla1 hla2 la (Or.inr (Or.inr rfl))
  rcases he₀ with h | h | h
  · subst h
    exact two_torsion_not_mem_nearOriginSubgroup hD hla1' hla1.le hla2 hPl hP1 (coords_congr hT (by ring) rfl) hm1 hm0 hTm
  · subst h
    exact two_torsion_not_mem_nearOriginSubgroup hD (e₁ := la) (e₂ := 0) (fun h => by rw [h, norm_zero] at hla1; exact zero_ne_one hla1)
      hla1.le (by rw [sub_zero]; exact hla1) hPl hP0 (coords_congr hT (by ring) rfl) hm1 hm0 hTm
  · subst h
    exact two_torsion_not_mem_nearOriginSubgroup hD (e₁ := 1) (e₂ := 0) one_ne_zero (by rw [norm_one]) (by rw [sub_zero, norm_one]) hP1 hP0
      (coords_congr hT (by ring) rfl) hm1 hm0 hTm
end MK

end PadicSections.G.LocalCurveModels
