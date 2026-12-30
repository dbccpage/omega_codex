import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.TwoBlocks
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B}

theorem two_le_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : ‖(2 : Ql p)‖ = 1 := by
  rw [← map_ofNat (algebraMap ℚ_[p] (Ql p)) 2, norm_algebraMap']
  have h : ‖((2 : ℕ) : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)
  simpa using h

theorem pos_neg {a b : Bool} {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {z : Ql p}
    (ha : ‖z - (if a then 1 else -1)‖ < 1) (hb : ‖z - (if b then 1 else -1)‖ < 1) : a = b := by
  by_contra hab
  have h2 : ‖(2 : Ql p)‖ < 1 := by
    cases a <;> cases b <;> simp at hab ha hb
    · calc ‖(2 : Ql p)‖ = ‖(z + 1) + -(z - 1)‖ := by ring_nf
        _ ≤ max ‖z + 1‖ ‖-(z - 1)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt ha (by rwa [norm_neg])
    · calc ‖(2 : Ql p)‖ = ‖(z + 1) + -(z - 1)‖ := by ring_nf
        _ ≤ max ‖z + 1‖ ‖-(z - 1)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt hb (by rwa [norm_neg])
  rw [two_le_one hp] at h2
  exact lt_irrefl _ h2

theorem mul_near {p : ℕ} [Fact p.Prime] {a ζ s : Ql p} (hs : ‖s‖ = 1) (ha : ‖a - s‖ < 1) (hζ : ‖ζ - 1‖ < 1) :
    ‖a * ζ - s‖ < 1 := by
  have e : a * ζ - s = (a - s) * ζ + s * (ζ - 1) := by ring
  have h1 : ‖ζ‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := ζ - 1) (y := (1 : Ql p)) (by rw [norm_one]; exact hζ.ne)
    rwa [sub_add_cancel, norm_one, max_eq_right hζ.le] at this
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rwa [norm_mul, h1, mul_one]
  · rwa [norm_mul, hs, one_mul]

theorem inv_near {p : ℕ} [Fact p.Prime] {a s : Ql p} (hs : s = 1 ∨ s = -1) (ha : ‖a - s‖ < 1) : ‖a⁻¹ - s‖ < 1 := by
  have hn : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  have h1 : ‖a‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - s) (y := s) (by rw [hn]; exact ha.ne)
    rwa [sub_add_cancel, hn, max_eq_right ha.le] at this
  have h0 : a ≠ 0 := fun e => by simp [e] at h1
  have e : a⁻¹ - s = -(s * a⁻¹) * (a - s) := by
    field_simp
    linear_combination -hs2
  rw [e, norm_mul, norm_neg, norm_mul, hn, norm_inv, h1, inv_one, one_mul, one_mul]
  exact ha

theorem root_near {p : ℕ} [Fact p.Prime] {z : Ql p} (k : ℕ) (h : z ^ (p ^ k) = 1) : ‖z - 1‖ < 1 := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero, pow_one] at h
    simp [h]
  | succ k ih =>
    have h1 : ‖z ^ p - 1‖ < 1 := ih (by rw [← pow_mul, ← pow_succ']; exact h)
    have hz : ‖z‖ = 1 := by
      have h0 := congrArg norm h
      rw [norm_pow, norm_one] at h0
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h0
    have hp : p.Prime := Fact.out
    let O : Subring (Ql p) :=
      { carrier := {x | ‖x‖ ≤ 1}
        mul_mem' := fun {a b} ha hb => by
          show ‖a * b‖ ≤ 1
          rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
        one_mem' := norm_one.le
        add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
        zero_mem' := by simp
        neg_mem' := fun {a} ha => by simpa using ha }
    have hx : ‖z - 1‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz.le (by simp))
    obtain ⟨s, hs⟩ := exists_add_pow_prime_eq hp (⟨z - 1, hx⟩ : O) 1
    have e : (z - 1) ^ p = (z ^ p - 1) + -((p : Ql p) * (z - 1) * (s : Ql p)) := by
      have := congrArg (fun a : O => (a : Ql p)) hs
      push_cast at this
      simp only [sub_add_cancel, one_pow, mul_one] at this
      rw [this]
      ring
    have hp1 : ‖(p : Ql p)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), norm_algebraMap']
      exact Padic.norm_p_lt_one
    have h2 : ‖(z - 1) ^ p‖ < 1 := by
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 ?_)
      rw [norm_neg, norm_mul, norm_mul, mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ hx (norm_nonneg _) s.2)) hp1
    rw [norm_pow] at h2
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 h2

theorem p_ne_two : B.p ≠ 2 := by have := B.h7; omega

theorem N_pos (D : Datum B) : 0 < D.N := B.fp.out.pos

theorem norm_diamondCharacter_sub_one_lt {χ : Arith D} {n : ℕ} (h : χ.Lev n) (i : Fin D.r) (m : ZMod (B.p ^ n)) : ‖χ.dl i n m - 1‖ < 1 := by
  refine root_near n ?_
  rw [Arith.dl, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul]
  rw [Units.val_eq_one]
  convert h (Pi.single i (m.val : ℤ_[B.p])) using 3
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem norm_secondBlockCharacterValue_sub_one_lt {χ : Arith D} {n : ℕ} (h : χ.Lev n) (i : Fin D.r) (w : RamanujanSelberg.Pl D.K)
    (t : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ) : ‖secondBlockCharacterValue χ i n w t - 1‖ < 1 := by
  unfold secondBlockCharacterValue
  split_ifs
  · exact norm_diamondCharacter_sub_one_lt h i _
  · exact inv_near (Or.inl rfl) (norm_diamondCharacter_sub_one_lt h i _)

theorem unr_val {w : RamanujanSelberg.Pl D.K} {U : WD (LocalCorrespondence.lf w) 1} (h : U.Unr) (τ : (LocalCorrespondence.lf w).W) (hτ : LocalCorrespondence.LF.deg τ = 0) :
    weilCharacterValue U τ = 1 := ((ArtinGaloisProofs.f42.unr_iff).1 h).2 τ hτ

theorem unr_of {w : RamanujanSelberg.Pl D.K} {U : WD (LocalCorrespondence.lf w) 1} (h : ∀ τ, LocalCorrespondence.LF.deg τ = 0 → weilCharacterValue U τ = 1) : U.Unr :=
  (ArtinGaloisProofs.f42.unr_iff).2 ⟨ArtinGaloisProofs.F8B_tor.nil_one U, h⟩

theorem cuspidal_of_isForm₂ {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ := by
  obtain ⟨hc, -, -, -, ⟨ψ, hψ, hne, -⟩, -, -⟩ := h
  refine ⟨hc, by_contra fun hn => hne ?_⟩
  have he : ArtinGalois.Aut.SatakeSpan φ = ⊥ := by
    rw [ArtinGalois.Aut.SatakeSpan, Submodule.span_eq_bot]
    rintro x ⟨hs, -⟩
    exact absurd hs hn
  rw [he] at hψ
  exact (Submodule.mem_bot ℂ).1 hψ

structure At (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) : Prop where
  form : IsForm n χ φ
  ne : n ≠ 0
  ov : PlaceLiesAbove w (D.q i n)

variable {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {i : Fin D.r} {n : ℕ} {w : RamanujanSelberg.Pl D.K}
variable {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem good_ex (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (h : At χ φ i n w) :
    ∃ U V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V ∧ WD.IsSum U 0 V ∧ HasTwoBlockShape ar χ i n U := by
  obtain ⟨V, hV⟩ := ((hS D.K D.N φ (N_pos D) (cuspidal_of_isForm₂ h.form)).1 ar ε r hL w).1
  obtain ⟨V', hd⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex V
  obtain ⟨Φu, hΦu, hu⟩ := ex_unif hC hL.1 h.ov
  obtain ⟨e, he, -, -, -⟩ := ext_data hC h.ov
  let V1 : WD (LocalCorrespondence.lf w) D.N := if PlaceLiesAbove w (D.qt i n) then V else V'
  obtain ⟨U0, hU0, hU0e⟩ := (h.form.2.2.2.2.2.2 i w h.ne h.ov) ar ε r hL V V1 hV
    (fun ho => if_pos ho) (fun ho => by show V.IsDual (if _ then _ else _); rw [if_neg ho]; exact hd)
  have key : ∀ j : Fin D.N, (j.val < B.b + 1 → ∀ τ, LocalCorrespondence.LF.deg τ = 0 → weilCharacterValue (U0 j) τ = 1) ∧
      (B.b + 1 ≤ j.val → ∀ τ t, LocalCorrespondence.LF.deg τ = 0 → Res ar i n w τ t →
        weilCharacterValue (U0 j) τ = B.iC (χ.dl i n (Multiplicative.toAdd (D.lg i n t)))) ∧
      ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ‖B.iC.symm (weilCharacterValue (U0 j) Φ) - (if j.val < B.b + 1 then 1 else -1)‖ < 1 := by
    intro j
    obtain ⟨hlo, hhi⟩ := hU0e e he j
    have hlo' : j.val < B.b + 1 → ∀ τ, LocalCorrespondence.LF.deg τ = 0 → weilCharacterValue (U0 j) τ = 1 := fun hj => unr_val (hlo hj).1
    have hhi' : B.b + 1 ≤ j.val → ∀ τ t, LocalCorrespondence.LF.deg τ = 0 → Res ar i n w τ t →
        weilCharacterValue (U0 j) τ = B.iC (χ.dl i n (Multiplicative.toAdd (D.lg i n t))) := fun hj τ t hτ ht => by
      obtain ⟨y, hy, hv⟩ := ht e he
      exact (hhi hj).1 (ar (LocalCorrespondence.lf w) τ) y t (v_deg0 hL.1 τ hτ) hy hv τ rfl
    refine ⟨hlo', hhi', fun Φ hΦ => ?_⟩
    have hx : ((ar (LocalCorrespondence.lf w) Φu : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) := hu e he
    have hch : ChV ar (U0 j) (ar (LocalCorrespondence.lf w) Φu) (weilCharacterValue (U0 j) Φu) := fun g hg => chv_eq_of_artin_eq hL _ hg
    have hτ0 : LocalCorrespondence.LF.deg (Φu⁻¹ * Φ) = 0 := by rw [deg_mul, deg_inv, hΦu, hΦ]; rfl
    have hsplit : weilCharacterValue (U0 j) Φ = weilCharacterValue (U0 j) Φu * weilCharacterValue (U0 j) (Φu⁻¹ * Φ) := by rw [← weilCharacterValue_mul, mul_inv_cancel_left]
    rw [hsplit, map_mul]
    rcases lt_or_ge j.val (B.b + 1) with hj | hj
    · rw [if_pos hj, hlo' hj _ hτ0, map_one, mul_one]
      exact (hlo hj).2 _ _ hx hch
    · obtain ⟨t, ht⟩ := res_ex hC hL.1 h.ov _ hτ0
      rw [if_neg (by omega), hhi' hj _ t hτ0 ht, RingEquiv.symm_apply_apply]
      refine mul_near (by simp) ?_ (norm_diamondCharacter_sub_one_lt h.form.2.1 i _)
      rw [sub_neg_eq_add]
      exact (hhi hj).2 _ _ hx hch
  by_cases ho : PlaceLiesAbove w (D.qt i n)
  · refine ⟨U0, V, hV, by simpa [V1, ho] using hU0, fun j => ?_⟩
    obtain ⟨h1, h2, h3⟩ := key j
    exact ⟨h1, fun hj τ t hτ ht => by rw [h2 hj τ t hτ ht, secondBlockCharacterValue, if_pos ho], h3⟩
  · obtain ⟨W, hW, hWc⟩ := dual_sum (show WD.IsSum U0 0 V' by simpa [V1, ho] using hU0) (ArtinGaloisProofs.LocalParameterResInd.dual_symm hd)
    refine ⟨W, V, hV, hW, fun j => ?_⟩
    obtain ⟨h1, h2, h3⟩ := key j
    refine ⟨fun hj τ hτ => by rw [hWc, h1 hj τ hτ, inv_one],
      fun hj τ t hτ ht => by rw [hWc, h2 hj τ t hτ ht, secondBlockCharacterValue, if_neg ho, map_inv₀], fun Φ hΦ => ?_⟩
    rw [hWc, map_inv₀]
    refine inv_near ?_ (h3 Φ hΦ)
    split_ifs <;> simp

theorem blocks_ex (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (h : At χ φ i n w) (Φ : (LocalCorrespondence.lf w).W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) : ∃ U, Blocks r Φ φ U := by
  obtain ⟨U, V, hV, hs, hg⟩ := good_ex hC hS hL h
  exact ⟨U, ⟨V, hV, hs⟩, fun j => (hg j).2.2 Φ hΦ⟩

theorem blocks_good (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (h : At χ φ i n w) {Φ : (LocalCorrespondence.lf w).W}
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) {U : Fin D.N → WD (LocalCorrespondence.lf w) 1} (hU : Blocks r Φ φ U) : HasTwoBlockShape ar χ i n U := by
  obtain ⟨W, V, hV, hs, hg⟩ := good_ex hC hS hL h
  obtain ⟨⟨V2, hV2, hs2⟩, hsh⟩ := hU
  have hiso := ((hS D.K D.N φ (N_pos D) (cuspidal_of_isForm₂ h.form)).1 ar ε r hL w).2.1 V V2 hV hV2
  intro j
  obtain ⟨k, hk⟩ := sum_match (ArtinGaloisProofs.l3b.isSum_of_iso₂ hs hiso) hs2 j
  have hjk : decide (j.val < B.b + 1) = decide (k.val < B.b + 1) := by
    refine pos_neg (p_ne_two (B := B)) (z := B.iC.symm (weilCharacterValue (U j) Φ)) ?_ ?_
    · simpa [weilCharacterValue] using hsh j
    · rw [hk]; simpa using (hg k).2.2 Φ hΦ
  have hiff : j.val < B.b + 1 ↔ k.val < B.b + 1 := by simpa using hjk
  obtain ⟨g1, g2, g3⟩ := hg k
  refine ⟨fun hj τ hτ => by rw [hk]; exact g1 (hiff.1 hj) τ hτ,
    fun hj τ t hτ ht => by rw [hk]; exact g2 (by have := hiff.2; omega) τ t hτ ht, fun Φ' hΦ' => ?_⟩
  rw [hk]
  simp only [hiff]
  exact g3 Φ' hΦ'

end ArtinGaloisProofs.F8_blocks
