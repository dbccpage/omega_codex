import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.UpperTriangular
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
open AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section adapt2
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ]

theorem padicResidue_zero : rd (0 : Ql p) = 0 := by exact_mod_cast padicResidue_natCast₂ (p := p) 0
theorem padicResidue_one₂ : rd (1 : Ql p) = 1 := by exact_mod_cast padicResidue_natCast₂ (p := p) 1

theorem norm_lt_one_of_rd_eq_zero {x : Ql p} (hx : ‖x‖ ≤ 1) (h : rd x = 0) : ‖x‖ < 1 := by
  have := (residue_eq_iff_norm_sub_lt_one₂ hx (by simp : ‖(0 : Ql p)‖ ≤ 1)).1 (by rw [h, padicResidue_zero])
  simpa using this

theorem adapt_res (hp2 : p ≠ 2) (H H' : Subgroup Γ) (hH' : H' ≤ H)
    (hflip : ∀ a ∈ H, ∀ b ∈ H, a ∉ H' → b ∉ H' → a * b ∈ H')
    (R : Γ → Matrix (Fin p) (Fin p) (Ql p)) (hR : ∀ a ∈ H, ∀ b ∈ H, R (a * b) = R a * R b) (hR1 : R 1 = 1)
    (hI : ∀ g ∈ H, Int (R g)) (E : Cf p) (hE : FiniteDimensional ℚ_[p] E) (hRE : ∀ g ∈ H, ∀ i j, R g i j ∈ E)
    (hu : ∀ g ∈ H', (rdM (R g) - 1) ^ p = 0) (g₁ : Γ) (hg₁ : g₁ ∈ H) (hg₁' : g₁ ∉ H') :
    ∃ (Q Q' : Matrix (Fin p) (Fin p) (Ql p)) (ε : Fin p → Ql p), Int Q ∧ Int Q' ∧ Q * Q' = 1 ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ g ∈ H, ∀ i j, j < i → ‖(Q' * R g * Q) i j‖ < 1) ∧
      (∀ g ∈ H', ∀ i, ‖(Q' * R g * Q) i i - 1‖ < 1) ∧
      (∀ g ∈ H, g ∉ H' → ∀ i, ‖(Q' * R g * Q) i i - ε i‖ < 1) := by
  classical
  have : CharP (kl p) p := charP_kl
  have hRinv : ∀ g ∈ H, R g * R g⁻¹ = 1 := fun g h => by rw [← hR g h g⁻¹ (H.inv_mem h), mul_inv_cancel, hR1]
  have hRinv' : ∀ g ∈ H, R g⁻¹ * R g = 1 := fun g h => by rw [← hR g⁻¹ (H.inv_mem h) g h, inv_mul_cancel, hR1]
  let φ : H →* GL (Fin p) (kl p) :=
    { toFun := fun g => ⟨rdM (R g), rdM (R (g : Γ)⁻¹),
        by rw [← rdM_mul (hI _ g.2) (hI _ (H.inv_mem g.2)), hRinv _ g.2, rdM_one],
        by rw [← rdM_mul (hI _ (H.inv_mem g.2)) (hI _ g.2), hRinv' _ g.2, rdM_one]⟩
      map_one' := Units.ext (by show rdM (R ((1 : H) : Γ)) = 1; rw [Subgroup.coe_one, hR1, rdM_one])
      map_mul' := fun a b => Units.ext (by
        show rdM (R ((a * b : H) : Γ)) = rdM (R a) * rdM (R b)
        rw [Subgroup.coe_mul, hR _ a.2 _ b.2, rdM_mul (hI _ a.2) (hI _ b.2)]) }
  have hφ : ∀ g : H, (φ g).val = rdM (R g) := fun _ => rfl
  let P := (H'.subgroupOf H).map φ
  obtain ⟨hfin, -⟩ := LocalLiftingRing.oEx p E hE
  have hF₀ : (Set.range (rs E)).Finite := by
    have : Set.range (rs E) = ((rs E).range : Set (kl p)) := rfl
    rw [this]; exact Set.toFinite _
  have hent : ∀ g ∈ H, ∀ i j, rdM (R g) i j ∈ Set.range (rs E) := fun g h i j => by
    refine ⟨⟨R g i j, mem_coefficientRing_iff.2 ⟨hRE g h i j, hI g h i j⟩⟩, ?_⟩
    rw [rs, RingHom.comp_apply]
    exact (rd_coe₂ _).symm
  have hPfin : Finite P := by
    refine Set.Finite.to_subtype ((finite_GL _ hF₀).subset ?_)
    rintro x ⟨y, -, rfl⟩ i j
    rw [hφ]; exact hent y y.2 i j
  have hpow : ∀ y : H, (y : Γ) ∈ H' → φ y ^ p = 1 := fun y hy => Units.ext (by
    rw [Units.val_pow_eq_pow_val, hφ, Units.val_one]
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have h0 := hu y hy
    rwa [sub_pow_char_of_commute (R := Matrix (Fin p) (Fin p) (kl p)) p (Commute.one_right _), one_pow,
      sub_eq_zero] at h0)
  have hPp : IsPGroup p P := by
    rw [IsPGroup.iff_orderOf]
    intro x
    obtain ⟨y, hy, hyx⟩ := x.2
    have hx : x ^ p = 1 := Subtype.ext (by
      rw [Subgroup.coe_pow, ← hyx, hpow y (Subgroup.mem_subgroupOf.1 hy), Subgroup.coe_one])
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 (orderOf_dvd_of_pow_eq_one hx) with h | h
    · exact ⟨0, by rw [h, pow_zero]⟩
    · exact ⟨1, by rw [h, pow_one]⟩
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd : g₁ ^ p ∉ H' := hk ▸ odd_pow_not_mem hflip hg₁ hg₁' k
  let g₂ : H := ⟨g₁ ^ p, H.pow_mem hg₁ p⟩
  let sb := φ g₂
  have hg11 : g₁ * g₁ ∈ H' := hflip g₁ hg₁ g₁ hg₁ hg₁' hg₁'
  have hss : sb * sb = 1 := by
    have e : g₂ * g₂ = (⟨g₁ * g₁, H.mul_mem hg₁ hg₁⟩ : H) ^ p := Subtype.ext (by
      simp only [Subgroup.coe_mul, Subgroup.coe_pow, g₂]
      rw [← pow_add, ← two_mul, pow_mul, sq])
    rw [← map_mul, e, map_pow, hpow _ hg11]
  have hN : ∀ x ∈ P, sb * x * sb ∈ P := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨g₂ * y * g₂, Subgroup.mem_subgroupOf.2 ?_, by rw [map_mul, map_mul]⟩
    have hy' : (y : Γ) ∈ H' := Subgroup.mem_subgroupOf.1 hy
    have ha : g₁ ^ p * y ∉ H' := fun h => hodd (by
      have := H'.mul_mem h (H'.inv_mem hy'); rwa [mul_inv_cancel_right] at this)
    exact hflip _ (H.mul_mem g₂.2 y.2) _ g₂.2 ha hodd
  obtain ⟨Qt, hQP, hQs⟩ := tri hp2 p P hPfin hPp sb hss hN
  choose f hf using fun i j => exists_rd_eq₂ (Qt.val i j)
  let Qm : Matrix (Fin p) (Fin p) (Ql p) := Matrix.of fun i j => f i j
  have hQmI : Int Qm := fun i j => (hf i j).1
  have hQmr : rdM Qm = Qt.val := by ext i j; exact (hf i j).2
  have hdet : ‖Qm.det‖ = 1 := by
    refine le_antisymm (det_le hQmI) (not_lt.1 fun h => ?_)
    have h1 : rd Qm.det = 0 := by
      rw [(residue_eq_iff_norm_sub_lt_one₂ (det_le hQmI) (by simp : ‖(0 : Ql p)‖ ≤ 1)).2 (by simpa using h), padicResidue_zero]
    rw [rd_det_eq_det_rdM hQmI, hQmr] at h1
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit Qt) |>.ne_zero h1
  obtain ⟨hQm'I, hQQ'⟩ := inv_int hQmI hdet
  set Qm' := Qm⁻¹
  have hQ'Q : Qm' * Qm = 1 := mul_eq_one_comm.mp hQQ'
  have hQm'r : rdM Qm' = (Qt⁻¹).val := by
    have h1 : rdM Qm' * Qt.val = 1 := by rw [← hQmr, ← rdM_mul hQm'I hQmI, hQ'Q, rdM_one]
    calc rdM Qm' = rdM Qm' * (Qt.val * (Qt⁻¹).val) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]
      _ = (Qt⁻¹).val := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hconj : ∀ g (hg : g ∈ H), rdM (Qm' * R g * Qm) = (Qt⁻¹ * φ ⟨g, hg⟩ * Qt).val := fun g h => by
    rw [rdM_mul (hQm'I.mul (hI g h)) hQmI, rdM_mul hQm'I (hI g h), hQm'r, hQmr, Units.val_mul, Units.val_mul]
    rfl
  have hint : ∀ g ∈ H, Int (Qm' * R g * Qm) := fun g h => (hQm'I.mul (hI g h)).mul hQmI
  let eps0 : Fin p → kl p := fun i => (Qt⁻¹ * sb * Qt).val i i
  let ε : Fin p → Ql p := fun i => if eps0 i = 1 then 1 else -1
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by
    by_cases h : eps0 i = 1
    · left; simp [ε, h]
    · right; simp [ε, h]
  have hrdε : ∀ i, rd (ε i) = eps0 i := fun i => by
    by_cases h : eps0 i = 1
    · simp only [ε, h, if_true, padicResidue_one₂]
    · simp only [ε, h, if_false]
      rw [show eps0 i = -1 from (hQs.2 i).resolve_left h]
      exact_mod_cast rd_intCast_eq (p := p) (-1)
  have hout : ∀ g (hg : g ∈ H), g ∉ H' → (∀ i j, j < i → (Qt⁻¹ * φ ⟨g, hg⟩ * Qt).val i j = 0) ∧
      ∀ i, (Qt⁻¹ * φ ⟨g, hg⟩ * Qt).val i i = eps0 i := by
    intro g hg hg' 
    have hh : (g₁ ^ p)⁻¹ * g ∈ H' := hflip _ (H.inv_mem g₂.2) _ hg (fun h => hodd (by simpa using H'.inv_mem h)) hg'
    let h : H := ⟨(g₁ ^ p)⁻¹ * g, H.mul_mem (H.inv_mem g₂.2) hg⟩
    have e : (⟨g, hg⟩ : H) = g₂ * h := Subtype.ext (by simp [h, g₂])
    have e2 : Qt⁻¹ * φ ⟨g, hg⟩ * Qt = (Qt⁻¹ * sb * Qt) * (Qt⁻¹ * φ h * Qt) := by
      rw [e, map_mul]; show Qt⁻¹ * (sb * φ h) * Qt = _; group
    have hU := hQP (φ h) ⟨h, Subgroup.mem_subgroupOf.2 hh, rfl⟩
    have hm := upperTriangular_mul₃ hQs.1 hU.1
    rw [e2, Units.val_mul]
    exact ⟨fun i j hij => hm.1 i j hij, fun i => by rw [hm.2, hU.2, mul_one]⟩
  refine ⟨Qm, Qm', ε, hQmI, hQm'I, hQQ', hε, ?_, ?_, ?_⟩
  · intro g hg i j hij
    refine norm_lt_one_of_rd_eq_zero (hint g hg i j) ?_
    have := congrFun (congrFun (hconj g hg) i) j
    simp only [rdM, Matrix.map_apply] at this
    rw [this]
    by_cases hg' : g ∈ H'
    · exact (hQP (φ ⟨g, hg⟩) ⟨⟨g, hg⟩, Subgroup.mem_subgroupOf.2 hg', rfl⟩).1 i j hij
    · exact (hout g hg hg').1 i j hij
  · intro g hg i
    have h := hH' hg
    rw [← residue_eq_iff_norm_sub_lt_one₂ (hint g h i i) (by simp : ‖(1 : Ql p)‖ ≤ 1), padicResidue_one₂]
    have := congrFun (congrFun (hconj g h) i) i
    simp only [rdM, Matrix.map_apply] at this
    rw [this]
    exact (hQP (φ ⟨g, h⟩) ⟨⟨g, h⟩, Subgroup.mem_subgroupOf.2 hg, rfl⟩).2 i
  · intro g hg hg' i
    have hεn : ‖ε i‖ ≤ 1 := by rcases hε i with e | e <;> simp [e]
    rw [← residue_eq_iff_norm_sub_lt_one₂ (hint g hg i i) hεn, hrdε]
    have := congrFun (congrFun (hconj g hg) i) i
    simp only [rdM, Matrix.map_apply] at this
    rw [this]
    exact (hout g hg hg').2 i
end adapt2
end ArtinGaloisProofs.SchurConjugationElimination
