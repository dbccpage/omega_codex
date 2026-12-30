import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterFiniteness.MaximalCompactGL1
set_option autoImplicit false
open LocalCorrespondence Representation NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RankOneCharacterFiniteness

theorem finite_restr (x : LocalCorrespondence.LF) (M : ℕ) {ι : Type} (ω : ι → (x.Kˣ →* ℂˣ))
    (h : ∀ i (z : x.Kˣ), ‖(z : x.K)‖ = 1 → ‖(z : x.K) - 1‖ < (x.q : ℝ) ^ (-(M : ℤ)) → ω i z = 1) :
    (Set.range fun i => fun k : RamanujanSelberg.KO x.v 1 => ω i (Matrix.GeneralLinearGroup.det (k : x.G 1))).Finite := by
  set H := RamanujanSelberg.KO x.v 1
  let χ : ι → (H →* ℂˣ) := fun i => (ω i).comp (Matrix.GeneralLinearGroup.det.comp H.subtype)
  let J : Subgroup H := ⨅ i, (χ i).ker
  have hJn : J.Normal := Subgroup.normal_iInf_normal fun i => MonoidHom.normal_ker _
  have hcpt : CompactSpace H := isCompact_iff_compactSpace.mp ArtinGaloisProofs.f44.isCompact_integralGL₅
  have hqpos : (0 : ℝ) < (x.q : ℝ) ^ (-(M : ℤ)) := zpow_pos (by have := q_gt x; linarith) _
  have hJo : IsOpen (J : Set H) := by
    apply Subgroup.isOpen_of_mem_nhds J (g := 1)
    let B : Set H := {k | ‖(k : x.G 1).val 0 0 - 1‖ < (x.q : ℝ) ^ (-(M : ℤ))}
    have hc : Continuous fun k : H => (k : x.G 1).val 0 0 - 1 :=
      ((Units.continuous_val.matrix_elem 0 0).comp continuous_subtype_val).sub continuous_const
    have hBo : IsOpen B := isOpen_lt (continuous_norm.comp hc) continuous_const
    have h1 : (1 : H) ∈ B := by
      show ‖((1 : H) : x.G 1).val 0 0 - 1‖ < _
      simp
      exact pow_pos (by linarith [q_gt x]) _
    refine Filter.mem_of_superset (hBo.mem_nhds h1) ?_
    intro k hk
    simp only [J, SetLike.mem_coe, Subgroup.mem_iInf, MonoidHom.mem_ker]
    intro i
    have hdet : ((Matrix.GeneralLinearGroup.det (k : x.G 1) : x.Kˣ) : x.K) = (k : x.G 1).val 0 0 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique]; rfl
    apply h i
    · show ‖((Matrix.GeneralLinearGroup.det (k : x.G 1) : x.Kˣ) : x.K)‖ = 1
      rw [hdet]; exact norm_entry_eq_one_of_mem_maximalCompact _ k.2
    · show ‖((Matrix.GeneralLinearGroup.det (k : x.G 1) : x.Kˣ) : x.K) - 1‖ < _
      rw [hdet]; exact hk
  have hfin : Finite (H ⧸ J) := Subgroup.quotient_finite_of_isOpen J hJo
  set N := Nat.card (H ⧸ J)
  have hN : 0 < N := Nat.card_pos
  let R : Set ℂˣ := {u | u ^ N = 1}
  have hR : R.Finite := by
    refine ((Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.preimage Units.val_injective.injOn).subset ?_
    intro u hu
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_nthRoots hN, ← Units.val_pow_eq_pow_val, hu, Units.val_one]
  have hP : (Set.pi Set.univ fun _ : H ⧸ J => R).Finite := Set.Finite.pi fun _ => hR
  refine (hP.image fun F : H ⧸ J → ℂˣ => fun k : H => F (QuotientGroup.mk k)).subset ?_
  rintro _ ⟨i, rfl⟩
  have hle : J ≤ (χ i).ker := iInf_le _ i
  refine ⟨QuotientGroup.lift J (χ i) hle, ?_, ?_⟩
  · intro q _
    show (QuotientGroup.lift J (χ i) hle q) ^ N = 1
    rw [← map_pow, pow_card_eq_one', map_one]
  · funext k
    rfl

theorem pick {ι β : Type} (F : ι → β) (h : (Set.range F).Finite) :
    ∃ (k : ℕ) (g : Fin k → ι), ∀ i, ∃ j, F (g j) = F i := by
  have := h.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range F)
  have hc : ∀ j : Fin k, ∃ i, F i = (e.symm j : β) := fun j => (e.symm j).2
  choose g hg using hc
  exact ⟨k, g, fun i => ⟨e ⟨F i, i, rfl⟩, by rw [hg, Equiv.symm_apply_apply]⟩⟩

theorem exps_eq (x : LocalCorrespondence.LF) (b c : ℂ) (A B : ℤ) (hc : c ≠ 0)
    (h : ∀ s : ℂ, b * (x.q : ℂ) ^ (-((A : ℂ) * s)) = c * (x.q : ℂ) ^ (-((B : ℂ) * s))) : A = B := by
  have h0 := h 0
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at h0
  subst h0
  have h1 := h 1
  rw [mul_one, mul_one] at h1
  have h2 := mul_left_cancel₀ hc h1
  rw [← Int.cast_neg, ← Int.cast_neg, Complex.cpow_intCast, Complex.cpow_intCast] at h2
  have h3 := congrArg (‖·‖) h2
  simp only [norm_zpow, Complex.norm_natCast] at h3
  have hq := q_gt x
  have := zpow_right_injective₀ (by linarith) (ne_of_gt hq) h3
  omega

def degHom (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

theorem deg_mul {x : LocalCorrespondence.LF} (w w' : x.W) : LocalCorrespondence.LF.deg (w * w') = LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w' := by
  show (degHom x (w * w')).toAdd = (degHom x w).toAdd + (degHom x w').toAdd
  simp

theorem deg_zpow {x : LocalCorrespondence.LF} (w : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (w ^ k) = k * LocalCorrespondence.LF.deg w := by
  show (degHom x (w ^ k)).toAdd = k * (degHom x w).toAdd
  simp [map_zpow]

variable {x : LocalCorrespondence.LF}

theorem unramifiedTwist_of_eq_on_units {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (V U : WD x 1) (ω ω' : x.Kˣ →* ℂˣ) (Φ : x.W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (hV : ∀ w, V.ρ w 0 0 = ω (a x w)) (hU : ∀ w, U.ρ w 0 0 = ω' (a x w))
    (h : ∀ z : x.Kˣ, ‖(z : x.K)‖ = 1 → ω z = ω' z) : ArtinGalois.ConverseMainTheoremsReduction.UTw V U := by
  set s : ℂˣ := ω (a x Φ) * (ω' (a x Φ))⁻¹ with hs
  have key : ∀ w, ω' (a x w) = s ^ (LocalCorrespondence.LF.deg w) * ω (a x w) := by
    intro w
    set k := LocalCorrespondence.LF.deg w
    have hw0 : LocalCorrespondence.LF.deg (Φ ^ k * w) = 0 := by rw [deg_mul, deg_zpow, hΦ]; ring
    have hn : ‖(a x (Φ ^ k * w) : x.K)‖ = 1 := by rw [(ha x).2.1, hw0]; simp
    have e := h _ hn
    rw [map_mul, map_zpow, map_mul, map_zpow, map_mul, map_zpow] at e
    rw [hs, mul_zpow, inv_zpow]
    calc ω' (a x w) = (ω' (a x Φ) ^ k)⁻¹ * (ω' (a x Φ) ^ k * ω' (a x w)) := by rw [inv_mul_cancel_left]
      _ = (ω' (a x Φ) ^ k)⁻¹ * (ω (a x Φ) ^ k * ω (a x w)) := by rw [e]
      _ = ω (a x Φ) ^ k * (ω' (a x Φ) ^ k)⁻¹ * ω (a x w) := by
        rw [← mul_assoc, mul_comm (ω' (a x Φ) ^ k)⁻¹]
  have key' : ∀ w, (ω' (a x w) : ℂ) = (s : ℂ) ^ (LocalCorrespondence.LF.deg w) * ω (a x w) := by
    intro w; rw [key w, Units.val_mul, Units.val_zpow_eq_zpow_val]
  have hq0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := q_gt_nat x; omega)
  have hq1 : (x.q : ℂ) ≠ 1 := by
    rw [Ne, Nat.cast_eq_one]; have := q_gt_nat x; omega
  have hlog : Complex.log (x.q : ℂ) ≠ 0 := by
    intro h0
    have := Complex.exp_log hq0
    rw [h0, Complex.exp_zero] at this
    exact hq1 this.symm
  set z : ℂ := Complex.log (s : ℂ) / Complex.log (x.q : ℂ)
  have hnrm : ∀ w : x.W, LocalCorrespondence.LF.nrm z w = (s : ℂ) ^ (LocalCorrespondence.LF.deg w) := by
    intro w
    unfold LocalCorrespondence.LF.nrm
    rw [Complex.cpow_int_mul, Complex.cpow_def_of_ne_zero hq0]
    have : Complex.log (x.q : ℂ) * z = Complex.log (s : ℂ) := by
      simp only [z]; field_simp
    rw [this, Complex.exp_log s.ne_zero]
  unfold ArtinGalois.ConverseMainTheoremsReduction.UTw WD.IsSum
  refine ⟨z, by simp, fun _ => 1, by simp, fun _ => ⟨?_, fun w => ?_⟩⟩
  · rw [N_zero U, N_zero V]; simp
  · apply matrix_fin_one_ext₃
    simp only [mul_one, one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hU, hV, key', hnrm]

end ArtinGaloisProofs.RankOneCharacterFiniteness
