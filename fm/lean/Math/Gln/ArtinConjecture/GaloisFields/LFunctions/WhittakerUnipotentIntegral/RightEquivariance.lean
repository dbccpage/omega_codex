import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.LeftEquivariance
import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.ShellPartition
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralEq
variable {x : LF} {k : ℕ}

theorem I_elem {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 1)} (hE : IsElementaryFunction D f m Φ) (p : UnipotentIndex (k + 1)) (a : x.K)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K) (hM : M.det ≠ 0) :
    CompanionCharacterIntegral D Φ (unip (Pi.single p a) * M) = (psiN D (Pi.single p a))⁻¹ * CompanionCharacterIntegral D Φ M := by
  have := D.haar
  have hq1 : p.1.1.val < p.1.2.val := p.2
  have hle : p.1.2.val ≤ k := Nat.lt_succ_iff.mp p.1.2.isLt
  rcases hle.lt_or_eq with hp | hp
  · have hqq : qq p ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [qq] at this
    have hqj : qj p hp ≠ qq p := by
      intro h; have := congrArg Fin.val h; simp [qq, qj] at this; omega
    have hpt : ∀ c, psiL D (c + Pi.single (qq p) (-(a * c (qj p hp)))) = psiL D c := by
      intro c
      rw [psiL_add_single, if_neg, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
      simp [qq]; omega
    have hae : ∀ᵐ c ∂(Measure.pi fun _ : Fin (k + 1) => D.dx),
        psiL D c * Φ (cm c * (unip (Pi.single p a) * M)) =
        (psiN D (Pi.single p a))⁻¹ * (psiL D (c + Pi.single (qq p) (-(a * c (qj p hp)))) *
          Φ (cm (c + Pi.single (qq p) (-(a * c (qj p hp)))) * M)) := by
      filter_upwards [ArtinGaloisProofs.z6int2.null_zero D k] with c hc
      have hc' : c 0 ≠ 0 := hc
      have hc0 : (c + Pi.single (qq p) (-(a * c (qj p hp))) : Fin (k + 1) → x.K) 0 ≠ 0 := by
        simpa [Pi.single_apply, Ne.symm hqq] using hc'
      have hY : (cm (c + Pi.single (qq p) (-(a * c (qj p hp)))) * M).det ≠ 0 := by
        rw [det_mul]; refine mul_ne_zero ?_ hM
        exact norm_ne_zero_iff.1 (by rw [ArtinGaloisProofs.z6int2.cm_det]; exact norm_ne_zero_iff.2 hc0)
      rw [← Matrix.mul_assoc, cm_mul_mid c p hp a, Matrix.mul_assoc,
        phi_left hE _ _ (unip_single_inv _ a) _ hY, unipotentCharacter_single_pp, hpt]
      ring
    have hmeas : Measurable fun c : Fin (k + 1) → x.K => -(a * c (qj p hp)) :=
      (continuous_const.mul (continuous_apply (qj p hp))).neg.measurable
    have hind : ∀ c c' : Fin (k + 1) → x.K, (∀ s, s ≠ qq p → c s = c' s) →
        -(a * c (qj p hp)) = -(a * c' (qj p hp)) := fun c c' h => by rw [h _ hqj]
    have hsh := shear_int D (qq p) (fun c => -(a * c (qj p hp))) hmeas hind (fun c => psiL D c * Φ (cm c * M))
    unfold CompanionCharacterIntegral
    rw [integral_congr_ae hae, integral_const_mul, hsh]
  · have hall : ∀ c, psiL D c * Φ (cm c * (unip (Pi.single p a) * M)) =
        (psiN D (Pi.single p a))⁻¹ * (psiL D (c + Pi.single (qq p) a) * Φ (cm (c + Pi.single (qq p) a) * M)) := by
      intro c
      rw [← Matrix.mul_assoc, cm_mul_last c p hp a, psiL_add_single, unipotentCharacter_single]
      have e : ((qq p).val + 1 = k + 1) ↔ (p.1.1.val + 1 = p.1.2.val) := by simp [qq]; omega
      rw [if_congr e rfl rfl]
      have hne : (D.ψ (if p.1.1.val + 1 = p.1.2.val then a else 0) : ℂ) ≠ 0 := Circle.coe_ne_zero _
      field_simp
    unfold CompanionCharacterIntegral
    simp_rw [hall]
    rw [integral_const_mul]
    congr 1
    exact shear_int D (qq p) (fun _ => a) measurable_const (fun _ _ _ => rfl) (fun c => psiL D c * Φ (cm c * M))

theorem mulCoords_single_update (v : UnipotentIndex (k + 1) → x.K) (p0 : UnipotentIndex (k + 1)) (hmax : ∀ p, v p ≠ 0 → p.1.1.val ≤ p0.1.1.val) :
    ArtinGaloisProofs.z6dec.pm (Pi.single p0 (v p0)) (Function.update v p0 0) = v := by
  funext s
  simp only [ArtinGaloisProofs.z6dec.pm]
  rw [ArtinGaloisProofs.z6dec.expand _ _ s.2, Finset.sum_eq_zero]
  · show (Pi.single p0 (v p0) : UnipotentIndex (k + 1) → x.K) s + Function.update v p0 0 s + 0 = v s
    by_cases hs : s = p0
    · subst hs; simp
    · simp [Pi.single_apply, hs, Function.update_apply]
  · intro l _
    split_ifs with hl
    · rw [unip_single, if_neg (ne_of_lt hl.1)]
      split_ifs with h2
      · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt _ hl.2]
        have hp0 : p0.1.1.val < p0.1.2.val := p0.2
        have hne : (⟨(l, s.1.2), hl.2⟩ : UnipotentIndex (k + 1)) ≠ p0 := by
          intro h
          have := congrArg (fun q : UnipotentIndex (k + 1) => q.1.1.val) h
          simp only at this
          rw [h2.2] at this; omega
        rw [Function.update_of_ne hne]
        have hz : v ⟨(l, s.1.2), hl.2⟩ = 0 := by
          by_contra hv
          have := hmax _ hv
          simp only at this
          rw [h2.2] at this; omega
        rw [hz, mul_zero]
      · rw [zero_mul]
    · rfl

theorem unip_zero {n : ℕ} : unip (0 : UnipotentIndex n → x.K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [unip, Matrix.one_apply_eq]
  · simp [unip, h, Matrix.one_apply]

theorem unipotentCharacter_zero {n : ℕ} (D : Ms x) : psiN D (0 : UnipotentIndex n → x.K) = 1 := by
  unfold psiN
  rw [unip_zero]
  have : (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then (1 : Matrix (Fin n) (Fin n) x.K) i j else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      split_ifs with h
      · rw [Matrix.one_apply_ne]; intro e; rw [e] at h; omega
      · rfl
  rw [this, AddChar.map_zero_eq_one, Circle.coe_one]

theorem I_unip {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 1)} (hE : IsElementaryFunction D f m Φ) :
    ∀ (N : ℕ) (v : UnipotentIndex (k + 1) → x.K), (Finset.univ.filter fun p => v p ≠ 0).card ≤ N →
      ∀ M : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K, M.det ≠ 0 →
        CompanionCharacterIntegral D Φ (unip v * M) = (psiN D v)⁻¹ * CompanionCharacterIntegral D Φ M := by
  intro N
  induction N with
  | zero =>
    intro v hv M _
    have h0 : v = 0 := by
      funext p; by_contra hp
      have hp' : v p ≠ 0 := hp
      have hmem : p ∈ Finset.univ.filter fun p => v p ≠ 0 := by simp [hp']
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hv)] at hmem; simp at hmem
    subst h0
    rw [unip_zero, unipotentCharacter_zero, Matrix.one_mul, inv_one, one_mul]
  | succ N ih =>
    intro v hv M hM
    by_cases h0 : v = 0
    · subst h0; rw [unip_zero, unipotentCharacter_zero, Matrix.one_mul, inv_one, one_mul]
    obtain ⟨p1, hp1⟩ : ∃ p, v p ≠ 0 := by
      by_contra h; push Not at h; exact h0 (funext h)
    have hne : (Finset.univ.filter fun p => v p ≠ 0).Nonempty := ⟨p1, by simp [hp1]⟩
    obtain ⟨p0, hp0, hmax⟩ := Finset.exists_max_image _ (fun p : UnipotentIndex (k + 1) => p.1.1.val) hne
    have hmax' : ∀ p, v p ≠ 0 → p.1.1.val ≤ p0.1.1.val := fun p hp => hmax p (by simp [hp])
    have hcard : (Finset.univ.filter fun p => Function.update v p0 0 p ≠ 0).card ≤ N := by
      have hsub : (Finset.univ.filter fun p => Function.update v p0 0 p ≠ 0) =
          (Finset.univ.filter fun p => v p ≠ 0).erase p0 := by
        ext p; by_cases hp : p = p0 <;> simp [hp, Function.update_apply]
      rw [hsub, Finset.card_erase_of_mem hp0]; omega
    have hu : unip v = unip (Pi.single p0 (v p0)) * unip (Function.update v p0 0) := by
      rw [← ArtinGaloisProofs.z6dec.unip_mulCoords, mulCoords_single_update v p0 hmax']
    have hpsi : psiN D v = psiN D (Pi.single p0 (v p0)) * psiN D (Function.update v p0 0) := by
      rw [← ArtinGaloisProofs.z6dec.unipotentCharacter_mulCoords, mulCoords_single_update v p0 hmax']
    have hdet : (unip (Function.update v p0 0) * M).det ≠ 0 := by rw [det_mul, det_unip, one_mul]; exact hM
    rw [hu, Matrix.mul_assoc, I_elem hE _ _ _ hdet, ih _ hcard M hM, hpsi, mul_inv]
    ring

theorem I_right {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 1)} (hE : IsElementaryFunction D f m Φ)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K) (hM : M.det ≠ 0) (j : x.G (k + 1)) (hj : InPrincipalCongruenceSubgroup m j.val) :
    CompanionCharacterIntegral D Φ (M * j.val) = CompanionCharacterIntegral D Φ M := by
  have := D.haar
  obtain ⟨jG, hval, hmem⟩ := ArtinGaloisProofs.ElementaryZetaIntegral.exists_mem_congruence_of_inK hE.1 hj
  have hjj : jG = j := Units.ext hval
  subst hjj
  unfold CompanionCharacterIntegral
  refine integral_congr_ae ?_
  filter_upwards [ArtinGaloisProofs.z6int2.null_zero D k] with c hc
  have hc' : c 0 ≠ 0 := hc
  have hY : (cm c * M).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [ArtinGaloisProofs.z6int2.cm_det]; exact norm_ne_zero_iff.2 hc')) hM
  have h2 := ArtinGaloisProofs.ElementaryZetaIntegral.phi_mul hE (GeneralLinearGroup.mkOfDetNeZero (cm c * M) hY) jG hmem
  rw [← Matrix.mul_assoc]
  congr 1

theorem iEqP_main : ArtinGalois.ShellSumWhittakerSupport.CompanionIntegralEquivariant := by
  unfold ArtinGalois.ShellSumWhittakerSupport.CompanionIntegralEquivariant
  intro x n D f m Φ hn hE
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨fun v M hM => I_unip hE _ v le_rfl M hM, fun M j hM hj => I_right hE M hM j hj⟩

end ArtinGaloisProofs.UnipotentIntegralEq
