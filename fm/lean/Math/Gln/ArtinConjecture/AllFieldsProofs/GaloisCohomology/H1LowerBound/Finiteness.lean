import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.IntegralRepresentation
set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge ArtinGalois.TateEulerIntegralRep
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1LowerBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

instance nzPow (k : ℕ) : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem isOpen_fiber (k : ℕ) (c : ZMod (p ^ k)) : IsOpen {x : ℤ_[p] | PadicInt.toZModPow k x = c} := by
  rw [Metric.isOpen_iff]
  intro y hy
  refine ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, fun x hx => ?_⟩
  have h : ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := (mem_ball_iff_norm.1 hx).le
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero] at h
  simp only [Set.mem_setOf_eq] at hy ⊢
  rw [h, hy]

variable {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

theorem smooth_modPrimePowAction (hI : IntRep p H R) (k : ℕ) : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 (modPrimePowAction p k H R) := by
  let S : Set (Matrix (Fin m) (Fin m) ℤ_[p]) := {A | A.map (PadicInt.toZModPow k) = 1}
  have hS : IsOpen S := by
    have e : S = ⋂ i, ⋂ j, {A : Matrix (Fin m) (Fin m) ℤ_[p] |
        PadicInt.toZModPow k (A i j) = (1 : Matrix (Fin m) (Fin m) (ZMod (p ^ k))) i j} := by
      ext A; simp only [S, Set.mem_setOf_eq, Set.mem_iInter, ← Matrix.ext_iff, Matrix.map_apply]
    rw [e]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hc : Continuous (fun A : Matrix (Fin m) (Fin m) ℤ_[p] => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hc.isOpen_preimage {x : ℤ_[p] | PadicInt.toZModPow k x = (1 : Matrix (Fin m) (Fin m) (ZMod (p ^ k))) i j}
      (isOpen_fiber k _)
  have hU : IsOpen ((H : Set (Γ p)) ∩ R ⁻¹' S) := hI.cont.isOpen_inter_preimage hI.isOpen hS
  have h1U : (1 : Γ p) ∈ (H : Set (Γ p)) ∩ R ⁻¹' S := ⟨H.one_mem, by
    simp only [Set.mem_preimage, S, Set.mem_setOf_eq, hI.one]; exact Matrix.map_one _ (map_zero _) (map_one _)⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
  refine ⟨N, fun a j hj => ?_⟩
  obtain ⟨hjH, hjS⟩ := hN hj
  by_cases ha : a ∈ H
  · have haj : a * j ∈ H := H.mul_mem ha hjH
    simp only [modPrimePowAction, if_pos ha, if_pos haj, hI.mul a ha j hjH, Matrix.map_mul]
    rw [show (R j).map (PadicInt.toZModPow k) = 1 from hjS, mul_one]
  · have haj : a * j ∉ H := fun h => ha (by simpa using H.mul_mem h (H.inv_mem hjH))
    simp only [modPrimePowAction, if_neg ha, if_neg haj]

theorem isAct_modPrimePowAction (hI : IntRep p H R) (k : ℕ) : ArtinSoluble.PoitouTate₃.IsAct (modPrimePowAction p k H R) H where
  one x := by
    simp only [modPrimePowAction, if_pos H.one_mem, hI.one]
    rw [Matrix.map_one _ (map_zero _) (map_one _)]; simp
  mul a ha b hb x := by
    simp only [modPrimePowAction, if_pos ha, if_pos hb, if_pos (H.mul_mem ha hb), hI.mul a ha b hb, Matrix.map_mul]
    simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]

theorem isMod_modPrimePowAction (hI : IntRep p H R) (k : ℕ) : ArtinSoluble.PoitouTate₃.IsMod (modPrimePowAction p k H R) H p where
  finite := inferInstance
  tors := ⟨k, fun a => by funext i; simp⟩
  sm := smooth_modPrimePowAction hI k
  act := isAct_modPrimePowAction hI k

theorem eps_cont : Continuous (fun g : Γ p => ((ArtinGalois.TateEulerCharacteristic.cyclotomicCharPadicInt₄ p g : ℤ_[p]ˣ) : ℤ_[p])) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))

theorem intRep_dual (hI : IntRep p H R) : IntRep p H (tateDualMatrix p R) where
  isOpen := hI.isOpen
  one := by simp [tateDualMatrix, hI.one]
  mul a ha b hb := by
    simp only [tateDualMatrix, map_mul, Units.val_mul, mul_inv_rev, hI.mul b⁻¹ (H.inv_mem hb) a⁻¹ (H.inv_mem ha),
      Matrix.transpose_mul]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  cont := by
    have h1 : ContinuousOn (fun g => R g⁻¹) H :=
      hI.cont.comp continuous_inv.continuousOn (fun g hg => H.inv_mem hg)
    exact eps_cont.continuousOn.smul (continuous_id.matrix_transpose.comp_continuousOn h1)

def zmodPowDotProduct (k m : ℕ) : (Fin m → ZMod (p ^ k)) →+ (Fin m → ZMod (p ^ k)) →+ ZMod (p ^ k) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => dotProduct x y) (fun y z => dotProduct_add x y z))
    (fun x y => AddMonoidHom.ext fun z => add_dotProduct x y z)

theorem isDual (hI : IntRep p H R) (k : ℕ) :
    ArtinSoluble.PoitouTate₃.IsDual (ArtinGalois.TateEulerCharacteristic.cyclotomicCharPadicInt₄ p) H (modPrimePowAction p k H R) (modPrimePowAction p k H (tateDualMatrix p R)) (zmodPowDotProduct k m) where
  left := isMod_modPrimePowAction hI k
  right := isMod_modPrimePowAction (intRep_dual hI) k
  tors := ⟨k, fun a => by simp⟩
  cyclic := inferInstance
  equiv g hg x y := by
    have hk : ∀ a : ZMod (p ^ k), p ^ k • a = 0 := fun a => by simp
    simp only [ArtinSoluble.PoitouTate₃.tw]
    rw [ArtinSoluble.pmul_eq hk, nsmul_eq_mul, ZMod.natCast_zmod_val]
    simp only [modPrimePowAction, if_pos hg, zmodPowDotProduct, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
    set φ := PadicInt.toZModPow (p := p) k
    have hd : (tateDualMatrix p R g).map φ = φ ((ArtinGalois.TateEulerCharacteristic.cyclotomicCharPadicInt₄ p g : ℤ_[p]ˣ) : ℤ_[p]) • ((R g⁻¹).map φ).transpose := by
      ext i j; simp [tateDualMatrix, Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply]
    have hNM : (R g⁻¹).map φ * (R g).map φ = 1 := by
      rw [← Matrix.map_mul, ← hI.mul g⁻¹ (H.inv_mem hg) g hg, inv_mul_cancel, hI.one]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [hd, Matrix.smul_mulVec, dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, smul_eq_mul]
  sepLeft x hx := by
    funext i
    have := hx (Pi.single i 1)
    simpa [zmodPowDotProduct, dotProduct_single] using this
  sepRight y hy := by
    funext i
    have := hy (Pi.single i 1)
    simpa [zmodPowDotProduct, single_dotProduct] using this

theorem levEq_holds : LevEq p := by
  intro hF H m R hI k
  have h := hF (ρ := modPrimePowAction p k H R) (ρ' := modPrimePowAction p k H (tateDualMatrix p R)) (B := zmodPowDotProduct k m) hI.isOpen (isDual hI k)
  unfold h1 h0
  rw [h]
  congr 2
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem card_kill (k E : ℕ) : Nat.card {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0} ≤ p ^ E := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne'⟩
  by_cases hEk : k ≤ E
  · calc Nat.card {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0} ≤ Nat.card (ZMod (p ^ k)) :=
          Finite.card_subtype_le _
      _ = p ^ k := Nat.card_zmod _
      _ ≤ p ^ E := Nat.pow_le_pow_right hp hEk
  · rw [not_le] at hEk
    have hsplit : p ^ k = p ^ E * p ^ (k - E) := by rw [← pow_add]; congr 1; omega
    have hd : ∀ t : {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0}, p ^ (k - E) ∣ t.1.val := by
      rintro ⟨t, ht⟩
      have h1 : ((p ^ E * t.val : ℕ) : ZMod (p ^ k)) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact ht
      rw [ZMod.natCast_eq_zero_iff] at h1
      have h2 : p ^ E * p ^ (k - E) ∣ p ^ E * t.val := by rw [← hsplit]; exact h1
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h2
    have hlt : ∀ t : {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0}, t.1.val / p ^ (k - E) < p ^ E := by
      intro t
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hsplit]
      exact ZMod.val_lt _
    calc Nat.card {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0} ≤ Nat.card (Fin (p ^ E)) := by
          refine Nat.card_le_card_of_injective (fun t => ⟨t.1.val / p ^ (k - E), hlt t⟩) ?_
          intro t s h
          simp only [Fin.mk.injEq] at h
          apply Subtype.ext; apply ZMod.val_injective
          rw [← Nat.div_mul_cancel (hd t), ← Nat.div_mul_cancel (hd s), h]
      _ = p ^ E := by simp

theorem h1_pos (hF : ArtinGalois.TateEulerCharacteristic.FinEuler p) (hI : IntRep p H R) (k : ℕ) : 0 < h1 p k H R := by
  rw [levEq_holds hF H m R hI k]
  have hpos : ∀ (S : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]), 0 < h0 p k H S := fun S => by
    unfold h0
    have : Finite (ArtinSoluble.PoitouTate₃.H0 (modPrimePowAction p k H S) H) := inferInstance
    have : Nonempty (ArtinSoluble.PoitouTate₃.H0 (modPrimePowAction p k H S) H) := ⟨⟨0, fun a _ => map_zero _⟩⟩
    exact Nat.card_pos
  have hp : 0 < p := (Fact.out : p.Prime).pos
  exact Nat.mul_pos (Nat.mul_pos (hpos R) (hpos _)) (by positivity)

end
end ArtinGaloisProofs.TorsionH1LowerBound
