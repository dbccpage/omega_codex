import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part05
open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

theorem LUBEps_shift (N m L : ℕ) [NeZero N] (hm : 0 < m) (hdiv : m * L ∣ N)
    (x y : ZMod N) :
    ((((x + (m : ZMod N) * y).val / m : ℕ)) : ZMod L) =
      ((x.val / m : ℕ) : ZMod L) + ((y.val : ℕ) : ZMod L) := by
  have h1 : x + (m : ZMod N) * y = ((x.val + m * y.val : ℕ) : ZMod N) := by
    simp [ZMod.natCast_zmod_val]
  rw [h1, ZMod.val_natCast]
  obtain ⟨M, hM⟩ := hdiv
  have h2 : ∀ a : ℕ, a % N + m * (L * M * (a / N)) = a := by
    intro a
    have e : m * (L * M * (a / N)) = N * (a / N) := by rw [hM]; ring
    rw [e]
    exact Nat.mod_add_div a N
  have h3 : (x.val + m * y.val) % N / m + L * M * ((x.val + m * y.val) / N) = x.val / m + y.val := by
    rw [← Nat.add_mul_div_left _ _ hm, h2, Nat.add_mul_div_left _ _ hm]
  have h4 := congrArg (fun t : ℕ => (t : ZMod L)) h3
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul] at h4
  simpa using h4

theorem LUBEps_inv (l : ℕ) [Fact l.Prime] (R κ : Type) [Fintype R] [Fintype κ] [DecidableEq κ]
    (Γ : κ → R → ℤ_[l]) (hΓ : LinearIndependent ℤ_[l] Γ) :
    ∃ (c : ℕ) (P : Matrix κ R ℤ_[l]), ∀ k, P *ᵥ Γ k = Pi.single k ((l : ℤ_[l]) ^ c) := by
  classical
  let ι : (R → ℤ_[l]) →ₗ[ℤ_[l]] (R → ℚ_[l]) := (Algebra.linearMap ℤ_[l] ℚ_[l]).compLeft R
  have hι : LinearMap.ker ι = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u v h
    funext r
    exact PadicInt.ext (congrFun h r)
  have h1 : LinearIndependent ℚ_[l] (ι ∘ Γ) :=
    (LinearIndependent.iff_fractionRing (R := ℤ_[l]) (K := ℚ_[l])).mp (hΓ.map' ι hι)
  let f := Fintype.linearCombination ℚ_[l] (ι ∘ Γ)
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr h1.fintypeLinearCombination_injective
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  have hgk : ∀ k, g (ι (Γ k)) = Pi.single k 1 := by
    intro k
    have := LinearMap.congr_fun hg (Pi.single k 1)
    simpa [f] using this
  let G := LinearMap.toMatrix' g
  have hG : ∀ k, G *ᵥ ι (Γ k) = Pi.single k 1 := fun k => by
    rw [LinearMap.toMatrix'_mulVec, hgk]
  have hp1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have hn : ∀ x : ℚ_[l], ∃ n : ℕ, ‖(l : ℚ_[l]) ^ n * x‖ < 1 := by
    intro x
    have hx1 : (0 : ℝ) < ‖x‖ + 1 := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hx1) hp1
    refine ⟨n, ?_⟩
    rw [norm_mul, norm_pow]
    calc ‖(l : ℚ_[l])‖ ^ n * ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ n * (‖x‖ + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < (‖x‖ + 1)⁻¹ * (‖x‖ + 1) := mul_lt_mul_of_pos_right hn hx1
      _ = 1 := inv_mul_cancel₀ hx1.ne'
  choose n hn using hn
  let c : ℕ := ∑ q : κ × R, n (G q.1 q.2)
  have hc : ∀ i j, ‖(l : ℚ_[l]) ^ c * G i j‖ ≤ 1 := by
    intro i j
    have hle : n (G i j) ≤ c :=
      Finset.single_le_sum (f := fun q : κ × R => n (G q.1 q.2)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (i, j))
    have h5 := hn (G i j)
    rw [norm_mul, norm_pow] at h5 ⊢
    calc ‖(l : ℚ_[l])‖ ^ c * ‖G i j‖ ≤ ‖(l : ℚ_[l])‖ ^ n (G i j) * ‖G i j‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hp1.le hle) (norm_nonneg _)
      _ ≤ 1 := h5.le
  let P : Matrix κ R ℤ_[l] := Matrix.of fun i j => ⟨(l : ℚ_[l]) ^ c * G i j, hc i j⟩
  refine ⟨c, P, fun k => ?_⟩
  funext i
  apply PadicInt.ext
  have e1 : ((P *ᵥ Γ k) i : ℚ_[l]) = ((l : ℚ_[l]) ^ c • (G *ᵥ ι (Γ k))) i := by
    have := RingHom.map_mulVec PadicInt.Coe.ringHom P (Γ k) i
    rw [show P.map PadicInt.Coe.ringHom = (l : ℚ_[l]) ^ c • G by ext a b; rfl,
      show PadicInt.Coe.ringHom ∘ Γ k = ι (Γ k) by funext r; rfl, Matrix.smul_mulVec] at this
    exact this
  rw [e1, hG]
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem epsStmt : PartsDef6 := by
  intro l _ R κ _ _ Γ hΓ
  classical
  obtain ⟨c, P, hP⟩ := LUBEps_inv l R κ Γ hΓ
  refine ⟨c, fun ν s I hν => ?_⟩
  have hl : 0 < l := (Fact.out : l.Prime).pos
  haveI : NeZero (l ^ ν) := ⟨(pow_pos hl ν).ne'⟩
  refine ⟨fun z k => ((((P.map (PadicInt.toZModPow ν) *ᵥ z) k).val / l ^ (s + c) : ℕ) : ZMod (l ^ I)),
    fun z a => ?_⟩
  funext k
  have hv : (fun r => PadicInt.toZModPow ν ((l : ℤ_[l]) ^ s * ∑ j, a j * Γ j r)) =
      PadicInt.toZModPow ν ∘ ((l : ℤ_[l]) ^ s • ∑ j, a j • Γ j) := by
    funext r
    simp [Finset.sum_apply, smul_eq_mul]
  have hPv : (P *ᵥ ((l : ℤ_[l]) ^ s • ∑ j, a j • Γ j)) k = (l : ℤ_[l]) ^ (s + c) * a k := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul, hP, Finset.sum_apply, Pi.single_apply, pow_add]
    try ring
  rw [hv]
  dsimp only
  rw [Matrix.mulVec_add]
  simp only [Pi.add_apply]
  rw [← RingHom.map_mulVec, hPv, map_mul, map_pow, map_natCast, ← Nat.cast_pow,
    LUBEps_shift (l ^ ν) (l ^ (s + c)) (l ^ I) (pow_pos hl _)
      (by rw [← pow_add]; exact pow_dvd_pow l (by omega))]
  congr 1
  rw [← PadicInt.cast_toZModPow I ν (by omega) (a k), ZMod.cast_eq_val]

end MumfordTateTateForms.LU
