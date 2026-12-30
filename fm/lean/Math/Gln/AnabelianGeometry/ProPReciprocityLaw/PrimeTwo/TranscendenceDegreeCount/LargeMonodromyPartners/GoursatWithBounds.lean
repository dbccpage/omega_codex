import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.LazardFiltration

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Partners
open Filter Matrix PadicInt ProP.Family ProP.Count
open ProP.Reduction.Rosati (transpose_riemannForm riemannForm_mul_riemannForm map_riemannForm)

variable {l g c N : ℕ} [Fact l.Prime]

section roots
variable {k : Type} [Field k] {P : Submodule k (Mat (g + g) k)}

def rootVector (v : Fin (g + g) → k) : Mat (g + g) k := vecMulVec v v * riemannForm k g

theorem rootVector_double_bracket (v w : Fin (g + g) → k) :
    rootVector w * (rootVector w * rootVector v - rootVector v * rootVector w) -
      (rootVector w * rootVector v - rootVector v * rootVector w) * rootVector w =
    (2 * riemannPairing w v ^ 2) • rootVector w := by
  have act (v x : Fin (g + g) → k) : rootVector v *ᵥ x = _ := vecMulVec_mul_riemannForm_mulVec v x
  refine mulVec_injective (funext fun x => ?_)
  simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec, act, map_sub, map_smul, riemannPairing_self,
    riemannPairing_swap w v, smul_eq_mul]
  module

theorem mem_of_rootVector_mem (two : (2 : k) ≠ 0) (b) (h : ∀ w, w b ≠ 0 → rootVector w ∈ P) {X : Mat (g + g) k}
    (hX : Xᵀ * riemannForm k g + riemannForm k g * X = 0) : X ∈ P := by
  have all (w) : rootVector w ∈ P := by
    by_cases hw : w b = 0
    · rw [← P.smul_mem_iff two]
      convert sub_mem (add_mem (h (w + 1) (by simp [hw])) (h (w - 1) (by simp [hw])))
        (P.smul_mem 2 (h 1 (by simp))) using 1
      simp only [rootVector, add_vecMulVec, vecMulVec_add, sub_vecMulVec, vecMulVec_sub, add_mul, sub_mul]
      module
    · exact h w hw
  have symmetric (S : Mat (g + g) k) : (S + Sᵀ) * riemannForm k g ∈ P := by
    induction S using Matrix.induction_on' with
    | h_zero => simp
    | h_add S T hS hT => simpa only [transpose_add, ← add_mul, add_add_add_comm S T] using add_mem hS hT
    | h_std_basis x y q =>
      convert P.smul_mem q (sub_mem (all (Pi.single x 1 + Pi.single y 1))
        (add_mem (all (Pi.single x 1)) (all (Pi.single y 1)))) using 1
      rw [show single x y q = q • single x y 1 by simp, single_eq_single_vecMulVec_single]
      simp only [rootVector, add_vecMulVec, vecMulVec_add, add_mul, transpose_smul, transpose_vecMulVec,
        Matrix.smul_mul]
      module
  rw [← P.smul_mem_iff two]
  convert symmetric (-X * riemannForm k g) using 1
  simp only [transpose_mul, transpose_neg, transpose_riemannForm, neg_mul_neg, add_mul, mul_assoc,
    eq_neg_of_add_eq_zero_left hX, riemannForm_mul_riemannForm]
  simp [← mul_assoc, riemannForm_mul_riemannForm, two_smul]

end roots

theorem hasLeadingDigit_transvection (v : Fin (g + g) → ℤ_[l]) (a : ℤ_[l]) :
    HasLeadingDigit c (symplecticTransvection v (l ^ c * a)) (toZMod a • rootVector (toZMod ∘ v)) := by
  refine ⟨_, by rw [symplecticTransvection, mul_smul], ?_⟩
  rw [residue_smul, map_mul]
  exact congrArg _ (congrArg₂ _ (by ext; simp [residue, vecMulVec_apply]) (map_riemannForm _))

theorem HasLeadingDigit.symplectic {x : Mat (g + g) ℤ_[l]} {X} (h : HasLeadingDigit c x X) (hc : c ≠ 0)
    (hx : HasMultiplier (x.map (toZModPow (c + 1))) 1) : Xᵀ * riemannForm _ g + riemannForm _ g * X = 0 := by
  rw [HasMultiplier, one_smul, ← map_riemannForm (toZModPow (p := l) (c + 1)), ← transpose_map, ← Matrix.map_mul,
    ← Matrix.map_mul, map_toZModPow_eq_iff] at hx
  obtain ⟨W, hW⟩ := hx
  obtain ⟨Z, rfl, rfl⟩ := h
  have e : Zᵀ * riemannForm _ g + riemannForm _ g * Z + (l : ℤ_[l]) ^ c • (Zᵀ * riemannForm _ g * Z) =
      (l : ℤ_[l]) • W := by
    refine smul_right_injective _ (pow_ne_zero c (NeZero.ne (l : ℤ_[l]))) ?_
    simp only [transpose_add, transpose_one, transpose_smul, Matrix.mul_add, Matrix.add_mul, mul_one, one_mul,
      Matrix.mul_smul, Matrix.smul_mul] at hW
    beta_reduce
    linear_combination (norm := module) hW
  have form : residue (riemannForm ℤ_[l] g) = riemannForm _ g := map_riemannForm _
  have transpose : residue Zᵀ = (residue Z)ᵀ := rfl
  simpa [hc, form, transpose] using congrArg residue e

variable {Γ I J : Type} [Group Γ] [Finite I] [DecidableEq I] [NeZero c] (ρ : Γ →* I → Mat (g + g) ℤ_[l])
  (π : Γ →* J → Mat (g + g) ℤ_[l])

theorem exists_mul_eq_one {H : Subgroup Γ} {good : I → Prop} (hc : 2 ≤ c)
    (large : ∀ i, good i → ∀ X : Mat (g + g) (ZMod l), Xᵀ * riemannForm _ g + riemannForm _ g * X = 0 →
      Pi.single i X ∈ leadingTerms ρ H c)
    {u : I → Mat (g + g) ℤ_[l]} (hu : ∀ i, HasMultiplier (u i) 1 ∧ (u i).map (toZModPow c) = 1)
    (hH : ∀ k ≤ N, ∀ σ ∈ H, ∀ i, HasMultiplier ((ρ σ i).map (toZModPow k)) 1) :
    ∃ σ ∈ H, ∀ i, good i → (ρ σ i * u i).map (toZModPow N) = 1 := by
  classical
  have := Fintype.ofFinite I
  have start {N} (le : N ≤ c) : ∃ σ ∈ H, ∀ i, good i → (ρ σ i * u i).map (toZModPow N) = 1 :=
    ⟨1, one_mem _, fun i _ => by simpa using map_eq_one_of_le (hu i).2 le⟩
  induction N with
  | zero => exact start c.zero_le
  | succ N ih =>
    rcases lt_or_ge N c with le | le
    · exact start le
    have : NeZero N := ⟨by omega⟩
    obtain ⟨σ, hσ, h⟩ := ih fun k hk => hH k (by omega)
    choose! X hX using fun i hi => exists_hasLeadingDigit.2 (h i hi)
    obtain ⟨τ, hτ, k⟩ : -∑ i with good i, Pi.single i (X i) ∈ leadingTerms ρ H N := by
      refine leadingTerms_mono ρ le_rfl hc le (neg_mem (sum_mem fun i hi => ?_))
      replace hi := (Finset.mem_filter.1 hi).2
      exact large i hi _ ((hX i hi).symplectic NeZero.out (by
        simpa using (hH _ le_rfl σ hσ i).mul ((hu i).1.map (toZModPow (N + 1)))))
    refine ⟨τ * σ, mul_mem hτ hσ, fun i hi => exists_hasLeadingDigit.1 (hasLeadingDigit_zero_iff_exists_succ.1 ?_)⟩
    simpa [hi, mul_assoc] using (k i).mul (hX i hi) NeZero.out

theorem exists_finset_leadingTerms [Finite J] (hπ : ∀ σ, σ ∈ level π 2) (hc : 2 ≤ c) {Y}
    (large : ∀ i, Pi.single i Y ∈ leadingTerms ρ ⊤ c) : ∃ bad : Finset I, bad.card ≤ Nat.card J * (g + g) ^ 2 ∧
      ∀ i ∉ bad, ∀ N, ∃ X ∈ leadingTerms ρ (level π N) c, X i = Y := by
  obtain ⟨bad, mem⟩ := (Set.toFinite {i | ∃ N, ¬∃ X ∈ leadingTerms ρ (level π N) c, X i = Y}).exists_finset
  refine ⟨bad, ?_, fun i hi => not_exists_not.1 (mt (mem i).2 hi)⟩
  choose N hN using fun i : bad => (mem i).1 i.2
  obtain ⟨M, hM⟩ := Finite.exists_le N
  refine le_trans (by simp) (finrank_le_of_disjoint (N := M) ρ π hπ hc
    (Fintype.linearCombination (ZMod l) fun i : bad => Pi.single i.1 Y)
    (fun u => sum_mem fun i _ => Submodule.smul_mem _ _ (large i)) fun u hu => funext fun i => ?_)
  by_contra ne
  refine hN i ⟨_, Submodule.smul_mem _ (u i)⁻¹ (leadingTerms_mono ρ (level_antitone π (hM i)) hc le_rfl hu), ?_⟩
  simpa [Fintype.linearCombination_apply, Pi.single_apply] using inv_smul_smul₀ ne Y

theorem exists_finset_transvections [Finite J] (hl : l ≠ 2) (hg : 0 < g) (hπ : ∀ σ, σ ∈ level π 2) (hc : 2 ≤ c)
    (multiplier : ∀ σ i, ∃ χ k, HasMultiplier (ρ σ i) χ ∧ HasMultiplier (π σ k) χ)
    (large : ∀ (i : I) (w : Fin (g + g) → ZMod l), Pi.single i (rootVector w) ∈ leadingTerms ρ ⊤ c) :
    ∃ bad : Finset I, bad.card ≤ Nat.card J * (g + g) ^ 2 ∧ ∀ (v : I → Fin (g + g) → ℤ_[l]) (a : I → ℤ_[l]) N,
      ∃ σ ∈ level π N, ∀ i ∉ bad,
        (ρ σ i).map (toZModPow N) = (symplecticTransvection (v i) (l ^ (3 * c) * a i)).map (toZModPow N) := by
  have two : (2 : ZMod l) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨b⟩ : Nonempty (Fin (g + g)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨d, hd⟩ := exists_riemannPairing_eq (R := ZMod l) b
  obtain ⟨bad, card, good⟩ := exists_finset_leadingTerms ρ π hπ hc (large · d)
  refine ⟨bad, card, fun v a N => ?_⟩
  rw [show 3 * c = c + (c + c) by ring]
  obtain ⟨σ, hσ, h⟩ := exists_mul_eq_one (c := c + (c + c)) (N := N) (H := level π N) (good := (· ∉ bad)) ρ (by omega)
    (fun i hi X hX => by
      obtain ⟨Y, hY, e⟩ := good i hi N
      refine mem_of_rootVector_mem (P := (leadingTerms ρ (level π N) (c + (c + c))).comap
        (LinearMap.single (ZMod l) (fun _ => Mat (g + g) (ZMod l)) i)) two b (fun w hw => ?_) hX
      rw [← Submodule.smul_mem_iff _ (mul_ne_zero two (pow_ne_zero 2 hw)), ← hd w, ← rootVector_double_bracket, ← e]
      simpa only [← Pi.single_mul_left, ← Pi.single_mul_right, ← Pi.single_sub, Pi.single_eq_same,
        Submodule.mem_comap, LinearMap.coe_single] using bracket_mem (large i w) (bracket_mem (large i w) hY))
    (fun i => ⟨hasMultiplier_symplecticTransvection _ _,
      exists_hasLeadingDigit.1 ⟨_, hasLeadingDigit_transvection (v i) (a i)⟩⟩)
    fun k hk σ hσ i => by
      obtain ⟨χ, x, h, h'⟩ := multiplier σ i
      replace h' := h'.map (toZModPow k)
      rw [(mem_level π).1 (level_antitone π hk hσ) x] at h'
      exact Eq.trans (h.map _) (h'.symm.trans HasMultiplier.one)
  refine ⟨σ⁻¹, inv_mem hσ, fun i hi => left_inv_eq_right_inv ?_ (Matrix.map_mul.symm.trans (h i hi))⟩
  rw [← Matrix.map_mul, ← Pi.mul_apply, ← map_mul]
  simp

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Partners
