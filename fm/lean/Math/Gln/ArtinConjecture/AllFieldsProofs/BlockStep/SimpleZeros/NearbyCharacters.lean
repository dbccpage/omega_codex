import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros
open ArtinSoluble ArtinAllFields ArtinAllFields.EF.BlockStep₂ Iwasawa IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CA.IsCNL O] [PComplete p O] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ}

theorem isRep_mono {ι : Type} [Fintype ι] [DecidableEq ι] {r : MatRep F.G ι O} (h : r.IsRep O S.set) (le : S ≤ T) :
    r.IsRep O T.set :=
  ⟨h.p_mem, h.cont, fun g ⟨w, hw, hg⟩ => h.unr g ⟨w, fun hs => hw (le hs), hg⟩⟩

theorem level_of_le {ψ : F.G →* Oˣ} (le : S ≤ T) (h : ∀ g, toG S g = 1 → ψ g = 1) : ∀ g, toG T g = 1 → ψ g = 1 := by
  obtain ⟨π, hπ⟩ := exists_lower le
  intro g hg
  exact h g (by rw [← hπ, hg, map_one])

theorem isPair_of_good (pair : IsPair S ρ χ) (good : IsGood S T ρ χ) : IsPair T ρ χ where
  char := pair.char
  rep := isRep_mono pair.rep good.le
  unip := pair.unip
  small := pair.small
  level := level_of_le good.le pair.level
  free w hw := by
    by_cases hs : w ∈ S
    · exact pair.free w hs
    · obtain ⟨q, rfl, hq⟩ := (good.deep w hw hs).1.exists_marked F.K
      have hK : q.φ ∈ F.G := hq.isFrob.1
      have e : ((Lines.inK F.G q.φ : F.G) : 𝔾 p) = q.φ := by rw [Lines.inK_of_mem hK]
      refine ⟨Lines.inK F.G q.φ, ?_, good.euler q.w hw hs _ ?_⟩
      · rw [e]; exact hq.isFrob.mem_D
      · rw [e]; exact hq.isFrob

theorem exists_not_mem_pow {x : O} (hx : x ≠ 0) : ∃ N : ℕ, x ∉ maximalIdeal O ^ N := by
  by_contra h
  push Not at h
  have : x ∈ ⨅ i : ℕ, maximalIdeal O ^ i := Ideal.mem_iInf.2 h
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top] at this
  exact hx ((Submodule.mem_bot O).1 this)

theorem eval_ne_of_close {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι O} {a b : O} {N : ℕ}
    (h : M.charpoly.eval a ∉ maximalIdeal O ^ N) (c : b - a ∈ maximalIdeal O ^ N) : M.charpoly.eval b ≠ 0 := by
  intro h0
  apply h
  obtain ⟨d, hd⟩ := Polynomial.sub_dvd_eval_sub b a M.charpoly
  have : M.charpoly.eval a = -((b - a) * d) := by rw [← hd, h0]; ring
  rw [this]
  exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ c)

theorem isPair_close (pair : IsPair T ρ χ) : ∃ N : ℕ, 1 ≤ N ∧ ∀ χ' : F.G →* Oˣ, (∀ g, toG T g = 1 → χ' g = 1) →
    (∀ h, (χ' h : O) - χ h ∈ maximalIdeal O ^ N) → IsPair T ρ χ' := by
  classical
  obtain ⟨m, v, hv⟩ := T.isLevel.toIsPrimeSet.exists_reps
  choose hh hD hne using fun i => pair.free (v i) (hv.mem i)
  choose Ni hNi using fun i => exists_not_mem_pow (hne i)
  refine ⟨Finset.univ.sup Ni + 1, Nat.le_add_left _ _, fun χ' lev close => ?_⟩
  have cl (i) : ∀ h, (χ' h : O) - χ h ∈ maximalIdeal O ^ Ni i := fun h =>
    Ideal.pow_le_pow_right (le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_succ _)) (close h)
  refine ⟨pair.char, pair.rep, pair.unip, fun g hu => ?_, lev, fun w hw => ?_⟩
  · have h1 : (χ' g : O) - χ g ∈ maximalIdeal O :=
      Ideal.pow_le_self (by omega) (close g)
    have h2 : (χ g : O) - 1 ∈ maximalIdeal O := (mem_maximalIdeal _).2 (pair.small g)
    have := Ideal.add_mem _ h1 h2
    rw [sub_add_sub_cancel] at this
    exact ((mem_maximalIdeal _).1 this) hu
  · obtain ⟨i, g, hg, rfl⟩ := hv.surj w hw
    let g' : F.G := ⟨g, hg⟩
    refine ⟨g' * hh i * g'⁻¹, ?_, ?_⟩
    · rw [Place.mem_D_smul]
      simpa [g', mul_assoc] using hD i
    · have hm : ∀ a b : F.G, ρ (a * b) = ρ a * ρ b := fun a b => MonoidHom.map_mul ρ a b
      have e1 : (ρ (g' * hh i * g'⁻¹)).charpoly = (ρ (hh i)).charpoly := by
        rw [hm, hm, Matrix.charpoly_mul_comm, ← mul_assoc, ← hm g'⁻¹ g', inv_mul_cancel,
          MonoidHom.map_one ρ, one_mul]
      have e2 : (χ' (g' * hh i * g'⁻¹) : O) = χ' (hh i) := by
        congr 1
        rw [map_mul, map_mul, map_inv, mul_comm (χ' g'), mul_assoc, mul_inv_cancel, mul_one]
      rw [e1, e2]
      exact eval_ne_of_close (hNi i) (cl i (hh i))

theorem charP_of (char : (p : O) = 0) : CharP O p := (CharP.charP_iff_prime_eq_zero Fact.out).2 char

theorem eq_of_pow_eq (char : (p : O) = 0) {a b : O} {k : ℕ} (h : a ^ p ^ k = b ^ p ^ k) : a = b := by
  have := charP_of char
  have : (a - b) ^ p ^ k = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)) |>.1 this)

theorem multiplicative_zmod_pow_prime_pow_eq_one (x : Multiplicative (ZMod p)) {k : ℕ} (hk : 1 ≤ k) : x ^ p ^ k = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega), zero_mul]

end ArtinAllFieldsProofs.CharacterZeros
