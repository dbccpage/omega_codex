import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
open NumberField IsDedekindDomain CharactersWithLocalConditions
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace UnramifiedEulerFactors

theorem stab_of {H R : Type} [Group H] [CommRing R] [MulSemiringAction H R] {P : Ideal R}
    (hP : P.IsPrime) {g : H} {q : ℕ} (hq : q ≠ 0) (h : ∀ x : R, g • x - x ^ q ∈ P) : g • P = P := by
  have a : ∀ x, g • x ∈ P ↔ x ∈ P := by
    intro x
    constructor
    · intro hx
      have h1 : x ^ q ∈ P := by
        have := sub_mem hx (h x)
        simpa using this
      exact hP.mem_of_pow_mem q h1
    · intro hx
      have h1 : x ^ q ∈ P := P.pow_mem_of_mem hx q (Nat.pos_of_ne_zero hq)
      have := add_mem (h x) h1
      simpa using this
  ext y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← a (g⁻¹ • y), smul_inv_smul]

theorem prime_of_mem {P : Ideal Zb} (hP : P.IsPrime) {n : ℕ} (hn : n ≠ 0) (h : (n : Zb) ∈ P) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : Zb) ∈ P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 : n ≠ 1 := by
      rintro rfl
      exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (by simpa using h))
    obtain ⟨p, hp, m, rfl⟩ : ∃ p : ℕ, p.Prime ∧ ∃ m, n = p * m :=
      ⟨n.minFac, Nat.minFac_prime h1, Nat.minFac_dvd n⟩
    rw [Nat.cast_mul] at h
    rcases hP.mem_or_mem h with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · have m0 : m ≠ 0 := by
        rintro rfl
        simp at hn
      have hlt : m < p * m := by
        have := hp.two_le
        nlinarith [Nat.pos_of_ne_zero m0]
      obtain ⟨r, hr, hd, hm⟩ := ih m hlt m0 h
      exact ⟨r, hr, hd.mul_left _, hm⟩

section
variable {k : Fld} [NumberField k] {N : ℕ}

theorem two_le (v : Pl k) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

def dn : CharactersWithLocalConditions.Gal k ≃* Gal(Qb/k) := IntermediateField.fixingSubgroupEquiv k

theorem dn_smul (g : CharactersWithLocalConditions.Gal k) (x : Zb) : dn g • x = (g : G) • x := rfl

theorem card_eq (P : Ideal Zb) [P.IsMaximal] :
    Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Ideal.absNorm (placeUnderMaximalIdeal₃ k P).asIdeal :=
  ((Ideal.absNorm_apply _).trans (Submodule.cardQuot_apply _)).symm

def mkF (P : Ideal Zb) [hP : P.IsMaximal] (φ : G) (hφ : IsFrob k P φ) : FrobAt Qb (placeUnderMaximalIdeal₃ k P) where
  P := P
  prime := hP.isPrime
  lies := ⟨rfl⟩
  σ := ⟨dn ⟨φ, hφ.1⟩, stab_of hP.isPrime (q := Ideal.absNorm (placeUnderMaximalIdeal₃ k P).asIdeal)
    (by have := two_le (placeUnderMaximalIdeal₃ k P); omega) (fun x => by
      have := hφ.2 x
      rwa [card_eq] at this)⟩
  frob x := by
    have := hφ.2 x
    rwa [card_eq] at this

theorem frob_at (hI : Indep) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (Φ : ∀ v : Pl k, FrobAt Qb v) (t : ℝ)
    (hΦ : ∀ v (s : ℂ), (Φ v).euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) =
      1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + t * Complex.I)))
    (M : Fld) (hM : ∀ g : CharactersWithLocalConditions.Gal k, (g : G) ∈ CharactersWithLocalConditions.Gal M → ρ (dn g) = 1)
    (P : Ideal Zb) [hP : P.IsMaximal] (hin : Ine P ⊓ CharactersWithLocalConditions.Gal k ≤ CharactersWithLocalConditions.Gal M) (φ : G)
    (hφ : IsFrob k P φ) (g : CharactersWithLocalConditions.Gal k) (hg : φ⁻¹ * (g : G) ∈ CharactersWithLocalConditions.Gal M) {x : ℂ} (hx : x ≠ 0) :
    (1 - x • (ρ (dn g)).val).det =
      1 - x * (Ideal.absNorm (placeUnderMaximalIdeal₃ k P).asIdeal : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
  have hgk : IsGalois k Qb := inferInstance
  have e1 : ρ (dn g) = ρ ((mkF P φ hφ).σ : Gal(Qb/k)) := by
    have h1 := hM ((⟨φ, hφ.1⟩ : CharactersWithLocalConditions.Gal k)⁻¹ * g) hg
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  have e2 := euler_of_triv (mkF P φ hφ) ρ (fun i hi => by
    have hu : dn (dn.symm (i : Gal(Qb/k))) = i := by simp
    rw [← hu]
    refine hM _ (hin ⟨fun y => ?_, SetLike.coe_mem _⟩)
    rw [← dn_smul, hu]
    exact hi y) x
  calc (1 - x • (ρ (dn g)).val).det = (mkF P φ hφ).euler ρ x := by rw [e2, e1]
    _ = (Φ (placeUnderMaximalIdeal₃ k P)).euler ρ x := hI k Qb _ (rep ρ) (placeUnderMaximalIdeal₃ k P) (mkF P φ hφ) (Φ _) x
    _ = _ := euler_val (two_le _) (E := (Φ (placeUnderMaximalIdeal₃ k P)).euler ρ) (hΦ _) hx

theorem step (hC : Chebotarev) (hI : Indep) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ)
    (Φ : ∀ v : Pl k, FrobAt Qb v) (t : ℝ)
    (hΦ : ∀ v (s : ℂ), (Φ v).euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) =
      1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + t * Complex.I)))
    (M : Fld) (hf : FiniteDimensional ℚ M) (hG : GalOver k M)
    (hM : ∀ g : CharactersWithLocalConditions.Gal k, (g : G) ∈ CharactersWithLocalConditions.Gal M → ρ (dn g) = 1) (g : CharactersWithLocalConditions.Gal k) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) : ∃ q p : ℕ, 2 ≤ q ∧ p.Prime ∧ p ∣ q ∧ p ∉ B ∧ ∀ x : ℂ, x ≠ 0 →
      (1 - x • (ρ (dn g)).val).det = 1 - x * (q : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
  obtain ⟨P, hP, hPB, hin, φ, hφ, hg⟩ := hC k M hf hG g g.2 B hB
  have h2 := two_le (placeUnderMaximalIdeal₃ k P)
  have hq : ((Ideal.absNorm (placeUnderMaximalIdeal₃ k P).asIdeal : ℕ) : Zb) ∈ P :=
    (nat_mem_under k P _).1 (Ideal.absNorm_mem (placeUnderMaximalIdeal₃ k P).asIdeal)
  obtain ⟨p, hp, hd, hpP⟩ := prime_of_mem hP.isPrime (by omega) hq
  exact ⟨_, p, h2, hp, hd, fun hb => hPB p hb hpP,
    fun x hx => frob_at hI ρ Φ t hΦ M hM P hin φ hφ g hg hx⟩

theorem enlarge (M : IntermediateField k Qb) [FiniteDimensional k M] :
    ∃ M₀ : Fld, FiniteDimensional ℚ M₀ ∧ GalOver k M₀ ∧
      ∀ g : CharactersWithLocalConditions.Gal k, (g : G) ∈ CharactersWithLocalConditions.Gal M₀ → dn g ∈ M.fixingSubgroup := by
  have hgk : IsGalois k Qb := inferInstance
  let C : IntermediateField k Qb := IntermediateField.normalClosure k M Qb
  have hCf : FiniteDimensional k C := inferInstance
  have hCq : FiniteDimensional ℚ C := Module.Finite.trans k C
  have hn : Normal k C := inferInstance
  have st : ∀ (σ : Gal(Qb/k)) (y : Qb), y ∈ C → σ y ∈ C := fun σ y hy =>
    IntermediateField.normal_iff_forall_map_le'.1 hn σ ⟨y, hy, rfl⟩
  let e : C ≃ₗ[ℚ] C.restrictScalars ℚ :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨C.restrictScalars ℚ, Module.Finite.equiv e, ⟨fun x hx => ?_, fun g hg h hh => ?_⟩, ?_⟩
  · exact C.algebraMap_mem (⟨x, hx⟩ : k)
  · refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
    have h1 : g⁻¹ y ∈ C := st (dn ⟨g⁻¹, inv_mem hg⟩) y hy
    have h2 : h (g⁻¹ y) = g⁻¹ y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ h1
    show g (h (g⁻¹ y)) = y
    rw [h2]; simp
  · intro g hg
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x
      (IntermediateField.le_normalClosure M hx)
end
end UnramifiedEulerFactors

theorem nonTriv (h : OpenKer) (h2 : Indep) : NonTriv := by
  intro k _ N ρ hc Φ t hΦ
  have hgk : IsGalois k Qb := inferInstance
  obtain ⟨M, hMf, hM⟩ := ((h k Qb N ρ).1).1 hc
  obtain ⟨M₀, hf, hG, hM₀⟩ := UnramifiedEulerFactors.enlarge M
  have S := UnramifiedEulerFactors.step (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) h2 ρ Φ t hΦ M₀ hf hG (fun g hg => hM _ (hM₀ g hg))
  have r1 : (ρ (UnramifiedEulerFactors.dn (1 : CharactersWithLocalConditions.Gal k))).val = 1 := by
    rw [map_one, map_one]; rfl
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext σ i
    exact i.elim0
  obtain ⟨q₁, p₁, a₁, -, -, -, c₁⟩ := S 1 ∅ (by simp)
  obtain ⟨hN1, e1⟩ := UnramifiedEulerFactors.dim_one hN (fun x hx => by simpa only [r1] using c₁ x hx)
  subst hN1
  obtain ⟨q₂, p₂, a₂, pp, pd, pB, c₂⟩ := S 1 q₁.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  obtain ⟨-, e2⟩ := UnramifiedEulerFactors.dim_one hN (fun x hx => by simpa only [r1] using c₂ x hx)
  have ht : t = 0 := UnramifiedEulerFactors.t_zero a₁ a₂ pp pd
    (fun hd => pB (Nat.mem_primeFactors.2 ⟨pp, hd, by omega⟩)) e1 e2
  subst ht
  ext σ i j
  obtain ⟨q, p, a, -, -, -, c⟩ := S (UnramifiedEulerFactors.dn.symm σ) ∅ (by simp)
  have h3 := c 1 one_ne_zero
  have h4 : UnramifiedEulerFactors.dn (UnramifiedEulerFactors.dn.symm σ) = σ := by simp
  rw [h4] at h3
  simp at h3
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h5 : (ρ σ).val 0 0 = 1 := by linear_combination -h3
  simpa using h5
end ArtinSatoTate
