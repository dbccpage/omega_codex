import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
variable {m l : ℕ} {k N K : Fld} {P : Ideal Zb}

lemma fld_of_sub (H : Subgroup G) (hN : FiniteDimensional ℚ N) (h : Gal N ≤ H) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ Gal N' = H := by
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono h (isOpen_Gal N)
  have e : Gal (IntermediateField.fixedField H) = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
  have hle : IntermediateField.fixedField H ≤ N := fun x hx =>
    mem_of_fixed fun g hg => mem_Gal.1 (e.ge (h hg)) x hx
  exact ⟨_, Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective, e⟩

lemma exists_ker' [Fact l.Prime] (hk : FiniteDimensional ℚ k) {ρ : Rep m (Ol l)}
    (h : IsRep (Gal k) ρ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g, g ∈ Gal N ↔ g ∈ Gal k ∧ red ρ g = 1 := by
  obtain ⟨N, hN, hg⟩ := exists_ker hk h
  let H : Subgroup G := ⟨⟨⟨{g | g ∈ Gal k ∧ red ρ g = 1}, fun a b => ⟨mul_mem a.1 b.1, by
    rw [h.1.red _ a.1 _ b.1, a.2, b.2, one_mul]⟩⟩, ⟨one_mem _, h.1.red.one⟩⟩,
    fun a => ⟨inv_mem a.1, by rw [h.1.red.inv a.1, a.2, inv_one]⟩⟩
  obtain ⟨N', a, b⟩ := fld_of_sub H hN hg
  exact ⟨N', a, fun g => by rw [b]; rfl⟩

lemma exists_normal' (hN : FiniteDimensional ℚ N) : ∃ N' : Fld, FiniteDimensional ℚ N' ∧ N ≤ N' ∧
    IsGaloisOverRat₂ N' ∧ ∀ p : ℕ, UnramIn p N → UnramIn p N' := by
  obtain ⟨N₀, a, b, c⟩ := exists_normal N
  have : (Gal N₀).Normal := ⟨fun x hx g => c g x hx⟩
  obtain ⟨N', d, e⟩ := fld_of_sub (Gal N).normalCore a (Subgroup.normal_le_normalCore.2 (Gal_anti b))
  refine ⟨N', d, fun x hx => mem_of_fixed fun g hg => mem_Gal.1
    ((Gal N).normalCore_le (e ▸ hg)) x hx, fun g x hx => ?_, fun p h P hP hp x hx => ?_⟩
  · rw [e] at hx ⊢; exact (Gal N).normalCore_normal.conj_mem x hx g
  · rw [e]; intro g
    have : (g • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
    exact h (g • P) this (Same.nat (k := ⊥) ⟨g, Gal_bot g, rfl⟩ hp)
      (mem_Ine_smul.2 (by simpa [mul_assoc] using hx))

lemma unram_cyc {p : ℕ} (hp : p.Prime) (hl : l.Prime) (h : p ≠ l) : UnramIn p (cyc l) :=
  fun P hP hpP g hg => mem_Gal_cyc.2 fun z hz => by
    let y : Zb := ⟨z, IsIntegral.of_pow hl.pos (hz ▸ isIntegral_one)⟩
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y)
      (fun c => h (prime_unique hP.ne_top hp hl hpP c)) (NumberField.RingOfIntegers.ext hz) hg)
lemma unram_sup {p : ℕ} {k' : Fld} (h : UnramIn p k) (h' : UnramIn p k') : UnramIn p (k ⊔ k') :=
  fun P a b _ hg => mem_Gal_sup.2 ⟨h P a b hg, h' P a b hg⟩

def Spl (p : ℕ) (N : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal N
lemma Spl.unram {p : ℕ} (h : Spl p N) : UnramIn p N := fun P a b => (Ine_le_Dec P).trans (h P a b)

lemma Spl.modEq {p : ℕ} (hp : p.Prime) (h : Spl p N) (hl : l.Prime) (hne : l ≠ p)
    (hz : ¬ NoZeta l N) : l ∣ p - 1 := by
  have := Fact.mk hl; have := nf ⊥
  obtain ⟨P, a, b⟩ := exists_over hp
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
  simp only [NoZeta, not_forall] at hz
  obtain ⟨z, z1, z2, z3⟩ := hz
  have e := modCyclotomicCharacter_spec₂ φ z2
  rw [mem_Gal.1 (h P a b (frob_Dec hφ)) z z1,
    modCyclotomicCharacter_frob a (fun c => hne (prime_unique a.ne_top hl hp c b)) hφ, card_bot hp a b,
    ZMod.val_natCast, ← pow_eq_pow_mod _ z2] at e
  rw [← orderOf_eq_prime z2 z3, orderOf_dvd_iff_pow_eq_one]
  have z0 : z ≠ 0 := fun c => by simp [c, hl.ne_zero] at z2
  apply mul_right_cancel₀ z0
  rw [← pow_succ, Nat.sub_add_cancel hp.one_le, ← e, one_mul]

lemma zCond_of_split_primes {p₀ p₁ : ℕ} (h0 : p₀.Prime) (h1 : p₁.Prime) (hlt : p₀ < p₁)
    (hd : p₀ * (p₀ - 1) ∣ p₁ + 1) (s0 : Spl p₀ N) (s1 : Spl p₁ N) : World.NoOddPrimeRootOfUnity N :=
  fun l hl h2 => by_contra fun hz => by
    by_cases e : l = p₁
    · have := Nat.le_of_dvd (by have := h0.two_le; omega) (s0.modEq h0 hl (by omega) hz); omega
    have a := s1.modEq h1 hl e hz
    have b : l ∣ p₁ + 1 := by
      by_cases e : l = p₀
      · exact (show l ∣ p₀ * (p₀ - 1) from e ▸ Dvd.intro _ rfl).trans hd
      · exact ((s0.modEq h0 hl e hz).mul_left _).trans hd
    have c := Nat.dvd_sub b a
    rw [show p₁ + 1 - (p₁ - 1) = 2 by have := h1.pos; omega] at c
    exact h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 c)

lemma pick_frob (hc : Chebotarev) {Ω : Fld} [NumberField Ω] (nΩ : IsGaloisOverRat₂ Ω) (σ : Ω ≃ₐ[ℚ] Ω) (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ ImprimitiveImage.IsFrobeniusAboveRationalPrime Ω σ p ∧
      ∀ k, k ≤ Ω → IsGaloisOverRat₂ k → (∀ x : Ω, x.1 ∈ k → σ x = x) → Spl p k := by
  have : IsGalois ℚ Ω := (InfiniteGalois.normal_iff_isGalois Ω).1 ⟨fun x hx g => nΩ g x hx⟩
  obtain ⟨P, hP, o, tu, φ, f1, f2⟩ := hc ⊥ Ω inferInstance (nΩ.over bot_le) (σ.liftNormal Qb)
    (Gal_bot _) ((Finset.range (n + 1)).filter Nat.Prime) (by simp)
  obtain ⟨t, tp, tP⟩ := exists_prime_under P
  have hφ : ∀ x : Ω, φ x = σ x := fun x => by
    have h1 := congrArg φ (mem_Gal.1 f2 x x.2)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h1
    exact h1.symm.trans (σ.liftNormal_commutes Qb x)
  refine ⟨t, tp, by_contra fun c => o t (by simp [tp]; omega) tP, ⟨P.under (𝓞 Ω), inferInstance,
    (nat_mem_under Ω P t).2 tP, fun x => ?_⟩, fun k hk nk hσ => dec_all nk tp hP tP (dec_le
      (Module.Finite.of_injective (IntermediateField.inclusion hk).toLinearMap
        (IntermediateField.inclusion hk).injective) hP
      (fun g hg => Gal_anti hk (tu ⟨hg, Gal_bot g⟩)) f1 (mem_Gal.2 fun x hx =>
        (hφ ⟨x, hk hx⟩).trans (congrArg Subtype.val (hσ ⟨x, hk hx⟩ hx))))⟩
  have h1 := f1.2 (algebraMap (𝓞 Ω) Zb x)
  rw [card_bot tp hP tP] at h1
  rw [Ideal.under, Ideal.mem_comap, map_sub, map_pow]
  convert h1 using 2
  exact NumberField.RingOfIntegers.ext (hφ x).symm

lemma exists_Z (hc : Chebotarev) (hK : TR K) : ∃ E₀, ImaginaryQuadratic E₀ ∧ ∀ n : ℕ, ∃ p₀ p₁ : ℕ, p₀.Prime ∧
    p₁.Prime ∧ n < p₀ ∧ p₀ < p₁ ∧ p₀ * (p₀ - 1) ∣ p₁ + 1 ∧ Spl p₀ (K ⊔ E₀) ∧ Spl p₁ (K ⊔ E₀) := by
  have := hK.1; have := hK.2
  set Kh := IntermediateField.normalClosure ℚ K Qb
  have gK : IsGalois ℚ Kh := IsGalois.normalClosure ℚ K Qb
  have nK : IsGaloisOverRat₂ Kh := fun g x hx => ((InfiniteGalois.normal_iff_isGalois Kh).2 gK).conj_mem x hx g
  have rK : NumberField.IsTotallyReal Kh := by
    refine (NumberField.isTotallyReal_iff_le_maximalRealSubfield (E := Kh.toSubfield)).2 ?_
    let R : Fld := (NumberField.maximalRealSubfield Qb).toIntermediateField fun x φ => by simp
    refine (normalClosure_le_iff (K' := R)).2 ?_
    rintro f _ ⟨y, rfl⟩ φ
    have := nf K
    exact (NumberField.IsTotallyReal.maximalRealSubfield_eq_top (K := K) ▸ Subfield.mem_top y :
      y ∈ NumberField.maximalRealSubfield K) (φ.comp f.toRingHom)
  have := nf Kh
  obtain ⟨d, hd, dp⟩ := Nat.exists_infinite_primes ((NumberField.discr Kh).natAbs + 4)
  have dd : ¬ (d : ℤ) ∣ NumberField.discr Kh := fun c => by
    have := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero _)) (Int.natCast_dvd.1 c)
    omega
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-(d : Qb)) two_pos
  have hE : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨d, δ, dp.pos, hδ, rfl⟩
  have key : ∀ (s : ℕ) (n : ℕ), 0 < s → ∀ X : ℕ → Prop,
      (∀ (Ω : Type) [Field Ω] [NumberField Ω] [IsGalois ℚ Ω] (K : IntermediateField ℚ Ω)
        [IsGalois ℚ K] [NumberField.IsTotallyReal K] (δ ζ : Ω), ¬ (d : ℤ) ∣ NumberField.discr K →
        δ ^ 2 = -(d : Ω) → IsPrimitiveRoot ζ s → ∃ σ : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ K, σ x = x) ∧ σ δ = δ ∧
          ∀ p : ℕ, p.Prime → n < p → ImprimitiveImage.IsFrobeniusAboveRationalPrime Ω σ p → X p) →
      ∃ p, p.Prime ∧ n < p ∧ X p ∧ Spl p (K ⊔ IntermediateField.adjoin ℚ {δ}) := by
    intro s n hs X hX
    have : NeZero s := ⟨hs.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb s
    obtain ⟨Ω, fΩ, hΩ, nΩ⟩ := @exists_normal
      (Kh ⊔ IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {ζ})
      (fd_sup (fd_sup inferInstance hE.fd) (fd_adjoin ζ))
    simp only [sup_le_iff, IntermediateField.adjoin_simple_le_iff] at hΩ
    obtain ⟨⟨a1, a2⟩, a3⟩ := hΩ
    have := nf Ω
    have : IsGalois ℚ Ω := (InfiniteGalois.normal_iff_isGalois Ω).1 ⟨fun x hx g => nΩ g x hx⟩
    have e : Kh ≃ₐ[ℚ] IntermediateField.restrict a1 := IntermediateField.restrictAlgEquiv a1
    have : IsGalois ℚ (IntermediateField.restrict a1) := @IsGalois.of_algEquiv _ _ _ _ _ _ _ _ gK e
    have := NumberField.IsTotallyReal.ofRingEquiv e.toRingEquiv
    obtain ⟨σ, s1, s2, s3⟩ := hX Ω (IntermediateField.restrict a1) ⟨δ, a2⟩ ⟨ζ, a3⟩
      (NumberField.discr_eq_discr_of_algEquiv _ e ▸ dd) (Subtype.ext (by simpa using hδ))
      (IsPrimitiveRoot.of_map_of_injective (f := Ω.val) (by simpa using hζ) Ω.val.injective)
    obtain ⟨p, pp, pn, pf, ps⟩ := pick_frob hc nΩ σ n
    have b1 := ps Kh a1 nK fun x hx => s1 x ((IntermediateField.mem_restrict a1 x).2 hx)
    have b2 := ps _ (IntermediateField.adjoin_simple_le_iff.2 a2) hE.nml fun x hx => by
      have : σ.liftNormal Qb ∈ Gal (IntermediateField.adjoin ℚ {δ}) := mem_Gal_adjoin.2
        ((σ.liftNormal_commutes Qb ⟨δ, a2⟩).trans (congrArg Subtype.val s2))
      exact Subtype.ext ((σ.liftNormal_commutes Qb x).symm.trans (mem_Gal.1 this x hx))
    exact ⟨p, pp, pn, s3 p pp pn pf, fun P a b g hg => mem_Gal_sup.2
      ⟨Gal_anti (IntermediateField.le_normalClosure K) (b1 P a b hg), b2 P a b hg⟩⟩
  refine ⟨_, hE, fun n => ?_⟩
  obtain ⟨p₀, a1, a2, a3, a4⟩ := key d (n + d) dp.pos (fun p => ¬ p ≡ 1 [MOD d])
    fun Ω _ _ _ K _ _ δ ζ x y z => (ImprimitiveImage.zP0 Ω K d δ ζ dp (by omega) x y z).imp
      fun σ h => ⟨h.1, h.2.1, fun p a b => h.2.2 p a (by omega)⟩
  have pos : 0 < p₀ * (p₀ - 1) := Nat.mul_pos a1.pos (by have := a1.two_le; omega)
  have nd : ¬ d ∣ p₀ * (p₀ - 1) := fun c => ((Nat.Prime.dvd_mul dp).1 c).elim
    (fun c => by have := (Nat.prime_dvd_prime_iff_eq dp a1).1 c; omega)
    fun c => a3 ((Nat.modEq_iff_dvd' a1.one_le).2 c).symm
  obtain ⟨p₁, b1, b2, b3, b4⟩ := key _ (p₀ * (p₀ - 1) + p₀) pos (fun p => p₀ * (p₀ - 1) ∣ p + 1)
    fun Ω _ _ _ K _ _ δ ζ x y z => (ImprimitiveImage.zP1 Ω K d _ δ ζ dp x y pos nd z).imp
      fun σ h => ⟨h.1, h.2.1, fun p a b => h.2.2.2 p a fun c => by
        have := Nat.le_of_dvd pos c; omega⟩
  exact ⟨p₀, p₁, a1, b1, by omega, by omega, b3, a4, b4⟩

end AutomorphyLiftingStatement
