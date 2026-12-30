import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.IntermediateCuspidal

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantCyclicDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam

theorem gal_anti {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem fld_le {K L : Fld} (h : Gal L ≤ Gal K) : K ≤ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact fun x hx => (IntermediateField.mem_fixedField_iff _ _).2 fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 (h hg) x hx

structure Env (E K₀ K' : Fld) (G : Subgroup AbsGaloisRat) (p : ℕ) : Prop where
  pp : p.Prime
  odd : Odd p
  hE : ∀ a b : AbsGaloisRat, a * b ∈ Gal E ↔ (a ∈ Gal E ↔ b ∈ Gal E)
  SubfieldLe : E ≤ K₀
  ab : ∀ x ∈ Gal K₀, ∀ y ∈ Gal K₀, x * y * x⁻¹ * y⁻¹ ∈ Gal K'
  comm : ∀ g ∈ G, ∀ x ∈ Gal K₀, g * x * g⁻¹ * x⁻¹ ∈ Gal K'
  cop : ∃ m : ℕ, m.Coprime p ∧ ∀ h ∈ G, h ^ m ∈ Gal K'
  hc : ∃ c ∈ G, c ∉ Gal E
  tc : ∀ (L : Fld) [NumberField L], E ≤ L → IsTotallyComplex L

variable {E K₀ K' : Fld} {G : Subgroup AbsGaloisRat} {p : ℕ}

theorem pres_of {L : Fld} (h0 : K₀ ≤ L) (h1 : L ≤ K') {g : AbsGaloisRat}
    (h : ∀ x ∈ Gal K₀, g⁻¹ * x * g * x⁻¹ ∈ Gal K') : ∀ z ∈ L, g z ∈ L := by
  intro z hz
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro f hf
  have e : g⁻¹ * f * g ∈ Gal L := by
    have := mul_mem (gal_anti h1 (h f (gal_anti h0 hf))) hf
    rwa [inv_mul_cancel_right] at this
  have e2 : (g⁻¹ * f * g) z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 e z hz
  calc f (g z) = (g * (g⁻¹ * f * g)) z := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]; rfl
    _ = g z := congrArg g e2

theorem Env.pG (V : Env E K₀ K' G p) {L : Fld} (h0 : K₀ ≤ L) (h1 : L ≤ K') {g : AbsGaloisRat} (hg : g ∈ G) :
    ∀ z ∈ L, g z ∈ L :=
  pres_of h0 h1 fun x hx => by have := V.comm g⁻¹ (inv_mem hg) x hx; rwa [inv_inv] at this

theorem Env.pK (V : Env E K₀ K' G p) {L : Fld} (h0 : K₀ ≤ L) (h1 : L ≤ K') {g : AbsGaloisRat} (hg : g ∈ Gal K₀) :
    ∀ z ∈ L, g z ∈ L :=
  pres_of h0 h1 fun x hx => by have := V.ab g⁻¹ (inv_mem hg) x hx; rwa [inv_inv] at this

structure Lev (K' L : Fld) (p k : ℕ) (Θ : Gal L →* ℂˣ) (γ : Gal L) : Prop where
  ker : ∀ g : Gal L, Θ g = 1 ↔ g.1 ∈ Gal K'
  ord : orderOf (Θ γ) = p ^ k
  gen : ∀ g : Gal L, ∃ m : ℕ, Θ g = Θ γ ^ m

theorem step_ex (hp : p.Prime) {L : Fld} [NumberField L] [NumberField K'] (h1 : L ≤ K') {k : ℕ}
    {Θ : Gal L →* ℂˣ} {γ : Gal L} (T : Lev K' L p (k + 1) Θ γ) :
    ∃ L₁ : Fld, ∃ (_ : NumberField L₁) (η : Gal L →* ℂˣ) (Θ₁ : Gal L₁ →* ℂˣ) (γ₁ : Gal L₁),
      L ≤ L₁ ∧ L₁ ≤ K' ∧ ArtinGalois.Data.CycExt p L L₁ ∧ γ.1 ∉ Gal L₁ ∧ (∀ g, η g = 1 ↔ g.1 ∈ Gal L₁) ∧ η ^ p = 1 ∧
      γ₁.1 = γ.1 ^ p ∧ Lev K' L₁ p k Θ₁ γ₁ := by
  let η : Gal L →* ℂˣ := (powMonoidHom (p ^ k)).comp Θ
  have hη : ∀ g, η g = Θ g ^ (p ^ k) := fun g => rfl
  have hord : orderOf (η γ) = p := by
    rw [hη, orderOf_pow' _ (pow_ne_zero _ hp.ne_zero), T.ord, pow_succ,
      Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hpow : ∀ g, η g ^ p = 1 := fun g => by
    obtain ⟨m, hm⟩ := T.gen g
    rw [hη, hm, ← pow_mul, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, T.ord, pow_succ]
    exact ⟨m, by ring⟩
  have hrange : η.range = Subgroup.zpowers (η γ) := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨γ, rfl⟩)
    rintro _ ⟨g, rfl⟩
    obtain ⟨m, hm⟩ := T.gen g
    refine ⟨(m : ℤ), ?_⟩
    show η γ ^ (m : ℤ) = η g
    rw [zpow_natCast, hη, hη, hm, ← pow_mul, ← pow_mul, mul_comm]
  let U : Subgroup AbsGaloisRat := η.ker.map (Gal L).subtype
  have memU : ∀ g : Gal L, g.1 ∈ U ↔ η g = 1 := fun g => by
    refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
    rintro ⟨x, hx, e⟩
    obtain rfl : x = g := Subtype.ext e
    exact hx
  have UL : U ≤ Gal L := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have KU : Gal K' ≤ U := fun g hg => (memU ⟨g, gal_anti h1 hg⟩).2 (by rw [hη, (T.ker _).2 hg, one_pow])
  have hU : IsOpen (U : Set AbsGaloisRat) := Subgroup.isOpen_mono KU (IntermediateField.fixingSubgroup_isOpen K')
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : Fld, L₁ = IntermediateField.fixedField U := ⟨_, rfl⟩
  have hG : Gal L₁ = U := by
    rw [hL₁]
    exact InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen hU⟩
  have le : L ≤ L₁ := fld_le (hG ▸ UL)
  have le₁ : L₁ ≤ K' := fld_le (hG ▸ KU)
  have : FiniteDimensional ℚ L₁ := FiniteDimensional.of_injective
    (IntermediateField.inclusion le₁).toLinearMap (IntermediateField.inclusion_injective le₁)
  haveI nf : NumberField L₁ := ⟨⟩
  have hidx : (Gal L₁).relIndex (Gal L) = p := by
    have e : (Gal L₁).subgroupOf (Gal L) = η.ker := by
      ext x
      rw [Subgroup.mem_subgroupOf, hG, memU, MonoidHom.mem_ker]
    unfold Subgroup.relIndex
    rw [e, Subgroup.index_ker, hrange, Nat.card_zpowers, hord]
  have hfin : Module.finrank ℚ L₁ = p * Module.finrank ℚ L := by
    have e := IntermediateField.finrank_bot_mul_relfinrank le
    rw [(TotallyRealFunctoriality.QuadraticStepLifting.rf le).trans hidx] at e
    rw [← e, mul_comm]
  have hnm : γ.1 ∉ Gal L₁ := by
    rw [hG, memU]
    intro h
    rw [h, orderOf_one] at hord
    exact hp.one_lt.ne hord
  have hker : ∀ g, η g = 1 ↔ g.1 ∈ Gal L₁ := fun g => by rw [hG, memU]
  have hcyc : ArtinGalois.Data.CycExt p L L₁ := by
    refine ⟨le, inferInstance, hfin, fun g hg x hx => ?_, γ.1, γ.2, fun g hg => ?_⟩
    · rw [hL₁, IntermediateField.mem_fixedField_iff] at hx ⊢
      intro f hf
      have hc : g⁻¹ * f * g ∈ U := by
        have hf' := UL hf
        refine (memU ⟨_, mul_mem (mul_mem (inv_mem hg) hf') hg⟩).2 ?_
        show η ((⟨g, hg⟩ : Gal L)⁻¹ * ⟨f, hf'⟩ * ⟨g, hg⟩) = 1
        rw [map_mul, map_mul, (memU ⟨f, hf'⟩).1 hf, mul_one, map_inv, inv_mul_cancel]
      calc f (g x) = (g * (g⁻¹ * f * g)) x := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]; rfl
        _ = g x := congrArg g (hx _ hc)
    · obtain ⟨m, hm⟩ := T.gen ⟨g, hg⟩
      refine ⟨m, fun x hx => ?_⟩
      have h : ((γ ^ m)⁻¹ * (⟨g, hg⟩ : Gal L)).1 ∈ Gal L₁ := by
        rw [← hker, map_mul, map_inv, map_pow, hη, hη, hm, ← pow_mul, ← pow_mul, mul_comm, mul_inv_eq_one, mul_comm]
      have e := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x hx
      calc g x = (γ.1 ^ m * ((γ.1 ^ m)⁻¹ * g)) x := by rw [mul_inv_cancel_left]
        _ = (γ.1 ^ m) x := congrArg (γ.1 ^ m : AbsGaloisRat) e
  have hmem : γ.1 ^ p ∈ Gal L₁ := by
    have : (γ ^ p).1 ∈ Gal L₁ := (hker _).1 (by rw [map_pow, hpow])
    exact this
  refine ⟨L₁, nf, η, Θ.comp (Subgroup.inclusion (gal_anti le)), ⟨_, hmem⟩, le, le₁, hcyc, hnm, hker,
    MonoidHom.ext hpow, rfl, fun g => T.ker _, ?_, fun g => ?_⟩
  · show orderOf (Θ (γ ^ p)) = p ^ k
    rw [map_pow, orderOf_pow' _ hp.ne_zero, T.ord, pow_succ, Nat.gcd_eq_right (dvd_mul_left _ _),
      Nat.mul_div_cancel _ hp.pos]
  · obtain ⟨m, hm⟩ := T.gen (Subgroup.inclusion (gal_anti le) g)
    have h : η (Subgroup.inclusion (gal_anti le) g) = 1 := (hker _).2 g.2
    rw [hη, hm, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, T.ord, pow_succ, mul_comm m] at h
    obtain ⟨t, rfl⟩ := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).1 h
    refine ⟨t, ?_⟩
    show Θ (Subgroup.inclusion (gal_anti le) g) = Θ (γ ^ p) ^ t
    rw [hm, map_pow, ← pow_mul]

theorem hasBaseChangeParameters_refl {L : Fld} [NumberField L] {n : ℕ} (φ : RamanujanSelberg.G L n → ℂ) : HasBaseChangeParameters φ φ :=
  Eventually.of_forall fun w v f ho => by
    obtain ⟨P, hP, e1, e2⟩ := ho.1
    obtain rfl : v = w := ArtinGaloisProofs.DescentsExistUnique.lies_unique (⟨hP, e2⟩ : Lies P v) ⟨hP, e1⟩
    obtain rfl : f = 1 := by
      have e := ho.2.symm.trans (pow_one _).symm
      exact Nat.pow_right_injective
        (by rw [ArtinGaloisProofs.DescentsExistUnique.norm_lies (⟨hP, e2⟩ : Lies P v)]; exact ArtinGaloisProofs.DescentsExistUnique.one_lt_residueCard_of_lies ⟨hP, e2⟩) e
    simp

theorem ac_pow {L : Fld} [NumberField L] {n : ℕ} (hE : ∀ a b : AbsGaloisRat, a * b ∈ Gal E ↔ (a ∈ Gal E ↔ b ∈ Gal E))
    {g : AbsGaloisRat} (hg : ∀ i : ℕ, ∀ x ∈ L, (g ^ i) x ∈ L) {φ : RamanujanSelberg.G L n → ℂ} (a : HasConjugateParameters E g φ φ) :
    ∀ i : ℕ, HasConjugateParameters E (g ^ i) φ φ
  | 0 => by rw [pow_zero]; exact ac_triv (one_mem _) (one_mem _) φ
  | i + 1 => by rw [pow_succ']; exact ac_comp hE (hg i) (ac_pow hE hg a i) a

end ArtinGaloisProofs.InvariantCyclicDescent
