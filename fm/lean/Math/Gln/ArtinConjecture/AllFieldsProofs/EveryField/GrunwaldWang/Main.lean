import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrunwaldWang.TotallyComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.GrunwaldWangOddPrime
open ArtinSoluble ArtinSoluble.PoitouTate₃

theorem two_ne_zero' {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  have h := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)

theorem grunwald_wang_zmod_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {U : Subgroup GQ} (hU : IsOpen (U : Set GQ))
    (P : Set QPlace) (hPf : (QPlace.char '' P).Finite) (hPs : ∀ u ∈ U, ∀ v ∈ P, u • v ∈ P)
    (ψ : QPlace → GQ → ZMod p)
    (hmul : ∀ v ∈ P, ∀ x ∈ v.D ⊓ U, ∀ y ∈ v.D ⊓ U, ψ v (x * y) = ψ v x + ψ v y)
    (hcont : ∀ v ∈ P, ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ ∀ x ∈ v.D ⊓ U, ∀ y ∈ v.D ⊓ N, ψ v (x * y) = ψ v x)
    (hconj : ∀ v ∈ P, ∀ u ∈ U, ∀ x ∈ v.D ⊓ U, ψ (u • v) (u * x * u⁻¹) = ψ v x) :
    ∃ χ : GQ → ZMod p, (∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ N ≤ U ∧ ∀ x ∈ U, ∀ y ∈ N, χ (x * y) = χ x) ∧
      (∀ x ∈ U, ∀ y ∈ U, χ (x * y) = χ x + χ y) ∧ ∀ v ∈ P, ∀ x ∈ v.D ⊓ U, χ x = ψ v x := by
  classical
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  obtain ⟨N, hNo, hNc, -, hN2⟩ := PoitouTate₃.exists_quadratic (QPlace.exists_char_eq hp.out).choose
  have hNn : N.Normal := Subgroup.normal_of_index_eq_two hN2
  have hU' : IsOpen ((N ⊓ U : Subgroup GQ) : Set GQ) := hNo.inter hU
  have hc' : ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ N ⊓ U := fun g h => hNc g h.1
  have loc : ∀ v, ∃ x : GQ → ZMod (p ^ 1), v ∈ P →
      Z1 (triv p) (v.D ⊓ (N ⊓ U)) x ∧ ∀ a ∈ v.D ⊓ (N ⊓ U), x a = e.symm (ψ v a) := by
    intro v
    by_cases hv : v ∈ P
    · obtain ⟨M, hM, hMc⟩ := hcont v hv
      obtain ⟨x, hx, hxa⟩ := exists_local (p := p) (H := v.D ⊓ (N ⊓ U)) (ψ := fun a => e.symm (ψ v a))
        (fun a ha b hb => by rw [hmul v hv a ⟨ha.1, ha.2.2⟩ b ⟨hb.1, hb.2.2⟩, map_add])
        ⟨M, hM, fun a ha b hb => by simp only [hMc a ⟨ha.1, ha.2.2⟩ b ⟨hb.1.1, hb.2⟩]⟩
      exact ⟨x, fun _ => ⟨hx, hxa⟩⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose x hx using loc
  obtain ⟨h, hz, hh⟩ := grunwald_wang_totallyComplex hp2 hU' hc' P hPf (fun u hu v hv => hPs u hu.2 v hv) x
    (fun v hv => (hx v hv).1) (fun v hv u hu a ha => by
      have hua : u * a * u⁻¹ ∈ (u • v).D ⊓ (N ⊓ U) := by
        refine ⟨QPlace.mem_D_smul.2 ?_, (N ⊓ U).mul_mem ((N ⊓ U).mul_mem hu ha.2) ((N ⊓ U).inv_mem hu)⟩
        rw [show u⁻¹ * (u * a * u⁻¹) * u = a by group]; exact ha.1
      rw [(hx _ (hPs u hu.2 v hv)).2 _ hua, (hx v hv).2 a ha, hconj v hv u hu.2 a ⟨ha.1, ha.2.2⟩])
  let h1 : GQ → ZMod p := fun a => e (h a)
  have h1hom : ∀ a ∈ N ⊓ U, ∀ b ∈ N ⊓ U, h1 (a * b) = h1 a + h1 b := fun a ha b hb => by
    simp only [h1]; rw [hom_triv hz ha hb, map_add]
  have h1conj : ∀ g ∈ N ⊓ U, ∀ b ∈ N ⊓ U, h1 (g * b * g⁻¹) = h1 b := fun g hg b hb => by
    simp only [h1]; rw [conj_triv hz hg hb]
  have h1loc : ∀ v ∈ P, ∀ a ∈ v.D ⊓ (N ⊓ U), h1 a = ψ v a := fun v hv a ha => by
    simp only [h1]; rw [hh v hv a ha, (hx v hv).2 a ha, RingEquiv.apply_symm_apply]
  obtain ⟨c, hcU, hcN⟩ : ∃ c ∈ U, ∀ u ∈ U, u ∉ N → c⁻¹ * u ∈ N := by
    by_cases hex : ∃ c ∈ U, c ∉ N
    · obtain ⟨c, hc, hcn⟩ := hex
      exact ⟨c, hc, fun u _ hu => (Subgroup.mul_mem_iff_of_index_two hN2).2
        (iff_of_false (fun h => hcn (by simpa using N.inv_mem h)) hu)⟩
    · push Not at hex
      exact ⟨1, U.one_mem, fun u hu h => (h (hex u hu)).elim⟩
  have sq : ∀ a ∈ U, a * a ∈ N ⊓ U := fun a ha => ⟨Subgroup.mul_self_mem_of_index_two hN2 a, U.mul_mem ha ha⟩
  have cj : ∀ g ∈ U, ∀ a ∈ N ⊓ U, g * a * g⁻¹ ∈ N ⊓ U := fun g hg a ha =>
    ⟨hNn.conj_mem a ha.1 g, U.mul_mem (U.mul_mem hg ha.2) (U.inv_mem hg)⟩
  have two := two_ne_zero' hp2
  let t : ZMod p := 2⁻¹
  have ht : ∀ y : ZMod p, t * (y + y) = y := fun y => by
    rw [← two_mul, ← mul_assoc, inv_mul_cancel₀ two, one_mul]
  let χ0 : GQ → ZMod p := fun a => t * (h1 a + h1 (c * a * c⁻¹))
  have χ0hom : ∀ a ∈ N ⊓ U, ∀ b ∈ N ⊓ U, χ0 (a * b) = χ0 a + χ0 b := fun a ha b hb => by
    simp only [χ0]
    rw [h1hom a ha b hb, show c * (a * b) * c⁻¹ = (c * a * c⁻¹) * (c * b * c⁻¹) by group,
      h1hom _ (cj c hcU a ha) _ (cj c hcU b hb)]
    ring
  have χ0N : ∀ u ∈ N ⊓ U, ∀ a ∈ N ⊓ U, χ0 (u * a * u⁻¹) = χ0 a := fun u hu a ha => by
    simp only [χ0]
    rw [h1conj u hu a ha, show c * (u * a * u⁻¹) * c⁻¹ = (c * u * c⁻¹) * (c * a * c⁻¹) * (c * u * c⁻¹)⁻¹ by group,
      h1conj _ (cj c hcU u hu) _ (cj c hcU a ha)]
  have χ0c : ∀ a ∈ N ⊓ U, χ0 (c * a * c⁻¹) = χ0 a := fun a ha => by
    simp only [χ0]
    rw [show c * (c * a * c⁻¹) * c⁻¹ = (c * c) * a * (c * c)⁻¹ by group, h1conj _ (sq c hcU) a ha]
    ring
  have χ0U : ∀ u ∈ U, ∀ a ∈ N ⊓ U, χ0 (u * a * u⁻¹) = χ0 a := fun u hu a ha => by
    by_cases huN : u ∈ N
    · exact χ0N u ⟨huN, hu⟩ a ha
    · have hw : c⁻¹ * u ∈ N ⊓ U := ⟨hcN u hu huN, U.mul_mem (U.inv_mem hcU) hu⟩
      rw [show u * a * u⁻¹ = c * ((c⁻¹ * u) * a * (c⁻¹ * u)⁻¹) * c⁻¹ by group,
        χ0c _ (cj _ hw.2 a ha), χ0N _ hw a ha]
  have χ0sq : ∀ a ∈ N ⊓ U, χ0 (a * a) = χ0 a + χ0 a := fun a ha => χ0hom a ha a ha
  let χ : GQ → ZMod p := fun a => t * χ0 (a * a)
  have s_add : ∀ a ∈ U, ∀ b ∈ U, χ0 ((a * b) * (a * b)) = χ0 (a * a) + χ0 (b * b) := fun a ha b hb => by
    by_cases haN : a ∈ N
    · have ha' : a ∈ N ⊓ U := ⟨haN, ha⟩
      rw [show (a * b) * (a * b) = a * (b * a * b⁻¹) * (b * b) by group,
        χ0hom _ ((N ⊓ U).mul_mem ha' (cj b hb a ha')) _ (sq b hb), χ0hom _ ha' _ (cj b hb a ha'),
        χ0U b hb a ha', χ0sq a ha']
    · by_cases hbN : b ∈ N
      · have hb' : b ∈ N ⊓ U := ⟨hbN, hb⟩
        rw [show (a * b) * (a * b) = (a * b * a⁻¹) * (a * a) * b by group,
          χ0hom _ ((N ⊓ U).mul_mem (cj a ha b hb') (sq a ha)) _ hb', χ0hom _ (cj a ha b hb') _ (sq a ha),
          χ0U a ha b hb', χ0sq b hb']
        ring
      · have hab : a * b ∈ N ⊓ U :=
          ⟨(Subgroup.mul_mem_iff_of_index_two hN2).2 (iff_of_false haN hbN), U.mul_mem ha hb⟩
        rw [← χ0hom _ (sq a ha) _ (sq b hb), show a * a * (b * b) = (a * (a * b) * a⁻¹) * (a * b) by group,
          χ0hom _ (cj a ha _ hab) _ hab, χ0U a ha _ hab, χ0sq _ hab]
  obtain ⟨N0, hN0⟩ := hz.sm
  have h00 : h 1 = 0 := by
    have := hom_triv hz (N ⊓ U).one_mem (N ⊓ U).one_mem
    rw [mul_one] at this
    linear_combination -this
  have hN0z : ∀ y ∈ N0, h y = 0 := fun y hy => by
    have := hN0 1 y hy
    rw [one_mul] at this
    rw [this, h00]
  refine ⟨χ, ⟨N0.toSubgroup ⊓ (N ⊓ U), N0.isOpen.inter hU', fun y hy => hy.2.2, fun a ha y hy => ?_⟩,
    fun a ha b hb => ?_, fun v hv a ha => ?_⟩
  · have hyU : y ∈ U := hy.2.2
    have e1 : χ (a * y) = χ a + χ y := by
      simp only [χ]; rw [s_add a ha y hyU, mul_add]
    rw [e1]
    have e2 : χ y = 0 := by
      simp only [χ, χ0]
      have hcy : c * (y * y) * c⁻¹ ∈ N0 := N0.isNormal'.conj_mem _ (N0.mul_mem hy.1 hy.1) c
      simp only [h1, hN0z _ (N0.mul_mem hy.1 hy.1), hN0z _ hcy, map_zero, add_zero, mul_zero]
    rw [e2, add_zero]
  · simp only [χ]; rw [s_add a ha b hb, mul_add]
  · have hv' : c • v ∈ P := hPs c hcU v hv
    have haa : a * a ∈ v.D ⊓ (N ⊓ U) := ⟨v.D.mul_mem ha.1 ha.1, sq a ha.2⟩
    have hcaa : c * (a * a) * c⁻¹ ∈ (c • v).D ⊓ (N ⊓ U) := by
      refine ⟨QPlace.mem_D_smul.2 ?_, cj c hcU _ haa.2⟩
      rw [show c⁻¹ * (c * (a * a) * c⁻¹) * c = a * a by group]; exact haa.1
    simp only [χ, χ0]
    rw [h1loc v hv _ haa, h1loc _ hv' _ hcaa, hconj v hv c hcU _ ⟨haa.1, haa.2.2⟩, ht,
      hmul v hv a ha a ha, ht]

theorem ramified {p : ℕ} [hp : Fact p.Prime] (v : QPlace) (hv : v.char ≠ p)
    (hmu : ∀ x ∈ v.D, (p : ℤ_[p]) ∣ ((eps p (ofAbsGaloisRat p x) : ℤ_[p]ˣ) : ℤ_[p]) - 1) :
    ∃ ψ : GQ → ZMod p, (∀ x ∈ v.D, ∀ y ∈ v.D, ψ (x * y) = ψ x + ψ y) ∧
      (∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ ∀ x ∈ v.D, ∀ y ∈ v.D ⊓ N, ψ (x * y) = ψ x) ∧
      ∃ τ ∈ v.I, ψ τ = 1 := by
  classical
  have hℓ0 : v.char ≠ 0 := v.char_prime.ne_zero
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  let k : GQ → ZMod p := fun g => e (PadicInt.toZModPow 1 (Qb.kummer p v.char g))
  have hcyc : ∀ x ∈ v.D, PadicInt.toZModPow 1 (((cyclotomicCharacter Qb p x.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) = 1 := by
    intro x hx
    have e1 : ((eps p (ofAbsGaloisRat p x) : ℤ_[p]ˣ) : ℤ_[p]) = cyclotomicCharacter Qb p x.toRingEquiv := by
      simp [eps, toAbsGaloisRat_ofAbsGaloisRat]; rfl
    have hk : ((cyclotomicCharacter Qb p x.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one, ← e1]; exact hmu x hx
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hk
    exact hk
  have hom : ∀ x ∈ v.D, ∀ y, k (x * y) = k x + k y := fun x hx y => by
    simp only [k]; rw [Qb.kummer_mul hℓ0, map_add, map_mul, hcyc x hx, one_mul, map_add]
  have k1 : k 1 = 0 := by
    have := hom 1 v.D.one_mem 1
    rw [mul_one] at this
    linear_combination -this
  refine ⟨k, fun x hx y _ => hom x hx y, ⟨MulAction.stabilizer GQ (Qb.root p (v.char : Qb) 1),
    (GQ.isLocallyConstant_apply _).isOpen_fiber _, fun x hx y hy => ?_⟩, ?_⟩
  · rw [hom x hx y]
    have hy2 : y (Qb.root p (v.char : Qb) 1) = Qb.root p (v.char : Qb) 1 := by
      simpa using MulAction.mem_stabilizer_iff.1 hy.2
    have : PadicInt.toZModPow 1 (Qb.kummer p v.char y) = ((0 : ℕ) : ZMod (p ^ 1)) :=
      (Qb.toZModPow_kummer hℓ0).2 (by rw [pow_zero, one_mul]; exact hy2)
    simp only [k, this, Nat.cast_zero, map_zero, add_zero]
  · obtain ⟨τ, hτI, hτ⟩ := v.exists_isTameGen
    have hcop : p.Coprime v.char := (Nat.coprime_primes hp.out v.char_prime).2 (Ne.symm hv)
    have hroot : Qb.root p (v.char : Qb) 1 ^ p = (v.char : Qb) := by
      simpa using Qb.root_pow (p := p) (v.char : Qb) 1
    have prim := hτ p hcop _ hroot
    have hne : k τ ≠ 0 := by
      intro h0
      have h0' := (map_eq_zero_iff e e.injective).1 h0
      have hs := Qb.kummer_spec (p := p) v.char τ 1
      rw [h0', ZMod.val_zero, pow_zero, one_mul] at hs
      rw [hs, div_self (Qb.root_ne_zero hℓ0 1)] at prim
      exact hp.out.one_lt.ne' (prim.eq_orderOf.trans orderOf_one)
    have hpow : ∀ n : ℕ, k (τ ^ n) = n • k τ := by
      intro n
      induction n with
      | zero => simpa using k1
      | succ n ih => rw [pow_succ, hom _ (pow_mem (v.I_le_D hτI) n) τ, ih, succ_nsmul]
    refine ⟨τ ^ (k τ)⁻¹.val, pow_mem hτI _, ?_⟩
    rw [hpow, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne]

end ArtinAllFieldsProofs.GrunwaldWangOddPrime
