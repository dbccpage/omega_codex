import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.CoboundaryOrthogonality
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃
namespace ArtinGaloisProofs.TamePoitouTateOrthogonality

section Lemmas₂
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {X : Type} [AddCommGroup X] {a : GQ → X →+ X}

theorem twistedDualAction_one (ha1 : ∀ x, a 1 x = x) (y : X →+ ZMod (p ^ m)) : twistedDualAction p m (Gal F) a 1 y = y := by
  ext x; simp [twistedDualAction, cyclotomicMod_eq_one, ext1_of_mem (one_mem (Gal F)), ha1]

theorem z1_one (ha1 : ∀ x, a 1 x = x) {h' : GQ → (X →+ ZMod (p ^ m))}
    (hh : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h') : h' 1 = 0 := by
  have := hh.2 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, twistedDualAction_one ha1] at this
  simpa using this

theorem z1_inv (ha1 : ∀ x, a 1 x = x) {h' : GQ → (X →+ ZMod (p ^ m))}
    (hh : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h') {g : GQ} (hg : g ∈ Gal F) (h0 : h' g = 0) : h' g⁻¹ = 0 := by
  have := hh.2 g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, z1_one ha1 hh, h0, map_zero, add_zero] at this
  exact this.symm

theorem z1_pow {h' : GQ → (X →+ ZMod (p ^ m))} (ha1 : ∀ x, a 1 x = x)
    (hh : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h') {g : GQ} (hg : g ∈ Gal F) (h0 : h' g = 0) (k : ℕ) : h' (g ^ k) = 0 := by
  induction k with
  | zero => simpa using z1_one ha1 hh
  | succ k ih => rw [pow_succ, hh.2 _ (pow_mem hg k) g hg, ih, h0, map_zero, add_zero]

theorem twistedDualAction_eq_self_on_inertia (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (ha1 : ∀ x, a 1 x = x) (P : Ideal CharactersWithLocalConditions.Zb)
    (hP : P.IsMaximal) (hp : (p : CharactersWithLocalConditions.Zb) ∉ P) {g : GQ} (hg : g ∈ Ine P ⊓ Gal F) (y : X →+ ZMod (p ^ m)) :
    twistedDualAction p m (Gal F) a g y = y := by
  have hc : (⟨P, hP⟩ : QPlace).char ≠ p := fun h => hp (by
    have := (⟨P, hP⟩ : QPlace).char_mem; rw [h] at this; exact this)
  have he : ArtinGalois.Newton.epm p m g = 1 := by
    rw [cyclotomicModPow_eq_toZModPow]
    have := Cheb.padicCyclotomicCharacter_inertia hc (show g ∈ (⟨P, hP⟩ : QPlace).I from hg.1)
    have e2 : (ratCyclotomicCharacter p g : ℤ_[p]) = 1 := congrArg Units.val this
    rw [e2, map_one]
  have hgi : g⁻¹ ∈ Ine P ⊓ Gal F := inv_mem hg
  ext x
  simp [twistedDualAction, he, action_trivial_on_inertia hac ha1 P hP hp _ hgi]

theorem twistedDualAction_mul (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x)) {g h : GQ} (hg : g ∈ Gal F)
    (hh : h ∈ Gal F) (y : X →+ ZMod (p ^ m)) :
    twistedDualAction p m (Gal F) a (g * h) y = twistedDualAction p m (Gal F) a g (twistedDualAction p m (Gal F) a h y) := by
  ext x
  simp only [twistedDualAction, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft]
  rw [mul_inv_rev, ext1_of_mem ((Gal F).mul_mem ((Gal F).inv_mem hh) ((Gal F).inv_mem hg)), ext1_of_mem ((Gal F).inv_mem hh),
    ext1_of_mem ((Gal F).inv_mem hg), hmul _ ((Gal F).inv_mem hh) _ ((Gal F).inv_mem hg), cyclotomicModPow_mul, mul_assoc]

theorem exists_finite_field_of_smooth_cochain {Y : Type} {h' : GQ → Y} (hs : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 h') :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g, ∀ u ∈ Gal N, h' (g * u) = h' g := by
  obtain ⟨N0, hN0⟩ := hs
  obtain ⟨N, hNf, hNK⟩ := GQ.exists_field N0.isOpen'
  exact ⟨N, hNf, fun g u hu => hN0 g u (by have : u ∈ FrobeniusInertiaGalois₂.Gal N := hu; rw [hNK] at this; exact this)⟩

theorem dual_cocycle_eq_zero_on_inertia {ι : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι} (hX : ∀ x : X, p ^ m • x = 0) (ha1 : ∀ x, a 1 x = x)
    (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (hQ : Q.Ok p m F) (i : ι)
    (h' : GQ → (X →+ ZMod (p ^ m))) (hh : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h') (h2 : h' (Q.τ i) = 0) :
    ∀ g ∈ Ine (Q.P i) ⊓ Gal F, h' g = 0 := by
  obtain ⟨N, hNf, hN⟩ := exists_finite_field_of_smooth_cochain hh.1
  intro g hg
  have := (hQ.tame i).2 (Multiplicative (X →+ ZMod (p ^ m))) (fun g => Multiplicative.ofAdd (h' g))
    (fun a ha b hb => by
      show Multiplicative.ofAdd (h' (a * b)) = Multiplicative.ofAdd (h' a) * Multiplicative.ofAdd (h' b)
      rw [hh.2 a ha.2 b hb.2, twistedDualAction_eq_self_on_inertia hac ha1 _ (hQ.max i).1 (hQ.max i).2 ha]; rfl)
    ⟨N, hNf, fun g _ u hu => by simp only [hN g u hu.2]⟩
    (fun g _ => ⟨m, by
      rw [← ofAdd_nsmul]
      have : p ^ m • h' g = 0 := by ext x; simp
      rw [this]; rfl⟩) g hg
  rw [h2, ofAdd_zero, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this
  exact this

end Lemmas₂

theorem cyclotomicModPow_pow (p : ℕ) [Fact p.Prime] (m : ℕ) (g : GQ) (k : ℕ) : ArtinGalois.Newton.epm p m (g ^ k) = ArtinGalois.Newton.epm p m g ^ k := by
  induction k with
  | zero => simp [cyclotomicMod_eq_one]
  | succ k ih => rw [pow_succ, cyclotomicModPow_mul, ih, pow_succ]

theorem eq_zero_of_coprime {M : Type} [AddCommGroup M] {a b : ℕ} (h : a.Coprime b) {v : M} (ha : a • v = 0)
    (hb : b • v = 0) : v = 0 := by
  have e := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one] at e
  have : ((1 : ℕ) : ℤ) • v = ((a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b) • v := by rw [← e]
  simpa only [add_smul, mul_comm (a : ℤ), mul_comm (b : ℤ), mul_smul, natCast_zsmul, ha, hb, smul_zero, add_zero,
    Nat.cast_one, one_smul] using this

section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {ι : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι}

theorem char_ne (hQ : Q.Ok p m F) (i : ι) : (chosenPlace hQ i).char ≠ p := fun h =>
  (hQ.max i).2 (by have := (chosenPlace hQ i).char_mem; rw [h] at this; exact this)

theorem coprime_char (hQ : Q.Ok p m F) (i : ι) (k : ℕ) : (p ^ k).Coprime (chosenPlace hQ i).char :=
  Nat.Coprime.pow_left _ ((Nat.coprime_primes (Fact.out) (QPlace.char_prime _)).2 (char_ne hQ i).symm)

theorem mem_decomposition_chosenPlace_of_inertia (hQ : Q.Ok p m F) (i : ι) {g : GQ} (hg : g ∈ Ine (Q.P i) ⊓ Gal F) : g ∈ (chosenPlace hQ i).D ⊓ Gal F :=
  mem_loc_iff.1 ⟨Ine_le_Dec _ hg.1, hg.2⟩

theorem frob_D (hF : FiniteDimensional ℚ F) (hQ : Q.Ok p m F) (i : ι) : (Q.φ i)⁻¹ ∈ (chosenPlace hQ i).D ⊓ Gal F :=
  mem_loc_iff.1 (LocalLiftingRing.B.frob_loc hF (hQ.max i).1 (hQ.frob i))

theorem frob_D' (hF : FiniteDimensional ℚ F) (hQ : Q.Ok p m F) (i : ι) : Q.φ i ∈ (chosenPlace hQ i).D ⊓ Gal F := by
  simpa using inv_mem (frob_D hF hQ i)

theorem tau_D (hQ : Q.Ok p m F) (i : ι) : Q.τ i ∈ (chosenPlace hQ i).D ⊓ Gal F := mem_decomposition_chosenPlace_of_inertia hQ i (hQ.tame i).1

theorem cyclotomicMod_eq_one_of_mem_decomposition (hF : FiniteDimensional ℚ F) (hQ : Q.Ok p m F) (i : ι) {g : GQ} (hg : g ∈ (chosenPlace hQ i).D ⊓ Gal F) :
    ArtinGalois.Newton.epm p m g = 1 := by
  obtain ⟨N2, hN2⟩ := PoitouTate₃.Unram.exists_ker_eps p m
  obtain ⟨N, hNf, hNK⟩ := GQ.exists_field N2.isOpen'
  have hP := (hQ.max i).1
  obtain ⟨k, σ, u, hσ, -, hu, e⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul (P := Q.P i) (k := F) hF hP (hQ.frob i) N hNf g
    (mem_loc_iff (P := chosenPlace hQ i) |>.2 hg)
  have h1 : ArtinGalois.Newton.epm p m σ = 1 := by
    rw [cyclotomicModPow_eq_toZModPow]
    have := Cheb.padicCyclotomicCharacter_inertia (char_ne hQ i) (show σ ∈ (chosenPlace hQ i).I from hσ.1)
    have e2 : (ratCyclotomicCharacter p σ : ℤ_[p]) = 1 := congrArg Units.val this
    rw [e2, map_one]
  have h2 : ArtinGalois.Newton.epm p m u = 1 := (hN2 u).1 (by have : u ∈ FrobeniusInertiaGalois₂.Gal N := hu; rw [hNK] at this; exact this)
  have h3 : ArtinGalois.Newton.epm p m (Q.φ i)⁻¹ = 1 := by
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ArtinSoluble.Qb (p ^ m)
    have hfix := LocalLiftingRing.B.pow_fix hP (QPlace.char_prime (chosenPlace hQ i)) (QPlace.char_mem (chosenPlace hQ i)) (coprime_char hQ i m)
      hz.pow_eq_one (hQ.frob i).2
    rw [cyclotomicModPow_eq_toZModPow]
    have h5 := Cheb.toZModPow_padicCyclotomicCharacter hz hfix
    refine (show PadicInt.toZModPow m ((ratCyclotomicCharacter p (Q.φ i)⁻¹ : ℤ_[p])) = _ from h5).trans ?_
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (hQ.norm i) |>.trans Nat.cast_one
  rw [e, cyclotomicModPow_mul, cyclotomicModPow_mul, h1, cyclotomicModPow_pow, h3, h2]; simp

section gen
variable {M : Type} [AddCommGroup M]

theorem vanish_gen (hF : FiniteDimensional ℚ F) (hM : ∀ v : M, p ^ m • v = 0) (hQ : Q.Ok p m F) (i : ι)
    (σ : GQ → M →+ M) (hσ1 : ∀ v, σ 1 v = v) (hσI : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, σ g v = v)
    (c : GQ → M) (hc : ArtinSoluble.PoitouTate₃.Z1 σ ((chosenPlace hQ i).D ⊓ Gal F) c) :
    (c 1 = 0) ∧ (∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∃ k : ℤ, c g = k • c (Q.τ i)) ∧
    (c (Q.φ i) = 0 → c (Q.τ i) = 0 → ∀ g ∈ (chosenPlace hQ i).D ⊓ Gal F, c g = 0) := by
  have hD1 : (1 : GQ) ∈ (chosenPlace hQ i).D ⊓ Gal F := one_mem _
  have c1 : c 1 = 0 := by
    have := hc.2 1 hD1 1 hD1
    rw [mul_one, hσ1] at this
    simpa using this
  obtain ⟨N, hNf, hN⟩ := exists_finite_field_of_smooth_cochain hc.1
  have hI : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∃ k : ℤ, c g = k • c (Q.τ i) := by
    intro g hg
    have := (hQ.tame i).2 (Multiplicative M) (fun g => Multiplicative.ofAdd (c g))
      (fun a ha b hb => by
        show Multiplicative.ofAdd (c (a * b)) = Multiplicative.ofAdd (c a) * Multiplicative.ofAdd (c b)
        rw [hc.2 a (mem_decomposition_chosenPlace_of_inertia hQ i ha) b (mem_decomposition_chosenPlace_of_inertia hQ i hb), hσI a ha]; rfl)
      ⟨N, hNf, fun g _ u hu => by simp only [hN g u hu.2]⟩
      (fun g _ => ⟨m, by rw [← ofAdd_nsmul, hM]; rfl⟩) g hg
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
    exact ⟨k, by rw [← ofAdd_zsmul] at hk; exact (Multiplicative.ofAdd.injective hk).symm⟩
  refine ⟨c1, hI, fun h1 h2 g hg => ?_⟩
  have hφ := frob_D hF hQ i
  have h1' : c (Q.φ i)⁻¹ = 0 := by
    have := hc.2 (Q.φ i)⁻¹ hφ (Q.φ i) (frob_D' hF hQ i)
    rw [inv_mul_cancel, c1, h1, map_zero, add_zero] at this
    exact this.symm
  have hpow : ∀ k : ℕ, c ((Q.φ i)⁻¹ ^ k) = 0 := fun k => by
    induction k with
    | zero => simpa using c1
    | succ k ih => rw [pow_succ, hc.2 _ (pow_mem hφ k) _ hφ, ih, h1', map_zero, add_zero]
  have hgl : g ∈ loc F (Q.P i) := mem_loc_iff (P := chosenPlace hQ i) |>.2 hg
  obtain ⟨k, s, u, hs, -, hu, e⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul (P := Q.P i) (k := F) hF (hQ.max i).1 (hQ.frob i) N hNf g hgl
  obtain ⟨k', hk'⟩ := hI s hs
  rw [e, hN _ u hu, hc.2 s (mem_decomposition_chosenPlace_of_inertia hQ i hs) _ (pow_mem hφ k), hpow k, map_zero, add_zero, hk', h2, smul_zero]

theorem tame_fix (hF : FiniteDimensional ℚ F) (hM : ∀ v : M, p ^ m • v = 0) (hQ : Q.Ok p m F) (i : ι)
    (σ : GQ → M →+ M) (hσ1 : ∀ v, σ 1 v = v) (hσI : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, σ g v = v)
    (hσmul : ∀ g ∈ (chosenPlace hQ i).D ⊓ Gal F, ∀ h ∈ (chosenPlace hQ i).D ⊓ Gal F, ∀ v, σ (g * h) v = σ g (σ h v))
    (c : GQ → M) (hc : ArtinSoluble.PoitouTate₃.Z1 σ ((chosenPlace hQ i).D ⊓ Gal F) c) :
    σ (Q.φ i)⁻¹ (c (Q.τ i)) = c (Q.τ i) := by
  obtain ⟨c1, hI, -⟩ := vanish_gen hF hM hQ i σ hσ1 hσI c hc
  obtain ⟨N, hNf, hN⟩ := exists_finite_field_of_smooth_cochain hc.1
  set φ' := (Q.φ i)⁻¹ with hφ'
  set τ := Q.τ i with hτdef
  have hP := (hQ.max i).1
  have hτ := (hQ.tame i).1
  have hφD := frob_D hF hQ i
  have hφl := LocalLiftingRing.B.frob_loc hF hP (hQ.frob i)
  set q := DworkFamily.St.qN F (Q.P i)
  obtain ⟨j, hj⟩ := (LocalLiftingRing.tm _ (Q.P i) N (QPlace.char_prime (chosenPlace hQ i)) hP (QPlace.char_mem (chosenPlace hQ i)) hNf).1 φ' q
    hφl.1 (hQ.frob i).2 τ hτ.1
  have hIU : ∀ {g}, g ∈ Ine (Q.P i) ⊓ Gal F → ∀ {h}, h ∈ Ine (Q.P i) ⊓ Gal F → c (g * h) = c g + c h := fun hg _ hh => by
    rw [hc.2 _ (mem_decomposition_chosenPlace_of_inertia hQ i hg) _ (mem_decomposition_chosenPlace_of_inertia hQ i hh), hσI _ hg]
  have hpowI : ∀ {g}, g ∈ Ine (Q.P i) ⊓ Gal F → ∀ n : ℕ, c (g ^ n) = n • c g := fun hg n => by
    induction n with
    | zero => simpa using c1
    | succ n ih => rw [pow_succ, hIU (pow_mem hg n) hg, ih, succ_nsmul]
  have hconj : φ' * τ * φ'⁻¹ ∈ Ine (Q.P i) ⊓ Gal F := by
    refine ⟨?_, (Gal F).mul_mem ((Gal F).mul_mem hφD.2 hτ.2) ((Gal F).inv_mem hφD.2)⟩
    have := QPlace.conj_mem_I (v := chosenPlace hQ i) (show φ' ∈ (chosenPlace hQ i).D from hφD.1) (show τ ∈ (chosenPlace hQ i).I from hτ.1)
    exact this
  set w := φ' * τ * φ'⁻¹ * (τ ^ q)⁻¹ with hw
  have hwI : w ∈ Ine (Q.P i) ⊓ Gal F := mul_mem hconj (inv_mem (pow_mem hτ q))
  have hw0 : c w = 0 := by
    have h1 : c (w ^ (chosenPlace hQ i).char ^ j) = 0 := by
      have := hN 1 _ hj
      rwa [one_mul, c1] at this
    rw [hpowI hwI] at h1
    exact eq_zero_of_coprime ((coprime_char hQ i m).symm.pow_left j) h1 (hM _)
  have e1 : φ' * τ * φ'⁻¹ = w * τ ^ q := by rw [hw]; group
  have hq : q • c τ = c τ := by
    have := (hQ.norm i)
    rw [nsmul_eq_mod_nsmul (n := p ^ m) q (hM _), this, ← nsmul_eq_mod_nsmul _ (hM _), one_smul]
  have e2 : c (φ' * τ * φ'⁻¹) = c τ := by
    rw [e1, hIU hwI (pow_mem hτ q), hw0, zero_add, hpowI hτ, hq]
  have hτD : τ ∈ (chosenPlace hQ i).D ⊓ Gal F := mem_decomposition_chosenPlace_of_inertia hQ i hτ
  have h4 : c φ' + σ φ' (c φ'⁻¹) = 0 := by rw [← hc.2 _ hφD _ (inv_mem hφD), mul_inv_cancel, c1]
  have e3 : c (φ' * τ * φ'⁻¹) = σ φ' (c τ) := by
    rw [hc.2 _ (mul_mem hφD hτD) _ (inv_mem hφD), hc.2 _ hφD _ hτD, hσmul _ hφD _ hτD, hσI _ hτ, add_right_comm, h4,
      zero_add]
  rw [← e3, e2]
end gen
end
end ArtinGaloisProofs.TamePoitouTateOrthogonality
