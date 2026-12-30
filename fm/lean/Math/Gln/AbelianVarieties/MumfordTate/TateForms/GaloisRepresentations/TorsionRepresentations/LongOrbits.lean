import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicLogarithm.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

variable {K : IntermediateField ℚ ℂ}

def CRep_cmp (p : ℕ) : Subring (∀ ν : ℕ, ZMod (p ^ ν)) where
  carrier := {s | ∀ k1 k2 (h : k1 ≤ k2), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k1)) (s k2) = s k1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    intro k1 k2 h
    simp only [Pi.mul_apply, map_mul, ha k1 k2 h, hb k1 k2 h]
  one_mem' := by
    simp only [Set.mem_setOf_eq]
    intro k1 k2 h
    exact map_one _
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    intro k1 k2 h
    simp only [Pi.add_apply, map_add, ha k1 k2 h, hb k1 k2 h]
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    intro k1 k2 h
    exact map_zero _
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    intro k1 k2 h
    simp only [Pi.neg_apply, map_neg, ha k1 k2 h]

theorem CRep_mem (p : ℕ) (s : ∀ ν : ℕ, ZMod (p ^ ν)) : s ∈ CRep_cmp p ↔
    ∀ k1 k2 (h : k1 ≤ k2), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k1)) (s k2) = s k1 :=
  Iff.rfl

def CRep_f (p : ℕ) (k : ℕ) : CRep_cmp p →+* ZMod (p ^ k) :=
  (Pi.evalRingHom (fun ν : ℕ => ZMod (p ^ ν)) k).comp (CRep_cmp p).subtype

theorem zmod_castHom_comp_prime_pow_compat (p : ℕ) (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow p hk) _).comp (CRep_f p k2) = CRep_f p k1 := by
  ext s
  exact (CRep_mem p s.1).1 s.2 k1 k2 hk

theorem GalRep.exists_padic (X : GalRep K n) (p : ℕ) [Fact p.Prime] :
    ∃ R : (ℂ ≃ₐ[K] ℂ) →* Mat ℤ_[p] n, ∀ γ ν, (R γ).map (PadicInt.toZModPow ν) = X.r (p ^ ν) γ := by
  have hp0 : ∀ ν, p ^ ν ≠ 0 := fun ν => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let e : (ℂ ≃ₐ[K] ℂ) → Fin n → Fin n → CRep_cmp p := fun γ i j =>
    ⟨fun ν => X.r (p ^ ν) γ i j, (CRep_mem p _).2 fun k1 k2 h => by
      have := congrFun (congrFun (X.rep_castHom_compatible (pow_dvd_pow p h) (hp0 k2) γ) i) j
      simpa [Matrix.map_apply] using this⟩
  let L := PadicInt.lift (zmod_castHom_comp_prime_pow_compat p)
  have hL : ∀ ν (s : CRep_cmp p), PadicInt.toZModPow ν (L s) = s.1 ν := fun ν s =>
    RingHom.congr_fun (PadicInt.lift_spec (zmod_castHom_comp_prime_pow_compat p) ν) s
  refine ⟨{ toFun := fun γ => Matrix.of fun i j => L (e γ i j), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · ext i j
    rw [← PadicInt.ext_of_toZModPow]
    intro ν
    simp only [Matrix.of_apply, hL, e, map_one, Matrix.one_apply]
    split_ifs <;> simp
  · intro a b
    ext i j
    rw [← PadicInt.ext_of_toZModPow]
    intro ν
    simp only [Matrix.of_apply, hL, e, map_mul, Matrix.mul_apply, map_sum]
  · intro γ ν
    ext i j
    simp only [Matrix.map_apply, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, hL, e]

theorem CRep_zmod_eq_of_pow {N : ℕ} [NeZero N] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b : ZMod N}
    (h : ζ ^ a.val = ζ ^ b.val) : a = b := by
  exact ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

theorem CRep_prim (N : ℕ) (hN : N ≠ 0) : IsPrimitiveRoot (ee (1 / (N : ℝ))) N := by
  have := Complex.isPrimitiveRoot_exp N hN
  convert this using 1
  simp only [ee]
  congr 1
  push_cast
  ring

theorem GalRep.chi_eq (X : GalRep K n) (p : ℕ) [Fact p.Prime] (γ : ℂ ≃ₐ[K] ℂ) (ν : ℕ) :
    PadicInt.toZModPow ν (cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) = X.χ (p ^ ν) γ := by
  have hN : p ^ ν ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  haveI : NeZero (p ^ ν) := ⟨hN⟩
  have hζ := CRep_prim (p ^ ν) hN
  apply CRep_zmod_eq_of_pow hζ
  have h1 := cyclotomicCharacter.spec p γ.toRingEquiv (ee (1 / ((p ^ ν : ℕ) : ℝ))) (n := ν)
    hζ.pow_eq_one
  have h2 := X.χ_spec (p ^ ν) hN γ
  rw [← h1, ← h2]
  rfl

theorem CRep_ev_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : Ten R J n)
    (T : Mat R n) : ev (fun i => f (w i)) (T.map f) = fun I => f (ev w T I) := by
  funext I
  simp [ev, map_sum, map_mul, map_prod, Matrix.map_apply]

theorem CRep_ev_smul {S : Type} [CommRing S] (c : S) (w : Ten S J n) (T : Mat S n) :
    ev (c • w) T = c • ev w T := by
  funext I
  simp [ev, Finset.mul_sum, mul_assoc]

theorem CRep_ev_ev {S : Type} [CommRing S] (w : Ten S J n) (A B : Mat S n) :
    ev (ev w A) B = ev w (A * B) := by
  funext I
  simp only [ev, Matrix.mul_apply, Finset.sum_mul, Fintype.prod_sum, Finset.mul_sum,
    Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm

theorem CRep_ev_one {S : Type} [CommRing S] (w : Ten S J n) : ev w 1 = w := by
  funext I
  simp only [ev]
  rw [Finset.sum_eq_single I]
  · simp [Matrix.one_apply]
  · intro i _ hi
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hi
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Matrix.one_apply, hs]), mul_zero]
  · simp

theorem CRep_coe_smul {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) (j : ℕ) (w : Ten ℤ J n) (I : J → Fin n) :
    PadicInt.Coe.ringHom ((c ^ j • fun i => (w i : ℤ_[p])) I) =
      ((c : ℚ_[p]) ^ j • fun i => (w i : ℚ_[p])) I := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_intCast]
  rfl

theorem CRep_coe_inj {p : ℕ} [Fact p.Prime] :
    Function.Injective (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) := Subtype.val_injective

theorem fixMod_iff (X : GalRep K n) {p : ℕ} [Fact p.Prime] {γ : ℂ ≃ₐ[K] ℂ} {R : Mat ℤ_[p] n}
    (h : ∀ ν, R.map (PadicInt.toZModPow ν) = X.r (p ^ ν) γ) (j : ℕ) (w : Ten ℤ J n) :
    (∀ ν, FixMod X (p ^ ν) γ j w) ↔ ev (fun i => (w i : ℚ_[p])) (R.map (↑))
      = ((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) : ℚ_[p]) ^ j • fun i => (w i : ℚ_[p]) := by
  have key : ∀ ν, FixMod X (p ^ ν) γ j w ↔
      ∀ I, PadicInt.toZModPow ν (ev (fun i => (w i : ℤ_[p])) R I) =
        PadicInt.toZModPow ν (((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) ^ j •
          fun i => (w i : ℤ_[p])) I) := by
    intro ν
    unfold FixMod
    rw [← h ν, ← X.chi_eq p γ ν]
    have hw : (fun i => (w i : ZMod (p ^ ν))) = fun i => PadicInt.toZModPow ν (w i : ℤ_[p]) := by
      funext i
      simp
    rw [hw, CRep_ev_map, funext_iff]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
  have h2 : (∀ ν, FixMod X (p ^ ν) γ j w) ↔ ev (fun i => (w i : ℤ_[p])) R =
      (cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) ^ j • fun i => (w i : ℤ_[p]) := by
    simp only [key]
    constructor
    · intro H
      funext I
      exact PadicInt.ext_of_toZModPow.1 fun ν => H ν I
    · intro H ν I
      rw [H]
  rw [h2]
  have hQ := CRep_ev_map PadicInt.Coe.ringHom (fun i => (w i : ℤ_[p])) R
  have hw : (fun i => PadicInt.Coe.ringHom ((w i : ℤ_[p]))) = fun i => (w i : ℚ_[p]) := by
    funext i
    simp
  rw [hw] at hQ
  change _ ↔ ev (fun i => (w i : ℚ_[p])) (R.map PadicInt.Coe.ringHom) = _
  rw [hQ]
  constructor
  · intro H
    funext I
    rw [H, CRep_coe_smul]
  · intro H
    funext I
    apply CRep_coe_inj
    have := congrFun H I
    rw [← CRep_coe_smul] at this
    exact this

theorem CRep_norm_le {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {ν : ℕ}
    (hx : PadicInt.toZModPow ν x = 0) : ‖(x : ℚ_[p])‖ ≤ ((p : ℝ) ^ ν)⁻¹ := by
  have hm : x ∈ (Ideal.span {(p : ℤ_[p]) ^ ν} : Ideal ℤ_[p]) := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact hx
  have := (PadicInt.norm_le_pow_iff_mem_span_pow x ν).2 hm
  rw [_root_.zpow_neg, zpow_natCast] at this
  exact this

theorem CRep_norm_nat_ge (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 0 < m) :
    1 / (m : ℝ) ≤ ‖(m : ℚ_[p])‖ := by
  have hp : p.Prime := Fact.out
  have hq : ((m : ℚ) : ℚ_[p]) = (m : ℚ_[p]) := by push_cast; rfl
  rw [← hq, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by positivity)]
  push_cast
  rw [padicValRat.of_nat, _root_.zpow_neg, zpow_natCast, one_div]
  apply inv_anti₀ (pow_pos (by exact_mod_cast hp.pos) _)
  exact_mod_cast Nat.le_of_dvd hm pow_padicValNat_dvd

theorem exists_long_orbit {X : GalRep K n} (hX : OpenKer X) {p : ℕ} [Fact p.Prime] {j : ℕ}
    {w : Ten ℤ J n} (h : ¬ TateAt X p j w) (C : ℕ) : ∃ ν₀, ∀ ν ≥ ν₀,
      ∃ (γ : Fin (ν ^ C) → ℂ ≃ₐ[K] ℂ) (ψ : Fin (ν ^ C) → Ten (ZMod (p ^ ν)) J n),
        Function.Injective ψ ∧ ∀ i, ev (ψ i) (X.r (p ^ ν) (γ i))
          = X.χ (p ^ ν) (γ i) ^ j • fun s => (w s : ZMod (p ^ ν)) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨F₂, hF₂, hF₂r⟩ := hX (p ^ 2) hp2
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℂ, ζ = ee (1 / ((p ^ 2 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hζ : IsPrimitiveRoot ζ (p ^ 2) := hζdef ▸ CRep_prim _ hp2
  have hζi : IsIntegral ℚ ζ := (hζ.isIntegral (Nat.pos_of_ne_zero hp2)).tower_top
  haveI : FiniteDimensional ℚ F₂ := hF₂
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hζi
  obtain ⟨γ, hγF, hγ⟩ : ∃ γ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ F₂ ⊔ IntermediateField.adjoin ℚ {ζ}, γ z = z) ∧
      ¬ ∀ ν, FixMod X (p ^ ν) γ j w := by
    by_contra hc
    push_neg at hc
    exact h ⟨F₂ ⊔ IntermediateField.adjoin ℚ {ζ}, inferInstance, hc⟩
  have hγr : X.r (p ^ 2) γ = 1 := hF₂r γ fun z hz => hγF z (le_sup_left (a := F₂) hz)
  have hγζ : γ ζ = ζ := hγF ζ (le_sup_right (a := F₂)
    (IntermediateField.mem_adjoin_simple_self ℚ ζ))
  obtain ⟨R, hR⟩ := X.exists_padic p
  have hχ2 : PadicInt.toZModPow 2 (cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) = 1 := by
    rw [X.chi_eq p γ 2]
    haveI : NeZero (p ^ 2) := ⟨hp2⟩
    haveI : Fact (1 < p ^ 2) := ⟨one_lt_pow₀ hp.one_lt two_ne_zero⟩
    apply CRep_zmod_eq_of_pow hζ
    have hs := X.χ_spec (p ^ 2) hp2 γ
    rw [← hζdef] at hs
    rw [← hs, hγζ, ZMod.val_one, pow_one]
  have hRQ : ∀ a b, ‖((R γ).map PadicInt.Coe.ringHom - 1) a b‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
    intro a b
    have h0 : PadicInt.toZModPow 2 ((R γ - 1) a b) = 0 := by
      have := congrFun (congrFun (hR γ 2) a) b
      rw [hγr] at this
      simp only [Matrix.map_apply] at this
      rw [Matrix.sub_apply, map_sub, this]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have e : ((R γ).map PadicInt.Coe.ringHom - 1) a b = (((R γ - 1) a b : ℤ_[p]) : ℚ_[p]) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply]
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.one_apply_eq]
        rfl
      · simp only [Matrix.one_apply_ne hab, sub_zero]
        rfl
    rw [e]
    exact CRep_norm_le h0
  have hu : ‖((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) : ℚ_[p]) ^ j - 1‖
      ≤ ((p : ℝ) ^ 2)⁻¹ := by
    have h0 : PadicInt.toZModPow 2 ((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) ^ j - 1)
        = 0 := by
      rw [map_sub, map_pow, hχ2, one_pow, map_one, sub_self]
    have := CRep_norm_le h0
    simpa using this
  have hne := (fixMod_iff X (hR γ) j w).not.1 hγ
  set u : ℚ_[p] := ((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) : ℚ_[p]) ^ j with hudef
  set wQ : Ten ℚ_[p] J n := fun i => (w i : ℚ_[p]) with hwQ
  set D : ℝ := ‖ev wQ ((R γ).map PadicInt.Coe.ringHom) - u • wQ‖ with hDdef
  have hD : 0 < D := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hT := tendsto_pow_const_div_const_pow_of_one_lt C (r := (p : ℝ)) (by exact_mod_cast hp.one_lt)
  obtain ⟨ν₁, hν₁⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hT).2 D hD)
  refine ⟨ν₁, fun ν hν => ?_⟩
  have hsmall := hν₁ ν hν
  have hpν : (0 : ℝ) < (p : ℝ) ^ ν := pow_pos (by exact_mod_cast hp.pos) _
  set N := p ^ ν with hN
  set c := X.χ N γ with hc
  set S := X.r N γ⁻¹ with hS
  set T := X.r N γ with hT'
  set wb : Ten (ZMod N) J n := fun s => (w s : ZMod N) with hwb
  have hST : S * T = 1 := by rw [hS, hT', ← map_mul, inv_mul_cancel, map_one]
  have hTS : T * S = 1 := by rw [hS, hT', ← map_mul, mul_inv_cancel, map_one]
  have hcom : Commute S T := by
    show S * T = T * S
    rw [hST, hTS]
  let ψ' : ℕ → Ten (ZMod N) J n := fun k => (c ^ k) ^ j • ev wb (S ^ k)
  have hprop : ∀ k : ℕ, ev (ψ' k) (X.r N (γ ^ k)) = X.χ N (γ ^ k) ^ j • wb := by
    intro k
    simp only [ψ']
    rw [map_pow, map_pow, CRep_ev_smul, CRep_ev_ev, ← hcom.mul_pow, hST, one_pow, CRep_ev_one]
  have key : ∀ k m : ℕ, 0 < m → m < ν ^ C → ψ' (k + m) = ψ' k → False := by
    intro k m hm0 hmC hkm
    have h1 := congrArg (fun x => ev x (T ^ (k + m))) hkm
    simp only [ψ'] at h1
    rw [CRep_ev_smul, CRep_ev_smul, CRep_ev_ev, CRep_ev_ev, ← hcom.mul_pow, hST, one_pow,
      CRep_ev_one, pow_add T k m, ← mul_assoc, ← hcom.mul_pow, hST, one_pow, one_mul] at h1
    have hc' : X.χ N γ⁻¹ * c = 1 := by rw [hc, ← map_mul, inv_mul_cancel, map_one]
    have h2 : ev wb (T ^ m) = (c ^ j) ^ m • wb := by
      have hck : (X.χ N γ⁻¹ ^ k) ^ j * (c ^ k) ^ j = 1 := by
        rw [← mul_pow, ← mul_pow, hc', one_pow, one_pow]
      calc ev wb (T ^ m) = ((X.χ N γ⁻¹ ^ k) ^ j * (c ^ k) ^ j) • ev wb (T ^ m) := by
            rw [hck, one_smul]
        _ = (X.χ N γ⁻¹ ^ k) ^ j • ((c ^ k) ^ j • ev wb (T ^ m)) := by rw [smul_smul]
        _ = (X.χ N γ⁻¹ ^ k) ^ j • ((c ^ (k + m)) ^ j • wb) := by rw [h1]
        _ = (c ^ j) ^ m • wb := by
            rw [smul_smul, pow_add, mul_pow, ← mul_assoc, hck, one_mul, ← pow_mul, ← pow_mul,
              mul_comm j m]
    have hTm : T ^ m = ((R γ) ^ m).map (PadicInt.toZModPow ν) := by
      rw [hT', ← hR γ ν]
      exact (map_pow (PadicInt.toZModPow ν).mapMatrix (R γ) m).symm
    have hcz : c = PadicInt.toZModPow ν (cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) :=
      (X.chi_eq p γ ν).symm
    have hwz : wb = fun s => PadicInt.toZModPow ν (w s : ℤ_[p]) := by
      funext s
      simp [hwb]
    rw [hTm, hcz, hwz, CRep_ev_map] at h2
    have hE : ∀ I, PadicInt.toZModPow ν (ev (fun i => (w i : ℤ_[p])) (R γ ^ m) I -
        (((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) ^ j) ^ m •
          fun i => (w i : ℤ_[p])) I) = 0 := by
      intro I
      have := congrFun h2 I
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [map_sub, map_mul, map_pow, map_pow, this, sub_self]
    have hEQ : ev wQ (((R γ).map PadicInt.Coe.ringHom) ^ m) - u ^ m • wQ =
        fun I => PadicInt.Coe.ringHom (ev (fun i => (w i : ℤ_[p])) (R γ ^ m) I -
          (((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) ^ j) ^ m •
            fun i => (w i : ℤ_[p])) I) := by
      have hm : ((R γ).map PadicInt.Coe.ringHom) ^ m = ((R γ) ^ m).map PadicInt.Coe.ringHom :=
        (map_pow PadicInt.Coe.ringHom.mapMatrix (R γ) m).symm
      have hw' : wQ = fun i => PadicInt.Coe.ringHom ((w i : ℤ_[p])) := by
        funext i
        simp [hwQ]
      rw [hm, hw', CRep_ev_map]
      funext I
      rw [Pi.sub_apply, map_sub]
      congr 1
    have hup : ‖ev wQ (((R γ).map PadicInt.Coe.ringHom) ^ m) - u ^ m • wQ‖ ≤ ((p : ℝ) ^ ν)⁻¹ := by
      rw [hEQ]
      refine (pi_norm_le_iff_of_nonneg (inv_pos.2 hpν).le).2 fun I => ?_
      exact CRep_norm_le (hE I)
    rw [norm_ev_pow_sub p _ u hRQ hu wQ m] at hup
    have hlow := CRep_norm_nat_ge p m hm0
    have hmC' : (m : ℝ) < (ν : ℝ) ^ C := by exact_mod_cast hmC
    have h4 : 1 / (m : ℝ) * D ≤ ((p : ℝ) ^ ν)⁻¹ :=
      le_trans (mul_le_mul_of_nonneg_right hlow hD.le) hup
    have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [one_div_mul_eq_div, div_le_iff₀ hm0'] at h4
    have h5 : ((p : ℝ) ^ ν)⁻¹ * m < ((p : ℝ) ^ ν)⁻¹ * (ν : ℝ) ^ C :=
      mul_lt_mul_of_pos_left hmC' (inv_pos.2 hpν)
    rw [div_eq_mul_inv] at hsmall
    linarith
  refine ⟨fun i => γ ^ (i : ℕ), fun i => ψ' i, ?_, fun i => hprop i⟩
  intro a b hab
  have hab' : ψ' a = ψ' b := hab
  by_contra hne'
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
  · exact key a (b - a) (Nat.sub_pos_of_lt hlt) (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
      (by rw [Nat.add_sub_cancel' hlt.le]; exact hab'.symm)
  · exact key b (a - b) (Nat.sub_pos_of_lt hlt) (lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)
      (by rw [Nat.add_sub_cancel' hlt.le]; exact hab')

end MumfordTateTateForms
