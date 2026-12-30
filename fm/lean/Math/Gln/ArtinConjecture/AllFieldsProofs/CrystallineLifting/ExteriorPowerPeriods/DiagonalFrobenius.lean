import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExteriorPowerPeriods.ComparisonMap
noncomputable section
open scoped TensorProduct Matrix
open PadicHodge
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
attribute [-simp] Algebra.TensorProduct.algebraMap_apply
namespace ArtinAllFieldsProofs.CrystallinePeriodCharacters
variable {p : ℕ} [Fact p.Prime]

def HasCrystallineCharacterPeriod (H : Subgroup (Γ p)) (f : ℕ) (ψ : Γ p → Qp p) (c : Qp p) : Prop :=
  ∃ w : (EichlerShimuraIwahori.BQ p)ˣ, (∀ h ∈ H, aQ (ψ h) * TensorGaloisAction₂ h w.val = w.val) ∧ TensorFrobenius₂^[f] w.val = aQ c * w.val

theorem frobenius_iterate_mul (f : ℕ) (a b : EichlerShimuraIwahori.BQ p) : TensorFrobenius₂^[f] (a * b) = TensorFrobenius₂^[f] a * TensorFrobenius₂^[f] b := iterate_map_mul _ f a b

theorem frobenius_iterate_algebraMap₃ (f : ℕ) (a : Qp p) : TensorFrobenius₂^[f] (aQ a) = aQ a := Function.iterate_fixed (AlgHom.commutes _ a) f

theorem galois_algebraMap_period (g : Γ p) (a : Qp p) : TensorGaloisAction₂ g (aQ a) = aQ a := AlgHom.commutes _ a

theorem Sg_Ph_comm (g : Γ p) (x : EichlerShimuraIwahori.BQ p) (hc : ∀ y : Bcris p, σB g (φB y) = φB (σB g y)) :
    TensorGaloisAction₂ g (TensorFrobenius₂ x) = TensorFrobenius₂ (TensorGaloisAction₂ g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [TensorGaloisAction₂, TensorFrobenius₂, coeffTensorMap, hc]
  | add a b h h' => simp only [map_add, h, h']

theorem isUnit_aQ_of_ne_zero {a : Qp p} (ha : a ≠ 0) : IsUnit (aQ a) := (IsUnit.mk0 a ha).map _

theorem HasCrystallineCharacterPeriod.one (H : Subgroup (Γ p)) (f : ℕ) : HasCrystallineCharacterPeriod H f (fun _ => 1) 1 :=
  ⟨1, fun h _ => by simp, by rw [Units.val_one, map_one, one_mul]; exact iterate_map_one _ f⟩

theorem HasCrystallineCharacterPeriod.mul {H : Subgroup (Γ p)} {f : ℕ} {ψ ψ' : Γ p → Qp p} {c c' : Qp p} (a : HasCrystallineCharacterPeriod H f ψ c)
    (b : HasCrystallineCharacterPeriod H f ψ' c') : HasCrystallineCharacterPeriod H f (fun h => ψ h * ψ' h) (c * c') := by
  obtain ⟨w, w1, w2⟩ := a
  obtain ⟨v, v1, v2⟩ := b
  refine ⟨w * v, fun h hh => ?_, ?_⟩
  · simp only [Units.val_mul, map_mul]
    calc aQ (ψ h) * aQ (ψ' h) * (TensorGaloisAction₂ h w.val * TensorGaloisAction₂ h v.val)
        = (aQ (ψ h) * TensorGaloisAction₂ h w.val) * (aQ (ψ' h) * TensorGaloisAction₂ h v.val) := by ring
      _ = _ := by rw [w1 h hh, v1 h hh]
  · rw [Units.val_mul, frobenius_iterate_mul, w2, v2, map_mul]; ring

theorem HasCrystallineCharacterPeriod.inv {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → Qp p} {c : Qp p} (a : HasCrystallineCharacterPeriod H f ψ c) (h0 : ∀ h ∈ H, ψ h ≠ 0)
    (c0 : c ≠ 0) : HasCrystallineCharacterPeriod H f (fun h => (ψ h)⁻¹) c⁻¹ := by
  obtain ⟨w, w1, w2⟩ := a
  refine ⟨w⁻¹, fun h hh => ?_, ?_⟩
  · have e : (aQ (ψ h) * TensorGaloisAction₂ h w.val) * (aQ (ψ h)⁻¹ * TensorGaloisAction₂ h w⁻¹.val) = 1 := by
      rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ (h0 h hh), map_one, one_mul, ← map_mul, Units.mul_inv,
        map_one]
    rw [w1 h hh] at e
    exact (Units.inv_eq_of_mul_eq_one_right e).symm
  · have e : TensorFrobenius₂^[f] w.val * TensorFrobenius₂^[f] w⁻¹.val = 1 := by
      rw [← frobenius_iterate_mul, Units.mul_inv]; exact iterate_map_one _ f
    rw [w2] at e
    have e' : w.val * (aQ c * TensorFrobenius₂^[f] w⁻¹.val) = 1 := by rw [← e]; ring
    have h3 := Units.inv_eq_of_mul_eq_one_right e'
    conv_rhs => rw [h3, ← mul_assoc, ← map_mul, inv_mul_cancel₀ c0, map_one, one_mul]

theorem HasCrystallineCharacterPeriod.pow {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → Qp p} {c : Qp p} (a : HasCrystallineCharacterPeriod H f ψ c) (k : ℕ) :
    HasCrystallineCharacterPeriod H f (fun h => ψ h ^ k) (c ^ k) := by
  induction k with
  | zero => simpa using HasCrystallineCharacterPeriod.one H f
  | succ k ih => simpa only [pow_succ] using ih.mul a

theorem HasCrystallineCharacterPeriod.zpow {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → Qp p} {c : Qp p} (a : HasCrystallineCharacterPeriod H f ψ c) (h0 : ∀ h ∈ H, ψ h ≠ 0)
    (c0 : c ≠ 0) (k : ℤ) : HasCrystallineCharacterPeriod H f (fun h => ψ h ^ k) (c ^ k) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [zpow_natCast] using a.pow n
  · simpa only [zpow_neg, zpow_natCast, inv_pow] using (a.inv h0 c0).pow n

theorem HasCrystallineCharacterPeriod.prod {ι : Type} {H : Subgroup (Γ p)} {f : ℕ} (S : Finset ι) {ψ : ι → Γ p → Qp p} {c : ι → Qp p}
    (a : ∀ l ∈ S, HasCrystallineCharacterPeriod H f (ψ l) (c l)) : HasCrystallineCharacterPeriod H f (fun h => ∏ l ∈ S, ψ l h) (∏ l ∈ S, c l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasCrystallineCharacterPeriod.one H f
  | insert l S hl ih =>
    simp only [Finset.prod_insert hl]
    exact (a l (Finset.mem_insert_self _ _)).mul (ih fun j hj => a j (Finset.mem_insert_of_mem hj))

theorem HasCrystallineCharacterPeriod.mono {H H' : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → Qp p} {c : Qp p} (a : HasCrystallineCharacterPeriod H f ψ c) (h : H' ≤ H) (m : ℕ) :
    HasCrystallineCharacterPeriod H' (f * m) ψ (c ^ m) := by
  obtain ⟨w, w1, w2⟩ := a
  refine ⟨w, fun g hg => w1 g (h hg), ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, frobenius_iterate_mul, w2, frobenius_iterate_algebraMap₃, pow_succ, map_mul]
    ring

theorem HasCrystallineCharacterPeriod.congr {H : Subgroup (Γ p)} {f : ℕ} {ψ ψ' : Γ p → Qp p} {c c' : Qp p} (a : HasCrystallineCharacterPeriod H f ψ c)
    (e : ∀ h ∈ H, ψ' h = ψ h) (ec : c' = c) : HasCrystallineCharacterPeriod H f ψ' c' := by
  obtain ⟨w, w1, w2⟩ := a
  exact ⟨w, fun h hh => by rw [e h hh]; exact w1 h hh, by rw [ec]; exact w2⟩

theorem HasCrystallineCharacterPeriod.hasCrystallineCharacterPeriod_of_frobeniusMatrix {H : Subgroup (Γ p)} {f : ℕ} {ρ : LRep p 1} {c : Qp p}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar _ c)) : HasCrystallineCharacterPeriod H f (fun g => (ρ g).val 0 0) c := by
  obtain ⟨W, hW, hφ⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.det W, fun g hg => ?_, ?_⟩
  · have := congrFun (congrFun (hW g hg) 0) 0
    simp [act, Matrix.mul_apply] at this
    simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
    exact this
  · have := congrFun (congrFun hφ 0) 0
    simpa [Matrix.mul_apply, Matrix.det_fin_one, mul_comm] using this

theorem cmp_map {R S : Type} [CommRing R] [CommRing S] (F : R →+* S) {m : ℕ} (i : ℕ) (M : Matrix (Fin m) (Fin m) R) :
    PeriodModule.cmp i (M.map F) = (PeriodModule.cmp i M).map F := by
  funext s u
  simp only [PeriodModule.cmp, Matrix.map_apply]
  exact (F.map_det _).symm

section Main
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {n : ℕ}

structure Dat (K : PadicCoeffField p) (R : Γ p → Matrix (Fin n) (Fin n) (OE E)) (η : Γ p → (OE E)ˣ) (i f : ℕ) where
  f0 : 0 < f
  rd : EichlerShimuraIwahori.ResidueFieldDegreeDivides K.fixingSubgroup f
  P : GL (Fin n) (EichlerShimuraIwahori.BQ p)
  inv : ∀ h ∈ K.fixingSubgroup, ((R h).map fun a : OE E => aQ (a : Qp p)) * P.val.map (TensorGaloisAction₂ h) = P.val
  α : Fin n → Qp p
  frob : P.val.map TensorFrobenius₂^[f] = P.val * Matrix.diagonal (fun a => aQ (α a))
  β : Qp p
  β0 : β ≠ 0
  eta : HasCrystallineCharacterPeriod K.fixingSubgroup f (fun h => ((η h : OE E) : Qp p)) β
  sep : ∀ s t : PeriodModule.Sub n i, ∏ a ∈ s.1, α a = β → ∏ a ∈ t.1, α a = β → s = t

variable {R : Γ p → Matrix (Fin n) (Fin n) (OE E)} {η : Γ p → (OE E)ˣ} {i f : ℕ}

theorem frobenius_iterate_eq_prime_pow_mul (f g : ℕ) (v : EichlerShimuraIwahori.BQ p) (hv : TensorFrobenius₂ v = (p : EichlerShimuraIwahori.BQ p) ^ g * v) :
    TensorFrobenius₂^[f] v = (p : EichlerShimuraIwahori.BQ p) ^ (f * g) * v := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_natCast, hv, Nat.succ_mul, pow_add]
    ring

theorem Ph_iterate_jordanBlock (f g : ℕ) (v v' : EichlerShimuraIwahori.BQ p) (hv : TensorFrobenius₂ v = (p : EichlerShimuraIwahori.BQ p) ^ g * v)
    (hv' : TensorFrobenius₂ v' = (p : EichlerShimuraIwahori.BQ p) ^ g * (v' + v)) :
    TensorFrobenius₂^[f] v' = (p : EichlerShimuraIwahori.BQ p) ^ (f * g) * (v' + (f : EichlerShimuraIwahori.BQ p) * v) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_add, map_mul, map_pow, map_natCast, map_natCast, hv, hv',
      Nat.succ_mul, pow_add, Nat.cast_succ]
    ring

theorem coords (d : Dat K R η i f) (g : ℕ) (G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p)
    (ha : ∀ a, G (BreuilKisin.aB (OE E) a) = aQ (a : Qp p)) (hg : ∀ h z, G (BreuilKisin.gB (OE E) h z) = TensorGaloisAction₂ h (G z))
    (T : (EichlerShimuraIwahori.BQ p)ˣ) (hT : ∀ h ∈ K.fixingSubgroup, aQ (algebraMap ℤ_[p] (Qp p) (PadicHodge.chi h)) * TensorGaloisAction₂ h T.val = T.val)
    (w : (EichlerShimuraIwahori.BQ p)ˣ) (hw : ∀ h ∈ K.fixingSubgroup, aQ ((η h : OE E) : Qp p) * TensorGaloisAction₂ h w.val = w.val)
    (x : PeriodModule.Sub n i → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ h ∈ K.fixingSubgroup, ((PeriodModule.twistedExteriorPower₂ i R η h).map (BreuilKisin.aB (OE E))).mulVec (fun l => BreuilKisin.gB (OE E) h (x l)) =
      W.zB p (OE E) (PadicHodge.chi h) ^ g • x) :
    ∃ u : PeriodModule.Sub n i → EichlerShimuraIwahori.BQ p, (∀ h ∈ K.fixingSubgroup, ∀ s, TensorGaloisAction₂ h (u s) = u s) ∧
      (fun l => w.val * T.val ^ g * G (x l)) = PeriodModule.cmp i d.P.val *ᵥ u := by
  classical
  refine ⟨PeriodModule.cmp i d.P⁻¹.val *ᵥ fun l => w.val * T.val ^ g * G (x l), ?_, ?_⟩
  swap
  · rw [Matrix.mulVec_mulVec, ← PeriodModule.CauchyBinetCompoundMatrix.cmp_mul, Units.mul_inv, PeriodModule.CompoundMinorVanishing.cmp_one, Matrix.one_mulVec]
  intro h hh s
  set Pi := PeriodModule.cmp i d.P.val with hPi
  set Qi := PeriodModule.cmp i d.P⁻¹.val with hQi
  set C := PeriodModule.cmp i ((R h).map fun a : OE E => aQ (a : Qp p)) with hC
  set z : PeriodModule.Sub n i → EichlerShimuraIwahori.BQ p := fun l => w.val * T.val ^ g * G (x l) with hz
  have e1 : C * Pi.map (TensorGaloisAction₂ h) = Pi := by
    have hm : PeriodModule.cmp i (d.P.val.map (TensorGaloisAction₂ h)) = (PeriodModule.cmp i d.P.val).map (TensorGaloisAction₂ h) :=
      cmp_map (TensorGaloisAction₂ h : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p) i d.P.val
    rw [hC, hPi, ← hm, ← PeriodModule.CauchyBinetCompoundMatrix.cmp_mul]
    exact congrArg (PeriodModule.cmp i) (d.inv h hh)
  have e2 : Pi.map (TensorGaloisAction₂ h) * Qi.map (TensorGaloisAction₂ h) = 1 := by
    rw [← Matrix.map_mul, hPi, hQi, ← PeriodModule.CauchyBinetCompoundMatrix.cmp_mul, Units.mul_inv, PeriodModule.CompoundMinorVanishing.cmp_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have e3 : Qi * C = Qi.map (TensorGaloisAction₂ h) := by
    calc Qi * C = Qi * C * (Pi.map (TensorGaloisAction₂ h) * Qi.map (TensorGaloisAction₂ h)) := by rw [e2, Matrix.mul_one]
      _ = Qi * (C * Pi.map (TensorGaloisAction₂ h)) * Qi.map (TensorGaloisAction₂ h) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, hQi, hPi, ← PeriodModule.CauchyBinetCompoundMatrix.cmp_mul, Units.inv_mul, PeriodModule.CompoundMinorVanishing.cmp_one, Matrix.one_mul]
  have e4 : C *ᵥ (fun l => TensorGaloisAction₂ h (z l)) = z := by
    funext l
    have h1 := congrArg G (congrFun (hx h hh) l)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hg, Pi.smul_apply, smul_eq_mul, map_pow,
      comparisonMap_padicInt E ha, Matrix.map_apply, ha] at h1
    have hR : ∀ j, aQ ((PeriodModule.twistedExteriorPower₂ i R η h l j : OE E) : Qp p) = aQ (((η h)⁻¹ : (OE E)ˣ) : Qp p) * C l j := by
      intro j
      rw [hC, show (fun a : OE E => aQ (a : Qp p)) = ⇑((aQ).comp (OE E).val.toRingHom) from rfl, cmp_map,
        Matrix.map_apply, PeriodModule.twistedExteriorPower₂, Matrix.smul_apply, smul_eq_mul]
      simp
    rw [show (W.zB p (OE E) (PadicHodge.chi h) ^ g • x) l = W.zB p (OE E) (PadicHodge.chi h) ^ g * x l from rfl, map_mul, map_pow,
      comparisonMap_padicInt E ha] at h1
    simp only [hR] at h1
    have hu : aQ ((η h : OE E) : Qp p) * aQ (((η h)⁻¹ : (OE E)ˣ) : Qp p) = 1 := by
      rw [← map_mul, ← Subalgebra.coe_mul, Units.mul_inv]; simp
    calc (C *ᵥ fun l => TensorGaloisAction₂ h (z l)) l = TensorGaloisAction₂ h w.val * TensorGaloisAction₂ h T.val ^ g * ∑ j, C l j * TensorGaloisAction₂ h (G (x j)) := by
          simp only [Matrix.mulVec, dotProduct, hz, map_mul, map_pow, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = TensorGaloisAction₂ h w.val * TensorGaloisAction₂ h T.val ^ g * (aQ ((η h : OE E) : Qp p) *
            ∑ j, aQ (((η h)⁻¹ : (OE E)ˣ) : Qp p) * C l j * TensorGaloisAction₂ h (G (x j))) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc C l j * TensorGaloisAction₂ h (G (x j)) = 1 * (C l j * TensorGaloisAction₂ h (G (x j))) := (one_mul _).symm
            _ = _ := by rw [← hu]; ring
      _ = (aQ ((η h : OE E) : Qp p) * TensorGaloisAction₂ h w.val) *
            (aQ (algebraMap ℤ_[p] (Qp p) (PadicHodge.chi h)) * TensorGaloisAction₂ h T.val) ^ g * G (x l) := by
          rw [h1]; ring
      _ = _ := by rw [hw h hh, hT h hh]
  have := congrFun (EichlerShimuraIwahori.PeriodMatrixDeterminant.mv (TensorGaloisAction₂ h) Qi z) s
  refine this.trans ?_
  conv_rhs => rw [← e4, Matrix.mulVec_mulVec, e3]

theorem fix_coord (d : Dat K R η i f) {u : PeriodModule.Sub n i → EichlerShimuraIwahori.BQ p}
    (hu : ∀ h ∈ K.fixingSubgroup, ∀ s, TensorGaloisAction₂ h (u s) = u s) (s : PeriodModule.Sub n i) : TensorFrobenius₂^[f] (u s) = u s :=
  EichlerShimuraIwahori.CrystallineFrobeniusInjective.frobenius_iterate_of_galois_fixed_bcris d.rd fun h hh => hu h hh s

theorem frob_cmp (d : Dat K R η i f) {u : PeriodModule.Sub n i → EichlerShimuraIwahori.BQ p}
    (hu : ∀ h ∈ K.fixingSubgroup, ∀ s, TensorGaloisAction₂ h (u s) = u s) :
    (fun l => TensorFrobenius₂^[f] ((PeriodModule.cmp i d.P.val *ᵥ u) l)) =
      PeriodModule.cmp i d.P.val *ᵥ fun s => aQ (∏ a ∈ s.1, d.α a) * u s := by
  classical
  have e := EichlerShimuraIwahori.PeriodMatrixDeterminant.mv (TensorFrobenius₂ (p := p) ^ f) (PeriodModule.cmp i d.P.val) u
  simp only [AlgHom.coe_pow] at e
  rw [e]
  have e1 : (PeriodModule.cmp i d.P.val).map TensorFrobenius₂^[f] =
      PeriodModule.cmp i d.P.val * Matrix.diagonal (fun s : PeriodModule.Sub n i => aQ (∏ a ∈ s.1, d.α a)) := by
    have h1 : PeriodModule.cmp i (d.P.val.map TensorFrobenius₂^[f]) = (PeriodModule.cmp i d.P.val).map TensorFrobenius₂^[f] := by
      have := cmp_map ((TensorFrobenius₂ (p := p) ^ f : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p) i d.P.val
      simpa only [RingHom.coe_coe, AlgHom.coe_pow] using this
    rw [← h1, d.frob, PeriodModule.CauchyBinetCompoundMatrix.cmp_mul, PeriodModule.CompoundMinorVanishing.cmp_diag]
    simp only [map_prod]
  rw [show (fun l => TensorFrobenius₂^[f] (u l)) = u from funext (fix_coord d hu), e1, ← Matrix.mulVec_mulVec]
  congr 1
  funext s
  exact Matrix.mulVec_diagonal _ _ s

theorem cmp_inj (d : Dat K R η i f) {a b : PeriodModule.Sub n i → EichlerShimuraIwahori.BQ p}
    (h : PeriodModule.cmp i d.P.val *ᵥ a = PeriodModule.cmp i d.P.val *ᵥ b) : a = b := by
  have := congrArg (PeriodModule.cmp i d.P⁻¹.val *ᵥ ·) h
  simpa only [Matrix.mulVec_mulVec, ← PeriodModule.CauchyBinetCompoundMatrix.cmp_mul, Units.inv_mul, PeriodModule.CompoundMinorVanishing.cmp_one, Matrix.one_mulVec] using this

theorem supp (d : Dat K R η i f) {u : PeriodModule.Sub n i → EichlerShimuraIwahori.BQ p}
    (h : ∀ s : PeriodModule.Sub n i, aQ (∏ a ∈ s.1, d.α a) * u s = aQ d.β * u s) {s : PeriodModule.Sub n i} (hs : u s ≠ 0) :
    ∏ a ∈ s.1, d.α a = d.β := by
  by_contra ne
  refine hs ((isUnit_aQ_of_ne_zero (sub_ne_zero.2 ne)).mul_right_eq_zero.1 ?_)
  rw [map_sub, sub_mul, h s, sub_self]

theorem cyclotomic_period_inv_spec (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p}
    (ha : ∀ a, G (BreuilKisin.aB (OE E) a) = aQ (a : Qp p)) (ht : IsUnit (G (tB p (OE E))))
    (hg : ∀ h z, G (BreuilKisin.gB (OE E) h z) = TensorGaloisAction₂ h (G z)) (hf : ∀ z, G (BreuilKisin.fB (OE E) z) = TensorFrobenius₂ (G z)) (f : ℕ) :
    (∀ h, aQ (algebraMap ℤ_[p] (Qp p) (PadicHodge.chi h)) * TensorGaloisAction₂ h ht.unit⁻¹.val = ht.unit⁻¹.val) ∧
    TensorFrobenius₂^[f] ht.unit⁻¹.val * (p : EichlerShimuraIwahori.BQ p) ^ f = ht.unit⁻¹.val := by
  refine ⟨fun h => ?_, ?_⟩
  · have e : G (tB p (OE E)) * (aQ (algebraMap ℤ_[p] (Qp p) (PadicHodge.chi h)) * TensorGaloisAction₂ h ht.unit⁻¹.val) = 1 := by
      have h1 : TensorGaloisAction₂ h (G (tB p (OE E))) = aQ (algebraMap ℤ_[p] (Qp p) (PadicHodge.chi h)) * G (tB p (OE E)) := by
        rw [← hg, show BreuilKisin.gB (OE E) h (tB p (OE E)) = W.zB p (OE E) (PadicHodge.chi h) * tB p (OE E) from W.σ_t h,
          map_mul, comparisonMap_padicInt E ha]
      rw [← mul_assoc, mul_comm (G _), ← h1, ← map_mul, IsUnit.mul_val_inv ht, map_one]
    exact (Units.inv_eq_of_mul_eq_one_right (u := ht.unit) e).symm
  · have e : TensorFrobenius₂^[f] (G (tB p (OE E))) = (p : EichlerShimuraIwahori.BQ p) ^ f * G (tB p (OE E)) := by
      have h1 : ∀ k, TensorFrobenius₂^[k] (G (tB p (OE E))) = G ((BreuilKisin.fB (OE E))^[k] (tB p (OE E))) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hf]
      rw [h1, PeriodModule.RankOnePeriodData.fB_iterate_tB, map_mul, map_pow, map_natCast]
    have e2 : G (tB p (OE E)) * (TensorFrobenius₂^[f] ht.unit⁻¹.val * (p : EichlerShimuraIwahori.BQ p) ^ f) = 1 := by
      calc _ = TensorFrobenius₂^[f] (G (tB p (OE E))) * TensorFrobenius₂^[f] ht.unit⁻¹.val := by rw [e]; ring
        _ = _ := by rw [← frobenius_iterate_mul, IsUnit.mul_val_inv ht]; exact iterate_map_one _ f
    exact (Units.inv_eq_of_mul_eq_one_right (u := ht.unit) e2).symm

theorem setup (d : Dat K R η i f) : ∃ (G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p) (T w : (EichlerShimuraIwahori.BQ p)ˣ),
    (∀ a, G (BreuilKisin.aB (OE E) a) = aQ (a : Qp p)) ∧ (∀ h z, G (BreuilKisin.gB (OE E) h z) = TensorGaloisAction₂ h (G z)) ∧
    (∀ z, G (BreuilKisin.fB (OE E) z) = TensorFrobenius₂ (G z)) ∧ Function.Injective G ∧
    (∀ s ∈ E.fixingSubgroup, ∀ z, CoefficientGaloisAction₂ s (G z) = G z) ∧
    (∀ h ∈ K.fixingSubgroup, aQ (algebraMap ℤ_[p] (Qp p) (PadicHodge.chi h)) * TensorGaloisAction₂ h T.val = T.val) ∧
    TensorFrobenius₂^[f] T.val * (p : EichlerShimuraIwahori.BQ p) ^ f = T.val ∧
    (∀ h ∈ K.fixingSubgroup, aQ ((η h : OE E) : Qp p) * TensorGaloisAction₂ h w.val = w.val) ∧
    TensorFrobenius₂^[f] w.val = aQ d.β * w.val := by
  obtain ⟨G, ha, ht, hg, hf, hi, hd⟩ := exists_injective_equivariant_comparisonMap E
  obtain ⟨w, w1, w2⟩ := d.eta
  exact ⟨G, ht.unit⁻¹, w, ha, hg, hf, hi, hd, fun h _ => (cyclotomic_period_inv_spec E ha ht hg hf f).1 h, (cyclotomic_period_inv_spec E ha ht hg hf f).2, w1, w2⟩

theorem not_jordan_wedge (d : Dat K R η i f) (g : ℕ) : ¬ PeriodModule.IsFrobeniusJordanBlock K.fixingSubgroup (PeriodModule.twistedExteriorPower₂ i R η) g := by
  rintro ⟨x, y, x0, fx, fy, ix, iy⟩
  obtain ⟨G, T, w, ha, hg, hf, hi, -, hT, hT', hw, hw'⟩ := setup d
  obtain ⟨u, hu, eu⟩ := coords d g G ha hg T hT w hw x ix
  obtain ⟨u', hu', eu'⟩ := coords d g G ha hg T hT w hw y iy
  have gx : ∀ l, TensorFrobenius₂ (G (x l)) = (p : EichlerShimuraIwahori.BQ p) ^ g * G (x l) := fun l => by
    rw [← hf, fx l, map_mul, map_pow, map_natCast]
  have gy : ∀ l, TensorFrobenius₂ (G (y l)) = (p : EichlerShimuraIwahori.BQ p) ^ g * (G (y l) + G (x l)) := fun l => by
    rw [← hf, fy l, map_mul, map_pow, map_natCast, map_add]
  have hT'' : (TensorFrobenius₂^[f] T.val) ^ g * (p : EichlerShimuraIwahori.BQ p) ^ (f * g) = T.val ^ g := by rw [pow_mul, ← mul_pow, hT']
  have key : (fun s : PeriodModule.Sub n i => aQ (∏ a ∈ s.1, d.α a) * u s) = fun s => aQ d.β * u s := cmp_inj d (by
    rw [← frob_cmp d hu, ← eu, show (fun s => aQ d.β * u s) = aQ d.β • u from rfl, Matrix.mulVec_smul, ← eu]
    funext l
    simp only [Pi.smul_apply, smul_eq_mul, frobenius_iterate_mul, iterate_map_pow, hw', frobenius_iterate_eq_prime_pow_mul f g _ (gx l)]
    rw [← hT'']; ring)
  have key' : (fun s : PeriodModule.Sub n i => aQ (∏ a ∈ s.1, d.α a) * u' s) =
      fun s => aQ d.β * (u' s + (f : EichlerShimuraIwahori.BQ p) * u s) := cmp_inj d (by
    rw [← frob_cmp d hu', ← eu', show (fun s => aQ d.β * (u' s + (f : EichlerShimuraIwahori.BQ p) * u s)) =
      aQ d.β • (u' + (f : EichlerShimuraIwahori.BQ p) • u) from rfl, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, ← eu, ← eu']
    funext l
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, frobenius_iterate_mul, iterate_map_pow, hw', Ph_iterate_jordanBlock f g _ _ (gx l) (gy l)]
    rw [← hT'']; ring)
  have hfu : IsUnit (f : EichlerShimuraIwahori.BQ p) := by
    have := isUnit_aQ_of_ne_zero (p := p) (a := (f : Qp p)) (Nat.cast_ne_zero.2 d.f0.ne')
    rwa [map_natCast] at this
  have u0 : u = 0 := funext fun s => by
    by_contra ne
    have hs := supp d (congrFun key) ne
    have h1 := congrFun key' s
    simp only [hs] at h1
    have h2 : aQ d.β * (f : EichlerShimuraIwahori.BQ p) * u s = 0 := by linear_combination -h1
    exact ne (((isUnit_aQ_of_ne_zero d.β0).mul hfu).mul_right_eq_zero.1 h2)
  refine x0 (funext fun l => hi ?_)
  have := congrFun eu l
  rw [u0, Matrix.mulVec_zero, Pi.zero_apply] at this
  rw [Pi.zero_apply, map_zero]
  exact ((w * T ^ g).isUnit.mul_right_eq_zero.1 (by simpa using this))

theorem back (d : Dat K R η i f) (g : ℕ) (T w : (EichlerShimuraIwahori.BQ p)ˣ) (G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p) (s₀ : PeriodModule.Sub n i) :
    ∃ e : EichlerShimuraIwahori.BQ p, ∀ (x : PeriodModule.Sub n i → BmaxPlusWithCoefficients p (OE E)) (u : PeriodModule.Sub n i → EichlerShimuraIwahori.BQ p),
      (∀ l, TensorFrobenius₂ (G (x l)) = (p : EichlerShimuraIwahori.BQ p) ^ g * G (x l)) →
      (fun l => w.val * T.val ^ g * G (x l)) = PeriodModule.cmp i d.P.val *ᵥ u → (∀ s, s ≠ s₀ → u s = 0) →
      u s₀ = e * TensorFrobenius₂ (u s₀) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : (EichlerShimuraIwahori.BQ p)ˣ, m.val * (w.val * T.val ^ g) = TensorFrobenius₂ (w.val * T.val ^ g) * (p : EichlerShimuraIwahori.BQ p) ^ g := by
    have hp : IsUnit (p : EichlerShimuraIwahori.BQ p) := by
      have := isUnit_aQ_of_ne_zero (p := p) (a := (p : Qp p)) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      rwa [map_natCast] at this
    obtain ⟨a, ha⟩ := ((w * T ^ g).isUnit.map (TensorFrobenius₂ (p := p))).mul (hp.pow g)
    refine ⟨a * (w * T ^ g)⁻¹, ?_⟩
    have e : (w * T ^ g).val = w.val * T.val ^ g := by simp
    rw [← e, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, ha]
  refine ⟨m⁻¹.val * ∑ l, PeriodModule.cmp i d.P⁻¹.val s₀ l * TensorFrobenius₂ (PeriodModule.cmp i d.P.val l s₀), fun x u hx eu hu => ?_⟩
  have col : ∀ l, w.val * T.val ^ g * G (x l) = PeriodModule.cmp i d.P.val l s₀ * u s₀ := fun l => by
    rw [congrFun eu l]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single s₀ (fun s _ hs => by rw [hu s hs, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  have hu0 : u s₀ = ∑ l, PeriodModule.cmp i d.P⁻¹.val s₀ l * (w.val * T.val ^ g * G (x l)) := by
    have := congrFun (congrArg (PeriodModule.cmp i d.P⁻¹.val *ᵥ ·) eu) s₀
    simp only [Matrix.mulVec_mulVec, ← PeriodModule.CauchyBinetCompoundMatrix.cmp_mul, Units.inv_mul, PeriodModule.CompoundMinorVanishing.cmp_one, Matrix.one_mulVec] at this
    rw [← this]; rfl
  rw [mul_assoc, Finset.sum_mul]
  have h2 : m.val * u s₀ = ∑ l, PeriodModule.cmp i d.P⁻¹.val s₀ l * TensorFrobenius₂ (PeriodModule.cmp i d.P.val l s₀) * TensorFrobenius₂ (u s₀) := by
    rw [hu0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hu0, mul_assoc (PeriodModule.cmp i d.P⁻¹.val s₀ l), ← map_mul, ← col l, map_mul, hx l,
      show TensorFrobenius₂ (w.val * T.val ^ g) * ((p : EichlerShimuraIwahori.BQ p) ^ g * G (x l)) =
        (TensorFrobenius₂ (w.val * T.val ^ g) * (p : EichlerShimuraIwahori.BQ p) ^ g) * G (x l) from (mul_assoc _ _ _).symm, ← hm]
    ring
  rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]

theorem line (d : Dat K R η i f) (g : ℕ)
    (x x' : PeriodModule.Sub n i → BmaxPlusWithCoefficients p (OE E))
    (fx : ∀ l, BreuilKisin.fB (OE E) (x l) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x l)
    (ix : ∀ h ∈ K.fixingSubgroup, ((PeriodModule.twistedExteriorPower₂ i R η h).map (BreuilKisin.aB (OE E))).mulVec (fun l => BreuilKisin.gB (OE E) h (x l)) =
      W.zB p (OE E) (PadicHodge.chi h) ^ g • x)
    (fx' : ∀ l, BreuilKisin.fB (OE E) (x' l) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x' l)
    (ix' : ∀ h ∈ K.fixingSubgroup, ((PeriodModule.twistedExteriorPower₂ i R η h).map (BreuilKisin.aB (OE E))).mulVec (fun l => BreuilKisin.gB (OE E) h (x' l)) =
      W.zB p (OE E) (PadicHodge.chi h) ^ g • x') :
    ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l := by
  classical
  by_cases x0 : x = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, funext fun l => by simp [x0]⟩
  obtain ⟨G, T, w, ha, hg, hf, hi, hd, hT, hT', hw, hw'⟩ := setup d
  obtain ⟨u, hu, eu⟩ := coords d g G ha hg T hT w hw x ix
  obtain ⟨u', hu', eu'⟩ := coords d g G ha hg T hT w hw x' ix'
  have gx : ∀ l, TensorFrobenius₂ (G (x l)) = (p : EichlerShimuraIwahori.BQ p) ^ g * G (x l) := fun l => by
    rw [← hf, fx l, map_mul, map_pow, map_natCast]
  have gx' : ∀ l, TensorFrobenius₂ (G (x' l)) = (p : EichlerShimuraIwahori.BQ p) ^ g * G (x' l) := fun l => by
    rw [← hf, fx' l, map_mul, map_pow, map_natCast]
  have hT'' : (TensorFrobenius₂^[f] T.val) ^ g * (p : EichlerShimuraIwahori.BQ p) ^ (f * g) = T.val ^ g := by rw [pow_mul, ← mul_pow, hT']
  have key : ∀ (x : PeriodModule.Sub n i → BmaxPlusWithCoefficients p (OE E)) (u : PeriodModule.Sub n i → EichlerShimuraIwahori.BQ p),
      (∀ h ∈ K.fixingSubgroup, ∀ s, TensorGaloisAction₂ h (u s) = u s) → (∀ l, TensorFrobenius₂ (G (x l)) = (p : EichlerShimuraIwahori.BQ p) ^ g * G (x l)) →
      (fun l => w.val * T.val ^ g * G (x l)) = PeriodModule.cmp i d.P.val *ᵥ u →
      ∀ s, u s ≠ 0 → ∏ a ∈ s.1, d.α a = d.β := by
    intro x u hu gx eu s hs
    refine supp d (congrFun (cmp_inj d ?_)) hs
    rw [← frob_cmp d hu, ← eu, show (fun s => aQ d.β * u s) = aQ d.β • u from rfl, Matrix.mulVec_smul, ← eu]
    funext l
    simp only [Pi.smul_apply, smul_eq_mul, frobenius_iterate_mul, iterate_map_pow, hw', frobenius_iterate_eq_prime_pow_mul f g _ (gx l)]
    rw [← hT'']; ring
  have wT : IsUnit (w.val * T.val ^ g) := w.isUnit.mul (T.isUnit.pow g)
  obtain ⟨s₀, hs₀⟩ : ∃ s, u s ≠ 0 := by
    by_contra h
    push_neg at h
    refine x0 (funext fun l => hi ?_)
    have := congrFun eu l
    rw [show u = 0 from funext h, Matrix.mulVec_zero, Pi.zero_apply] at this
    rw [Pi.zero_apply, map_zero]
    exact wT.mul_right_eq_zero.1 this
  have hβ := key x u hu gx eu s₀ hs₀
  have h0 : ∀ s, s ≠ s₀ → u s = 0 := fun s hs => by
    by_contra ne; exact hs (d.sep _ _ (key x u hu gx eu s ne) hβ)
  have h0' : ∀ s, s ≠ s₀ → u' s = 0 := fun s hs => by
    by_contra ne; exact hs (d.sep _ _ (key x' u' hu' gx' eu' s ne) hβ)
  obtain ⟨e, he⟩ := back d g T w G s₀
  have e1 := he x u gx eu h0
  have e2 := he x' u' gx' eu' h0'
  have hN : ∃ k : Qp p, ∏ j ∈ Finset.range f, TensorFrobenius₂^[j] (u s₀) = aQ k := by
    refine fix_const (K := K) (fun h hh => ?_) ?_
    · rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      clear hj
      induction j with
      | zero => exact hu h hh s₀
      | succ j ih => rw [Function.iterate_succ_apply', Sg_Ph_comm h _ (PadicHodge.W.galois_frobenius_comm_bcris h), ih]
    · rw [map_prod]
      have r : ∀ j, TensorFrobenius₂ (TensorFrobenius₂^[j] (u s₀)) = TensorFrobenius₂^[j + 1] (u s₀) := fun j => (Function.iterate_succ_apply' _ j _).symm
      simp only [r]
      obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.f0.ne'
      rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun j => TensorFrobenius₂^[j] (u s₀)), fix_coord d hu s₀]
      rfl
  obtain ⟨N, hN⟩ := hN
  have hpow : ∀ j, ∃ c, u s₀ = c * TensorFrobenius₂^[j] (u s₀) := by
    intro j
    induction j with
    | zero => exact ⟨1, (one_mul _).symm⟩
    | succ j ih =>
      obtain ⟨c, hc'⟩ := ih
      refine ⟨c * TensorFrobenius₂^[j] e, ?_⟩
      have h1 : TensorFrobenius₂^[j] (u s₀) = TensorFrobenius₂^[j] e * TensorFrobenius₂^[j + 1] (u s₀) := by
        conv_lhs => rw [e1, frobenius_iterate_mul, ← Function.iterate_succ_apply]
      rw [mul_assoc, ← h1]; exact hc'
  choose c hc' using hpow
  have hN0 : N ≠ 0 := by
    intro h
    have h1 : u s₀ ^ f = 0 := by
      calc u s₀ ^ f = ∏ j ∈ Finset.range f, (c j * TensorFrobenius₂^[j] (u s₀)) := by
            rw [Finset.prod_congr rfl (fun j _ => (hc' j).symm), Finset.prod_const, Finset.card_range]
        _ = _ := by rw [Finset.prod_mul_distrib, hN, h, map_zero, mul_zero]
    refine x0 (funext fun l => PeriodModule.ExactPeriodOrder.red_B (n := f) (hi ?_))
    rw [map_zero, map_pow]
    have e3 : w.val * T.val ^ g * G (x l) = PeriodModule.cmp i d.P.val l s₀ * u s₀ := by
      rw [congrFun eu l]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single s₀ (fun s _ hs => by rw [h0 s hs, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    have e4 : (w.val * T.val ^ g) ^ f * G (x l) ^ f = 0 := by rw [← mul_pow, e3, mul_pow, h1, mul_zero]
    exact (wT.pow f).mul_right_eq_zero.1 e4
  have uu : IsUnit (u s₀) := by
    have h1 : IsUnit (∏ j ∈ Finset.range f, TensorFrobenius₂^[j] (u s₀)) := by rw [hN]; exact isUnit_aQ_of_ne_zero hN0
    exact (IsUnit.prod_iff.1 h1) 0 (Finset.mem_range.2 d.f0)
  obtain ⟨r, hr⟩ : ∃ r, u' s₀ = r * u s₀ := ⟨u' s₀ * uu.unit⁻¹.val, by rw [mul_assoc, IsUnit.val_inv_mul, mul_one]⟩
  obtain ⟨k, hk⟩ : ∃ k : Qp p, r = aQ k := by
    refine fix_const (K := K) (fun h hh => uu.mul_right_cancel ?_) (uu.mul_right_cancel ?_)
    · rw [← hr]
      conv_rhs => rw [← hu' h hh s₀, hr, map_mul, hu h hh s₀]
    · have h1 : e * (TensorFrobenius₂ r * TensorFrobenius₂ (u s₀)) = r * u s₀ := by rw [← map_mul, ← hr]; exact e2.symm
      rw [← h1]
      conv_lhs => rw [e1]
      ring
  have ek : ∀ l, G (x' l) = aQ k * G (x l) := fun l => wT.mul_left_cancel (by
    have := congrFun eu' l
    rw [this, show u' = aQ k • u from funext fun s => by
      by_cases hs : s = s₀
      · subst hs; rw [Pi.smul_apply, smul_eq_mul, hr, hk]
      · rw [Pi.smul_apply, h0 s hs, h0' s hs, smul_zero], Matrix.mulVec_smul, ← eu, Pi.smul_apply, smul_eq_mul]
    ring)
  have kE : k ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    rintro ⟨s, hs⟩
    change s k = k
    by_contra ne
    refine x0 (funext fun l => hi ?_)
    have h1 : CoefficientGaloisAction₂ s (G (x' l)) = G (x' l) := hd s hs _
    rw [ek l, map_mul, Dq_aQ_eq_aQ_apply, hd s hs] at h1
    rw [Pi.zero_apply, map_zero]
    exact (isUnit_aQ_of_ne_zero (sub_ne_zero.2 ne)).mul_right_eq_zero.1 (by rw [map_sub, sub_mul, h1, sub_self])
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖(p : Qp p) ^ m * k‖ ≤ 1 := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖k‖ + 1) by positivity) (DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p))
    refine ⟨m, ?_⟩
    rw [norm_mul, norm_pow]
    rw [lt_div_iff₀ (by positivity)] at hm
    nlinarith [norm_nonneg k, pow_nonneg (norm_nonneg (p : Qp p)) m]
  refine ⟨⟨(p : Qp p) ^ m * k, mul_mem (pow_mem (natCast_mem E p) m) kE, hm⟩, (p : OE E) ^ m, Or.inr ?_, ?_⟩
  · intro h
    have := congrArg (fun a : OE E => (a : Qp p)) h
    simp at this
    exact absurd this.1 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  · funext l
    refine hi ?_
    rw [map_mul, map_mul, ha, ha, ek l, ← mul_assoc, ← map_mul]
    simp

end Main
end ArtinAllFieldsProofs.CrystallinePeriodCharacters
