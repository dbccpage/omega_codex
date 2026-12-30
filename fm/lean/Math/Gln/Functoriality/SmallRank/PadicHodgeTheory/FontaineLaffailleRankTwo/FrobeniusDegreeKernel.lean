import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DeformedFamily
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Realisation
section
open Polynomial PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
variable {p : ℕ} [Fact p.Prime]
theorem ex_root {n : ℕ} (n0 : 0 < n) : ∃ (N : ℕ) (z : Fl p), N + 1 = p ^ n ∧ 0 < N ∧ IsPrimitiveRoot z N ∧ IsFrobeniusPeriodic z := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨N, hN⟩ : ∃ N, p ^ n = N + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos _)).symm⟩
  have h0 : 0 < N := by have := Nat.one_lt_pow n0.ne' hp.one_lt; omega
  have : NeZero (N : Fl p) := ⟨fun e => by
    have := congrArg (Nat.cast (R := Fl p)) hN
    simp [e, n0.ne'] at this⟩
  obtain ⟨ζ, hζ⟩ := fl1.root (cyclotomic N (Fl p)) (cyclotomic.monic _ _)
    (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 h0)
  rw [isRoot_cyclotomic_iff] at hζ
  exact ⟨N, ζ, hN.symm, h0, hζ, ⟨n, n0, by rw [hN, pow_succ, hζ.pow_eq_one, one_mul]⟩⟩
theorem frob_iter {Fr : Γ p} {z : Fl p} (h : σF Fr z = z ^ p) (e : ℕ) : σF (Fr ^ e) z = z ^ p ^ e := by
  induction e with
  | zero => simp [σF_one]
  | succ e ih => rw [pow_succ, σF_mul, h, map_pow, ih, ← pow_mul, pow_succ]
theorem deg_ex {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (hI : ∀ g, Deg g 0 0 → g ∈ H) :
    ∃ (f : ℕ) (_ : NeZero f) (d : Γ p → ZMod f) (z : Fl p), (∀ a b, d (a * b) = d a + d b) ∧
      Function.Surjective d ∧ (∀ g, g ∈ H ↔ d g = 0) ∧ IsPrimitiveRoot z (p ^ f - 1) ∧ IsFrobeniusPeriodic z ∧
      ∀ g, σF g z = z ^ p ^ (d g).val := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨Q, ζ, Q0, ⟨n, n0, hn⟩, hζ, hZ⟩ := ex_zeta ho (fun g hg => hI g hg)
  obtain ⟨N, y, hN, N0, hy, hb⟩ := ex_root (p := p) n0
  have ζN : ζ ^ N = 1 := mul_right_cancel₀ (hζ.ne_zero Q0.ne') (by rw [← pow_succ, hN, hn, one_mul])
  obtain ⟨j, -, hj⟩ := (have : NeZero N := ⟨N0.ne'⟩; hy.eq_pow_of_pow_eq_one ζN)
  have S : ∀ g, σF g y = y → g ∈ H := fun g h => hZ g (by rw [← hj, map_pow, h])
  obtain ⟨ω, F, G, pω, hFG, hF, hg, hc, hr⟩ := core N0 hy hb
  obtain ⟨Fr, hFr⟩ := hc (ω ^ p) (hr p (by
    have : tm (y ^ p) = φA (tm y) := (frobenius_teichmuller_ainf₂ y).symm
    rw [this, aeval_algHom_apply, hF, map_zero]))
  have hFr' : σF Fr y = y ^ p := (hg Fr p).2 hFr
  have it := frob_iter hFr'
  have yp : y ^ p ^ n = y := by rw [← hN, pow_succ, hy.pow_eq_one, one_mul]
  have ex : ∃ e, 0 < e ∧ Fr ^ e ∈ H := ⟨n, n0, S _ (by rw [it, yp])⟩
  obtain ⟨f, hf⟩ : ∃ f, f = Nat.find ex := ⟨_, rfl⟩
  have f0 : 0 < f := hf ▸ (Nat.find_spec ex).1
  have fH : Fr ^ f ∈ H := hf ▸ (Nat.find_spec ex).2
  have : NeZero f := ⟨f0.ne'⟩
  have dv : ∀ e, Fr ^ e ∈ H ↔ f ∣ e := fun e => ⟨fun h => by
    have e1 : Fr ^ (e % f) ∈ H := by
      have : Fr ^ e = (Fr ^ f) ^ (e / f) * Fr ^ (e % f) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [this] at h
      exact (Subgroup.mul_mem_cancel_left _ (H.pow_mem fH _)).1 h
    by_contra hd
    have r0 : 0 < e % f := Nat.pos_of_ne_zero fun e0 => hd (Nat.dvd_of_mod_eq_zero e0)
    exact Nat.find_min ex (hf ▸ Nat.mod_lt e f0) ⟨r0, e1⟩, fun ⟨k, hk⟩ => by
      rw [hk, pow_mul]; exact H.pow_mem fH k⟩
  have E' : ∀ x y' : ℕ, x ≤ y' → y ^ p ^ x = y ^ p ^ y' → (x : ZMod f) = y' := fun x y' h e => by
    have : σF (Fr ^ (y' - x)) y = y := σF_injective (Fr ^ x) (by
      rw [← σF_mul, ← pow_add, Nat.add_sub_cancel' h, it, it, e])
    obtain ⟨k, hk⟩ := (dv _).1 (S _ this)
    rw [show y' = x + f * k by omega]
    simp
  have E : ∀ x y' : ℕ, y ^ p ^ x = y ^ p ^ y' → (x : ZMod f) = y' := fun x y' e => by
    rcases le_total x y' with h | h
    · exact E' x y' h e
    · exact (E' y' x h e.symm).symm
  choose e he using fun g : Γ p => frob_pow n0 yp g
  have sameH : ∀ g, g ∈ H ↔ Fr ^ e g ∈ H := fun g => by
    have : (Fr ^ e g)⁻¹ * g ∈ H := S _ (σF_injective (Fr ^ e g) (by
      rw [← σF_mul, mul_inv_cancel_left, he, it]))
    constructor
    · exact fun h => by simpa using H.mul_mem h (H.inv_mem this)
    · exact fun h => by simpa using H.mul_mem h this
  have fn : f ∣ n := (dv n).1 (S _ (by rw [it, yp]))
  have q1 : 0 < p ^ f - 1 := by have := Nat.one_lt_pow f0.ne' hp.one_lt; omega
  obtain ⟨m, hm⟩ : p ^ f - 1 ∣ N := by
    obtain ⟨k, rfl⟩ := fn
    have h1 : p ^ f - 1 + 1 = p ^ f := by omega
    have h2 : 1 ≡ (p ^ f) ^ k [MOD p ^ f - 1] := by
      have := ((show p ^ f - 1 + 1 ≡ 1 [MOD p ^ f - 1] by simp [Nat.ModEq]).pow k).symm
      rwa [h1, one_pow] at this
    have d := (Nat.modEq_iff_dvd' (Nat.pow_pos (Nat.pow_pos hp.pos))).1 h2
    rwa [← pow_mul, show p ^ (f * k) - 1 = N by omega] at d
  have pz : IsPrimitiveRoot (y ^ m) (p ^ f - 1) := hy.pow N0 (by rw [hm, mul_comm])
  have zq : (y ^ m) ^ p ^ f = y ^ m := by
    have : p ^ f = p ^ f - 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ, pz.pow_eq_one, one_mul]
  refine ⟨f, ‹_›, fun g => (e g : ZMod f), y ^ m, fun a b => ?_, fun a => ?_, fun g => ?_, pz, ?_, fun g => ?_⟩
  · rw [← Nat.cast_add]
    exact E _ _ (by rw [← he, σF_mul, he, map_pow, he, ← pow_mul, ← pow_add])
  · refine ⟨Fr ^ a.val, ?_⟩
    have := E (e (Fr ^ a.val)) a.val (by rw [← he, it])
    simpa using this
  · rw [sameH, dv, ZMod.natCast_eq_zero_iff]
  · exact ⟨f, f0, zq⟩
  · rw [map_pow, he, ← pow_mul, mul_comm, pow_mul]
    exact pow_pow_eq_of_natCast_eq zq (by simp)
theorem exists_frobeniusDegree_ker_eq {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (hI : ∀ g, Deg g 0 0 → g ∈ H) :
    ∃ (f : ℕ) (_ : NeZero f) (d : Γ p → ZMod f) (E : PadicCoeffField p) (ε : ZMod f → AinfWithCoefficients p (OE E)), FiniteDimensional ℚ_[p] E ∧
      Per d ε ∧ Function.Surjective d ∧ ∀ g, g ∈ H ↔ d g = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨f, _, d, z, hadd, hs, hk, pz, hb, hσ⟩ := deg_ex ho hI
  have f0 : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have q1 : 1 < p ^ f := Nat.one_lt_pow f0.ne' hp.one_lt
  obtain ⟨n, hn⟩ : ∃ n, n = p ^ f - 1 := ⟨_, rfl⟩
  rw [← hn] at pz
  have hq : n + 1 = p ^ f := by omega
  have n0 : 0 < n := by omega
  obtain ⟨ω, F, G, pω, hFG, hF, hg, hc, -⟩ := core n0 pz hb
  have hI' : IsIntegral ℚ_[p] ω := IsIntegral.of_pow n0 (by rw [pω.pow_eq_one]; exact isIntegral_one)
  obtain ⟨E, hE⟩ : ∃ E : PadicCoeffField p, E = IntermediateField.adjoin ℚ_[p] {ω} := ⟨_, rfl⟩
  have fd : FiniteDimensional ℚ_[p] E := hE ▸ IntermediateField.adjoin.finiteDimensional hI'
  have nω : ‖ω‖ ≤ 1 := by
    have : ‖ω‖ ^ n = 1 := by rw [← norm_pow, pω.pow_eq_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 this).le
  obtain ⟨w, hw⟩ : ∃ w : OE E, (w : Qp p) = ω :=
    ⟨⟨ω, hE ▸ IntermediateField.mem_adjoin_simple_self _ _, nω⟩, rfl⟩
  have inj : Function.Injective (OE E).val := Subtype.val_injective
  have pw : IsPrimitiveRoot w n := (show IsPrimitiveRoot ((OE E).val w) n from (show (OE E).val w = ω from hw) ▸ pω).of_map_of_injective inj
  obtain ⟨ε, hε⟩ := per_of (A := OE E) hq n0 hadd pw (by rw [pz.pow_eq_one]) hσ hFG hF fun i e => by
    have e' : aeval (ω ^ i) F = 0 := by
      have := congrArg (OE E).val e
      rwa [← aeval_algHom_apply, map_zero, map_pow, show (OE E).val w = ω from hw] at this
    obtain ⟨g, hg'⟩ := hc _ e'
    exact ⟨(d g).val, Subtype.ext (by
      simp only [SubmonoidClass.coe_pow, hw]
      rw [← hg', (hg g _).1 (hσ g)])⟩
  exact ⟨f, ‹_›, d, E, ε, fd, hε, hs, hk⟩
end TotallyRealModularity.FontaineLaffaille.e
namespace TotallyRealModularity.FontaineLaffaille
theorem eps (p : ℕ) [Fact p.Prime] : UnramifiedPeriods p :=
  ⟨fun _ ho hI => e.exists_frobeniusDegree_ker_eq ho hI, fun _ _ _ _ _ _ _ _ x _ _ h => e.per_map x h⟩
theorem gr1 (p : ℕ) [Fact p.Prime] : GradedDataPushAndLift p := fun _ _ _ _ _ _ _ _ _ _ x d ε gr γ X μ hA hh =>
  e.gr1 (fLex p) _ _ _ _ x d ε gr γ X μ hA hh
end TotallyRealModularity.FontaineLaffaille
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.i
variable {p : ℕ} [Fact p.Prime] {f n N : ℕ} [NeZero f]
abbrev InducedIndex (f n : ℕ) [NeZero f] := ZMod f × Fin n
structure Sec (H : Subgroup (Γ p)) (d : Γ p → ZMod f) (s : ZMod f → Γ p) : Prop where
  add : ∀ a b, d (a * b) = d a + d b
  ker : ∀ g, g ∈ H ↔ d g = 0
  sec : ∀ a, d (s a) = a
  one : s 0 = 1
variable {H : Subgroup (Γ p)} {d : Γ p → ZMod f} {s : ZMod f → Γ p}
theorem Sec.d1 (hS : Sec H d s) : d 1 = 0 := by
  have := hS.add 1 1
  rw [mul_one] at this
  exact left_eq_add.1 this
theorem Sec.dinv (hS : Sec H d s) (g : Γ p) : d g⁻¹ = - d g := by
  have := hS.add g⁻¹ g
  rw [inv_mul_cancel, hS.d1] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem Sec.mem (hS : Sec H d s) {a c : ZMod f} {g : Γ p} (h : a = c + d g) : (s a)⁻¹ * g * s c ∈ H := by
  rw [hS.ker, hS.add, hS.add, hS.dinv, hS.sec, hS.sec, h]; ring
section
variable {B : Type} [CommRing B]
def InducedBlockMatrix₃ (d : Γ p → ZMod f) (s : ZMod f → Γ p) (σ : Γ p → GL (Fin n) B) (g : Γ p) : Matrix (InducedIndex f n) (InducedIndex f n) B :=
  fun x y => if x.1 = y.1 + d g then (σ ((s x.1)⁻¹ * g * s y.1)).val x.2 y.2 else 0
variable {σ : Γ p → GL (Fin n) B}
theorem Wb_mul_Wb_eq (hS : Sec H d s) (hom : BreuilKisin.Hom H σ) (g g' : Γ p) : InducedBlockMatrix₃ d s σ g * InducedBlockMatrix₃ d s σ g' = InducedBlockMatrix₃ d s σ (g * g') := by
  ext ⟨a, i⟩ ⟨c, k⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (c + d g')]
  · have e2 : ∀ j, InducedBlockMatrix₃ d s σ g' (c + d g', j) (c, k) = (σ ((s (c + d g'))⁻¹ * g' * s c)).val j k := fun j => if_pos rfl
    by_cases h : a = c + d g' + d g
    · have e1 : ∀ j, InducedBlockMatrix₃ d s σ g (a, i) (c + d g', j) = (σ ((s a)⁻¹ * g * s (c + d g'))).val i j := fun j => if_pos h
      have e3 : InducedBlockMatrix₃ d s σ (g * g') (a, i) (c, k) = (σ ((s a)⁻¹ * (g * g') * s c)).val i k :=
        if_pos (by rw [hS.add, h]; ring)
      rw [e3]
      simp only [e1, e2]
      rw [← Matrix.mul_apply, ← Units.val_mul, ← hom _ (hS.mem h) _ (hS.mem rfl)]
      congr 4
      group
    · have e1 : ∀ j, InducedBlockMatrix₃ d s σ g (a, i) (c + d g', j) = 0 := fun j => if_neg h
      have e3 : InducedBlockMatrix₃ d s σ (g * g') (a, i) (c, k) = 0 :=
        if_neg (by rw [hS.add]; intro h'; have h'' : a = c + (d g + d g') := h'; exact h (by rw [h'']; ring))
      rw [e3]
      simp only [e1, zero_mul, Finset.sum_const_zero]
  · intro a' _ ha
    refine Finset.sum_eq_zero fun j _ => ?_
    have : InducedBlockMatrix₃ d s σ g' (a', j) (c, k) = 0 := if_neg ha
    rw [this, mul_zero]
  · simp
omit [NeZero f] in
theorem hom_one (hom : BreuilKisin.Hom H σ) : σ 1 = 1 := by
  have := hom 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact left_eq_mul.1 this
theorem Wb_one_eq_one (hS : Sec H d s) (hom : BreuilKisin.Hom H σ) : InducedBlockMatrix₃ d s σ 1 = 1 := by
  ext ⟨a, i⟩ ⟨c, k⟩
  by_cases h : a = c
  · subst h
    have : InducedBlockMatrix₃ d s σ 1 (a, i) (a, k) = (σ ((s a)⁻¹ * 1 * s a)).val i k := if_pos (by rw [hS.d1, add_zero])
    rw [this, mul_one, inv_mul_cancel, hom_one hom]
    simp [Matrix.one_apply]
  · have : InducedBlockMatrix₃ d s σ 1 (a, i) (c, k) = 0 := if_neg (by rw [hS.d1, add_zero]; exact h)
    rw [this, Matrix.one_apply_ne]
    intro h'; exact h (congrArg Prod.fst h')
def InducedGradedRep (e : Fin N ≃ InducedIndex f n) (hS : Sec H d s) (hom : BreuilKisin.Hom H σ) (g : Γ p) : GL (Fin N) B :=
  ⟨(InducedBlockMatrix₃ d s σ g).submatrix e e, (InducedBlockMatrix₃ d s σ g⁻¹).submatrix e e,
    by rw [Matrix.submatrix_mul_equiv, Wb_mul_Wb_eq hS hom, mul_inv_cancel, Wb_one_eq_one hS hom, Matrix.submatrix_one_equiv],
    by rw [Matrix.submatrix_mul_equiv, Wb_mul_Wb_eq hS hom, inv_mul_cancel, Wb_one_eq_one hS hom, Matrix.submatrix_one_equiv]⟩
theorem inducedGradedRep_val (e : Fin N ≃ InducedIndex f n) (hS : Sec H d s) (hom : BreuilKisin.Hom H σ) (g : Γ p) :
    (InducedGradedRep e hS hom g).val = (InducedBlockMatrix₃ d s σ g).submatrix e e := rfl
theorem IndM_Wi (e : Fin N ≃ InducedIndex f n) (hS : Sec H d s) (hom : BreuilKisin.Hom H σ) : IsInducedMatrixRep d s e σ (InducedGradedRep e hS hom) :=
  fun _ _ _ => rfl
theorem inducedGradedRep_mul (e : Fin N ≃ InducedIndex f n) (hS : Sec H d s) (hom : BreuilKisin.Hom H σ) (g g' : Γ p) :
    InducedGradedRep e hS hom (g * g') = InducedGradedRep e hS hom g * InducedGradedRep e hS hom g' :=
  Units.ext (by rw [Units.val_mul, inducedGradedRep_val, inducedGradedRep_val, inducedGradedRep_val, Matrix.submatrix_mul_equiv, Wb_mul_Wb_eq hS hom])
end
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {σ : Γ p → GL (Fin n) A}
theorem periodRingAction_mul (g k : Γ p) (x : BmaxPlusWithCoefficients p A) : BreuilKisin.gB A (g * k) x = BreuilKisin.gB A g (BreuilKisin.gB A k x) := σB_mul g k x
theorem periodRingAction_one (x : BmaxPlusWithCoefficients p A) : BreuilKisin.gB A (1 : Γ p) x = x := σB_one x
theorem periodRingAction_apply_inv (g : Γ p) (x : BmaxPlusWithCoefficients p A) : BreuilKisin.gB A g (BreuilKisin.gB A g⁻¹ x) = x := by
  rw [← periodRingAction_mul, mul_inv_cancel, periodRingAction_one]
theorem periodMatrix_translate_invariant (hS : Sec H d s) {P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hI : BreuilKisin.Inv H σ P) {a c : ZMod f} {g : Γ p}
    (h : a = c + d g) : (σ ((s a)⁻¹ * g * s c)).val.map (BreuilKisin.aB A) * (P.map (BreuilKisin.gB A (s c))).map (BreuilKisin.gB A g) =
      P.map (BreuilKisin.gB A (s a)) := by
  have e0 := congrArg (fun M => M.map (BreuilKisin.gB A (s a))) (hI _ (hS.mem h))
  beta_reduce at e0
  rw [Matrix.map_mul, BreuilKisin.DeformedFamilies.matrix_map_coefficient_map_galois] at e0
  rw [← e0]
  congr 1
  ext i j
  simp only [Matrix.map_apply]
  rw [← periodRingAction_mul, ← periodRingAction_mul]
  congr 2
  group
abbrev eB (ε : ZMod f → AinfWithCoefficients p A) (a : ZMod f) : BmaxPlusWithCoefficients p A := rB p A (ε a)
theorem periodRingAction_idempotent {ε : ZMod f → AinfWithCoefficients p A} (hP : Per d ε) (g : Γ p) (a : ZMod f) :
    BreuilKisin.gB A g (eB ε a) = eB ε (a + d g) := by
  rw [eB, Mor.morphism_map_toBmax, hP.gal]
theorem sum_eB_eq_one {ε : ZMod f → AinfWithCoefficients p A} (hP : Per d ε) (a : ZMod f) : ∑ m, eB ε (m + a) = 1 := by
  have : ∑ m, eB ε (m + a) = ∑ m, eB ε m := Equiv.sum_comp (Equiv.addRight a) (eB ε)
  rw [this, ← map_sum, hP.idem.complete, map_one]
theorem eB_mul_eB_eq_zero_of_ne {ε : ZMod f → AinfWithCoefficients p A} (hP : Per d ε) {a c : ZMod f} (h : a ≠ c) (m : ZMod f) :
    eB ε (m + a) * eB ε (m + c) = 0 := by
  rw [← map_mul, hP.idem.ortho (by simpa using h), map_zero]
theorem eB_mul_self {ε : ZMod f → AinfWithCoefficients p A} (hP : Per d ε) (a : ZMod f) : eB ε a * eB ε a = eB ε a := by
  rw [← map_mul, (hP.idem.idem a).eq]
def InducedPeriodBlockMatrix (s : ZMod f → Γ p) (ε : ZMod f → AinfWithCoefficients p A) (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) : Matrix (InducedIndex f n) (InducedIndex f n) (BmaxPlusWithCoefficients p A) :=
  fun x y => eB ε (y.1 + x.1) * BreuilKisin.gB A (s x.1) (P x.2 y.2)
def Qb (s : ZMod f → Γ p) (ε : ZMod f → AinfWithCoefficients p A) (h : ℕ) (Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    Matrix (InducedIndex f n) (InducedIndex f n) (BmaxPlusWithCoefficients p A) :=
  fun y x => eB ε (y.1 + x.1) * (BreuilKisin.gB A (s x.1) (PadicHodge.W.zB p A (PadicHodge.chi (s x.1)⁻¹) ^ h) * BreuilKisin.gB A (s x.1) (Q y.2 x.2))
theorem Wb_map_mul_Pb_map_eq_Pb (hS : Sec H d s) {ε : ZMod f → AinfWithCoefficients p A} (hP : Per d ε) {P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (hI : BreuilKisin.Inv H σ P) (g : Γ p) :
    (InducedBlockMatrix₃ d s σ g).map (BreuilKisin.aB A) * (InducedPeriodBlockMatrix s ε P).map (BreuilKisin.gB A g) = InducedPeriodBlockMatrix s ε P := by
  ext ⟨a, i⟩ ⟨m, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a - d g)]
  · have hc : a = a - d g + d g := by ring
    have e0 := congrFun (congrFun (periodMatrix_translate_invariant hS hI hc) i) j
    rw [Matrix.mul_apply] at e0
    simp only [Matrix.map_apply] at e0
    have e1 : ∀ k, InducedBlockMatrix₃ d s σ g (a, i) (a - d g, k) = (σ ((s a)⁻¹ * g * s (a - d g))).val i k := fun k => if_pos hc
    simp only [Matrix.map_apply, e1, InducedPeriodBlockMatrix, map_mul, periodRingAction_idempotent hP]
    rw [show m + (a - d g) + d g = m + a by ring, ← e0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro a' _ ha
    refine Finset.sum_eq_zero fun k _ => ?_
    have : InducedBlockMatrix₃ d s σ g (a, i) (a', k) = 0 := if_neg fun h => ha (by have h' : a = a' + d g := h; rw [h']; ring)
    simp [this]
  · simp
theorem Pb_mul_Qb_eq_tB_pow_smul_one {ε : ZMod f → AinfWithCoefficients p A} (hP : Per d ε) {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {h : ℕ}
    (hPQ : P * Q = tB p A ^ h • (1 : Matrix (Fin n) (Fin n) _)) :
    InducedPeriodBlockMatrix s ε P * Qb s ε h Q = tB p A ^ h • (1 : Matrix (InducedIndex f n) (InducedIndex f n) _) := by
  ext ⟨a, i⟩ ⟨c, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hac : a = c
  · subst hac
    have e0 : ∑ j, BreuilKisin.gB A (s a) (P i j) * BreuilKisin.gB A (s a) (Q j l) = BreuilKisin.gB A (s a) (tB p A ^ h) * (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) i l := by
      have := congrArg (BreuilKisin.gB A (s a)) (congrFun (congrFun hPQ i) l)
      rw [Matrix.mul_apply, map_sum] at this
      simp only [map_mul] at this
      rw [this]
      by_cases il : i = l
      · subst il; simp
      · simp [Matrix.one_apply_ne il]
    have e1 : ∀ m : ZMod f, ∑ j, InducedPeriodBlockMatrix s ε P (a, i) (m, j) * Qb s ε h Q (m, j) (a, l) =
        eB ε (m + a) * (BreuilKisin.gB A (s a) (PadicHodge.W.zB p A (PadicHodge.chi (s a)⁻¹) ^ h) * (BreuilKisin.gB A (s a) (tB p A ^ h) * (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) i l)) := fun m => by
      rw [← e0, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [InducedPeriodBlockMatrix, Qb]
      linear_combination (BreuilKisin.gB A (s a) (P i j) * (BreuilKisin.gB A (s a) (PadicHodge.W.zB p A (PadicHodge.chi (s a)⁻¹) ^ h) * BreuilKisin.gB A (s a) (Q j l))) * eB_mul_self hP (m + a)
    simp only [e1]
    rw [← Finset.sum_mul, sum_eB_eq_one hP, one_mul, ← mul_assoc, ← map_mul, ← BreuilKisin.GaloisInvariantsOfPeriods.galois_t_pow, periodRingAction_apply_inv]
    by_cases il : i = l
    · subst il; simp
    · simp [Matrix.one_apply_ne il, Matrix.one_apply_ne (show ((a, i) : InducedIndex f n) ≠ (a, l) from fun h => il (congrArg Prod.snd h))]
  · rw [Matrix.smul_apply, Matrix.one_apply_ne (show ((a, i) : InducedIndex f n) ≠ (c, l) from fun h => hac (congrArg Prod.fst h)), smul_zero]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j _ => ?_
    simp only [InducedPeriodBlockMatrix, Qb]
    linear_combination (BreuilKisin.gB A (s a) (P i j) * (BreuilKisin.gB A (s c) (PadicHodge.W.zB p A (PadicHodge.chi (s c)⁻¹) ^ h) * BreuilKisin.gB A (s c) (Q j l))) * eB_mul_eB_eq_zero_of_ne hP hac m
theorem AdmS_top_Wi (e : Fin N ≃ InducedIndex f n) (hS : Sec H d s) (hom : BreuilKisin.Hom H σ) {ε : ZMod f → AinfWithCoefficients p A} (hP : Per d ε) {h : ℕ}
    (ad : BreuilKisin.IsCrystallineWithBasis H σ h) : BreuilKisin.IsCrystallineWithBasis ⊤ (InducedGradedRep e hS hom) h := by
  obtain ⟨P, Q, hI, hPQ⟩ := ad
  refine ⟨(InducedPeriodBlockMatrix s ε P).submatrix e e, (Qb s ε h Q).submatrix e e, fun g _ => ?_, ?_⟩
  · have := congrArg (fun M => M.submatrix e e) (Wb_map_mul_Pb_map_eq_Pb hS hP hI g)
    beta_reduce at this
    rw [← Matrix.submatrix_mul_equiv _ _ _ e] at this
    exact this
  · rw [Matrix.submatrix_mul_equiv, Pb_mul_Qb_eq_tB_pow_smul_one hP hPQ]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.apply_eq_iff_eq]
end
end TotallyRealModularity.FontaineLaffaille.i
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.i
variable {p : ℕ} [Fact p.Prime] {f n N : ℕ} [NeZero f]
variable {H : Subgroup (Γ p)} {d : Γ p → ZMod f} {s : ZMod f → Γ p}
theorem cont_if {T : Type} [TopologicalSpace T] [Zero T] (hS : Sec H d s) (ho : IsOpen (H : Set (Γ p)))
    {F : Γ p → T} (hF : ContinuousOn F H) (a c : ZMod f) :
    Continuous fun g => if a = c + d g then F ((s a)⁻¹ * g * s c) else 0 := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hm : Continuous fun x : Γ p => (s a)⁻¹ * x * s c := (continuous_const.mul continuous_id).mul continuous_const
  by_cases hg : a = c + d g
  · have h1 : ContinuousAt F ((s a)⁻¹ * g * s c) := hF.continuousAt (ho.mem_nhds (hS.mem hg))
    have h2 : ContinuousAt (fun x => F ((s a)⁻¹ * x * s c)) g := ContinuousAt.comp (g := F) h1 hm.continuousAt
    refine h2.congr ?_
    have h3 : {x | (s a)⁻¹ * x * s c ∈ H} ∈ nhds g := hm.continuousAt.preimage_mem_nhds (ho.mem_nhds (hS.mem hg))
    filter_upwards [h3] with x hx
    have h4 := (hS.ker _).1 hx
    rw [hS.add, hS.add, hS.dinv, hS.sec, hS.sec] at h4
    rw [if_pos]
    linear_combination -h4
  · have hm' : Continuous fun x : Γ p => g⁻¹ * x := continuous_const.mul continuous_id
    have h3 : {x | g⁻¹ * x ∈ H} ∈ nhds g :=
      hm'.continuousAt.preimage_mem_nhds (ho.mem_nhds (by rw [inv_mul_cancel]; exact H.one_mem))
    refine (continuousAt_const (y := (0 : T))).congr ?_
    filter_upwards [h3] with x hx
    have h4 := (hS.ker _).1 hx
    rw [hS.add, hS.dinv] at h4
    rw [if_neg]
    intro h5
    exact hg (by rw [h5]; linear_combination h4)
theorem hom_of {E : PadicCoeffField p} {σ : Γ p → GL (Fin n) (OE E)} (hr : IsRepL H (toL σ)) : BreuilKisin.Hom H σ := fun a ha b hb =>
  Units.ext (Matrix.ext fun i j => Subtype.ext (by
    have := congrArg (fun M : GL (Fin n) (Qp p) => M.val i j) (hr.2.1 a ha b hb)
    simp only [toL, ← map_mul] at this
    exact this))
theorem isRepL_top_toL_Wi {E : PadicCoeffField p} {σ : Γ p → GL (Fin n) (OE E)} (e : Fin N ≃ InducedIndex f n) (hS : Sec H d s)
    (hr : IsRepL H (toL σ)) (hom : BreuilKisin.Hom H σ) : IsRepL ⊤ (toL (InducedGradedRep e hS hom)) := by
  refine ⟨isOpen_univ, fun a _ b _ => by simp only [toL, inducedGradedRep_mul, map_mul], Continuous.continuousOn ?_⟩
  refine continuous_matrix fun i j => ?_
  have h0 := cont_if hS hr.1 (F := fun x => (toL σ x).val (e i).2 (e j).2)
    ((continuous_id.matrix_elem _ _).comp_continuousOn hr.2.2) (e i).1 (e j).1
  refine h0.congr fun g => ?_
  show _ = (OE E).val.toRingHom (InducedBlockMatrix₃ d s σ g (e i) (e j))
  unfold InducedBlockMatrix₃
  split_ifs
  · rfl
  · simp
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {gr : Fin N → ZMod f} {b : Fin n → Fin N}
  {ρ : Γ p → GL (Fin N) A} {σ : Γ p → GL (Fin n) A} {h : ℕ}
theorem blk_adm (en : Enu gr b) (hw : ∀ g ∈ H, ∀ i k, gr k ≠ 0 → (ρ g).val (b i) k = 0)
    (blk : ∀ g ∈ H, (σ g).val = (ρ g).val.submatrix b b) (ad : BreuilKisin.IsCrystallineWithBasis ⊤ ρ h) : BreuilKisin.TPowMemSpanInvariants H σ h := by
  obtain ⟨P, Q, hI, hPQ⟩ := ad
  refine ⟨N, P.submatrix b id, Q.submatrix id b, fun g hg => ?_, ?_⟩
  · ext i j
    have e0 := congrFun (congrFun (hI g trivial) (b i)) j
    rw [Matrix.mul_apply] at e0
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective b en.1 _ _ (fun k hk => ?_) (fun l => ?_)).trans e0
    · have : gr k ≠ 0 := fun h0 => hk ((en.2 k).1 h0)
      simp [hw g hg i k this]
    · simp [blk g hg]
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hPQ]
    ext i j
    simp [Matrix.one_apply, en.1.eq_iff]
theorem blk_hom (en : Enu gr b) (hw : ∀ g ∈ H, ∀ i k, gr k ≠ 0 → (ρ g).val (b i) k = 0)
    (blk : ∀ g ∈ H, (σ g).val = (ρ g).val.submatrix b b) (hom : BreuilKisin.Hom ⊤ ρ) : BreuilKisin.Hom H σ := fun a ha c hc =>
  Units.ext (by
    rw [blk _ (H.mul_mem ha hc), hom a trivial c trivial, Units.val_mul, Units.val_mul, blk a ha, blk c hc]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    refine (Fintype.sum_of_injective b en.1 _ _ (fun k hk => ?_) (fun l => rfl)).symm
    have : gr k ≠ 0 := fun h0 => hk ((en.2 k).1 h0)
    rw [hw a ha i k this, zero_mul])
omit [NeZero f] in
theorem inv_hom {K : Subgroup (Γ p)} {m : ℕ} {r : Γ p → GL (Fin m) A} (hom : BreuilKisin.Hom K r) {g : Γ p} (hg : g ∈ K) :
    (r g)⁻¹ = r g⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← hom g hg g⁻¹ (K.inv_mem hg), mul_inv_cancel, hom_one hom])
omit [NeZero f] in
theorem dualCyclotomicTwist_apply {m : ℕ} (r : Γ p → GL (Fin m) A) (g : Γ p) (i j : Fin m) : (BreuilKisin.dualCyclotomicTwist h r g).val i j =
    algebraMap ℤ_[p] A (cyclotomicCharacter (Qp p) p g.toRingEquiv ^ (-(h : ℤ))).val * ((r g)⁻¹).val j i := by
  rw [BreuilKisin.dualCyclotomicTwist, BreuilKisin.GaloisInvariantsOfPeriods.tw_val]
  rfl
end
theorem block_lemma_of_isFontaineLaffaille (hS : Sec H d s) (ho : IsOpen (H : Set (Γ p))) {gr : Fin N → ZMod f} {b : Fin n → Fin N}
    (en : Enu gr b) {E : PadicCoeffField p} {ρ : Γ p → GL (Fin N) (OE E)} {σ : Γ p → GL (Fin n) (OE E)} {h : ℕ} {X μ Y}
    (hE : FiniteDimensional ℚ_[p] E) (hh : h + 2 ≤ p) (F : IsFontaineLaffaille (p := p) h X μ ρ Y) (hg : GrW d gr ρ)
    (hb : Blk d b ρ σ) : IsRepL H (toL σ) ∧ BreuilKisin.IsCrystallineWithBasis H σ h := by
  have fO : Module.Finite ℤ_[p] (OE E) := W.fin_OE E
  have hA : IsFiniteLocalPadicAlgebra p (OE E) := ⟨fO, inferInstance⟩
  obtain ⟨hom, cts, -⟩ := ((TameTaylorWilesSystems.fLex p N h (OE E) X μ hA hh F.le).2.1 ρ Y F)
  obtain ⟨P, Q, -, hI, hPQ, -⟩ := TameTaylorWilesSystems.fLper p N h E X μ ρ Y hE hh F
  have ad : BreuilKisin.IsCrystallineWithBasis ⊤ ρ h := ⟨P, Q, hI, hPQ⟩
  have gb : ∀ i, gr (b i) = 0 := fun i => (en.2 _).2 ⟨i, rfl⟩
  have hw : ∀ g ∈ H, ∀ i k, gr k ≠ 0 → (ρ g).val (b i) k = 0 := fun g hg' i k hk =>
    hg g _ _ (by rw [gb, (hS.ker g).1 hg', add_zero]; exact hk.symm)
  have blk : ∀ g ∈ H, (σ g).val = (ρ g).val.submatrix b b := fun g hg' => hb g ((hS.ker g).1 hg')
  have hs := blk_hom en hw blk hom
  have rep : IsRepL H (toL σ) := G.isRepL_of ho hs fun k => by
    obtain ⟨U, hU, c⟩ := cts k
    refine ⟨U, hU, fun g gU gH i j => ?_⟩
    have := c g gU trivial (b i) (b j)
    rw [blk g gH]
    simpa [Matrix.sub_apply, Matrix.one_apply, en.1.eq_iff] using this
  refine ⟨rep, BreuilKisin.sq (BreuilKisin.rg p) (BreuilKisin.fn p) (OE E) n h H σ ⟨fO, W.free_coeffFieldIntegers E⟩ inferInstance ho (blk_adm en hw blk ad) ?_⟩
  have ad' := (BreuilKisin.ops p).dual (OE E) N h ⊤ ρ (integers_isCoefficientRing E) ad
  refine blk_adm en (ρ := BreuilKisin.dualCyclotomicTwist h ρ) (fun g hg' i k hk => ?_) (fun g hg' => ?_) ad'
  · rw [dualCyclotomicTwist_apply, inv_hom hom trivial, hg g⁻¹ k (b i) ?_, mul_zero]
    rw [gb, hS.dinv, (hS.ker g).1 hg', neg_zero, add_zero]
    exact hk
  · ext i j
    rw [Matrix.submatrix_apply, dualCyclotomicTwist_apply, dualCyclotomicTwist_apply, inv_hom hs hg', inv_hom hom trivial, blk _ (H.inv_mem hg')]
    rfl
end TotallyRealModularity.FontaineLaffaille.i
namespace TotallyRealModularity.FontaineLaffaille
open i in
theorem gradedInduction_holds (p : ℕ) [Fact p.Prime] : GradedInduction p := by
  intro f n _ d H hadd hsurj hker ho
  classical
  choose s0 hs0 using hsurj
  have hS : Sec H d (fun a => if a = 0 then 1 else s0 a) := by
    have d1 : d 1 = 0 := by
      have := hadd 1 1
      rw [mul_one] at this
      exact left_eq_add.1 this
    refine ⟨hadd, hker, fun a => ?_, if_pos rfl⟩
    by_cases h : a = 0
    · simp [h, d1]
    · simp [h, hs0]
  have en : Enu (N := Fintype.card (InducedIndex f n)) (fun i => ((Fintype.equivFin (InducedIndex f n)).symm i).1)
      (fun i => (Fintype.equivFin (InducedIndex f n)) (0, i)) := by
    refine ⟨fun i j h => ?_, fun i => ⟨fun h => ⟨((Fintype.equivFin (InducedIndex f n)).symm i).2, ?_⟩, ?_⟩⟩
    · simpa using h
    · rw [← h]; simp
    · rintro ⟨j, rfl⟩; simp
  refine ⟨_, (Fintype.equivFin (InducedIndex f n)).symm, _, hS.sec, hS.one, en, ?_, ?_⟩
  · intro E σ h ε hE hP hr ad
    have hom := hom_of hr
    refine ⟨InducedGradedRep _ hS hom, IndM_Wi _ hS hom, fun g i j hne => if_neg hne, fun g hg => ?_, isRepL_top_toL_Wi _ hS hr hom,
      AdmS_top_Wi _ hS hom hP ad⟩
    ext i j
    simp only [Matrix.submatrix_apply, inducedGradedRep_val, Equiv.symm_apply_apply, Equiv.symm_symm]
    simp [InducedBlockMatrix₃, hg]
  · intro E ρ σ h X μ Y hE hh F hg hb
    exact block_lemma_of_isFontaineLaffaille hS ho en hE hh F hg hb
end TotallyRealModularity.FontaineLaffaille
end
end
