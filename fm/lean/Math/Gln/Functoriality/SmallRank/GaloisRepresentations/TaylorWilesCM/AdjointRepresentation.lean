import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.TaylorWilesPlaces
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.AdjointTraceZeroCM
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

lemma mem_sl {k : Type} [Field k] {X : Matrix (Fin 2) (Fin 2) k} : X ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k) ↔ X.trace = 0 :=
  LinearMap.mem_ker
def cnS {k : Type} [Field k] (M : GL (Fin 2) k) : sl2 k ≃ₗ[k] sl2 k where
  toFun X := ⟨M.val * X.1 * M⁻¹.val, mem_sl.2 (by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]; exact mem_sl.1 X.2)⟩
  invFun X := ⟨M⁻¹.val * X.1 * M.val, mem_sl.2 (by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]; exact mem_sl.1 X.2)⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp)
  left_inv X := Subtype.ext (by simp [Matrix.mul_assoc])
  right_inv X := Subtype.ext (by simp [Matrix.mul_assoc])
def mkS {k : Type} [Field k] (x y z : k) : sl2 k := ⟨!![x, y; z, -x], mem_sl.2 (by simp [Matrix.trace_fin_two])⟩

lemma sl2_trace_form_nondegenerate {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (X : sl2 k) (h : ∀ Y : sl2 k, (X.1 * Y.1).trace = 0) : X = 0 := by
  have t : X.1 0 0 + X.1 1 1 = 0 := by simpa [Matrix.trace_fin_two] using mem_sl.1 X.2
  have e1 := h (mkS 1 0 0)
  have e2 := h (mkS 0 1 0)
  have e3 := h (mkS 0 0 1)
  simp only [mkS, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  simp at e1 e2 e3
  have a0 : X.1 0 0 = 0 := by
    have : 2 * X.1 0 0 = 0 := by linear_combination e1 + t
    exact (mul_eq_zero.1 this).resolve_left h2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using a0
  · simpa using e3
  · simpa using e2
  · have : X.1 1 1 = 0 := by linear_combination t - a0
    simpa using this

lemma finrank_sl {k : Type} [Field k] : finrank k (sl2 k) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) k k)
  have hs : LinearMap.range (Matrix.traceLinearMap (Fin 2) k k) = ⊤ :=
    LinearMap.range_eq_top.2 fun c => ⟨Matrix.single 0 0 c, by simp [Matrix.trace_fin_two]⟩
  have h4 : finrank k (Matrix (Fin 2) (Fin 2) k) = 4 := by simp [Module.finrank_matrix]
  rw [hs, finrank_top, Module.finrank_self, h4] at h
  show finrank k (LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)) = 3
  omega

section
variable (D : AdjointTraceZero₂ E F ρb)
lemma e_mul (g h : G) : D.e (g * h) = D.e g * D.e h :=
  D.ι.injective (by rw [map_mul, D.e_eq, D.e_eq, D.e_eq, df3.integralCyclotomicChar_mul, map_mul])
lemma e_cyc {g : G} {n : ℕ} (h : ∀ z : Qb, z ^ l = 1 → g z = z ^ n) : D.e g = n := by
  apply D.ι.injective
  rw [D.e_eq, map_natCast]
  obtain ⟨e, he, he'⟩ := eps_res (l := l) g
  have : rs E (integralCyclotomicChar E g) = IsLocalRing.residue (Ol l) e := by
    simp only [rs, RingHom.comp_apply]
    congr 1
    exact Subtype.ext he.symm
  rw [this, he', modCyclotomicCharacter_eq₂ h, map_natCast]
variable (hR : Rsi F T E ρb)
include hR
lemma rho_mul {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal F) : D.ρ (g * h) = D.ρ g * D.ρ h := by
  apply df3.generalLinearGroup_map_injective₂ D.ι
  have e1 := D.ρ_eq _ ((Gal F).mul_mem hg hh)
  simp only [push] at e1
  rw [e1, map_mul, hR.ovr.1 _ hg _ hh, ← D.ρ_eq g hg, ← D.ρ_eq h hh]; rfl
lemma rho_one : D.ρ 1 = 1 := by
  have := rho_mul D hR (Gal F).one_mem (Gal F).one_mem
  rw [one_mul] at this
  simpa using this
lemma rho_inv {g : G} (hg : g ∈ Gal F) : D.ρ g⁻¹ = (D.ρ g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rho_mul D hR ((Gal F).inv_mem hg) hg, inv_mul_cancel, rho_one D hR])
lemma rho_one_of {g : G} (hg : g ∈ Gal F) (h1 : ρb g = 1) : D.ρ g = 1 :=
  df3.generalLinearGroup_map_injective₂ D.ι (by rw [map_one]; exact (D.ρ_eq g hg).trans h1)
lemma a_eq {g : G} (hg : g ∈ Gal F) (X : sl2 D.k) : D.a g X = cnS (D.ρ g) X := Subtype.ext (D.inn g hg X)
lemma a_hom : IsHom (Gal F) D.a := fun g hg h hh => by
  ext X : 1
  rw [LinearEquiv.mul_apply, a_eq D hR ((Gal F).mul_mem hg hh), a_eq D hR hg, a_eq D hR hh, rho_mul D hR hg hh]
  apply Subtype.ext
  simp [cnS, Matrix.mul_assoc]
lemma a_triv {g : G} (hg : g ∈ Gal F) (h1 : ρb g = 1) : D.a g = 1 := by
  ext X : 1
  rw [a_eq D hR hg, rho_one_of D hR hg h1]
  apply Subtype.ext
  simp [cnS]
lemma fin_k : Finite D.k := by
  haveI := (oEx l E hR.fd).1
  have hm : ∀ x, D.ι x ∈ (rs E).range := fun x => by rw [← D.rng]; exact ⟨x, rfl⟩
  exact Finite.of_injective (fun x => (⟨D.ι x, hm x⟩ : (rs E).range))
    fun x y h => D.ι.injective (congrArg Subtype.val h)
lemma char_k : (l : D.k) = 0 := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
lemma two_k : (2 : D.k) ≠ 0 := fun h => by
  haveI : CharP D.k l := (CharP.charP_iff_prime_eq_zero hl.out).2 (char_k D hR)
  have h2 := (CharP.cast_eq_zero_iff D.k l 2).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) h2
  have := hR.big
  omega
theorem galoisCohomologySetupCM_adjoint : GaloisCohomologySetupCM l (kp F) F D.k _ _ D.a D.a' D.B T where
  prime := Fact.out
  odd := by have := hR.big; omega
  cm := hR.cm
  fin := fin_k D hR
  char := char_k D hR
  fd := inferInstance
  fd' := inferInstance
  hom := a_hom D hR
  hom' := fun g hg h hh => by
    ext X : 1
    rw [LinearEquiv.mul_apply, D.tw _ ((Gal F).mul_mem hg hh), a_hom D hR g hg h hh, e_mul, D.tw g hg, D.tw h hh,
      LinearEquiv.mul_apply, LinearEquiv.map_smul, smul_smul]
  sm := by
    obtain ⟨N, hN, hN1⟩ := hR.ovr.2.1
    exact ⟨N, hN, fun g hg hgN => a_triv D hR hg (hN1 g hg hgN)⟩
  left m h := sl2_trace_form_nondegenerate (two_k D hR) m fun Y => by rw [← D.B_eq]; exact h Y
  right m' h := sl2_trace_form_nondegenerate (two_k D hR) m' fun Y => by rw [Matrix.trace_mul_comm, ← D.B_eq]; exact h Y
  tw g hg n hn m m' := by
    rw [D.B_eq, D.B_eq, D.tw g hg, e_cyc D hn, a_eq D hR hg, a_eq D hR hg]
    simp only [cnS, LinearEquiv.coe_mk, Submodule.coe_smul, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [show (D.ρ g).val * m.1 * (D.ρ g)⁻¹.val * ((D.ρ g).val * m'.1 * (D.ρ g)⁻¹.val) =
      (D.ρ g).val * (m.1 * m'.1) * (D.ρ g)⁻¹.val by
        simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  reps := hR.reps
  ne := hR.ne
  ell := hR.ell
  unr P hP hO g hg := a_triv D hR hg.2 (hR.unr P hP hO g hg)
  split := hR.split
  inv := hR.inv
end
end DerivedPatching.AdjointTraceZeroCM
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.AdjointTraceZeroCM
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

lemma gal_le_gal_realSubfield (h : CM (kp F) F) : Gal F ≤ Gal (kp F) := Gal_anti h.le

lemma out_smul (hR : Rsi F T E ρb) {P : Ideal Zb} (hO : GreenbergWilesCohomology.Out F T P) {s : G} (hs : s ∈ Gal (kp F)) :
    GreenbergWilesCohomology.Out F T (s • P) := fun P' hP' ⟨g, hg, e⟩ => by
  apply hR.inv P' hP' (s⁻¹ * g) (mul_mem (inv_mem hs) (gal_le_gal_realSubfield hR.cm hg))
  rw [mul_smul, ← e, inv_smul_smul]
  exact hO

lemma spl_smul (h : CM (kp F) F) {P : Ideal Zb} (hS : Spl F P) {s : G} (hs : s ∈ Gal (kp F)) : Spl F (s • P) := by
  intro g hg
  have h1 : s⁻¹ * g * s ∈ loc (kp F) P := ⟨MulAction.mem_stabilizer_iff.2 (by
    rw [mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 hg.1, inv_smul_smul]),
    (Gal (kp F)).mul_mem ((Gal (kp F)).mul_mem ((Gal (kp F)).inv_mem hs) hg.2) hs⟩
  simpa [mul_assoc] using df3.cm_conj h hs (hS h1)

lemma liesOver_galois_smul [NumberField F] {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) {g : G} (hg : g ∈ Gal F) : TameTaylorWilesSystems.Ov w (g • P) :=
  ⟨WeilDeligneTheory.max_smul g h.1, (show Same F P (g • P) from ⟨g, hg, rfl⟩).under.symm.trans h.2⟩
lemma liesOver_place_unique {w w' : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) (h' : TameTaylorWilesSystems.Ov w' P) : w = w' :=
  IsDedekindDomain.HeightOneSpectrum.ext (h.2.symm.trans h'.2)

lemma regular_galois_smul {P : Ideal Zb} {α β : OE E} (ho : IsHom (Gal F) ρb) (h : Rgl F ρb P α β) {s : G} (hs : s ∈ Gal F) : Rgl F ρb (s • P) α β := by
  refine ⟨h.1, fun φ hφ => ?_⟩
  have h1 : IsFrob F P (s⁻¹ * φ * s) := by
    simpa using WeilDeligneTheory.IsFrob.conj hφ (inv_mem hs)
  have h2 := h.2 _ h1
  have h3 : (s⁻¹ * φ * s)⁻¹ = s⁻¹ * φ⁻¹ * s := by group
  have hφ' : φ⁻¹ ∈ Gal F := (Gal F).inv_mem hφ.1
  have hsi := (Gal F).inv_mem hs
  have e : (ρb (s⁻¹ * φ⁻¹ * s)).val = (ρb s⁻¹).val * (ρb φ⁻¹).val * (ρb s).val := by
    rw [ho _ ((Gal F).mul_mem hsi hφ') _ hs, ho _ hsi _ hφ']; rfl
  rw [h3, e, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, ← ho _ hs _ hsi, mul_inv_cancel, ho.one] at h2
  simpa using h2

variable (D : AdjointTraceZero₂ E F ρb) (hR : Rsi F T E ρb)
include hR

lemma rho_loc {P : Ideal Zb} (hP : P.IsMaximal) (hO : GreenbergWilesCohomology.Out F T P) {φ g : G} (hφ : IsFrob F P φ) (hg : g ∈ loc F P) :
    ∃ b : ℕ, ρb g = ρb φ ^ b := by
  obtain ⟨N₀, hN₀, hN₁⟩ := hR.ovr.2.1
  obtain ⟨b, σ, u, hσ, hu, huN, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hR.cm.fd hP hφ N₀ hN₀ g hg
  have ho := hR.ovr.1
  refine ⟨b, ?_⟩
  have hb := (Gal F).pow_mem hφ.1 b
  rw [ho _ ((Gal F).mul_mem hσ.2 hb) _ hu.2, ho _ hσ.2 _ hb, hR.unr P hP hO σ hσ,
    hN₁ u hu.2 huN, ho.pow hφ.1, one_mul, mul_one]

lemma rho_frob {P : Ideal Zb} (hP : P.IsMaximal) (hO : GreenbergWilesCohomology.Out F T P) {φ φ' : G} (hφ : IsFrob F P φ) (hφ' : IsFrob F P φ') :
    ρb φ' = ρb φ := by
  have h1 : φ' * φ⁻¹ ∈ Ine P ⊓ Gal F := ⟨mem_Ine.2 fun x => by
    have := P.sub_mem (hφ'.2 (φ⁻¹ • x)) (hφ.2 (φ⁻¹ • x))
    rwa [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this, (Gal F).mul_mem hφ'.1 ((Gal F).inv_mem hφ.1)⟩
  have ho := hR.ovr.1
  have := ho _ h1.2 _ hφ.1
  rwa [inv_mul_cancel_right, hR.unr P hP hO _ h1, one_mul] at this

omit hR in
lemma ord_k {k : Type} [Field k] [Finite k] (hc : (l : k) = 0) (M : GL (Fin 2) k) {a b : k} (hab : a ≠ b)
    (h : M.val.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
    ∃ n : ℕ, ¬ l ∣ n ∧ M ^ n = 1 := by
  classical
  haveI := Fintype.ofFinite k
  set q := Fintype.card k
  have q2 : 2 ≤ q := Fintype.one_lt_card
  have hd : M.val.charpoly ∣ Polynomial.X ^ q - Polynomial.X := by
    rw [h]
    refine IsCoprime.mul_dvd (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit) ?_ ?_ <;>
    · rw [Polynomial.dvd_iff_isRoot]; simp [q, FiniteField.pow_card]
  obtain ⟨c, hc'⟩ := hd
  have h1 : M.val ^ q - M.val = 0 := by
    have := congrArg (Polynomial.aeval M.val) hc'
    simpa [Matrix.aeval_self_charpoly] using this
  have h2 : M ^ (q - 1) * M = 1 * M := by
    apply Units.ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel (by omega), one_mul]
    exact sub_eq_zero.1 h1
  refine ⟨q - 1, fun hd => ?_, mul_right_cancel h2⟩
  obtain ⟨t, ht⟩ := hd
  have h3 : ((q - 1 : ℕ) : k) = -1 := by
    rw [Nat.cast_sub (by omega), FiniteField.cast_card_eq_zero]; simp
  rw [ht, Nat.cast_mul, hc, zero_mul] at h3
  exact one_ne_zero (neg_eq_zero.1 h3.symm)

lemma exists_frobenius_pow_eq_one_of_regular {P : Ideal Zb} {α β : OE E} (h : Rgl F ρb P α β) {φ : G} (hφ : IsFrob F P φ) :
    ∃ n : ℕ, ¬ l ∣ n ∧ D.ρ φ ^ n = 1 := by
  haveI := fin_k D hR
  have hi := (Gal F).inv_mem hφ.1
  have hm : (D.ρ φ⁻¹).val.map D.ι = (ρb φ⁻¹).val := by rw [← D.ρ_eq _ hi]; rfl
  obtain ⟨a, ha⟩ : rs E α ∈ D.ι.range := by rw [D.rng]; exact ⟨α, rfl⟩
  obtain ⟨b, hb⟩ : rs E β ∈ D.ι.range := by rw [D.rng]; exact ⟨β, rfl⟩
  have hc : (D.ρ φ⁻¹).val.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
    apply Polynomial.map_injective D.ι D.ι.injective
    rw [← Matrix.charpoly_map, hm, h.2 φ hφ]
    simp [ha, hb]
  obtain ⟨n, hn, h1⟩ := ord_k (char_k D hR) _ (fun e => h.1 (by rw [← ha, ← hb, e])) hc
  refine ⟨n, hn, ?_⟩
  rw [rho_inv D hR hφ.1, inv_pow] at h1
  exact inv_eq_one.1 h1

lemma exp_loc {P : Ideal Zb} {α β : OE E} (hP : P.IsMaximal) (hO : GreenbergWilesCohomology.Out F T P) (h : Rgl F ρb P α β) {g : G}
    (hg : g ∈ loc F P) : ∃ n : ℕ, ¬ l ∣ n ∧ D.a g ^ n = 1 := by
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.fd }
  haveI := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob F P
  obtain ⟨n, hn, h1⟩ := exists_frobenius_pow_eq_one_of_regular D hR h hφ
  obtain ⟨b, hb⟩ := rho_loc hR hP hO hφ hg
  refine ⟨n, hn, ?_⟩
  have hρ : D.ρ g ^ n = 1 := by
    apply df3.generalLinearGroup_map_injective₂ D.ι
    have e1 : Matrix.GeneralLinearGroup.map D.ι (D.ρ g) = ρb g := D.ρ_eq g hg.2
    have e2 : Matrix.GeneralLinearGroup.map D.ι (D.ρ φ) = ρb φ := D.ρ_eq φ hφ.1
    rw [map_pow, map_one, e1, hb, ← e2, ← pow_mul, mul_comm, pow_mul, ← map_pow, h1]
    simp
  have hgn : g ^ n ∈ Gal F := (Gal F).pow_mem hg.2 n
  rw [← (a_hom D hR).pow hg.2]
  ext X : 1
  rw [a_eq D hR hgn, (show D.ρ (g ^ n) = 1 by rw [(show IsHom (Gal F) D.ρ from fun x hx y hy => rho_mul D hR hx hy).pow hg.2, hρ])]
  apply Subtype.ext
  simp [cnS]

lemma inj_same {q N : ℕ} {Q : TaylorWilesData F E q} (hQ : Q.In T ρb N) {i j : Fin q} (h : Same (kp F) (Q.P i) (Q.P j)) : i = j := by
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.fd }
  obtain ⟨s, hs, e⟩ := h
  by_cases hF : s ∈ Gal F
  · have h1 := liesOver_galois_smul (hQ.1.ov i) hF
    rw [← e] at h1
    have := hQ.1.inj (a₁ := Sum.inl i) (a₂ := Sum.inl j) (by simpa using liesOver_place_unique h1 (hQ.1.ov j))
    simpa using this
  · have h1 := hQ.1.ov' i s ⟨hs, hF⟩
    rw [← e] at h1
    have := hQ.1.inj (a₁ := Sum.inr i) (a₂ := Sum.inl j) (by simpa using liesOver_place_unique h1 (hQ.1.ov j))
    simp at this

theorem tw_clause (q N : ℕ) (Q : TaylorWilesData F E q) (hQ : Q.In T ρb N) :
    GreenbergWilesCohomology.Reps (kp F) (Finset.univ.image Q.P) ∧ (Finset.univ.image Q.P).card = q ∧ ∀ i,
      loc F (Q.P i) ≤ Gal (cyc (l ^ 2)) ∧ (∀ g ∈ loc F (Q.P i), ∀ h ∈ loc F (Q.P i), ρb g * ρb h = ρb h * ρb g) ∧
      ∀ s ∈ Gal (kp F), ∀ g ∈ loc F (s • Q.P i), ∃ n : ℕ, ¬ l ∣ n ∧ D.a g ^ n = 1 := by
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.fd }
  have hmax : ∀ i, (Q.P i).IsMaximal := fun i => (hQ.1.ov i).1
  have hinj : Function.Injective Q.P := fun i j h =>
    inj_same hR hQ ⟨1, one_mem _, by rw [one_smul, h]⟩
  refine ⟨⟨fun P hP => ?_, fun P hP P' hP' hS => ?_⟩, ?_, fun i => ⟨fun g hg => Gal_anti (df3.cyc_le N) (hQ.1.cyc i hg), fun g hg h hh => ?_, fun s hs g hg => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP; exact hmax i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hP'
    rw [inj_same hR hQ hS]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · haveI := hmax i
    obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob F (Q.P i)
    obtain ⟨a, ha⟩ := rho_loc hR (hmax i) (hQ.2 i).1 hφ hg
    obtain ⟨b, hb⟩ := rho_loc hR (hmax i) (hQ.2 i).1 hφ hh
    rw [ha, hb, ← pow_add, ← pow_add, add_comm]
  · have hO := out_smul hR (hQ.2 i).1 hs
    have hm := WeilDeligneTheory.max_smul s (hmax i)
    by_cases hF : s ∈ Gal F
    · exact exp_loc D hR hm hO (regular_galois_smul hR.ovr.1 (hQ.1.reg i) hF) hg
    · exact exp_loc D hR hm hO (hQ.1.reg' i s ⟨hs, hF⟩) hg

end DerivedPatching.AdjointTraceZeroCM
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.AdjointTraceZeroCM
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

def residualRepInResidueField (hE : FiniteDimensional ℚ_[l] E) (ho : Over E (Gal F) ρb) : Rep 2 (df3.kF E hE) := fun g =>
  if hg : g ∈ Gal F then
    ⟨Matrix.of fun i j => ⟨(ρb g).val i j, ho.2.2 g hg i j⟩,
     Matrix.of fun i j => ⟨(ρb g⁻¹).val i j, ho.2.2 _ ((Gal F).inv_mem hg) i j⟩,
     df3.sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g).val * (ρb g⁻¹).val = 1
       rw [← Units.val_mul, ← ho.1 _ hg _ ((Gal F).inv_mem hg), mul_inv_cancel, ho.1.one]; rfl),
     df3.sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g⁻¹).val * (ρb g).val = 1
       rw [← Units.val_mul, ← ho.1 _ ((Gal F).inv_mem hg) _ hg, inv_mul_cancel, ho.1.one]; rfl)⟩
  else 1

theorem nonemptyZ (hR : Rsi F T E ρb) : Nonempty (AdjointTraceZero₂ E F ρb) := by
  let K := df3.kF E hR.fd
  let ρ : Rep 2 K := residualRepInResidueField hR.fd hR.ovr
  have hρ : ∀ g ∈ Gal F, push K.subtype ρ g = ρb g := fun g hg => by
    apply Units.ext
    simp only [push, ρ, residualRepInResidueField, dif_pos hg]
    rfl
  let e : G → K := fun g => ⟨rs E (integralCyclotomicChar E g), RingHom.mem_range.2 ⟨_, rfl⟩⟩
  have hne : ∀ g, e g ≠ 0 := fun g h => by
    have h0 : rs E (integralCyclotomicChar E g) = 0 := congrArg Subtype.val h
    have h1 : rs E (integralCyclotomicChar E g) * rs E (integralCyclotomicChar E g⁻¹) = 1 := by
      rw [← map_mul, ← df3.integralCyclotomicChar_mul, mul_inv_cancel, df3.integralCyclotomicChar_one, map_one]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact ⟨{
    k := K
    ι := K.subtype
    rng := by
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    ρ := ρ
    ρ_eq := hρ
    e := e
    e_eq := fun g => rfl
    a := fun g => cnS (ρ g)
    a' := fun g => (cnS (ρ g)).trans (LinearEquiv.smulOfNeZero K _ (e g) (hne g))
    B := LinearMap.mk₂ K (fun X Y : sl2 K => (X.1 * Y.1).trace)
      (fun X X' Y => by simp [Matrix.add_mul, Matrix.trace_add])
      (fun c X Y => by simp [Matrix.smul_mul, Matrix.trace_smul])
      (fun X Y Y' => by simp [Matrix.mul_add, Matrix.trace_add])
      (fun c X Y => by simp [Matrix.mul_smul, Matrix.trace_smul])
    B_eq := fun _ _ => rfl
    inn := fun g _ X => rfl
    tw := fun g _ X => rfl }⟩

section alg
variable {k : Type} [Field k]
lemma hasDistinctEigenvalues_inv {x : GL (Fin 2) k} (h : HasDistinctEigenvalues x) : HasDistinctEigenvalues x⁻¹ := by
  have hd : x.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit |>.ne_zero
  intro e
  apply h
  have hi : x⁻¹.val = x.val.det⁻¹ • x.val.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hi] at e
  simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul] at e hd ⊢
  simp at e
  field_simp at e
  linear_combination e

def evE (h2 : (2 : k) ≠ 0) (M : GL (Fin 2) k) : sl2 k :=
  ⟨M.val - (M.val.trace / 2) • 1, mem_sl.2 (by simp [Matrix.trace_sub, Matrix.trace_smul]; field_simp; ring)⟩

lemma comm_ev (h2 : (2 : k) ≠ 0) (M : GL (Fin 2) k) (hM : HasDistinctEigenvalues M) (X : sl2 k) (hc : M.val * X.1 = X.1 * M.val) :
    ∃ t : k, X = t • evE h2 M := by
  have tX : X.1 1 1 = -X.1 0 0 := by
    have := mem_sl.1 X.2
    simp only [Matrix.trace_fin_two] at this
    linear_combination this
  have e00 := congrFun (congrFun hc 0) 0
  have e01 := congrFun (congrFun hc 0) 1
  have e10 := congrFun (congrFun hc 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, tX] at e00 e01 e10
  set A := M.val 0 0 with hA
  set B := M.val 0 1 with hB
  set C := M.val 1 0 with hC
  set Dd := M.val 1 1 with hDd
  set x := X.1 0 0
  set y := X.1 0 1
  set z := X.1 1 0
  have hd : (A - Dd) ^ 2 + 4 * B * C ≠ 0 := fun e => hM (by
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, ← hA, ← hB, ← hC, ← hDd]
    linear_combination e)
  set u := 2 * ((A - Dd) * x + 2 * B * z)
  set δ := (A - Dd) ^ 2 + 4 * B * C
  have k1 : u * (A - Dd) = 2 * x * δ := by simp only [u, δ]; linear_combination (-4 * B) * e10
  have k2 : u * B = y * δ := by simp only [u, δ]; linear_combination (-(A - Dd)) * e01 + 4 * B * e00
  have k3 : u * C = z * δ := by simp only [u, δ]; linear_combination (A - Dd) * e10
  have m1 : u / δ * (A - Dd) = 2 * x := by rw [div_mul_eq_mul_div, k1]; field_simp
  have m2 : u / δ * B = y := by rw [div_mul_eq_mul_div, k2]; field_simp
  have m3 : u / δ * C = z := by rw [div_mul_eq_mul_div, k3]; field_simp
  obtain ⟨c, hc2⟩ : ∃ c, c = M.val.trace / 2 := ⟨_, rfl⟩
  have hc3 : 2 * c = A + Dd := by rw [hc2, Matrix.trace_fin_two]; field_simp; rfl
  refine ⟨u / δ, Subtype.ext ?_⟩
  have ev : (evE h2 M).1 = M.val - c • 1 := by rw [hc2]; rfl
  ext i j
  rw [Submodule.coe_smul, ev]
  fin_cases i <;> fin_cases j <;> simp
  · apply mul_left_cancel₀ h2
    linear_combination (-1) * m1 + (u / δ) * hc3
  · exact m2.symm
  · exact m3.symm
  · rw [tX]
    apply mul_left_cancel₀ h2
    linear_combination m1 + (u / δ) * hc3
end alg
end DerivedPatching.AdjointTraceZeroCM
end
end
