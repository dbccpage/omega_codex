import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnitResidues
section
open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (IsValuationRingOf normOfPlaceUnder)
noncomputable section
namespace TotallyRealModularity.P.H
variable {l : ℕ} {P : Ideal Zb}

theorem nat_notin (hP : P.IsMaximal) (hp : l.Prime) (hl : (l : Zb) ∈ P) {c : ℕ} (hc : ¬ l ∣ c) : (c : Zb) ∉ P := fun hcP => by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hc)
  have e' : (a : Zb) * (l : Zb) + (b : Zb) * (c : Zb) = 1 := by exact_mod_cast congrArg (Int.cast (R := Zb)) e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ P.add_mem (P.mul_mem_left _ hl) (P.mul_mem_left _ hcP)))

theorem q_dvd {F : Fld} (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hp : l.Prime) (hl : (l : Zb) ∈ P) :
    l ∣ normOfPlaceUnder F P ∧ normOfPlaceUnder F P ≠ 0 := by
  have : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hF }
  have := hP.isPrime
  have : Fact l.Prime := ⟨hp⟩
  have e : normOfPlaceUnder F P = Ideal.absNorm (P.under (𝓞 F)) := rfl
  have hm' : (l : 𝓞 F) ∈ P.under (𝓞 F) := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hl
  have n0 : Ideal.absNorm (Ideal.span {(l : 𝓞 F)}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have le : P.under (𝓞 F) ≥ Ideal.span {(l : 𝓞 F)} := (Ideal.span_singleton_le_iff_mem _).2 hm'
  refine ⟨?_, fun h => n0 (Nat.eq_zero_of_zero_dvd (by
    have := Ideal.absNorm_dvd_absNorm_of_le le; rwa [← e, h] at this))⟩
  have ne : (1 : 𝓞 F ⧸ P.under (𝓞 F)) ≠ 0 := fun h => (inferInstance : (P.under (𝓞 F)).IsPrime).ne_top
    ((Ideal.eq_top_iff_one _).2 (Ideal.Quotient.eq_zero_iff_mem.1 (by simp at h)))
  have z : l • (1 : 𝓞 F ⧸ P.under (𝓞 F)) = 0 := by
    rw [nsmul_one, ← map_natCast (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hm'
  have := addOrderOf_dvd_natCard (1 : 𝓞 F ⧸ P.under (𝓞 F))
  rwa [addOrderOf_eq_prime z ne] at this

theorem ord_dvd {q d m : ℕ} (hq : 1 < q) (h : q ^ d - 1 ∣ q ^ m - 1) : d ∣ m := by
  have e := Nat.pow_sub_one_gcd_pow_sub_one q d m
  rw [Nat.gcd_eq_left h] at e
  have e2 : q ^ d = q ^ (Nat.gcd d m) := by
    have h1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ q ^ Nat.gcd d m := Nat.one_le_pow _ _ (by omega)
    omega
  have := Nat.pow_right_injective (by omega : 2 ≤ q) e2
  rw [this]; exact Nat.gcd_dvd_right _ _

theorem frob_pow {F : Fld} {φ : G} (hD : φ ∈ Dec P) (h : IsFrob F P φ) (m : ℕ) (x : Zb) :
    φ ^ m • x - x ^ (normOfPlaceUnder F P ^ m) ∈ P := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hm : φ ^ m ∈ Dec P := pow_mem hD m
    have a : φ ^ m • (φ • x - x ^ normOfPlaceUnder F P) ∈ P := by
      have := Ideal.smul_mem_pointwise_smul (φ ^ m) _ P (h.2 x)
      rwa [show φ ^ m • P = P from hm] at this
    have b : (φ ^ m • x) ^ normOfPlaceUnder F P - (x ^ normOfPlaceUnder F P ^ m) ^ normOfPlaceUnder F P ∈ P :=
      Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (ih x)
    rw [smul_sub, smul_pow'] at a
    have := P.add_mem a b
    rw [pow_succ, mul_smul, pow_succ (normOfPlaceUnder F P), pow_mul]
    convert this using 1
    ring

theorem kill {F : Fld} (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hp : l.Prime) (hl : (l : Zb) ∈ P)
    (ll : 1 < l) (μ : G → ZMod l) (hμ : ∀ a ∈ loc F P, ∀ b ∈ loc F P, μ (a * b) = μ a * μ b)
    {N₁ : Fld} (hN₁ : FiniteDimensional ℚ N₁) (h1 : ∀ g ∈ loc F P ⊓ Gal N₁, μ g = 1)
    (hi : ∀ g ∈ Ine P ⊓ Gal F, μ g = 1) (h0 : ∀ g ∈ loc F P, μ g ≠ 0) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧ ∀ g ∈ loc F P ⊓ Gal N, μ g = 1 := by
  have : Fact l.Prime := ⟨hp⟩
  obtain ⟨qd, q0⟩ := q_dvd (F := F) hF hP hp hl
  set q := normOfPlaceUnder F P with hq
  have q1 : 1 < q := lt_of_lt_of_le ll (Nat.le_of_dvd (Nat.pos_of_ne_zero q0) qd)
  set n := q ^ (l - 1) - 1 with hn
  have big : 1 < q ^ (l - 1) := Nat.one_lt_pow (by omega) q1
  have n0 : 0 < n := by omega
  have nl : ¬ l ∣ n := fun d => by
    have d2 : l ∣ q ^ (l - 1) := qd.trans (dvd_pow_self _ (by omega))
    have := (Nat.dvd_sub_iff_right big.le d2).1 d
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have fN : FiniteDimensional ℚ (cyc n) := fd_cyc n0
  refine ⟨cyc n, fN, fun P' hP' hl' g hg => mem_Gal_cyc.2 fun z hz => ?_, fun g hg => ?_⟩
  · have := hP'.isPrime
    let y : Zb := ⟨z, IsIntegral.of_pow n0 (hz ▸ isIntegral_one)⟩
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) (nat_notin hP' hp hl' nl)
      (NumberField.RingOfIntegers.ext hz) hg)
  obtain ⟨hgl, hgN⟩ := Subgroup.mem_inf.1 hg
  have hI := EllipticTateModule.ine
  obtain ⟨φ, hφ⟩ := hI.2.2.1 F P hF hP
  have fS : FiniteDimensional ℚ ↥(cyc n ⊔ N₁) := inferInstance
  obtain ⟨hφl, hd⟩ := hI.2.2.2 F (cyc n ⊔ N₁) P φ hF fS hP hφ
  obtain ⟨m, i, h, hiF, hh, rfl⟩ := hd g hgl
  obtain ⟨hh1, hh2⟩ := mem_Gal_sup.1 hh
  have il : i ∈ loc F P := ⟨Ine_le_Dec P hiF.1, hiF.2⟩
  have pl : φ ^ m ∈ loc F P := pow_mem hφl m
  have hl' : h ∈ loc F P := by
    have := mul_mem (inv_mem (mul_mem pl il)) hgl
    rwa [inv_mul_cancel_left] at this
  have mp : ∀ k : ℕ, μ (φ ^ k) = μ φ ^ k := fun k => by
    induction k with
    | zero => simpa using (by simpa using hi 1 (one_mem _) : μ 1 = 1)
    | succ k ih => rw [pow_succ, hμ _ (pow_mem hφl k) _ hφl, ih, pow_succ]
  rw [hμ _ (mul_mem pl il) _ hl', hμ _ pl _ il, hi i hiF, h1 h (Subgroup.mem_inf.2 ⟨hl', hh2⟩), mul_one, mul_one, mp]
  have : NeZero n := ⟨n0.ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  let x : Zb := ⟨ξ, IsIntegral.of_pow n0 (hξ.pow_eq_one ▸ isIntegral_one)⟩
  have xn : x ^ n = 1 := NumberField.RingOfIntegers.ext hξ.pow_eq_one
  have fix : (φ ^ m * i) • x = x := by
    have e1 : (φ ^ m * i * h) ξ = ξ := mem_Gal_cyc.1 hgN ξ hξ.pow_eq_one
    have e2 : h ξ = ξ := mem_Gal_cyc.1 hh1 ξ hξ.pow_eq_one
    have e3 : (φ ^ m * i) ξ = ξ := by
      rw [AlgEquiv.mul_apply, e2] at e1; exact e1
    exact NumberField.RingOfIntegers.ext e3
  have a : φ ^ m • (i • x - x) ∈ P := by
    have := Ideal.smul_mem_pointwise_smul (φ ^ m) _ P (hiF.1 x)
    rwa [show φ ^ m • P = P from pow_mem hφl.1 m] at this
  have b := frob_pow hφl.1 hφ m x
  have c : x - x ^ (q ^ m) ∈ P := by
    have := P.add_mem a b
    rw [smul_sub, ← mul_smul, fix] at this
    convert this using 1
    ring
  have := hP.isPrime
  have xP : x ∉ P := fun h' => hP.ne_top ((Ideal.eq_top_iff_one _).2 (xn ▸ P.pow_mem_of_mem h' n n0))
  have e : x ^ (q ^ m) = x := kummer_eq (nat_notin hP hp hl nl) xP
    (by rw [← pow_mul, mul_comm, pow_mul, xn, one_pow]) (by
      have := P.neg_mem c; rwa [neg_sub] at this)
  have e' : ξ ^ (q ^ m) = ξ := congrArg (fun t : Zb => (t : Qb)) e
  have e'' : ξ ^ (q ^ m - 1) = 1 := by
    have p1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
    have : ξ ^ (q ^ m - 1) * ξ = 1 * ξ := by rw [← pow_succ, Nat.sub_add_cancel p1, e', one_mul]
    exact mul_right_cancel₀ (hξ.ne_zero n0.ne') this
  obtain ⟨k, rfl⟩ := ord_dvd q1 (hξ.dvd_of_pow_eq_one _ e'')
  rw [pow_mul, ZMod.pow_card_sub_one_eq_one (h0 φ hφl), one_pow]
end TotallyRealModularity.P.H
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.P
namespace H
variable {K : Type} [Field K]

theorem e00 (A B : Matrix (Fin 2) (Fin 2) K) : (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem e01 (A B : Matrix (Fin 2) (Fin 2) K) : (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem e11 {A B : Matrix (Fin 2) (Fin 2) K} (a : A 1 0 = 0) : (A * B) 1 1 = A 1 1 * B 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, a]

theorem alg {ν α e β B c : K} (h0 : ν ≠ 0) (h1 : α ≠ 0) (h : e * β + B * ν = α * c + β) :
    (α * ν)⁻¹ * B = ν⁻¹ * ν⁻¹ * c + (1 - e) * (β * ν⁻¹ * (α * ν)⁻¹) := by
  have eB : B = (α * c + β - e * β) * ν⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ h0]; linear_combination h
  rw [eB]; field_simp; ring
end H
open H

theorem shapeO (u : Unr) : TotallyRealModularity.ShapeO := by
  intro l _ F P r l2 hF hP hl hD hfz hdet hord
  obtain ⟨X, h10, h11, φ, hφ, hφ2⟩ := hord
  have hp : l.Prime := Fact.out
  obtain ⟨hr, N₁, hN₁, ht⟩ := hfz
  set R : G → GL (Fin 2) (ZMod l) := fun g => X * r g * X⁻¹ with hR
  have h10' : ∀ g ∈ loc F P, (R g).val 1 0 = 0 := h10
  have Rm : ∀ a ∈ loc F P, ∀ b ∈ loc F P, R (a * b) = R a * R b := fun a ha b hb => by
    simp only [hR, hr a ha b hb]; group
  have Rv : ∀ a ∈ loc F P, ∀ b ∈ loc F P, (R (a * b)).val = (R a).val * (R b).val := fun a ha b hb => by
    rw [Rm a ha b hb, Units.val_mul]
  have R1 : ∀ g ∈ loc F P ⊓ Gal N₁, R g = 1 := fun g hg => by simp [hR, ht g hg]
  have Rd : ∀ g ∈ loc F P, (R g).val 0 0 * (R g).val 1 1 = eb l g := fun g hg => by
    have e : ((R g).val).det = (r g).val.det := by
      simp only [hR, Units.val_mul]
      exact Matrix.det_units_conj X (r g).val
    rw [← hdet g hg, ← e, Matrix.det_fin_two, h10' g hg, mul_zero, sub_zero]
  have eb0 : ∀ g, eb l g ≠ 0 := fun g => Units.ne_zero _
  have l1 : (1 : G) ∈ loc F P := one_mem _
  have ReciprocityTheoremAssembly : R 1 = 1 := R1 1 (one_mem _)
  set m : G → ZMod l := fun g => (R g).val 1 1 with hm
  set a : G → ZMod l := fun g => (R g).val 0 0 with ha
  set b : G → ZMod l := fun g => (R g).val 0 1 with hb
  have mm : ∀ x ∈ loc F P, ∀ y ∈ loc F P, m (x * y) = m x * m y := fun x hx y hy => by
    simp only [hm, Rv x hx y hy]; exact e11 (h10' x hx)
  have aa : ∀ x ∈ loc F P, ∀ y ∈ loc F P, a (x * y) = a x * a y := fun x hx y hy => by
    simp only [ha, Rv x hx y hy, e00, h10' y hy, mul_zero, add_zero]
  have bb : ∀ x ∈ loc F P, ∀ y ∈ loc F P, b (x * y) = a x * b y + b x * m y := fun x hx y hy => by
    simp only [hb, ha, hm, Rv x hx y hy]; exact e01 _ _
  have am : ∀ g ∈ loc F P, a g * m g = eb l g := Rd
  have m0 : ∀ g ∈ loc F P, m g ≠ 0 := fun g hg h => eb0 g (by rw [← am g hg, h, mul_zero])
  have a0 : ∀ g ∈ loc F P, a g ≠ 0 := fun g hg h => eb0 g (by rw [← am g hg, h, zero_mul])
  have m1 : m 1 = 1 := by simp [hm, ReciprocityTheoremAssembly]
  have ebm : ∀ x ∈ loc F P, ∀ y ∈ loc F P, eb l (x * y) = eb l x * eb l y := fun x hx y hy => by
    rw [← am _ (mul_mem hx hy), ← am x hx, ← am y hy, aa x hx y hy, mm x hx y hy]; ring
  obtain ⟨N, fN, uN, kN⟩ := kill hF hP hp hl hp.one_lt m mm hN₁
    (fun g hg => by simp [hm, R1 g hg]) h11 m0
  let H : Subgroup G :=
    { carrier := {g | g ∈ loc F P ∧ m g = 1}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by rw [mm x hx.1 y hy.1, hx.2, hy.2, one_mul]⟩
      one_mem' := ⟨l1, m1⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by
        have := mm x⁻¹ (inv_mem hx.1) x hx.1
        rwa [inv_mul_cancel, m1, hx.2, mul_one, eq_comm] at this⟩ }
  have memH : ∀ g, g ∈ H ↔ g ∈ loc F P ∧ m g = 1 := fun g => Iff.rfl
  have HI : Ine P ≤ H := fun i hi => by
    have hF' : i ∈ Gal F := hD (Ine_le_Dec P hi)
    exact ⟨⟨Ine_le_Dec P hi, hF'⟩, h11 i ⟨hi, hF'⟩⟩
  have aH : ∀ g ∈ H, a g = eb l g := fun g hg => by rw [← am g hg.1, hg.2, mul_one]
  have hbc : ∀ g ∈ H, ∀ h ∈ H, b (g * h) = b g + eb l g * b h := fun g hg h hh => by
    rw [bb g hg.1 h hh.1, hh.2, aH g hg, mul_one, add_comm]
  have hk : ∀ g ∈ H ⊓ Gal N₁, b g = 0 := fun g hg => by
    have : R g = 1 := R1 g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1.1, (Subgroup.mem_inf.1 hg).2⟩)
    simp [hb, this]
  have ν0 := m0 φ hφ
  have α0 := a0 φ hφ
  have φi : φ⁻¹ ∈ loc F P := inv_mem hφ
  have ebi : eb l φ⁻¹ = (eb l φ)⁻¹ := by
    have := ebm φ⁻¹ φi φ hφ
    have e1 : eb l 1 = 1 := by rw [← am 1 l1, m1, mul_one]; simp [ha, ReciprocityTheoremAssembly]
    rw [inv_mul_cancel, e1] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  have hn : ∀ h ∈ H, φ⁻¹⁻¹ * h * φ⁻¹ ∈ H ∧ eb l φ⁻¹ * b (φ⁻¹⁻¹ * h * φ⁻¹) =
      (m φ)⁻¹ * (m φ)⁻¹ * b h + (1 - eb l h) * (b φ * (m φ)⁻¹ * (eb l φ)⁻¹) := fun h hh => by
    rw [inv_inv]
    set h' := φ * h * φ⁻¹ with hh'
    have l' : h' ∈ loc F P := mul_mem (mul_mem hφ hh.1) φi
    have e : h' * φ = φ * h := by simp [hh']
    have em := congrArg m e
    rw [mm _ l' _ hφ, mm _ hφ _ hh.1, hh.2, mul_one] at em
    have m' : m h' = 1 := mul_right_cancel₀ ν0 (by rw [em, one_mul])
    have H' : h' ∈ H := ⟨l', m'⟩
    have ee := congrArg (eb l) e
    rw [ebm _ l' _ hφ, ebm _ hφ _ hh.1, mul_comm] at ee
    have e' : eb l h' = eb l h := mul_left_cancel₀ (eb0 φ) ee
    have eb' := congrArg b e
    rw [bb _ l' _ hφ, bb _ hφ _ hh.1, hh.2, mul_one, aH _ H', e'] at eb'
    refine ⟨H', ?_⟩
    rw [ebi, ← am φ hφ]
    exact alg ν0 α0 eb'
  obtain ⟨O, hO⟩ := u.1 P hP
  obtain ⟨uU, uD, uV⟩ := u.2.1 P O hP hO
  have : NeZero l := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have t1 : (m φ)⁻¹ * (m φ)⁻¹ ≠ 1 := fun h => hφ2 (by
    have : m φ ^ 2 = 1 := by field_simp at h; exact h.symm
    exact this)
  obtain ⟨n, y, nl, hy, hv⟩ := core hO hP hl HI (uV l hp hl) hζ.pow_eq_one hN₁ hbc hk (ψ := φ⁻¹)
    (fun z => uD _ φi.1 z) t1 hn
  refine ⟨N, fN, uN, fun K hFK hK hIK hKN => ?_⟩
  have n0 : (n : ZMod l) ≠ 0 := fun h => nl ((ZMod.natCast_eq_zero_iff _ _).1 h)
  let D : GL (Fin 2) (ZMod l) := ⟨!![(n : ZMod l), 0; 0, 1], !![(n : ZMod l)⁻¹, 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [n0], by ext i j; fin_cases i <;> fin_cases j <;> simp [n0]⟩
  have inH : ∀ g ∈ loc K P, g ∈ H := fun g hg =>
    ⟨⟨hg.1, hD hg.1⟩, kN g (Subgroup.mem_inf.2 ⟨⟨hg.1, hD hg.1⟩, hKN hg⟩)⟩
  refine ⟨D * X, ζ, y, hζ, fun g hg => ?_, fun O' hO' => ?_, fun g hg => ⟨((n : ZMod l) * b g).val, hy g (inH g hg), ?_⟩⟩
  · rw [map_pow, hy g (inH g hg), mul_pow, zmodPow_pow_eq_one hζ.pow_eq_one, one_mul]
  · rw [uU O' hO']; exact (ValuationSubring.valuation_le_one_iff O _).1 hv
  · have gH := inH g hg
    have e : D * X * r g * (D * X)⁻¹ = D * R g * D⁻¹ := by simp only [hR]; group
    have hv' : (R g).val = !![eb l g, b g; 0, 1] := by
      rw [Matrix.eta_fin_two (R g).val]
      have e1 := aH g gH
      have e2 := gH.2
      have e3 := h10' g gH.1
      simp only [ha, hm] at e1 e2
      rw [e1, e2, e3]
    rw [e, Units.val_mul, Units.val_mul, hv', ZMod.natCast_zmod_val]
    show !![(n : ZMod l), 0; 0, 1] * _ * !![(n : ZMod l)⁻¹, 0; 0, 1] = _
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
end TotallyRealModularity.P
end
end
