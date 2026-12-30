import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.LatticesComplexStructure
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
open scoped NumberField TensorProduct Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Un
theorem lim {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A] {Λ : Set A}
    (hΛ : IsCompact Λ) (c : ℕ → A) (h : ∀ m n, 0 < m → 0 < n → ∃ y ∈ Λ, c (m * n) = c m + m • y) :
    ∃ w ∈ closure (Set.range c), ∀ m, 0 < m → ∃ y ∈ Λ, w = c m + m • y := by
  have cp : ∀ m : ℕ, IsCompact ((fun y => c m + m • y) '' Λ) := fun m => hΛ.image (by fun_prop)
  have ev : ∀ m, 0 < m → ∀ᶠ n in atTop, c n ! ∈ (fun y => c m + m • y) '' Λ := fun m hm => by
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨d, hd⟩ := Nat.dvd_factorial hm hn
    obtain ⟨y, hy, e⟩ := h m d hm (Nat.pos_of_mul_pos_left (hd ▸ n.factorial_pos))
    exact ⟨y, hy, by rw [hd, e]⟩
  obtain ⟨w, -, hw⟩ := (cp 1).exists_mapClusterPt (f := atTop) (u := fun n => c n !) (by
    rw [le_principal_iff]; exact ev 1 one_pos)
  refine ⟨w, isClosed_closure.mem_of_mapClusterPt hw (Eventually.of_forall fun n => subset_closure ⟨_, rfl⟩),
    fun m hm => ?_⟩
  obtain ⟨y, hy, e⟩ := (cp m).isClosed.mem_of_mapClusterPt hw (ev m hm)
  exact ⟨y, hy, e.symm⟩
theorem ratModInt_torsion_eq_zsmul {m : ℕ} (hm : 0 < m) {x : RatModInt} (h : m • x = 0) : ∃ i : ℤ, x = i • (((m : ℚ)⁻¹ : ℚ) : RatModInt) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨i, hi⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 (show ((m • r : ℚ) : RatModInt) = 0 from h)
  refine ⟨i, congrArg (fun q : ℚ => (q : RatModInt)) (?_ : r = i • (m : ℚ)⁻¹)⟩
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at hi ⊢
  rw [hi]; field_simp
theorem ratModInt_nsmul_inv {m : ℕ} (hm : 0 < m) : m • (((m : ℚ)⁻¹ : ℚ) : RatModInt) = 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (by positivity), AddCircle.coe_period]
theorem ratModInt_dvd_of_zsmul_inv_eq_zero {m : ℕ} (hm : 0 < m) {i : ℤ} (h : i • (((m : ℚ)⁻¹ : ℚ) : RatModInt) = 0) : (m : ℤ) ∣ i := by
  obtain ⟨l, hl⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 (show ((i • (m : ℚ)⁻¹ : ℚ) : RatModInt) = 0 from h)
  simp only [zsmul_eq_mul, mul_one] at hl
  refine ⟨l, ?_⟩
  have : (i : ℚ) = m * l := by rw [hl]; field_simp
  exact_mod_cast this
open Multiplicative in
theorem zeta_cmp (ζ ζ' : Multiplicative RatModInt →* ℂˣ) (h : Function.Injective ζ) {m : ℕ} (hm : 0 < m) :
    ∃ n : ℤ, ∀ x : RatModInt, m • x = 0 → ζ (ofAdd (n • x)) = ζ' (ofAdd x) := by
  have : NeZero m := ⟨hm.ne'⟩
  have pr : IsPrimitiveRoot (ζ (ofAdd (((m : ℚ)⁻¹ : ℚ) : RatModInt))) m := ⟨by
    rw [← map_pow, ← ofAdd_nsmul, ratModInt_nsmul_inv hm]; simp, fun l hl => by
    rw [← map_pow, ← ofAdd_nsmul, ← map_one ζ] at hl
    exact_mod_cast ratModInt_dvd_of_zsmul_inv_eq_zero hm (i := l) (by rw [natCast_zsmul]; exact h hl)⟩
  obtain ⟨n, -, hn⟩ := pr.eq_pow_of_mem_rootsOfUnity (ξ := ζ' (ofAdd (((m : ℚ)⁻¹ : ℚ) : RatModInt))) (by
    rw [mem_rootsOfUnity, ← map_pow, ← ofAdd_nsmul, ratModInt_nsmul_inv hm]; simp)
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := ratModInt_torsion_eq_zsmul hm hx
  rw [smul_comm, ofAdd_zsmul, ofAdd_zsmul i, map_zpow, map_zpow, ← hn, natCast_zsmul, ofAdd_nsmul, map_pow]
open Multiplicative Complex in
theorem ex_std {s : ℝ} (hs : s = 1 ∨ s = -1) : ∃ ζ : Multiplicative RatModInt →* ℂˣ, Function.Injective ζ ∧
    ∀ q : ℚ, (ζ (ofAdd (q : RatModInt)) : ℂ) = exp (2 * Real.pi * I * (s * q : ℝ)) := by
  let f : ℚ →+ Additive ℂˣ := AddMonoidHom.mk' (fun q => Additive.ofMul (Units.mk0 (exp (2 * Real.pi * I * (s * q : ℝ)))
    (exp_ne_zero _))) fun a b => by
      apply Additive.toMul.injective; ext; simp [← exp_add, mul_add]
  have k : ∀ q, f q = 0 ↔ q ∈ AddSubgroup.zmultiples (1 : ℚ) := fun q => by
    have : f q = 0 ↔ exp (2 * Real.pi * I * (s * q : ℝ)) = 1 := Units.ext_iff
    rw [this]
    constructor
    · intro e
      obtain ⟨m, hm⟩ := exp_eq (x := s * q) (y := 0) (by rw [e]; simp)
      rcases hs with rfl | rfl
      · exact ⟨m, by simp at hm ⊢; exact_mod_cast hm.symm⟩
      · exact ⟨-m, by
          have : (q : ℝ) = -m := by linarith
          simp; exact_mod_cast this.symm⟩
    · rintro ⟨m, rfl⟩
      rcases hs with rfl | rfl
      · simpa [mul_comm] using exp_int_mul_two_pi_mul_I m
      · simpa [mul_comm] using exp_int_mul_two_pi_mul_I (-m)
  refine ⟨AddMonoidHom.toMultiplicativeLeft (QuotientAddGroup.lift _ f fun q hq => (k q).2 hq), ?_, fun q => rfl⟩
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (toAdd x)
  obtain rfl : x = ofAdd (QuotientAddGroup.mk q) := by rw [hq]; rfl
  exact (QuotientAddGroup.eq_zero_iff _).2 ((k q).1 hx)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)
theorem ad_div {a : Ad k} (h : ∀ n : ℕ, 0 < n → ∃ r ∈ finiteIntegralAdeles k, a = n • r) : a = 0 := by
  refine FiniteAdeleRing.ext _ fun u => ?_
  by_contra c
  have p0 : 0 < Ideal.absNorm u.asIdeal := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)
  have p1 : Valued.v ((Ideal.absNorm u.asIdeal : ℕ) : Ew k u) < 1 := by
    rw [← map_natCast (algebraMap k (Ew k u)), v_alg, ← map_natCast (algebraMap (𝓞 k) k),
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  obtain ⟨n, hn⟩ := exists_pow_lt₀ p1 (Units.mk0 (Valued.v (a u)) ((Valuation.ne_zero_iff _).2 c))
  obtain ⟨r, hr, rfl⟩ := h _ (pow_pos p0 n)
  refine hn.not_ge ?_
  rw [Units.val_mk0, ← ev_apply, map_nsmul, nsmul_eq_mul, map_mul, Nat.cast_pow, map_pow]
  exact mul_le_of_le_one_right' (hr u)
namespace Bd
def ComapAdelicLattice : AddSubgroup (Ad k ⊗[k] B) := D.Λ.toAddSubgroup.comap b.eV.symm.toAddMonoidHom
theorem mem_comapAdelicLattice (y : D.V) : b.eV y ∈ ComapAdelicLattice b ↔ y ∈ D.Λ := by
  change b.eV.symm (b.eV y) ∈ D.Λ ↔ _; simp
theorem coe_comapAdelicLattice : (ComapAdelicLattice b : Set (Ad k ⊗[k] B)) = b.eV '' D.Λ := by
  ext x; constructor
  · intro h; exact ⟨b.eV.symm x, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; exact (mem_comapAdelicLattice b y).2 hy
theorem isOpen_comapAdelicLattice : IsOpen (ComapAdelicLattice b : Set (Ad k ⊗[k] B)) := by rw [coe_comapAdelicLattice]; exact b.Λ_open
theorem isCompact_comapAdelicLattice : IsCompact (ComapAdelicLattice b : Set (Ad k ⊗[k] B)) := by rw [coe_comapAdelicLattice]; exact b.Λ_cpt
theorem nsmul_cancel {n : ℕ} (hn : 0 < n) {x : Ad k ⊗[k] B} (h : n • x = 0) : x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul k] at h
  exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hn.ne')
theorem eq_zero_of_divisible_comapAdelicLattice {x : Ad k ⊗[k] B} (h : ∀ n : ℕ, 0 < n → ∃ y ∈ ComapAdelicLattice b, x = n • y) : x = 0 := by
  let e := Module.finBasis k B
  obtain ⟨M, hM, hMs⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (isCompact_comapAdelicLattice b)
  refine nsmul_cancel hM ((e.baseChange (Ad k)).ext_elem fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine ad_div fun n hn => ?_
  obtain ⟨y, hy, rfl⟩ := h n hn
  exact ⟨_, hMs y hy i, by rw [smul_comm, map_nsmul, Finsupp.smul_apply]⟩
def TransportedAdelicForm₂ : Ad k ⊗[k] B →+ Ad k ⊗[k] B →+ RatModInt := (D.ψ.comp b.eV.symm.toAddMonoidHom).compl₂ b.eV.symm.toAddMonoidHom
theorem Ps_def (x x') : TransportedAdelicForm₂ b x x' = D.ψ (b.eV.symm x) (b.eV.symm x') := rfl
theorem Ps_eq (x x') : TransportedAdelicForm₂ b x x' = b.χ (algebraMap k (Ad k) b.ξ * trA (dag B (adc C) x * x')) := by
  rw [Ps_def, b.ψ_eq]; simp
theorem Ps_adj (h x x' : Ad k ⊗[k] B) : TransportedAdelicForm₂ b (h * x) x' = TransportedAdelicForm₂ b x (dag B (adc C) h * x') := by
  simp [Ps_eq, adjointInvolution_mul, mul_assoc]
theorem adelicTrace_smul (a : Ad k) (y : Ad k ⊗[k] B) : trA (a • y) = a * trA y := by
  have : LinearMap.mulLeft (Ad k) (a • y) = a • LinearMap.mulLeft (Ad k) y := LinearMap.ext fun x => by simp
  simp [trA, this]
theorem adelicTrace_one_tmul (y : B) : trA ((1 : Ad k) ⊗ₜ[k] y) = algebraMap k _ (LinearMap.trace k B (LinearMap.mulLeft k y)) := by
  rw [← LinearMap.trace_baseChange, trA]
  congr 1
  ext x; simp
theorem Ps_zero {x x'} (h : x ∈ ComapAdelicLattice b) (h' : x' ∈ ComapAdelicLattice b) : TransportedAdelicForm₂ b x x' = 0 := (D.perf _).1 h _ h'
theorem mem_comapAdelicLattice_of_orthogonal {x : Ad k ⊗[k] B} (h : ∀ y : B, TransportedAdelicForm₂ b (1 ⊗ₜ y) x = 0) : x ∈ ComapAdelicLattice b := by
  refine (D.perf _).2 fun y' hy' => ?_
  obtain ⟨n, hn, hx⟩ := D.tors (b.eV.symm x)
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨y, hy⟩ := (dense_B (E := k) (B := B)).exists_mem_open ((isOpen_comapAdelicLattice b).preimage
    (continuous_sub_left ((n : k)⁻¹ • b.eV y'))) ⟨(n : k)⁻¹ • b.eV y', by simp⟩
  have e : b.eV y' = n • ((n : k)⁻¹ • b.eV y' - 1 ⊗ₜ y) + n • 1 ⊗ₜ y := by
    rw [← nsmul_add, sub_add_cancel, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have : TransportedAdelicForm₂ b (b.eV y') x = 0 := by
    rw [e, map_add, map_nsmul, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply,
      h, nsmul_zero, _root_.add_zero, ← map_nsmul]
    exact Ps_zero b hy (by rw [← map_nsmul] at hx; exact hx)
  rw [D.ψ_skew, neg_eq_zero]; simpa [Ps_def] using this
end Bd
open Multiplicative in
theorem ex_nu (ζ ζ' : Multiplicative RatModInt →* ℂˣ) (h : Function.Injective ζ) :
    ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k, ∀ a, ζ (ofAdd (b.χ (ν * a))) = ζ' (ofAdd (b.χ a)) := by
  classical
  choose! n hn using fun (m : ℕ) (hm : 0 < m) => zeta_cmp ζ ζ' h hm
  obtain ⟨ν, h1, h2⟩ := lim (hat_cpt (E := k)) (fun m => (n m : Ad k)) fun m l hm hl => by
    have e := h ((hn (m * l) (Nat.mul_pos hm hl) _ (by rw [mul_comm, mul_smul, ratModInt_nsmul_inv hm, smul_zero])).trans
      (hn m hm _ (ratModInt_nsmul_inv hm)).symm)
    obtain ⟨d, hd⟩ := ratModInt_dvd_of_zsmul_inv_eq_zero hm (i := n (m * l) - n m) (by rw [sub_smul, ofAdd.injective e, sub_self])
    exact ⟨d, intCast_mem (finiteIntegralAdeles k) d, by rw [sub_eq_iff_eq_add'.1 hd]; simp⟩
  refine ⟨ν, closure_mono ?_ h1, fun a => ?_⟩
  · rintro _ ⟨m, rfl⟩; exact intCast_mem (RingHom.range _) _
  obtain ⟨m, hm, ha⟩ := den_ad a
  obtain ⟨r, hr, rfl⟩ := h2 m hm
  rw [← hn m hm _ (by rw [← map_nsmul]; exact b.χ_int _ ha), add_mul, map_add, smul_mul_assoc, ← mul_smul_comm,
    b.χ_int _ (mul_mem (show r ∈ finiteIntegralAdeles k from hr) ha), _root_.add_zero, ← zsmul_eq_mul, map_zsmul]
end UnitaryShimuraModels.Un
