import Gln.AnabelianGeometry.Foundations.Adeles.RealPlaces.ExtensionExists
noncomputable section
open Classical WittVector
namespace PadicSections.G.FunctionFieldLanglands.TestFunctionOrthogonality
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
abbrev J (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] : Ideal (WittVector p R) := RingHom.ker (truncate (p := p) (R := R) 2)
theorem sub_mem {x y : WittVector p R} : x - y ∈ J p R ↔ ∀ i < 2, x.coeff i = y.coeff i := by
  rw [RingHom.sub_mem_ker_iff]
  exact ⟨fun h i hi => by simpa using congrArg (fun z => z.coeff ⟨i, hi⟩) h, fun h => TruncatedWittVector.ext fun i => by simpa using h i i.2⟩
theorem map_mem (f : R →+* S) {x : WittVector p R} (h : x ∈ J p R) : map f x ∈ J p S := by
  rw [mem_ker_truncate] at h ⊢
  intro i hi; rw [map_coeff, h i hi, map_zero]
theorem of_map_mem (f : R →+* S) (hf : Function.Injective f) {x : WittVector p R} (h : map f x ∈ J p S) : x ∈ J p R := by
  rw [mem_ker_truncate] at h ⊢
  intro i hi; exact hf (by rw [← map_coeff, h i hi, map_zero])
def Y (p : ℕ) [Fact p.Prime] (a b : R) : WittVector p R := teichmuller p a + verschiebung (teichmuller p b)
theorem map_Y (f : R →+* S) (a b : R) : map f (Y p a b) = Y p (f a) (f b) := by simp [Y]
def cc (p : ℕ) [Fact p.Prime] (a f : R) : R := (teichmuller p (a ^ p) - teichmuller p a - teichmuller p f).coeff 1
theorem map_cc (φ : R →+* S) (a f : R) : φ (cc p a f) = cc p (φ a) (φ f) := by simp [cc, ← map_coeff]
theorem c0 (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := map_sub constantCoeff x y
theorem Y0 (a b : R) : (Y p a b).coeff 0 = a := by simp [Y, add_coeff_zero]
theorem artinSchreierWitt_sub_teichmuller_mem {a b f : R} (h0 : a ^ p - a = f) (h1 : b ^ p - b = - cc p a f) : Y p (a ^ p) (b ^ p) - Y p a b - teichmuller p f ∈ J p R := by
  set A := teichmuller p (a ^ p) - teichmuller p a - teichmuller p f with hA
  have e : A = verschiebung (A.shift 1) := eq_iterate_verschiebung (n := 1) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [hA, c0, c0]; simp only [teichmuller_coeff_zero]; rw [h0, sub_self]
  have : Y p (a ^ p) (b ^ p) - Y p a b - teichmuller p f = verschiebung (A.shift 1 + (teichmuller p (b ^ p) - teichmuller p b)) := by
    rw [map_add, ← e, map_sub, hA, Y, Y]; ring
  rw [this, mem_ker_truncate]
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · rw [verschiebung_coeff_add_one, add_coeff_zero, c0]
    simp only [teichmuller_coeff_zero]; rw [h1]; exact add_neg_cancel _
theorem teichmuller_telescoping_mem [CharP R p] {a b f : R} (h0 : a ^ p - a = f) (h1 : b ^ p - b = - cc p a f) (N : ℕ) :
    Y p (a ^ p ^ N) (b ^ p ^ N) - Y p a b - ∑ i ∈ Finset.range N, teichmuller p (f ^ p ^ i) ∈ J p R := by
  induction N with
  | zero => simp
  | succ N ih =>
    have := map_mem (iterateFrobenius R p N) (artinSchreierWitt_sub_teichmuller_mem h0 h1)
    simp only [map_sub, map_Y, map_teichmuller, iterateFrobenius_def, ← pow_mul, ← pow_succ'] at this
    rw [Finset.sum_range_succ]
    convert (J p R).add_mem ih this using 1; ring
theorem fixed [CharP R p] {a b a' b' f : R} (h0 : a ^ p - a = f) (h1 : b ^ p - b = - cc p a f) (h0' : a' ^ p - a' = f) (h1' : b' ^ p - b' = - cc p a' f) :
    ∀ i < 2, (Y p a' b' - Y p a b).coeff i ^ p = (Y p a' b' - Y p a b).coeff i := by
  have : map (_root_.frobenius R p) (Y p a' b' - Y p a b) - (Y p a' b' - Y p a b) ∈ J p R := by
    simp only [map_sub, map_Y, frobenius_def]
    convert (J p R).sub_mem (artinSchreierWitt_sub_teichmuller_mem h0' h1') (artinSchreierWitt_sub_teichmuller_mem h0 h1) using 1; ring
  intro i hi
  simpa [frobenius_def, -map_sub] using sub_mem.1 this i hi

theorem exists_char (k F : Type) [Field k] [CharP k p] [Field F] [IsAlgClosed F] [CharZero F] :
    ∃ χ : AddChar (WittVector p k) F, (∀ w ∈ J p k, χ w = 1) ∧ χ p ≠ 1 := by
  have : NeZero (p : F) := ⟨Nat.cast_ne_zero.2 hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F p
  have hu := hζ.isUnit_unit hp.out.ne_zero
  obtain ⟨f, hf⟩ := HilbertFormsSmallSlope.ExtensionExists₂.factor (K := Fˣ) (fun x n hn => by
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : F) hn
      exact ⟨Units.mk0 y (by rintro rfl; rw [zero_pow hn.ne'] at hy; exact x.ne_zero hy.symm), Units.ext (by simpa)⟩)
    (zpowersHom (Multiplicative (TruncatedWittVector p 2 k)) (Multiplicative.ofAdd (truncate 2 (p : WittVector p k))))
    (zpowersHom Fˣ (hζ.isUnit hp.out.ne_zero).unit) (fun n hn => by
      rw [zpowersHom_apply, hu.zpow_eq_one_iff_dvd, ← CharP.intCast_eq_zero_iff k p]
      have h1 : ((n.toAdd : ℤ) : WittVector p k) * p ∈ J p k := by
        rw [RingHom.mem_ker, ← zsmul_eq_mul, map_zsmul]; exact hn
      have h2 := (mem_ker_truncate _ _).1 h1 1 (by norm_num)
      rw [mul_charP_coeff_succ] at h2
      have h3 := eq_zero_of_pow_eq_zero h2
      rwa [← constantCoeff_apply, map_intCast] at h3)
  refine ⟨⟨fun w => f (Multiplicative.ofAdd (truncate 2 w)), by simp, fun a b => by simp [ofAdd_add]⟩, fun w hw => ?_, fun h => ?_⟩
  · show (f (Multiplicative.ofAdd (truncate 2 w)) : F) = 1
    rw [show truncate 2 w = 0 from hw]; simp
  · have := congrArg Units.val (hf (Multiplicative.ofAdd 1))
    simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one, IsUnit.unit_spec] at this
    exact hζ.ne_one hp.out.one_lt (this.symm.trans h)

section
variable {k F : Type} [Field k] [CharP k p] [Field F] {χ : AddChar (WittVector p k) F} (hχ : ∀ w ∈ J p k, χ w = 1)
include hχ
omit [CharP k p] in
theorem congr {x y : WittVector p k} (h : x - y ∈ J p k) : χ x = χ y := by
  rw [← sub_add_cancel x y, AddChar.map_add_eq_mul, hχ _ h, one_mul]
theorem congr_p {x y : WittVector p k} (h : x.coeff 0 = y.coeff 0) : χ (p * x) = χ (p * y) := by
  refine congr hχ (sub_mem.2 fun i hi => ?_)
  rw [mul_comm, mul_comm _ y]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [mul_charP_coeff_zero]
  · rw [mul_charP_coeff_succ, mul_charP_coeff_succ, h]
theorem sq_smul (w : WittVector p k) : χ ((p ^ 2) • w) = 1 := by
  refine hχ _ ((mem_ker_truncate _ _).2 fun i hi => ?_)
  rw [nsmul_eq_mul, mul_comm, Nat.cast_pow, mul_pow_charP_coeff_zero _ hi]

theorem orth (h1 : χ p ≠ 1) (Φ : Subfield k) [Fintype Φ] {N : ℕ} (hN : 1 ≤ N) (hc : Fintype.card Φ = p ^ N) (a : Φ) :
    ∑ x : Φ, χ (p * ∑ i ∈ Finset.range N, teichmuller p (((x * a : Φ) : k) ^ p ^ i)) = if a = 0 then (p : F) ^ N else 0 := by
  have hp0 := hp.out.pos
  have hco : ∀ x : k, (∑ i ∈ Finset.range N, teichmuller p (x ^ p ^ i)).coeff 0 = ∑ i ∈ Finset.range N, x ^ p ^ i := fun x => by
    rw [← constantCoeff_apply, map_sum]; rfl
  let ψ : AddChar Φ F := ⟨fun x => χ (p * ∑ i ∈ Finset.range N, teichmuller p ((x : k) ^ p ^ i)),
    by rw [congr_p hχ (y := 0) (by rw [hco]; simp [hp0.ne'])]; simp,
    fun x y => by
      rw [← AddChar.map_add_eq_mul, ← mul_add]
      exact congr_p hχ (by rw [add_coeff_zero, hco, hco, hco]; simp [add_pow_char_pow, Finset.sum_add_distrib])⟩
  have hψ : ψ ≠ 1 := by
    let P : Polynomial Φ := ∑ i ∈ Finset.range N, Polynomial.X ^ p ^ i
    have hP : P ≠ 0 := by
      intro h
      have := congrArg (fun P => P.coeff 1) h
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single 0] at this
      · simp at this
      · intro i _ hi; exact if_neg (Nat.one_lt_pow hi hp.out.one_lt).ne
      · simp; omega
    obtain ⟨x, hx⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card P hP (by
      rw [Cardinal.mk_fintype, hc, Nat.cast_lt]
      refine (Polynomial.natDegree_sum_le_of_forall_le (n := p ^ (N - 1)) _ _ fun i hi => ?_).trans_lt (Nat.pow_lt_pow_right hp.out.one_lt (by omega))
      rw [Polynomial.natDegree_X_pow]; exact Nat.pow_le_pow_right hp0 (by have := Finset.mem_range.1 hi; omega))
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X] at hx
    set c := ∑ i ∈ Finset.range N, x ^ p ^ i with hcc
    have hcp : c ^ p = c := by
      have e := Finset.sum_range_succ' (fun i => x ^ p ^ i) N
      rw [Finset.sum_range_succ, ← hc, FiniteField.pow_card, pow_zero, pow_one, add_left_inj] at e
      rw [hcc, sum_pow_char]; simp only [← pow_mul, ← pow_succ]; exact e.symm
    have hci : ∀ i, c ^ p ^ i = c := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, pow_mul, ih, hcp]
    intro h
    apply h1
    have h2 : ψ (x / c) = 1 := by rw [h]; rfl
    rw [← h2, ← mul_one (p : WittVector p k)]
    refine congr_p hχ ?_
    rw [hco, one_coeff_zero]
    have : ∑ i ∈ Finset.range N, (x / c) ^ p ^ i = 1 := by simp only [div_pow, hci, ← Finset.sum_div]; exact div_self hx
    exact_mod_cast (congrArg Subtype.val this).symm
  have := AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one hψ)
  rw [hc] at this
  simpa [ψ, -Subfield.coe_mul, -MulMemClass.coe_mul, -map_pow] using this
end
end PadicSections.G.FunctionFieldLanglands.TestFunctionOrthogonality
