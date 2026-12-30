import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.GridSums
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.Valuations
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.NearbyMatrices
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.AdelicCompactOpens
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Dual
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing IsDedekindDomain
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
open ArtinAllFields ArtinAllFields.EF.Op ArtinAllFields.Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}

def xi (q : Dir K N N → ℚ) : SquareMatrix₁₃ N K := ∑ d, q d • single d.1 d.2.1 (integralBasis K d.2.2)

theorem xi_apply (q : Dir K N N → ℚ) (a b : Fin N) : xi q a b = ∑ i, q (a, b, i) • integralBasis K i := by
  simp only [xi, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Fintype.sum_prod_type, smul_ite, smul_zero, ite_and]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem xi_sub (q q' : Dir K N N → ℚ) : xi q' - xi q = xi (q' - q) := by
  simp only [xi, ← Finset.sum_sub_distrib, ← sub_smul, Pi.sub_apply]

theorem repr_xi (q : Dir K N N → ℚ) (a b : Fin N) (i) : (integralBasis K).repr (xi q a b) i = q (a, b, i) := by
  rw [xi_apply]; exact congrFun ((integralBasis K).repr_sum_self fun i => q (a, b, i)) i

theorem ev_alg (w : Pl K) (x : K) : ev w (algebraMap K (Af K) x) = algebraMap K (w.adicCompletion K) x := rfl

theorem pt_sub (𝔰 : Stage Q K F) (l ξ ξ' : SquareMatrix₁₃ N K) (a b : Fin N) :
    𝔰.pt l ξ' a b - 𝔰.pt l ξ a b = idem (wild 𝔰.j K) * (algebraMap K (Af K) (ξ'⁻¹ a b) - algebraMap K (Af K) (ξ⁻¹ a b)) := by
  simp only [Stage.pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]; ring

section
variable (𝔰 : Stage Q K F) {w : Pl K} (hw : (𝔰.j : 𝓞 K) ∈ w.asIdeal)
include hw

theorem not_wild_p : w ∉ wild p K := fun h =>
  not_mem_of_coprime ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 𝔰.coprime) hw h

theorem mem_wild_prime_mul : w ∈ wild (p * 𝔰.j) K := by
  show ((p * 𝔰.j : ℕ) : 𝓞 K) ∈ w.asIdeal
  rw [Nat.cast_mul]; exact w.asIdeal.mul_mem_left _ hw

theorem ev_pt (l ξ : SquareMatrix₁₃ N K) (a b : Fin N) : ev w (𝔰.pt l ξ a b) = algebraMap K (w.adicCompletion K) (ξ⁻¹ a b) := by
  have h1 := not_wild_p 𝔰 hw
  have h2 : w ∈ wild 𝔰.j K := hw
  have h3 := mem_wild_prime_mul 𝔰 hw
  simp only [Stage.pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_add, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, h1, h2,
    Set.mem_compl_iff, h3, not_true_eq_false, if_false, if_true, zero_mul, one_mul, zero_add, add_zero]
  rfl

theorem val_pt (l ξ : SquareMatrix₁₃ N K) (a b : Fin N) : ArtinSoluble.Z.K.Ad.val w (𝔰.pt l ξ a b) = w.valuation K (ξ⁻¹ a b) := by
  rw [ArtinSoluble.Z.K.Ad.val_eq, ev_pt 𝔰 hw, ArtinSoluble.Z.K.Ad.v_alg]

theorem val_pt_det (l ξ : SquareMatrix₁₃ N K) : ArtinSoluble.Z.K.Ad.val w (𝔰.pt l ξ).det = w.valuation K ξ⁻¹.det := by
  rw [ArtinSoluble.Z.K.Ad.val_eq]
  have h : ev w (𝔰.pt l ξ).det = algebraMap K (w.adicCompletion K) ξ⁻¹.det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    exact Matrix.ext fun a b => ev_pt 𝔰 hw l ξ a b
  rw [h, ArtinSoluble.Z.K.Ad.v_alg]

theorem val_pt_sub (l ξ ξ' : SquareMatrix₁₃ N K) (a b : Fin N) :
    ArtinSoluble.Z.K.Ad.val w (𝔰.pt l ξ' a b - 𝔰.pt l ξ a b) = w.valuation K ((ξ'⁻¹ - ξ⁻¹) a b) := by
  rw [ArtinSoluble.Z.K.Ad.val_eq, map_sub, ev_pt 𝔰 hw, ev_pt 𝔰 hw, ← map_sub, ArtinSoluble.Z.K.Ad.v_alg, Matrix.sub_apply]

end

theorem val_pt_sub_off (𝔰 : Stage Q K F) {w : Pl K} (hw : (𝔰.j : 𝓞 K) ∉ w.asIdeal) (l ξ ξ' : SquareMatrix₁₃ N K) (a b : Fin N) :
    ArtinSoluble.Z.K.Ad.val w (𝔰.pt l ξ' a b - 𝔰.pt l ξ a b) = 0 := by
  have h : w ∉ wild 𝔰.j K := hw
  rw [pt_sub, map_mul, ArtinSoluble.Z.K.Ad.val_eq (x := idem _), ArtinSoluble.Z.K.Ad.ev_idem, if_neg h, map_zero, zero_mul]

def fval (𝔰 : Stage Q K F) (Y : Set (Mat K N N)) (l : SquareMatrix₁₃ N K) (q : Dir K N N → ℚ) : ℂ_[p] :=
  if 𝔰.pt l (xi q) ∈ Y then
    (𝔰.j : ℂ_[p]) ^ ((N : ℤ) * padicValRat 𝔰.j (Algebra.norm ℚ (xi q).det)) * 𝔰.e (Algebra.trace ℚ K (xi q * l).trace) else 0

theorem zpow_mem_witt (𝔰 : Stage Q K F) (z : ℤ) : (𝔰.j : ℂ_[p]) ^ z ∈ ArtinSoluble.L.Op.Witt p := by
  obtain ⟨u, hu⟩ := ArtinSoluble.L.Op.Ker.isUnit_witt (p := p) 𝔰.coprime
  let φ : ArtinSoluble.L.Op.Witt p →* ℂ_[p] := (ArtinSoluble.L.Op.Witt p).subtype.toMonoidHom
  have h1 : ((Units.map φ u : ℂ_[p]ˣ) : ℂ_[p]) = 𝔰.j := by
    rw [Units.coe_map, hu]; simp [φ]
  rw [← h1, ← Units.val_zpow_eq_zpow_val, ← map_zpow, Units.coe_map]
  exact SetLike.coe_mem _

theorem fval_mem_witt (𝔰 : Stage Q K F) (Y : Set (Mat K N N)) (l : SquareMatrix₁₃ N K) (q : Dir K N N → ℚ) :
    fval 𝔰 Y l q ∈ ArtinSoluble.L.Op.Witt p := by
  unfold fval
  split_ifs
  · exact mul_mem (zpow_mem_witt 𝔰 _) (SetLike.coe_mem _)
  · exact zero_mem _

theorem core_uniform (𝔰 : Stage Q K F) {Y : Set (Mat K N N)} (h : Kron.IsTest (dom p 𝔰.j K N) Y) :
    ∃ m₀ : ℕ, (∀ l ξ : SquareMatrix₁₃ N K, 𝔰.pt l ξ ∈ Y → ξ.det ≠ 0 ∧
        ∀ w : Pl K, (𝔰.j : 𝓞 K) ∈ w.asIdeal → ∀ a b, w.valuation K ((𝔰.j : K) ^ m₀ * ξ a b) ≤ 1) ∧
      (∀ (l : SquareMatrix₁₃ N K) q, 𝔰.pt l (xi q) ∈ Y → ∀ d, JInt 𝔰.j 0 ((𝔰.j : ℚ) ^ m₀ * q d)) ∧
      ∀ m, m₀ ≤ m → ∀ (l : SquareMatrix₁₃ N K) q q', (∀ d, JInt 𝔰.j m (q d - q' d)) → 𝔰.pt l (xi q) ∈ Y →
        𝔰.pt l (xi q') ∈ Y ∧ padicValRat 𝔰.j (Algebra.norm ℚ (xi q').det) = padicValRat 𝔰.j (Algebra.norm ℚ (xi q).det) := by
  have hj : 𝔰.j.Prime := 𝔰.prime
  have hjK : (𝔰.j : K) ≠ 0 := by exact_mod_cast hj.ne_zero
  obtain ⟨M1, hM1, hU⟩ := uniform_open h.compact h.isOpen
  obtain ⟨M0, hM0, hB⟩ := bounded h.compact
  have hdomj : ∀ y ∈ Y, ∀ w : Pl K, (𝔰.j : 𝓞 K) ∈ w.asIdeal → ev w y.det ≠ 0 :=
    fun y hy w hw => (h.sub hy).1 w (mem_wild_prime_mul 𝔰 hw)
  obtain ⟨E, hE⟩ := det_bounded hj.ne_zero h.compact hdomj
  obtain ⟨e0, u0, hu0, hM0e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM0 𝔰.j hj.ne_one
  obtain ⟨e1, u1, hu1, hM1e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM1 𝔰.j hj.ne_one
  have vM : ∀ w : Pl K, (𝔰.j : 𝓞 K) ∈ w.asIdeal → ∀ e u : ℕ, ¬ 𝔰.j ∣ u →
      w.valuation K ((𝔰.j ^ e * u : ℕ) : K) = w.valuation K (𝔰.j : K) ^ e := fun w hw e u hu => by
    push_cast; rw [map_mul, map_pow, val_nat_eq_one hj hw hu, mul_one]
  have hc1 : ∀ w : Pl K, (𝔰.j : 𝓞 K) ∈ w.asIdeal → w.valuation K (𝔰.j : K) < 1 := fun w hw => by
    have := (w.valuation_lt_one_iff_mem (K := K) (𝔰.j : 𝓞 K)).2 hw
    simpa using this
  have loc : ∀ l ξ : SquareMatrix₁₃ N K, 𝔰.pt l ξ ∈ Y → ∀ w : Pl K, (𝔰.j : 𝓞 K) ∈ w.asIdeal → ξ.det ≠ 0 ∧
      (∀ a b, w.valuation K (ξ⁻¹ a b) * w.valuation K (𝔰.j : K) ^ e0 ≤ 1) ∧
      w.valuation K (𝔰.j : K) ^ E ≤ w.valuation K ξ⁻¹.det := fun l ξ hP w hw => by
    refine ⟨fun h0 => ?_, fun a b => ?_, ?_⟩
    · have hne := hdomj _ hP w hw
      have h1 : w.valuation K ξ⁻¹.det ≠ 0 := by
        rw [← val_pt_det 𝔰 hw l ξ, ArtinSoluble.Z.K.Ad.val_eq]; exact (map_ne_zero _).2 hne
      rw [Matrix.det_nonsing_inv, h0, Ring.inverse_zero, map_zero] at h1
      exact h1 rfl
    · have hy := hB _ hP a b w
      rwa [val_pt 𝔰 hw, hM0e, vM w hw e0 u0 hu0] at hy
    · have hy := hE _ hP w hw
      rwa [val_pt_det 𝔰 hw, map_pow] at hy
  have bnd : ∀ l ξ : SquareMatrix₁₃ N K, 𝔰.pt l ξ ∈ Y → ∀ w : Pl K, (𝔰.j : 𝓞 K) ∈ w.asIdeal → ∀ a b,
      w.valuation K ((𝔰.j : K) ^ (e0 * N + E) * ξ a b) ≤ 1 := fun l ξ hP w hw a b => by
    obtain ⟨hd, hX, hD⟩ := loc l ξ hP w hw
    have := (local_bounds (w.valuation K) (𝔰.j : K) hjK (hc1 w hw) ξ hd e0 E hX hD).1 a b
    simp only [Fintype.card_fin] at this
    rw [map_mul, map_pow, mul_comm]; exact this
  refine ⟨(e0 * N + E) + ((e0 * N + E) * N + e0 * N + e0) + e1 + 1, fun l ξ hP => ⟨?_, fun w hw a b => ?_⟩, ?_, ?_⟩
  · obtain ⟨w0, hw0⟩ := exists_place_above (K := K) hj
    exact (loc l ξ hP w0 hw0).1
  · have h1 := bnd l ξ hP w hw a b
    rw [show (e0 * N + E) + ((e0 * N + E) * N + e0 * N + e0) + e1 + 1 = (e0 * N + E) + (((e0 * N + E) * N + e0 * N + e0) + e1 + 1) by ring,
      pow_add, mul_right_comm, map_mul]
    refine (mul_le_mul' h1 ?_).trans_eq (mul_one _)
    rw [map_pow]; exact pow_le_one' (hc1 w hw).le _
  · rintro l q hP ⟨a, b, i⟩
    have hc := coord_jInt hj (fun w hw => bnd l _ hP w hw a b) i
    have hr : (integralBasis K).repr ((𝔰.j : K) ^ (e0 * N + E) * xi q a b) i = (𝔰.j : ℚ) ^ (e0 * N + E) * q (a, b, i) := by
      rw [show (𝔰.j : K) ^ (e0 * N + E) * xi q a b = ((𝔰.j : ℚ) ^ (e0 * N + E)) • xi q a b by rw [Rat.smul_def]; push_cast; rfl,
        map_smul, Finsupp.smul_apply, smul_eq_mul, repr_xi]
    rw [hr] at hc
    have := hc.mul_int ((𝔰.j : ℤ) ^ ((e0 * N + E) + ((e0 * N + E) * N + e0 * N + e0) + e1 + 1 - (e0 * N + E)))
    convert this using 1
    push_cast
    rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
  · intro m hm l q q' hd hP
    have hd' : ∀ d, JInt 𝔰.j m ((q' - q) d) := fun d => by simpa [neg_sub] using (hd d).neg
    have hξ' : xi q' = xi q + xi (q' - q) := by rw [← xi_sub]; abel
    have hδ : ∀ w : Pl K, (𝔰.j : 𝓞 K) ∈ w.asIdeal → ∀ a b, w.valuation K (xi (q' - q) a b) ≤ w.valuation K (𝔰.j : K) ^ m :=
      fun w hw a b => by
        rw [xi_apply]
        refine (w.valuation K).map_sum_le fun i _ => ?_
        rw [Rat.smul_def, map_mul]
        have h2 := val_jInt_le (K := K) hj hw (hd' (a, b, i))
        have h3 : w.valuation K (integralBasis K i) ≤ 1 := by rw [integralBasis_apply]; exact w.valuation_le_one _
        exact (mul_le_mul' h2 h3).trans_eq (mul_one _)
    have hL := fun (w : Pl K) (hw : (𝔰.j : 𝓞 K) ∈ w.asIdeal) =>
      (local_bounds (w.valuation K) (𝔰.j : K) hjK (hc1 w hw) (xi q) (loc l _ hP w hw).1 e0 E (loc l _ hP w hw).2.1
        (loc l _ hP w hw).2.2).2.2 (xi (q' - q)) m (hδ w hw) (by simp only [Fintype.card_fin]; omega)
    obtain ⟨w0, hw0⟩ := exists_place_above (K := K) hj
    have hdet0 := (loc l _ hP w0 hw0).1
    have hdet1 := (hL w0 hw0).2.1
    refine ⟨?_, ?_⟩
    · rw [hξ']
      refine hU _ hP fun a b w => ?_
      by_cases hw : (𝔰.j : 𝓞 K) ∈ w.asIdeal
      · rw [val_pt_sub 𝔰 hw, hM1e, vM w hw e1 u1 hu1]
        have h3 := (hL w hw).2.2 a b
        simp only [Fintype.card_fin] at h3
        have h4 : w.valuation K (𝔰.j : K) ^ m ≤
            w.valuation K (𝔰.j : K) ^ e1 * w.valuation K (𝔰.j : K) ^ ((e0 * N + E) * N + e0 * N + e0) := by
          rw [← pow_add]; exact pow_le_pow_right_of_le_one' (hc1 w hw).le (by omega)
        have hπ0 : w.valuation K (𝔰.j : K) ^ ((e0 * N + E) * N + e0 * N + e0) ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hjK)
        exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hπ0)).1 (h3.trans h4)
      · rw [val_pt_sub_off 𝔰 hw]; exact zero_le'
    · rw [hξ']; exact padicValRat_norm_eq hj hdet0 hdet1 fun w hw => (hL w hw).1

theorem support_uniform (𝔰 : Stage Q K F) {Y : Set (Mat K N N)} (h : Kron.IsTest (dom p 𝔰.j K N) Y) :
    ∃ m₀ : ℕ, ∀ (l : SquareMatrix₁₃ N K) q, 𝔰.pt l (xi q) ∈ Y → ∀ d, JInt 𝔰.j 0 ((𝔰.j : ℚ) ^ m₀ * q d) :=
  (core_uniform 𝔰 h).imp fun _ h => h.2.1

theorem step_uniform (𝔰 : Stage Q K F) {Y : Set (Mat K N N)} (h : Kron.IsTest (dom p 𝔰.j K N) Y) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (l : SquareMatrix₁₃ N K) q q', (∀ d, JInt 𝔰.j m (q d - q' d)) → 𝔰.pt l (xi q) ∈ Y →
      𝔰.pt l (xi q') ∈ Y ∧ padicValRat 𝔰.j (Algebra.norm ℚ (xi q').det) = padicValRat 𝔰.j (Algebra.norm ℚ (xi q).det) :=
  (core_uniform 𝔰 h).imp fun _ h => h.2.2

theorem slice_uniform (𝔰 : Stage Q K F) {Y : Set (Mat K N N)} (h : Kron.IsTest (dom p 𝔰.j K N) Y) :
    ∃ m₀ : ℕ, ∀ l ξ : SquareMatrix₁₃ N K, 𝔰.pt l ξ ∈ Y → ξ.det ≠ 0 ∧
      ∀ w : Pl K, (𝔰.j : 𝓞 K) ∈ w.asIdeal → ∀ a b, w.valuation K ((𝔰.j : K) ^ m₀ * ξ a b) ≤ 1 :=
  (core_uniform 𝔰 h).imp fun _ h => h.1

theorem core (𝔰 : Stage Q K F) {Y : Set (Mat K N N)} (h : Kron.IsTest (dom p 𝔰.j K N) Y) (l : SquareMatrix₁₃ N K) :
    ∃ m₀ : ℕ, (∀ q, fval 𝔰 Y l q ≠ 0 → ∀ d, JInt 𝔰.j 0 ((𝔰.j : ℚ) ^ m₀ * q d)) ∧
      ∀ m, m₀ ≤ m → ∀ q q', (∀ d, JInt 𝔰.j m (q d - q' d)) → fval 𝔰 Y l q = fval 𝔰 Y l q' := by
  have hj : 𝔰.j.Prime := 𝔰.prime
  obtain ⟨m₁, -, hS, hStep⟩ := core_uniform 𝔰 h
  obtain ⟨kl, hkl⟩ : ∃ kl : ℕ, ∀ d : Dir K N N,
      padicValNat 𝔰.j (Algebra.trace ℚ K ((single d.1 d.2.1 (integralBasis K d.2.2) * l).trace)).den ≤ kl :=
    ⟨Finset.univ.sup fun d : Dir K N N => padicValNat 𝔰.j (Algebra.trace ℚ K ((single d.1 d.2.1 (integralBasis K d.2.2) * l).trace)).den,
      fun d => Finset.le_sup (f := fun d : Dir K N N => padicValNat 𝔰.j (Algebra.trace ℚ K ((single d.1 d.2.1 (integralBasis K d.2.2) * l).trace)).den) (Finset.mem_univ d)⟩
  refine ⟨m₁ + kl, fun q hq d => ?_, fun m hm q q' hd => ?_⟩
  · have hP : 𝔰.pt l (xi q) ∈ Y := by
      by_contra hn; exact hq (by simp only [fval, if_neg hn])
    have := (hS l q hP d).mul_int ((𝔰.j : ℤ) ^ kl)
    convert this using 1
    push_cast; rw [pow_add]; ring
  · have step : ∀ q q' : Dir K N N → ℚ, (∀ d, JInt 𝔰.j m (q d - q' d)) → 𝔰.pt l (xi q) ∈ Y →
        𝔰.pt l (xi q') ∈ Y ∧ padicValRat 𝔰.j (Algebra.norm ℚ (xi q').det) = padicValRat 𝔰.j (Algebra.norm ℚ (xi q).det) ∧
        𝔰.e (Algebra.trace ℚ K (xi q' * l).trace) = 𝔰.e (Algebra.trace ℚ K (xi q * l).trace) := by
      intro q q' hd hP
      obtain ⟨hP', hv⟩ := hStep m (by omega) l q q' hd hP
      refine ⟨hP', hv, ?_⟩
      have hd' : ∀ d, JInt 𝔰.j m ((q' - q) d) := fun d => by simpa [neg_sub] using (hd d).neg
      have hξ' : xi q' = xi q + xi (q' - q) := by rw [← xi_sub]; abel
      rw [hξ', Matrix.add_mul, trace_add, map_add, AddChar.map_add_eq_mul]
      have hy : 𝔰.e (Algebra.trace ℚ K (xi (q' - q) * l).trace) = 1 := by
        refine (𝔰.ker_e _).2 (JInt.not_dvd_den ?_)
        simp only [xi, Finset.sum_mul, trace_sum, map_sum, Matrix.smul_mul, trace_smul, map_smul, smul_eq_mul]
        refine Finset.sum_induction _ (JInt 𝔰.j 0) (fun x y hx hy => hx.add hj hy) (jInt_zero 𝔰.j 0 hj) fun d _ => ?_
        exact jInt_mul_den hj _ ((hkl d).trans (by omega)) (hd' d)
      rw [hy, mul_one]
    by_cases hP : 𝔰.pt l (xi q) ∈ Y
    · obtain ⟨hP', hv, he⟩ := step q q' hd hP
      simp only [fval, if_pos hP, if_pos hP', hv, he]
    · by_cases hP' : 𝔰.pt l (xi q') ∈ Y
      · exact absurd (step q' q (fun d => by simpa [neg_sub] using (hd d).neg) hP').1 hP
      · simp only [fval, if_neg hP, if_neg hP']

end ArtinAllFieldsProofs.AdelicMatrixGridSums
