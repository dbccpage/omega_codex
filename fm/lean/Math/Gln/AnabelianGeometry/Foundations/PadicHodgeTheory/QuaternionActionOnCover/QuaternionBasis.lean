import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.QuaternionRelations
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section G
variable {K A : Type} [CommRing K] [Ring A] [Algebra K A] {c₁ c₂ c₃ : K}

theorem liftHom_mk_eq_smul_sum (q : QuaternionAlgebra.Basis A c₁ c₂ c₃) (g0 g1 g2 g3 : K) :
    q.liftHom ⟨g0, g1, g2, g3⟩ = g0 • 1 + g1 • q.i + g2 • q.j + g3 • q.k := by
  rw [QuaternionAlgebra.Basis.liftHom_apply]
  simp only [QuaternionAlgebra.Basis.lift, Algebra.algebraMap_eq_smul_one]

end G

section M
variable {l : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] [Module ℚ_[l] M]

def EndQuaternionBasis (I J : Module.End ℚ_[l] M) {m n : ℤ} (hII : I * I = (m : Module.End ℚ_[l] M))
    (hJJ : J * J = (n : Module.End ℚ_[l] M)) (hanti : I * J = -(J * I)) :
    QuaternionAlgebra.Basis (Module.End ℚ_[l] M) (m : ℚ_[l]) 0 (n : ℚ_[l]) where
  i := I
  j := J
  k := I * J
  i_mul_i := by rw [hII, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, map_intCast]
  j_mul_j := by rw [hJJ, ← Algebra.algebraMap_eq_smul_one, map_intCast]
  i_mul_j := rfl
  j_mul_i := by rw [zero_smul, zero_sub, hanti, neg_neg]

theorem eq_zero_of_algebraMap_end_eq_zero {z0 : M} (hz0 : z0 ≠ 0) (c : ℚ_[l]) (h : algebraMap ℚ_[l] (Module.End ℚ_[l] M) c = 0) :
    c = 0 := by
  have := congrArg (fun φ => φ z0) h
  simp only [Module.algebraMap_end_apply, LinearMap.zero_apply] at this
  exact (smul_eq_zero.1 this).resolve_right hz0

theorem quaternion_coeffs_eq_zero_of_sum_eq_zero {z0 : M} (hz0 : z0 ≠ 0) (I J : Module.End ℚ_[l] M) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hII : I * I = (m : Module.End ℚ_[l] M)) (hJJ : J * J = (n : Module.End ℚ_[l] M)) (hanti : I * J = -(J * I))
    (g : Fin 4 → ℚ_[l]) (hg : g 0 • 1 + g 1 • I + g 2 • J + g 3 • (I * J) = 0) : g = 0 := by
  have hx := eq_zero_of_liftHom_eq_zero (two_ne_zero) (Int.cast_ne_zero.2 hm) (Int.cast_ne_zero.2 hn)
    (EndQuaternionBasis I J hII hJJ hanti) (eq_zero_of_algebraMap_end_eq_zero hz0) ⟨g 0, g 1, g 2, g 3⟩ (by
      rw [liftHom_mk_eq_smul_sum]; exact hg)
  have e0 : g 0 = 0 := congrArg QuaternionAlgebra.re hx
  have e1 : g 1 = 0 := congrArg QuaternionAlgebra.imI hx
  have e2 : g 2 = 0 := congrArg QuaternionAlgebra.imJ hx
  have e3 : g 3 = 0 := congrArg QuaternionAlgebra.imK hx
  funext i; fin_cases i
  exacts [e0, e1, e2, e3]

theorem linearIndependent_quaternion_generators {z0 : M} (hz0 : z0 ≠ 0) (I J : Module.End ℚ_[l] M) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hII : I * I = (m : Module.End ℚ_[l] M)) (hJJ : J * J = (n : Module.End ℚ_[l] M)) (hanti : I * J = -(J * I)) :
    LinearIndependent ℚ_[l] ![1, I, J, I * J] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := quaternion_coeffs_eq_zero_of_sum_eq_zero hz0 I J hm hn hII hJJ hanti g (by rw [← hg, Fin.sum_univ_four]; rfl)
  rw [this]; rfl

def QuaternionIntCombination {A : Type} [Ring A] (I J : A) (d : Fin 4 → ℤ) : A := d 0 • 1 + d 1 • I + d 2 • J + d 3 • (I * J)

theorem quaternionIntCombination_mul_conj {A : Type} [Ring A] (I J : A) {m n : ℤ} (hII : I * I = (m : A)) (hJJ : J * J = (n : A))
    (hanti : I * J = -(J * I)) (c : Fin 4 → ℤ) :
    QuaternionIntCombination I J c * QuaternionIntCombination I J ![c 0, -c 1, -c 2, -c 3] =
      ((c 0 ^ 2 - m * c 1 ^ 2 - n * c 2 ^ 2 + m * n * c 3 ^ 2 : ℤ) : A) := by
  let q : QuaternionAlgebra.Basis A m 0 n :=
    { i := I, j := J, k := I * J
      i_mul_i := by rw [hII, zero_smul, add_zero, zsmul_one]
      j_mul_j := by rw [hJJ, zsmul_one]
      i_mul_j := rfl
      j_mul_i := by rw [zero_smul, zero_sub, hanti, neg_neg] }
  have h1 : QuaternionIntCombination I J c = q.liftHom ⟨c 0, c 1, c 2, c 3⟩ := by rw [liftHom_mk_eq_smul_sum]; rfl
  have h2 : QuaternionIntCombination I J ![c 0, -c 1, -c 2, -c 3] = q.liftHom (star ⟨c 0, c 1, c 2, c 3⟩) := by
    rw [QuaternionAlgebra.star_mk, liftHom_mk_eq_smul_sum]; simp [QuaternionIntCombination, q]
  have h3 : (⟨c 0, c 1, c 2, c 3⟩ : QuaternionAlgebra ℤ m 0 n) * star ⟨c 0, c 1, c 2, c 3⟩ =
      ⟨c 0 ^ 2 - m * c 1 ^ 2 - n * c 2 ^ 2 + m * n * c 3 ^ 2, 0, 0, 0⟩ := by
    ext <;> simp [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.star_mk] <;> ring
  rw [h1, h2, ← map_mul, h3, liftHom_mk_eq_smul_sum]
  simp

theorem isUnit_quaternionIntCombination {z0 : M} (hz0 : z0 ≠ 0) (I J : Module.End ℚ_[l] M) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hII : I * I = (m : Module.End ℚ_[l] M)) (hJJ : J * J = (n : Module.End ℚ_[l] M)) (hanti : I * J = -(J * I))
    {A' : Type} [Ring A'] (I' J' : A') (hII' : I' * I' = (m : A')) (hJJ' : J' * J' = (n : A'))
    (hanti' : I' * J' = -(J' * I')) (htr : ∀ d, QuaternionIntCombination I' J' d = 0 → QuaternionIntCombination I J d = 0)
    (hprod : ∀ d d', QuaternionIntCombination I' J' d ≠ 0 → QuaternionIntCombination I' J' d' ≠ 0 → QuaternionIntCombination I' J' d * QuaternionIntCombination I' J' d' ≠ 0)
    (c : Fin 4 → ℤ) (hc : c ≠ 0) : IsUnit (QuaternionIntCombination I J c) := by
  have hcast : ∀ d : Fin 4 → ℤ, QuaternionIntCombination I J d = ((d 0 : ℚ_[l]) • 1 + (d 1 : ℚ_[l]) • I + (d 2 : ℚ_[l]) • J +
      (d 3 : ℚ_[l]) • (I * J)) := fun d => by
    simp only [QuaternionIntCombination, Int.cast_smul_eq_zsmul]
  have hz : ∀ d : Fin 4 → ℤ, QuaternionIntCombination I J d = 0 → d = 0 := fun d hd => by
    have := quaternion_coeffs_eq_zero_of_sum_eq_zero hz0 I J hm hn hII hJJ hanti (fun i => (d i : ℚ_[l])) (by rw [← hcast]; exact hd)
    funext i; have h := congrFun this i; simp only [Pi.zero_apply, Int.cast_eq_zero] at h; exact h
  set N : ℤ := c 0 ^ 2 - m * c 1 ^ 2 - n * c 2 ^ 2 + m * n * c 3 ^ 2 with hNdef
  have hN : N ≠ 0 := by
    intro h0
    have e := quaternionIntCombination_mul_conj I' J' hII' hJJ' hanti' c
    rw [← hNdef, h0, Int.cast_zero] at e
    by_cases h1 : QuaternionIntCombination I' J' c = 0
    · exact hc (hz c (htr c h1))
    · by_cases h2 : QuaternionIntCombination I' J' ![c 0, -c 1, -c 2, -c 3] = 0
      · have := hz _ (htr _ h2)
        apply hc; funext i; fin_cases i
        · exact congrFun this 0
        · have := congrFun this 1; simpa using this
        · have := congrFun this 2; simpa using this
        · have := congrFun this 3; simpa using this
      · exact hprod _ _ h1 h2 e
  rw [hcast]
  have hx := isUnit_liftHom_of_norm_ne_zero (EndQuaternionBasis I J hII hJJ hanti) ⟨(c 0 : ℚ_[l]), c 1, c 2, c 3⟩ (by
    simp only
    have : ((N : ℤ) : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hN
    rw [hNdef] at this; push_cast at this; exact this)
  rw [liftHom_mk_eq_smul_sum] at hx
  exact hx

end M

section T
variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ B : Type} [NormedCommRing R]
    [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
    {E : El P b a ε}

theorem linearIndependent_cover_generators (hM0 : M0) (Y : TiltedEllipticCover E B) : LinearIndependent ℚ_[l] ![1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1] := by
  obtain ⟨m, n, hm, hn, hII, hJJ, hanti, -, -, -⟩ := quaternion_relations_on_cover (Y := Y)
  obtain ⟨z0, hz0⟩ := exists_ne_zero_of_tiltedEllipticCover hM0 Y
  exact linearIndependent_quaternion_generators hz0 _ _ hm hn hII hJJ hanti

theorem isRationalEndomorphism_quaternionIntCombination {K : Type} [Field K] {t : K} {S : Set K} (hR1 : IsRationalEndomorphism t S 1)
    (hsub : ∀ δ δ', IsRationalEndomorphism t S δ → IsRationalEndomorphism t S δ' → IsRationalEndomorphism t S (δ - δ')) (hmul : ∀ δ δ', IsRationalEndomorphism t S δ → IsRationalEndomorphism t S δ' → IsRationalEndomorphism t S (δ * δ'))
    {I J : AddMonoid.End (Pt t)} (hI : IsRationalEndomorphism t S I) (hJ : IsRationalEndomorphism t S J) (d : Fin 4 → ℤ) : IsRationalEndomorphism t S (QuaternionIntCombination I J d) := by
  have h0 : IsRationalEndomorphism t S 0 := by have := hsub 1 1 hR1 hR1; rwa [sub_self] at this
  have hadd : ∀ δ δ', IsRationalEndomorphism t S δ → IsRationalEndomorphism t S δ' → IsRationalEndomorphism t S (δ + δ') := fun δ δ' h h' => by
    have := hsub δ (0 - δ') h (hsub 0 δ' h0 h'); rwa [zero_sub, sub_neg_eq_add] at this
  have hint : ∀ e : ℤ, IsRationalEndomorphism t S (e : AddMonoid.End (Pt t)) := by
    intro e
    induction e using Int.induction_on with
    | zero => simpa using h0
    | succ i ih =>
      have e : (((i : ℤ) + 1 : ℤ) : AddMonoid.End (Pt t)) = ((i : ℤ) : AddMonoid.End (Pt t)) + 1 := by push_cast; rfl
      rw [e]; exact hadd _ _ ih hR1
    | pred i ih =>
      have e : ((-(i : ℤ) - 1 : ℤ) : AddMonoid.End (Pt t)) = ((-(i : ℤ) : ℤ) : AddMonoid.End (Pt t)) - 1 := by
        push_cast; rfl
      rw [e]; exact hsub _ _ ih hR1
  have hsm : ∀ (e : ℤ) δ, IsRationalEndomorphism t S δ → IsRationalEndomorphism t S (e • δ) := fun e δ h => by
    rw [zsmul_eq_mul]; exact hmul _ _ (hint e) h
  exact hadd _ _ (hadd _ _ (hadd _ _ (hsm _ _ hR1) (hsm _ _ hI)) (hsm _ _ hJ)) (hsm _ _ (hmul _ _ hI hJ))

theorem quaternionIntCombination_mul_ne_zero (hT0 : T0) {K : Type} [Field K] [IsAlgClosed K] {t : K} (hOk : IsLegendreParameter t) (S : Subfield K)
    (ht : t ∈ S) {I J : AddMonoid.End (Pt t)} (hI : IsRationalEndomorphism t (S : Set K) I) (hJ : IsRationalEndomorphism t (S : Set K) J) (d d' : Fin 4 → ℤ)
    (h1 : QuaternionIntCombination I J d ≠ 0) (h2 : QuaternionIntCombination I J d' ≠ 0) : QuaternionIntCombination I J d * QuaternionIntCombination I J d' ≠ 0 := by
  obtain ⟨hR1, hRc⟩ := hT0 K t S hOk ht
  have hsub := fun δ δ' h h' => (hRc δ δ' h h').1
  have hmul := fun δ δ' h h' => (hRc δ δ' h h').2.1
  have hs1 := ((hRc _ _ (isRationalEndomorphism_quaternionIntCombination hR1 hsub hmul hI hJ d) hR1).2.2 h1).1
  have hs2 := ((hRc _ _ (isRationalEndomorphism_quaternionIntCombination hR1 hsub hmul hI hJ d') hR1).2.2 h2).1
  obtain ⟨h20, ht0, ht1⟩ := hOk
  obtain ⟨P0, hP0⟩ : ∃ P : Pt t, P ≠ 0 :=
    ⟨WeierstrassCurve.Affine.Point.some _ _ (legendre_nonsingular_of_equation₂ (x := 0) (y := 0) h20 ht0 ht1 (by ring)), fun h => by cases h⟩
  obtain ⟨v, hv⟩ := hs1 P0
  obtain ⟨u, hu⟩ := hs2 v
  intro h12
  apply hP0
  rw [← hv, ← hu]
  show (QuaternionIntCombination I J d * QuaternionIntCombination I J d') u = 0
  rw [h12]; rfl

theorem isUnit_quaternionIntCombination_cover (hM0 : M0) (hT0 : T0) (Y : TiltedEllipticCover E B) (c : Fin 4 → ℤ) (hc : c ≠ 0) :
    IsUnit (QuaternionIntCombination (Y.I 0) (Y.I 1) c) := by
  obtain ⟨m, n, hm, hn, hII, hJJ, hanti, hII', hJJ', hanti'⟩ := quaternion_relations_on_cover (Y := Y)
  obtain ⟨z0, hz0⟩ := exists_ne_zero_of_tiltedEllipticCover hM0 Y
  obtain ⟨hch, -, -⟩ := residue_field_alg_closure_of hM0 l Ω κ b
  have hl2 := E.ok.1
  have hS := E.ok.2.1
  have hUl := Y.tt.1.ul.1
  have hBac := Y.tt.1.ul.2.1
  have _u : IsUltrametricDist B := hUl.1
  have _c : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  obtain ⟨ht1, ht2⟩ := norm_algebraMap_eq_one_and_norm_sub_one (B := B) hS.2.1 hS.1
  have h2n : ‖(2 : B)‖ = 1 := norm_two_eq_one_of_charP hl2
  have hyp233 : IsLegendreParameter (algebraMap κ B a) := ⟨fun h => by rw [h, norm_zero] at h2n; exact zero_ne_one h2n,
    fun h => by rw [h, norm_zero] at ht1; exact zero_ne_one ht1,
    fun h => by rw [h, sub_self, norm_zero] at ht2; exact zero_ne_one ht2⟩
  have hI : IsRationalEndomorphism (algebraMap κ B a) ((algebraMap κ B).fieldRange : Set B) (Y.I' 0) := by
    rw [RingHom.coe_fieldRange]; exact Y.tt.2.1.1
  have hJ : IsRationalEndomorphism (algebraMap κ B a) ((algebraMap κ B).fieldRange : Set B) (Y.I' 1) := by
    rw [RingHom.coe_fieldRange]; exact Y.tt.2.1.2.1
  exact isUnit_quaternionIntCombination hz0 (Y.I 0) (Y.I 1) hm hn hII hJJ hanti (Y.I' 0) (Y.I' 1) hII' hJJ' hanti'
    (fun d hd => eq_zero_of_intertwinesOnPoints_zero (intertwinesOnPoints_combination d) hd)
    (quaternionIntCombination_mul_ne_zero hT0 hyp233 (algebraMap κ B).fieldRange (RingHom.mem_fieldRange.2 ⟨a, rfl⟩) hI hJ) c hc

end T
end PadicSections.G.LocalCurveModels
