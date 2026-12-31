import Gln.Functoriality.SmallRank.NumberFields.Landherr.UnimodularBinaryForms
import Gln.Functoriality.SmallRank.NumberFields.Landherr.ReducedCharacteristicPolynomial

open scoped NumberField TensorProduct ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.LandherrPencil

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) {w : Pl E}

def J (w : Pl E) (y : B) : Prop := (1 : Ew E w) ⊗ₜ[E] y ∈ Z.F.O w

theorem J.mul {y y' : B} (h : J Z w y) (h' : J Z w y') : J Z w (y * y') := by
  simpa [J] using mul_mem h h'
theorem J.add {y y' : B} (h : J Z w y) (h' : J Z w y') : J Z w (y + y') := by
  simpa [J, TensorProduct.tmul_add] using add_mem h h'
theorem J.smul (hw : w ∉ S) {c : E} (hc : w.valuation E c ≤ 1) {y : B} (h : J Z w y) : J Z w (c • y) := by
  simpa [J] using smul_mem_localOrder Z hw hc h
theorem J.star (hw : conjPlace E w = w) {y : B} (h : J Z w y) : J Z w (star y) := by
  have := proj_adjoint_mem_localOrder Z hw (x := 1 ⊗ₜ y) h
  rwa [dagger_tmul₂, map_one] at this

theorem unit_loc (hw : conjPlace E w = w) {h b : B} {x : FiniteAdelicUnits E B}
    (hx : (1 : Ad E) ⊗ₜ[E] h = dag B (adc C) x.val * x.val) (h0 : h ≠ 0) (hb : b ≠ 0) {y : LocalAlgebraAt B w}
    (h1 : pr B w (x.val * 1 ⊗ₜ b) ∈ Z.F.O w) (h2 : y ∈ Z.F.O w) (h3 : pr B w (x.val * 1 ⊗ₜ b) * y = 1) :
    J Z w (star b * h * b) ∧ J Z w (star b * h * b)⁻¹ := by
  set u := x.val * 1 ⊗ₜ b with hu
  set u' : Ad E ⊗[E] B := 1 ⊗ₜ b⁻¹ * (x⁻¹).val with hu'
  have a1 : u' * u = 1 := by
    rw [hu, hu', mul_assoc, Units.inv_mul_cancel_left]; simp [hb, Algebra.TensorProduct.one_def]
  have a2 : u * u' = 1 := by
    rw [hu, hu', mul_assoc, ← mul_assoc (1 ⊗ₜ b)]; simp [hb, ← Algebra.TensorProduct.one_def]
  have a3 : pr B w u' = y := by rw [← mul_one (pr B w u'), ← h3, ← mul_assoc, ← map_mul, a1]; simp
  have a4 : (1 : Ad E) ⊗ₜ[E] (star b * h * b) = dag B (adc C) u * u := by
    rw [hu, adjointInvolution_mul, dagger_tmul₂, map_one, mul_assoc (1 ⊗ₜ star b), ← mul_assoc (dag B (adc C) x.val), ← hx]
    simp [mul_assoc]
  have a0 : star b * h * b ≠ 0 := by simp [h0, hb]
  have a5 : (1 : Ad E) ⊗ₜ[E] (star b * h * b)⁻¹ = u' * dag B (adc C) u' := by
    refine left_inv_eq_right_inv (a := (1 : Ad E) ⊗ₜ[E] (star b * h * b)) ?_ ?_
    · rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ a0, one_mul]; rfl
    · rw [a4, mul_assoc, ← mul_assoc u, a2, one_mul, ← adjointInvolution_mul, a1, dagger_one]
  constructor
  · change pr B w (1 ⊗ₜ (star b * h * b)) ∈ _
    rw [a4, map_mul]; exact mul_mem (proj_adjoint_mem_localOrder Z hw h1) h1
  · change pr B w (1 ⊗ₜ (star b * h * b)⁻¹) ∈ _
    rw [a5, map_mul]; exact mul_mem (a3 ▸ h2) (proj_adjoint_mem_localOrder Z hw (a3 ▸ h2))

theorem glob (hn : n.Prime) (A : Arch n (E := E) B) (i : A.I) {h : B} {x : FiniteAdelicUnits E B}
    (hx : (1 : Ad E) ⊗ₜ[E] h = dag B (adc C) x.val * x.val) (h0 : h ≠ 0) (hh : (A.ψ i h).PosDef) :
    ∃ b : B, b ≠ 0 ∧ ∀ w, conjPlace E w = w →
      (∃ κ : E, κ ≠ 0 ∧ J Z w (star (κ • b) * h * κ • b) ∧ J Z w (star (κ • b) * h * κ • b)⁻¹) ∨
      (J Z w b ∧ J Z w h ∧ J Z w h⁻¹ ∧ ∃ q : E[X], IsReducedCharpolyOf n (star b * h * b) q ∧
        ¬ (w.valuation E (q.coeff 0) < 1 ∧ w.valuation E (q.coeff 1) < 1)) := by
  obtain ⟨m, hm, m1, m2⟩ : ∃ m : ℕ, 1 < m ∧ (∀ w ∉ S, pr B w ((m : E) • x.val) ∈ Z.F.O w) ∧
      ∀ w ∉ S, pr B w ((m : E) • (x⁻¹).val) ∈ Z.F.O w := by
    obtain ⟨a, ha, ha'⟩ := den Z x.val
    obtain ⟨b, hb, hb'⟩ := den Z (x⁻¹).val
    refine ⟨2 * a * b, by nlinarith [mul_pos ha hb], fun w hw => ?_, fun w hw => ?_⟩
    · rw [mul_right_comm, Nat.cast_mul, mul_smul, map_smul]; exact smul_mem_localOrder Z hw (valuation_natCast_le_one₇ _ _) (ha' w)
    · rw [Nat.cast_mul, mul_smul, map_smul]; exact smul_mem_localOrder Z hw (valuation_natCast_le_one₇ _ _) (hb' w)
  have m0 : (m : E) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hm).ne'
  obtain ⟨b₀, o, ho, e₀⟩ := app Z (x⁻¹).val (pow_ne_zero 2 m0)
  obtain ⟨s, s1, s2, s3⟩ := ex_sym Z hn
  obtain ⟨k, H⟩ := generic Z hn A i b₀ s1 s2 hh hm
  set c := s + ((m : E) ^ (k + 2))⁻¹ • b₀ with hc
  obtain ⟨D, hD, hq⟩ := bezout Z A i c h H
  obtain ⟨r, j, r1, r2, r3⟩ := part m D hD
  have r0 : (r : E) ≠ 0 := by exact_mod_cast r1.ne'
  set z : E := ((r : E) * m ^ k)⁻¹ with hz
  have hb : algebraMap E B z + c ≠ 0 := fun e => H (A.φ i z) (by
    rw [← A.scal, ← map_add, ← map_add, e, map_zero, mul_zero, Matrix.charpoly_zero]
    exact pow_dvd_pow _ (by simpa using hn.two_le))
  refine ⟨_, hb, fun w hw => ?_⟩
  have hS := Z.nS hw
  have un : ∀ (b : B) (u : FiniteAdelicUnits E B), b ≠ 0 → ∃ y, pr B w (u.val * 1 ⊗ₜ b) * y = 1 := fun b u hb =>
    ⟨pr B w (1 ⊗ₜ b⁻¹ * (u⁻¹).val), by
      rw [← map_mul, mul_assoc, ← mul_assoc (1 ⊗ₜ b)]; simp [hb, ← Algebra.TensorProduct.one_def]⟩
  have one : J Z w 1 := one_mem (Z.F.O w)
  by_cases c1 : w.valuation E m < 1
  · have k0 := pow_ne_zero (k + 2) m0
    have t : J Z w ((r : E)⁻¹ • 1 + (m : E) ^ k • s) := (one.smul Z hS (by
      rw [map_inv₀, valuation_eq_one_of_coprime _ r2 c1, inv_one])).add Z (J.smul Z hS (by rw [map_pow]; exact pow_le_one' c1.le _) (s3 w))
    have e : (m : E) ^ (k + 2) • (algebraMap E B z + c) = b₀ + (m : E) ^ 2 • ((r : E)⁻¹ • 1 + (m : E) ^ k • s) := by
      rw [hc, hz, Algebra.algebraMap_eq_smul_one, pow_add]
      match_scalars <;> field_simp
    have e2 : pr B w (x.val * 1 ⊗ₜ ((m : E) ^ (k + 2) • (algebraMap E B z + c))) = 1 + (m : E) •
        (pr B w ((m : E) • x.val) * (pr B w o + 1 ⊗ₜ ((r : E)⁻¹ • 1 + (m : E) ^ k • s))) := by
      rw [e, TensorProduct.tmul_add, e₀, TensorProduct.tmul_smul, add_assoc, ← smul_add, mul_add, Units.mul_inv,
        map_add, map_one, mul_smul_comm, sq, mul_smul, map_smul, ← smul_mul_assoc, map_mul, map_add]
      rfl
    have ho' := mul_mem (m1 w hS) (add_mem (ho w) t)
    obtain ⟨y, hy⟩ := un _ x (smul_ne_zero k0 hb)
    exact Or.inl ⟨_, k0, unit_loc Z hw hx h0 (smul_ne_zero k0 hb)
      (by rw [e2]; exact add_mem (one_mem _) (smul_mem_localOrder Z hS c1.le ho'))
      (inv_O Z hS c1 ho' (by rw [← e2]; exact hy)) hy⟩
  have vm : w.valuation E m = 1 := le_antisymm (valuation_natCast_le_one₇ _ _) (not_lt.1 c1)
  have dv : ∀ y, pr B w ((m : E) • y) ∈ Z.F.O w → pr B w y ∈ Z.F.O w := fun y hy => by
    have := smul_mem_localOrder Z hS (c := (m : E)⁻¹) (by simp [vm]) hy
    rwa [map_smul, inv_smul_smul₀ m0] at this
  have x1 := dv _ (m1 w hS)
  have x2 := dv _ (m2 w hS)
  have jb : J Z w b₀ := by
    change pr B w (1 ⊗ₜ _) ∈ _
    rw [e₀, map_add, map_smul]; exact add_mem x2 (smul_mem_localOrder Z hS (by simp [vm]) (ho w))
  have jc : J Z w c := J.add Z (s3 w) (jb.smul Z hS (by simp [vm]))
  by_cases c2 : w.valuation E r < 1
  · have k0 := mul_ne_zero r0 (pow_ne_zero k m0)
    have t : J Z w ((m : E) ^ k • c) := jc.smul Z hS (by simp [vm])
    have e : ((r : E) * m ^ k) • (algebraMap E B z + c) = 1 + (r : E) • (m : E) ^ k • c := by
      rw [hz, Algebra.algebraMap_eq_smul_one]
      match_scalars <;> field_simp
    have e2 : pr B w (1 ⊗ₜ (((r : E) * m ^ k) • (algebraMap E B z + c))) =
        1 + (r : E) • (1 : Ew E w) ⊗ₜ[E] ((m : E) ^ k • c) := by
      rw [e, TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul]; rfl
    obtain ⟨y, hy⟩ := un _ 1 (smul_ne_zero k0 hb)
    rw [Units.val_one, one_mul, e2] at hy
    refine Or.inl ⟨_, k0, unit_loc Z hw hx h0 (smul_ne_zero k0 hb) (y := y * pr B w (x⁻¹).val) ?_
      (mul_mem (inv_O Z hS c2 t hy) x2) ?_⟩
    · rw [map_mul, e2]; exact mul_mem x1 (add_mem (one_mem _) (smul_mem_localOrder Z hS c2.le t))
    · rw [map_mul, e2, mul_assoc, ← mul_assoc _ y, hy, one_mul, ← map_mul]; simp
  have vr : w.valuation E r = 1 := le_antisymm (valuation_natCast_le_one₇ _ _) (not_lt.1 c2)
  have vz : w.valuation E z ≤ 1 := by simp [hz, vr, vm]
  have jh := unit_loc Z hw hx h0 one_ne_zero (y := pr B w (x⁻¹).val)
    (by rwa [← Algebra.TensorProduct.one_def, mul_one]) x2
    (by rw [← Algebra.TensorProduct.one_def, mul_one, ← map_mul]; simp)
  rw [star_one, one_mul, mul_one] at jh
  obtain ⟨q, q1, -, q2⟩ := hq z
  refine Or.inr ⟨J.add Z (by rw [Algebra.algebraMap_eq_smul_one]; exact one.smul Z hS vz) jc, jh.1, jh.2, q, ?_,
    q2 w ?_ vz⟩
  · rwa [star_add, ← algebraMap_star_comm, show star z = z by simp [hz]]
  · obtain ⟨d, hd⟩ := r3
    have := congrArg (fun t : ℕ => w.valuation E t) hd
    simp only [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, vr, vm, one_pow, one_mul] at this
    exact eq_one_of_one_le_mul_left (valuation_natCast_le_one₇ _ _) (valuation_natCast_le_one₇ _ _) this.le

theorem J.reducedNorm₂ (hn : 0 < n) (hw : w ∉ S) {y : B} (h : J Z w y) : w.valuation E (reducedNorm₂ n E y) ≤ 1 := by
  obtain ⟨q, hq⟩ := Z.N.ex E ((1 : E) ⊗ₜ[E] y)
  simpa [reducedNorm_eq_reducedCharpoly_coeff_zero Z hn hq] using valuation_reducedCharpoly_coeff_le_one Z hw hq h 0

include Z in
theorem land (hn : n.Prime) (A : Arch n (E := E) B) : Land (C := C) A := by
  rintro h hs ⟨x, hx⟩ hp
  obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary _)
  have hs' : star (h : B) = h := congrArg Units.val hs
  obtain ⟨b, hb, H⟩ := glob Z hn A i (x := x) (congrArg Units.val hx) h.ne_zero (hp i)
  have a0 : star b * h * b ≠ 0 := by simp [hb]
  obtain ⟨M, _, _, _, _, _, ι, α, hα, hι⟩ := exM (E := E) (x := star b * h * b) (by simp [hs', mul_assoc])
  have hi : Function.Injective ι := ι.toRingHom.injective
  have := NumberField.of_module_finite E M
  have rt : ∀ (m : M) q, IsReducedCharpolyOf n (ι m) q → aeval m q = 0 := fun m q hq =>
    hi (by rw [← aeval_algHom_apply, aeval_reducedCharpoly₂ Z hq, map_zero])
  have α0 : α ≠ 0 := by rintro rfl; simp [← hα] at a0
  refine (hasse2 C Z.unr (a := α) (hi (by simp [hι, hα, hs', mul_assoc])) α0
    (fun φ => ?_) fun w V e he hw hV => ?_).elim fun y hy => ?_
  rotate_right
  · have y0 : ι y ≠ 0 := fun e => a0 (by rw [← hα, hy, map_mul, e, mul_zero])
    refine ⟨Units.mk0 (ι y * b⁻¹) (by simp [y0, hb]), Units.ext ?_⟩
    have := congrArg ι hy
    rw [hα, map_mul, hι] at this
    change (h : B) = star (ι y * b⁻¹) * (ι y * b⁻¹)
    rw [star_mul, mul_assoc, ← mul_assoc (star (ι y)), ← this, star_inv₀]
    simp [mul_assoc, hb]
  · have key : ∀ (φ : M →+* ℂ) j, φ.comp (algebraMap E M) = A.φ j → 0 < φ α := fun φ j e => by
      obtain ⟨q, hq⟩ := Z.N.ex E ((1 : E) ⊗ₜ[E] ι α)
      have h1 : (A.ψ j (ι α)).PosDef := by
        rw [hα, map_mul, map_mul, A.adj]
        exact (hp j).conjTranspose_mul_mul_same
          (Matrix.mulVec_injective_of_isUnit ((IsUnit.mk0 b hb).map (A.ψ j)))
      have h2 : φ α ∈ (A.ψ j (ι α)).charpoly.roots := by
        rw [mem_roots (Matrix.charpoly_monic _).ne_zero, reducedCharpoly_complex Z A j hq, IsRoot, eval_map, ← e, ← hom_eval₂,
          ← aeval_def, rt α q hq, map_zero]
      rw [h1.1.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at h2
      obtain ⟨l, -, hl⟩ := h2
      rw [← hl]
      simpa using h1.eigenvalues_pos l
    obtain ⟨j, hj⟩ := A.bij.2 (InfinitePlace.mk (φ.comp (algebraMap E M)))
    rcases InfinitePlace.mk_eq_iff.1 hj.symm with e | e
    · exact key φ j e
    · have := key (ComplexEmbedding.conjugate φ) j e
      simpa using star_pos_iff.2 this
  · have hS := Z.nS hw
    have cf : ∀ (m : M) (q : E[X]), IsReducedCharpolyOf n (ι m) q → J Z w (ι m) → ∀ k, V ((q.map (algebraMap E M)).coeff k) ≤ 1 :=
      fun m q hq hm k => by rw [coeff_map, hV]; exact pow_le_one' (valuation_reducedCharpoly_coeff_le_one Z hS hq hm k) _
    have vle : ∀ m : M, J Z w (ι m) → V m ≤ 1 := fun m hm => by
      obtain ⟨q, hq⟩ := Z.N.ex E ((1 : E) ⊗ₜ[E] ι m)
      exact valuation_root_monic_le_one V (hq.1.map _) (cf m q hq hm) (by rw [eval_map_algebraMap, rt m q hq])
    rcases H w hw with ⟨κ, k0, j1, j2⟩ | ⟨j1, j2, j3, q, hq, h01⟩
    · have e1 : star (κ • b) * h * κ • b = ι ((algebraMap E M κ * star (algebraMap E M κ)) * α) := by
        rw [← algebraMap_star_comm, ← map_mul, ← Algebra.smul_def, map_smul, hα]
        simp [smul_smul]
      rw [e1] at j1 j2
      rw [← map_inv₀] at j2
      have k1 : algebraMap E M κ * star (algebraMap E M κ) ≠ 0 := by simp [k0]
      have v1 := vle _ j1
      have v2 := vle _ j2
      rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff, α0] using k0)] at v2
      refine ⟨(algebraMap E M κ)⁻¹, ?_⟩
      rw [star_inv₀, ← mul_inv, map_inv₀]
      exact eq_inv_of_mul_eq_one_right (by rw [← map_mul]; exact le_antisymm v1 v2)
    · have j4 : J Z w (ι α) := hα ▸ ((j1.star Z hw).mul Z j2).mul Z j1
      rw [← hα] at hq
      rcases (vle α j4).eq_or_lt with v | v
      · exact ⟨1, by simpa using v⟩
      refine ⟨algebraMap E M (reducedNorm₂ n E b), ?_⟩
      have n1 : w.valuation E (reducedNorm₂ n E (h : B)) = 1 := eq_one_of_one_le_mul_left (j2.reducedNorm₂ Z hn.pos hS)
        (j3.reducedNorm₂ Z hn.pos hS) (by
          rw [← map_mul, ← DefiniteUnitaryGroup.HasseNormPrinciple.nmul Z.N, mul_inv_cancel₀ h.ne_zero, ← map_one (algebraMap E B), DefiniteUnitaryGroup.HasseNormPrinciple.reducedNorm_algebraMap_eq_pow Z.N]; simp)
      have n2 : w.valuation E (q.coeff 0) = w.valuation E (reducedNorm₂ n E b * star (reducedNorm₂ n E b)) := by
        have := congrArg (w.valuation E) (reducedNorm_eq_reducedCharpoly_coeff_zero Z hn.pos hq)
        rw [hα, DefiniteUnitaryGroup.HasseNormPrinciple.nmul Z.N, DefiniteUnitaryGroup.HasseNormPrinciple.nmul Z.N, DefiniteUnitaryGroup.HasseNormPrinciple.reducedNorm_star₂ Z.N] at this
        simpa [n1, mul_comm] using this.symm
      rw [vB V (cf α q hq j4) (by rw [eval_map_algebraMap, rt α q hq]) v, coeff_map, hV, n2, ← hV, map_mul,
        algebraMap_star_comm]
      simp only [coeff_map, hV, pow_eq_one_iff_of_nonneg zero_le he]
      by_contra! h2
      exact h01 ⟨lt_of_le_of_ne (valuation_reducedCharpoly_coeff_le_one Z hS hq j4 0) h2.1, lt_of_le_of_ne (valuation_reducedCharpoly_coeff_le_one Z hS hq j4 1) h2.2⟩

end UnitaryTraceComparison.LandherrPencil

theorem UnitaryTraceComparison.tLand : UnitaryTraceComparison.LandherrTheoremHolds := fun _ _ _ _ _ _ _ _ _ _ _ _ _ Z A hn _ _ _ => UnitaryTraceComparison.LandherrPencil.land Z hn A
