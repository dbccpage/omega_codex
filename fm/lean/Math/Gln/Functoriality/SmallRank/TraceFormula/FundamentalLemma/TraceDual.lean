import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.KappaLatticeIdentity
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FractionalIdeals
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteFourierExpansion
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl

theorem epsilonEqOne_holds : EpsilonEqOne := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hd hr₁ hr₂ h hO
  obtain ⟨hfd, hnd⟩ := LatticeSignEpsilon.fst_data hd
  obtain ⟨o, ho⟩ : ∃ o : Quotient (torusOrbitSetoid a b A₁), Quotient.out o ∈ SelfDualStableLattices (a := a) (b := b) l₁ X₁ (h : A₁) := by
    by_contra hc
    push Not at hc
    refine hO ?_
    unfold SelfDualOrbitCount
    exact finsum_eq_zero_of_forall_eq_zero fun o => if_neg (hc o)
  obtain ⟨hL, hst, hp⟩ := ho
  exact IntegralClosureIndex.eps_one hd.1 hd.2.1 hnd h hL (fun y hy => (hst y hy).2) hp

theorem epsilonTwist_holds : EpsilonTwist := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hd hr₁ hr₂ h
  obtain ⟨hfd, hnd⟩ := LatticeSignEpsilon.fst_data hd
  exact LatticeSignEpsilon.eps_h hd.1 hd.2.1 hnd h

end UnitaryTraceFormula.Fl
end
end
section
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.DualLatticeEta
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}

theorem good_lam (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) : LatticeVolumeRatio.Good (fun x y : A => lam (x * y)) where
  add x x' y := by simp [add_mul]
  smul c x y := by simp [smul_mul_assoc]
  symm x y := by simp [mul_comm]
  nd := hnd

theorem mem_dualLattice_iff_norm_le_one [IsUltrametricDist F] (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) {L : Submodule (oF F) A} {y : A} :
    y ∈ dl lam L ↔ ∀ x ∈ L, ‖lam (x * y)‖ ≤ 1 :=
  LatticeVolumeRatio.mem_perp (good_lam hnd)

theorem lat_RX' (hD : NondegenerateFunctionalData F q ϖ X lam) : Lat (F := F) (MonogenicOrder (F := F) X) := isLattice_monogenicOrder hD.1 hD.2.2.1 hD.2.2.2.1

theorem le_dual [IsUltrametricDist F] (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) {L : Submodule (oF F) A}
    (hX : ∀ y ∈ L, X * y ∈ L) {y : Aˣ} (hy : ∀ x ∈ L, ‖lam (x * (y : A))‖ ≤ 1) :
    L ≤ dl lam (sc y (MonogenicOrder (F := F) X)) := by
  intro z hz
  rw [mem_dualLattice_iff_norm_le_one hnd]
  intro x hx
  rw [mem_sc] at hx
  have := hy _ (monogenicOrder_mul_mem hX hx hz)
  have e : ((y⁻¹ : Aˣ) : A) * x * z * (y : A) = x * z := by
    calc ((y⁻¹ : Aˣ) : A) * x * z * (y : A) = (((y⁻¹ : Aˣ) : A) * (y : A)) * (x * z) := by ring
      _ = x * z := by simp
  rwa [e] at this

theorem sc_le_of_mem {L : Submodule (oF F) A} (hX : ∀ y ∈ L, X * y ∈ L) {x : Aˣ} (hx : (x : A) ∈ L) :
    sc x (MonogenicOrder (F := F) X) ≤ L := by
  intro z hz
  rw [mem_sc] at hz
  have := monogenicOrder_mul_mem hX hz hx
  have e : ((x⁻¹ : Aˣ) : A) * z * (x : A) = z := by
    calc ((x⁻¹ : Aˣ) : A) * z * (x : A) = (((x⁻¹ : Aˣ) : A) * (x : A)) * z := by ring
      _ = z := by simp
  rwa [e] at this

theorem isLattice_dualLattice (hD : NondegenerateFunctionalData F q ϖ X lam) {L : Submodule (oF F) A} (hL : Lat (F := F) L) : Lat (F := F) (dl lam L) := by
  haveI := hD.1.ultra
  haveI := hD.2.1
  exact LatticeVolumeRatio.lat_perp hD.1 (good_lam hD.2.2.2.2) hL

theorem fs0 : StableLatticeFiniteness := by
  intro F _ q ϖ A _ _ X lam hD x y
  haveI := hD.1.ultra
  haveI := hD.2.1
  have hnd := hD.2.2.2.2
  have hR := lat_RX' hD
  refine (fin_between hD.1 (lat_sc hD.1 x hR) (isLattice_dualLattice hD (lat_sc hD.1 y hR))).subset ?_
  rintro L ⟨⟨hL, hX⟩, hx, hy⟩
  exact ⟨sc_le_of_mem hX hx, le_dual hnd hX ((mem_dualLattice_iff_norm_le_one hnd).1 hy)⟩

theorem mem_iff_one_mem_and_mem_dualLattice (hD : NondegenerateFunctionalData F q ϖ X lam) (c : Aˣ) (L : Submodule (oF F) A) :
    L ∈ IntegralStableOverlattices X lam (c : A) ↔ L ∈ StableLatticesUnder F X ∧ (1 : A) ∈ L ∧ (c : A) ∈ dl lam L := by
  haveI := hD.1.ultra
  haveI := hD.2.1
  have hnd := hD.2.2.2.2
  have hR := lat_RX' hD
  constructor
  · rintro ⟨h1, hX, hc⟩
    have hc' : ∀ x ∈ L, ‖lam (x * (c : A))‖ ≤ 1 := fun x hx => by rw [mul_comm]; exact hc x hx
    have hle := le_dual hnd hX hc'
    have hfg := LatticeVolumeRatio.fg_of_le hD.1 (isLattice_dualLattice hD (lat_sc hD.1 c hR)).1 hle
    exact ⟨⟨LatticeVolumeRatio.lat_mono hR h1 hfg, hX⟩, h1 (Submodule.subset_span ⟨0, by simp⟩), (mem_dualLattice_iff_norm_le_one hnd).2 hc'⟩
  · rintro ⟨⟨hL, hX⟩, h1, hc⟩
    refine ⟨monogenicOrder_le hX h1, hX, fun y hy => ?_⟩
    rw [mul_comm]; exact (mem_dualLattice_iff_norm_le_one hnd).1 hc y hy

theorem latticeSign_of_le (hq : LF F q ϖ) {L : Submodule (oF F) A} (hL : Lat (F := F) L) (hR : Lat (F := F) (MonogenicOrder (F := F) X))
    (h : MonogenicOrder (F := F) X ≤ L) : sg q X L = (-1 : ℤ) ^ len q L (MonogenicOrder (F := F) X) := by
  unfold sg
  rw [chi_le hq hL hR h]
  simp [len, ix]

theorem cw : GeneralLinearCountEqSigned := by
  intro F _ q ϖ A _ _ X lam hD c
  have hR := lat_RX' hD
  unfold LinearLatticeCount SignedLatticeCount
  rw [finsum_set_coe_eq_finsum_mem (s := StableLatticesUnder F X) (f := fun L => sg q X L * if (1 : A) ∈ L ∧ (c : A) ∈ dl lam L then 1 else 0),
    finsum_mem_def, finsum_mem_def]
  congr 1
  funext L
  by_cases hG : L ∈ IntegralStableOverlattices X lam (c : A)
  · have h := (mem_iff_one_mem_and_mem_dualLattice hD c L).1 hG
    have hG' : L ∈ {Λ : Submodule (oF F) A | MonogenicOrder X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam (c * y)‖ ≤ 1} := hG
    rw [Set.indicator_of_mem hG', Set.indicator_of_mem h.1, if_pos h.2, mul_one, latticeSign_of_le hD.1 h.1.1 hR hG.1]
  · have hG' : L ∉ {Λ : Submodule (oF F) A | MonogenicOrder X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam (c * y)‖ ≤ 1} := hG
    rw [Set.indicator_of_notMem hG']
    by_cases hl : L ∈ StableLatticesUnder F X
    · rw [Set.indicator_of_mem hl, if_neg (fun h => hG ((mem_iff_one_mem_and_mem_dualLattice hD c L).2 ⟨hl, h⟩)), mul_zero]
    · rw [Set.indicator_of_notMem hl]

end UnitaryTraceFormula.DualLatticeEta
end
end
section
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.DualLatticeEta
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}

theorem chi_sc' [FiniteDimensional F A] (h : LF F q ϖ) (u : Aˣ) {M : Submodule (oF F) A} (hM : Lat (F := F) M) :
    ‖Algebra.norm F (u : A)‖ = ‖ϖ‖ ^ chi q M (sc u M) := by
  obtain ⟨n, e, k, h1, h2⟩ := nf h hM (lat_sc h u hM)
  let g : A ≃ₗ[F] A := LinearEquiv.ofLinear (LinearMap.mulLeft F (u : A)) (LinearMap.mulLeft F ((u⁻¹ : Aˣ) : A))
    (by ext; simp) (by ext; simp)
  have hg : ∀ y, g y ∈ box h e k ↔ y ∈ box h e 0 := by
    intro y
    rw [← h2, ← h1, mem_sc]
    show ((u⁻¹ : Aˣ) : A) * ((u : A) * y) ∈ M ↔ _
    simp
  have h3 := det_box h e k g hg
  rw [h2]
  rw [h1, chi_box]
  simp only [Pi.zero_apply, sub_zero]
  rw [← h3, Algebra.norm_apply]
  rfl

theorem etaE_eq [FiniteDimensional F A] (h : LF F q ϖ) (t : Aˣ) {M : Submodule (oF F) A} (hM : Lat (F := F) M) :
    elementNormParitySign ϖ (t : A) = (-1) ^ (chi q M (sc t M)).natAbs := by
  have hs := chi_sc' h t hM
  have e : (Classical.epsilon fun m : ℤ => ‖Algebra.norm F (t : A)‖ = ‖ϖ‖ ^ m) = chi q M (sc t M) :=
    norm_uniformizer_zpow_injective h ((Classical.epsilon_spec (p := fun m : ℤ => ‖Algebra.norm F (t : A)‖ = ‖ϖ‖ ^ m) ⟨_, hs⟩).symm.trans hs)
  unfold elementNormParitySign
  rw [e]

theorem sign_add (m n : ℤ) : (-1 : ℤ) ^ (m + n).natAbs = (-1) ^ m.natAbs * (-1) ^ n.natAbs := by
  rcases Int.even_or_odd m with hm | hm <;> rcases Int.even_or_odd n with hn | hn
  · rw [(Int.natAbs_even.2 hm).neg_one_pow, (Int.natAbs_even.2 hn).neg_one_pow, (Int.natAbs_even.2 (hm.add hn)).neg_one_pow]; rfl
  · rw [(Int.natAbs_even.2 hm).neg_one_pow, (Int.natAbs_odd.2 hn).neg_one_pow, (Int.natAbs_odd.2 (hm.add_odd hn)).neg_one_pow]; rfl
  · rw [(Int.natAbs_odd.2 hm).neg_one_pow, (Int.natAbs_even.2 hn).neg_one_pow, (Int.natAbs_odd.2 (hm.add_even hn)).neg_one_pow]; rfl
  · rw [(Int.natAbs_odd.2 hm).neg_one_pow, (Int.natAbs_odd.2 hn).neg_one_pow, (Int.natAbs_even.2 (hm.add_odd hn)).neg_one_pow]; rfl

theorem latticeSign_unit_scale [FiniteDimensional F A] (h : LF F q ϖ) (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (t : Aˣ) {L : Submodule (oF F) A}
    (hL : Lat (F := F) L) : sg q X (sc t L) = elementNormParitySign ϖ (t : A) * sg q X L := by
  have e := chi_add h (lat_sc h t hL) hL hR
  rw [etaE_eq h t hL]
  unfold sg
  rw [← e, chi_neg, sign_add, Int.natAbs_neg]

def scE (h : LF F q ϖ) (t : Aˣ) : StableLatticesUnder F X ≃ StableLatticesUnder F X where
  toFun L := ⟨sc t L.1, lat_sc h t L.2.1, sc_X L.2.2 t⟩
  invFun L := ⟨sc t⁻¹ L.1, lat_sc h t⁻¹ L.2.1, sc_X L.2.2 t⁻¹⟩
  left_inv L := Subtype.ext (sc_inv_sc t L.1)
  right_inv L := Subtype.ext (sc_sc_inv t L.1)

theorem mem_dualLattice_unit_scale [IsUltrametricDist F] (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (t : Aˣ) (L : Submodule (oF F) A) (y : A) :
    y ∈ dl lam (sc t L) ↔ (t : A) * y ∈ dl lam L := by
  rw [mem_dualLattice_iff_norm_le_one hnd, mem_dualLattice_iff_norm_le_one hnd]
  constructor
  · intro hy x hx
    have := hy ((t : A) * x) (by rw [mem_sc]; simpa using hx)
    rwa [show (t : A) * x * y = x * ((t : A) * y) by ring] at this
  · intro hy x hx
    rw [mem_sc] at hx
    have := hy _ hx
    rwa [show ((t⁻¹ : Aˣ) : A) * x * ((t : A) * y) = x * y by
      calc ((t⁻¹ : Aˣ) : A) * x * ((t : A) * y) = (((t⁻¹ : Aˣ) : A) * (t : A)) * (x * y) := by ring
        _ = x * y := by simp] at this

theorem eta_sq [FiniteDimensional F A] (t : Aˣ) : elementNormParitySign ϖ (t : A) * elementNormParitySign ϖ (t : A) = 1 := by
  unfold elementNormParitySign
  rw [← mul_pow]; simp

theorem ws : SignedCountScaling := by
  intro F _ q ϖ A _ _ X lam hD t x y
  haveI := hD.1.ultra
  haveI := hD.2.1
  have hnd := hD.2.2.2.2
  have hR := lat_RX' hD
  unfold SignedLatticeCount
  rw [← finsum_comp_equiv (scE (X := X) hD.1 t) (f := fun L : StableLatticesUnder F X => sg q X L.1 * if (t : A) * x ∈ L.1 ∧ y ∈ dl lam L.1 then 1 else 0)]
  have key : ∀ L : StableLatticesUnder F X, sg q X (scE (X := X) hD.1 t L).1 *
      (if (t : A) * x ∈ (scE (X := X) hD.1 t L).1 ∧ y ∈ dl lam (scE (X := X) hD.1 t L).1 then 1 else 0) =
      elementNormParitySign ϖ (t : A) • (sg q X L.1 * if x ∈ L.1 ∧ (t : A) * y ∈ dl lam L.1 then 1 else 0) := by
    intro L
    show sg q X (sc t L.1) * (if (t : A) * x ∈ sc t L.1 ∧ y ∈ dl lam (sc t L.1) then 1 else 0) = _
    have e : (t : A) * x ∈ sc t L.1 ↔ x ∈ L.1 := by rw [mem_sc]; simp
    rw [latticeSign_unit_scale hD.1 hR t L.2.1, mem_dualLattice_unit_scale hnd, e, smul_eq_mul, mul_assoc]
  simp only [key]
  rw [← smul_finsum, smul_eq_mul, ← mul_assoc, eta_sq, one_mul]

end UnitaryTraceFormula.DualLatticeEta
end
end
section
noncomputable section
namespace UnitaryTraceFormula.Fl

theorem cw : GeneralLinearCountEqSigned := UnitaryTraceFormula.DualLatticeEta.cw
theorem ws : SignedCountScaling := UnitaryTraceFormula.DualLatticeEta.ws
theorem fs0 : StableLatticeFiniteness := UnitaryTraceFormula.DualLatticeEta.fs0

end UnitaryTraceFormula.Fl
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon

variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F} {A : Type} [CommRing A] [Algebra F A]

lemma int_F {x : F} (hx : ‖x‖ ≤ 1) : IsIntegral (oF F) (algebraMap F A x) := by
  have : algebraMap F A x = algebraMap (oF F) A ⟨x, Subring.subset_closure hx⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

lemma isIntegral_algebraMap_baseChange_of_norm_le_one {x : F} (hx : ‖x‖ ≤ 1) : IsIntegral (oF F) (algebraMap F (QuadraticBaseChange₂ a b A) x) := by
  have : algebraMap F (QuadraticBaseChange₂ a b A) x = algebraMap (oF F) (QuadraticBaseChange₂ a b A) ⟨x, Subring.subset_closure hx⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

lemma int_AB {x : A} (hx : IsIntegral (oF F) x) : IsIntegral (oF F) (algebraMap A (QuadraticBaseChange₂ a b A) x) := hx.algebraMap

lemma isIntegral_of_isIntegral_algebraMap_baseChange {x : A} (hx : IsIntegral (oF F) (algebraMap A (QuadraticBaseChange₂ a b A) x)) : IsIntegral (oF F) x :=
  (CompatibilityTheory.isIntegral_algebraMap_iff QuadraticAlgebra.algebraMap_injective).1 hx

lemma algebraMap_quadraticBaseChange_tower (x : F) : algebraMap F (QuadraticBaseChange₂ a b A) x = algebraMap A (QuadraticBaseChange₂ a b A) (algebraMap F A x) := rfl

lemma mk_eq (z : QuadraticBaseChange₂ a b A) : z = algebraMap A (QuadraticBaseChange₂ a b A) z.re + algebraMap A (QuadraticBaseChange₂ a b A) z.im * (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) := by
  ext <;> simp

theorem isIntegral_iff_isIntegral_re_and_im (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (z : QuadraticBaseChange₂ a b A) :
    IsIntegral (oF F) z ↔ IsIntegral (oF F) z.re ∧ IsIntegral (oF F) z.im := by
  haveI := hF.ultra
  haveI := hF.ch
  constructor
  · intro hz
    have hD := disc_unit hF hq
    have hD0 : b ^ 2 + 4 * a ≠ 0 := by intro e; simp [e] at hD
    have hs := star_int hz
    set w : QuadraticBaseChange₂ a b A := (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) - star (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) with hw
    have hwi : IsIntegral (oF F) w := (isIntegral_omega₂ hF hq).sub (star_int (isIntegral_omega₂ hF hq))
    have e1 : algebraMap A (QuadraticBaseChange₂ a b A) z.im = (z - star z) * w * algebraMap F (QuadraticBaseChange₂ a b A) (b ^ 2 + 4 * a)⁻¹ := by
      have ew : w * w = algebraMap F (QuadraticBaseChange₂ a b A) (b ^ 2 + 4 * a) := by
        have e5 : algebraMap F A (b ^ 2 + 4 * a) = algebraMap F A b ^ 2 + 4 * algebraMap F A a := by
          simp only [map_add, map_mul, map_pow, map_ofNat]
        rw [hw, algebraMap_quadraticBaseChange_tower, e5]; ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
          QuadraticAlgebra.im_sub, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im] <;> ring
      have e2 : z - star z = algebraMap A (QuadraticBaseChange₂ a b A) z.im * w := by
        rw [QuadraticAlgebra.sub_star, hw, Algebra.smul_def]; rfl
      rw [e2]
      have e4 : algebraMap A (QuadraticBaseChange₂ a b A) z.im * w * w * algebraMap F (QuadraticBaseChange₂ a b A) (b ^ 2 + 4 * a)⁻¹ =
          algebraMap A (QuadraticBaseChange₂ a b A) z.im * (algebraMap F (QuadraticBaseChange₂ a b A) (b ^ 2 + 4 * a) * algebraMap F (QuadraticBaseChange₂ a b A) (b ^ 2 + 4 * a)⁻¹) := by
        rw [← ew]; ring
      rw [e4, ← map_mul, mul_inv_cancel₀ hD0, map_one, mul_one]
    have him : IsIntegral (oF F) z.im := by
      apply isIntegral_of_isIntegral_algebraMap_baseChange (a := a) (b := b)
      rw [e1]
      refine ((hz.sub hs).mul hwi).mul (isIntegral_algebraMap_baseChange_of_norm_le_one ?_)
      rw [norm_inv, hD, inv_one]
    refine ⟨isIntegral_of_isIntegral_algebraMap_baseChange (a := a) (b := b) ?_, him⟩
    have e3 : algebraMap A (QuadraticBaseChange₂ a b A) z.re = z - algebraMap A (QuadraticBaseChange₂ a b A) z.im * (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) := by
      ext <;> simp
    rw [e3]
    exact hz.sub ((int_AB him).mul (isIntegral_omega₂ hF hq))
  · rintro ⟨h1, h2⟩
    rw [mk_eq z]
    exact (int_AB h1).add ((int_AB h2).mul (isIntegral_omega₂ hF hq))

lemma quadraticTrace_eq_two_mul_re_add (z : QuadraticBaseChange₂ a b A) : trB z = 2 * z.re + algebraMap F A b * z.im := rfl

lemma isIntegral_quadraticTrace_of_unramified (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {z : QuadraticBaseChange₂ a b A} (hz : IsIntegral (oF F) z) : IsIntegral (oF F) (trB z) := by
  haveI := hF.ch
  obtain ⟨h1, h2⟩ := (isIntegral_iff_isIntegral_re_and_im hF hq z).1 hz
  rw [quadraticTrace_eq_two_mul_re_add]
  have h2' : IsIntegral (oF F) (2 : A) := by
    have : (2 : A) = algebraMap F A 2 := (map_ofNat _ 2).symm
    rw [this]; exact int_F (by
      haveI := hF.ultra
      have := IsUltrametricDist.norm_natCast_le_one F 2
      simpa using this)
  exact (h2'.mul h1).add ((int_F hq.2.1).mul h2)

lemma quadraticTrace_scalar_mul (c : A) (z : QuadraticBaseChange₂ a b A) : trB ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * z) = c * trB z := by
  rw [quadraticTrace_eq_two_mul_re_add, quadraticTrace_eq_two_mul_re_add]; simp; ring

lemma quadraticTrace_star_omega_mul (y : QuadraticBaseChange₂ a b A) : trB (star (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y) = algebraMap F A b * y.re - 2 * algebraMap F A a * y.im := by
  rw [quadraticTrace_eq_two_mul_re_add]; simp; ring

theorem isIntegral_of_forall_isIntegral_quadraticTrace (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {y : QuadraticBaseChange₂ a b A}
    (hy : ∀ x : QuadraticBaseChange₂ a b A, IsIntegral (oF F) x → IsIntegral (oF F) (trB (star x * y))) : IsIntegral (oF F) y := by
  haveI := hF.ch
  haveI := hF.ultra
  have hD := disc_unit hF hq
  have hD0 : b ^ 2 + 4 * a ≠ 0 := by intro e; simp [e] at hD
  have t1 := hy 1 isIntegral_one
  have t2 := hy _ (isIntegral_omega₂ hF hq)
  rw [star_one, one_mul, quadraticTrace_eq_two_mul_re_add] at t1
  rw [quadraticTrace_star_omega_mul] at t2
  have h2 : IsIntegral (oF F) (2 : A) := by
    have : (2 : A) = algebraMap F A 2 := (map_ofNat _ 2).symm
    rw [this]; exact int_F (by simpa using IsUltrametricDist.norm_natCast_le_one F 2)
  have hDi : IsIntegral (oF F) (algebraMap F A (b ^ 2 + 4 * a)⁻¹) := int_F (by rw [norm_inv, hD, inv_one])
  have ha := int_F (A := A) hq.1
  have hb := int_F (A := A) hq.2.1
  have er : y.re = algebraMap F A (b ^ 2 + 4 * a)⁻¹ * (2 * algebraMap F A a * (2 * y.re + algebraMap F A b * y.im) +
      algebraMap F A b * (algebraMap F A b * y.re - 2 * algebraMap F A a * y.im)) := by
    have : algebraMap F A (b ^ 2 + 4 * a)⁻¹ * algebraMap F A (b ^ 2 + 4 * a) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hD0, map_one]
    calc y.re = algebraMap F A (b ^ 2 + 4 * a)⁻¹ * algebraMap F A (b ^ 2 + 4 * a) * y.re := by rw [this, one_mul]
      _ = _ := by simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have ei : y.im = algebraMap F A (b ^ 2 + 4 * a)⁻¹ * (algebraMap F A b * (2 * y.re + algebraMap F A b * y.im) -
      2 * (algebraMap F A b * y.re - 2 * algebraMap F A a * y.im)) := by
    have : algebraMap F A (b ^ 2 + 4 * a)⁻¹ * algebraMap F A (b ^ 2 + 4 * a) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hD0, map_one]
    calc y.im = algebraMap F A (b ^ 2 + 4 * a)⁻¹ * algebraMap F A (b ^ 2 + 4 * a) * y.im := by rw [this, one_mul]
      _ = _ := by simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  refine (isIntegral_iff_isIntegral_re_and_im hF hq y).2 ⟨?_, ?_⟩
  · rw [er]; exact hDi.mul (((h2.mul ha).mul t1).add (hb.mul t2))
  · rw [ei]; exact hDi.mul ((hb.mul t1).sub (h2.mul t2))

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
