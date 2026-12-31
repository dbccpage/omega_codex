import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FractionalIdeals
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteFourierExpansion
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}

theorem isReduced_quadraticAlgebra (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) [IsReduced A] : IsReduced (QuadraticBaseChange₂ a b A) := by
  have hΔ : b ^ 2 + 4 * a ≠ 0 := by
    intro e
    have := disc_unit h hq
    simp [e] at this
  have htr : ∀ z : QuadraticBaseChange₂ a b A, IsNilpotent z → 2 * z.re + algebraMap F A b * z.im = 0 := by
    intro z hz
    have h1 : IsNilpotent (star z) := by
      obtain ⟨n, hn⟩ := hz
      exact ⟨n, by rw [← star_pow, hn, star_zero]⟩
    have h2 : IsNilpotent (z + star z) := (Commute.all _ _).isNilpotent_add hz h1
    have h3 : z + star z = algebraMap A (QuadraticBaseChange₂ a b A) (2 * z.re + algebraMap F A b * z.im) :=
      QuadraticAlgebra.ext (by simp; ring) (by simp)
    rw [h3] at h2
    exact ((IsNilpotent.map_iff QuadraticAlgebra.algebraMap_injective).1 h2).eq_zero
  refine ⟨fun z hz => ?_⟩
  have e1 := htr z hz
  have hw : IsNilpotent ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * z) := by
    rw [mul_comm]; exact (Commute.all _ _).isNilpotent_mul_right hz
  have e2 := htr _ hw
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, zero_add, one_mul, mul_one] at e2
  have hs : (b ^ 2 + 4 * a) • z.im = 0 := by
    rw [Algebra.smul_def]
    simp only [map_add, map_pow, map_mul, map_ofNat]
    linear_combination 2 * e2 - algebraMap F A b * e1
  have hr : (b ^ 2 + 4 * a) • z.re = 0 := by
    rw [Algebra.smul_def]
    simp only [map_add, map_pow, map_mul, map_ofNat]
    linear_combination (2 * algebraMap F A a + algebraMap F A b ^ 2) * e1 - algebraMap F A b * e2
  ext
  · simpa using (smul_eq_zero.1 hr).resolve_left hΔ
  · simpa using (smul_eq_zero.1 hs).resolve_left hΔ

def IsStableQuadraticLattice (a b : F) (X : A) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : Prop :=
  ∀ y ∈ L, (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L ∧ (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L

def SDc (lam : A →ₗ[F] F) (c : A) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : Prop :=
  ∀ y, y ∈ L ↔ ∀ x ∈ L, IsIntegralQuadraticElement (baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y))

theorem bU_eq_two_mul_lamB (lam : A →ₗ[F] F) (c : A) (x y : QuadraticBaseChange₂ a b A) : bU lam c x y =
    2 * (baseChangeFunctional (a := a) (b := b) lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y)).re +
      b * (baseChangeFunctional (a := a) (b := b) lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y)).im := by
  unfold bU trB baseChangeFunctional
  generalize (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y = W
  have : 2 * W.re + algebraMap F A b * W.im = (2 : F) • W.re + b • W.im := by
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat]
  rw [this]; simp

theorem bU_omega_mul_left (lam : A →ₗ[F] F) (c : A) (x y : QuadraticBaseChange₂ a b A) : bU lam c ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * x) y =
    b * (baseChangeFunctional (a := a) (b := b) lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y)).re -
      2 * a * (baseChangeFunctional (a := a) (b := b) lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y)).im := by
  have e : (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * x) * y = star (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y) := by
    rw [star_mul]; ring
  unfold bU trB baseChangeFunctional
  rw [e]
  generalize (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y = W
  have : 2 * (star (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * W).re + algebraMap F A b * (star (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * W).im =
      b • W.re - (2 * a) • W.im := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      Algebra.smul_def, map_mul, map_ofNat]
    ring
  rw [this]; simp

theorem forall_integral_form_iff_norm_le_one (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {c : A} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hL : ∀ y ∈ L, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L) (y : QuadraticBaseChange₂ a b A) :
    (∀ x ∈ L, IsIntegralQuadraticElement (baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y))) ↔ ∀ x ∈ L, ‖bU lam c x y‖ ≤ 1 := by
  haveI := h.ch
  constructor
  · intro hx x hxL
    obtain ⟨h1, h2⟩ := hx x hxL
    rw [bU_eq_two_mul_lamB]
    have m2 : (2 : F) ∈ oF F := by
      have : (2 : F) = ((2 : ℕ) : F) := by norm_num
      rw [this]; exact natCast_mem _ 2
    exact (mem_integers_iff_norm_le_one₁₈ h).1 (add_mem (mul_mem m2 ((mem_integers_iff_norm_le_one₁₈ h).2 h1)) (mul_mem ((mem_integers_iff_norm_le_one₁₈ h).2 hq.2.1) ((mem_integers_iff_norm_le_one₁₈ h).2 h2)))
  · intro hx x hxL
    have e1 := hx x hxL
    have e2 := hx _ (hL x hxL)
    rw [bU_eq_two_mul_lamB] at e1
    rw [bU_omega_mul_left] at e2
    exact dual_int h hq e1 e2

theorem perp_sd (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (c : Aˣ)
    {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hS : IsStableQuadraticLattice a b X L) (hD : SDc lam (c : A) L) : perp (bU lam (c : A)) L = L := by
  haveI := h.ultra
  ext y
  rw [LatticeVolumeRatio.mem_perp (LatticeVolumeRatio.good_unitaryPairing h hq hnd c), ← forall_integral_form_iff_norm_le_one h hq (fun y hy => (hS y hy).2), ← hD y]

def dbl (a b : F) (M : Submodule (oF F) A) : Submodule (oF F) (QuadraticBaseChange₂ a b A) where
  carrier := {z | z.re ∈ M ∧ z.im ∈ M}
  add_mem' := by
    intro x y hx hy
    exact ⟨M.add_mem hx.1 hy.1, M.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨M.zero_mem, M.zero_mem⟩
  smul_mem' := by
    intro c x hx
    exact ⟨M.smul_mem c hx.1, M.smul_mem c hx.2⟩

theorem lat_dbl (h : LF F q ϖ) {M : Submodule (oF F) A} (hM : Lat (F := F) M) : Lat (F := F) (dbl a b M) := by
  haveI := h.ultra
  let g : (A × A) →ₗ[oF F] QuadraticBaseChange₂ a b A :=
    { toFun := fun p => ⟨p.1, p.2⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have e : dbl a b M = (M.prod M).map g := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.re, z.im), ⟨hz.1, hz.2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp.1, hp.2⟩
  refine LatticeVolumeRatio.lat_of_pow h (e ▸ (hM.1.prod hM.1).map g) fun x => ?_
  obtain ⟨c, hc⟩ := bdd_pt h hM x.re
  obtain ⟨d, hd⟩ := bdd_pt h hM x.im
  refine ⟨c + d, ?_, ?_⟩
  · show ϖ ^ (c + d) • x.re ∈ M
    rw [pow_add, mul_comm, mul_smul]; exact smul_mem_lattice_of_norm_le_one h hc (norm_uniformizer_pow_le_one h d)
  · show ϖ ^ (c + d) • x.im ∈ M
    rw [pow_add, mul_smul]; exact smul_mem_lattice_of_norm_le_one h hd (norm_uniformizer_pow_le_one h c)

theorem order_mul_mem_of_stable {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hS : IsStableQuadraticLattice a b X L) {r : A} {y : QuadraticBaseChange₂ a b A} (hr : r ∈ MonogenicOrder (F := F) X) (hy : y ∈ L) :
    (⟨r, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    induction n with
    | zero =>
      have : (⟨X ^ 0, 0⟩ : QuadraticBaseChange₂ a b A) = 1 := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      show (⟨X ^ 0, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L
      rw [this, one_mul]; exact hy
    | succ n ih =>
      have := (hS _ ih).1
      have e : (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * ((⟨X ^ n, 0⟩ : QuadraticBaseChange₂ a b A) * y) = (⟨X ^ (n + 1), 0⟩ : QuadraticBaseChange₂ a b A) * y := by
        rw [← mul_assoc]; congr 1; ext <;> simp [pow_succ, mul_comm]
      rwa [e] at this
  | zero =>
    have : (⟨0, 0⟩ : QuadraticBaseChange₂ a b A) = 0 := rfl
    simp [this]
  | add u v _ _ hu hv =>
    have : (⟨u + v, 0⟩ : QuadraticBaseChange₂ a b A) * y = (⟨u, 0⟩ : QuadraticBaseChange₂ a b A) * y + (⟨v, 0⟩ : QuadraticBaseChange₂ a b A) * y := by
      rw [← add_mul]; congr 1; ext <;> simp
    rw [this]; exact L.add_mem hu hv
  | smul c u _ hu =>
    have : (⟨c • u, 0⟩ : QuadraticBaseChange₂ a b A) * y = c • ((⟨u, 0⟩ : QuadraticBaseChange₂ a b A) * y) := by
      rw [← smul_mul_assoc]; congr 1; ext <;> simp
    rw [this]; exact L.smul_mem c hu

theorem dbl_le {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hS : IsStableQuadraticLattice a b X L) (h1 : (1 : QuadraticBaseChange₂ a b A) ∈ L) : dbl a b (MonogenicOrder (F := F) X) ≤ L := by
  intro z hz
  have e : z = (⟨z.re, 0⟩ : QuadraticBaseChange₂ a b A) * 1 + (⟨z.im, 0⟩ : QuadraticBaseChange₂ a b A) * ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * 1) := by
    ext <;> simp
  rw [e]
  exact L.add_mem (order_mul_mem_of_stable hS hz.1 h1) (order_mul_mem_of_stable hS hz.2 (hS _ h1).2)

def StableSelfDualLatticesWithOne (a b : F) (lam : A →ₗ[F] F) (X c : A) : Set (Submodule (oF F) (QuadraticBaseChange₂ a b A)) :=
  {L | IsStableQuadraticLattice a b X L ∧ (1 : QuadraticBaseChange₂ a b A) ∈ L ∧ SDc lam c L}

section
variable [FiniteDimensional F A]

theorem stableSelfDualLatticesWithOne_le_perp (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (c : Aˣ)
    {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : L ∈ StableSelfDualLatticesWithOne a b lam X (c : A)) :
    L ≤ perp (bU lam (c : A)) (dbl a b (MonogenicOrder (F := F) X)) := by
  haveI := h.ultra
  have h1 := perp_sd h hq hnd c hL.1 hL.2.2
  have h2 := LatticeVolumeRatio.perp_anti (LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) h hq hnd c) (dbl_le hL.1 hL.2.1)
  rwa [h1] at h2

theorem isLattice_of_stableSelfDualLatticesWithOne (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (c : Aˣ)
    (hR : Lat (F := F) (MonogenicOrder (F := F) X)) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : L ∈ StableSelfDualLatticesWithOne a b lam X (c : A)) : Lat (F := F) L := by
  haveI := h.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  have hD := lat_dbl (a := a) (b := b) h hR
  exact LatticeVolumeRatio.lat_mono hD (dbl_le hL.1 hL.2.1)
    (LatticeVolumeRatio.fg_of_le h (LatticeVolumeRatio.lat_perp h (LatticeVolumeRatio.good_unitaryPairing h hq hnd c) hD).1 (stableSelfDualLatticesWithOne_le_perp h hq hnd c hL))

theorem finite_stableSelfDualLatticesWithOne (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (c : Aˣ)
    (hR : Lat (F := F) (MonogenicOrder (F := F) X)) : (StableSelfDualLatticesWithOne a b lam X (c : A)).Finite := by
  haveI := h.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  have hD := lat_dbl (a := a) (b := b) h hR
  exact (fin_between h hD (LatticeVolumeRatio.lat_perp h (LatticeVolumeRatio.good_unitaryPairing h hq hnd c) hD)).subset
    fun L hL => ⟨dbl_le hL.1 hL.2.1, stableSelfDualLatticesWithOne_le_perp h hq hnd c hL⟩

end

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {V : Type} [AddCommGroup V] [Module F V]

theorem latticeIndex_sup_span_singleton (h : LF F q ϖ) {D : Submodule (oF F) V} {v : V} (hv : v ∉ D) (hϖ : ϖ • v ∈ D) :
    ix (D ⊔ Submodule.span (oF F) {v}) D = q := by
  haveI := integers_isDiscreteValuationRing₄ h
  let D' := D ⊔ Submodule.span (oF F) {v}
  have hvD' : v ∈ D' := (le_sup_right : _ ≤ D') (Submodule.mem_span_singleton_self v)
  let φ : oF F →ₗ[oF F] (D' ⧸ D.comap D'.subtype) :=
    (Submodule.mkQ _) ∘ₗ (LinearMap.toSpanSingleton (oF F) D' ⟨v, hvD'⟩)
  have hφ : ∀ c, φ c = Submodule.Quotient.mk ⟨c • v, D'.smul_mem c hvD'⟩ := fun c => rfl
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨d, hd, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine ⟨c, ?_⟩
    rw [hφ]
    refine (Submodule.Quotient.eq _).2 ?_
    show c • v - (d + c • v) ∈ D
    have : c • v - (d + c • v) = -d := by abel
    rw [this]; exact D.neg_mem hd
  have hk : LinearMap.ker φ = Ideal.span {pi' h} := by
    ext c
    rw [LinearMap.mem_ker, hφ, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    show c • v ∈ D ↔ _
    constructor
    · intro hc
      by_contra hnd
      have hu : IsUnit c := by
        by_contra hnu
        have := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (pi_irr h)
        have h2 : c ∈ IsLocalRing.maximalIdeal (oF F) := (IsLocalRing.mem_maximalIdeal _).2 hnu
        rw [this, Ideal.mem_span_singleton] at h2
        exact hnd h2
      obtain ⟨u, rfl⟩ := hu
      apply hv
      have := D.smul_mem ((u⁻¹ : (oF F)ˣ) : oF F) hc
      simpa [smul_smul] using this
    · rintro ⟨d, rfl⟩
      rw [mul_comm, mul_smul]
      exact D.smul_mem d hϖ
  unfold ix
  have e : Nat.card (oF F ⧸ LinearMap.ker φ) = q := by rw [hk]; exact card_res h
  exact (Nat.card_congr (φ.quotKerEquivOfSurjective hs).toEquiv).symm.trans e

variable {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F}

theorem omega_mul_omega_mul (v : QuadraticBaseChange₂ a b A) : (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * v) = a • v + b • ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * v) := by
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.im_smul]
    simp only [Algebra.smul_def]; ring
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.im_smul]
    simp only [Algebra.smul_def]; ring

theorem even_latticeIndex (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {M : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hM : Lat (F := F) M)
    (hMω : ∀ y ∈ M, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ M) :
    ∀ n, ∀ D : Submodule (oF F) (QuadraticBaseChange₂ a b A), Lat (F := F) D → (∀ y ∈ D, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ D) → D ≤ M →
      Nat.log q (ix M D) = n → Even n := by
  haveI := h.ultra
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hD hDω hDM hn
  by_cases hEq : D = M
  · rw [hEq, latticeIndex_self₂] at hn
    simp at hn
    rw [← hn]; simp
  obtain ⟨x, hxM, hxD⟩ : ∃ x ∈ M, x ∉ D := by
    by_contra hc
    push_neg at hc
    exact hEq (le_antisymm hDM hc)
  have hex := bdd_pt h hD x
  let k := Nat.find hex
  have hk : ϖ ^ k • x ∈ D := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro e
    rw [e] at hk
    simp at hk
    exact hxD hk
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  let v := ϖ ^ l • x
  have hvD : v ∉ D := Nat.find_min hex (by omega : l < k)
  have hϖv : ϖ • v ∈ D := by
    have : ϖ • v = ϖ ^ k • x := by
      simp only [v, smul_smul]; rw [hl, pow_succ']
    rw [this]; exact hk
  have hvM : v ∈ M := smul_mem_lattice_of_norm_le_one h hxM (norm_uniformizer_pow_le_one h l)
  let w := (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * v
  have hwM : w ∈ M := hMω _ hvM
  have hϖw : ϖ • w ∈ D := by
    have := hDω _ hϖv
    rwa [mul_smul_comm] at this
  let D₁ := D ⊔ Submodule.span (oF F) {v}
  let D₂ := D₁ ⊔ Submodule.span (oF F) {w}
  have hD₁ : Lat (F := F) D₁ := LatticeVolumeRatio.lat_add_vec hD v
  have hD₂ : Lat (F := F) D₂ := LatticeVolumeRatio.lat_add_vec hD₁ w
  have hwD₁ : w ∉ D₁ := by
    intro hw
    obtain ⟨d, hd, y, hy, e⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    set α : F := (c : F) with hα
    have hα1 : ‖α‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₈ h).1 c.2
    have hp := hq.2.2 α hα1
    have hpn : α ^ 2 - b * α - a ≠ 0 := by
      intro e0; rw [e0] at hp; simp at hp
    have hcv : c • v = α • v := rfl
    have ed : d = w - α • v := by rw [← e, hcv]; abel
    have key : (α ^ 2 - b * α - a) • v = (b - α) • d - (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * d := by
      rw [ed, mul_sub, mul_smul_comm]
      show _ = (b - α) • (w - α • v) - ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * v) - α • w)
      rw [omega_mul_omega_mul]
      show _ = (b - α) • (w - α • v) - (a • v + b • w - α • w)
      module
    have hbα : ‖b - α‖ ≤ 1 := (norm_sub_le_max_norm₈ _ _).trans (max_le hq.2.1 hα1)
    have h1 : (α ^ 2 - b * α - a) • v ∈ D := by
      rw [key]
      exact D.sub_mem (smul_mem_lattice_of_norm_le_one h hd hbα) (hDω _ hd)
    have h2 := smul_mem_lattice_of_norm_le_one h h1 (x := (α ^ 2 - b * α - a)⁻¹) (by rw [norm_inv, hp]; simp)
    rw [inv_smul_smul₀ hpn] at h2
    exact hvD h2
  have i1 := latticeIndex_sup_span_singleton h hvD hϖv
  have i2 := latticeIndex_sup_span_singleton h hwD₁ ((le_sup_left : D ≤ D₁) hϖw)
  have hDD₁ : D ≤ D₁ := le_sup_left
  have hD₁D₂ : D₁ ≤ D₂ := le_sup_left
  have hD₂M : D₂ ≤ M := by
    refine sup_le (sup_le hDM ?_) ?_
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 hvM
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 hwM
  have hD₂ω : ∀ y ∈ D₂, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ D₂ := by
    have hvD₂ : v ∈ D₂ := hD₁D₂ ((le_sup_right : _ ≤ D₁) (Submodule.mem_span_singleton_self v))
    have hwD₂ : w ∈ D₂ := (le_sup_right : _ ≤ D₂) (Submodule.mem_span_singleton_self w)
    have hle : D₂ ≤ D₂.comap (LinearMap.mulLeft (oF F) (⟨0, 1⟩ : QuadraticBaseChange₂ a b A)) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · intro y hy
        exact hD₁D₂ (hDD₁ (hDω y hy))
      · refine (Submodule.span_singleton_le_iff_mem _ _).2 hwD₂
      · refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
        show (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * w ∈ D₂
        show (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * v) ∈ D₂
        rw [omega_mul_omega_mul]
        exact D₂.add_mem (smul_mem_lattice_of_norm_le_one h hvD₂ hq.1) (smul_mem_lattice_of_norm_le_one h hwD₂ hq.2.1)
    exact fun y hy => hle hy
  have l1 := log_mul h hM hD₂ hD (hDD₁.trans hD₁D₂) hD₂M
  have l2 := log_mul h hD₂ hD₁ hD hDD₁ hD₁D₂
  have hq1 := one_lt_q h
  have hlog : Nat.log q q = 1 := by simpa using Nat.log_pow hq1 1
  rw [show ix D₁ D = q from i1, hlog] at l2
  rw [show ix D₂ D₁ = q from i2, hlog] at l2
  have hn2 : n = Nat.log q (ix M D₂) + 2 := by omega
  have := ih (Nat.log q (ix M D₂)) (by omega) D₂ hD₂ hD₂ω hD₂M rfl
  rw [hn2]
  exact this.add even_two

theorem chi_even (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {L M : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : Lat (F := F) L) (hM : Lat (F := F) M)
    (hLω : ∀ y ∈ L, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L) (hMω : ∀ y ∈ M, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ M) : Even (chi q L M) := by
  have hI := lat_inf h hL hM
  have hIω : ∀ y ∈ L ⊓ M, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L ⊓ M := fun y hy => ⟨hLω y hy.1, hMω y hy.2⟩
  rw [chi_sub h hL hM hI inf_le_left inf_le_right]
  have e1 := even_latticeIndex h hq hL hLω _ _ hI hIω inf_le_left rfl
  have e2 := even_latticeIndex h hq hM hMω _ _ hI hIω inf_le_right rfl
  exact (Int.even_sub).2 ⟨fun _ => by exact_mod_cast e2, fun _ => by exact_mod_cast e1⟩

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}

def su (u : (QuadraticBaseChange₂ a b A)ˣ) : (QuadraticBaseChange₂ a b A)ˣ := Units.map (starRingEnd (QuadraticBaseChange₂ a b A)).toMonoidHom u

theorem val_starUnit (u : (QuadraticBaseChange₂ a b A)ˣ) : ((su u : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = star (u : QuadraticBaseChange₂ a b A) := rfl

theorem starUnit_mul (u v : (QuadraticBaseChange₂ a b A)ˣ) : su (u * v) = su u * su v := map_mul _ _ _
theorem starUnit_inv₂ (u : (QuadraticBaseChange₂ a b A)ˣ) : su u⁻¹ = (su u)⁻¹ := map_inv _ _
theorem su_su_eq_self (u : (QuadraticBaseChange₂ a b A)ˣ) : su (su u) = u := Units.ext (by simp [val_starUnit])

theorem unit_mul_star_eq_norm (u : (QuadraticBaseChange₂ a b A)ˣ) : (u : QuadraticBaseChange₂ a b A) * star (u : QuadraticBaseChange₂ a b A) = ⟨QuadraticAlgebra.norm (u : QuadraticBaseChange₂ a b A), 0⟩ :=
  (QuadraticAlgebra.algebraMap_norm_eq_mul_star _).symm

theorem star_alg (c : oF F) : star (algebraMap (oF F) (QuadraticBaseChange₂ a b A) c) = algebraMap (oF F) (QuadraticBaseChange₂ a b A) c := by
  rw [Algebra.algebraMap_eq_smul_one (A := QuadraticBaseChange₂ a b A) c]
  ext
  · simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem star_int {z : QuadraticBaseChange₂ a b A} (hz : IsIntegral (oF F) z) : IsIntegral (oF F) (star z) := by
  refine hz.map_of_comp_eq (RingHom.id _) (starRingEnd (QuadraticBaseChange₂ a b A)) ?_
  refine RingHom.ext fun c => ?_
  exact (star_alg c).symm

theorem mem_TT {t : (QuadraticBaseChange₂ a b A)ˣ} : t ∈ TT a b A ↔ star (t : QuadraticBaseChange₂ a b A) * t = 1 := by
  constructor
  · intro ht
    induction ht using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => simp
    | mul x y _ _ hx hy =>
      simp only [Units.val_mul, star_mul]
      calc _ = (star (x : QuadraticBaseChange₂ a b A) * x) * (star (y : QuadraticBaseChange₂ a b A) * y) := by ring
        _ = 1 := by rw [hx, hy, one_mul]
    | inv x _ hx =>
      have e : ((x⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = star (x : QuadraticBaseChange₂ a b A) := Units.inv_eq_of_mul_eq_one_left hx
      rw [e, star_star, mul_comm]; exact hx
  · exact fun ht => Subgroup.subset_closure ht

theorem inv_TT {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) : ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = star (t : QuadraticBaseChange₂ a b A) :=
  Units.inv_eq_of_mul_eq_one_left (mem_TT.1 ht)

theorem norm_TT {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) : QuadraticAlgebra.norm (t : QuadraticBaseChange₂ a b A) = 1 := by
  have h1 := unit_mul_star_eq_norm t
  rw [mul_comm, mem_TT.1 ht] at h1
  exact (congrArg QuadraticAlgebra.re h1).symm

theorem T0_le_TT : T0 a b A ≤ TT a b A := by
  refine (Subgroup.closure_le _).2 fun t ht => ?_
  exact Subgroup.subset_closure ht.1

theorem T0_int {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ T0 a b A) : t ∈ OAu (F := F) (QuadraticBaseChange₂ a b A) := by
  induction ht using Subgroup.closure_induction with
  | mem x hx =>
    refine Subgroup.subset_closure ⟨hx.2, ?_⟩
    rw [Units.inv_eq_of_mul_eq_one_left hx.1]
    exact star_int hx.2
  | one => exact Subgroup.one_mem _
  | mul x y _ _ hx hy => exact Subgroup.mul_mem _ hx hy
  | inv x _ hx => exact Subgroup.inv_mem _ hx

theorem selfDual_scale_of_mul_norm {c : A} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (u : (QuadraticBaseChange₂ a b A)ˣ)
    (hL : SDc lam (c * QuadraticAlgebra.norm (u : QuadraticBaseChange₂ a b A)) L) : SDc lam c (sc u L) := by
  intro y
  rw [mem_sc, hL]
  have key : ∀ x, (⟨c * QuadraticAlgebra.norm (u : QuadraticBaseChange₂ a b A), 0⟩ : QuadraticBaseChange₂ a b A) * star x * (((u⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * y) =
      (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star ((u : QuadraticBaseChange₂ a b A) * x) * y := by
    intro x
    have e1 : (⟨c * QuadraticAlgebra.norm (u : QuadraticBaseChange₂ a b A), 0⟩ : QuadraticBaseChange₂ a b A) = (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * ((u : QuadraticBaseChange₂ a b A) * star (u : QuadraticBaseChange₂ a b A)) := by
      rw [unit_mul_star_eq_norm]; ext <;> simp
    rw [e1, star_mul]
    calc _ = (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * (star (u : QuadraticBaseChange₂ a b A) * star x * y) * ((u : QuadraticBaseChange₂ a b A) * ((u⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A)) := by ring
      _ = _ := by rw [Units.mul_inv, mul_one]; ring
  constructor
  · intro h1 x hx
    have := h1 _ hx
    rw [key] at this
    simpa using this
  · intro h1 x hx
    rw [key]
    exact h1 _ (by rw [mem_sc]; simpa using hx)

theorem St_sc {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hS : IsStableQuadraticLattice a b X L) (u : (QuadraticBaseChange₂ a b A)ˣ) : IsStableQuadraticLattice a b X (sc u L) := by
  intro y hy
  rw [mem_sc] at hy
  have := hS _ hy
  refine ⟨?_, ?_⟩
  · rw [mem_sc, mul_left_comm]; exact this.1
  · rw [mem_sc, mul_left_comm]; exact this.2

theorem bilinForm_mul_left_eq_star_mul_right (c : A) (u x y : QuadraticBaseChange₂ a b A) : bU lam c (u * x) y = bU lam c x (star u * y) := by
  unfold bU
  congr 2
  rw [star_mul]; ring

theorem perp_scale_eq_scale_starUnit_inv (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (c : Aˣ) (u : (QuadraticBaseChange₂ a b A)ˣ)
    (M : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : perp (bU lam (c : A)) (sc u M) = sc (su u)⁻¹ (perp (bU lam (c : A)) M) := by
  haveI := hF.ultra
  have g := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hF hq hnd c
  ext y
  rw [LatticeVolumeRatio.mem_perp g, mem_sc, LatticeVolumeRatio.mem_perp g, inv_inv, val_starUnit]
  constructor
  · intro h1 x hx
    have := h1 ((u : QuadraticBaseChange₂ a b A) * x) (by rw [mem_sc]; simpa using hx)
    rwa [bilinForm_mul_left_eq_star_mul_right] at this
  · intro h1 x hx
    rw [mem_sc] at hx
    have := h1 _ hx
    rw [← bilinForm_mul_left_eq_star_mul_right] at this
    simpa using this

theorem isIntegral_omega₂ (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) : IsIntegral (oF F) (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) := by
  let a' : oF F := ⟨a, (mem_integers_iff_norm_le_one₁₈ hF).2 hq.1⟩
  let b' : oF F := ⟨b, (mem_integers_iff_norm_le_one₁₈ hF).2 hq.2.1⟩
  refine ⟨Polynomial.X ^ 2 - (Polynomial.C b' * Polynomial.X + Polynomial.C a'), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.eval₂_C]
    have e1 : algebraMap (oF F) (QuadraticBaseChange₂ a b A) a' = a • 1 := Algebra.algebraMap_eq_smul_one a'
    have e2 : algebraMap (oF F) (QuadraticBaseChange₂ a b A) b' = b • 1 := Algebra.algebraMap_eq_smul_one b'
    rw [e1, e2, sq]
    have := omega_mul_omega_mul (a := a) (b := b) (A := A) 1
    simp only [mul_one] at this
    rw [this, smul_mul_assoc, one_mul]
    ring

theorem eps_one (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) [FiniteDimensional F A] [IsReduced A]
    (c : Aˣ) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : Lat (F := F) L) (hω : ∀ y ∈ L, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L)
    (hp : perp (bU lam (c : A)) L = L) : eps (a := a) (b := b) q lam (c : A) = 1 := by
  haveI := hF.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  have g := isNondegenerateSymmetricForm_of_good (LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hF hq hnd c)
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hF
  have hOω : ∀ y ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A), (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) := fun y hy =>
    (integralClosure (oF F) (QuadraticBaseChange₂ a b A)).mul_mem (isIntegral_omega₂ hF hq) hy
  have hP := lat_perp hF g hO
  have e1 := chi_add hF hP hL hO
  have e2 := chi_perp (q := q) hF g hO hL
  rw [hp] at e2
  have hev := chi_even hF hq hL hO hω hOω
  unfold eps QuadraticIntegralClosure
  show (-1 : ℤ) ^ (chi q (perp (bU lam (c : A)) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) / 2).natAbs = 1
  rw [← e1, e2]
  have : (chi q L (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) + chi q L (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) / 2 = chi q L (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by omega
  rw [this]
  exact Even.neg_one_pow (Int.natAbs_even.2 hev)

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FiniteFourierExpansion
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.FourierQuadraticAlgebra

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A]

abbrev sp (x : A) : ℝ := spectralNorm F A x

lemma spNorm_nonneg (x : A) : 0 ≤ sp F x := spectralNorm_nonneg x
lemma spNorm_mul (x y : A) : sp F (x * y) = sp F x * sp F y := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.spectralNorm_map_mul x y
lemma spNorm_add_le_max (x y : A) : sp F (x + y) ≤ max (sp F x) (sp F y) := isNonarchimedean_spectralNorm (K := F) (L := A) x y
lemma spNorm_neg (x : A) : sp F (-x) = sp F x := by
  simp only [sp, ← spectralMulAlgNorm_def]
  exact map_neg_eq_map _ _
lemma spNorm_sub_le_max (x y : A) : sp F (x - y) ≤ max (sp F x) (sp F y) := by
  rw [sub_eq_add_neg, ← spNorm_neg F y]; exact spNorm_add_le_max F x (-y)
lemma spNorm_algebraMap (c : F) : sp F (algebraMap F A c) = ‖c‖ := spectralNorm_extends c
lemma spNorm_one : sp F (1 : A) = 1 := by
  have := spNorm_algebraMap (A := A) F 1
  simpa using this
lemma spNorm_zero : sp F (0 : A) = 0 := by
  have := spNorm_algebraMap (A := A) F 0
  simpa using this
lemma eq_zero_of_sp_eq_zero {x : A} (h : sp F x = 0) : x = 0 := by
  by_contra hx
  have h1 := spNorm_mul F x x⁻¹
  rw [mul_inv_cancel₀ hx, spNorm_one, h] at h1
  simp at h1
lemma sp_pos_of_ne_zero {x : A} (h : x ≠ 0) : 0 < sp F x :=
  lt_of_le_of_ne (spNorm_nonneg F x) (fun e => h (eq_zero_of_sp_eq_zero F e.symm))
lemma spNorm_two_le_one : sp F (2 : A) ≤ 1 := by
  have := spNorm_add_le_max (A := A) F 1 1
  rw [spNorm_one, max_self] at this
  have e : (1 : A) + 1 = 2 := by norm_num
  rwa [e] at this
lemma spNorm_sq (x : A) : sp F (x ^ 2) = sp F x ^ 2 := by rw [sq, spNorm_mul, sq]
lemma sp_one_add_of_lt_one {e : A} (h : sp F e < 1) : sp F (1 + e) = 1 := by
  apply le_antisymm
  · refine (spNorm_add_le_max F 1 e).trans ?_
    rw [spNorm_one]; exact max_le le_rfl h.le
  · have := spNorm_sub_le_max F (1 + e) e
    rw [add_sub_cancel_right, spNorm_one] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · linarith

variable {F} {q : ℕ} {ϖ a b : F}

lemma root_near {c d x : A} (hlt : sp F (x ^ 2 - c * x - d) < sp F (2 * x - c) ^ 2) :
    ∃ r : A, r ^ 2 = d + c * r ∧ sp F (x - r) * sp F (2 * x - c) ≤ sp F (x ^ 2 - c * x - d) := by
  have hex : ∃ r : A, r ^ 2 = d + c * r := by
    by_contra hno
    push Not at hno
    exact absurd (UnitaryTraceFormula.Fl.QuadraticNormArithmetic.hq (F := F) hno x) (not_le.2 hlt)
  obtain ⟨r, hr⟩ := hex
  have hr' : (c - r) ^ 2 = d + c * (c - r) := by linear_combination hr
  have e1 : x ^ 2 - c * x - d = (x - r) * (x - (c - r)) := by linear_combination hr
  have e2 : 2 * x - c = (x - r) + (x - (c - r)) := by ring
  have hm := spNorm_add_le_max F (x - r) (x - (c - r))
  rw [← e2] at hm
  rcases le_total (sp F (x - r)) (sp F (x - (c - r))) with h | h
  · refine ⟨r, hr, ?_⟩
    rw [e1, spNorm_mul]
    rw [max_eq_right h] at hm
    exact mul_le_mul_of_nonneg_left hm (spNorm_nonneg F _)
  · refine ⟨c - r, hr', ?_⟩
    rw [e1, spNorm_mul, mul_comm (sp F (x - r))]
    rw [max_eq_left h] at hm
    exact mul_le_mul_of_nonneg_left hm (spNorm_nonneg F _)

def nb (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
    {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {a b : F} (w : QuadraticBaseChange₂ a b A) : ℝ :=
  max (sp F w.re) (sp F w.im)

lemma baseChangeNorm_nonneg (w : QuadraticBaseChange₂ a b A) : 0 ≤ nb F w := le_max_of_le_left (spNorm_nonneg F _)

lemma eq_zero_of_nb_eq_zero {w : QuadraticBaseChange₂ a b A} (h : nb F w = 0) : w = 0 := by
  have h1 : sp F w.re = 0 := le_antisymm (h ▸ le_max_left _ _) (spNorm_nonneg F _)
  have h2 : sp F w.im = 0 := le_antisymm (h ▸ le_max_right _ _) (spNorm_nonneg F _)
  exact QuadraticAlgebra.ext (eq_zero_of_sp_eq_zero F h1) (eq_zero_of_sp_eq_zero F h2)

lemma baseChangeNorm_zero : nb F (0 : QuadraticBaseChange₂ a b A) = 0 := by simp [nb, spNorm_zero]

lemma baseChangeNorm_add_le_max (z w : QuadraticBaseChange₂ a b A) : nb F (z + w) ≤ max (nb F z) (nb F w) := by
  refine max_le ?_ ?_
  · refine (spNorm_add_le_max F _ _).trans (max_le_max (le_max_left _ _) (le_max_left _ _))
  · refine (spNorm_add_le_max F _ _).trans (max_le_max (le_max_right _ _) (le_max_right _ _))

lemma nb_algebraMap_mul (c : A) (w : QuadraticBaseChange₂ a b A) : nb F (algebraMap A (QuadraticBaseChange₂ a b A) c * w) = sp F c * nb F w := by
  have e1 : (algebraMap A (QuadraticBaseChange₂ a b A) c * w).re = c * w.re := by
    show ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * w).re = _
    simp [QuadraticAlgebra.re_mul]
  have e2 : (algebraMap A (QuadraticBaseChange₂ a b A) c * w).im = c * w.im := by
    show ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * w).im = _
    simp [QuadraticAlgebra.im_mul]
  unfold nb
  rw [e1, e2, spNorm_mul, spNorm_mul, mul_max_of_nonneg _ _ (spNorm_nonneg F c)]

theorem sp_norm_eq_nb_sq (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b)
    (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r) (w : QuadraticBaseChange₂ a b A) :
    sp F (QuadraticAlgebra.norm w) = nb F w ^ 2 := by
  set x := w.re with hx
  set y := w.im with hy
  have ha : sp F (algebraMap F A a) = 1 := by rw [spNorm_algebraMap, UnitaryTraceFormula.Fl.QuadraticNormArithmetic.norm_const_eq_one_of_isUnramifiedQuadratic h]
  have hb : sp F (algebraMap F A b) ≤ 1 := by rw [spNorm_algebraMap]; exact h.2.1
  have hN : QuadraticAlgebra.norm w = x * x + algebraMap F A b * x * y - algebraMap F A a * y * y := by
    rw [QuadraticAlgebra.norm_def]
  rcases le_or_gt (sp F x) (sp F y) with hxy | hxy
  · have hnb : nb F w = sp F y := max_eq_right hxy
    rw [hnb]
    by_cases hy0 : y = 0
    · have hx0 : x = 0 := eq_zero_of_sp_eq_zero F (le_antisymm (by simpa [hy0, spNorm_zero] using hxy) (spNorm_nonneg F _))
      rw [hN, hx0, hy0]; simp [spNorm_zero]
    have hyp := sp_pos_of_ne_zero F hy0
    set z := -x / y with hz
    have hzy : z * y = -x := by rw [hz]; field_simp
    have hz1 : sp F z ≤ 1 := by
      have := spNorm_mul F z y
      rw [hzy, spNorm_neg] at this
      by_contra hc
      push Not at hc
      nlinarith
    obtain ⟨u, hu, hu1⟩ := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.quadratic_value_isUnit (F := F) hl h hn (UnitaryTraceFormula.OrbitalIntegralFormula.spec_int hz1)
    set P := z ^ 2 - algebraMap F A b * z - algebraMap F A a with hP
    have hu2 : sp F u ≤ 1 := UnitaryTraceFormula.OrbitalIntegralFormula.int_spec hu
    have hP1 : sp F P ≤ 1 := by
      refine (spNorm_sub_le_max F _ _).trans (max_le ((spNorm_sub_le_max F _ _).trans (max_le ?_ ?_)) ha.le)
      · rw [spNorm_sq]; exact pow_le_one₀ (spNorm_nonneg F _) hz1
      · rw [spNorm_mul]; exact mul_le_one₀ hb (spNorm_nonneg F _) hz1
    have hP2 : sp F P = 1 := by
      have := spNorm_mul F u P
      rw [hu1, spNorm_one] at this
      refine le_antisymm hP1 ?_
      nlinarith [spNorm_nonneg F u, spNorm_nonneg F P]
    have e : QuadraticAlgebra.norm w = y ^ 2 * P := by
      rw [hN, hP]
      have : x = - (z * y) := by rw [hzy]; ring
      rw [this]; ring
    rw [e, spNorm_mul, spNorm_sq, hP2, mul_one]
  · have hnb : nb F w = sp F x := max_eq_left hxy.le
    rw [hnb]
    have hx0 : x ≠ 0 := by
      intro e
      rw [e, spNorm_zero] at hxy
      linarith [spNorm_nonneg F y]
    have hxp := sp_pos_of_ne_zero F hx0
    set z := y / x with hz
    have hzy : z * x = y := by rw [hz]; field_simp
    have hz1 : sp F z < 1 := by
      have := spNorm_mul F z x
      rw [hzy] at this
      by_contra hc
      push Not at hc
      nlinarith
    set e := algebraMap F A b * z - algebraMap F A a * z ^ 2 with he
    have he1 : sp F e < 1 := by
      refine lt_of_le_of_lt (spNorm_sub_le_max F _ _) (max_lt ?_ ?_)
      · rw [spNorm_mul]; nlinarith [spNorm_nonneg F z, spNorm_nonneg F (algebraMap F A b)]
      · rw [spNorm_mul, ha, one_mul, spNorm_sq]; nlinarith [spNorm_nonneg F z]
    have e2 : QuadraticAlgebra.norm w = x ^ 2 * (1 + e) := by
      rw [hN, he, ← hzy]; ring
    rw [e2, spNorm_mul, spNorm_sq, sp_one_add_of_lt_one F he1, mul_one]

end UnitaryTraceFormula.Fl.FiniteFourierExpansion
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FiniteFourierExpansion
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.FourierQuadraticAlgebra

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F}

lemma sq_le_imp {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) (hx : 0 ≤ x) : x ≤ y := by
  by_contra hc
  push Not at hc
  nlinarith

theorem int_iff (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b)
    (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r) (w : QuadraticBaseChange₂ a b A) :
    IsIntegral (oF F) w ↔ nb F w ≤ 1 := by
  constructor
  · intro hw
    have h1 := hw.mul (UnitaryTraceFormula.IntegralClosureIndex.star_int hw)
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at h1
    have h2 : IsIntegral (oF F) (QuadraticAlgebra.norm w) :=
      (CompatibilityTheory.isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective A (QuadraticBaseChange₂ a b A))).1 h1
    have h3 := UnitaryTraceFormula.OrbitalIntegralFormula.int_spec h2
    change sp F _ ≤ 1 at h3
    rw [sp_norm_eq_nb_sq hl h hn] at h3
    exact sq_le_imp zero_le_one (by simpa using h3) (baseChangeNorm_nonneg w)
  · intro hw
    have h1 : IsIntegral (oF F) w.re := UnitaryTraceFormula.OrbitalIntegralFormula.spec_int ((le_max_left _ _).trans hw)
    have h2 : IsIntegral (oF F) w.im := UnitaryTraceFormula.OrbitalIntegralFormula.spec_int ((le_max_right _ _).trans hw)
    have e : w = algebraMap A (QuadraticBaseChange₂ a b A) w.re + algebraMap A (QuadraticBaseChange₂ a b A) w.im * (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) := by
      apply QuadraticAlgebra.ext
      · show _ = ((⟨w.re, 0⟩ : QuadraticBaseChange₂ a b A) + (⟨w.im, 0⟩ : QuadraticBaseChange₂ a b A) * (⟨0, 1⟩ : QuadraticBaseChange₂ a b A)).re
        simp [QuadraticAlgebra.re_mul]
      · show _ = ((⟨w.re, 0⟩ : QuadraticBaseChange₂ a b A) + (⟨w.im, 0⟩ : QuadraticBaseChange₂ a b A) * (⟨0, 1⟩ : QuadraticBaseChange₂ a b A)).im
        simp [QuadraticAlgebra.im_mul]
    rw [e]
    exact h1.algebraMap.add (h2.algebraMap.mul (UnitaryTraceFormula.IntegralClosureIndex.isIntegral_omega₂ hl h))

theorem near (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (w w' : QuadraticBaseChange₂ a b A)
    (hlt : sp F (QuadraticAlgebra.norm w - QuadraticAlgebra.norm w') < nb F w' ^ 2) :
    ∃ w'' : QuadraticBaseChange₂ a b A, QuadraticAlgebra.norm w'' = QuadraticAlgebra.norm w ∧
      nb F (w'' - w') * nb F w' ≤ sp F (QuadraticAlgebra.norm w - QuadraticAlgebra.norm w') := by
  set D := QuadraticAlgebra.norm w with hDd
  set x := w'.re with hx
  set y := w'.im with hy
  set a' := algebraMap F A a with ha'
  set b' := algebraMap F A b with hb'
  have ha : sp F a' = 1 := by rw [ha', spNorm_algebraMap, UnitaryTraceFormula.Fl.QuadraticNormArithmetic.norm_const_eq_one_of_isUnramifiedQuadratic h]
  have hb : sp F b' ≤ 1 := by rw [hb', spNorm_algebraMap]; exact h.2.1
  have ha0 : a' ≠ 0 := fun e => by rw [e, spNorm_zero] at ha; norm_num at ha
  have hN' : QuadraticAlgebra.norm w' = x * x + b' * x * y - a' * y * y := by
    rw [QuadraticAlgebra.norm_def]
  set P1 := 2 * x + b' * y with hP1
  set P2 := b' * x - 2 * a' * y with hP2
  have hD : sp F (b' ^ 2 + 4 * a') = 1 := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.spectralNorm_discriminant_eq_one hl h
  have h2a : sp F (2 * a') ≤ 1 := by rw [spNorm_mul, ha, mul_one]; exact spNorm_two_le_one F
  have hcomb : ∀ c d : A, sp F c ≤ 1 → sp F d ≤ 1 → sp F (c * P1 + d * P2) ≤ max (sp F P1) (sp F P2) := by
    intro c d hc hd
    refine (spNorm_add_le_max F _ _).trans (max_le_max ?_ ?_)
    · rw [spNorm_mul]; nlinarith [spNorm_nonneg F P1]
    · rw [spNorm_mul]; nlinarith [spNorm_nonneg F P2]
  have hxm : sp F x ≤ max (sp F P1) (sp F P2) := by
    have e : (b' ^ 2 + 4 * a') * x = (2 * a') * P1 + b' * P2 := by rw [hP1, hP2]; ring
    have := hcomb _ _ h2a hb
    rwa [← e, spNorm_mul, hD, one_mul] at this
  have hym : sp F y ≤ max (sp F P1) (sp F P2) := by
    have e : (b' ^ 2 + 4 * a') * y = b' * P1 + (-2) * P2 := by rw [hP1, hP2]; ring
    have h2 : sp F (-2 : A) ≤ 1 := by rw [spNorm_neg]; exact spNorm_two_le_one F
    have := hcomb _ _ hb h2
    rwa [← e, spNorm_mul, hD, one_mul] at this
  have hmax : nb F w' ≤ max (sp F P1) (sp F P2) := max_le hxm hym
  have hnn := baseChangeNorm_nonneg w'
  rcases le_max_iff.1 hmax with hc | hc
  · have ev : x ^ 2 - (-(b' * y)) * x - (a' * y ^ 2 + D) = -(D - QuadraticAlgebra.norm w') := by
      rw [hN']; ring
    have em : 2 * x - (-(b' * y)) = P1 := by rw [hP1]; ring
    have hlt' : sp F (x ^ 2 - (-(b' * y)) * x - (a' * y ^ 2 + D)) < sp F (2 * x - (-(b' * y))) ^ 2 := by
      rw [ev, em, spNorm_neg]
      exact lt_of_lt_of_le hlt (pow_le_pow_left₀ hnn hc 2)
    obtain ⟨r, hr, hle⟩ := root_near (F := F) hlt'
    rw [ev, em, spNorm_neg] at hle
    refine ⟨⟨r, y⟩, ?_, ?_⟩
    · rw [QuadraticAlgebra.norm_def]
      show r * r + b' * r * y - a' * y * y = D
      linear_combination hr
    · have e1 : nb F ((⟨r, y⟩ : QuadraticBaseChange₂ a b A) - w') = sp F (x - r) := by
        have e2 : ((⟨r, y⟩ : QuadraticBaseChange₂ a b A) - w').re = -(x - r) := by simp [hx]
        have e3 : ((⟨r, y⟩ : QuadraticBaseChange₂ a b A) - w').im = 0 := by simp [hy]
        unfold nb
        rw [e2, e3, spNorm_neg, spNorm_zero]
        exact max_eq_left (spNorm_nonneg F _)
      rw [e1]
      exact (mul_le_mul_of_nonneg_left hc (spNorm_nonneg F _)).trans hle
  · set i := a'⁻¹ with hi
    have hia : i * a' = 1 := inv_mul_cancel₀ ha0
    have hsi : sp F i = 1 := by
      have := spNorm_mul F i a'
      rw [hia, spNorm_one, ha, mul_one] at this
      exact this.symm
    have ev : y ^ 2 - (b' * x * i) * y - ((x ^ 2 - D) * i) = i * (D - QuadraticAlgebra.norm w') := by
      rw [hN']; linear_combination (y ^ 2) * (- hia)
    have em : 2 * y - (b' * x * i) = -(i * P2) := by
      rw [hP2]; linear_combination (2 * y) * (- hia)
    have hlt' : sp F (y ^ 2 - (b' * x * i) * y - ((x ^ 2 - D) * i)) < sp F (2 * y - (b' * x * i)) ^ 2 := by
      rw [ev, em, spNorm_neg, spNorm_mul, spNorm_mul, hsi, one_mul, one_mul]
      exact lt_of_lt_of_le hlt (pow_le_pow_left₀ hnn hc 2)
    obtain ⟨r, hr, hle⟩ := root_near (F := F) hlt'
    rw [ev, em, spNorm_neg, spNorm_mul, spNorm_mul, hsi, one_mul, one_mul] at hle
    refine ⟨⟨x, r⟩, ?_, ?_⟩
    · rw [QuadraticAlgebra.norm_def]
      show x * x + b' * x * r - a' * r * r = D
      linear_combination (-a') * hr + (D - x ^ 2 - b' * x * r) * hia
    · have e1 : nb F ((⟨x, r⟩ : QuadraticBaseChange₂ a b A) - w') = sp F (y - r) := by
        have e2 : ((⟨x, r⟩ : QuadraticBaseChange₂ a b A) - w').im = -(y - r) := by simp [hy]
        have e3 : ((⟨x, r⟩ : QuadraticBaseChange₂ a b A) - w').re = 0 := by simp [hx]
        unfold nb
        rw [e2, e3, spNorm_neg, spNorm_zero]
        exact max_eq_right (spNorm_nonneg F _)
      rw [e1]
      exact (mul_le_mul_of_nonneg_left hc (spNorm_nonneg F _)).trans hle

lemma star_algebraMap_quadraticBaseChange (c : A) : star (algebraMap A (QuadraticBaseChange₂ a b A) c) = algebraMap A (QuadraticBaseChange₂ a b A) c := by
  show star (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) = ⟨c, 0⟩
  simp

theorem inv_eq (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b)
    (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r) {φ : QuadraticBaseChange₂ a b A → ℂ}
    (hI : IsCompactTorusInvariant (F := F) φ) {w w' : QuadraticBaseChange₂ a b A} (hw : w ≠ 0)
    (e : QuadraticAlgebra.norm w' = QuadraticAlgebra.norm w) : φ w' = φ w := by
  set Nw := QuadraticAlgebra.norm w with hNw
  have hN0 : Nw ≠ 0 := by
    intro e0
    have := sp_norm_eq_nb_sq hl h hn w
    rw [← hNw, e0, spNorm_zero] at this
    have h1 : nb F w = 0 := by
      have := this.symm
      simpa using this
    exact hw (eq_zero_of_nb_eq_zero h1)
  set al := algebraMap A (QuadraticBaseChange₂ a b A) with hal
  set c := al Nw⁻¹ with hc
  have hcN : c * al Nw = 1 := by rw [hc, ← map_mul, inv_mul_cancel₀ hN0, map_one]
  have h1 : w * star w = al Nw := (QuadraticAlgebra.algebraMap_norm_eq_mul_star w).symm
  have h2 : w' * star w' = al Nw := by
    rw [← e]; exact (QuadraticAlgebra.algebraMap_norm_eq_mul_star w').symm
  set t := w' * star w * c with ht
  have hst : star t = star w' * w * c := by
    rw [ht, star_mul, star_mul, star_star, hc, star_algebraMap_quadraticBaseChange]; ring
  have hone : t * star t = 1 := by
    rw [hst, ht]
    calc w' * star w * c * (star w' * w * c) = (w' * star w') * (w * star w) * (c * c) := by ring
      _ = (c * al Nw) * (c * al Nw) := by rw [h1, h2]; ring
      _ = 1 := by rw [hcN, one_mul]
  have hnt : QuadraticAlgebra.norm t = 1 := by
    apply FaithfulSMul.algebraMap_injective A (QuadraticBaseChange₂ a b A)
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, hone, map_one]
  have hint : IsIntegral (oF F) t := by
    rw [int_iff hl h hn]
    have := sp_norm_eq_nb_sq hl h hn t
    rw [hnt, spNorm_one] at this
    exact sq_le_imp zero_le_one (by rw [← this]; norm_num) (baseChangeNorm_nonneg t)
  let tu : (QuadraticBaseChange₂ a b A)ˣ := ⟨t, star t, hone, by rw [mul_comm]; exact hone⟩
  have hmem : tu ∈ T0 a b A := Subgroup.subset_closure ⟨by rw [mul_comm]; exact hone, hint⟩
  have h3 := hI tu hmem w
  have h4 : (tu : QuadraticBaseChange₂ a b A) * w = w' := by
    show t * w = w'
    calc t * w = w' * (w * star w * c) := by rw [ht]; ring
      _ = w' := by rw [h1, mul_comm (al Nw), hcN, mul_one]
  rwa [h4] at h3

theorem phi_eq (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b)
    (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r) {φ : QuadraticBaseChange₂ a b A → ℂ}
    (hI : IsCompactTorusInvariant (F := F) φ) {r : ℝ} (hr : 0 < r) (hper : ∀ x m : QuadraticBaseChange₂ a b A, nb F m ≤ r → φ (x + m) = φ x)
    (w w' : QuadraticBaseChange₂ a b A) (hd : sp F (QuadraticAlgebra.norm w - QuadraticAlgebra.norm w') ≤ r ^ 2) : φ w = φ w' := by
  rcases le_or_gt (nb F w') r with hs | hs
  · have h1 : sp F (QuadraticAlgebra.norm w) ≤ r ^ 2 := by
      have e : QuadraticAlgebra.norm w = (QuadraticAlgebra.norm w - QuadraticAlgebra.norm w') + QuadraticAlgebra.norm w' := by ring
      rw [e]
      refine (spNorm_add_le_max F _ _).trans (max_le hd ?_)
      rw [sp_norm_eq_nb_sq hl h hn]
      exact pow_le_pow_left₀ (baseChangeNorm_nonneg _) hs 2
    rw [sp_norm_eq_nb_sq hl h hn] at h1
    have h2 : nb F w ≤ r := sq_le_imp hr.le h1 (baseChangeNorm_nonneg _)
    have e1 := hper 0 w h2
    have e2 := hper 0 w' hs
    rw [zero_add] at e1 e2
    rw [e1, e2]
  · have hlt : sp F (QuadraticAlgebra.norm w - QuadraticAlgebra.norm w') < nb F w' ^ 2 :=
      lt_of_le_of_lt hd (pow_lt_pow_left₀ hs hr.le (by norm_num))
    obtain ⟨w'', e, hle⟩ := near hl h w w' hlt
    have h1 : nb F (w'' - w') ≤ r := by
      by_contra hc
      push Not at hc
      have : r * r < nb F (w'' - w') * nb F w' := mul_lt_mul'' hc hs hr.le hr.le
      nlinarith
    have h2 : φ w'' = φ w' := by
      have := hper w' (w'' - w') h1
      rwa [add_sub_cancel] at this
    rw [← h2]
    by_cases hw : w = 0
    · have : w'' = 0 := by
        have h3 := sp_norm_eq_nb_sq hl h hn w''
        rw [e, hw] at h3
        have h4 : QuadraticAlgebra.norm (0 : QuadraticBaseChange₂ a b A) = 0 := by simp
        rw [h4, spNorm_zero] at h3
        have : nb F w'' = 0 := by
          have := h3.symm
          simpa using this
        exact eq_zero_of_nb_eq_zero this
      rw [this, hw]
    · exact (inv_eq hl h hn hI hw e).symm

end UnitaryTraceFormula.Fl.FiniteFourierExpansion
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FiniteFourierExpansion
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.FourierQuadraticAlgebra

section gen
variable {F : Type} [NormedField F] [IsUltrametricDist F] {V : Type} [AddCommGroup V] [Module F V] {q : ℕ} {ϖ : F}

lemma lat_cmp (hl : LF F q ϖ) {P Q : Submodule (oF F) V} (hP : P.FG) (hQ : Lat (F := F) Q) :
    ∃ N : ℕ, ∀ x ∈ P, ϖ ^ N • x ∈ Q := by
  obtain ⟨S, rfl⟩ := hP
  have h1 : ∃ N : ℕ, ∀ s ∈ S, ϖ ^ N • s ∈ Q := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert x S hx ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N', hN'⟩ := UnitaryTraceFormula.Fl.LatticeVolumeRatio.pow_mem hl hQ x
      refine ⟨max N N', fun s hs => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact UnitaryTraceFormula.Fl.LatticeVolumeRatio.pow_mem_mono hl (le_max_right _ _) hN'
      · exact UnitaryTraceFormula.Fl.LatticeVolumeRatio.pow_mem_mono hl (le_max_left _ _) (hN s hs)
  obtain ⟨N, hN⟩ := h1
  refine ⟨N, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Q.add_mem hx hy
  | smul c x _ hx =>
    have e : ϖ ^ N • c • x = c • ϖ ^ N • x := by
      show ϖ ^ N • (c : F) • x = (c : F) • ϖ ^ N • x
      rw [smul_smul, smul_smul, mul_comm]
    rw [e]
    exact Q.smul_mem c hx
end gen

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F}

lemma baseChangeNorm_smul (c : F) (w : QuadraticBaseChange₂ a b A) : nb F (c • w) = ‖c‖ * nb F w := by
  have e : c • w = algebraMap A (QuadraticBaseChange₂ a b A) (algebraMap F A c) * w := by
    rw [Algebra.smul_def]; rfl
  rw [e, nb_algebraMap_mul, spNorm_algebraMap]

lemma spNorm_units_inv (t : Aˣ) : sp F ((t⁻¹ : Aˣ) : A) = (sp F (t : A))⁻¹ := by
  have h1 := spNorm_mul F (t : A) ((t⁻¹ : Aˣ) : A)
  rw [Units.mul_inv, spNorm_one] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

lemma mem_scale_iff_spNorm_le (t : Aˣ) (y : A) : y ∈ UnitaryTraceFormula.IntegralClosureIndex.sc t (UnitaryTraceFormula.IntegralClosureIndex.IntegralClosureLattice F A) ↔ sp F y ≤ sp F (t : A) := by
  have hp : 0 < sp F (t : A) := sp_pos_of_ne_zero F t.ne_zero
  rw [UnitaryTraceFormula.IntegralClosureIndex.mem_sc, UnitaryTraceFormula.IntegralClosureIndex.mem_integralClosureLattice]
  constructor
  · intro hy
    have := UnitaryTraceFormula.OrbitalIntegralFormula.int_spec hy
    change sp F _ ≤ 1 at this
    rw [spNorm_mul, spNorm_units_inv, inv_mul_le_iff₀ hp, mul_one] at this
    exact this
  · intro hy
    apply UnitaryTraceFormula.OrbitalIntegralFormula.spec_int
    change sp F _ ≤ 1
    rw [spNorm_mul, spNorm_units_inv, inv_mul_le_iff₀ hp, mul_one]
    exact hy

lemma sp_pu_eq_norm_pow (hl : LF F q ϖ) (n : ℕ) : sp F ((UnitaryTraceFormula.IntegralClosureIndex.pu hl A n : Aˣ) : A) = ‖ϖ‖ ^ n := by
  have e : ((UnitaryTraceFormula.IntegralClosureIndex.pu hl A n : Aˣ) : A) = algebraMap F A (ϖ ^ n) := by simp [UnitaryTraceFormula.IntegralClosureIndex.pu]
  rw [e, spNorm_algebraMap, norm_pow]

theorem pg3_core {lam : A →ₗ[F] F} {ψ : AddChar F ℂ} (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b)
    (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (hψ : HasUnitConductor₂ ϖ ψ)
    (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r) (δ : Aˣ) (hδ : Dlt lam δ)
    (φ : QuadraticBaseChange₂ a b A → ℂ) (hS : IsSchwartzBruhat₄ (F := F) φ) (hI : IsCompactTorusInvariant (F := F) φ) :
    ∃ (u : Aˣ) (S : Finset Aˣ) (c : Aˣ → ℂ), (∀ t ∈ S, IsIntegral (oF F) ((((t * u * u)⁻¹ : Aˣ) : A) * δ)) ∧
      ∀ w, φ w = ∑ t ∈ S, c t * ub a b lam ψ u (t : A) w := by
  have hN0 : ∀ w : QuadraticBaseChange₂ a b A, QuadraticAlgebra.norm w = 0 → w = 0 := by
    intro w e
    have h3 := sp_norm_eq_nb_sq hl h hn w
    rw [e, spNorm_zero] at h3
    have : nb F w = 0 := by
      have := h3.symm
      simpa using this
    exact eq_zero_of_nb_eq_zero this
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A (QuadraticBaseChange₂ a b A)
  haveI : NoZeroDivisors (QuadraticBaseChange₂ a b A) := ⟨fun {x y} e => by
    have e2 := congrArg QuadraticAlgebra.norm e
    have h40 : QuadraticAlgebra.norm (0 : QuadraticBaseChange₂ a b A) = 0 := by simp
    rw [map_mul, h40] at e2
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact Or.inl (hN0 x e3)
    · exact Or.inr (hN0 y e3)⟩
  obtain ⟨M, M', hM, hM', hMM, hper, hsup⟩ := hS
  have hO : Lat (F := F) (UnitaryTraceFormula.IntegralClosureIndex.IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := UnitaryTraceFormula.IntegralClosureIndex.isLattice_integralClosureLattice hl
  obtain ⟨N, hN⟩ := lat_cmp hl hO.1 hM
  obtain ⟨N', hN'⟩ := lat_cmp hl hM'.1 hO
  have hϖ0 : 0 < ‖ϖ‖ := norm_pos_iff.2 hl.ne
  set r := ‖ϖ‖ ^ N with hr_def
  have hr : 0 < r := pow_pos hϖ0 N
  have hr1 : r ≤ 1 := pow_le_one₀ hϖ0.le hl.lt.le
  have hball : ∀ m : QuadraticBaseChange₂ a b A, nb F m ≤ r → m ∈ M := by
    intro m hm
    have h1 : IsIntegral (oF F) ((ϖ ^ N)⁻¹ • m) := by
      rw [int_iff hl h hn, baseChangeNorm_smul, norm_inv, norm_pow, ← hr_def, inv_mul_le_iff₀ hr, mul_one]
      exact hm
    have h2 := hN _ h1
    rwa [smul_inv_smul₀ (pow_ne_zero _ hl.ne)] at h2
  have hper' : ∀ x m : QuadraticBaseChange₂ a b A, nb F m ≤ r → φ (x + m) = φ x := fun x m hm => hper x m (hball m hm)
  set s := ‖ϖ‖ ^ N' with hs_def
  have hs : 0 < s := pow_pos hϖ0 N'
  have hs1 : s ≤ 1 := pow_le_one₀ hϖ0.le hl.lt.le
  have hsupp : ∀ w : QuadraticBaseChange₂ a b A, ¬ s * nb F w ≤ 1 → φ w = 0 := by
    intro w hw
    apply hsup
    intro hwM
    have h1 := hN' w hwM
    have h2 := (int_iff hl h hn _).1 h1
    rw [baseChangeNorm_smul, norm_pow] at h2
    exact hw h2
  set u : Aˣ := (UnitaryTraceFormula.IntegralClosureIndex.pu hl A N')⁻¹ with hu_def
  have hui : sp F ((u⁻¹ : Aˣ) : A) = s := by rw [hu_def, inv_inv, sp_pu_eq_norm_pow]
  have hu : sp F (u : A) = s⁻¹ := by rw [hu_def, spNorm_units_inv, sp_pu_eq_norm_pow]
  have hcond : ∀ w : QuadraticBaseChange₂ a b A, IsIntegral (oF F) (algebraMap A (QuadraticBaseChange₂ a b A) ((u⁻¹ : Aˣ) : A) * w) ↔ s * nb F w ≤ 1 := by
    intro w
    rw [int_iff hl h hn, nb_algebraMap_mul, hui]
  have hOA : Lat (F := F) (UnitaryTraceFormula.IntegralClosureIndex.IntegralClosureLattice F A) := UnitaryTraceFormula.IntegralClosureIndex.isLattice_integralClosureLattice hl
  set e : Aˣ := UnitaryTraceFormula.IntegralClosureIndex.pu hl A (2 * N) with he_def
  have hse : sp F (e : A) = r ^ 2 := by rw [he_def, sp_pu_eq_norm_pow, hr_def, mul_comm, pow_mul]
  set L1 := UnitaryTraceFormula.IntegralClosureIndex.sc e (UnitaryTraceFormula.IntegralClosureIndex.IntegralClosureLattice F A) with hL1
  set L2 := UnitaryTraceFormula.IntegralClosureIndex.sc (u * u) (UnitaryTraceFormula.IntegralClosureIndex.IntegralClosureLattice F A) with hL2
  have hsuu : sp F (((u * u : Aˣ)) : A) = s⁻¹ ^ 2 := by
    rw [Units.val_mul, spNorm_mul, hu, sq]
  have hinv1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  have hle : L1 ≤ L2 := by
    intro y hy
    rw [hL1, mem_scale_iff_spNorm_le, hse] at hy
    rw [hL2, mem_scale_iff_spNorm_le, hsuu]
    have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    have h2 : (1 : ℝ) ≤ s⁻¹ ^ 2 := one_le_pow₀ hinv1
    linarith
  have lat1 : Lat (F := F) L1 := UnitaryTraceFormula.IntegralClosureIndex.lat_sc hl _ hOA
  have lat2 : Lat (F := F) L2 := UnitaryTraceFormula.IntegralClosureIndex.lat_sc hl _ hOA
  have hb : UnitaryTraceFormula.Fl.LatticeVolumeRatio.Good (fun x y : A => lam (x * y)) :=
    { add := fun x x' y => by simp only [add_mul, map_add]
      smul := fun c x y => by simp only [smul_mul_assoc, map_smul, smul_eq_mul]
      symm := fun x y => by simp only [mul_comm]
      nd := hnd }
  have hperp : ∀ y : A, y ∈ perp (fun x y : A => lam (x * y)) L2 ↔
      IsIntegral (oF F) (((δ⁻¹ : Aˣ) : A) * ((u * u : Aˣ) * y)) := by
    intro y
    rw [UnitaryTraceFormula.Fl.LatticeVolumeRatio.mem_perp hb, ← hδ]
    constructor
    · intro H x hx
      have h1 : ((u * u : Aˣ) : A) * x ∈ L2 := by
        rw [hL2, UnitaryTraceFormula.IntegralClosureIndex.mem_sc, Units.inv_mul_cancel_left]
        exact hx
      have h2 := H _ h1
      have e1 : ((u * u : Aˣ) : A) * x * y = x * (((u * u : Aˣ) : A) * y) := by ring
      rwa [e1] at h2
    · intro H x hx
      have h0 : IsIntegral (oF F) ((((u * u)⁻¹ : Aˣ) : A) * x) := UnitaryTraceFormula.IntegralClosureIndex.mem_sc.1 hx
      have h1 := H _ h0
      have e1 : (((u * u)⁻¹ : Aˣ) : A) * x * (((u * u : Aˣ) : A) * y) = x * y := by
        calc (((u * u)⁻¹ : Aˣ) : A) * x * (((u * u : Aˣ) : A) * y)
            = ((((u * u)⁻¹ : Aˣ) : A) * ((u * u : Aˣ) : A)) * (x * y) := by ring
          _ = x * y := by rw [Units.inv_mul, one_mul]
      rwa [e1] at h1
  set t0 : A := (((u * u)⁻¹ * δ : Aˣ) : A) with ht0_def
  have ez0 : ((δ⁻¹ : Aˣ) : A) * ((u * u : Aˣ) * t0) = 1 := by
    have e0 : (δ⁻¹ * ((u * u) * ((u * u)⁻¹ * δ)) : Aˣ) = 1 := by rw [mul_inv_cancel_left, inv_mul_cancel]
    have e1 := congrArg Units.val e0
    simp only [Units.val_mul, Units.val_one] at e1
    simp only [ht0_def, Units.val_mul]
    exact e1
  have ht0 : t0 ∈ perp (fun x y : A => lam (x * y)) L2 := by
    rw [hperp, ez0]; exact isIntegral_one
  let g : A → ℂ := fun x => if hx : ∃ w : QuadraticBaseChange₂ a b A, sp F (QuadraticAlgebra.norm w - x) ≤ r ^ 2 then φ hx.choose else 0
  have gw : ∀ (x : A) (w : QuadraticBaseChange₂ a b A), sp F (QuadraticAlgebra.norm w - x) ≤ r ^ 2 → g x = φ w := by
    intro x w hw
    have hx : ∃ w : QuadraticBaseChange₂ a b A, sp F (QuadraticAlgebra.norm w - x) ≤ r ^ 2 := ⟨w, hw⟩
    simp only [g, dif_pos hx]
    refine phi_eq hl h hn hI hr hper' _ _ ?_
    have e1 : QuadraticAlgebra.norm hx.choose - QuadraticAlgebra.norm w =
        (QuadraticAlgebra.norm hx.choose - x) - (QuadraticAlgebra.norm w - x) := by ring
    rw [e1]
    exact (spNorm_sub_le_max F _ _).trans (max_le hx.choose_spec hw)
  have hmove : ∀ x y : A, x - y ∈ L1 → ∀ w : QuadraticBaseChange₂ a b A, sp F (QuadraticAlgebra.norm w - x) ≤ r ^ 2 →
      sp F (QuadraticAlgebra.norm w - y) ≤ r ^ 2 := by
    intro x y hxy w hw
    rw [hL1, mem_scale_iff_spNorm_le, hse] at hxy
    have e1 : QuadraticAlgebra.norm w - y = (QuadraticAlgebra.norm w - x) + (x - y) := by ring
    rw [e1]
    exact (spNorm_add_le_max F _ _).trans (max_le hw hxy)
  have hg : ∀ x ∈ L2, ∀ y ∈ L2, x - y ∈ L1 → g x = g y := by
    intro x _ y _ hxy
    by_cases hx : ∃ w : QuadraticBaseChange₂ a b A, sp F (QuadraticAlgebra.norm w - x) ≤ r ^ 2
    · obtain ⟨w, hw⟩ := hx
      rw [gw x w hw, gw y w (hmove x y hxy w hw)]
    · have hy : ¬ ∃ w : QuadraticBaseChange₂ a b A, sp F (QuadraticAlgebra.norm w - y) ≤ r ^ 2 := by
        rintro ⟨w, hw⟩
        refine hx ⟨w, hmove y x ?_ w hw⟩
        have : y - x = -(x - y) := by ring
        rw [this]
        exact L1.neg_mem hxy
      simp only [g, dif_neg hx, dif_neg hy]
  obtain ⟨ι, _, ρ, c, inj, hz, hexp⟩ := expand hl hb hψ lat1 lat2 hle ht0 g hg
  have hz1 : ∀ i, 1 ≤ sp F (((δ⁻¹ : Aˣ) : A) * ((u * u : Aˣ) * ρ i)) := by
    intro i
    by_cases hi : ρ i ∈ perp (fun x y : A => lam (x * y)) L2
    · rw [hz i hi, ez0, spNorm_one]
    · rw [hperp] at hi
      by_contra hc
      push Not at hc
      exact hi (UnitaryTraceFormula.OrbitalIntegralFormula.spec_int hc.le)
  have hne : ∀ i, ρ i ≠ 0 := by
    intro i e0
    have := hz1 i
    rw [e0, mul_zero, mul_zero, spNorm_zero] at this
    linarith
  let t : ι → Aˣ := fun i => Units.mk0 (ρ i) (hne i)
  have tinj : Function.Injective t := fun i j e => inj (by simpa [t] using congrArg Units.val e)
  refine ⟨u, Finset.univ.image t, Function.extend t c 0, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    apply UnitaryTraceFormula.OrbitalIntegralFormula.spec_int
    change sp F _ ≤ 1
    have h1 := hz1 i
    set Z : Aˣ := δ⁻¹ * ((u * u) * t i) with hZ
    have eZ : (t i * u * u)⁻¹ * δ = Z⁻¹ := by
      rw [hZ]
      simp only [mul_inv, inv_inv]
      ac_rfl
    have e2 : sp F ((Z : Aˣ) : A) = sp F (((δ⁻¹ : Aˣ) : A) * ((u * u : Aˣ) * ρ i)) := rfl
    rw [← Units.val_mul, eZ, spNorm_units_inv, e2]
    exact inv_le_one_of_one_le₀ h1
  · intro w
    rw [Finset.sum_image (fun i _ j _ e => tinj e)]
    simp only [tinj.extend_apply]
    by_cases hw : s * nb F w ≤ 1
    · have hc := (hcond w).2 hw
      have hNw : QuadraticAlgebra.norm w ∈ L2 := by
        rw [hL2, mem_scale_iff_spNorm_le, hsuu, sp_norm_eq_nb_sq hl h hn]
        have h1 : nb F w ≤ s⁻¹ := by
          calc nb F w = s⁻¹ * (s * nb F w) := by field_simp
            _ ≤ s⁻¹ * 1 := mul_le_mul_of_nonneg_left hw (inv_nonneg.2 hs.le)
            _ = s⁻¹ := mul_one _
        exact pow_le_pow_left₀ (baseChangeNorm_nonneg w) h1 2
      have h2 := hexp _ hNw
      have h3 : g (QuadraticAlgebra.norm w) = φ w := gw _ w (by
        rw [sub_self, spNorm_zero]; exact sq_nonneg r)
      rw [← h3, h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold ub
      rw [if_pos hc]
      rfl
    · rw [hsupp w hw]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold ub
      rw [if_neg (fun hc => hw ((hcond w).1 hc)), mul_zero]

end UnitaryTraceFormula.Fl.FiniteFourierExpansion
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl

theorem pg3 : UnitaryBallDecomposition := by
  intro F _ q ϖ a b A _ _ lam ψ hW hA hr δ hδ φ hS hI
  obtain ⟨hF, hq, hfd, hred, hnd, hψ⟩ := hW
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field A := hA.toField
  exact UnitaryTraceFormula.Fl.FiniteFourierExpansion.pg3_core hF hq hnd hψ (fun r e => hr ⟨r, e⟩) δ hδ φ hS hI

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
