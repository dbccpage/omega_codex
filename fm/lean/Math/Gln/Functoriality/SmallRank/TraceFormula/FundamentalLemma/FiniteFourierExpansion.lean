import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.ResidueField
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FiniteFourierExpansion
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.LatticeVolumeRatio

variable {F : Type} [NormedField F] [IsUltrametricDist F] {V : Type} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {q : ℕ} {ϖ : F} {β : V → V → F} {ψ : AddChar F ℂ}

theorem expand (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ) {L1 L2 : Submodule (oF F) V}
    (hL1 : Lat (F := F) L1) (hL2 : Lat (F := F) L2) (hle : L1 ≤ L2) {t0 : V} (ht0 : t0 ∈ perp β L2)
    (g : V → ℂ) (hg : ∀ x ∈ L2, ∀ y ∈ L2, x - y ∈ L1 → g x = g y) :
    ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → V) (c : ι → ℂ), Function.Injective ρ ∧
      (∀ i, ρ i ∈ perp β L2 → ρ i = t0) ∧ ∀ x ∈ L2, g x = ∑ i, c i * ψ (β (ρ i) x) := by
  set Lp := perp β L1 with hLp
  set Lq := perp β L2 with hLq
  have hqp : Lq ≤ Lp := perp_anti hb hle
  have latp : Lat (F := F) Lp := lat_perp h hb hL1
  have latq : Lat (F := F) Lq := lat_perp h hb hL2
  haveI : Finite (Lp ⧸ Lq.comap Lp.subtype) := fin_quot h latp latq
  haveI : Finite (L2 ⧸ L1.comap L2.subtype) := fin_quot h hL2 hL1
  letI : Fintype (Lp ⧸ Lq.comap Lp.subtype) := Fintype.ofFinite _
  letI : Fintype (L2 ⧸ L1.comap L2.subtype) := Fintype.ofFinite _
  let mkH : Lp → (Lp ⧸ Lq.comap Lp.subtype) := Submodule.Quotient.mk
  let mkG : L2 → (L2 ⧸ L1.comap L2.subtype) := Submodule.Quotient.mk
  have surjH : Function.Surjective mkH := Submodule.Quotient.mk_surjective _
  have surjG : Function.Surjective mkG := Submodule.Quotient.mk_surjective _
  have eqH : ∀ m m' : Lp, mkH m = mkH m' ↔ (m : V) - m' ∈ Lq := fun m m' => by
    show Submodule.Quotient.mk m = Submodule.Quotient.mk m' ↔ _
    rw [Submodule.Quotient.eq]; simp
  have eqG : ∀ m m' : L2, mkG m = mkG m' ↔ (m : V) - m' ∈ L1 := fun m m' => by
    show Submodule.Quotient.mk m = Submodule.Quotient.mk m' ↔ _
    rw [Submodule.Quotient.eq]; simp
  have addH : ∀ m m' : Lp, mkH (m + m') = mkH m + mkH m' := fun m m' => rfl
  let t0' : Lp := ⟨t0, hqp ht0⟩
  let r' : (Lp ⧸ Lq.comap Lp.subtype) → Lp := fun i => if i = 0 then t0' else Function.surjInv surjH i
  have mk0 : mkH t0' = 0 := by
    show Submodule.Quotient.mk t0' = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ht0
  have mkr : ∀ i, mkH (r' i) = i := by
    intro i
    by_cases hi : i = 0
    · simp only [r', if_pos hi]; rw [mk0, hi]
    · simp only [r', if_neg hi]; exact Function.surjInv_eq surjH i
  let ρ : (Lp ⧸ Lq.comap Lp.subtype) → V := fun i => (r' i : V)
  have key : ∀ y ∈ L2, ∀ m : Lp, ψ (β (ρ (mkH m)) y) = ψ (β m y) := by
    intro y hy m
    have h1 : (r' (mkH m) : V) - m ∈ Lq := (eqH _ _).1 (mkr _)
    have h2 := psi_perp hψ hb hy h1
    rw [hb.symm] at h2
    have e : β (ρ (mkH m)) y = β ((r' (mkH m) : V) - m) y + β m y := by rw [hb.sub_l]; ring
    rw [e, AddChar.map_add_eq_mul, h2, one_mul]
  have orth1 : ∀ y ∈ L1, ∀ i, ψ (β (ρ i) y) = 1 := by
    intro y hy i
    have h2 := psi_perp hψ hb hy (r' i).2
    rwa [hb.symm] at h2
  have orth0 : ∀ y ∈ L2, y ∉ L1 → ∑ i, ψ (β (ρ i) y) = 0 := by
    intro y hy hy1
    have hy2 : y ∉ perp β Lp := by rwa [perp_perp h hb hL1]
    obtain ⟨m, hm, hne⟩ := exists_char_ne h hb hψ hy2
    have hs : ∑ i, ψ (β (ρ i) y) = ψ (β m y) * ∑ i, ψ (β (ρ i) y) := by
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addLeft (mkH ⟨m, hm⟩)) (fun i => ψ (β (ρ i) y))]
      refine Finset.sum_congr rfl fun i _ => ?_
      show ψ (β (ρ (mkH ⟨m, hm⟩ + i)) y) = _
      have e : mkH ⟨m, hm⟩ + i = mkH (⟨m, hm⟩ + r' i) := by rw [addH, mkr]
      rw [e, key y hy]
      show ψ (β (m + (r' i : V)) y) = _
      rw [hb.add, AddChar.map_add_eq_mul]
    have h3 : (1 - ψ (β m y)) * ∑ i, ψ (β (ρ i) y) = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (sub_eq_zero.1 h4).symm hne
    · exact h4
  let n : ℂ := (Fintype.card (Lp ⧸ Lq.comap Lp.subtype) : ℂ)
  have hn : n ≠ 0 := by
    simp only [n]
    exact_mod_cast Fintype.card_ne_zero
  let sG : (L2 ⧸ L1.comap L2.subtype) → L2 := Function.surjInv surjG
  have mks : ∀ c, mkG (sG c) = c := Function.surjInv_eq surjG
  refine ⟨_, inferInstance, ρ, fun i => n⁻¹ * ∑ c, g (sG c) * ψ (-β (ρ i) (sG c)), ?_, ?_, ?_⟩
  · intro i j e
    have : r' i = r' j := Subtype.ext e
    rw [← mkr i, ← mkr j, this]
  · intro i hi
    have h0 : mkH (r' i) = mkH t0' := by
      rw [eqH]
      exact Lq.sub_mem hi ht0
    rw [mkr, mk0] at h0
    simp only [ρ, r', if_pos h0]
    rfl
  · intro x hx
    set c0 := mkG ⟨x, hx⟩ with hc0
    have hsub : ∀ c, x - (sG c : V) ∈ L2 := fun c => L2.sub_mem hx (sG c).2
    have hT : ∀ c, ∑ i, ψ (β (ρ i) (x - sG c)) = if c = c0 then n else 0 := by
      intro c
      split_ifs with hc
      · have hin : x - (sG c : V) ∈ L1 := by
          have : mkG ⟨x, hx⟩ = mkG (sG c) := by rw [mks, hc]
          exact (eqG _ _).1 this
        simp only [orth1 _ hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, n]
      · refine orth0 _ (hsub c) fun hin => hc ?_
        have : mkG ⟨x, hx⟩ = mkG (sG c) := (eqG _ _).2 hin
        rw [mks] at this
        exact this.symm
    have e1 : ∀ i, (n⁻¹ * ∑ c, g (sG c) * ψ (-β (ρ i) (sG c))) * ψ (β (ρ i) x) =
        n⁻¹ * ∑ c, g (sG c) * ψ (β (ρ i) (x - sG c)) := by
      intro i
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hb.sub_r, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp only [e1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, hT]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e2 : g (sG c0) = g x := by
      refine hg _ (sG c0).2 _ hx ?_
      have : mkG (sG c0) = mkG ⟨x, hx⟩ := mks _
      exact (eqG _ _).1 this
    rw [e2]
    field_simp

end UnitaryTraceFormula.Fl.FiniteFourierExpansion
end
end
section
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A]

theorem one_mem_monogenicOrder (X : A) : (1 : A) ∈ MonogenicOrder (F := F) X :=
  Submodule.subset_span ⟨0, pow_zero X⟩

theorem linearLatticeCount_eq_zero (q : ℕ) (lam : A →ₗ[F] F) (X c : A) (h : 1 < ‖lam c‖) : LinearLatticeCount q lam X c = 0 := by
  unfold LinearLatticeCount
  have : {Λ : Submodule (oF F) A | MonogenicOrder X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam (c * y)‖ ≤ 1} = ∅ := by
    ext Λ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hR _ hb
    have := hb 1 (hR (one_mem_monogenicOrder X))
    rw [mul_one] at this
    linarith
  rw [this, finsum_mem_empty]

theorem unitaryLatticeCount_eq_zero {a b : F} (lam : A →ₗ[F] F) (X c : A) (h : 1 < ‖lam c‖) :
    UnitaryLatticeCount (a := a) (b := b) lam X c = 0 := by
  unfold UnitaryLatticeCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨L, _, h1, hd⟩ => ?_⟩
  have := ((hd 1).1 h1) 1 h1
  simp only [IsIntegralQuadraticElement, baseChangeFunctional, star_one, mul_one] at this
  linarith [this.1]

end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra

def HasQuadraticRoot {F : Type} [NormedField F] (a b : F) (A : Type) [CommRing A] [Algebra F A] : Prop :=
  ∃ r : A, r ^ 2 = algebraMap F A a + algebraMap F A b * r

def ArS : Prop := AllF fun F _ q ϖ a b A _ _ lam ψ => HasQuadraticRoot a b A → ∀ t : Aˣ, Even (algebraNormValuation ϖ t)

def ExistsNormOddValuation : Prop := AllF fun F _ q ϖ a b A _ _ lam ψ => ¬ HasQuadraticRoot a b A → ∃ t : Aˣ, Odd (algebraNormValuation ϖ t)

def QuadraticValueIsUnit : Prop := AllF fun F _ q ϖ a b A _ _ lam ψ => ¬ HasQuadraticRoot a b A → ∀ x : A, IsIntegral (oF F) x →
  ∃ u : A, IsIntegral (oF F) u ∧ u * (x ^ 2 - algebraMap F A b * x - algebraMap F A a) = 1

def UnitIsNorm : Prop := AllF fun F _ q ϖ a b A _ _ lam ψ => ¬ HasQuadraticRoot a b A → ∀ u : Aˣ, u ∈ OAu (F := F) A →
  ∃ w : QuadraticBaseChange₂ a b A, QuadraticAlgebra.norm w = (u : A)

variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {a b : F}

def gb (lam : A →ₗ[F] F) (ψ : AddChar F ℂ) (u v τ : Aˣ) (z : A × A) : ℂ :=
  if IsIntegral (oF F) (((u⁻¹ : Aˣ) : A) * z.1) ∧ IsIntegral (oF F) (((v⁻¹ : Aˣ) : A) * z.2) then
    ψ (lam ((τ : A) * z.1 * z.2)) else 0

def ub (a b : F) (lam : A →ₗ[F] F) (ψ : AddChar F ℂ) (u : Aˣ) (t : A) (w : QuadraticBaseChange₂ a b A) : ℂ :=
  if IsIntegral (oF F) (algebraMap A (QuadraticBaseChange₂ a b A) ((u⁻¹ : Aˣ) : A) * w) then
    ψ (lam (t * QuadraticAlgebra.norm w)) else 0

def Dlt (lam : A →ₗ[F] F) (δ : Aˣ) : Prop :=
  ∀ y : A, (∀ x : A, IsIntegral (oF F) x → ‖lam (x * y)‖ ≤ 1) ↔ IsIntegral (oF F) (((δ⁻¹ : Aˣ) : A) * y)

def PG1 : Prop := AllF fun F _ q ϖ a b A _ _ lam ψ => ∀ u v τ : Aˣ,
  (∀ y : A, (∀ x : A, IsIntegral (oF F) x → ‖lam ((v : A) * x * y)‖ ≤ 1) →
    IsIntegral (oF F) ((((τ * u)⁻¹ : Aˣ) : A) * y)) →
  four (splitPairing lam) ψ (gb lam ψ u v τ) = fun z => ((q : ℂ) ^ algebraNormValuation ϖ τ) * gb lam ψ (τ * u) (τ * v) (-τ⁻¹) z

def UnitaryBallFourierTransform : Prop := AllF fun F _ q ϖ a b A _ _ lam ψ => ¬ HasQuadraticRoot a b A → ∀ hh u δ t : Aˣ, Dlt lam δ →
  IsIntegral (oF F) ((((t * u * u)⁻¹ : Aˣ) : A) * δ) →
  four (bU lam (hh : A)) ψ (ub a b lam ψ u t) = fun y =>
    ((-1 : ℂ) ^ algebraNormValuation ϖ (δ * t⁻¹) * (q : ℂ) ^ algebraNormValuation ϖ (t * hh⁻¹)) *
      ub a b lam ψ (t * u * hh⁻¹) (-((hh : A) ^ 2) * ((t⁻¹ : Aˣ) : A)) y

def UnitaryBallDecomposition : Prop := AllF fun F _ q ϖ a b A _ _ lam ψ => ¬ HasQuadraticRoot a b A → ∀ δ : Aˣ, Dlt lam δ →
  ∀ φ : QuadraticBaseChange₂ a b A → ℂ, IsSchwartzBruhat₄ (F := F) φ → IsCompactTorusInvariant (F := F) φ →
  ∃ (u : Aˣ) (S : Finset Aˣ) (c : Aˣ → ℂ), (∀ t ∈ S, IsIntegral (oF F) ((((t * u * u)⁻¹ : Aˣ) : A) * δ)) ∧
    ∀ w, φ w = ∑ t ∈ S, c t * ub a b lam ψ u (t : A) w

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.OrbitalIntegralFormula
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.LatticeVolumeRatio
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {β : V → V → F} {ψ : AddChar F ℂ}

def cm (g : V ≃ₗ[F] V) (M : Submodule (oF F) V) : Submodule (oF F) V :=
  M.comap (g.toLinearMap.restrictScalars (oF F))

lemma mem_cm {g : V ≃ₗ[F] V} {M : Submodule (oF F) V} {z : V} : z ∈ cm g M ↔ g z ∈ M := Iff.rfl

lemma lat_cm (h : LF F q ϖ) (g : V ≃ₗ[F] V) {M : Submodule (oF F) V} (hM : Lat M) : Lat (cm g M) := by
  obtain ⟨ι, _, E, rfl⟩ := lat_basis h hM
  have : cm g (Submodule.span (oF F) (Set.range E)) = Submodule.span (oF F) (Set.range (E.map g.symm)) := by
    ext z
    rw [mem_cm, mem_span_basis, mem_span_basis]
    simp [Module.Basis.map_repr]
  rw [this]
  exact lat_basis_span _

lemma perp_cm (hb : Good β) {g : V ≃ₗ[F] V} (hg : ∀ x y, β (g x) (g y) = β x y) (M : Submodule (oF F) V) :
    perp β (cm g M) = cm g (perp β M) := by
  ext y
  rw [mem_perp hb, mem_cm, mem_perp hb]
  constructor
  · intro H x hx
    have := H (g.symm x) (by rw [mem_cm]; simpa using hx)
    rw [← hg (g.symm x) y] at this
    simpa using this
  · intro H x hx
    rw [← hg x y]
    exact H _ hx

lemma ix_cm_cm (g : V ≃ₗ[F] V) (M N : Submodule (oF F) V) : ix (cm g M) (cm g N) = ix M N := by
  rw [latticeIndex_eq_relIndex, latticeIndex_eq_relIndex]
  have e : (cm g N).toAddSubgroup = N.toAddSubgroup.comap g.toAddEquiv.toAddMonoidHom := rfl
  rw [e, AddSubgroup.relIndex_comap]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨g.symm z, by simpa [mem_cm] using hz, by simp⟩

lemma vol_cm (hb : Good β) {g : V ≃ₗ[F] V} (hg : ∀ x y, β (g x) (g y) = β x y) (M : Submodule (oF F) V) :
    vol β (cm g M) = vol β M := by
  unfold vol
  rw [perp_cm hb hg, ix_cm_cm, ix_cm_cm]

lemma J_cm (g : V ≃ₗ[F] V) {M : Submodule (oF F) V} {f : V → ℂ} (hP : Per M f) :
    J (cm g M) (fun x => f (g x)) = J M f := by
  unfold J
  let e : V ⧸ cm g M → V ⧸ M := fun x => Submodule.Quotient.mk (g (Quotient.out x))
  have he : Function.Bijective e := by
    constructor
    · intro a b hab
      have h1 : g (Quotient.out a) - g (Quotient.out b) ∈ M := (Submodule.Quotient.eq M).1 hab
      have h2 : Quotient.out a - Quotient.out b ∈ cm g M := by
        rw [mem_cm, map_sub]; exact h1
      rw [← mk_out' a, ← mk_out' b]
      exact (Submodule.Quotient.eq _).2 h2
    · intro y
      refine ⟨Submodule.Quotient.mk (g.symm (Quotient.out y)), ?_⟩
      have h1 := out_sub (cm g M) (g.symm (Quotient.out y))
      rw [mem_cm, map_sub, LinearEquiv.apply_symm_apply] at h1
      rw [← mk_out' y]
      simp only [e]
      rw [mk_out' y]
      exact ((Submodule.Quotient.eq M).2 h1).trans (mk_out' y)
  refine finsum_eq_of_bijective e he fun x => ?_
  exact (per_sub hP (by
    have := out_sub M (g (Quotient.out x))
    rw [← neg_sub]; exact M.neg_mem this)).symm ▸ rfl

lemma schwartzBruhat_comp_linearAut (h : LF F q ϖ) (g : V ≃ₗ[F] V) {f : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) f) : IsSchwartzBruhat₄ (F := F) (fun x => f (g x)) := by
  obtain ⟨M, W, hM, hW, hMW, hP, hs⟩ := hS
  refine ⟨cm g M, cm g W, lat_cm h g hM, lat_cm h g hW, fun z hz => hMW hz, fun x m hm => ?_, fun x hx => hs _ hx⟩
  beta_reduce
  rw [map_add]; exact hP _ _ hm

theorem latticeIntegral_comp_isometry (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ) {g : V ≃ₗ[F] V} (hg : ∀ x y, β (g x) (g y) = β x y)
    {f : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) f) : sint β (fun x => f (g x)) = sint β f := by
  obtain ⟨M, hM, hP⟩ := schwartz_periodic hS
  have hP' : Per (cm g M) (fun x => f (g x)) := fun x m hm => by
    beta_reduce
    rw [map_add]; exact hP _ _ hm
  rw [schwartzIntegral_eq_of_periodic h hb hψ (lat_cm h g hM) hP' (schwartzBruhat_comp_linearAut h g hS), schwartzIntegral_eq_of_periodic h hb hψ hM hP hS, vol_cm hb hg, J_cm g hP]

theorem four_comp (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ) {g : V ≃ₗ[F] V} (hg : ∀ x y, β (g x) (g y) = β x y)
    {G : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) G) (y : V) : four β ψ (fun x => G (g x)) y = four β ψ G (g y) := by
  unfold four
  rw [← latticeIntegral_comp_isometry h hb hψ hg (schwartz_char h hb hψ hS (g y))]
  simp only [hg]

end UnitaryTraceFormula.OrbitalIntegralFormula
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.LatticeVolumeRatio

variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {a b : F}

def UnitaryUnitSubgroup (a b : F) (A : Type) [CommRing A] [Algebra F A] : Subgroup (QuadraticBaseChange₂ a b A)ˣ where
  carrier := {t | star (t : QuadraticBaseChange₂ a b A) * t = 1}
  mul_mem' {s t} hs ht := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, star_mul] at *
    calc star (t : QuadraticBaseChange₂ a b A) * star (s : QuadraticBaseChange₂ a b A) * ((s : QuadraticBaseChange₂ a b A) * t)
        = (star (s : QuadraticBaseChange₂ a b A) * s) * (star (t : QuadraticBaseChange₂ a b A) * t) := by ring
      _ = 1 := by rw [hs, ht, one_mul]
  one_mem' := by simp
  inv_mem' {t} ht := by
    simp only [Set.mem_ofPred_eq] at *
    have e : (t : QuadraticBaseChange₂ a b A) * ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = 1 := Units.mul_inv t
    have e2 : star ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * star (t : QuadraticBaseChange₂ a b A) = 1 := by
      rw [← star_mul, e, star_one]
    calc star ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A)
        = star ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * (star (t : QuadraticBaseChange₂ a b A) * t) := by
          rw [ht, mul_one]
      _ = (star ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * star (t : QuadraticBaseChange₂ a b A)) * ((t : QuadraticBaseChange₂ a b A) * ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A)) := by ring
      _ = 1 := by rw [e2, e, one_mul]

lemma mem_normOneUnits {t : (QuadraticBaseChange₂ a b A)ˣ} : t ∈ UnitaryUnitSubgroup a b A ↔ star (t : QuadraticBaseChange₂ a b A) * t = 1 := Iff.rfl

lemma TT_eq : TT a b A = UnitaryUnitSubgroup a b A := by
  apply le_antisymm
  · exact (Subgroup.closure_le _).2 fun t ht => ht
  · intro t ht; exact Subgroup.subset_closure ht

lemma T0_le : T0 a b A ≤ UnitaryUnitSubgroup a b A :=
  (Subgroup.closure_le _).2 fun t ht => ht.1

lemma T0_le_TT : T0 a b A ≤ TT a b A := TT_eq (a := a) (b := b) (A := A) ▸ T0_le

def lmul (t : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A ≃ₗ[F] QuadraticBaseChange₂ a b A where
  toFun x := (t : QuadraticBaseChange₂ a b A) * x
  invFun x := ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * x
  map_add' x y := mul_add _ _ _
  map_smul' c x := by
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, RingHom.id_apply]
      simp only [Algebra.mul_smul_comm, smul_add]
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, RingHom.id_apply]
      simp only [Algebra.mul_smul_comm, smul_add]
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

lemma lmul_apply (t : (QuadraticBaseChange₂ a b A)ˣ) (x : QuadraticBaseChange₂ a b A) : lmul (F := F) t x = (t : QuadraticBaseChange₂ a b A) * x := rfl

lemma bU_mul_mul_of_mem_Un (lam : A →ₗ[F] F) (h : A) {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ UnitaryUnitSubgroup a b A) (x y : QuadraticBaseChange₂ a b A) :
    bU lam h ((t : QuadraticBaseChange₂ a b A) * x) ((t : QuadraticBaseChange₂ a b A) * y) = bU lam h x y := by
  unfold bU
  congr 2
  rw [star_mul]
  have := (mem_normOneUnits.1 ht)
  calc (⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * (star x * star (t : QuadraticBaseChange₂ a b A)) * ((t : QuadraticBaseChange₂ a b A) * y)
      = (⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y * (star (t : QuadraticBaseChange₂ a b A) * t) := by ring
    _ = _ := by rw [this, mul_one]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.LatticeVolumeRatio
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ : F}
variable {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup W] [Module F W]
  [FiniteDimensional F W] {β : V → V → F} {β' : W → W → F} {ψ : AddChar F ℂ}

def cm2 (g : V ≃ₗ[F] W) (M : Submodule (oF F) W) : Submodule (oF F) V :=
  M.comap (g.toLinearMap.restrictScalars (oF F))

lemma mem_cm2 {g : V ≃ₗ[F] W} {M : Submodule (oF F) W} {z : V} : z ∈ cm2 g M ↔ g z ∈ M := Iff.rfl

lemma lat_cm2 (h : LF F q ϖ) (g : V ≃ₗ[F] W) {M : Submodule (oF F) W} (hM : Lat M) : Lat (cm2 g M) := by
  obtain ⟨ι, _, E, rfl⟩ := lat_basis h hM
  have : cm2 g (Submodule.span (oF F) (Set.range E)) = Submodule.span (oF F) (Set.range (E.map g.symm)) := by
    ext z
    rw [mem_cm2, mem_span_basis, mem_span_basis]
    simp [Module.Basis.map_repr]
  rw [this]
  exact lat_basis_span _

lemma perp_cm2 (hb : Good β) (hb' : Good β') {g : V ≃ₗ[F] W} (hg : ∀ x y, β' (g x) (g y) = β x y)
    (M : Submodule (oF F) W) : perp β (cm2 g M) = cm2 g (perp β' M) := by
  ext y
  rw [mem_perp hb, mem_cm2, mem_perp hb']
  constructor
  · intro H x hx
    have := H (g.symm x) (by rw [mem_cm2]; simpa using hx)
    rw [← hg (g.symm x) y] at this
    simpa using this
  · intro H x hx
    rw [← hg x y]
    exact H _ hx

lemma ix_cm2_cm2 (g : V ≃ₗ[F] W) (M N : Submodule (oF F) W) : ix (cm2 g M) (cm2 g N) = ix M N := by
  rw [latticeIndex_eq_relIndex, latticeIndex_eq_relIndex]
  have e : (cm2 g N).toAddSubgroup = N.toAddSubgroup.comap g.toAddEquiv.toAddMonoidHom := rfl
  rw [e, AddSubgroup.relIndex_comap]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨g.symm z, by simpa [mem_cm2] using hz, by simp⟩

lemma vol_cm2 (hb : Good β) (hb' : Good β') {g : V ≃ₗ[F] W} (hg : ∀ x y, β' (g x) (g y) = β x y)
    (M : Submodule (oF F) W) : vol β (cm2 g M) = vol β' M := by
  unfold vol
  rw [perp_cm2 hb hb' hg, ix_cm2_cm2, ix_cm2_cm2]

lemma J_cm2 (g : V ≃ₗ[F] W) {M : Submodule (oF F) W} {f : W → ℂ} (hP : Per M f) :
    J (cm2 g M) (fun x => f (g x)) = J M f := by
  unfold J
  let e : V ⧸ cm2 g M → W ⧸ M := fun x => Submodule.Quotient.mk (g (Quotient.out x))
  have he : Function.Bijective e := by
    constructor
    · intro a b hab
      have h1 : g (Quotient.out a) - g (Quotient.out b) ∈ M := (Submodule.Quotient.eq M).1 hab
      have h2 : Quotient.out a - Quotient.out b ∈ cm2 g M := by
        rw [mem_cm2, map_sub]; exact h1
      rw [← mk_out' a, ← mk_out' b]
      exact (Submodule.Quotient.eq _).2 h2
    · intro y
      refine ⟨Submodule.Quotient.mk (g.symm (Quotient.out y)), ?_⟩
      have h1 := out_sub (cm2 g M) (g.symm (Quotient.out y))
      rw [mem_cm2, map_sub, LinearEquiv.apply_symm_apply] at h1
      rw [← mk_out' y]
      simp only [e]
      rw [mk_out' y]
      exact ((Submodule.Quotient.eq M).2 h1).trans (mk_out' y)
  refine finsum_eq_of_bijective e he fun x => ?_
  exact (per_sub hP (by
    have := out_sub M (g (Quotient.out x))
    rw [← neg_sub]; exact M.neg_mem this)).symm ▸ rfl

lemma schwartz_comp_linearEquiv (h : LF F q ϖ) (g : V ≃ₗ[F] W) {f : W → ℂ} (hS : IsSchwartzBruhat₄ (F := F) f) : IsSchwartzBruhat₄ (F := F) (fun x => f (g x)) := by
  obtain ⟨M, W', hM, hW, hMW, hP, hs⟩ := hS
  refine ⟨cm2 g M, cm2 g W', lat_cm2 h g hM, lat_cm2 h g hW, fun z hz => hMW hz, fun x m hm => ?_, fun x hx => hs _ hx⟩
  beta_reduce
  rw [map_add]; exact hP _ _ hm

theorem latticeIntegral_comp_isometry_equiv (h : LF F q ϖ) (hb : Good β) (hb' : Good β') (hψ : HasUnitConductor₂ ϖ ψ) {g : V ≃ₗ[F] W}
    (hg : ∀ x y, β' (g x) (g y) = β x y) {f : W → ℂ} (hS : IsSchwartzBruhat₄ (F := F) f) : sint β (fun x => f (g x)) = sint β' f := by
  obtain ⟨M, hM, hP⟩ := schwartz_periodic hS
  have hP' : Per (cm2 g M) (fun x => f (g x)) := fun x m hm => by
    beta_reduce
    rw [map_add]; exact hP _ _ hm
  rw [schwartzIntegral_eq_of_periodic h hb hψ (lat_cm2 h g hM) hP' (schwartz_comp_linearEquiv h g hS), schwartzIntegral_eq_of_periodic h hb' hψ hM hP hS, vol_cm2 hb hb' hg, J_cm2 g hP]

theorem four_comp2 (h : LF F q ϖ) (hb : Good β) (hb' : Good β') (hψ : HasUnitConductor₂ ϖ ψ) {g : V ≃ₗ[F] W}
    (hg : ∀ x y, β' (g x) (g y) = β x y) {G : W → ℂ} (hS : IsSchwartzBruhat₄ (F := F) G) (y : V) :
    four β ψ (fun x => G (g x)) y = four β' ψ G (g y) := by
  unfold four
  rw [← latticeIntegral_comp_isometry_equiv h hb hb' hψ hg (schwartz_char h hb' hψ hS (g y))]
  simp only [hg]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A A' : Type} [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A']

structure Spl (lam : A →ₗ[F] F) (lam' : A' →ₗ[F] F) (X c : A) (X' c2 : A') (ev : A' →ₗ[F] A) (d : F) : Prop where
  inj : Function.Injective ev
  span : ∀ y : A, ∃ t : F, ∃ φ : A', y = t • (1 : A) + ev φ
  ker : ∀ φ, lam (c * ev φ) = 0
  one : ‖lam c‖ = 1
  X1 : X = d • (1 : A) + ev 1
  MulEv : ∀ φ, X * ev φ = (lam' (c2 * φ) / lam c) • (1 : A) + ev (X' * φ)
  form : ∀ φ ψ, lam (c * (ev φ * ev ψ)) = lam' (c2 * (φ * ψ))

def StableIntegralOverlattices (lam : A →ₗ[F] F) (X c : A) : Set (Submodule (oF F) A) :=
  {Λ | MonogenicOrder X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam (c * y)‖ ≤ 1}

theorem pow_mem_monogenicOrder (X : A) (j : ℕ) : X ^ j ∈ MonogenicOrder (F := F) X := Submodule.subset_span ⟨j, rfl⟩

theorem self_mem_monogenicOrder (X : A) : X ∈ MonogenicOrder (F := F) X := by simpa using pow_mem_monogenicOrder (F := F) X 1

theorem mul_mem_monogenicOrder₂ {X y : A} (hy : y ∈ MonogenicOrder (F := F) X) : X * y ∈ MonogenicOrder (F := F) X := by
  have : Submodule.span (oF F) (Set.range (X ^ ·)) ≤ (MonogenicOrder (F := F) X).comap (LinearMap.mulLeft (oF F) X) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    show X * X ^ j ∈ MonogenicOrder (F := F) X
    rw [← pow_succ']; exact pow_mem_monogenicOrder X (j + 1)
  exact this hy

theorem monogenicOrder_le_of_stable {X : A} {Λ : Submodule (oF F) A} (h1 : (1 : A) ∈ Λ) (hX : ∀ y ∈ Λ, X * y ∈ Λ) : MonogenicOrder X ≤ Λ := by
  unfold MonogenicOrder; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
  show X ^ j ∈ Λ
  induction j with
  | zero => simpa using h1
  | succ j ih => rw [pow_succ']; exact hX _ ih

theorem smul_one_mem {q : ℕ} {ϖ : F} (h : LF F q ϖ) {Λ : Submodule (oF F) A} {t : F} (ht : ‖t‖ ≤ 1)
    (h1 : (1 : A) ∈ Λ) : t • (1 : A) ∈ Λ := UnitaryTraceFormula.IntegralClosureIndex.smul_mem_lattice_of_norm_le_one h h1 ht

def gS (ev : A' →ₗ[F] A) (Λ' : Submodule (oF F) A') : Submodule (oF F) A :=
  Submodule.span (oF F) {1} ⊔ Λ'.map (ev.restrictScalars (oF F))

theorem mem_extendedLattice {q : ℕ} {ϖ : F} (h : LF F q ϖ) {ev : A' →ₗ[F] A} {Λ' : Submodule (oF F) A'} {y : A} :
    y ∈ gS ev Λ' ↔ ∃ t : F, ‖t‖ ≤ 1 ∧ ∃ φ ∈ Λ', y = t • (1 : A) + ev φ := by
  unfold gS; rw [Submodule.mem_sup]
  constructor
  · rintro ⟨z, hz, w, hw, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 hw
    exact ⟨(r : F), (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ h).1 r.2, φ, hφ, rfl⟩
  · rintro ⟨t, ht, φ, hφ, rfl⟩
    exact ⟨t • 1, smul_one_mem h ht (Submodule.mem_span_singleton_self 1), ev φ, Submodule.mem_map_of_mem hφ, rfl⟩

section
variable {lam : A →ₗ[F] F} {lam' : A' →ₗ[F] F} {X c : A} {X' c2 : A'} {ev : A' →ₗ[F] A} {d : F}

theorem lc_ne (hS : Spl lam lam' X c X' c2 ev d) : lam c ≠ 0 := by
  intro h0; have h1 := hS.one; rw [h0, norm_zero] at h1; exact zero_ne_one h1

theorem lam_split (hS : Spl lam lam' X c X' c2 ev d) (t : F) (φ : A') :
    lam (c * (t • (1 : A) + ev φ)) = t * lam c := by
  rw [mul_add, map_add, hS.ker, add_zero, mul_smul_comm, mul_one, map_smul, smul_eq_mul]

theorem decomp (hS : Spl lam lam' X c X' c2 ev d) (y : A) :
    ∃ φ : A', y = (lam (c * y) / lam c) • (1 : A) + ev φ := by
  obtain ⟨t, φ, rfl⟩ := hS.span y
  exact ⟨φ, by rw [lam_split hS, mul_div_cancel_right₀ _ (lc_ne hS)]⟩

theorem split_inj (hS : Spl lam lam' X c X' c2 ev d) {t s : F} {φ ψ : A'}
    (he : t • (1 : A) + ev φ = s • (1 : A) + ev ψ) : t = s ∧ φ = ψ := by
  have h1 : t = s := by
    have := congrArg (fun y => lam (c * y)) he
    simp only [lam_split hS] at this
    exact mul_right_cancel₀ (lc_ne hS) this
  subst h1
  exact ⟨rfl, hS.inj (add_left_cancel he)⟩

theorem mu_eq (hS : Spl lam lam' X c X' c2 ev d) (φ : A') : lam (c * (X * ev φ)) = lam' (c2 * φ) := by
  rw [hS.MulEv, lam_split hS, div_mul_cancel₀ _ (lc_ne hS)]

theorem functional_mul_generator_eq (hS : Spl lam lam' X c X' c2 ev d) : lam (c * X) = d * lam c := by
  rw [hS.X1, lam_split hS]

theorem coef_int (hS : Spl lam lam' X c X' c2 ev d) {y : A} (hy : ‖lam (c * y)‖ ≤ 1) :
    ‖lam (c * y) / lam c‖ ≤ 1 := by
  rwa [norm_div, hS.one, div_one]

theorem d_int (hS : Spl lam lam' X c X' c2 ev d) (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) : ‖d‖ ≤ 1 := by
  have := H0 X (self_mem_monogenicOrder X)
  rwa [functional_mul_generator_eq hS, norm_mul, hS.one, mul_one] at this

theorem embedding_generator_mul (hS : Spl lam lam' X c X' c2 ev d) (φ : A') :
    ev (X' * φ) = X * ev φ - (lam (c * (X * ev φ)) / lam c) • (1 : A) := by
  rw [mu_eq hS, hS.MulEv]; abel

end

section
variable {lam : A →ₗ[F] F} {lam' : A' →ₗ[F] F} {X c : A} {X' c2 : A'} {ev : A' →ₗ[F] A} {d : F}
  {q : ℕ} {ϖ : F}

theorem ev_pow_mem (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) (j : ℕ) : ev (X' ^ j) ∈ MonogenicOrder (F := F) X := by
  induction j with
  | zero =>
    rw [pow_zero]
    have e : ev 1 = X - d • (1 : A) := by rw [hS.X1]; abel
    rw [e]; exact Submodule.sub_mem _ (self_mem_monogenicOrder X) (smul_one_mem h (d_int hS H0) (one_mem_monogenicOrder X))
  | succ j ih =>
    rw [pow_succ', embedding_generator_mul hS]
    exact Submodule.sub_mem _ (mul_mem_monogenicOrder₂ ih) (smul_one_mem h (coef_int hS (H0 _ (mul_mem_monogenicOrder₂ ih))) (one_mem_monogenicOrder X))

theorem embedding_monogenicOrder (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) {φ : A'} (hφ : φ ∈ MonogenicOrder (F := F) X') : ev φ ∈ MonogenicOrder (F := F) X := by
  have : Submodule.span (oF F) (Set.range (X' ^ ·)) ≤ (MonogenicOrder (F := F) X).comap (ev.restrictScalars (oF F)) :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ev_pow_mem hS h H0 j)
  exact this hφ

theorem generator_mul_mem_extendedLattice (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ) {Λ' : Submodule (oF F) A'} (hd : ‖d‖ ≤ 1)
    (h1 : (1 : A') ∈ Λ') (hX : ∀ φ ∈ Λ', X' * φ ∈ Λ') (hμ : ∀ φ ∈ Λ', ‖lam' (c2 * φ)‖ ≤ 1) :
    ∀ y ∈ gS ev Λ', X * y ∈ gS ev Λ' := by
  have := h.ultra
  intro y hy
  rw [mem_extendedLattice h] at hy ⊢
  obtain ⟨t, ht, φ, hφ, rfl⟩ := hy
  refine ⟨t * d + lam' (c2 * φ) / lam c, ?_, t • 1 + X' * φ, Submodule.add_mem _ (UnitaryTraceFormula.IntegralClosureIndex.smul_mem_lattice_of_norm_le_one h h1 ht) (hX φ hφ), ?_⟩
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_one₀ ht (norm_nonneg _) hd
    · rw [norm_div, hS.one, div_one]; exact hμ φ hφ
  · rw [mul_add, mul_smul_comm, mul_one, hS.MulEv, map_add, map_smul, hS.X1, smul_add, smul_smul, add_smul]; abel

theorem one_mem_extendedLattice (h : LF F q ϖ) (Λ' : Submodule (oF F) A') : (1 : A) ∈ gS ev Λ' :=
  (mem_extendedLattice h).2 ⟨1, by simp, 0, Submodule.zero_mem _, by simp⟩

theorem gS_le_gS_of_le {Λ₁ Λ₂ : Submodule (oF F) A'} (hle : Λ₁ ≤ Λ₂) : gS ev Λ₁ ≤ gS ev Λ₂ :=
  sup_le_sup_left (Submodule.map_mono hle) _

theorem monogenicOrder_eq_of_split (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) : MonogenicOrder X = gS ev (MonogenicOrder (F := F) X') := by
  apply le_antisymm
  · refine monogenicOrder_le_of_stable (one_mem_extendedLattice h _) (generator_mul_mem_extendedLattice hS h (d_int hS H0) (one_mem_monogenicOrder X') (fun φ hφ => mul_mem_monogenicOrder₂ hφ) ?_)
    intro φ hφ; rw [← mu_eq hS]; exact H0 _ (mul_mem_monogenicOrder₂ (embedding_monogenicOrder hS h H0 hφ))
  · intro y hy
    obtain ⟨t, ht, φ, hφ, rfl⟩ := (mem_extendedLattice h).1 hy
    exact Submodule.add_mem _ (smul_one_mem h ht (one_mem_monogenicOrder X)) (embedding_monogenicOrder hS h H0 hφ)

theorem comap_extendedLattice (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ) (Λ' : Submodule (oF F) A') :
    (gS ev Λ').comap (ev.restrictScalars (oF F)) = Λ' := by
  ext φ
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, mem_extendedLattice h]
  constructor
  · rintro ⟨t, ht, ψ, hψ, he⟩
    obtain ⟨-, rfl⟩ := split_inj hS (t := 0) (φ := φ) (by simpa using he)
    exact hψ
  · intro hφ; exact ⟨0, by simp, φ, hφ, by simp⟩

theorem gS_comap_eq_self (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ) {Λ : Submodule (oF F) A}
    (h1 : (1 : A) ∈ Λ) (hl : ∀ y ∈ Λ, ‖lam (c * y)‖ ≤ 1) : gS ev (Λ.comap (ev.restrictScalars (oF F))) = Λ := by
  ext y
  rw [mem_extendedLattice h]
  constructor
  · rintro ⟨t, ht, φ, hφ, rfl⟩; exact Submodule.add_mem _ (smul_one_mem h ht h1) hφ
  · intro hy
    obtain ⟨φ, hφ⟩ := decomp hS y
    refine ⟨_, coef_int hS (hl y hy), φ, ?_, hφ⟩
    show ev φ ∈ Λ
    have : ev φ = y - (lam (c * y) / lam c) • (1 : A) := by rw [hφ]; abel_nf; rw [lam_split hS, mul_div_cancel_right₀ _ (lc_ne hS)]; abel
    rw [this]; exact Submodule.sub_mem _ hy (smul_one_mem h (coef_int hS (hl y hy)) h1)

end
end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A A' : Type} [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A']
  {lam : A →ₗ[F] F} {lam' : A' →ₗ[F] F} {X c : A} {X' c2 : A'} {ev : A' →ₗ[F] A} {d : F}
  {q : ℕ} {ϖ : F}

theorem comap_order_splitting (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) : (MonogenicOrder (F := F) X).comap (ev.restrictScalars (oF F)) = MonogenicOrder X' := by
  rw [monogenicOrder_eq_of_split hS h H0, comap_extendedLattice hS h]

theorem sub_coef {y : A} {s : F} {φ : A'} (hφ : y = s • (1 : A) + ev φ) : ev φ = y - s • (1 : A) := by
  rw [eq_sub_iff_add_eq, add_comm]; exact hφ.symm

theorem mapsTo_e (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) {Λ : Submodule (oF F) A} (hΛ : Λ ∈ StableIntegralOverlattices lam X c) :
    Λ.comap (ev.restrictScalars (oF F)) ∈ StableIntegralOverlattices lam' X' c2 := by
  obtain ⟨hR, hX, hl⟩ := hΛ
  refine ⟨fun φ hφ => hR (embedding_monogenicOrder hS h H0 hφ), fun φ hφ => ?_, fun φ hφ => ?_⟩
  · have hφ' : ev φ ∈ Λ := hφ
    show ev (X' * φ) ∈ Λ
    rw [embedding_generator_mul hS]
    exact Submodule.sub_mem _ (hX _ hφ') (smul_one_mem h (coef_int hS (hl _ (hX _ hφ'))) (hR (one_mem_monogenicOrder X)))
  · have hφ' : ev φ ∈ Λ := hφ
    rw [← mu_eq hS]; exact hl _ (hX _ hφ')

theorem gS_mem_of_Spl (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) {Λ' : Submodule (oF F) A'} (hΛ : Λ' ∈ StableIntegralOverlattices lam' X' c2) :
    gS ev Λ' ∈ StableIntegralOverlattices lam X c := by
  obtain ⟨hR, hX, hl⟩ := hΛ
  refine ⟨(monogenicOrder_eq_of_split hS h H0).le.trans (gS_le_gS_of_le hR), generator_mul_mem_extendedLattice hS h (d_int hS H0) (hR (one_mem_monogenicOrder X')) hX hl, ?_⟩
  intro y hy
  obtain ⟨t, ht, φ, hφ, rfl⟩ := (mem_extendedLattice h).1 hy
  rw [lam_split hS, norm_mul, hS.one, mul_one]; exact ht

theorem card_eq (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) {Λ : Submodule (oF F) A} (hΛ : Λ ∈ StableIntegralOverlattices lam X c) :
    Nat.card (Λ ⧸ (MonogenicOrder (F := F) X).comap Λ.subtype) = Nat.card (Λ.comap (ev.restrictScalars (oF F)) ⧸
      (MonogenicOrder (F := F) X').comap (Λ.comap (ev.restrictScalars (oF F))).subtype) := by
  obtain ⟨hR, hX, hl⟩ := hΛ
  set Λ' := Λ.comap (ev.restrictScalars (oF F)) with hΛ'
  let f : Λ' →ₗ[oF F] Λ ⧸ (MonogenicOrder (F := F) X).comap Λ.subtype :=
    ((MonogenicOrder (F := F) X).comap Λ.subtype).mkQ ∘ₗ (ev.restrictScalars (oF F)).restrict (p := Λ') (q := Λ) (fun φ hφ => hφ)
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨φ, hφ⟩ := decomp hS y
    have hs := coef_int hS (hl y hy)
    have hφΛ : ev φ ∈ Λ := by
      rw [sub_coef hφ]; exact Submodule.sub_mem _ hy (smul_one_mem h hs (hR (one_mem_monogenicOrder X)))
    refine ⟨⟨φ, hφΛ⟩, ?_⟩
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub]
    show ev φ - y ∈ MonogenicOrder X
    rw [sub_coef hφ, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (smul_one_mem h hs (one_mem_monogenicOrder X))
  have hker : LinearMap.ker f = (MonogenicOrder (F := F) X').comap Λ'.subtype := by
    ext φ
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, ← comap_order_splitting hS h H0, Submodule.mem_comap]
    show Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; rfl
  exact (Nat.card_congr ((Submodule.quotEquivOfEq _ _ hker).symm.trans (f.quotKerEquivOfSurjective hsurj)).toEquiv).symm

theorem linearLatticeCount_split (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) : LinearLatticeCount q lam X c = LinearLatticeCount q lam' X' c2 := by
  show ∑ᶠ Λ ∈ StableIntegralOverlattices lam X c, (-1 : ℤ) ^ len q Λ (MonogenicOrder X) = ∑ᶠ Λ' ∈ StableIntegralOverlattices lam' X' c2, (-1 : ℤ) ^ len q Λ' (MonogenicOrder X')
  refine finsum_mem_eq_of_bijOn (fun Λ => Λ.comap (ev.restrictScalars (oF F)))
    ⟨fun Λ hΛ => mapsTo_e hS h H0 hΛ, ?_, ?_⟩ ?_
  · intro Λ₁ h₁ Λ₂ h₂ he
    simp only at he
    rw [← gS_comap_eq_self hS h (h₁.1 (one_mem_monogenicOrder X)) h₁.2.2, he, gS_comap_eq_self hS h (h₂.1 (one_mem_monogenicOrder X)) h₂.2.2]
  · intro Λ' hΛ'
    exact ⟨gS ev Λ', gS_mem_of_Spl hS h H0 hΛ', comap_extendedLattice hS h Λ'⟩
  · intro Λ hΛ
    simp only [len]; rw [card_eq hS h H0 hΛ]

end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A A' : Type} [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A']
  {a b : F}

def SU (a b : F) (lam : A →ₗ[F] F) (X c : A) : Set (Submodule (oF F) (QuadraticBaseChange₂ a b A)) :=
  {L | (∀ y ∈ L, (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L ∧ (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L) ∧ (1 : QuadraticBaseChange₂ a b A) ∈ L ∧
    ∀ y, y ∈ L ↔ ∀ x ∈ L, IsIntegralQuadraticElement (baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y))}

theorem unitaryLatticeCount_eq (lam : A →ₗ[F] F) (X c : A) : UnitaryLatticeCount (a := a) (b := b) lam X c = Nat.card (SU a b lam X c) := rfl

theorem hermitianForm_eq_re_im (lam : A →ₗ[F] F) (c : A) (x y : QuadraticBaseChange₂ a b A) :
    baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y) =
    ⟨lam (c * (x.re * y.re)) + b * lam (c * (x.im * y.re)) - a * lam (c * (x.im * y.im)),
     lam (c * (x.re * y.im)) - lam (c * (x.im * y.re))⟩ := by
  have e1 : ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y).re =
      c * (x.re * y.re) + b • (c * (x.im * y.re)) - a • (c * (x.im * y.im)) := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, Algebra.smul_def]; ring
  have e2 : ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y).im = c * (x.re * y.im) - c * (x.im * y.re) := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]; ring
  unfold baseChangeFunctional; rw [e1, e2]; simp only [map_add, map_sub, map_smul, smul_eq_mul]

theorem P1 (lam : A →ₗ[F] F) (c : A) (y : QuadraticBaseChange₂ a b A) :
    baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star 1 * y) = ⟨lam (c * y.re), lam (c * y.im)⟩ := by
  rw [hermitianForm_eq_re_im]; simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem quadratic_scalar_mul_eq (X : A) (y : QuadraticBaseChange₂ a b A) : (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * y = ⟨X * y.re, X * y.im⟩ := by
  ext <;> simp

def sc (s1 s2 : F) : QuadraticBaseChange₂ a b A := ⟨s1 • 1, s2 • 1⟩
@[simp] theorem sc_re (s1 s2 : F) : (sc s1 s2 : QuadraticBaseChange₂ a b A).re = s1 • 1 := rfl
@[simp] theorem sc_im (s1 s2 : F) : (sc s1 s2 : QuadraticBaseChange₂ a b A).im = s2 • 1 := rfl

def evB (ev : A' →ₗ[F] A) : QuadraticBaseChange₂ a b A' →ₗ[oF F] QuadraticBaseChange₂ a b A where
  toFun z := ⟨ev z.re, ev z.im⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp [LinearMap.map_smul_of_tower]
@[simp] theorem baseChangeEmbedding_re (ev : A' →ₗ[F] A) (z : QuadraticBaseChange₂ a b A') : (evB ev z : QuadraticBaseChange₂ a b A).re = ev z.re := rfl
@[simp] theorem baseChangeEmbedding_im (ev : A' →ₗ[F] A) (z : QuadraticBaseChange₂ a b A') : (evB ev z : QuadraticBaseChange₂ a b A).im = ev z.im := rfl

theorem sc_mem {q : ℕ} {ϖ : F} (h : LF F q ϖ) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (h1 : (1 : QuadraticBaseChange₂ a b A) ∈ L)
    (hω : ∀ y ∈ L, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L) {s1 s2 : F} (hs1 : ‖s1‖ ≤ 1) (hs2 : ‖s2‖ ≤ 1) :
    (sc s1 s2 : QuadraticBaseChange₂ a b A) ∈ L := by
  have e : (sc s1 s2 : QuadraticBaseChange₂ a b A) = s1 • (1 : QuadraticBaseChange₂ a b A) + s2 • ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * 1) := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rw [e]; exact L.add_mem (UnitaryTraceFormula.IntegralClosureIndex.smul_mem_lattice_of_norm_le_one h h1 hs1) (UnitaryTraceFormula.IntegralClosureIndex.smul_mem_lattice_of_norm_le_one h (hω 1 h1) hs2)

def gB (ev : A' →ₗ[F] A) (L' : Submodule (oF F) (QuadraticBaseChange₂ a b A')) : Submodule (oF F) (QuadraticBaseChange₂ a b A) :=
  Submodule.span (oF F) {1, ⟨0, 1⟩} ⊔ L'.map (evB ev)

theorem mem_extendedQuadraticLattice {q : ℕ} {ϖ : F} (h : LF F q ϖ) {ev : A' →ₗ[F] A} {L' : Submodule (oF F) (QuadraticBaseChange₂ a b A')}
    {y : QuadraticBaseChange₂ a b A} : y ∈ gB ev L' ↔ ∃ s1 s2 : F, ‖s1‖ ≤ 1 ∧ ‖s2‖ ≤ 1 ∧ ∃ z ∈ L', y = sc s1 s2 + evB ev z := by
  unfold gB; rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨r1, r2, rfl⟩ := Submodule.mem_span_pair.1 hu
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hv
    refine ⟨r1, r2, (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ h).1 r1.2, (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ h).1 r2.2, z, hz, ?_⟩
    congr 1; ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> rfl
  · rintro ⟨s1, s2, h1, h2, z, hz, rfl⟩
    refine ⟨sc s1 s2, ?_, evB ev z, Submodule.mem_map_of_mem hz, rfl⟩
    have e : (sc s1 s2 : QuadraticBaseChange₂ a b A) = (⟨s1, (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ h).2 h1⟩ : oF F) • (1 : QuadraticBaseChange₂ a b A) +
        (⟨s2, (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ h).2 h2⟩ : oF F) • (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) := by
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> rfl
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))


section
variable {lam : A →ₗ[F] F} {lam' : A' →ₗ[F] F} {X c : A} {X' c2 : A'} {ev : A' →ₗ[F] A} {d : F}
  {q : ℕ} {ϖ : F}

theorem decompB (hS : Spl lam lam' X c X' c2 ev d) (y : QuadraticBaseChange₂ a b A) :
    ∃ w : QuadraticBaseChange₂ a b A', y = sc (lam (c * y.re) / lam c) (lam (c * y.im) / lam c) + evB ev w := by
  obtain ⟨φ1, h1⟩ := decomp hS y.re
  obtain ⟨φ2, h2⟩ := decomp hS y.im
  exact ⟨⟨φ1, φ2⟩, QuadraticAlgebra.ext h1 h2⟩

theorem splitB_inj (hS : Spl lam lam' X c X' c2 ev d) {s1 s2 t1 t2 : F} {z w : QuadraticBaseChange₂ a b A'}
    (he : (sc s1 s2 : QuadraticBaseChange₂ a b A) + evB ev z = sc t1 t2 + evB ev w) : s1 = t1 ∧ s2 = t2 ∧ z = w := by
  have e1 := split_inj hS (congrArg QuadraticAlgebra.re he)
  have e2 := split_inj hS (congrArg QuadraticAlgebra.im he)
  exact ⟨e1.1, e2.1, QuadraticAlgebra.ext e1.2 e2.2⟩

theorem eq_sub_of' {M : Type} [AddCommGroup M] {y u v : M} (hh : y = u + v) : v = y - u := by
  rw [hh]; abel

theorem bil (hS : Spl lam lam' X c X' c2 ev d) (s t : F) (φ ψ : A') :
    lam (c * ((s • (1 : A) + ev φ) * (t • (1 : A) + ev ψ))) = s * t * lam c + lam' (c2 * (φ * ψ)) := by
  have e : c * ((s • (1 : A) + ev φ) * (t • (1 : A) + ev ψ)) =
      (s * t) • c + s • (c * ev ψ) + t • (c * ev φ) + c * (ev φ * ev ψ) := by
    simp only [Algebra.smul_def, map_mul]; ring
  rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, hS.ker, hS.ker, hS.form]
  simp only [smul_eq_mul, mul_zero, add_zero]

theorem form_split (hS : Spl lam lam' X c X' c2 ev d) (s1 s2 t1 t2 : F) (z w : QuadraticBaseChange₂ a b A') :
    baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star (sc s1 s2 + evB ev z) * (sc t1 t2 + evB ev w)) =
    ⟨lam c * (s1 * t1 + b * s2 * t1 - a * s2 * t2) + (baseChangeFunctional lam' ((⟨c2, 0⟩ : QuadraticBaseChange₂ a b A') * star z * w)).re,
     lam c * (s1 * t2 - s2 * t1) + (baseChangeFunctional lam' ((⟨c2, 0⟩ : QuadraticBaseChange₂ a b A') * star z * w)).im⟩ := by
  rw [hermitianForm_eq_re_im, hermitianForm_eq_re_im]
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, sc_re, sc_im, baseChangeEmbedding_re, baseChangeEmbedding_im, bil hS]
  ext <;> simp only <;> ring

theorem sc_zero : (sc 0 0 : QuadraticBaseChange₂ a b A) = 0 := by ext <;> simp

theorem form_e (hS : Spl lam lam' X c X' c2 ev d) (s1 s2 : F) (z w : QuadraticBaseChange₂ a b A') :
    IsIntegralQuadraticElement (baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star (sc s1 s2 + evB ev z) * evB ev w)) ↔
    IsIntegralQuadraticElement (baseChangeFunctional lam' ((⟨c2, 0⟩ : QuadraticBaseChange₂ a b A') * star z * w)) := by
  have e : evB ev w = (sc 0 0 : QuadraticBaseChange₂ a b A) + evB ev w := by rw [sc_zero, zero_add]
  rw [e, form_split hS]; simp only [IsIntegralQuadraticElement, mul_zero, sub_zero, add_zero, zero_add]

theorem e_form (hS : Spl lam lam' X c X' c2 ev d) (t1 t2 : F) (z w : QuadraticBaseChange₂ a b A') :
    IsIntegralQuadraticElement (baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star (evB ev z) * (sc t1 t2 + evB ev w))) ↔
    IsIntegralQuadraticElement (baseChangeFunctional lam' ((⟨c2, 0⟩ : QuadraticBaseChange₂ a b A') * star z * w)) := by
  have e : evB ev z = (sc 0 0 : QuadraticBaseChange₂ a b A) + evB ev z := by rw [sc_zero, zero_add]
  rw [e, form_split hS]; simp only [IsIntegralQuadraticElement, mul_zero, zero_mul, sub_zero, add_zero, zero_add]

end
end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A A' : Type} [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A']
  {a b : F} {lam : A →ₗ[F] F} {lam' : A' →ₗ[F] F} {X c : A} {X' c2 : A'} {ev : A' →ₗ[F] A} {d : F}
  {q : ℕ} {ϖ : F}

theorem norm_functional_re_im_le_one {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : L ∈ SU a b lam X c) {y : QuadraticBaseChange₂ a b A} (hy : y ∈ L) :
    ‖lam (c * y.re)‖ ≤ 1 ∧ ‖lam (c * y.im)‖ ≤ 1 := by
  have := (hL.2.2 y).1 hy 1 hL.2.1
  rw [P1] at this; exact this

theorem baseChangeEmbedding_generator_mul (hS : Spl lam lam' X c X' c2 ev d) (z : QuadraticBaseChange₂ a b A') :
    evB ev ((⟨X', 0⟩ : QuadraticBaseChange₂ a b A') * z) = (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * evB ev z -
      sc (lam (c * ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * evB ev z).re) / lam c) (lam (c * ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * evB ev z).im) / lam c) := by
  rw [quadratic_scalar_mul_eq, quadratic_scalar_mul_eq]
  ext <;> simp only [baseChangeEmbedding_re, baseChangeEmbedding_im, sc_re, sc_im, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub] <;> exact embedding_generator_mul hS _

theorem baseChangeEmbedding_omega_mul (z : QuadraticBaseChange₂ a b A') : evB ev ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A') * z) = (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * evB ev z := by
  ext <;> simp [← Algebra.smul_def, map_smul]

theorem baseChangeEmbedding_one (hS : Spl lam lam' X c X' c2 ev d) :
    evB ev (1 : QuadraticBaseChange₂ a b A') = (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * 1 - sc d 0 := by
  ext
  · simp only [baseChangeEmbedding_re, QuadraticAlgebra.re_one, QuadraticAlgebra.re_sub, sc_re, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_one, mul_zero, add_zero, mul_one]
    rw [hS.X1]; abel
  · simp [QuadraticAlgebra.im_one, QuadraticAlgebra.re_one]

theorem e_memU (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hL : L ∈ SU a b lam X c) : L.comap (evB ev) ∈ SU a b lam' X' c2 := by
  have hω := fun y hy => (hL.1 y hy).2
  have hXs := fun y hy => (hL.1 y hy).1
  have h1 := hL.2.1
  refine ⟨fun z hz => ⟨?_, ?_⟩, ?_, fun w => ?_⟩
  · have hz' : evB ev z ∈ L := hz
    have hy := hXs _ hz'
    have hc := norm_functional_re_im_le_one hL hy
    show evB ev _ ∈ L
    rw [baseChangeEmbedding_generator_mul hS z]
    exact L.sub_mem hy (sc_mem h h1 hω (coef_int hS hc.1) (coef_int hS hc.2))
  · have hz' : evB ev z ∈ L := hz
    show evB ev _ ∈ L
    rw [baseChangeEmbedding_omega_mul]; exact hω _ hz'
  · show evB ev 1 ∈ L
    rw [baseChangeEmbedding_one hS]
    have hX1 := hXs _ h1
    have hd : ‖d‖ ≤ 1 := by
      have := (norm_functional_re_im_le_one hL hX1).1
      rw [quadratic_scalar_mul_eq, QuadraticAlgebra.re_one, mul_one, functional_mul_generator_eq hS, norm_mul, hS.one, mul_one] at this; exact this
    exact L.sub_mem hX1 (sc_mem h h1 hω hd (by simp))
  · constructor
    · intro hw z hz
      have := (hL.2.2 (evB ev w)).1 hw (evB ev z) hz
      have e : evB ev z = (sc 0 0 : QuadraticBaseChange₂ a b A) + evB ev z := by rw [sc_zero, zero_add]
      rw [e] at this; exact (form_e hS 0 0 z w).1 this
    · intro H
      show evB ev w ∈ L
      rw [hL.2.2]
      intro x hx
      obtain ⟨z, hz⟩ := decompB hS x
      have hc := norm_functional_re_im_le_one hL hx
      have hzL : evB ev z ∈ L := by
        rw [eq_sub_of' hz]; exact L.sub_mem hx (sc_mem h h1 hω (coef_int hS hc.1) (coef_int hS hc.2))
      rw [hz]; exact (form_e hS _ _ z w).2 (H z hzL)


theorem gB_comap_eq_self (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hL : L ∈ SU a b lam X c) : gB ev (L.comap (evB ev)) = L := by
  have hω := fun y hy => (hL.1 y hy).2
  ext y; rw [mem_extendedQuadraticLattice h]
  constructor
  · rintro ⟨s1, s2, h1, h2, z, hz, rfl⟩
    exact L.add_mem (sc_mem h hL.2.1 hω h1 h2) hz
  · intro hy
    obtain ⟨w, hw⟩ := decompB hS y
    have hc := norm_functional_re_im_le_one hL hy
    refine ⟨_, _, coef_int hS hc.1, coef_int hS hc.2, w, ?_, hw⟩
    show evB ev w ∈ L
    rw [eq_sub_of' hw]; exact L.sub_mem hy (sc_mem h hL.2.1 hω (coef_int hS hc.1) (coef_int hS hc.2))

theorem comap_extendedQuadraticLattice (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ) (L' : Submodule (oF F) (QuadraticBaseChange₂ a b A')) :
    (gB ev L').comap (evB ev) = L' := by
  ext w
  rw [Submodule.mem_comap, mem_extendedQuadraticLattice h]
  constructor
  · rintro ⟨s1, s2, h1, h2, z, hz, he⟩
    have e : evB ev w = (sc 0 0 : QuadraticBaseChange₂ a b A) + evB ev w := by rw [sc_zero, zero_add]
    rw [e] at he
    obtain ⟨-, -, rfl⟩ := splitB_inj hS he
    exact hz
  · intro hw; exact ⟨0, 0, by simp, by simp, w, hw, by rw [sc_zero, zero_add]⟩

theorem nK {x y z : F} (h : LF F q ϖ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖x + y - z‖ ≤ 1 := by
  have := h.ultra
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le hx hy)) (by rwa [norm_neg]))

theorem nM {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem nA {x y : F} (h : LF F q ϖ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 := by
  have := h.ultra
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem generator_mul_smul_one_add_embedding (hS : Spl lam lam' X c X' c2 ev d) (s : F) (φ : A') :
    X * (s • (1 : A) + ev φ) = (s * d + lam' (c2 * φ) / lam c) • (1 : A) + ev (s • 1 + X' * φ) := by
  rw [mul_add, mul_smul_comm, mul_one, hS.MulEv, map_add, map_smul, hS.X1, smul_add, smul_smul, add_smul]; abel

theorem omega_mul_scalar_add_baseChangeEmbedding (s1 s2 : F) (z : QuadraticBaseChange₂ a b A') : (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * (sc s1 s2 + evB ev z) =
    sc (a * s2) (s1 + b * s2) + evB ev ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A') * z) := by
  rw [mul_add, baseChangeEmbedding_omega_mul]; congr 1
  ext <;> simp [Algebra.smul_def]


theorem one_mem_extendedQuadraticLattice (h : LF F q ϖ) (L' : Submodule (oF F) (QuadraticBaseChange₂ a b A')) : (1 : QuadraticBaseChange₂ a b A) ∈ gB ev L' := by
  rw [mem_extendedQuadraticLattice h]
  refine ⟨1, 0, by simp, by simp, 0, L'.zero_mem, ?_⟩
  rw [map_zero, add_zero]; ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem baseChangeEmbedding_mem_extendedQuadraticLattice (h : LF F q ϖ) {L' : Submodule (oF F) (QuadraticBaseChange₂ a b A')} {z : QuadraticBaseChange₂ a b A'} (hz : z ∈ L') :
    evB ev z ∈ gB ev L' :=
  (mem_extendedQuadraticLattice h).2 ⟨0, 0, by simp, by simp, z, hz, by rw [sc_zero, zero_add]⟩

theorem gB_mem_SU (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ) (hab : IsUnramifiedQuadratic F a b) (hd : ‖d‖ ≤ 1)
    {L' : Submodule (oF F) (QuadraticBaseChange₂ a b A')} (hL : L' ∈ SU a b lam' X' c2) : gB ev L' ∈ SU a b lam X c := by
  have hω' := fun y hy => (hL.1 y hy).2
  have hX' := fun y hy => (hL.1 y hy).1
  have h1' := hL.2.1
  refine ⟨fun y hy => ⟨?_, ?_⟩, one_mem_extendedQuadraticLattice h L', fun y => ?_⟩
  · rw [mem_extendedQuadraticLattice h] at hy ⊢
    obtain ⟨s1, s2, h1, h2, z, hz, rfl⟩ := hy
    have hc := norm_functional_re_im_le_one hL hz
    refine ⟨s1 * d + lam' (c2 * z.re) / lam c, s2 * d + lam' (c2 * z.im) / lam c,
      nA h (nM h1 hd) (by rw [norm_div, hS.one, div_one]; exact hc.1),
      nA h (nM h2 hd) (by rw [norm_div, hS.one, div_one]; exact hc.2),
      sc s1 s2 + (⟨X', 0⟩ : QuadraticBaseChange₂ a b A') * z, L'.add_mem (sc_mem h h1' hω' h1 h2) (hX' z hz), ?_⟩
    rw [quadratic_scalar_mul_eq, quadratic_scalar_mul_eq]
    ext
    · simp only [QuadraticAlgebra.re_add, sc_re, baseChangeEmbedding_re]; exact generator_mul_smul_one_add_embedding hS s1 z.re
    · simp only [QuadraticAlgebra.im_add, sc_im, baseChangeEmbedding_im]; exact generator_mul_smul_one_add_embedding hS s2 z.im
  · rw [mem_extendedQuadraticLattice h] at hy ⊢
    obtain ⟨s1, s2, h1, h2, z, hz, rfl⟩ := hy
    exact ⟨a * s2, s1 + b * s2, nM hab.1 h2, nA h h1 (nM hab.2.1 h2), _, hω' z hz, omega_mul_scalar_add_baseChangeEmbedding s1 s2 z⟩
  · obtain ⟨w, hw⟩ := decompB hS y
    constructor
    · intro hy x hx
      rw [mem_extendedQuadraticLattice h] at hy hx
      obtain ⟨t1, t2, ht1, ht2, w', hw', rfl⟩ := hy
      obtain ⟨s1, s2, hs1, hs2, z, hz, rfl⟩ := hx
      have hP := (hL.2.2 w').1 hw' z hz
      rw [form_split hS]
      refine ⟨nA h ?_ hP.1, nA h ?_ hP.2⟩
      · rw [norm_mul, hS.one, one_mul]
        exact nK h (nM hs1 ht1) (nM (nM hab.2.1 hs2) ht1) (nM (nM hab.1 hs2) ht2)
      · rw [norm_mul, hS.one, one_mul, sub_eq_add_neg]
        exact nA h (nM hs1 ht2) (by rw [norm_neg]; exact nM hs2 ht1)
    · intro H
      have H1 := H 1 (one_mem_extendedQuadraticLattice h L')
      rw [P1] at H1
      rw [mem_extendedQuadraticLattice h]
      refine ⟨_, _, coef_int hS H1.1, coef_int hS H1.2, w, ?_, hw⟩
      rw [hL.2.2]
      intro z hz
      have := H (evB ev z) (baseChangeEmbedding_mem_extendedQuadraticLattice h hz)
      rw [hw] at this
      exact (e_form hS _ _ z w).1 this

theorem unitaryLatticeCount_split (hS : Spl lam lam' X c X' c2 ev d) (h : LF F q ϖ) (hab : IsUnramifiedQuadratic F a b)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) :
    UnitaryLatticeCount (a := a) (b := b) lam X c = UnitaryLatticeCount (a := a) (b := b) lam' X' c2 := by
  rw [unitaryLatticeCount_eq, unitaryLatticeCount_eq]
  exact Nat.card_congr
    { toFun := fun L => ⟨L.1.comap (evB ev), e_memU hS h L.2⟩
      invFun := fun L' => ⟨gB ev L'.1, gB_mem_SU hS h hab (d_int hS H0) L'.2⟩
      left_inv := fun L => Subtype.ext (gB_comap_eq_self hS h L.2)
      right_inv := fun L' => Subtype.ext (comap_extendedQuadraticLattice hS h L'.1) }

end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F} {c : A}

def ell (lam : A →ₗ[F] F) (c : A) : A →ₗ[F] F := lam ∘ₗ LinearMap.mulLeft F c

def WW (lam : A →ₗ[F] F) (c : A) : Submodule F A := LinearMap.ker (ell lam c)

theorem mem_twistedFunctionalKernel {y : A} : y ∈ WW lam c ↔ lam (c * y) = 0 := Iff.rfl

def pr0 (lam : A →ₗ[F] F) (c : A) : A →ₗ[F] A := LinearMap.id - (ell lam c).smulRight ((lam c)⁻¹ • (1 : A))

theorem kernelProjection_apply (y : A) : pr0 lam c y = y - (lam (c * y) / lam c) • (1 : A) := by
  simp only [pr0, ell, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, smul_smul,
    div_eq_mul_inv, LinearMap.comp_apply, LinearMap.mulLeft_apply]

theorem kernelProjection_mem_twistedFunctionalKernel (hc : lam c ≠ 0) (y : A) : pr0 lam c y ∈ WW lam c := by
  rw [mem_twistedFunctionalKernel, kernelProjection_apply, mul_sub, map_sub, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
    div_mul_cancel₀ _ hc, sub_self]

def pr (hc : lam c ≠ 0) : A →ₗ[F] WW lam c := (pr0 lam c).codRestrict _ (kernelProjection_mem_twistedFunctionalKernel hc)

theorem coe_kernelProjection (hc : lam c ≠ 0) (y : A) : (pr hc y : A) = y - (lam (c * y) / lam c) • (1 : A) := kernelProjection_apply y

theorem pr_coe_eq_self (hc : lam c ≠ 0) (w : WW lam c) : pr hc (w : A) = w := by
  ext; rw [coe_kernelProjection, mem_twistedFunctionalKernel.1 w.2, zero_div, zero_smul, sub_zero]

def ProjectedMultiplication (hc : lam c ≠ 0) (X : A) : Module.End F (WW lam c) := pr hc ∘ₗ LinearMap.mulLeft F X ∘ₗ (WW lam c).subtype

theorem coe_Xp_eq_mul_sub_smul (hc : lam c ≠ 0) (X : A) (w : WW lam c) :
    (ProjectedMultiplication hc X w : A) = X * w - (lam (c * (X * w)) / lam c) • (1 : A) := coe_kernelProjection hc _

theorem pr_mul_eq_Xp_add_smul (hc : lam c ≠ 0) (X y : A) : pr hc (X * y) = ProjectedMultiplication hc X (pr hc y) + (lam (c * y) / lam c) • pr hc X := by
  ext
  simp only [Submodule.coe_add, Submodule.coe_smul, coe_kernelProjection, coe_Xp_eq_mul_sub_smul, mul_sub, map_sub, mul_smul_comm, mul_one,
    map_smul, smul_eq_mul]
  have hl : (lam c)⁻¹ * lam c = 1 := inv_mul_cancel₀ hc
  simp only [div_eq_mul_inv]
  module

abbrev ProjectedMinpolyAdjoinRoot (hc : lam c ≠ 0) (X : A) := AdjoinRoot (minpoly F (ProjectedMultiplication hc X))


variable [FiniteDimensional F A]

theorem hmon (hc : lam c ≠ 0) (X : A) : (minpoly F (ProjectedMultiplication hc X)).Monic := minpoly.monic (IsIntegral.of_finite F (ProjectedMultiplication hc X))

theorem aeval_mod {S : Type} [Ring S] [Algebra F S] (x : S) (p : F[X]) :
    aeval x (p %ₘ minpoly F x) = aeval x p :=
  Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval F x)

def lift (hc : lam c ≠ 0) (X : A) : ProjectedMinpolyAdjoinRoot hc X →ₗ[F] Module.End F (WW lam c) :=
  (aeval (R := F) (ProjectedMultiplication hc X)).toLinearMap ∘ₗ AdjoinRoot.modByMonicHom (hmon hc X)

theorem lift_mk (hc : lam c ≠ 0) (X : A) (p : F[X]) : lift hc X (AdjoinRoot.mk _ p) = aeval (ProjectedMultiplication hc X) p := by
  show aeval (ProjectedMultiplication hc X) (AdjoinRoot.modByMonicHom (hmon hc X) (AdjoinRoot.mk _ p)) = _
  rw [AdjoinRoot.modByMonicHom_mk]
  exact aeval_mod (ProjectedMultiplication hc X) p

theorem lift_mul (hc : lam c ≠ 0) (X : A) (φ ψ : ProjectedMinpolyAdjoinRoot hc X) : lift hc X (φ * ψ) = lift hc X φ * lift hc X ψ := by
  induction φ using AdjoinRoot.induction_on with | ih p => ?_
  induction ψ using AdjoinRoot.induction_on with | ih r => ?_
  rw [← map_mul, lift_mk, lift_mk, lift_mk, map_mul]

theorem lift_one (hc : lam c ≠ 0) (X : A) : lift hc X 1 = 1 := by
  rw [← map_one (AdjoinRoot.mk (minpoly F (ProjectedMultiplication hc X))), lift_mk, map_one]

theorem lift_root (hc : lam c ≠ 0) (X : A) : lift hc X (AdjoinRoot.root _) = ProjectedMultiplication hc X := by
  rw [← AdjoinRoot.mk_X, lift_mk, aeval_X]

theorem lift_comm (hc : lam c ≠ 0) (X : A) (φ ψ : ProjectedMinpolyAdjoinRoot hc X) : lift hc X φ * lift hc X ψ = lift hc X ψ * lift hc X φ := by
  rw [← lift_mul, mul_comm, lift_mul]

def evP (hc : lam c ≠ 0) (X : A) : ProjectedMinpolyAdjoinRoot hc X →ₗ[F] A :=
  (WW lam c).subtype ∘ₗ (LinearMap.applyₗ (pr hc X)) ∘ₗ lift hc X

theorem adjoinRootEval_apply (hc : lam c ≠ 0) (X : A) (φ : ProjectedMinpolyAdjoinRoot hc X) : evP hc X φ = ((lift hc X φ) (pr hc X) : A) := rfl


theorem kernelProjection_one (hc : lam c ≠ 0) : pr hc (1 : A) = 0 := by
  ext; rw [coe_kernelProjection, mul_one, div_self hc, one_smul, sub_self]; rfl

theorem lift_pow (hc : lam c ≠ 0) (X : A) (j : ℕ) : lift hc X (AdjoinRoot.root _ ^ j) = ProjectedMultiplication hc X ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, lift_one]
  | succ j ih => rw [pow_succ, lift_mul, ih, lift_root, pow_succ]

def Cy (hc : lam c ≠ 0) (X : A) : Submodule F (WW lam c) := Submodule.span F (Set.range fun j : ℕ => (ProjectedMultiplication hc X ^ j) (pr hc X))

theorem Xp_mem_Cy (hc : lam c ≠ 0) (X : A) {w : WW lam c} (hw : w ∈ Cy hc X) : ProjectedMultiplication hc X w ∈ Cy hc X := by
  have : Cy hc X ≤ (Cy hc X).comap (ProjectedMultiplication hc X) := by
    unfold Cy; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    show ((ProjectedMultiplication hc X) * (ProjectedMultiplication hc X ^ j)) (pr hc X) ∈ Submodule.span F (Set.range fun j : ℕ => (ProjectedMultiplication hc X ^ j) (pr hc X))
    rw [← pow_succ']; exact Submodule.subset_span ⟨j + 1, rfl⟩
  exact this hw

theorem pr_pow_mem_Cy (hc : lam c ≠ 0) (X : A) (j : ℕ) : pr hc (X ^ j) ∈ Cy hc X := by
  induction j with
  | zero => rw [pow_zero, kernelProjection_one]; exact Submodule.zero_mem _
  | succ j ih =>
    rw [pow_succ', pr_mul_eq_Xp_add_smul]
    refine Submodule.add_mem _ (Xp_mem_Cy hc X ih) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ?_⟩))
    show (ProjectedMultiplication hc X ^ 0) (pr hc X) = _
    rw [pow_zero]; rfl

theorem Cy_eq_top_of_adjoin_eq_top (hc : lam c ≠ 0) (X : A) (hX : Algebra.adjoin F {X} = ⊤) : Cy hc X = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  have hy : (w : A) ∈ Algebra.adjoin F {X} := hX ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p, hp⟩ := hy
  rw [← pr_coe_eq_self hc w, ← hp]
  change pr hc (aeval X p) ∈ Cy hc X
  rw [aeval_eq_sum_range, map_sum]
  exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (pr_pow_mem_Cy hc X i)

theorem lift_eq_zero (hc : lam c ≠ 0) (X : A) (hX : Algebra.adjoin F {X} = ⊤) {φ : ProjectedMinpolyAdjoinRoot hc X}
    (h0 : lift hc X φ (pr hc X) = 0) : lift hc X φ = 0 := by
  have hle : Cy hc X ≤ LinearMap.ker (lift hc X φ) := by
    unfold Cy; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    show lift hc X φ ((ProjectedMultiplication hc X ^ j) (pr hc X)) = 0
    rw [← lift_pow hc X j]
    show (lift hc X φ * lift hc X (AdjoinRoot.root _ ^ j)) (pr hc X) = 0
    rw [lift_comm]
    show lift hc X (AdjoinRoot.root _ ^ j) (lift hc X φ (pr hc X)) = 0
    rw [h0, map_zero]
  ext w
  have : w ∈ Cy hc X := by rw [Cy_eq_top_of_adjoin_eq_top hc X hX]; trivial
  simpa using hle this

theorem adjoinRootEval_injective (hc : lam c ≠ 0) (X : A) (hX : Algebra.adjoin F {X} = ⊤) : Function.Injective (evP hc X) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  have h0 : lift hc X φ (pr hc X) = 0 := by
    rw [adjoinRootEval_apply] at hφ; exact Subtype.ext hφ
  have h1 := lift_eq_zero hc X hX h0
  induction φ using AdjoinRoot.induction_on with | ih p => ?_
  rw [lift_mk] at h1
  exact AdjoinRoot.mk_eq_zero.2 (minpoly.dvd F _ h1)

theorem exists_adjoinRootEval_eq (hc : lam c ≠ 0) (X : A) (hX : Algebra.adjoin F {X} = ⊤) (w : WW lam c) :
    ∃ φ, evP hc X φ = w := by
  have hle : Cy hc X ≤ LinearMap.range ((LinearMap.applyₗ (pr hc X)) ∘ₗ lift hc X) := by
    unfold Cy; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    refine ⟨AdjoinRoot.root _ ^ j, ?_⟩
    show (lift hc X (AdjoinRoot.root _ ^ j)) (pr hc X) = _
    rw [lift_pow]
  obtain ⟨φ, hφ⟩ := hle (by rw [Cy_eq_top_of_adjoin_eq_top hc X hX]; trivial : w ∈ Cy hc X)
  exact ⟨φ, by rw [adjoinRootEval_apply]; exact congrArg Subtype.val hφ⟩

theorem adjoinRootEval_mem_twistedFunctionalKernel (hc : lam c ≠ 0) (X : A) (φ : ProjectedMinpolyAdjoinRoot hc X) : evP hc X φ ∈ WW lam c := (lift hc X φ (pr hc X)).2

end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F} {c : A}

theorem sa1 (hc : lam c ≠ 0) (X : A) (u v : WW lam c) :
    lam (c * ((ProjectedMultiplication hc X u : A) * v)) = lam (c * ((u : A) * (ProjectedMultiplication hc X v : A))) := by
  rw [coe_Xp_eq_mul_sub_smul, coe_Xp_eq_mul_sub_smul]
  have hu := mem_twistedFunctionalKernel.1 u.2
  have hv := mem_twistedFunctionalKernel.1 v.2
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub, map_smul, hu, hv,
    smul_zero, sub_zero]
  congr 1; ring

theorem saPow (hc : lam c ≠ 0) (X : A) (j : ℕ) (u v : WW lam c) :
    lam (c * (((ProjectedMultiplication hc X ^ j) u : A) * v)) = lam (c * ((u : A) * ((ProjectedMultiplication hc X ^ j) v : A))) := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih =>
    conv_lhs => rw [pow_succ]
    conv_rhs => rw [pow_succ']
    show lam (c * (((ProjectedMultiplication hc X ^ j) (ProjectedMultiplication hc X u) : A) * v)) = lam (c * ((u : A) * (ProjectedMultiplication hc X ((ProjectedMultiplication hc X ^ j) v) : A)))
    rw [ih, sa1]

variable [FiniteDimensional F A]

theorem saLift (hc : lam c ≠ 0) (X : A) (φ : ProjectedMinpolyAdjoinRoot hc X) (u v : WW lam c) :
    lam (c * ((lift hc X φ u : A) * v)) = lam (c * ((u : A) * (lift hc X φ v : A))) := by
  induction φ using AdjoinRoot.induction_on with | ih p => ?_
  rw [lift_mk, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, saPow hc X]

theorem adjoinRootEval_one (hc : lam c ≠ 0) (X : A) : evP hc X 1 = (pr hc X : A) := by
  rw [adjoinRootEval_apply, lift_one]; rfl

theorem adjoinRootEval_root_mul (hc : lam c ≠ 0) (X : A) (φ : ProjectedMinpolyAdjoinRoot hc X) :
    evP hc X (AdjoinRoot.root _ * φ) = (ProjectedMultiplication hc X (lift hc X φ (pr hc X)) : A) := by
  rw [adjoinRootEval_apply, lift_mul, lift_root]; rfl

theorem functional_mul_eq_proj (hc : lam c ≠ 0) (X : A) (w : WW lam c) : lam (c * (X * w)) = lam (c * ((pr hc X : A) * w)) := by
  rw [coe_kernelProjection, sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, map_sub, map_smul, mem_twistedFunctionalKernel.1 w.2,
    smul_zero, sub_zero]

theorem functional_adjoinRootEval_mul (hc : lam c ≠ 0) (X : A) (φ ψ : ProjectedMinpolyAdjoinRoot hc X) :
    lam (c * (evP hc X φ * evP hc X ψ)) = lam (c * (X * evP hc X (φ * ψ))) := by
  rw [adjoinRootEval_apply, adjoinRootEval_apply, adjoinRootEval_apply, saLift, lift_mul, functional_mul_eq_proj hc X]; rfl

theorem spl (hc : lam c ≠ 0) (X : A) (hX : Algebra.adjoin F {X} = ⊤) (hl : ‖lam c‖ = 1)
    (lam' : ProjectedMinpolyAdjoinRoot hc X →ₗ[F] F) (c2 : ProjectedMinpolyAdjoinRoot hc X) (hμ : ∀ φ, lam' (c2 * φ) = lam (c * (X * evP hc X φ))) :
    Spl lam lam' X c (AdjoinRoot.root _) c2 (evP hc X) (lam (c * X) / lam c) where
  inj := adjoinRootEval_injective hc X hX
  span y := by
    obtain ⟨φ, hφ⟩ := exists_adjoinRootEval_eq hc X hX (pr hc y)
    exact ⟨lam (c * y) / lam c, φ, by rw [hφ, coe_kernelProjection]; abel⟩
  ker φ := adjoinRootEval_mem_twistedFunctionalKernel hc X φ
  one := hl
  X1 := by rw [adjoinRootEval_one, coe_kernelProjection]; abel
  MulEv φ := by rw [hμ, adjoinRootEval_root_mul, coe_Xp_eq_mul_sub_smul, adjoinRootEval_apply]; abel
  form φ ψ := by rw [hμ, functional_adjoinRootEval_mul]

end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F} {c : A}
  {q : ℕ} {ϖ : F}

theorem RX_le_algebra_adjoin (X : A) : MonogenicOrder (F := F) X ≤ Subalgebra.toSubmodule (Algebra.adjoin (oF F) {X}) := by
  unfold MonogenicOrder; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
  exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ X) j

theorem RX_fg_of_isIntegral (h : LF F q ϖ) (X : A) (hi : IsIntegral (oF F) X) : (MonogenicOrder (F := F) X).FG := by
  have := h.ultra
  exact UnitaryTraceFormula.Fl.LatticeVolumeRatio.fg_of_le h hi.fg_adjoin_singleton (RX_le_algebra_adjoin X)

def MM (hc : lam c ≠ 0) (X : A) : Submodule (oF F) (WW lam c) := (MonogenicOrder (F := F) X).map ((pr hc).restrictScalars (oF F))

theorem kernelProjection_generator_mem (hc : lam c ≠ 0) (X : A) : pr hc X ∈ MM hc X := Submodule.mem_map_of_mem (self_mem_monogenicOrder X)

theorem MM_stable_of_forall_mem_RX (hc : lam c ≠ 0) (h : LF F q ϖ) (X : A) (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1)
    (hl : ‖lam c‖ = 1) {m : WW lam c} (hm : m ∈ MM hc X) : ProjectedMultiplication hc X m ∈ MM hc X := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hm
  show ProjectedMultiplication hc X (pr hc y) ∈ MM hc X
  have e : ProjectedMultiplication hc X (pr hc y) = pr hc (X * y) - (lam (c * y) / lam c) • pr hc X := by rw [pr_mul_eq_Xp_add_smul]; abel
  rw [e]
  refine Submodule.sub_mem _ (Submodule.mem_map_of_mem (mul_mem_monogenicOrder₂ hy)) (UnitaryTraceFormula.IntegralClosureIndex.smul_mem_lattice_of_norm_le_one h (kernelProjection_generator_mem hc X) ?_)
  rw [norm_div, hl, div_one]; exact H0 y hy

theorem pow_mem_projectedModule (hc : lam c ≠ 0) (h : LF F q ϖ) (X : A) (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1)
    (hl : ‖lam c‖ = 1) (j : ℕ) : (ProjectedMultiplication hc X ^ j) (pr hc X) ∈ MM hc X := by
  induction j with
  | zero => exact kernelProjection_generator_mem hc X
  | succ j ih =>
    rw [pow_succ']
    exact MM_stable_of_forall_mem_RX hc h X H0 hl ih


variable [FiniteDimensional F A]

theorem aeval_restrict (hc : lam c ≠ 0) (X : A) {M : Submodule (oF F) (WW lam c)} (hM : ∀ m ∈ M, ProjectedMultiplication hc X m ∈ M)
    (p : (oF F)[X]) (m : M) :
    (aeval (ProjectedMultiplication hc X) (p.map (algebraMap (oF F) F))) (m : WW lam c) =
      ((aeval (((ProjectedMultiplication hc X).restrictScalars (oF F)).restrict (p := M) (q := M) hM) p) m : WW lam c) := by
  induction p using Polynomial.induction_on generalizing m with
  | C a =>
    simp only [Polynomial.map_C, aeval_C]
    rfl
  | add p r hp hr => simp only [Polynomial.map_add, map_add, LinearMap.add_apply, Submodule.coe_add, hp, hr]
  | monomial n a ih =>
    have e1 : (C a * Polynomial.X ^ (n + 1) : (oF F)[X]) = (C a * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [e1, Polynomial.map_mul, map_mul, map_mul, Polynomial.map_X, aeval_X, aeval_X]
    show (aeval (ProjectedMultiplication hc X) ((C a * Polynomial.X ^ n).map (algebraMap (oF F) F))) (ProjectedMultiplication hc X m) = _
    exact ih ⟨_, hM _ m.2⟩

theorem root_integral (hc : lam c ≠ 0) (h : LF F q ϖ) (X : A) (hX : Algebra.adjoin F {X} = ⊤)
    (hi : IsIntegral (oF F) X) (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) (hl : ‖lam c‖ = 1) :
    IsIntegral (oF F) (AdjoinRoot.root (minpoly F (ProjectedMultiplication hc X))) := by
  have hst := fun m (hm : m ∈ MM hc X) => MM_stable_of_forall_mem_RX hc h X H0 hl hm
  have : Module.Finite (oF F) (MM hc X) := Module.Finite.iff_fg.2 ((RX_fg_of_isIntegral h X hi).map _)
  let f : Module.End (oF F) (MM hc X) := ((ProjectedMultiplication hc X).restrictScalars (oF F)).restrict (p := MM hc X) (q := MM hc X) hst
  obtain ⟨p, hpm, hp0⟩ := LinearMap.exists_monic_and_aeval_eq_zero (M := MM hc X) (oF F) f
  have Pz : aeval (ProjectedMultiplication hc X) (p.map (algebraMap (oF F) F)) = 0 := by
    have hle : Cy hc X ≤ LinearMap.ker (aeval (ProjectedMultiplication hc X) (p.map (algebraMap (oF F) F))) := by
      unfold Cy; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      show (aeval (ProjectedMultiplication hc X) (p.map (algebraMap (oF F) F))) ((ProjectedMultiplication hc X ^ j) (pr hc X)) = 0
      have := aeval_restrict hc X hst p ⟨_, pow_mem_projectedModule hc h X H0 hl j⟩
      rw [this, hp0]; rfl
    ext w
    have : w ∈ Cy hc X := by rw [Cy_eq_top_of_adjoin_eq_top hc X hX]; trivial
    simpa using hle this
  refine ⟨p, hpm, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  exact minpoly.dvd F _ Pz


theorem exists_ann (hc : lam c ≠ 0) (h : LF F q ϖ) (X : A) (hX : Algebra.adjoin F {X} = ⊤)
    (hi : IsIntegral (oF F) X) (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam (c * y)‖ ≤ 1) (hl : ‖lam c‖ = 1) :
    ∃ p : (oF F)[X], p.Monic ∧ aeval (ProjectedMultiplication hc X) (p.map (algebraMap (oF F) F)) = 0 := by
  have hst := fun m (hm : m ∈ MM hc X) => MM_stable_of_forall_mem_RX hc h X H0 hl hm
  have : Module.Finite (oF F) (MM hc X) := Module.Finite.iff_fg.2 ((RX_fg_of_isIntegral h X hi).map _)
  let f : Module.End (oF F) (MM hc X) := ((ProjectedMultiplication hc X).restrictScalars (oF F)).restrict (p := MM hc X) (q := MM hc X) hst
  obtain ⟨p, hpm, hp0⟩ := LinearMap.exists_monic_and_aeval_eq_zero (M := MM hc X) (oF F) f
  refine ⟨p, hpm, ?_⟩
  have hle : Cy hc X ≤ LinearMap.ker (aeval (ProjectedMultiplication hc X) (p.map (algebraMap (oF F) F))) := by
    unfold Cy; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    show (aeval (ProjectedMultiplication hc X) (p.map (algebraMap (oF F) F))) ((ProjectedMultiplication hc X ^ j) (pr hc X)) = 0
    have := aeval_restrict hc X hst p ⟨_, pow_mem_projectedModule hc h X H0 hl j⟩
    rw [this, hp0]; rfl
  ext w
  have : w ∈ Cy hc X := by rw [Cy_eq_top_of_adjoin_eq_top hc X hX]; trivial
  simpa using hle this

end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F} {c : A}

theorem finrank_twistedFunctionalKernel_add_one [FiniteDimensional F A] (hc : lam c ≠ 0) : Module.finrank F (WW lam c) + 1 = Module.finrank F A := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (ell lam c)
  have hr : LinearMap.range (ell lam c) = ⊤ := by
    refine eq_top_iff.2 fun t _ => ⟨(t / lam c) • (1 : A), ?_⟩
    show lam (c * ((t / lam c) • (1 : A))) = t
    rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc]
  rw [hr, finrank_top, Module.finrank_self] at h1
  unfold WW; omega

theorem exists_c2 {B : Type} [CommRing B] [Algebra F B] [FiniteDimensional F B] (lam' : B →ₗ[F] F)
    (hnd : ∀ z : B, (∀ y, lam' (z * y) = 0) → z = 0) (μ : B →ₗ[F] F) : ∃ c2 : B, ∀ φ, lam' (c2 * φ) = μ φ := by
  let D : B →ₗ[F] Module.Dual F B := (LinearMap.mul F B).compr₂ lam'
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz; exact hnd z (fun y => LinearMap.congr_fun hz y)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := F) (V := B)).symm).1 hinj
  obtain ⟨c2, hc2⟩ := hsurj μ
  exact ⟨c2, fun φ => LinearMap.congr_fun hc2 φ⟩

theorem isUnit_of_inj {B : Type} [CommRing B] [Algebra F B] [FiniteDimensional F B] (z : B)
    (hz : ∀ φ, z * φ = 0 → φ = 0) : IsUnit z := by
  have hinj : Function.Injective (LinearMap.mulLeft F z) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; exact hz
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
  exact ⟨⟨z, u, hu, by rw [mul_comm]; exact hu⟩, rfl⟩

variable [FiniteDimensional F A]

def evE (hc : lam c ≠ 0) (X : A) (hX : Algebra.adjoin F {X} = ⊤) : ProjectedMinpolyAdjoinRoot hc X ≃ₗ[F] WW lam c :=
  LinearEquiv.ofBijective ((evP hc X).codRestrict (WW lam c) (adjoinRootEval_mem_twistedFunctionalKernel hc X))
    ⟨fun φ ψ e => adjoinRootEval_injective hc X hX (congrArg Subtype.val e),
     fun w => by obtain ⟨φ, hφ⟩ := exists_adjoinRootEval_eq hc X hX w; exact ⟨φ, Subtype.ext hφ⟩⟩

theorem linearLatticeCount_zero_of_exists {q : ℕ} {X : A} (hy : ∃ y ∈ MonogenicOrder (F := F) X, 1 < ‖lam (c * y)‖) : LinearLatticeCount q lam X c = 0 := by
  obtain ⟨y, hyR, hlt⟩ := hy
  unfold LinearLatticeCount
  have : {Λ : Submodule (oF F) A | MonogenicOrder X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam (c * y)‖ ≤ 1} = ∅ := by
    ext Λ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hR _ hb
    exact absurd (hb y (hR hyR)) (not_le.2 hlt)
  rw [this, finsum_mem_empty]

theorem inl_mem {a b : F} {X : A} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (h1 : (1 : QuadraticBaseChange₂ a b A) ∈ L)
    (hX : ∀ z ∈ L, (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * z ∈ L) {y : A} (hy : y ∈ MonogenicOrder (F := F) X) : (⟨y, 0⟩ : QuadraticBaseChange₂ a b A) ∈ L := by
  let inl : A →ₗ[oF F] QuadraticBaseChange₂ a b A :=
    { toFun := fun y => ⟨y, 0⟩, map_add' := fun x y => by ext <;> simp, map_smul' := fun r x => by ext <;> simp }
  have : MonogenicOrder (F := F) X ≤ L.comap inl := by
    unfold MonogenicOrder; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    show (⟨X ^ j, 0⟩ : QuadraticBaseChange₂ a b A) ∈ L
    induction j with
    | zero => rw [pow_zero]; exact h1
    | succ j ih =>
      have e : (⟨X ^ (j + 1), 0⟩ : QuadraticBaseChange₂ a b A) = (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * ⟨X ^ j, 0⟩ := by
        rw [quadratic_scalar_mul_eq]; ext <;> simp [pow_succ']
      rw [e]; exact hX _ ih
  exact this hy

theorem unitaryLatticeCount_zero_of_exists {a b : F} {X : A} (hy : ∃ y ∈ MonogenicOrder (F := F) X, 1 < ‖lam (c * y)‖) :
    UnitaryLatticeCount (a := a) (b := b) lam X c = 0 := by
  obtain ⟨y, hyR, hlt⟩ := hy
  unfold UnitaryLatticeCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨L, hst, h1, hd⟩ => ?_⟩
  have hm := inl_mem (a := a) (b := b) h1 (fun z hz => (hst z hz).1) hyR
  have := ((hd _).1 hm) 1 h1
  rw [P1] at this
  exact absurd this.1 (not_le.2 hlt)

end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
