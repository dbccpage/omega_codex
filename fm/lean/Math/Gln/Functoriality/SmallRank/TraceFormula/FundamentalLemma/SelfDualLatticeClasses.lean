import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.SelfDualLattices
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FractionalIdeals
import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.KappaLatticeIdentity
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}

def SDh (a b : F) (lam : A →ₗ[F] F) (X c : A) : Set (Submodule (oF F) (QuadraticBaseChange₂ a b A)) :=
  {L | Lat (F := F) L ∧ IsStableQuadraticLattice a b X L ∧ SDc lam c L}

def TorusTimesIntegralUnits (F : Type) [NormedField F] (a b : F) (A : Type) [CommRing A] [Algebra F A] : Subgroup (QuadraticBaseChange₂ a b A)ˣ :=
  TT a b A ⊔ OAu (F := F) (QuadraticBaseChange₂ a b A)

theorem mul_dbl {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hS : IsStableQuadraticLattice a b X L) {z y : QuadraticBaseChange₂ a b A} (hz : z ∈ dbl a b (MonogenicOrder (F := F) X)) (hy : y ∈ L) :
    z * y ∈ L := by
  have e : z * y = (⟨z.re, 0⟩ : QuadraticBaseChange₂ a b A) * y + (⟨z.im, 0⟩ : QuadraticBaseChange₂ a b A) * ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y) := by
    ext <;> simp <;> ring
  rw [e]
  exact L.add_mem (order_mul_mem_of_stable hS hz.1 hy) (order_mul_mem_of_stable hS hz.2 (hS _ hy).2)

theorem su_pu_eq_self (h : LF F q ϖ) (k : ℕ) : su (pu h (QuadraticBaseChange₂ a b A) k) = pu h (QuadraticBaseChange₂ a b A) k := by
  apply Units.ext
  rw [val_starUnit]
  have e : ((pu h (QuadraticBaseChange₂ a b A) k : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = algebraMap F (QuadraticBaseChange₂ a b A) (ϖ ^ k) := rfl
  rw [e, Algebra.algebraMap_eq_smul_one (A := QuadraticBaseChange₂ a b A) (ϖ ^ k)]
  ext
  · simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

section
variable [FiniteDimensional F A] [IsReduced A]

theorem bound (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0)
    (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (c : Aˣ) :
    ∃ (d : (QuadraticBaseChange₂ a b A)ˣ) (k : ℕ), ∀ L ∈ SDh a b lam X (c : A), ∀ u : (QuadraticBaseChange₂ a b A)ˣ, IntegralClosureLattice F (QuadraticBaseChange₂ a b A) * L = sc u (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) →
      (((u * su u * d⁻¹)⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) ∧
      ϖ ^ (2 * k) • ((u * su u * d⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) := by
  haveI := hF.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hF
  have g := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hF hq hnd c
  have hD := lat_dbl (a := a) (b := b) hF hR
  obtain ⟨k, hk⟩ := bdd hF hD hO.1
  have hD₀ := LatticeVolumeRatio.lat_perp hF g hO
  have h1O : (1 : QuadraticBaseChange₂ a b A) ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) := (integralClosure (oF F) (QuadraticBaseChange₂ a b A)).one_mem
  have hOD : IntegralClosureLattice F (QuadraticBaseChange₂ a b A) * perp (bU lam (c : A)) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) = perp (bU lam (c : A)) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
    apply le_antisymm
    · refine Submodule.mul_le.2 fun s hs y hy => ?_
      rw [LatticeVolumeRatio.mem_perp g] at hy ⊢
      intro x hx
      have e : bU lam (c : A) x (s * y) = bU lam (c : A) (star s * x) y := by
        rw [bilinForm_mul_left_eq_star_mul_right, star_star]
      rw [e]
      exact hy _ ((integralClosure (oF F) (QuadraticBaseChange₂ a b A)).mul_mem (star_int hs) hx)
    · intro y hy
      simpa using Submodule.mul_mem_mul h1O hy
  obtain ⟨d, hd⟩ := fractionalIdeal_principal₂ hF hD₀
  rw [hOD] at hd
  refine ⟨d, k, ?_⟩
  rintro L ⟨hL, hS, hSD⟩ u hu
  have hP : perp (bU lam (c : A)) L = L := perp_sd hF hq hnd c hS hSD
  have hLI : L ≤ sc u (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
    intro m hm
    rw [← hu]
    simpa using Submodule.mul_mem_mul h1O hm
  have hkey : ∀ w ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) * L, ϖ ^ k • w ∈ L := by
    intro w hw
    refine Submodule.mul_induction_on hw (fun s hs m hm => ?_) (fun x y hx hy => ?_)
    · rw [← smul_mul_assoc]; exact mul_dbl hS (hk s hs) hm
    · rw [smul_add]; exact L.add_mem hx hy
  have hIL : sc (pu hF (QuadraticBaseChange₂ a b A) k * u) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) ≤ L := by
    intro y hy
    rw [sc_mul] at hy
    rw [mem_sc, inv_pu_mul_eq_inv_pow_smul, ← hu] at hy
    have := hkey _ hy
    rwa [smul_inv_smul₀ (pow_ne_zero _ hF.ne)] at this
  constructor
  · have h1 := LatticeVolumeRatio.perp_anti g hLI
    rw [hP, perp_scale_eq_scale_starUnit_inv hF hq hnd, hd, ← sc_mul] at h1
    have h2 : (((su u)⁻¹ * d : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ sc ((su u)⁻¹ * d) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
      rw [mem_sc, Units.inv_mul]; exact h1O
    have h3 := hLI (h1 h2)
    rw [mem_sc] at h3
    have e : (((u * su u * d⁻¹)⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = ((u⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * (((su u)⁻¹ * d : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) := by
      rw [← Units.val_mul]; congr 1; simp [mul_comm, mul_left_comm]
    rwa [e]
  · have h1 := LatticeVolumeRatio.perp_anti g hIL
    rw [hP, perp_scale_eq_scale_starUnit_inv hF hq hnd, hd, ← sc_mul] at h1
    have h2 : ((pu hF (QuadraticBaseChange₂ a b A) k * u : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ sc (pu hF (QuadraticBaseChange₂ a b A) k * u) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
      rw [mem_sc, Units.inv_mul]; exact h1O
    have h3 := h1 (hIL h2)
    rw [mem_sc] at h3
    have e : ϖ ^ (2 * k) • ((u * su u * d⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) =
        ((((su (pu hF (QuadraticBaseChange₂ a b A) k * u))⁻¹ * d)⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * ((pu hF (QuadraticBaseChange₂ a b A) k * u : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) := by
      rw [← uniformizerPowerUnit_mul hF, ← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [starUnit_mul, su_pu_eq_self, two_mul]
      have : pu hF (QuadraticBaseChange₂ a b A) (k + k) = pu hF (QuadraticBaseChange₂ a b A) k * pu hF (QuadraticBaseChange₂ a b A) k := by
        ext1; simp [pu, pow_add]
      rw [this]
      simp [mul_comm, mul_left_comm, mul_assoc]
    rw [e]
    exact h3

theorem fin_cl (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0)
    (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (c : Aˣ) :
    ((fun u : (QuadraticBaseChange₂ a b A)ˣ => (u : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A)) ''
      {u | ∃ L ∈ SDh a b lam X (c : A), IntegralClosureLattice F (QuadraticBaseChange₂ a b A) * L = sc u (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))}).Finite := by
  haveI := hF.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  haveI := fin_sq (E := QuadraticBaseChange₂ a b A) hF
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hF
  obtain ⟨d, k, hb⟩ := bound (X := X) (lam := lam) hF hq hnd hR c
  let G : Set (QuadraticBaseChange₂ a b A)ˣ := {g | ((g⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) ∧ ϖ ^ (2 * k) • (g : QuadraticBaseChange₂ a b A) ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A)}
  let mk₀ : (QuadraticBaseChange₂ a b A)ˣ → (QuadraticBaseChange₂ a b A)ˣ ⧸ OAu (F := F) (QuadraticBaseChange₂ a b A) := fun g => (g : (QuadraticBaseChange₂ a b A)ˣ ⧸ OAu (F := F) (QuadraticBaseChange₂ a b A))
  have hG : (mk₀ '' G).Finite := by
    refine fin_factor G mk₀ (fun g => sc g (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)))
      ((fin_between hF hO (lat_sc hF (pu hF (QuadraticBaseChange₂ a b A) (2 * k))⁻¹ hO)).subset ?_) ?_
    · rintro _ ⟨g, ⟨g1, g2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro y hy
        exact (integralClosure (oF F) (QuadraticBaseChange₂ a b A)).mul_mem g1 hy
      · intro y hy
        rw [mem_sc] at hy
        rw [mem_sc, inv_inv, uniformizerPowerUnit_mul]
        have := (integralClosure (oF F) (QuadraticBaseChange₂ a b A)).mul_mem g2 hy
        have e : ϖ ^ (2 * k) • (g : QuadraticBaseChange₂ a b A) * (((g⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * y) = ϖ ^ (2 * k) • y := by
          rw [smul_mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
        rwa [e] at this
    · intro x _ y _ hxy
      refine QuotientGroup.eq.2 ?_
      refine sc_OS_eq_iff_mem_OAu.1 ?_
      rw [sc_mul, ← show sc x (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) = sc y (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) from hxy, sc_inv_sc]
  refine fin_factor _ _ (fun u => ((u : (QuadraticBaseChange₂ a b A)ˣ ⧸ WW F (QuadraticBaseChange₂ a b A)), mk₀ (u * su u)))
    ((Set.finite_univ.prod (hG.image fun x => x * mk₀ d)).subset ?_) ?_
  · rintro _ ⟨u, ⟨L, hL, hu⟩, rfl⟩
    refine ⟨trivial, mk₀ (u * su u * d⁻¹), ⟨_, hb L hL u hu, rfl⟩, ?_⟩
    simp only [mk₀]
    rw [← QuotientGroup.mk_mul]
    simp
  · intro u₁ _ u₂ _ hu
    have e1 : (u₁ : (QuadraticBaseChange₂ a b A)ˣ ⧸ WW F (QuadraticBaseChange₂ a b A)) = u₂ := congrArg Prod.fst hu
    have e2 : mk₀ (u₁ * su u₁) = mk₀ (u₂ * su u₂) := congrArg Prod.snd hu
    obtain ⟨ε, hε, s₂, ⟨s, rfl⟩, ex⟩ := Subgroup.mem_sup.1 (QuotientGroup.eq.1 e1)
    have hn2 := QuotientGroup.eq.1 e2
    have hsq : (powMonoidHom 2 : (QuadraticBaseChange₂ a b A)ˣ →* (QuadraticBaseChange₂ a b A)ˣ) s = s ^ 2 := rfl
    rw [hsq] at ex
    have hsuε : su ε ∈ OAu (F := F) (QuadraticBaseChange₂ a b A) := by
      obtain ⟨i1, i2⟩ := mem_integralUnits.1 hε
      refine mem_integralUnits.2 ⟨star_int i1, ?_⟩
      rw [← starUnit_inv₂]
      exact star_int i2
    let n := s * su s
    have hn : n ^ 2 ∈ OAu (F := F) (QuadraticBaseChange₂ a b A) := by
      have e3 : n ^ 2 = (ε * su ε)⁻¹ * ((u₁ * su u₁)⁻¹ * (u₂ * su u₂)) := by
        have e4 : (u₁ * su u₁)⁻¹ * (u₂ * su u₂) = (u₁⁻¹ * u₂) * su (u₁⁻¹ * u₂) := by
          rw [starUnit_mul, starUnit_inv₂]; simp [mul_comm, mul_left_comm, mul_assoc]
        have e5 : su (s ^ 2) = su s ^ 2 := map_pow _ _ _
        rw [e4, ← ex, starUnit_mul, e5, mul_mul_mul_comm ε (s ^ 2) (su ε) (su s ^ 2), inv_mul_cancel_left]
        simp only [n, mul_pow]
      rw [e3]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ hε hsuε)) hn2
    have hnO : n ∈ OAu (F := F) (QuadraticBaseChange₂ a b A) := by
      obtain ⟨i1, i2⟩ := mem_integralUnits.1 hn
      refine mem_integralUnits.2 ⟨IsIntegral.of_pow (n := 2) (by norm_num) (by simpa using i1), IsIntegral.of_pow (n := 2) (by norm_num) ?_⟩
      have : ((n⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ^ 2 = (((n ^ 2)⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) := by
        rw [← Units.val_pow_eq_pow_val, inv_pow]
      rw [this]; exact i2
    let t := s * (su s)⁻¹
    have ht : t ∈ TT a b A := by
      refine mem_TT.2 ?_
      have : su t * t = 1 := by
        simp only [t, starUnit_mul, starUnit_inv₂, su_su_eq_self]
        simp [mul_comm, mul_left_comm]
      exact congrArg Units.val this
    show (u₁ : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A) = u₂
    refine QuotientGroup.eq.2 ?_
    have e6 : u₁⁻¹ * u₂ = t * (ε * n) := by
      rw [← ex]
      simp only [t, n, sq]
      simp [mul_comm, mul_left_comm, mul_assoc]
    rw [e6]
    exact Subgroup.mul_mem _ ((le_sup_left : TT a b A ≤ TorusTimesIntegralUnits F a b A) ht)
      ((le_sup_right : OAu (F := F) (QuadraticBaseChange₂ a b A) ≤ TorusTimesIntegralUnits F a b A) (Subgroup.mul_mem _ hε hnO))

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
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}

def unitClassRepresentative (κ : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A) : (QuadraticBaseChange₂ a b A)ˣ := Quotient.out (s := QuotientGroup.leftRel _) κ

theorem mk_unitClassRepresentative (κ : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A) : ((unitClassRepresentative κ : (QuadraticBaseChange₂ a b A)ˣ) : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A) = κ := QuotientGroup.out_eq' κ

def L0 (F : Type) [NormedField F] (a b : F) {A : Type} [CommRing A] [Algebra F A] (lam : A →ₗ[F] F) (X c : A) :
    Set (Submodule (oF F) (QuadraticBaseChange₂ a b A)) :=
  {L | L ∈ SDh a b lam X c ∧ ∃ κ : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A, IntegralClosureLattice F (QuadraticBaseChange₂ a b A) * L = sc (unitClassRepresentative κ) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))}

abbrev TorusQuotient (a b : F) (A : Type) [CommRing A] [Algebra F A] := TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A)

def ot (τ : TorusQuotient a b A) : (QuadraticBaseChange₂ a b A)ˣ := ((Quotient.out (s := QuotientGroup.leftRel _) τ : TT a b A) : (QuadraticBaseChange₂ a b A)ˣ)

theorem torusQuotient_out_mem_torus (τ : TorusQuotient a b A) : ot τ ∈ TT a b A := (Quotient.out (s := QuotientGroup.leftRel _) τ : TT a b A).2

section
variable [FiniteDimensional F A] [IsReduced A]

theorem sat_le {E : Type} [CommRing E] [Algebra F E] (L : Submodule (oF F) E) : L ≤ IntegralClosureLattice F E * L := by
  intro m hm
  simpa using Submodule.mul_mem_mul (show (1 : E) ∈ IntegralClosureLattice F E from (integralClosure (oF F) E).one_mem) hm

theorem sc_eq_iff {E : Type} [CommRing E] [Algebra F E] [FiniteDimensional F E] [IsReduced E] {x y : Eˣ} :
    sc x (IntegralClosureLattice F E) = sc y (IntegralClosureLattice F E) ↔ x⁻¹ * y ∈ OAu (F := F) E := by
  rw [← sc_OS_eq_iff_mem_OAu, sc_mul]
  constructor
  · intro e; rw [← e, sc_inv_sc]
  · intro e
    have := congrArg (sc x) e
    rw [sc_sc_inv] at this
    exact this.symm

theorem sd_T {c : A} {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : SDc lam c L) : SDc lam c (sc t L) :=
  selfDual_scale_of_mul_norm t (by rw [norm_TT ht, mul_one]; exact hL)

theorem selfDualHermitian_smul_torus (hF : LF F q ϖ) {c : A} {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : L ∈ SDh a b lam X c) :
    sc t L ∈ SDh a b lam X c :=
  ⟨lat_sc hF t hL.1, St_sc hL.2.1 t, sd_T ht hL.2.2⟩

theorem torus_mem_integralUnits (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) (hu : t ∈ OAu (F := F) (QuadraticBaseChange₂ a b A)) : t ∈ T0 a b A := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  exact Subgroup.subset_closure ⟨mem_TT.1 ht, (mem_integralUnits.1 hu).1⟩

theorem sc_L0 (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {c : A} {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ T0 a b A) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hL : L ∈ L0 F a b lam X c) : sc t L ∈ L0 F a b lam X c := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  obtain ⟨h1, κ, e⟩ := hL
  refine ⟨selfDualHermitian_smul_torus hF (T0_le_TT ht) h1, κ, ?_⟩
  rw [OS_mul_sc_eq_sc_OS_mul, e, ← sc_mul, mul_comm, sc_mul, sc_OS_eq_iff_mem_OAu.2 (T0_int ht)]

theorem fin_L0 (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0)
    (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (c : Aˣ) : (L0 F a b lam X (c : A)).Finite := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hF
  have hD := lat_dbl (a := a) (b := b) hF hR
  obtain ⟨k, hk⟩ := bdd hF hD hO.1
  have hfin := fin_cl (X := X) (lam := lam) hF hq hnd hR c
  have hI : ∀ κ : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A, Lat (F := F) (sc (unitClassRepresentative κ) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) := fun κ => lat_sc hF _ hO
  refine (hfin.biUnion fun κ _ => fin_between hF (lat_sc hF (pu hF (QuadraticBaseChange₂ a b A) k) (hI κ)) (hI κ)).subset ?_
  rintro L ⟨hL, κ, e⟩
  refine Set.mem_biUnion (x := κ) ⟨unitClassRepresentative κ, ⟨L, hL, e⟩, mk_unitClassRepresentative κ⟩ ⟨?_, ?_⟩
  · intro y hy
    rw [mem_sc, inv_pu_mul_eq_inv_pow_smul, ← e] at hy
    have hkey : ∀ w ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) * L, ϖ ^ k • w ∈ L := by
      intro w hw
      refine Submodule.mul_induction_on hw (fun s hs m hm => ?_) (fun x y hx hy => ?_)
      · rw [← smul_mul_assoc]; exact mul_dbl hL.2.1 (hk s hs) hm
      · rw [smul_add]; exact L.add_mem hx hy
    have := hkey _ hy
    rwa [smul_inv_smul₀ (pow_ne_zero _ hF.ne)] at this
  · rw [← e]; exact sat_le L

theorem orb_L0 (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {c : A} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : L ∈ SDh a b lam X c) :
    ∃! τ : TorusQuotient a b A, sc (ot τ) L ∈ L0 F a b lam X c := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  obtain ⟨u, hu⟩ := fractionalIdeal_principal₂ hF hL.1
  let κ : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A := (u : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A)
  have hsat : ∀ t : (QuadraticBaseChange₂ a b A)ˣ, IntegralClosureLattice F (QuadraticBaseChange₂ a b A) * sc t L = sc (t * u) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
    intro t; rw [OS_mul_sc_eq_sc_OS_mul, hu, ← sc_mul]
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup.1 (QuotientGroup.eq.1 (mk_unitClassRepresentative κ))
  have hy' : y⁻¹ ∈ TT a b A := Subgroup.inv_mem _ hy
  let τ₀ : TorusQuotient a b A := ((⟨y⁻¹, hy'⟩ : TT a b A) : TorusQuotient a b A)
  have hs : (ot τ₀)⁻¹ * y⁻¹ ∈ T0 a b A := by
    have h1 : ((Quotient.out (s := QuotientGroup.leftRel _) τ₀ : TT a b A) : TorusQuotient a b A) = τ₀ := QuotientGroup.out_eq' τ₀
    have := QuotientGroup.eq.1 h1
    rw [Subgroup.mem_subgroupOf] at this
    simpa [ot] using this
  have hr₀ : (unitClassRepresentative κ)⁻¹ * (ot τ₀ * u) ∈ OAu (F := F) (QuadraticBaseChange₂ a b A) := by
    have : (unitClassRepresentative κ)⁻¹ * (ot τ₀ * u) = z * ((ot τ₀)⁻¹ * y⁻¹)⁻¹ := by
      have e2 : (unitClassRepresentative κ)⁻¹ * u = y * z := e.symm
      calc _ = ((unitClassRepresentative κ)⁻¹ * u) * ot τ₀ := by simp [mul_comm, mul_left_comm, mul_assoc]
        _ = (y * z) * ot τ₀ := by rw [e2]
        _ = _ := by simp [mul_comm, mul_left_comm, mul_assoc]
    rw [this]
    exact Subgroup.mul_mem _ hz (Subgroup.inv_mem _ (T0_int hs))
  refine ⟨τ₀, ⟨selfDualHermitian_smul_torus hF (torusQuotient_out_mem_torus τ₀) hL, κ, ?_⟩, ?_⟩
  · rw [hsat]
    refine sc_eq_iff.2 ?_
    have := Subgroup.inv_mem _ hr₀
    rwa [mul_inv_rev, inv_inv] at this
  · rintro τ ⟨-, κ', e'⟩
    rw [hsat] at e'
    have h1 := sc_eq_iff.1 e'
    have hκ : κ' = κ := by
      have h0 : ((unitClassRepresentative κ' : (QuadraticBaseChange₂ a b A)ˣ) : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A) = (u : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A) := by
        refine QuotientGroup.eq.2 ?_
        have h2 : (unitClassRepresentative κ')⁻¹ * u = ((ot τ * u)⁻¹ * unitClassRepresentative κ')⁻¹ * (ot τ)⁻¹ := by
          simp [mul_comm, mul_left_comm, mul_assoc]
        rw [h2]
        exact Subgroup.mul_mem _ ((le_sup_right : OAu (F := F) (QuadraticBaseChange₂ a b A) ≤ TorusTimesIntegralUnits F a b A) (Subgroup.inv_mem _ h1))
          ((le_sup_left : TT a b A ≤ TorusTimesIntegralUnits F a b A) (Subgroup.inv_mem _ (torusQuotient_out_mem_torus τ)))
      rw [mk_unitClassRepresentative] at h0
      exact h0
    rw [hκ] at h1
    have h3 : (ot τ)⁻¹ * ot τ₀ ∈ OAu (F := F) (QuadraticBaseChange₂ a b A) := by
      have := Subgroup.mul_mem _ h1 hr₀
      have e3 : (ot τ)⁻¹ * ot τ₀ = (ot τ * u)⁻¹ * (ot τ₀ * u) := by
        simp [mul_comm, mul_left_comm, mul_assoc]
      rw [e3]
      have e4 : (ot τ * u)⁻¹ * unitClassRepresentative κ * ((unitClassRepresentative κ)⁻¹ * (ot τ₀ * u)) = (ot τ * u)⁻¹ * (ot τ₀ * u) := by group
      rwa [e4] at this
    have h4 : (ot τ)⁻¹ * ot τ₀ ∈ T0 a b A :=
      torus_mem_integralUnits hF hq (Subgroup.mul_mem _ (Subgroup.inv_mem _ (torusQuotient_out_mem_torus τ)) (torusQuotient_out_mem_torus τ₀)) h3
    have h5 : ((Quotient.out (s := QuotientGroup.leftRel _) τ : TT a b A) : TorusQuotient a b A) = τ := QuotientGroup.out_eq' τ
    have h6 : ((Quotient.out (s := QuotientGroup.leftRel _) τ₀ : TT a b A) : TorusQuotient a b A) = τ₀ := QuotientGroup.out_eq' τ₀
    rw [← h5, ← h6]
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf]
    simpa [ot] using h4

theorem u_part (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0)
    (hR : Lat (F := F) (MonogenicOrder (F := F) X)) {ψ : AddChar F ℂ} (hψ : HasUnitConductor₂ ϖ ψ) (c : Aˣ) :
    ∃ φ : QuadraticBaseChange₂ a b A → ℂ, IsSchwartzBruhat₄ (F := F) φ ∧ IsCompactTorusInvariant (F := F) φ ∧
      (fun x => (eps (a := a) (b := b) q lam (c : A) : ℂ) * four (bU lam (c : A)) ψ φ x) = φ ∧
      ∀ w : (QuadraticBaseChange₂ a b A)ˣ, UnitaryTorusOrbitalIntegral φ w = (UnitaryLatticeCount (a := a) (b := b) lam X ((c : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) : ℂ) := by
  haveI := hF.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  have g := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hF hq hnd c
  let T : Finset (Submodule (oF F) (QuadraticBaseChange₂ a b A)) := (fin_L0 (X := X) (lam := lam) hF hq hnd hR c).toFinset
  have hT : ∀ L, L ∈ T ↔ L ∈ L0 F a b lam X (c : A) := fun L => Set.Finite.mem_toFinset _
  have hperp : ∀ L ∈ T, perp (bU lam (c : A)) L = L := fun L hL =>
    perp_sd hF hq hnd c ((hT L).1 hL).1.2.1 ((hT L).1 hL).1.2.2
  obtain ⟨hS, hFo⟩ := four_lin (ψ := ψ) hF g hψ T (fun _ => 1) (fun L => L) (fun L hL => ((hT L).1 hL).1.1) hperp
  refine ⟨_, hS, ?_, ?_, ?_⟩
  · intro t ht w
    refine Finset.sum_bij' (fun L _ => sc t⁻¹ L) (fun L _ => sc t L) ?_ ?_ ?_ ?_ ?_
    · intro L hL
      exact (hT _).2 (sc_L0 hF hq (Subgroup.inv_mem _ ht) ((hT _).1 hL))
    · intro L hL
      exact (hT _).2 (sc_L0 hF hq ht ((hT _).1 hL))
    · intro L _; exact sc_sc_inv t L
    · intro L _; exact sc_inv_sc t L
    · intro L _
      have : (t : QuadraticBaseChange₂ a b A) * w ∈ L ↔ w ∈ sc t⁻¹ L := by rw [mem_sc, inv_inv]
      simp only [this]
  · by_cases hne : ∃ L, L ∈ T
    · obtain ⟨L, hL⟩ := hne
      have h1 : eps (a := a) (b := b) q lam (c : A) = 1 :=
        eps_one hF hq hnd c ((hT L).1 hL).1.1 (fun y hy => (((hT L).1 hL).1.2.1 y hy).2) (hperp L hL)
      funext x
      beta_reduce
      rw [h1, Int.cast_one, one_mul, hFo]
    · have hTe : T = ∅ := Finset.eq_empty_of_forall_notMem fun L hL => hne ⟨L, hL⟩
      ext x
      rw [hFo]
      simp [hTe]
  · intro w
    let cw : Aˣ := c * QuadraticUnitNorm a b A w
    have hcw : (cw : A) = (c : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) := rfl
    have hfin := finite_stableSelfDualLatticesWithOne (X := X) (lam := lam) (a := a) (b := b) hF hq hnd cw hR
    let S : Finset (Submodule (oF F) (QuadraticBaseChange₂ a b A)) := hfin.toFinset
    have hSm : ∀ L, L ∈ S ↔ L ∈ StableSelfDualLatticesWithOne a b lam X (cw : A) := fun L => Set.Finite.mem_toFinset _
    have exists_place_above₆ := fib_sum (Q := TorusQuotient a b A) S T (fun τ x => sc (ot τ * w) x) (fun _ _ => (1 : ℂ)) (fun _ => (1 : ℂ))
      (fun τ L => ((ot τ * w : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ L) ?_ ?_ ?_ ?_
    · have hcard : UnitaryLatticeCount (a := a) (b := b) lam X ((c : A) * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) = S.card := by
        rw [← hcw]
        show Nat.card (StableSelfDualLatticesWithOne a b lam X (cw : A)) = _
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
      rw [hcard]
      unfold UnitaryTorusOrbitalIntegral
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at exists_place_above₆
      rw [← exists_place_above₆]
      refine finsum_congr fun τ => ?_
      simp only [one_mul]
      rfl
    · intro x hx
      have hC := (hSm x).1 hx
      have hLx := isLattice_of_stableSelfDualLatticesWithOne hF hq hnd cw hR hC
      have hSD : sc w x ∈ SDh a b lam X (c : A) :=
        ⟨lat_sc hF w hLx, St_sc hC.1 w, selfDual_scale_of_mul_norm w hC.2.2⟩
      obtain ⟨τ, h1, h2⟩ := orb_L0 hF hq hSD
      refine ⟨τ, ?_, ?_⟩
      · show sc (ot τ * w) x ∈ T
        rw [hT, sc_mul]; exact h1
      · intro τ' hτ'
        refine h2 τ' ?_
        show sc (ot τ') (sc w x) ∈ L0 F a b lam X (c : A)
        rw [← sc_mul]
        exact (hT _).1 hτ'
    · intro τ L hL hC
      have hL0 := (hT L).1 hL
      let u := ot τ * w
      refine ⟨sc u⁻¹ L, (hSm _).2 ⟨St_sc hL0.1.2.1 _, ?_, selfDual_scale_of_mul_norm _ ?_⟩, sc_sc_inv _ _⟩
      · rw [mem_sc, inv_inv, mul_one]; exact hC
      · have e : (cw : A) * QuadraticAlgebra.norm ((u⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = (c : A) := by
          have e1 : QuadraticAlgebra.norm ((u : QuadraticBaseChange₂ a b A)) * QuadraticAlgebra.norm ((u⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          have e2 : QuadraticAlgebra.norm ((u : QuadraticBaseChange₂ a b A)) = QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) := by
            simp only [u, Units.val_mul, map_mul, norm_TT (torusQuotient_out_mem_torus τ), one_mul]
          rw [e2] at e1
          rw [hcw, mul_assoc, e1, mul_one]
        rw [e]
        exact hL0.1.2.2
    · intro τ x hx hxT
      refine ⟨?_, rfl⟩
      have h1 := ((hSm x).1 hx).2.1
      show ((ot τ * w : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) ∈ sc (ot τ * w) x
      rw [mem_sc, Units.inv_mul]
      exact h1
    · intro τ x _ y _ hxy
      have := congrArg (sc (ot τ * w)⁻¹) hxy
      simpa only [sc_inv_sc] using this

end

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl

theorem w5 : W5 := by
  unfold W5 ForallJacquetRallisDataWithCharacter
  intro F _ q ϖ a b A _ _ X lam ψ hW _
  obtain ⟨⟨hF, hq, hfd, hadj, hint, hsd⟩, hred, hψ⟩ := hW
  have hR := IntegralClosureIndex.isLattice_monogenicOrder hF hadj hint
  have hnd := IntegralClosureIndex.nondegenerate_of_isSelfDualOrder₂ hF hsd hR
  exact ⟨IntegralClosureIndex.gl_part hF hR hsd hψ, fun c => IntegralClosureIndex.u_part hF hq hnd hR hψ c, IntegralClosureIndex.H_part hF⟩

end UnitaryTraceFormula.Fl
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.NormOneIntegral
open Function
variable {ι : Type} [DecidableEq ι]

def ind (S : Finset ι) : ι → ℤ := fun i => if i ∈ S then 1 else 0

def SupportedExponentPairs (Q : (ι → ℤ) → (ι → ℤ) → Prop) (s S : Finset ι) : Set (ι → ℤ) :=
  {n | (∀ i, i ∉ s → n i = 0) ∧ Q (ind S - n) n}

structure ExponentCountingHypotheses (Q : (ι → ℤ) → (ι → ℤ) → Prop) (s : Finset ι) : Prop where
  up : ∀ α β i, i ∈ s → 0 ≤ α i → ∀ j, 0 ≤ j → (Q α β ↔ Q (update α i j) β)
  dn : ∀ α β i, i ∈ s → 0 ≤ β i → ∀ j, 0 ≤ j → (Q α β ↔ Q α (update β i j))
  fin : ∀ S, S ⊆ s → (SupportedExponentPairs Q s S).Finite
  pos : Q (ind s) 0

def red (Q : (ι → ℤ) → (ι → ℤ) → Prop) (i : ι) : (ι → ℤ) → (ι → ℤ) → Prop :=
  fun α β => Q (update α i 0) (update β i 0)

variable {Q : (ι → ℤ) → (ι → ℤ) → Prop} {s S : Finset ι} {i : ι}

theorem ind_self : ind (insert i S) i = 1 := by simp [ind]
theorem ind_not (h : i ∉ S) : ind S i = 0 := by simp [ind, h]
theorem ind_ne {j : ι} (h : j ≠ i) : ind (insert i S) j = ind S j := by simp [ind, h]

theorem a_pos (g : ExponentCountingHypotheses Q (insert i s)) (hS : i ∉ S) {n : ι → ℤ} (h1 : 1 ≤ n i) :
    Q (ind (insert i S) - n) n ↔ Q (ind S - update n i (n i - 1)) (update n i (n i - 1)) := by
  have e : ind S - update n i (n i - 1) = ind (insert i S) - n := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [ind_self, ind_not hS]
    · simp [update_of_ne hj, ind_ne hj]
  rw [e]
  exact g.dn _ _ i (Finset.mem_insert_self _ _) (by omega) _ (by omega)

theorem a_neg (g : ExponentCountingHypotheses Q (insert i s)) (hS : i ∉ S) {n : ι → ℤ} (h1 : n i ≤ -1) :
    Q (ind (insert i S) - n) n ↔ Q (ind S - n) n := by
  have e : ind S - n = update (ind (insert i S) - n) i (- n i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [ind_not hS]
    · simp [update_of_ne hj, ind_ne hj]
  rw [e]
  refine g.up _ _ i (Finset.mem_insert_self _ _) ?_ _ (by omega)
  simp only [Pi.sub_apply, ind_self]; omega

theorem a_zero (g : ExponentCountingHypotheses Q (insert i s)) (hS : i ∉ S) {n : ι → ℤ} (h1 : n i = 0) :
    Q (ind (insert i S) - n) n ↔ red Q i (ind S - n) n := by
  have e1 : update n i 0 = n := by rw [← h1]; exact update_eq_self i n
  have e2 : update (ind S - n) i 0 = update (ind (insert i S) - n) i 0 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [update_of_ne hj, ind_ne hj]
  unfold red
  rw [e1, e2]
  refine g.up _ _ i (Finset.mem_insert_self _ _) ?_ _ le_rfl
  simp only [Pi.sub_apply, ind_self, h1]; omega

theorem exponentCountingHypotheses_red (g : ExponentCountingHypotheses Q (insert i s)) (hi : i ∉ s) : ExponentCountingHypotheses (red Q i) s := by
  have hne : ∀ l, l ∈ s → l ≠ i := fun l hl e => hi (e ▸ hl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β l hl h0 j hj
    unfold red
    rw [update_comm (hne l hl)]
    exact g.up _ _ l (Finset.mem_insert_of_mem hl) (by rwa [update_of_ne (hne l hl)]) j hj
  · intro α β l hl h0 j hj
    unfold red
    rw [update_comm (hne l hl)]
    exact g.dn _ _ l (Finset.mem_insert_of_mem hl) (by rwa [update_of_ne (hne l hl)]) j hj
  · intro S hS
    have hiS : i ∉ S := fun h => hi (hS h)
    refine (g.fin (insert i S) (Finset.insert_subset_insert _ hS)).subset ?_
    rintro n ⟨h1, h2⟩
    have hn : n i = 0 := h1 i hi
    exact ⟨fun l hl => h1 l fun h => hl (Finset.mem_insert_of_mem h), (a_zero g hiS hn).2 h2⟩
  · have e : update (ind (insert i s)) i 0 = ind s := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [ind_not hi]
      · simp [update_of_ne hj, ind_ne hj]
    have h := (g.up _ _ i (Finset.mem_insert_self _ _) (by simp [ind_self]) 0 le_rfl).1 g.pos
    rw [e] at h
    unfold red
    have e1 : update (ind s) i 0 = ind s := by rw [← ind_not hi]; exact update_eq_self i _
    have e2 : update (0 : ι → ℤ) i 0 = 0 := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [update_of_ne hj]
    rw [e1, e2]; exact h

theorem key (g : ExponentCountingHypotheses Q (insert i s)) (hi : i ∉ s) (hS : S ⊆ s) :
    (SupportedExponentPairs Q (insert i s) (insert i S)).ncard = (SupportedExponentPairs Q (insert i s) S).ncard + (SupportedExponentPairs (red Q i) s S).ncard := by
  have hiS : i ∉ S := fun h => hi (hS h)
  have fin1 := g.fin (insert i S) (Finset.insert_subset_insert _ hS)
  set A1 := SupportedExponentPairs Q (insert i s) (insert i S) with hA1
  set A0 := SupportedExponentPairs Q (insert i s) S with hA0
  set Z := SupportedExponentPairs (red Q i) s S with hZ
  let B : Set (ι → ℤ) := {n | n ∈ A1 ∧ n i ≠ 0}
  let φ : (ι → ℤ) → (ι → ℤ) := fun n => if 1 ≤ n i then update n i (n i - 1) else n
  have hsupp : ∀ (n : ι → ℤ) l, (∀ l, l ∉ insert i s → n l = 0) → ∀ v, l ∉ insert i s → update n i v l = 0 := by
    intro n l h v hl
    have : l ≠ i := fun e => hl (e ▸ Finset.mem_insert_self _ _)
    rw [update_of_ne this]; exact h l hl
  have hZ1 : ∀ n, n ∈ Z ↔ n ∈ A1 ∧ n i = 0 := by
    intro n
    constructor
    · rintro ⟨h1, h2⟩
      have hn := h1 i hi
      exact ⟨⟨fun l hl => h1 l fun h => hl (Finset.mem_insert_of_mem h), (a_zero g hiS hn).2 h2⟩, hn⟩
    · rintro ⟨⟨h1, h2⟩, hn⟩
      refine ⟨fun l hl => ?_, (a_zero g hiS hn).1 h2⟩
      by_cases e : l = i
      · rw [e]; exact hn
      · exact h1 l fun h => (Finset.mem_insert.1 h).elim e hl
  have e1 : A1 = Z ∪ B := by
    ext n
    rw [Set.mem_union, hZ1]
    by_cases hn : n i = 0
    · exact ⟨fun h => Or.inl ⟨h, hn⟩, fun h => h.elim (·.1) (·.1)⟩
    · exact ⟨fun h => Or.inr ⟨h, hn⟩, fun h => h.elim (·.1) (·.1)⟩
  have hd : Disjoint Z B := by
    refine Set.disjoint_left.2 fun n hn hb => hb.2 ((hZ1 n).1 hn).2
  have e2 : φ '' B = A0 := by
    ext n
    constructor
    · rintro ⟨m, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      by_cases hm : 1 ≤ m i
      · simp only [φ, hm, if_true]
        exact ⟨fun l hl => hsupp m l h1 _ hl, (a_pos g hiS hm).1 h2⟩
      · simp only [φ, hm, if_false]
        exact ⟨h1, (a_neg g hiS (by omega)).1 h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hn : 0 ≤ n i
      · have hm : 1 ≤ update n i (n i + 1) i := by simp; omega
        have em : update (update n i (n i + 1)) i (update n i (n i + 1) i - 1) = n := by
          simp
        refine ⟨update n i (n i + 1), ⟨⟨fun l hl => hsupp n l h1 _ hl, ?_⟩, by omega⟩, ?_⟩
        · rw [a_pos g hiS hm, em]; exact h2
        · simp only [φ, hm, if_true, em]
      · refine ⟨n, ⟨⟨h1, (a_neg g hiS (by omega)).2 h2⟩, by omega⟩, ?_⟩
        have : ¬ 1 ≤ n i := by omega
        simp only [φ, this, if_false]
  have hinj : Set.InjOn φ B := by
    rintro m ⟨_, hm⟩ n ⟨_, hn⟩ e
    simp only [φ] at e
    by_cases h1 : 1 ≤ m i <;> by_cases h2 : 1 ≤ n i
    · simp only [h1, h2, if_true] at e
      have e3 := congrFun e i
      simp only [update_self] at e3
      funext j
      by_cases hj : j = i
      · subst hj; omega
      · have := congrFun e j
        simpa [update_of_ne hj] using this
    · simp only [h1, h2, if_true, if_false] at e
      have e3 := congrFun e i
      simp only [update_self] at e3
      omega
    · simp only [h1, h2, if_true, if_false] at e
      have e3 := congrFun e i
      simp only [update_self] at e3
      omega
    · simpa only [h1, h2, if_false] using e
  have hBf : B.Finite := fin1.subset fun n h => h.1
  have hZf : Z.Finite := fin1.subset fun n h => ((hZ1 n).1 h).1
  rw [e1, Set.ncard_union_eq hd hZf hBf, ← e2, hinj.ncard_image, add_comm]

theorem comb (s : Finset ι) : ∀ (Q : (ι → ℤ) → (ι → ℤ) → Prop), ExponentCountingHypotheses Q s →
    ∑ S ∈ s.powerset, (-1 : ℤ) ^ (s.card - S.card) * ((SupportedExponentPairs Q s S).ncard : ℤ) = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro Q g
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self, pow_zero, one_mul]
    have : SupportedExponentPairs Q ∅ ∅ = {0} := by
      ext n
      simp only [SupportedExponentPairs, Finset.notMem_empty, not_false_eq_true, forall_const, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, -⟩; funext j; exact h j
      · rintro rfl
        refine ⟨fun _ => rfl, ?_⟩
        simpa using g.pos
    rw [this]; simp
  | insert i s hi ih =>
    intro Q g
    rw [Finset.sum_powerset_insert hi, Finset.card_insert_of_notMem hi]
    have h1 := ih (red Q i) (exponentCountingHypotheses_red g hi)
    rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS' := Finset.mem_powerset.1 hS
    have hiS : i ∉ S := fun h => hi (hS' h)
    have hc := Finset.card_le_card hS'
    rw [Finset.card_insert_of_notMem hiS, key g hi hS', show s.card + 1 - (S.card + 1) = s.card - S.card by omega,
      show s.card + 1 - S.card = (s.card - S.card) + 1 by omega, pow_succ]
    push_cast; ring
end UnitaryTraceFormula.Fl.NormOneIntegral
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.NormOneIntegral
open UnitaryTraceFormula.IntegralClosureIndex
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A]

abbrev iA (a b : F) (x : A) : QuadraticBaseChange₂ a b A := algebraMap A (QuadraticBaseChange₂ a b A) x

theorem mk_zero_eq_inclusion (x : A) : (⟨x, 0⟩ : QuadraticBaseChange₂ a b A) = iA a b x := rfl

theorem star_inclusion (x : A) : star (iA a b x) = iA a b x := by
  ext <;> simp [iA]

theorem star_omega_eq_sub : star (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) = iA a b (algebraMap F A b) - ⟨0, 1⟩ := by
  ext <;> simp [iA]

theorem omega_mul_omega_eq : (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * ⟨0, 1⟩ = iA a b (algebraMap F A a) + iA a b (algebraMap F A b) * ⟨0, 1⟩ := by
  ext <;> simp [iA]

theorem y_eq (y : QuadraticBaseChange₂ a b A) : y = iA a b y.re + iA a b y.im * ⟨0, 1⟩ := by
  ext <;> simp [iA]

theorem int_F (hF : LF F q ϖ) {f : F} (hf : ‖f‖ ≤ 1) : IsIntegral (oF F) (algebraMap F A f) := by
  have : algebraMap F A f = algebraMap (oF F) A ⟨f, (mem_integers_iff_norm_le_one₁₈ hF).2 hf⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem isIntegral_inclusion₂ {x : A} (hx : IsIntegral (oF F) x) : IsIntegral (oF F) (iA a b x) :=
  hx.map (IsScalarTower.toAlgHom (oF F) A (QuadraticBaseChange₂ a b A))

theorem int_idem {R : Type} [CommRing R] [Algebra (oF F) R] {e : R} (he : e * e = e) : IsIntegral (oF F) e := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub (by simp)
  · simp [sq, he]

theorem int_z (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {e z : A} (h1 : z * e = z)
    (h2 : z * z - algebraMap F A b * z - algebraMap F A a * e = 0) : IsIntegral (oF F) z := by
  let a' : oF F := ⟨a, (mem_integers_iff_norm_le_one₁₈ hF).2 hq.1⟩
  let b' : oF F := ⟨b, (mem_integers_iff_norm_le_one₁₈ hF).2 hq.2.1⟩
  refine ⟨Polynomial.X ^ 3 - (Polynomial.C b' * Polynomial.X ^ 2 + Polynomial.C a' * Polynomial.X), ?_, ?_⟩
  · refine Polynomial.monic_X_pow_sub ?_
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_le_iff.2 ⟨?_, ?_⟩ |>.trans_lt (by norm_num : (2 : WithBot ℕ) < 3) 
    · exact (Polynomial.degree_C_mul_X_pow_le 2 b')
    · exact (Polynomial.degree_C_mul_X_le a').trans (by norm_num)
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
    have e1 : algebraMap (oF F) A a' = algebraMap F A a := rfl
    have e2 : algebraMap (oF F) A b' = algebraMap F A b := rfl
    rw [e1, e2]
    linear_combination z * h2 + algebraMap F A a * h1

structure IsSplitIdempotentPair (a b : F) (p : QuadraticBaseChange₂ a b A) (e : A) : Prop where
  idem : p * p = p
  sum : p + star p = iA a b e
  orth : p * star p = 0
  int : IsIntegral (oF F) p
  rho : ∀ y : QuadraticBaseChange₂ a b A, ∃ r : A, r * e = r ∧ y * p = iA a b r * p

theorem exists_PD_of_idempotent (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {e z : A} (he : e * e = e) (h1 : z * e = z)
    (h2 : z * z - algebraMap F A b * z - algebraMap F A a * e = 0) : ∃ p : QuadraticBaseChange₂ a b A, IsSplitIdempotentPair a b p e := by
  haveI := hF.ultra
  have hΔ := disc_unit hF hq
  have hΔ0 : b ^ 2 + 4 * a ≠ 0 := by
    intro h0; simp [h0] at hΔ
  have hzi := int_z hF hq h1 h2
  have hei := int_idem (F := F) he
  set β := algebraMap F A b with hβ
  set α := algebraMap F A a with hα
  obtain ⟨D, hD⟩ : ∃ D : A, D = algebraMap F A (b ^ 2 + 4 * a)⁻¹ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : A, c = D * (2 * z - β * e) := ⟨_, rfl⟩
  have hce : c * e = c := by
    rw [hc]; linear_combination D * (2 * h1 - β * he)
  have hinv : D * (β ^ 2 + 4 * α) = 1 := by
    have : β ^ 2 + 4 * α = algebraMap F A (b ^ 2 + 4 * a) := by
      simp only [hα, hβ, map_add, map_mul, map_pow, map_ofNat]
    rw [this, hD, ← map_mul, inv_mul_cancel₀ hΔ0, map_one]
  have hcd : c * (2 * z - β * e) = e := by
    rw [hc]
    linear_combination e * hinv + D * (4 * h2 - 4 * β * h1 + β ^ 2 * he)
  have hDi : IsIntegral (oF F) D := by
    rw [hD]; refine int_F hF ?_
    rw [norm_inv, hΔ, inv_one]
  have hci : IsIntegral (oF F) c := by
    rw [hc, two_mul]
    exact hDi.mul ((hzi.add hzi).sub ((int_F hF hq.2.1).mul hei))
  obtain ⟨C, hC⟩ : ∃ C : QuadraticBaseChange₂ a b A, C = iA a b c := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : QuadraticBaseChange₂ a b A, Z = iA a b z := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : QuadraticBaseChange₂ a b A, E = iA a b e := ⟨_, rfl⟩
  obtain ⟨Bb, hB⟩ : ∃ Bb : QuadraticBaseChange₂ a b A, Bb = iA a b β := ⟨_, rfl⟩
  obtain ⟨Aa, hA⟩ : ∃ Aa : QuadraticBaseChange₂ a b A, Aa = iA a b α := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : QuadraticBaseChange₂ a b A, O = ⟨0, 1⟩ := ⟨_, rfl⟩
  have R3 : Z * Z - Bb * Z - Aa * E = 0 := by
    have := congrArg (iA a b) h2
    simpa only [iA, map_sub, map_mul, map_zero, ← hZ, ← hE, ← hB, ← hA] using this
  have R4 : C * E = C := by
    have := congrArg (iA a b) hce
    simpa only [iA, map_mul, ← hC, ← hE] using this
  have R5 : C * (2 * Z - Bb * E) = E := by
    have := congrArg (iA a b) hcd
    simpa only [iA, map_sub, map_mul, map_ofNat, ← hC, ← hE, ← hB, ← hZ] using this
  have R6 : O * O = Aa + Bb * O := by rw [hO, hA, hB]; exact omega_mul_omega_eq
  obtain ⟨p, hp⟩ : ∃ p : QuadraticBaseChange₂ a b A, p = C * (O - Bb + Z) := ⟨_, rfl⟩
  have hs : star p = C * (Z - O) := by
    rw [hp, star_mul', star_add, star_sub, hO, star_omega_eq_sub, hC, hZ, hB, star_inclusion, star_inclusion, star_inclusion]
    ring
  have hsum : p + star p = E := by
    rw [hs, hp]; linear_combination R5 + Bb * R4
  have horth : p * star p = 0 := by
    rw [hs, hp]; linear_combination (-C ^ 2) * R6 + C ^ 2 * R3 + C * Aa * R4
  have hpE : p * E = p := by
    rw [hp]; linear_combination (O - Bb + Z) * R4
  have hOp : O * p = Z * p := by
    rw [hp]; linear_combination C * R6 - C * R3 - Aa * R4
  refine ⟨p, ?_, ?_, horth, ?_, ?_⟩
  · linear_combination p * hsum - horth + hpE
  · rw [hsum, hE]
  · rw [hp, hC, hZ, hB, hO]
    exact (isIntegral_inclusion₂ hci).mul (((isIntegral_omega₂ hF hq).sub (isIntegral_inclusion₂ (int_F hF hq.2.1))).add (isIntegral_inclusion₂ hzi))
  · intro y
    refine ⟨(y.re + y.im * z) * e, by linear_combination (y.re + y.im * z) * he, ?_⟩
    have e1 : iA a b ((y.re + y.im * z) * e) = (iA a b y.re + iA a b y.im * Z) * E := by
      rw [hZ, hE]; simp only [iA, map_mul, map_add]
    rw [e1]
    conv_lhs => rw [y_eq y]
    rw [← hO]
    linear_combination iA a b y.im * hOp - (iA a b y.re + iA a b y.im * Z) * hpE

def wH (a b : F) (p : QuadraticBaseChange₂ a b A) (hp : p * p = p) : Aˣ →* (QuadraticBaseChange₂ a b A)ˣ where
  toFun x := ⟨1 - p + iA a b (x : A) * p, 1 - p + iA a b ((x⁻¹ : Aˣ) : A) * p,
    by
      have h : iA a b (x : A) * iA a b ((x⁻¹ : Aˣ) : A) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      linear_combination (1 - iA a b (x : A) - iA a b ((x⁻¹ : Aˣ) : A) + iA a b (x : A) * iA a b ((x⁻¹ : Aˣ) : A)) * hp + p * h,
    by
      have h : iA a b ((x⁻¹ : Aˣ) : A) * iA a b (x : A) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      linear_combination (1 - iA a b (x : A) - iA a b ((x⁻¹ : Aˣ) : A) + iA a b (x : A) * iA a b ((x⁻¹ : Aˣ) : A)) * hp + p * h⟩
  map_one' := by
    apply Units.ext
    simp [iA]
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_mul, iA, map_mul]
    linear_combination (-(1 - algebraMap A (QuadraticBaseChange₂ a b A) (x : A) - algebraMap A (QuadraticBaseChange₂ a b A) (y : A) +
      algebraMap A (QuadraticBaseChange₂ a b A) (x : A) * algebraMap A (QuadraticBaseChange₂ a b A) (y : A))) * hp

structure SU (a b : F) {k : ℕ} (e π : Fin k → A) (s : Finset (Fin k)) (p : Fin k → QuadraticBaseChange₂ a b A) (r : Fin k → Aˣ)
    (W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)) : Prop where
  pd : ∀ i ∈ s, IsSplitIdempotentPair a b (p i) (e i)
  hr : ∀ i ∈ s, ((r i : Aˣ) : A) = π i + (1 - e i)
  hW : ∀ i ∈ s, ∀ x : Aˣ, ((W i x : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = 1 - p i + iA a b (x : A) * p i

variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}

theorem factorData_exists (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hd : Dec (F := F) a b e π s) : ∃ p r W, SU a b e π s p r W := by
  have h1 : ∀ i, i ∈ s → ∃ p : QuadraticBaseChange₂ a b A, IsSplitIdempotentPair a b p (e i) := by
    intro i hi
    obtain ⟨z, hz1, hz2⟩ := (hd.spl i).1 hi
    exact exists_PD_of_idempotent hF hq (hd.idem i) hz1 hz2
  have h2 : ∀ i, i ∈ s → ∃ x : Aˣ, (x : A) = π i + (1 - e i) := by
    intro i hi
    obtain ⟨y, hy⟩ := hd.pinv i hi
    have hu : IsUnit (π i + (1 - e i)) := by
      refine IsUnit.of_mul_eq_one (y * e i + (1 - e i)) ?_
      have h1 := hd.pe i hi; have h2 := hd.idem i
      linear_combination e i * hy - h1 + (2 - y) * h2
    exact ⟨hu.unit, hu.unit_spec⟩
  choose! p hp using h1
  choose! r hr using h2
  refine ⟨p, r, fun i => if h : p i * p i = p i then wH a b (p i) h else 1, hp, hr, ?_⟩
  intro i hi x
  simp only [dif_pos (hp i hi).idem]
  rfl
end UnitaryTraceFormula.Fl.NormOneIntegral
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.NormOneIntegral
open UnitaryTraceFormula.IntegralClosureIndex Function
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A]
variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}
  {p : Fin k → QuadraticBaseChange₂ a b A} {r : Fin k → Aˣ} {W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)}

theorem pu_mul_eq_pow_smul (hF : LF F q ϖ) (n : ℕ) (y : QuadraticBaseChange₂ a b A) : ((pu hF (QuadraticBaseChange₂ a b A) n : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * y = ϖ ^ n • y :=
  (Algebra.smul_def _ _).symm

theorem p_E (S : SU a b e π s p r W) {i : Fin k} (hi : i ∈ s) : p i * iA a b (e i) = p i := by
  have P := S.pd i hi
  rw [← P.sum]; linear_combination P.idem + P.orth

theorem ps_E (S : SU a b e π s p r W) {i : Fin k} (hi : i ∈ s) : star (p i) * iA a b (e i) = star (p i) := by
  have P := S.pd i hi
  have h : star (p i) * star (p i) = star (p i) := by rw [← star_mul', P.idem]
  rw [← P.sum]; linear_combination h + P.orth

theorem pq0 (hd : Dec (F := F) a b e π s) {i j : Fin k} (hij : i ≠ j) {P Q : QuadraticBaseChange₂ a b A} (hP : P * iA a b (e i) = P)
    (hQ : Q * iA a b (e j) = Q) : P * Q = 0 := by
  have h : iA a b (e i) * iA a b (e j) = 0 := by rw [← map_mul, hd.orth i j hij, map_zero]
  linear_combination P * Q * h - Q * hP - P * iA a b (e i) * hQ

theorem val_starUnit_component (S : SU a b e π s p r W) {i : Fin k} (hi : i ∈ s) (x : Aˣ) :
    ((su (W i x) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = 1 - star (p i) + iA a b (x : A) * star (p i) := by
  rw [val_starUnit, S.hW i hi, star_add, star_sub, star_one, star_mul', star_inclusion]

theorem W_fix (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {l i : Fin k} (hl : l ∈ s) (hne : l ≠ i)
    {P : QuadraticBaseChange₂ a b A} (hP : P * iA a b (e i) = P) (x : Aˣ) : ((W l x : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * P = P := by
  have h0 := pq0 hd hne (p_E S hl) hP
  rw [S.hW l hl]; linear_combination (iA a b (x : A) - 1) * h0

theorem factorHom_fix (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {l i : Fin k} (hl : l ∈ s) (hne : l ≠ i)
    {P : QuadraticBaseChange₂ a b A} (hP : P * iA a b (e i) = P) (x : Aˣ) : ((su (W l x) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * P = P := by
  have h0 := pq0 hd hne (ps_E S hl) hP
  rw [val_starUnit_component S hl]; linear_combination (iA a b (x : A) - 1) * h0

def Tm (r : Fin k → Aˣ) (W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)) (i : Fin k) (α β : ℤ) : (QuadraticBaseChange₂ a b A)ˣ :=
  W i (r i ^ α) * su (W i (r i ^ β))

theorem val_torusFactor (S : SU a b e π s p r W) {i : Fin k} (hi : i ∈ s) (α β : ℤ) :
    ((Tm r W i α β : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) =
      1 - iA a b (e i) + iA a b ((r i ^ α : Aˣ) : A) * p i + iA a b ((r i ^ β : Aˣ) : A) * star (p i) := by
  have P := S.pd i hi
  unfold Tm
  rw [Units.val_mul, S.hW i hi, val_starUnit_component S hi]
  linear_combination (1 - iA a b ((r i ^ α : Aˣ) : A) - iA a b ((r i ^ β : Aˣ) : A) +
    iA a b ((r i ^ α : Aˣ) : A) * iA a b ((r i ^ β : Aˣ) : A)) * P.orth - P.sum

theorem latticeClass_term_fixed (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {l i : Fin k} (hl : l ∈ s) (hne : l ≠ i)
    {P : QuadraticBaseChange₂ a b A} (hP : P * iA a b (e i) = P) (α β : ℤ) : ((Tm r W l α β : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * P = P := by
  unfold Tm
  rw [Units.val_mul, mul_assoc, factorHom_fix S hd hl hne hP, W_fix S hd hl hne hP]

theorem prod_fix (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {i : Fin k} {P : QuadraticBaseChange₂ a b A}
    (hP : P * iA a b (e i) = P) (f g : Fin k → ℤ) (t : Finset (Fin k)) (ht : t ⊆ s) (hit : i ∉ t) :
    ((∏ l ∈ t, Tm r W l (f l) (g l) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * P = P := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert l t hl ih =>
    rw [Finset.prod_insert hl, Units.val_mul, mul_assoc, ih ((Finset.insert_subset_iff.1 ht).2) (fun h => hit (Finset.mem_insert_of_mem h))]
    exact latticeClass_term_fixed S hd (ht (Finset.mem_insert_self _ _)) (fun e => hit (e ▸ Finset.mem_insert_self _ _)) hP _ _

def ExponentPairElement (hF : LF F q ϖ) (s : Finset (Fin k)) (r : Fin k → Aˣ) (W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)) (M : ℕ)
    (α β : Fin k → ℤ) : (QuadraticBaseChange₂ a b A)ˣ :=
  pu hF (QuadraticBaseChange₂ a b A) M * ∏ i ∈ s, Tm r W i (α i) (β i)

def ExponentPairElementErase (hF : LF F q ϖ) (s : Finset (Fin k)) (r : Fin k → Aˣ) (W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)) (M : ℕ)
    (α β : Fin k → ℤ) (i : Fin k) : (QuadraticBaseChange₂ a b A)ˣ :=
  pu hF (QuadraticBaseChange₂ a b A) M * ∏ l ∈ s.erase i, Tm r W l (α l) (β l)

theorem exponentPairElement_eq_erase_mul (hF : LF F q ϖ) (M : ℕ) (α β : Fin k → ℤ) {i : Fin k} (hi : i ∈ s) :
    ExponentPairElement hF s r W M α β = ExponentPairElementErase hF s r W M α β i * Tm r W i (α i) (β i) := by
  unfold ExponentPairElement ExponentPairElementErase
  rw [← Finset.mul_prod_erase s _ hi, mul_assoc, mul_comm (Tm r W i (α i) (β i))]

theorem y_fix (hF : LF F q ϖ) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (M : ℕ) (α β : Fin k → ℤ)
    {i : Fin k} {P : QuadraticBaseChange₂ a b A} (hP : P * iA a b (e i) = P) :
    ((ExponentPairElementErase hF s r W M α β i : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * P = ϖ ^ M • P := by
  unfold ExponentPairElementErase
  rw [Units.val_mul, mul_assoc, prod_fix S hd hP _ _ _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _), pu_mul_eq_pow_smul]

theorem exponentPairElement_form (hF : LF F q ϖ) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (M : ℕ) (α β : Fin k → ℤ)
    {i : Fin k} (hi : i ∈ s) :
    ((ExponentPairElement hF s r W M α β : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = (ExponentPairElementErase hF s r W M α β i : (QuadraticBaseChange₂ a b A)ˣ) * (1 - iA a b (e i)) +
      ϖ ^ M • (iA a b ((r i ^ α i : Aˣ) : A) * p i + iA a b ((r i ^ β i : Aˣ) : A) * star (p i)) := by
  rw [exponentPairElement_eq_erase_mul hF M α β hi, Units.val_mul, val_torusFactor S hi, smul_add, ← mul_smul_comm, ← mul_smul_comm,
    ← y_fix hF S hd M α β (p_E S hi), ← y_fix hF S hd M α β (ps_E S hi)]
  ring

theorem exponentPairElementErase_congr (hF : LF F q ϖ) (M : ℕ) {α α' β β' : Fin k → ℤ} {i : Fin k} (h1 : ∀ l, l ≠ i → α' l = α l)
    (h2 : ∀ l, l ≠ i → β' l = β l) : ExponentPairElementErase hF s r W M α' β' i = ExponentPairElementErase hF s r W M α β i := by
  unfold ExponentPairElementErase
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  have := Finset.ne_of_mem_erase hl
  rw [h1 l this, h2 l this]

theorem r_int (hF : LF F q ϖ) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {i : Fin k} (hi : i ∈ s) {j : ℤ}
    (hj : 0 ≤ j) : IsIntegral (oF F) ((r i ^ j : Aˣ) : A) := by
  lift j to ℕ using hj
  rw [zpow_natCast, Units.val_pow_eq_pow_val, S.hr i hi]
  exact ((hd.isIntegralOfMem i hi).add (isIntegral_one.sub (int_idem (hd.idem i)))).pow _

theorem ps_int (S : SU a b e π s p r W) {i : Fin k} (hi : i ∈ s) : IsIntegral (oF F) (star (p i)) :=
  star_int (S.pd i hi).int

theorem generator_up (hF : LF F q ϖ) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (M : ℕ) (α β : Fin k → ℤ)
    {i : Fin k} (hi : i ∈ s) (h0 : 0 ≤ α i) {j : ℤ} (hj : 0 ≤ j) :
    ∃ d ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A), ((ExponentPairElement hF s r W M α β : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) - (ExponentPairElement hF s r W M (update α i j) β : (QuadraticBaseChange₂ a b A)ˣ) = ϖ ^ M • d := by
  refine ⟨iA a b ((r i ^ α i : Aˣ) : A) * p i - iA a b ((r i ^ j : Aˣ) : A) * p i,
    ((isIntegral_inclusion₂ (r_int hF S hd hi h0)).mul (S.pd i hi).int).sub ((isIntegral_inclusion₂ (r_int hF S hd hi hj)).mul (S.pd i hi).int), ?_⟩
  rw [exponentPairElement_form hF S hd M α β hi, exponentPairElement_form hF S hd M (update α i j) β hi, update_self,
    exponentPairElementErase_congr hF M (α := α) (α' := update α i j) (β := β) (β' := β) (fun l hl => update_of_ne hl _ _) (fun _ _ => rfl)]
  simp only [smul_add, smul_sub]
  abel

theorem generator_dn (hF : LF F q ϖ) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (M : ℕ) (α β : Fin k → ℤ)
    {i : Fin k} (hi : i ∈ s) (h0 : 0 ≤ β i) {j : ℤ} (hj : 0 ≤ j) :
    ∃ d ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A), ((ExponentPairElement hF s r W M α β : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) - (ExponentPairElement hF s r W M α (update β i j) : (QuadraticBaseChange₂ a b A)ˣ) = ϖ ^ M • d := by
  refine ⟨iA a b ((r i ^ β i : Aˣ) : A) * star (p i) - iA a b ((r i ^ j : Aˣ) : A) * star (p i),
    ((isIntegral_inclusion₂ (r_int hF S hd hi h0)).mul (ps_int S hi)).sub ((isIntegral_inclusion₂ (r_int hF S hd hi hj)).mul (ps_int S hi)), ?_⟩
  rw [exponentPairElement_form hF S hd M α β hi, exponentPairElement_form hF S hd M α (update β i j) hi, update_self,
    exponentPairElementErase_congr hF M (α := α) (α' := α) (β := β) (β' := update β i j) (fun _ _ => rfl) (fun l hl => update_of_ne hl _ _)]
  simp only [smul_add, smul_sub]
  abel

theorem torusFactor_integral (hF : LF F q ϖ) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {i : Fin k} (hi : i ∈ s) {α β : ℤ}
    (h1 : 0 ≤ α) (h2 : 0 ≤ β) : IsIntegral (oF F) ((Tm r W i α β : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) := by
  rw [val_torusFactor S hi]
  exact ((isIntegral_one.sub (isIntegral_inclusion₂ (int_idem (hd.idem i)))).add ((isIntegral_inclusion₂ (r_int hF S hd hi h1)).mul (S.pd i hi).int)).add
    ((isIntegral_inclusion₂ (r_int hF S hd hi h2)).mul (ps_int S hi))

theorem generator_pos (hF : LF F q ϖ) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (M : ℕ) {α β : Fin k → ℤ}
    (h1 : ∀ i ∈ s, 0 ≤ α i) (h2 : ∀ i ∈ s, 0 ≤ β i) :
    ∃ d ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A), ((ExponentPairElement hF s r W M α β : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = ϖ ^ M • d := by
  refine ⟨((∏ i ∈ s, Tm r W i (α i) (β i) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A), ?_, ?_⟩
  · rw [Units.coe_prod]
    exact prod_mem (S := integralClosure (oF F) (QuadraticBaseChange₂ a b A)) fun i hi => torusFactor_integral hF S hd hi (h1 i hi) (h2 i hi)
  · unfold ExponentPairElement
    rw [Units.val_mul, pu_mul_eq_pow_smul]

def TorusElementOfExponents (s : Finset (Fin k)) (r : Fin k → Aˣ) (W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)) (n : Fin k → ℤ) : (QuadraticBaseChange₂ a b A)ˣ :=
  ∏ i ∈ s, Tm r W i (- n i) (n i)

theorem torusFactor_neg_mem_torus (r : Fin k → Aˣ) (W : Fin k → (Aˣ →* (QuadraticBaseChange₂ a b A)ˣ)) (i : Fin k) (n : ℤ) : Tm r W i (-n) n ∈ TT a b A := by
  refine mem_TT.2 ?_
  have h : su (Tm r W i (-n) n) * Tm r W i (-n) n = 1 := by
    unfold Tm
    rw [starUnit_mul, su_su_eq_self, zpow_neg, map_inv, starUnit_inv₂]
    group
  have := congrArg (fun u : (QuadraticBaseChange₂ a b A)ˣ => (u : QuadraticBaseChange₂ a b A)) h
  simpa [val_starUnit] using this

theorem torusElementOfExponents_mem_torus (n : Fin k → ℤ) : TorusElementOfExponents s r W n ∈ TT a b A :=
  Subgroup.prod_mem _ fun i _ => torusFactor_neg_mem_torus r W i (n i)

theorem exponentPairElement_indicator_sub (hF : LF F q ϖ) (M : ℕ) {S' : Finset (Fin k)} (hS : S' ⊆ s) (n : Fin k → ℤ) :
    ExponentPairElement hF s r W M (ind S' - n) n = (pu hF (QuadraticBaseChange₂ a b A) M * ∏ i ∈ S', W i (r i)) * TorusElementOfExponents s r W n := by
  unfold ExponentPairElement TorusElementOfExponents
  have h1 : ∀ i ∈ s, Tm r W i ((ind S' - n) i) (n i) = W i (r i ^ ind S' i) * Tm r W i (- n i) (n i) := by
    intro i _
    unfold Tm
    rw [Pi.sub_apply, sub_eq_add_neg, zpow_add, map_mul, mul_assoc]
  have h2 : ∏ i ∈ s, W i (r i ^ ind S' i) = ∏ i ∈ S', W i (r i) := by
    symm
    refine (Finset.prod_congr rfl fun i hi => ?_).trans (Finset.prod_subset hS fun i _ hi => ?_)
    · simp [ind, hi]
    · simp [ind, hi]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, h2, mul_assoc]

theorem norm_W₂ (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) {i : Fin k} (hi : i ∈ s) :
    QuadraticAlgebra.norm ((W i (r i) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = π i + (1 - e i) := by
  have P := S.pd i hi
  have h1 := unit_mul_star_eq_norm (W i (r i))
  have h2 := val_torusFactor S hi 1 1
  have h3 : ((Tm r W i 1 1 : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = (W i (r i) : (QuadraticBaseChange₂ a b A)ˣ) * star ((W i (r i) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) := by
    unfold Tm
    simp [val_starUnit]
  rw [h3, h1, zpow_one] at h2
  have h4 : iA a b (QuadraticAlgebra.norm ((W i (r i) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A)) = iA a b (π i + (1 - e i)) := by
    have e1 : iA a b (1 - e i + (r i : A) * e i) = iA a b (π i + (1 - e i)) := by
      congr 1
      rw [S.hr i hi]
      linear_combination hd.pe i hi - hd.idem i
    rw [← e1]
    refine h2.trans ?_
    have hs : p i + star (p i) = algebraMap A (QuadraticBaseChange₂ a b A) (e i) := P.sum
    simp only [iA, map_add, map_sub, map_mul, map_one]
    linear_combination (algebraMap A (QuadraticBaseChange₂ a b A) (r i : A)) * hs
  exact QuadraticAlgebra.algebraMap_injective h4

theorem latticeClass_norm_aux (hF : LF F q ϖ) (S : SU a b e π s p r W) (hd : Dec (F := F) a b e π s) (M : ℕ) {S' : Finset (Fin k)} (hS : S' ⊆ s) :
    QuadraticAlgebra.norm ((pu hF (QuadraticBaseChange₂ a b A) M * ∏ i ∈ S', W i (r i) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) =
      algebraMap F A (ϖ ^ (2 * M)) * ∏ i ∈ S', (π i + (1 - e i)) := by
  rw [Units.val_mul, map_mul, Units.coe_prod, map_prod]
  congr 1
  · have : ((pu hF (QuadraticBaseChange₂ a b A) M : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = algebraMap A (QuadraticBaseChange₂ a b A) (algebraMap F A (ϖ ^ M)) := rfl
    rw [this, QuadraticAlgebra.norm_algebraMap, ← map_pow, ← pow_mul, mul_comm]
  · exact Finset.prod_congr rfl fun i hi => norm_W₂ S hd (hS hi)
end UnitaryTraceFormula.Fl.NormOneIntegral
end
end
