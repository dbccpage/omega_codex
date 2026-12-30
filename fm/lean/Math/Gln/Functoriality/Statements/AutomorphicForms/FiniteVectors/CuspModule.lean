import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.EquivariantMaps
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
namespace End
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure Ctx (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop where
  fs : ∀ π : Cusp K (Fin n), (fin π : Set (Fa K n)) = π.fin
  sc : ∀ π : Cusp K (Fin n), π.Unitary → ∀ ψ ∈ π.fin, RankinSelbergTheory.IsSmoothBoundedCuspidal ψ
  irr : ∀ π : Cusp K (Fin n), IsIrreducibleAdelicModule (fin π)
  cm : ∀ π : Cusp K (Fin n), CM (fin π)
  ucc : ∀ π : Cusp K (Fin n), π.Unitary → HasUnitaryCentralCharacter (fin π)
  pd : ∃ μ D, IsPeterssonData (K := K) (n := n) μ D
  d3 : ∀ (φ : Fa K n) μ D, IsPeterssonData μ D → IsModerateCuspFunction φ → φ ≠ 0 → IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) φ →
    ∃ π, PairsWithCuspidal φ π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0
  d4 : ∀ (V : Submodule ℂ (Fa K n)) π μ D, IsAdelicLieCompactSubmodule V → (∀ φ ∈ V, IsModerateCuspFunction φ ∧ Fin' φ ∧ PairsWithCuspidal φ π μ D) →
    ∃ T : Fa K n →ₗ[ℂ] Fa K n, Eqv V T ∧ ∀ φ ∈ V, T φ ∈ π.fin ∧ ∀ ψ ∈ π.fin, ipK μ D (T φ) ψ = ipK μ D φ ψ
  int : ∀ μ D, IsPeterssonData μ D → ∀ φ ψ : Fa K n, IsModerateCuspFunction φ → RankinSelbergTheory.IsSmoothBoundedCuspidal ψ → SameSplitCentreAction φ ψ →
    IntegrableOn (fun y : G1 K (Fin n) => φ y.1 * conj (ψ y.1)) D μ
  inv : ∀ μ D, IsPeterssonData μ D → ∀ φ ψ : Fa K n, IsModerateCuspFunction φ → RankinSelbergTheory.IsSmoothBoundedCuspidal ψ → SameSplitCentreAction φ ψ →
    ∀ x, ipK μ D (rt x φ) (rt x ψ) = ipK μ D φ ψ
  m1 : ∀ (π π' : Cusp K (Fin n)) (T : Fa K n →ₗ[ℂ] Fa K n), Eqv (fin π) T →
    (∀ φ ∈ fin π, T φ ∈ π'.1 ∧ (T φ = 0 → φ = 0)) → π = π'
variable {V W : Submodule ℂ (Fa K n)} {om : Hecke K} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
theorem cm_of {φ : Fa K n} (p : Pre φ) (c : IsCuspidalFunction φ) (h : ∀ z g, φ (scA z * g) = om.χ z * φ g)
    (u : ∀ z, ‖(om.χ z : ℂ)‖ = 1) : IsModerateCuspFunction φ :=
  ⟨pre_cont p.toFin', p.inv, fun z => ⟨om.χ z, u z, h z⟩, p.lev, p.mod, c⟩
theorem cen_span {φ : Fa K n} {s : ℂ} (h : ∀ (t : ℝ) g, φ (scA (aI t) * g) = Complex.exp (s * t) * φ g) :
    Cen (Submodule.span ℂ {φ}) s := fun ψ hψ t g => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hψ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h]; ring
theorem innerProduct_zero_left (ψ : Fa K n) : ipK μ D 0 ψ = 0 := by simp [ipK]
theorem innerProduct_sub_left {a b c : Fa K n} (ha : IntegrableOn (fun y : G1 K (Fin n) => a y.1 * conj (c y.1)) D μ)
    (hb : IntegrableOn (fun y : G1 K (Fin n) => b y.1 * conj (c y.1)) D μ) :
    ipK μ D (a - b) c = ipK μ D a c - ipK μ D b c := by
  unfold ipK
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub ha hb
theorem innerProduct_smul_smul (c d : ℂ) (a b : Fa K n) : ipK μ D (c • a) (d • b) = c * conj d * ipK μ D a b := by
  unfold ipK
  rw [← integral_const_mul]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring
theorem rt_scA_eq_smul {φ : Fa K n} {c : ℂ} {z : IdeleGroup₃ K} (h : ∀ g, φ (scA z * g) = c * φ g) : rt (scA z : GK K n) φ = c • φ :=
  funext fun g => by
    show φ (g * scA z) = c * φ g
    rw [← AutomorphicRepresentationsGL.adelicScalar_comm, h]
theorem left_inv {T : Fa K n →ₗ[ℂ] Fa K n} (h : ∀ φ ∈ V, T φ = 0 → φ = 0) :
    ∃ L : Fa K n →ₗ[ℂ] Fa K n, ∀ φ ∈ V, L (T φ) = φ := by
  have k : LinearMap.ker (T ∘ₗ V.subtype) = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
    Subtype.ext (h x.1 x.2 hx)
  obtain ⟨g, hg⟩ := (T ∘ₗ V.subtype).exists_leftInverse_of_injective k
  refine ⟨V.subtype ∘ₗ g, fun φ hφ => ?_⟩
  have := LinearMap.congr_fun hg ⟨φ, hφ⟩
  exact congrArg Subtype.val this
structure Iso (V : Submodule ℂ (Fa K n)) (om : Hecke K) (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n)))
    (π : Cusp K (Fin n)) (T : Fa K n →ₗ[ℂ] Fa K n) : Prop where
  cen : ∃ s : ℂ, s.re = 0 ∧ Cen π.1 s ∧ ∀ φ ∈ V, Cen (Submodule.span ℂ {φ}) s
  eqv : Eqv V T
  mem : ∀ φ ∈ V, T φ ∈ π.fin
  ip : ∀ φ ∈ V, ∀ ψ ∈ π.fin, ipK μ D (T φ) ψ = ipK μ D φ ψ
  inj : ∀ φ ∈ V, T φ = 0 → φ = 0
  ran : V.map T = fin π
  cc : HasHeckeCentralCharacter (fin π) om
  ne : ∃ φ ∈ V, ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0
theorem iso_step (C : Ctx K n) (hPD : IsPeterssonData μ D) (hV : CM V) (hom : HasHeckeCentralCharacter V om) (hu : ∀ z, ‖(om.χ z : ℂ)‖ = 1) :
    ∃ π T, Iso V om μ D π T := by
  have cmV : ∀ φ ∈ V, IsModerateCuspFunction φ := fun φ h => cm_of (hV.2 φ h).1 (hV.2 φ h).2 (hom φ h) hu
  obtain ⟨φ0, h0, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV.1.2.1
  obtain ⟨π, hPr, ψ0, hψ0, hne⟩ := C.d3 φ0 μ D hPD (cmV φ0 h0) n0 (hV.2 φ0 h0).1.kf
  obtain ⟨p1, p2, p3, s, hs, hCπ, hC0⟩ := hPr
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 n0
  have hom_s : ∀ t : ℝ, (om.χ (aI t) : ℂ) = Complex.exp (s * t) := fun t => by
    have a := hC0 φ0 (Submodule.mem_span_singleton_self _) t g0
    rw [hom φ0 h0] at a
    exact mul_right_cancel₀ hg0 a
  have cenV : ∀ φ ∈ V, Cen (Submodule.span ℂ {φ}) s := fun φ h => cen_span fun t g => by rw [hom φ h, hom_s]
  have prV : ∀ φ ∈ V, PairsWithCuspidal φ π μ D := fun φ h => ⟨p1, p2, p3, s, hs, hCπ, cenV φ h⟩
  obtain ⟨T, eT, hT⟩ := C.d4 V π μ D hV.1.1 fun φ h => ⟨cmV φ h, (hV.2 φ h).1.toFin', prV φ h⟩
  have hz : V ⊓ LinearMap.ker T = ⊥ :=
    (hV.1.2.2 _ inf_le_left (isAdelicLieCompactSubmodule_inf_ker hV.1.1 eT)).resolve_right fun e => hne (by
      have m : φ0 ∈ V ⊓ LinearMap.ker T := by rw [e]; exact h0
      have t0 : T φ0 = 0 := (Submodule.mem_inf.1 m).2
      rw [← (hT φ0 h0).2 ψ0 hψ0, t0]
      exact innerProduct_zero_left _)
  have inj : ∀ φ ∈ V, T φ = 0 → φ = 0 := fun φ h e =>
    (Submodule.mem_bot ℂ).1 (hz ▸ Submodule.mem_inf.2 ⟨h, e⟩)
  have mem' : ∀ φ ∈ V, T φ ∈ fin π := fun φ h => by
    have := (hT φ h).1
    rw [← C.fs π] at this
    exact this
  have ran : V.map T = fin π := by
    refine ((C.irr π).2.2 _ ?_ (isAdelicLieCompactSubmodule_map hV.1.1 eT)).resolve_left fun e => n0 ?_
    · rintro _ ⟨φ, h, rfl⟩
      exact mem' φ h
    · have m : T φ0 ∈ V.map T := ⟨φ0, h0, rfl⟩
      rw [e] at m
      exact inj φ0 h0 ((Submodule.mem_bot ℂ).1 m)
  have uπ : π.Unitary := ⟨s, hs, hCπ⟩
  obtain ⟨om2, h2, u2⟩ := C.ucc π uπ
  have hψf : ψ0 ∈ fin π := by
    have : ψ0 ∈ (fin π : Set (Fa K n)) := by rw [C.fs π]; exact hψ0
    exact this
  have same : ∀ z, (om.χ z : ℂ) = om2.χ z := fun z => by
    have sa : SameSplitCentreAction φ0 ψ0 := ⟨s, hs, hC0, cen_span (hCπ ψ0 hψ0.1)⟩
    have i := C.inv μ D hPD φ0 ψ0 (cmV φ0 h0) (C.sc π uπ ψ0 hψ0) sa (scA z)
    rw [rt_scA_eq_smul (hom φ0 h0 z), rt_scA_eq_smul (h2 ψ0 hψf z), innerProduct_smul_smul] at i
    have a : (om.χ z : ℂ) * conj (om2.χ z : ℂ) = 1 := mul_right_cancel₀ hne (by rw [i, one_mul])
    have b : (om2.χ z : ℂ) * conj (om2.χ z : ℂ) = 1 := by
      rw [Complex.mul_conj', u2 z]; simp
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one b) (a.trans b.symm)
  exact ⟨π, T, ⟨s, hs, hCπ, cenV⟩, eT, fun φ h => (hT φ h).1, fun φ h => (hT φ h).2, inj, ran,
    fun ψ h z g => by rw [h2 ψ h z g, same], φ0, h0, ψ0, hψ0, hne⟩
theorem core (C : Ctx K n) (hV : CM V) (hU : HasUnitaryCentralCharacter V) : ∃ π : Cusp K (Fin n), V = fin π := by
  obtain ⟨om, hom, hu⟩ := hU
  obtain ⟨μ, D, hPD⟩ := C.pd
  obtain ⟨π, T, I⟩ := iso_step C hPD hV hom hu
  obtain ⟨s, hs, hCπ, hCV⟩ := I.cen
  have uπ : π.Unitary := ⟨s, hs, hCπ⟩
  have memF : ∀ φ ∈ V, T φ ∈ fin π := fun φ h => by
    rw [← I.ran]
    exact ⟨φ, h, rfl⟩
  have prT : ∀ φ ∈ V, Pre (T φ) ∧ IsCuspidalFunction (T φ) := fun φ h => (C.cm π).2 _ (memF φ h)
  obtain ⟨R, hR⟩ : ∃ R : Fa K n →ₗ[ℂ] Fa K n, R = LinearMap.id - T := ⟨_, rfl⟩
  have Rφ : ∀ φ, R φ = φ - T φ := fun φ => by rw [hR]; rfl
  have eR : Eqv V R := hR ▸ eqv_sub I.eqv fun φ h => ⟨(hV.2 φ h).1.sm, (prT φ h).1.sm⟩
  by_cases hW : V.map R = ⊥
  · have e : ∀ φ ∈ V, T φ = φ := fun φ h => by
      have m : R φ ∈ V.map R := ⟨φ, h, rfl⟩
      rw [hW, Rφ] at m
      exact (sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 m)).symm
    refine ⟨π, ?_⟩
    rw [← I.ran]
    refine le_antisymm (fun φ h => ⟨φ, h, e φ h⟩) ?_
    rintro _ ⟨φ, h, rfl⟩
    rw [e φ h]; exact h
  exfalso
  have stW := isAdelicLieCompactSubmodule_map hV.1.1 eR
  have preW : ∀ ψ ∈ V.map R, Pre ψ ∧ IsCuspidalFunction ψ := by
    rintro _ ⟨φ, h, rfl⟩
    rw [Rφ]
    exact ⟨pre_sub (hV.2 φ h).1 (prT φ h).1, csp_sub_of_continuous (pre_cont (hV.2 φ h).1.toFin')
      (pre_cont (prT φ h).1.toFin') (hV.2 φ h).2 (prT φ h).2⟩
  have irrW : IsIrreducibleAdelicModule (V.map R) := ⟨stW, hW, fun Q hQ sQ => by
    rcases hV.1.2.2 _ inf_le_left (isAdelicLieCompactSubmodule_inf_comap hV.1.1 eR sQ) with e | e
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
      obtain ⟨φ, h, rfl⟩ := hQ hx
      have m : φ ∈ V ⊓ Q.comap R := Submodule.mem_inf.2 ⟨h, hx⟩
      rw [e] at m
      rw [(Submodule.mem_bot ℂ).1 m, map_zero]
    · refine Or.inr (le_antisymm hQ ?_)
      rintro _ ⟨φ, h, rfl⟩
      have m : φ ∈ V ⊓ Q.comap R := by rw [e]; exact h
      exact (Submodule.mem_inf.1 m).2⟩
  have ccW : HasHeckeCentralCharacter (V.map R) om := by
    rintro _ ⟨φ, h, rfl⟩ z g
    rw [Rφ]
    simp only [Pi.sub_apply]
    rw [hom φ h z g, I.cc _ (memF φ h) z g, mul_sub]
  obtain ⟨π', T', I'⟩ := iso_step C hPD ⟨irrW, preW⟩ ccW hu
  have injR : ∀ φ ∈ V, R φ = 0 → φ = 0 := by
    have hz : V ⊓ LinearMap.ker R = ⊥ :=
      (hV.1.2.2 _ inf_le_left (isAdelicLieCompactSubmodule_inf_ker hV.1.1 eR)).resolve_right fun e => hW (by
        refine (Submodule.eq_bot_iff _).2 ?_
        rintro _ ⟨φ, h, rfl⟩
        have m : φ ∈ V ⊓ LinearMap.ker R := by rw [e]; exact h
        exact (Submodule.mem_inf.1 m).2)
    exact fun φ h e => (Submodule.mem_bot ℂ).1 (hz ▸ Submodule.mem_inf.2 ⟨h, e⟩)
  obtain ⟨L, hL⟩ := left_inv I.inj
  have eL : Eqv (V.map T) L := eqv_inv hV.1.1 I.eqv hL
  have mL : (V.map T).map L = V := by
    rw [← Submodule.map_comp]
    refine le_antisymm ?_ (fun φ h => ⟨φ, h, hL φ h⟩)
    rintro _ ⟨φ, h, rfl⟩
    show L (T φ) ∈ V
    rw [hL φ h]; exact h
  have eRL : Eqv (V.map T) (R ∘ₗ L) := eqv_comp eL (mL.symm ▸ eR)
  have mRL : (V.map T).map (R ∘ₗ L) = V.map R := by rw [Submodule.map_comp, mL]
  have eS : Eqv (V.map T) (T' ∘ₗ (R ∘ₗ L)) := eqv_comp eRL (mRL.symm ▸ I'.eqv)
  have hπ : π = π' := C.m1 π π' (T' ∘ₗ (R ∘ₗ L)) (I.ran ▸ eS) (fun ψ hψ => by
    rw [← I.ran] at hψ
    obtain ⟨φ, h, rfl⟩ := hψ
    have e : (T' ∘ₗ (R ∘ₗ L)) (T φ) = T' (R φ) := by simp only [LinearMap.comp_apply, hL φ h]
    rw [e]
    have m : R φ ∈ V.map R := ⟨φ, h, rfl⟩
    refine ⟨(I'.mem _ m).1, fun z => ?_⟩
    rw [injR φ h (I'.inj _ m z), map_zero])
  subst hπ
  obtain ⟨_, ⟨φ, h, rfl⟩, ψ, hψ, hne⟩ := I'.ne
  apply hne
  have scψ := C.sc π uπ ψ hψ
  have cψ : Cen (Submodule.span ℂ {ψ}) s := cen_span (hCπ ψ hψ.1)
  have cmφ : IsModerateCuspFunction φ := cm_of (hV.2 φ h).1 (hV.2 φ h).2 (hom φ h) hu
  have cmT : IsModerateCuspFunction (T φ) := cm_of (prT φ h).1 (prT φ h).2 (I.cc _ (memF φ h)) hu
  have i1 := C.int μ D hPD φ ψ cmφ scψ ⟨s, hs, hCV φ h, cψ⟩
  have i2 := C.int μ D hPD (T φ) ψ cmT scψ ⟨s, hs, cen_span (hCπ _ (I.mem φ h).1), cψ⟩
  rw [Rφ, innerProduct_sub_left i1 i2, I.ip φ h ψ hψ, sub_self]
end End
end AutomorphicRepComparison
