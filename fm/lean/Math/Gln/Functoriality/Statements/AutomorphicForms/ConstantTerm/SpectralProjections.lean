import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.CuspModule
import Gln.Functoriality.Statements.AutomorphicForms.Growth.CasimirEstimates
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.CuspidalBasic
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Basic
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.LeviSubgroup
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.SpectralProjections
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))} {om : Hecke K} {π π' : Cusp K (Fin n)}

def FormC (om : Hecke K) (φ : Fa K n) : Prop := Pre φ ∧ IsCuspidalFunction φ ∧ ∀ z g, φ (scA z * g) = om.χ z * φ g

theorem FormC.sub {a b : Fa K n} (ha : FormC om a) (hb : FormC om b) : FormC om (a - b) :=
  ⟨End.pre_sub ha.1 hb.1, End.csp_sub_of_continuous (End.pre_cont ha.1.toFin') (End.pre_cont hb.1.toFin') ha.2.1 hb.2.1, fun z g => by
    simp only [Pi.sub_apply]
    rw [ha.2.2, hb.2.2, mul_sub]⟩

theorem FormC.cm {a : Fa K n} (ha : FormC om a) (hu : ∀ z, ‖(om.χ z : ℂ)‖ = 1) : IsModerateCuspFunction a :=
  End.cm_of ha.1 ha.2.1 ha.2.2 hu

theorem pairable_of_same_centralCharacter {a c : Fa K n} (ha : ∀ z g, a (scA z * g) = om.χ z * a g) (hc : ∀ z g, c (scA z * g) = om.χ z * c g)
    (a0 : a ≠ 0) (p : PairsWithCuspidal a π μ D) : PairsWithCuspidal c π μ D := by
  obtain ⟨p1, p2, p3, s, hs, hCπ, hC0⟩ := p
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 a0
  have hom_s : ∀ t : ℝ, (om.χ (aI t) : ℂ) = Complex.exp (s * t) := fun t => by
    have a' := hC0 a (Submodule.mem_span_singleton_self _) t g0
    rw [ha] at a'
    exact mul_right_cancel₀ hg0 a'
  exact ⟨p1, p2, p3, s, hs, hCπ, End.cen_span fun t g => by rw [hc, hom_s]⟩

theorem rt_scA_eq_smul_of_central_character {a : Fa K n} (c : IdeleGroup₃ K → ℂ) (h : ∀ z g, a (scA z * g) = c z * a g) (z : IdeleGroup₃ K) :
    rt (scA z : GK K n) a = c z • a := funext fun g => by
  show a (g * scA z) = c z * a g
  rw [← h, AutomorphicRepresentationsGL.adelicScalar_comm]

theorem petersson_smul_smul (c d : ℂ) (a b : Fa K n) : ipK μ D (c • a) (d • b) = c * conj d * ipK μ D a b := by
  unfold ipK
  rw [← integral_const_mul]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem cc_fin (hn : 0 < n) (C : End.Ctx K n) (hPD : IsPeterssonData μ D) {f ψ : Fa K n} (cf : IsModerateCuspFunction f)
    (hf : ∀ z g, f (scA z * g) = om.χ z * f g) (p : PairsWithCuspidal f π μ D) (hψ : ψ ∈ π.fin)
    (ne : ipK μ D f ψ ≠ 0) : ∀ φ ∈ fin π, ∀ z g, φ (scA z * g) = om.χ z * φ g := by
  have un := InvariantPairing.unitary_of_pairable p
  obtain ⟨o2, h2, u2⟩ := C.ucc π un
  intro φ hφ z g
  have e := C.inv μ D hPD f ψ cf (C.sc π un ψ hψ) (InvariantPairing.sameSplitCentreAction_of_pairable p hψ.1) (scA z)
  have hψ' : ψ ∈ fin π := (CasimirEstimates.mem_fin hn).2 hψ
  rw [rt_scA_eq_smul_of_central_character (fun z => (om.χ z : ℂ)) hf z, rt_scA_eq_smul_of_central_character (fun z => (o2.χ z : ℂ)) (h2 ψ hψ') z, petersson_smul_smul] at e
  have e1 : (om.χ z : ℂ) * conj (o2.χ z : ℂ) = 1 := mul_right_cancel₀ ne (by rw [e, one_mul])
  have e2 : conj (o2.χ z : ℂ) * (o2.χ z : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, u2 z]
    simp
  have e3 : (om.χ z : ℂ) = o2.χ z := by
    calc (om.χ z : ℂ) = (om.χ z : ℂ) * (conj (o2.χ z : ℂ) * (o2.χ z : ℂ)) := by rw [e2, mul_one]
      _ = (o2.χ z : ℂ) := by rw [← mul_assoc, e1, one_mul]
  rw [h2 φ hφ, e3]

theorem dec_sum (hn : 0 < n) (C : End.Ctx K n) (hPD : IsPeterssonData μ D) (hu : ∀ z, ‖(om.χ z : ℂ)‖ = 1)
    (S : Finset (Cusp K (Fin n))) (T : Cusp K (Fin n) → Fa K n →ₗ[ℂ] Fa K n) {f : Fa K n} (hf : FormC om f)
    (hA : ∀ π ∈ S, (∃ a : Fa K n, a ≠ 0 ∧ (∀ z g, a (scA z * g) = om.χ z * a g) ∧ PairsWithCuspidal a π μ D) ∧
      ∀ φ ∈ fin π, ∀ z g, φ (scA z * g) = om.χ z * φ g)
    (hT : ∀ π ∈ S, T π f ∈ π.fin ∧ ∀ ψ ∈ π.fin, ipK μ D (T π f) ψ = ipK μ D f ψ)
    (hN : ∀ π', PairsWithCuspidal f π' μ D → π' ∉ S → ∀ ψ ∈ π'.fin, ipK μ D f ψ = 0) :
    f = ∑ π ∈ S, T π f := by
  have qT : ∀ π ∈ S, FormC om (T π f) := fun π h => by
    have m := (CasimirEstimates.mem_fin hn).2 (hT π h).1
    have c := (C.cm π).2 _ m
    exact ⟨c.1, c.2, (hA π h).2 _ m⟩
  have qs : ∀ s : Finset (Cusp K (Fin n)), s ⊆ S → FormC om (f - ∑ π ∈ s, T π f) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hf
    | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha, add_comm, ← sub_sub]
      exact (ih fun x hx => h (Finset.mem_insert_of_mem hx)).sub (qT a (h (Finset.mem_insert_self a s)))
  obtain ⟨m, hm⟩ : ∃ m, m = f - ∑ π ∈ S, T π f := ⟨_, rfl⟩
  have qm : FormC om m := hm ▸ qs S le_rfl
  rw [← sub_eq_zero, ← hm]
  by_contra m0
  obtain ⟨π', p', ψ, hψ, ne⟩ := C.d3 m μ D hPD (qm.cm hu) m0 qm.1.kf
  have un := InvariantPairing.unitary_of_pairable p'
  have sc := C.sc π' un ψ hψ
  have prF : ∀ {a : Fa K n}, FormC om a → PairsWithCuspidal a π' μ D := fun h => pairable_of_same_centralCharacter qm.2.2 h.2.2 m0 p'
  have int : ∀ {a : Fa K n}, FormC om a → IntegrableOn (fun y : G1 K (Fin n) => a y.1 * conj (ψ y.1)) D μ := fun h =>
    C.int μ D hPD _ ψ (h.cm hu) sc (InvariantPairing.sameSplitCentreAction_of_pairable (prF h) hψ.1)
  have innerProductStructure : ∀ s : Finset (Cusp K (Fin n)), s ⊆ S →
      ipK μ D (f - ∑ π ∈ s, T π f) ψ = ipK μ D f ψ - ∑ π ∈ s, ipK μ D (T π f) ψ := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h
      have hs : s ⊆ S := fun x hx => h (Finset.mem_insert_of_mem hx)
      have q := qT a (h (Finset.mem_insert_self a s))
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (T a f), ← sub_sub, End.innerProduct_sub_left (int (qs s hs)) (int q), ih hs]
      ring
  have orth : ∀ π ∈ S, π ≠ π' → ipK μ D (T π f) ψ = 0 := fun π h ne' => by
    obtain ⟨⟨a, a0, ac, ap⟩, -⟩ := hA π h
    exact CasimirEstimates.orth hn m0 (pairable_of_same_centralCharacter ac qm.2.2 a0 ap) p' ne' (hT π h).1 hψ
  apply ne
  rw [hm, innerProductStructure S le_rfl]
  by_cases hs : π' ∈ S
  · rw [Finset.sum_eq_single_of_mem π' hs fun π h e => orth π h e, (hT π' hs).2 ψ hψ, sub_self]
  · rw [Finset.sum_eq_zero fun π h => orth π h fun e => hs (e ▸ h), hN π' (prF hf) hs ψ hψ, sub_zero]
end AutomorphicRepComparison.V.SpectralProjections
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
namespace SpectralProjections
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem isCompactFiniteFamily_twist {Y : Type} {w : Y → Fa K n} (x : ℝ) (h : IsCompactFiniteFamily w) : IsCompactFiniteFamily fun y => mulFn (DeterminantTwist₂.cx x) (w y) := by
  unfold IsCompactFiniteFamily at *
  let L : (Y → Fa K n) →ₗ[ℂ] (Y → Fa K n) := LinearMap.compLeft (mulFn (DeterminantTwist₂.cx x)) Y
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
    _ ≤ (Submodule.span ℂ {v : Y → Fa K n | ∃ k ∈ StandardMaximalCompactAdelic K n, v = fun y => rt k (w y)}).map L)
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨fun y => rt k (w y), Submodule.subset_span ⟨k, hk, rfl⟩, ?_⟩
  funext y
  show mulFn (DeterminantTwist₂.cx x) (rt k (w y)) = rt k (mulFn (DeterminantTwist₂.cx x) (w y))
  rw [DeterminantTwist₂.rt_mulFn_cx, DeterminantTwist₂.absDetPow_eq_one (InducedModule.Grp.abs_det_eq_one_of_mem_adelicCompact hk), one_smul]

theorem coef {Y : Type} {w : Y → Fa K n} (h : IsCompactFiniteFamily w) : ∃ T₀ : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ), FiniteDimensional ℂ T₀ ∧
    ∀ A : Fa K n →ₗ[ℂ] Fa K n, (∀ k ∈ StandardMaximalCompactAdelic K n, ∀ y, A (rt k (w y)) = rt k (A (w y))) →
      ∀ y a, (fun κ : StandardMaximalCompactAdelic K n => A (w y) (a * κ.1)) ∈ T₀ := by
  unfold IsCompactFiniteFamily at h
  obtain ⟨N, hN⟩ : ∃ N, N = Submodule.span ℂ {v : Y → Fa K n | ∃ k ∈ StandardMaximalCompactAdelic K n, v = fun y => rt k (w y)} := ⟨_, rfl⟩
  rw [← hN] at h
  let c : StandardMaximalCompactAdelic K n → N := fun κ => ⟨fun y => rt κ.1 (w y), hN ▸ Submodule.subset_span ⟨κ.1, κ.2, rfl⟩⟩
  let P : Module.Dual ℂ N →ₗ[ℂ] (StandardMaximalCompactAdelic K n → ℂ) :=
    { toFun := fun l κ => l (c κ)
      map_add' := fun a b => rfl
      map_smul' := fun a b => rfl }
  refine ⟨LinearMap.range P, inferInstance, fun A hA y a => ?_⟩
  let l : Module.Dual ℂ N := (LinearMap.proj a) ∘ₗ A ∘ₗ (LinearMap.proj y) ∘ₗ N.subtype
  refine ⟨l, funext fun κ => ?_⟩
  show A (rt κ.1 (w y)) a = A (w y) (a * κ.1)
  rw [hA κ.1 κ.2 y]
  rfl

theorem map_rightTranslate_of_equivariant {V : Submodule ℂ (Fa K n)} {A : Fa K n →ₗ[ℂ] Fa K n} (sV : IsAdelicLieCompactSubmodule V) (e : Eqv V A) {f : Fa K n} (hf : f ∈ V)
    {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) : A (rt k f) = rt k (A f) := by
  have h1 : k.1 ∈ ArchimedeanMaximalCompactGL K n := (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 hk).1
  have sp : ∀ φ : Fa K n, rt k φ = rt ((k.1, 1) : GK K n) (rt ((1, k.2) : GK K n) φ) := fun φ => funext fun g => by
    show φ (g * k) = φ (g * (k.1, 1) * (1, k.2))
    rw [mul_assoc]
    congr 2
    exact Prod.ext (mul_one _).symm (one_mul _).symm
  rw [sp, sp, (e _ ((sV f hf).2.2 k.2)).2.1 k.1 h1, (e f hf).2.2]
end SpectralProjections
open SpectralProjections

theorem hc : HC' := by
  intro zy ub K _ _ n hn V om sV hp hom Y w wV kf zp
  have C : End.Ctx K n :=
    { fs := fun π => (u1 K n hn π).1
      sc := fun π h ψ hψ => u2 K n hn π h ψ hψ
      irr := fun π => u4 u1 K n hn π
      cm := fun π => (u5 u1 u2 u4 twP K n hn π).1
      ucc := fun π h => (u5 u1 u2 u4 twP K n hn π).2.2.1 h
      pd := (d3 u1 u2 decM_holds convM_holds mgB pair K n hn).1
      d3 := (d3 u1 u2 decM_holds convM_holds mgB pair K n hn).2
      d4 := d4 u1 u2 mgB pair K n hn
      int := fun μ D h φ ψ a b c => (pair mgB K n hn μ D h φ ψ a b c).1
      inv := fun μ D h φ ψ a b c => (pair mgB K n hn μ D h φ ψ a b c).2.1
      m1 := m1 u1 u6 K n hn }
  by_cases hV : V = ⊥
  · refine ⟨⊥, bot_le, inferInstance, fun y => ?_⟩
    have := wV y
    rwa [hV] at this
  obtain ⟨x, om', hom', hu'⟩ := (twP K n hn 0 V).2.2 om hV hom
  have hsm : ∀ a ∈ V, RankinSelbergTheory.Sm a := fun a h => (hp a h).1.sm
  have sV' : IsAdelicLieCompactSubmodule (tw x V) := DeterminantTwist₂.isAdelicLieCompactSubmodule_twist x sV hsm
  have qV : ∀ a ∈ tw x V, FormC om' a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨DeterminantTwist₂.pre_mulFn_absDetPow x (hp b hb).1, DeterminantTwist₂.csp_mulFn_cx x (hp b hb).2, hom' _ ⟨b, hb, rfl⟩⟩
  obtain ⟨μ, D, hPD⟩ := C.pd
  obtain ⟨w', hw'⟩ : ∃ w' : Y → Fa K n, w' = fun y => mulFn (DeterminantTwist₂.cx x) (w y) := ⟨_, rfl⟩
  have mw : ∀ y, w' y ∈ tw x V := fun y => by
    rw [hw']
    exact Submodule.mem_map_of_mem (wV y)
  have kf' : IsCompactFiniteFamily w' := hw' ▸ isCompactFiniteFamily_twist x kf
  have cas : IsCasimirFiniteFamily w' := hw' ▸ zy K n hn Y w zp x
  have hfin := ub K n hn (tw x V) μ D hPD sV' (fun a h => ⟨(qV a h).cm hu', (qV a h).1.toFin'⟩) ⟨om', hom', hu'⟩
    Y w' mw kf' cas
  obtain ⟨S, hS⟩ : ∃ S : Finset (Cusp K (Fin n)), S = hfin.toFinset := ⟨_, rfl⟩
  have mS : ∀ {π}, π ∈ S ↔ ∃ y, PairsWithCuspidal (w' y) π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D (w' y) ψ ≠ 0 := fun {π} => by
    rw [hS, Set.Finite.mem_toFinset]
    rfl
  have prS : ∀ π ∈ S, ∃ a : Fa K n, a ≠ 0 ∧ (∀ z g, a (scA z * g) = om'.χ z * a g) ∧ PairsWithCuspidal a π μ D := fun π h => by
    obtain ⟨y, p, ψ, hψ, ne⟩ := mS.1 h
    exact ⟨w' y, fun e => ne (e ▸ End.innerProduct_zero_left ψ), hom' _ (mw y), p⟩
  have ccS : ∀ π ∈ S, ∀ φ ∈ fin π, ∀ z g, φ (scA z * g) = om'.χ z * φ g := fun π h => by
    obtain ⟨y, p, ψ, hψ, ne⟩ := mS.1 h
    exact cc_fin hn C hPD ((qV _ (mw y)).cm hu') (hom' _ (mw y)) p hψ ne
  have d4' : ∀ π : Cusp K (Fin n), ∃ T : Fa K n →ₗ[ℂ] Fa K n, π ∈ S → Eqv (tw x V) T ∧
      ∀ f ∈ tw x V, T f ∈ π.fin ∧ ∀ ψ ∈ π.fin, ipK μ D (T f) ψ = ipK μ D f ψ := fun π => by
    by_cases h : π ∈ S
    · obtain ⟨a, a0, ac, ap⟩ := prS π h
      obtain ⟨T, e, t⟩ := C.d4 (tw x V) π μ D sV' fun b hb =>
        ⟨(qV b hb).cm hu', (qV b hb).1.toFin', pairable_of_same_centralCharacter ac (qV b hb).2.2 a0 ap⟩
      exact ⟨T, fun _ => ⟨e, t⟩⟩
    · exact ⟨0, fun c => absurd c h⟩
  choose T hT using d4'
  have dec : ∀ y, w' y = ∑ π ∈ S, T π (w' y) := fun y =>
    dec_sum hn C hPD hu' S T (qV _ (mw y)) (fun π h => ⟨prS π h, ccS π h⟩) (fun π h => (hT π h).2 _ (mw y))
      fun π' p h ψ hψ => by_contra fun c => h (mS.2 ⟨y, p, ψ, hψ, c⟩)
  obtain ⟨T₀, fd, tc⟩ := coef kf'
  choose W hW using fun π : Cusp K (Fin n) => (IsobaricSumTheory.big_main IsobaricSumTheory.bas_main K n hn π).2.2 T₀ fd
  have inW : ∀ π ∈ S, ∀ y, T π (w' y) ∈ W π := fun π h y =>
    (hW π).2.2 _ ((hT π h).2 _ (mw y)).1.1 fun a =>
      tc (T π) (fun k hk y => map_rightTranslate_of_equivariant sV' (hT π h).1 (mw y) hk) y a
  have fd' : ∀ i : S, FiniteDimensional ℂ (W i.1) := fun i => (hW i.1).1
  refine ⟨tw (-x) (⨆ i : S, W i.1), ?_, by unfold tw; infer_instance, fun y => ?_⟩
  · refine Submodule.map_le_iff_le_comap.2 (iSup_le fun i a ha => ?_)
    have m : a ∈ fin i.1 := (CasimirEstimates.mem_fin hn).2 ((hW i.1).2.1 ha)
    have e : mulFn (DeterminantTwist₂.cx (-x)) a ∈ tw (-x) (fin i.1) := Submodule.mem_map_of_mem m
    rw [← (u1 K n hn i.1).2.2.2.2 (-x)] at e
    exact (le_iSup (fun π : Cusp K (Fin n) => fin π) _) e
  · have e : w y = mulFn (DeterminantTwist₂.cx (-x)) (w' y) := by
      rw [hw']
      exact (DeterminantTwist₂.mulFn_cx_neg_mulFn_cx x (w y)).symm
    rw [e]
    refine Submodule.mem_map_of_mem ?_
    rw [dec y]
    exact Submodule.sum_mem _ fun π h => Submodule.mem_iSup_of_mem (⟨π, h⟩ : S) (inW π h y)
end AutomorphicRepComparison.V
end
end
