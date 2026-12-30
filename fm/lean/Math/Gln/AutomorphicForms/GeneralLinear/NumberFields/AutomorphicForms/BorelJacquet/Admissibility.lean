import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.SmoothVectorModule
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

theorem BorelJacquetAdmissibility.agree {A : Type} [AddCommGroup A] [Module ℂ A] {F : Submodule ℂ A} {T T' : Module.End ℂ A} (h : ∀ x ∈ F, T x = T' x ∧ T x ∈ F)
    (q : Polynomial ℂ) : ∀ x ∈ F, Polynomial.aeval T q x = Polynomial.aeval T' q x := by
  induction q using Polynomial.induction_on with
  | C c => simp
  | add p q hp hq => intro x m; simp [hp x m, hq x m]
  | monomial i c hi =>
    intro x m
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval T'), Polynomial.aeval_X, Polynomial.aeval_X, Module.End.mul_apply,
      Module.End.mul_apply, hi _ (h x m).2, (h x m).1]

theorem borelJacquet_admissibility (b : Base η μ U J) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h4 : St_env e) (h5 : St_fin e) (h10 : ApproximateIdentityExists n η) (h12 : SmoothVectorSpaceProperties η U J) (h13 : St_rel η e) (h14 : St_hc η e) (h15 : St_den η U J) :
    St_adm η e := by
  intro π d ρ
  obtain ⟨s⟩ := nonempty_smoothVectorModule h3 h12
  obtain ⟨w, w0, -⟩ := (b.ex.2.1.irreducible.2 _).2 ⟨π, rfl⟩
  let F := (space η J π).comap (s.j J)
  have cc : ∀ x : s.S, IsSmoothWithLevel x.1 := fun x => (h12.2 _ (s.ss x)).1
  obtain ⟨x, M', p', hp', v, mx, x0⟩ : ∃ (x : s.S) (M : _) (p : _), p ≠ 0 ∧ x ∈ s.V e M p ∧ x ∈ F ∧ x ≠ 0 := by
    by_contra! c
    refine w0 ((Submodule.eq_bot_iff _).2 fun ξ m => closure_minimal (t := {0}) ?_ isClosed_singleton (h15 _ w ξ m))
    rintro _ ⟨φ, ⟨a, m⟩, rfl⟩
    obtain ⟨M, p, hp, v⟩ := (h14.1 φ).1 a
    lift φ to s.S using (s.mem φ).2 v.1
    rw [c φ M p hp ((s.mem_V φ).2 v) m]
    exact map_zero J
  have cO : Commute (s.L e) (s.O e) := by
    have : ∀ X, Commute (s.d X) (s.O e) := fun X => LinearMap.ext fun x => Subtype.ext (by
      rw [Module.End.mul_apply, Module.End.mul_apply, s.hd, s.hO, s.hO, s.hd]
      exact ((h4 _ (cc x)).2.2.1 X).1.symm)
    exact Commute.sum_left _ _ _ fun i _ => (this _).mul_left (this _)
  have OF : ∀ x ∈ F, s.O e x ∈ F := s.two (s.sub_d h12 w) _ _
  have := s.fin h13 M' hp'
  have : FiniteDimensional ℂ ↥(s.V e M' p' ⊓ F) := Submodule.finiteDimensional_inf_left _ _
  have : Nontrivial ↥(s.V e M' p' ⊓ F) := ⟨⟨x, v, mx⟩, 0, fun c => x0 (congrArg Subtype.val c)⟩
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((s.O e).restrict (p := s.V e M' p' ⊓ F) fun x m =>
    ⟨s.V_of cO (s.two (s.lev_d h3 M') _ _) x m.1, OF x m.2⟩)
  obtain ⟨⟨φ₀, m₀⟩, hv⟩ := hl.exists_hasEigenvector
  have e0 : s.O e φ₀ = l • φ₀ := congrArg Subtype.val hv.apply_eq_smul
  have n0 : φ₀.1 ≠ 0 := fun c => hv.2 (Subtype.ext (Subtype.ext c))
  obtain ⟨c0, j0⟩ := (h12.2 _ (s.ss φ₀)).2.2.1 n0
  have re : conj l = l := by
    have := s.symO h12 he φ₀ φ₀
    rw [e0, map_smul, inner_smul_left, inner_smul_right] at this
    exact (mul_right_cancel₀ (inner_self_ne_zero.2 j0) this).symm
  have sp := (b.vec.2 π _ ((b.ex.2.2 π _ c0 (s.ss φ₀).2.2.1).1 m₀.2)).2
  have sca : ∀ x ∈ F, s.O e x = l • x := fun x m => by
    have m' : s.j J (s.O e x - l • x) ∈ space η J π := F.sub_mem (OF x m) (F.smul_mem l m)
    have : Spectrum.cyc J φ₀.1 ≤ (ℂ ∙ s.j J (s.O e x - l • x))ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)) (Submodule.isClosed_orthogonal _)
      rintro _ ⟨_, rfl, y, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      have a : s.O e (s.t y φ₀) = l • s.t y φ₀ := by
        rw [← map_smul, ← e0]
        exact Subtype.ext (by rw [s.hO, s.ht, s.ht, s.hO]; exact ((h4 _ (cc φ₀)).2.2.2 y).1)
      change ⟪_, J (R y φ₀.1)⟫_ℂ = 0
      rw [← s.ht]
      change ⟪_, s.j J (s.t y φ₀)⟫_ℂ = 0
      rw [map_sub, inner_sub_left, ← s.symO h12 he, a, map_smul, map_smul, inner_smul_left, inner_smul_right, re, sub_self]
    exact sub_eq_zero.1 (s.inj h12 (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (this (sp ▸ m')))))
  obtain ⟨q, hq, kq⟩ := h5.1 d ρ
  have hp : q.comp (Polynomial.C 2 * (Polynomial.X - Polynomial.C l)) ≠ 0 := fun c => by
    rcases Polynomial.comp_eq_zero_iff.1 c with c | ⟨-, c⟩
    · exact hq c
    · simpa using congrArg (Polynomial.coeff · 1) c
  refine ⟨_, hp, fun M φ m lv ty => ?_⟩
  obtain ⟨β, g, -, t⟩ := h10
  have c : IsCuspForm φ := ((b.vec.2 π φ m).1 ▸ m : φ ∈ MultOne.generatedCuspForms φ).1
  have z := π.2 φ m
  refine closedP (h13 M _ hp).1 (h13 M _ hp).2.1 (fun i => ?_) (t φ c.cont).1
  obtain ⟨a1, a2, a3⟩ := (g i).smooth φ c.cont
  have ss : IsSmoothBoundedCuspidalVector η (rightConvolution₆ (β i) φ) := by
    obtain ⟨u, rfl⟩ := MultOne.exists_boundedContinuous_coe_eq c
    obtain ⟨u', e1, e2, -⟩ := (g i).bc u
    exact ⟨a1.2, a2 ((adelicAnalysis_cusp_holds k n _).1 c), a3 z, u', e1, e2⟩
  let y : s.S := ⟨_, (s.mem _).2 ss⟩
  have my : y ∈ F := b.smooth w (b.form c z) (g i).cc.1 ((b.ex.2.2 π φ c z).2 m)
  refine (s.mem_V y).1 ⟨(g i).lev lv, ?_⟩
  change Polynomial.aeval (s.L e) _ y = 0
  rw [Polynomial.aeval_comp, ← BorelJacquetAdmissibility.agree (T := s.K e) (fun x m => ⟨?_, s.two (s.sub_d h12 w) _ _ x m⟩) q y my]
  · exact Subtype.ext ((pl_coe_eq_aeval _ (s.hK e) q y).symm.trans (kq _ a1 ((g i).ty c.cont ty)))
  · have : s.L e x = s.O e x + (2⁻¹ : ℂ) • s.K e x := Subtype.ext (by
      rw [Submodule.coe_add, Submodule.coe_smul, s.hL, s.hO, s.hK]; exact (h4 _ (cc x)).1)
    simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Module.End.mul_apply, LinearMap.sub_apply,
      Module.algebraMap_end_apply, this, sca x m]
    module
end GeneralLinearForms.BorelJacquet
