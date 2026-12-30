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

open GeneralLinearForms.Proofs₂.NearIdentityTestVectors in
theorem BorelJacquetSplitting.conj {M : (Ad k)ˣ} {y z : G k n} (hy : InMax y) (h : Near Set.univ 0 M z) : Near Set.univ 0 M (y⁻¹ * z * y) :=
  ⟨by simp [infinite_component_eq_one_of_near_zero h], fun v e => absurd trivial e, fun v => by
    have o := ((adelicAnalysis_aux_three_holds k n).ko v _).1 (hy.2 v)
    rw [map_mul, map_mul, map_inv, show ((gv v y)⁻¹ * gv v z * gv v y).val - 1 = ((gv v y)⁻¹).val * ((gv v z).val - 1) * (gv v y).val by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]]
    refine ⟨mul_mem (mul_mem (inv_mem (hy.2 v)) (h.2.2 v).1) (hy.2 v), ?_⟩
    have := mb.mul (mb.mul (fun a b => (o a b).2) (h.2.2 v).2) fun a b => (o a b).1
    rw [one_mul, mul_one] at this
    exact this⟩

theorem borelJacquet_splitting (b : Base η μ U J) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h4 : St_env e) (h12 : SmoothVectorSpaceProperties η U J) (h13 : St_rel η e) (h14 : St_hc η e) :
    St_spl η J := by
  intro N φ hN hφ
  obtain ⟨s⟩ := nonempty_smoothVectorModule h3 h12
  obtain ⟨M, p, hp, v⟩ := (h14.1 φ).1 hφ
  lift φ to s.S using (s.mem φ).2 v.1
  let N' := N.comap s.S.subtype
  have Nd : ∀ X, ∀ φ ∈ N', s.d X φ ∈ N' := fun X φ m => by
    change (s.d X φ).1 ∈ N
    rw [s.hd]; exact (hN _ m).2.1 X
  have fin : ∀ M, ∀ p ≠ 0, FiniteDimensional ℂ ↥(N' ⊓ s.V e M p) := fun M p hp =>
    have := s.fin h13 M hp
    Submodule.finiteDimensional_inf_right _ _
  have := fin M p hp
  obtain ⟨φ₁, h1⟩ := SmoothVectorModule.ex (s.j J) (N' ⊓ s.V e M p) φ
  refine ⟨φ₁.1, h1.1.1, ?_⟩
  rintro _ ⟨ψ, m, rfl⟩
  obtain ⟨M', q, hq, v'⟩ := (h14.1 ψ).1 (hN ψ m).1
  lift ψ to s.S using (s.mem ψ).2 v'.1
  have := fin M' q hq
  have v2 : φ - φ₁ ∈ s.V e M p := (s.V e M p).sub_mem ((s.mem_V φ).2 v) h1.1.2
  obtain ⟨χ, hχ⟩ := SmoothVectorModule.ex (s.j J) (N' ⊓ s.V e M' q) (φ - φ₁)
  have keep : ∀ y, InMax y → ∀ x ∈ N' ⊓ s.V e M' q, s.t y x ∈ N' ⊓ s.V e M' q := fun y hy x m => by
    refine ⟨?_, s.V_of (LinearMap.ext fun x => Subtype.ext ?_) (fun x m z g hz => ?_) x m.2⟩
    · change (s.t y x).1 ∈ N
      rw [s.ht]; exact (hN _ m.1).2.2 y hy.1
    · rw [Module.End.mul_apply, Module.End.mul_apply, s.hL, s.ht, s.ht, s.hL]
      exact ((h4 _ (h12.2 _ (s.ss x)).1).2.2.2 y).2 hy.1
    · rw [s.ht]
      have := m _ (g * y) (BorelJacquetSplitting.conj hy hz)
      simpa only [R, mul_assoc, mul_inv_cancel_left] using this
  have mχ : χ ∈ s.V e M p := by
    refine ⟨fun y g hy => ?_, s.inj h12 ?_⟩
    · have a := hχ.map (T := s.t y) (T' := s.t y⁻¹) (fun x x' => by
        rw [s.jt h12, s.jt h12, ← (U y).inner_map_map (U y⁻¹ _), Spectrum.MultiplicityOneHilbertSums.cancel])
        (keep y (inMax_near hy)) (keep _ (inMax_near (Proofs₂.NearIdentityTestVectors.near_inv (adelicAnalysis_aux_three_holds k n) hy)))
      rw [show s.t y (φ - φ₁) = φ - φ₁ from Subtype.ext ((s.ht _ _).trans (funext fun g => v2.1 y g hy))] at a
      have c : s.t y χ = χ := sub_eq_zero.1 (s.inj h12 (by rw [map_sub, a.uniq hχ, sub_self]))
      exact congrFun ((s.ht y χ).symm.trans (congrArg Subtype.val c)) g
    · have a := hχ.aeval (s.inner_laplacian_symm h12 (e := e)) (F := N' ⊓ s.V e M' q) (fun x m => ⟨s.two Nd e e x m.1, s.V_of (Commute.refl _) (s.two (s.lev_d h3 M') e e) x m.2⟩) p
      rw [show Polynomial.aeval (s.L e) p (φ - φ₁) = 0 from v2.2] at a
      exact (a.uniq ⟨zero_mem _, fun f _ => by simp⟩).trans (map_zero _)
  have z : s.j J χ = 0 := by
    have a := hχ.2 χ hχ.1
    rw [map_sub _ _ χ, inner_sub_right, h1.2 χ ⟨hχ.1.1, mχ⟩, zero_sub, neg_eq_zero] at a
    exact inner_self_eq_zero.1 a
  have a := hχ.2 ψ ⟨m, (s.mem_V ψ).2 v'⟩
  rwa [map_sub _ _ χ, z, sub_zero] at a
end GeneralLinearForms.BorelJacquet
