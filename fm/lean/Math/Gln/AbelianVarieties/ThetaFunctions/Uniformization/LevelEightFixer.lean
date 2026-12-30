import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Multiplication
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Main
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.OpenStabilizer
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.ComplexTorus
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.GaloisActionPart01

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A B C : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A}

variable (ε A) in
def FixesLevelEight (γ : Gal K) : Prop := (∀ P : ThetaGeometricPoints.Geo A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def ConjugateThetaIsSection (γ : Gal K) : Prop := ∃ F, Hol X.Ω 1 F ∧ (∀ l, π l = 0 → tr 1 (re (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (re (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (sy a b)) = ε (sy (U a) (U b))

open CategoryTheory in
theorem QuotientThetaModel.wk [NumberField K] (h : QuotientThetaModel A X π) {γ : Gal K} (f : FixesLevelEight A ε γ) : ConjugateThetaIsSection X π γ := by
  obtain ⟨j, t, hπ⟩ := h.an
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := ThetaGeometricPoints.AdditiveValuedPoints.map A (i := algebraMap K Qb) e rfl
  replace hπ : ∀ a, io (π a) = j (re a) := hπ
  have inj : Function.Injective io := ThetaGeometricPoints.ptMap_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : Cx A e} (q : n • y = 0) : ∃ P, io P = y :=
    ThetaGeometricPoints.exists_of_torsion (ThetaGeometricPoints.torsionCount_of mult) rfl z q
  have fx (σ : Five.Fix (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : Five.Fix (e '' K) →* Module.End ℤ (Cx A e) :=
    { toFun σ := (cj A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => ThetaGeometricPoints.AdditiveValuedPoints.ext (by
        change ThetaGeometricPoints.specMap (RingHom.id ℂ) ≫ P.mor = _
        simp [ThetaGeometricPoints.specMap])
      map_mul' σ τ := LinearMap.ext fun P => ThetaGeometricPoints.AdditiveValuedPoints.ext (by
        change ThetaGeometricPoints.specMap ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.mor =
          ThetaGeometricPoints.specMap (σ.1 : ℂ →+* ℂ) ≫ ThetaGeometricPoints.specMap (τ.1 : ℂ →+* ℂ) ≫ P.mor
        simp [ThetaGeometricPoints.specMap]) }
  have gl (σ : Five.Fix (e '' K)) (ν : Gal K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := ThetaGeometricPoints.AdditiveValuedPoints.ext (by
    change ThetaGeometricPoints.specMap (σ.1 : ℂ →+* ℂ) ≫ ThetaGeometricPoints.specMap e ≫ _ =
      ThetaGeometricPoints.specMap e ≫ ThetaGeometricPoints.specMap (ν.1 : Qb →+* Qb) ≫ _
    rw [← Category.assoc, ← Category.assoc, ThetaGeometricPoints.StructureMorphism.specMap_comp, ThetaGeometricPoints.StructureMorphism.specMap_comp]
    congr 2
    exact RingHom.ext q)
  have ga : J.TorusGaloisAction X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.onto _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := ThetaGeometricPoints.exists_open P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_galois_restriction_ringAut e (fx σ)
      rw [gl σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.hl (fx σ)⟩
  obtain ⟨σ, hσ⟩ := exists_ringAut_extending_embedding e γ.1
  have fm : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := preserves_form_of_fixes_eight_torsion ga ⟨σ, J.Ba.fx fm⟩ (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, gl _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.md.ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := J.Ba.conj ga fm
  obtain rfl := J.Ba.actsOnTorsionPairing_unique ga fm (J.Ba.actsOnTorsionPairing_of_levels fm a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N N0 => ?_⟩
  · rw [re_nsmul_rationalVector, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • re a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← re_nsmul_rationalVector, ← hπ, ha, map_zero]
  have l2 : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := exists_rat_restriction_of_mapsTo_lattice (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (l2 _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, re (((m : ℚ)⁻¹ • U₁) a) = U (re a) := fun a => by
    rw [LinearMap.smul_apply, re_smul, v₁, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.md.sg.Th_ne
    (X.md.sg.hol.continuous.ext_on dense_isRat continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := WAll.re_rat hx
      exact (X.md.th a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (re a) (l2 _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← re_nsmul_rationalVector, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (gl _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.md.th, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [PeriodLatticeBasis.sb, LinearMap.mk₂_apply] at this
    simp only [map_smul, ThetaTorsionValues.sym_smul_left, ThetaTorsionValues.sym_smul_right] at this
    rw [← hσ, X.md.ex, X.md.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← sym_re_re_eq_sy,
      ← sym_re_re_eq_sy, v, v]
    convert this using 3 <;> push_cast <;> ring

end ThetaUniformization.UniformizationLemmas

end
