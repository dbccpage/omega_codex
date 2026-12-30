import Gln.AbelianVarieties.ThetaFunctions.Assembly.All

namespace ThetaBound

open Matrix Five TorusPolarisation TorusPolarisation.T ThetaAlgebraization AnalyticThetaSeries.K ConjugateThetaModels ConjugateThetaModels.J ConjugateThetaModels.J.Ba ThetaUniformization ThetaUniformization.UniformizationLemmas
open PeriodLatticeBasis (bs basis_mem_standardLattice sb)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : Fld} {e : Qb →+* ℂ}

private theorem exists_hermitian {A : Type} [AddCommGroup A] {j : V (Fin g) →+ A} {σ : RingAut ℂ}
    {φ : Five.Fix (e '' K) →* Module.End ℤ A} (h : TorusGaloisAction Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
      (∀ a b, B a b = (hf H (per Ω a) (per Ω b)).im) ∧ Ba.Int j B ∧ ActsOnTorsionPairing j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_equiv
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : Lat Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := HermitianQuadraticFactor.exists_eq_lat_of_mem_standardLattice (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (lat l) = 0 ↔ ‖P.symm (P (lat l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (bs g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (bs g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (basis_mem_standardLattice i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, fx hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have mn {z a} : (z, a) ∈ G ↔ φ ⟨σ, fx hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : IsConjugateTorusGraph Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (exists_conjugatesPoint h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (exists_conjugatesPoint h hσ a).1.elim fun a' k => ⟨P a', mn.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [mn, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [mn, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.hol ⟨σ, fx hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, tf, -, q2, q3⟩ := cg.quad
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (hf H (P a) (P b)).im)
    (fun _ _ _ => by simp [hf, mulVec_add]) (fun _ _ _ => by simp [hf, mulVec_smul])
    (fun _ _ _ => by simp [hf]) fun _ _ _ => by simp [hf]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := q2 0 0 G.zero_mem
    exact (adn_two_vec_four_of_sg h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : Ba.Int j A := fun a ha b hb => (ThetaFunctionalEquation.pos tf lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (ThetaFunctionalEquation.pos tf lt t0).1, fun a b => hP ▸ rfl, int, actsOnTorsionPairing_of_levels hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := q3 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨fx hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def CarriesPairing {A : AbVar K} (j : V (Fin g) →+ Cx A e) (γ : Gal K) (σ : RingAut ℂ)
    (B : V (Fin g) → V (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : ThetaGeometricPoints.Geo A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 → ThetaGeometricPoints.AdditiveValuedPoints.map A e rfl P = j a →
    ThetaGeometricPoints.AdditiveValuedPoints.map A e rfl Q = j b → ThetaGeometricPoints.AdditiveValuedPoints.map A e rfl (γ • P) = j a' → ThetaGeometricPoints.AdditiveValuedPoints.map A e rfl (γ • Q) = j b' →
      σ (ex (16 * sym a b) ^ (2 * n)) = ex (B a' b') ^ (2 * n)

open CategoryTheory in
theorem exists_conjugate_pairing [NumberField K] {A : AbVar K} {j : V (Fin g) →+ Cx A e} (t : Tr A Ω j) (γ : Gal K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
        (∀ a b, B a b = (hf H (per Ω a) (per Ω b)).im) ∧ Ba.Int j B ∧ CarriesPairing j γ σ fun a b => B a b) ∧
      ((∀ P : ThetaGeometricPoints.Geo A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        CarriesPairing j γ σ fun a b => 16 * sym a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := ThetaGeometricPoints.AdditiveValuedPoints.map A (i := algebraMap K Qb) e rfl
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
  have ga : J.TorusGaloisAction Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.onto _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := ThetaGeometricPoints.exists_open P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_galois_restriction_ringAut e (fx σ)
      rw [gl σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.hl (fx σ)⟩
  obtain ⟨σ, hσ⟩ := exists_ringAut_extending_embedding e γ.1
  have fm : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : ActsOnTorsionPairing j φ B σ) : CarriesPairing j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨Ba.fx fm, by rw [← ha, ← ha']; exact gl _ γ hσ P⟩ ⟨Ba.fx fm, by rw [← hb, ← hb']; exact gl _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := exists_hermitian ga fm
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i => key (preserves_form_of_fixes_eight_torsion ga ⟨σ, Ba.fx fm⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, gl _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end ThetaBound
