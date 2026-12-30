import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearTrace.TensorPowerOverDeterminant

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc IsNaturalTensorDerivation IsInducedOperator)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q}
theorem j1_sl {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] (m : Basis ι R M) {s : R →+* R} (α : M →ₛₗ[s] M) (v i) :
    m.repr (α v) i = ∑ j, m.repr (α (m j)) i * s (m.repr v j) := by
  conv_lhs => rw [← m.sum_repr v]
  simp only [map_sum, LinearMap.map_smulₛₗ, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem j1_co (hO : IsOpenCharacteristicSubgroup O) {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R] [Module.Finite ℚ_[p] R] [TopologicalSpace R] [IsModuleTopology ℚ_[p] R] (χ : O →* R) (σ : X.E →* (R ≃ₐ[ℚ_[p]] R))
    (cs : ∀ a, Continuous (σ · a)) (hs : ∀ e (y z : O), z = X.κ e y → σ e (χ y) = χ z) (sp : Submodule.span ℚ_[p] (Set.range χ) = ⊤) [Module.Free R (TwistedFirstCohomology χ)] [Module.Finite R (TwistedFirstCohomology χ)] :
    ∃ (r : ℕ) (D : X.E → Matrix (Fin r → Fin r) (Fin r → Fin r) R), D 1 = 1 ∧ (∀ e f, D (e * f) = D e * (D f).map (σ e)) ∧ Continuous D ∧ (∀ e, ∀ q ∈ O, X.κ e = MulAut.conj q → σ e = 1 ∧ D e = 1) ∧
      ∀ e (k : O → O), (∀ y, (k y : X.Q) = X.κ e y) → (∀ y, χ (k y) = χ y) → σ e⁻¹ = 1 ∧ ∃ A, IsActionOnCohomology χ k A ∧ IsUnit (LinearMap.det A) ∧
        (D e⁻¹).trace * LinearMap.det A = LinearMap.trace _ _ A ^ finrank R (TwistedFirstCohomology χ) := by
  have := IsModuleTopology.isTopologicalRing ℚ_[p] R
  let b := finBasis ℚ_[p] R
  have : T2Space R := .of_injective_continuous b.equivFun.injective (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)
  let κ (e : X.E) : O →* O := ((X.κ e).toMonoidHom.comp O.subtype).codRestrict O fun y => hO.2 _ (continuous_frame_action e) _ y.2
  have ck : Continuous fun t : X.E × O => κ t.1 t.2 := (X.con.2.2.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _
  have hk (e y) : σ e (χ (κ e⁻¹ y)) = χ y := hs _ _ _ (show y.1 = X.κ e (X.κ e⁻¹ y) by simp)
  have s1 (e) (h : ∀ y, χ (κ e⁻¹ y) = χ y) : σ e = 1 := AlgEquiv.toLinearMap_injective (LinearMap.ext_on_range sp fun y => (congrArg (σ e) (h y).symm).trans (hk e y))
  let a (e : X.E) : ContinuousTwistedCocycles χ →ₛₗ[(σ e : R →+* R)] ContinuousTwistedCocycles χ :=
    { toFun c := ⟨fun y => σ e (c.1 (κ e⁻¹ y)), Submodule.subset_span ⟨continuous_action_comp σ b cs continuous_const ((continuous_and_cocycle_of_mem_twistedCocycles c.2).1.comp (ck.comp (.prodMk_right _))), fun u v => by
        simp only [map_mul, (continuous_and_cocycle_of_mem_twistedCocycles c.2).2, map_add, hk]⟩⟩
      map_add' c d := Subtype.ext (funext fun y => map_add (σ e) _ _)
      map_smul' s c := Subtype.ext (funext fun y => map_mul (σ e) _ _) }
  have mB (c : ContinuousTwistedCocycles χ) : c ∈ (TwistedCoboundaries χ).submoduleOf (ContinuousTwistedCocycles χ) ↔ ∃ s, ∀ y, s * (χ y - 1) = c.1 y := Submodule.mem_span_singleton.trans (exists_congr fun _ => funext_iff)
  obtain ⟨α, hα⟩ : ∃ α : ∀ e, TwistedFirstCohomology χ →ₛₗ[(σ e : R →+* R)] TwistedFirstCohomology χ, ∀ e c, α e (Submodule.Quotient.mk c) = Submodule.Quotient.mk (a e c) :=
    ⟨fun e => Submodule.mapQ _ _ (a e) fun c m => by
      obtain ⟨s, h⟩ := (mB c).1 m
      exact (mB _).2 ⟨σ e s, fun y => show _ = σ e (c.1 _) by rw [← h, map_mul, map_sub, hk, map_one]⟩, fun _ _ => rfl⟩
  let m := finBasis R (TwistedFirstCohomology χ)
  let C (e) : Matrix _ _ R := of fun i j => m.repr (α e (m j)) i
  have hC (e v i) : m.repr (α e v) i = ∑ j, C e i j * σ e (m.repr v j) := j1_sl m (α e) v i
  have cm (e f) : C (e * f) = C e * (C f).map (σ e) := by
    ext i j
    refine Eq.trans (congrArg (m.repr · i) ?_) (hC e (α f (m j)) i)
    obtain ⟨c, h⟩ := Submodule.Quotient.mk_surjective _ (m j)
    rw [← h, hα, hα, hα]
    refine congrArg _ (Subtype.ext (funext fun y => ?_))
    change σ _ (c.1 (κ _ y)) = σ e (σ f (c.1 (κ _ (κ _ y))))
    rw [map_mul, show κ (e * f)⁻¹ y = κ f⁻¹ (κ e⁻¹ y) from Subtype.ext (show X.κ _ _ = X.κ _ (X.κ _ _) by rw [_root_.mul_inv_rev, map_mul]; rfl)]; rfl
  have inn (e) (q : O) (h : X.κ e = MulAut.conj q.1) : σ e = 1 ∧ C e = χ q⁻¹ • 1 := by
    have k (y) : κ e⁻¹ y = q⁻¹ * y * q := Subtype.ext (show X.κ e⁻¹ y = _ by rw [map_inv, h]; rfl)
    have i1 : χ q⁻¹ * χ q = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have s := s1 e fun y => by rw [k, map_mul, map_mul, mul_right_comm, i1, one_mul]
    refine ⟨s, Matrix.ext fun i j => Eq.trans (congrArg (m.repr · i) (?_ : _ = χ q⁻¹ • m j)) (by simp [one_apply, Finsupp.single_apply, eq_comm])⟩
    obtain ⟨c, h⟩ := Submodule.Quotient.mk_surjective _ (m j)
    rw [← h, hα, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    refine (mB _).2 ⟨χ q⁻¹ * c.1 q, fun y => show _ = σ e (c.1 (κ _ y)) - χ q⁻¹ * c.1 y from ?_⟩
    have z := (continuous_and_cocycle_of_mem_twistedCocycles c.2).2
    have z1 := z 1 1
    have z2 := z q⁻¹ q
    rw [mul_one, map_one, one_mul, left_eq_add] at z1
    rw [inv_mul_cancel, z1] at z2
    rw [s, k, AlgEquiv.one_apply, z, z, map_mul]
    linear_combination z2
  have c1 : C 1 = 1 := by simpa using (inn 1 1 (by simp)).2
  have cc : Continuous C := continuous_matrix fun i j => by
    have : Module.Finite R ((TwistedCoboundaries χ).submoduleOf (ContinuousTwistedCocycles χ)) := by
      have : IsNoetherianRing R := isNoetherian_of_tower ℚ_[p] inferInstance
      have : Module.Finite R (TwistedCoboundaries χ) := Module.Finite.span_of_finite _ (Set.finite_singleton _)
      exact .of_injective (((ContinuousTwistedCocycles χ).subtype.domRestrict _).codRestrict (TwistedCoboundaries χ) fun c => c.2) fun u v h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    have : Module.Finite R (ContinuousTwistedCocycles χ) := Module.Finite.of_submodule_quotient ((TwistedCoboundaries χ).submoduleOf (ContinuousTwistedCocycles χ))
    have : Module.Finite ℚ_[p] (ContinuousTwistedCocycles χ) := .trans R _
    have : ContinuousSMul ℚ_[p] (ContinuousTwistedCocycles χ) := ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
    obtain ⟨c, h⟩ := Submodule.Quotient.mk_surjective _ (m j)
    simp only [C, of_apply, ← h, hα]
    exact (((m.coord i).comp (Submodule.mkQ _)).restrictScalars ℚ_[p]).continuous_of_finiteDimensional.comp (f := (a · c))
      ((continuous_pi fun y => continuous_action_comp σ b cs continuous_id ((continuous_and_cocycle_of_mem_twistedCocycles c.2).1.comp (ck.comp (continuous_inv.prodMk continuous_const)))).subtype_mk _)
  obtain ⟨d1, d2⟩ := exists_tensorPower_div_det σ C c1 cm (fun e => of fun u v => _) fun _ _ _ => rfl
  refine ⟨_, _, (d2 1).1 1 (by simp [c1]), d1, continuous_matrix fun u v => (continuous_action_comp σ b cs continuous_id (cc.comp continuous_inv).matrix_det).mul (continuous_finsetProd _ fun i _ => cc.matrix_elem _ _),
    fun e q hq h => ⟨(inn e ⟨q, hq⟩ h).1, (d2 e).1 _ (inn e ⟨q, hq⟩ h).2⟩, fun e k h1 h2 => ?_⟩
  obtain rfl : k = κ e⁻¹⁻¹ := funext fun y => Subtype.ext (by rw [inv_inv]; exact h1 y)
  have s := s1 _ h2
  refine ⟨s, toLin m m (C e⁻¹), fun c => ⟨a e⁻¹ c, funext fun y => show σ _ _ = _ by rw [s]; rfl, m.repr.injective (Finsupp.ext fun i => ?_)⟩, ?_⟩
  · rw [← hα, hC, repr_toLin, s]; rfl
  · rw [LinearMap.det_toLin, trace_toLin_eq]
    exact (d2 _).2
end ProPGrothendieck.IR
