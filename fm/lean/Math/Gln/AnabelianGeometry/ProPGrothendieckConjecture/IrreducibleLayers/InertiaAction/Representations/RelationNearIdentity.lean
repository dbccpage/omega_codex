import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Module
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ]
theorem exists_global_module_of_relation_near_one {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Γ →* Matrix ι ι ℚ_[p]) (c : Continuous ρ) (L : (ι → ℚ_[p]) →ₗ[ℚ_[p]] ℂ_[p]) (v : ι → ℚ_[p]) (h : ∀ᶠ e in 𝓝 1, L (ρ e *ᵥ v) = 0) :
    ∃ (m : ℕ) (r : Γ →* Matrix (Fin m) (Fin m) ℚ_[p]) (A : Matrix ι (Fin m) ℚ_[p]) (w : _), Continuous r ∧ (∀ᶠ e in 𝓝 1, A * r e = ρ e * A) ∧ A *ᵥ w = v ∧ ∀ j, L (fun i => A i j) = 0 := by
  classical
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 h)
  have := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have := QuotientGroup.discreteTopology U.isOpen
  let R : Γ →* End ℚ_[p] (Γ ⧸ U.toSubgroup → ι → ℚ_[p]) := ⟨⟨fun e => LinearMap.pi fun q => toLin' (ρ e) ∘ₗ LinearMap.proj ((e : Γ ⧸ U.toSubgroup)⁻¹ * q), by ext; simp⟩, fun a b => by ext; simp [mul_assoc]⟩
  have hR : ∀ e x q, R e x q = ρ e *ᵥ x ((e : Γ ⧸ U.toSubgroup)⁻¹ * q) := fun _ _ _ => rfl
  let W := ⨅ γ, LinearMap.ker (L ∘ₗ LinearMap.proj 1 ∘ₗ R γ)
  have hW : ∀ x, x ∈ W ↔ ∀ γ, L (R γ x 1) = 0 := fun x => Submodule.mem_iInf _
  have st : ∀ e, ∀ x ∈ W, R e x ∈ W := fun e x m => (hW _).2 fun γ => by rw [← End.mul_apply, ← map_mul]; exact (hW _).1 m _
  let r : Γ →* End ℚ_[p] W := ⟨⟨fun e => (R e).restrict (st e), by ext; simp⟩, fun a b => by ext; simp⟩
  let b := finBasis ℚ_[p] W
  let a : W →ₗ[ℚ_[p]] ι → ℚ_[p] := LinearMap.proj 1 ∘ₗ W.subtype
  have m : Pi.single 1 v ∈ W := (hW _).2 fun γ => by
    rw [hR]
    by_cases o : γ ∈ U.toSubgroup
    · rw [(QuotientGroup.eq_one_iff γ).2 o]; simpa using interior_subset (hU o)
    · rw [Pi.single_eq_of_ne (by simpa using o)]; simp
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b : _ →* _).comp r, LinearMap.toMatrix b (Pi.basisFun _ _) a, b.repr ⟨_, m⟩, ?_, ?_, ?_, fun j => ?_⟩
  · refine continuous_matrix fun i j => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.coe_coe, LinearMap.toMatrixAlgEquiv_apply]
    refine (b.coord i).continuous_of_finiteDimensional.comp (continuous_induced_rng.2 (continuous_pi fun q => ?_))
    exact c.matrix_mulVec ((continuous_of_discreteTopology (f := fun t => (b j).1 (t⁻¹ * q))).comp QuotientGroup.continuous_mk)
  · filter_upwards [U.isOpen.mem_nhds U.one_mem] with e o
    rw [← LinearMap.toMatrix'_toLin' (ρ e), ← LinearMap.toMatrix_eq_toMatrix', ← LinearMap.toMatrix_comp]
    refine (LinearMap.toMatrix_comp b b _ a (r e)).symm.trans (congrArg _ (LinearMap.ext fun x => (hR e x 1).trans ?_))
    rw [(QuotientGroup.eq_one_iff e).2 o, inv_one, mul_one]; rfl
  · rw [LinearMap.toMatrix_mulVec_repr]; ext; simp [a]
  · simpa [a, LinearMap.toMatrix_apply] using (hW _).1 (b j).2 1
theorem algebraMap_comp_mulVec {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℚ_[p]) (v : κ → ℚ_[p]) : algebraMap _ ℂ_[p] ∘ (A *ᵥ v) = bc A *ᵥ (algebraMap _ _ ∘ v) := funext fun i => RingHom.map_mulVec _ A v i
theorem naturalFamilyIsFunctional_holds : NaturalFamilyIsFunctional := by
  intro p _ Γ _ _ _ z hz
  let G : Submodule ℂ_[p] ((Γ → ℂ_[p]) × ℂ_[p]) := ⟨⟨⟨{x | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : Γ →* Matrix ι ι ℚ_[p]) (l : ι → ℂ_[p]) (v : ι → ℚ_[p]), Continuous ρ ∧
      (x.1 =ᶠ[𝓝 1] fun e => l ⬝ᵥ (algebraMap _ _ ∘ (ρ e *ᵥ v))) ∧ x.2 = l ⬝ᵥ z ι ρ *ᵥ (algebraMap _ _ ∘ v)}, by
    rintro x y ⟨ι, _, _, ρ, l, v, c, e, f⟩ ⟨κ, _, _, ρ', l', v', c', e', f'⟩
    let R : Γ →* Matrix (ι ⊕ κ) (ι ⊕ κ) ℚ_[p] := ⟨⟨fun e => fromBlocks (ρ e) 0 0 (ρ' e), by simp⟩, fun a b => by simp [fromBlocks_multiply]⟩
    have hR : ∀ e, R e = fromBlocks (ρ e) 0 0 (ρ' e) := fun _ => rfl
    have cR : Continuous R := c.matrix_fromBlocks continuous_const continuous_const c'
    have h1 := hz _ _ ρ R (fromRows 1 0) c cR (.of_forall fun e => by simp [hR, fromRows_mul, fromBlocks_mul_fromRows])
    have h2 := hz _ _ ρ' R (fromRows 0 1) c' cR (.of_forall fun e => by simp [hR, fromRows_mul, fromBlocks_mul_fromRows])
    refine ⟨_, _, _, R, Sum.elim l l', Sum.elim v v', cR, (e.add e').trans (.of_forall fun e => by simp [hR, fromBlocks_mulVec, dotProduct]), ?_⟩
    rw [show algebraMap _ ℂ_[p] ∘ Sum.elim v v' = algebraMap _ _ ∘ (fromRows 1 0 *ᵥ v) + algebraMap _ _ ∘ (fromRows 0 1 *ᵥ v') by ext (_ | _) <;> simp,
      algebraMap_comp_mulVec, algebraMap_comp_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← h1, ← h2, ← mulVec_mulVec, ← mulVec_mulVec, Prod.snd_add, f, f']
    simp [bc, fromRows_map]⟩, Unit, _, _, 1, 0, 0, continuous_const, .of_forall fun _ => by simp, by simp⟩, by
    rintro a x ⟨ι, _, _, ρ, l, v, c, e, f⟩
    exact ⟨ι, _, _, ρ, a • l, v, c, e.mono fun t o => by simp [o], by simp [f]⟩⟩
  obtain ⟨φ, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := G) (x := (0, 1)) (by
    rintro ⟨ι, _, _, ρ, l, v, c, e, f⟩
    obtain ⟨m, r, A, w, a1, a2, rfl, a4⟩ := exists_global_module_of_relation_near_one ρ c (((dotProductBilin ℂ_[p] ℂ_[p] l).restrictScalars ℚ_[p]) ∘ₗ (Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft ι) v e.symm
    rw [algebraMap_comp_mulVec, mulVec_mulVec, ← hz _ _ r ρ A a1 c a2, ← mulVec_mulVec, dotProduct_mulVec, show l ᵥ* bc A = 0 from funext a4] at f
    simp at f) (Projective.of_basis (Basis.ofVectorSpace _ _))
  have k : ∀ f c, (f, c) ∈ G → (-(φ (0, 1))⁻¹ • φ ∘ₗ LinearMap.inl _ _ _) f = c := fun f c m => by
    have : φ (f, c) = 0 := f2.le ⟨_, m, rfl⟩
    rw [show (f, c) = (f, 0) + c • (0, 1) by simp, map_add, map_smul, add_eq_zero_iff_eq_neg] at this
    simp [this, mul_comm c, f1]
  refine ⟨_, fun f o => k f 0 ⟨Unit, _, _, 1, 0, 0, continuous_const, o.trans (.of_forall fun _ => by simp), by simp⟩, fun ι _ _ ρ c => Matrix.ext fun i j => k _ _ ⟨ι, _, _, ρ, Pi.single i 1, Pi.single j 1, c, .of_forall fun _ => by simp, ?_⟩⟩
  simp [mulVec, dotProduct, Pi.single_apply, apply_ite (algebraMap ℚ_[p] ℂ_[p])]
end ProPGrothendieck.IR.J2
