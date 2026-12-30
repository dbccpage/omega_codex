import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part03
noncomputable section
open Classical Polynomial Matrix TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem exists_tensor_linearEquiv_pi_tmul_apply {ka kb K L E : Type} [Field ka] [Field kb] [Field K] [Field L] [Field E] [Algebra ka kb] [Algebra ka K] [Algebra ka L]
    [Algebra kb L] [Algebra K L] [Algebra ka E] [Algebra K E] [IsScalarTower ka kb L] [IsScalarTower ka K L] [IsScalarTower ka K E] {k : ℕ}
    (h1 : ∀ (I : Type) (b : I → K), LinearIndependent ka b → LinearIndependent kb fun i => algebraMap K L (b i))
    (h2 : Algebra.adjoin K (Set.range (algebraMap kb L)) = ⊤) (ψ : E ≃ₗ[K] (Fin k → K)) :
    ∃ Φ : kb ⊗[ka] E ≃ₗ[kb] (Fin k → L), ∀ c y i, Φ (c ⊗ₜ y) i = algebraMap kb L c * algebraMap K L (ψ y i) := by
  let Λ : kb ⊗[ka] K →ₐ[kb] L := Algebra.TensorProduct.lift (Algebra.ofId kb L) (IsScalarTower.toAlgHom ka K L) fun _ _ => Commute.all _ _
  have hΛ : ∀ c a, Λ (c ⊗ₜ a) = algebraMap kb L c * algebraMap K L a := fun _ _ => rfl
  have hi : Function.Injective Λ.toLinearMap := by
    let b := Module.Basis.ofVectorSpace ka K
    refine LinearMap.injective_of_linearIndependent (b.baseChange kb).span_eq ?_
    have : Λ.toLinearMap ∘ b.baseChange kb = fun i => algebraMap K L (b i) := by ext i; simp [hΛ]
    rw [this]; exact h1 _ b b.linearIndependent
  have hs : Function.Surjective Λ.toLinearMap := fun l => by
    have hl : l ∈ Algebra.adjoin K (Set.range (algebraMap kb L)) := h2 ▸ trivial
    show l ∈ Λ.range
    induction hl using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨c, rfl⟩ := hx; exact Subalgebra.algebraMap_mem _ c
    | algebraMap r => exact ⟨1 ⊗ₜ r, by simp [hΛ]⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  refine ⟨((ψ.restrictScalars ka).baseChange ka kb _ _).trans ((TensorProduct.piRight ka kb kb fun _ : Fin k => K).trans
    (LinearEquiv.piCongrRight fun _ => LinearEquiv.ofBijective _ ⟨hi, hs⟩)), fun c y i => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  exact hΛ _ _

theorem exists_regularRepresentation_det_eq_norm {K E : Type} [Field K] [Field E] [Algebra K E] {k : ℕ} (hk : 1 ≤ k) (γ : Matrix (Fin k) (Fin k) K) (h : Irreducible γ.charpoly) (e : E)
    (h1 : aeval e γ.charpoly = 0) (h2 : Algebra.adjoin K {e} = ⊤) : ∃ (ψ : E ≃ₗ[K] (Fin k → K)) (r : E →ₐ[K] Matrix (Fin k) (Fin k) K), r e = γ ∧
      (∀ y z, r y *ᵥ ψ z = ψ (y * z)) ∧ ∀ y, (r y).det = Algebra.norm K y := by
  have hm : γ.charpoly = minpoly K e := minpoly.eq_of_irreducible_of_monic h h1 γ.charpoly_monic
  have hI : IsIntegral K e := ⟨_, γ.charpoly_monic, h1⟩
  let pb : PowerBasis K E := (Algebra.adjoin.powerBasis hI).map ((Subalgebra.equivOfEq _ _ h2).trans Subalgebra.topEquiv)
  have hg : pb.gen = e := rfl
  let r : E →ₐ[K] Matrix (Fin k) (Fin k) K := pb.lift γ (by rw [hg, ← hm]; exact γ.aeval_self_charpoly)
  have := pb.finite
  let v : Fin k → K := fun _ => 1
  let f : E →ₗ[K] (Fin k → K) := ⟨⟨fun y => r y *ᵥ v, fun a b => by rw [map_add, add_mulVec]⟩, fun c a => by simp only [map_smul, smul_mulVec]; rfl⟩
  have hf : ∀ y z, r y *ᵥ f z = f (y * z) := fun y z => by
    show r y *ᵥ r z *ᵥ v = r (y * z) *ᵥ v
    rw [map_mul, mulVec_mulVec]
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => by
    by_contra h0
    have := hf a⁻¹ a
    rw [ha, inv_mul_cancel₀ h0, mulVec_zero] at this
    have := congrFun this ⟨0, hk⟩
    simp [f, v] at this
  have hd : Module.finrank K E = Module.finrank K (Fin k → K) := by
    rw [pb.finrank, ← pb.natDegree_minpoly, hg, ← hm]; simp
  let ψ := f.linearEquivOfInjective hi hd
  refine ⟨ψ, r, hg ▸ pb.lift_gen _ _, hf, fun y => ?_⟩
  rw [Algebra.norm_apply, ← LinearMap.det_conj _ ψ, ← LinearMap.det_toLin']
  congr 1
  refine LinearMap.ext fun w => ?_
  obtain ⟨z, rfl⟩ := ψ.surjective w
  simpa using show r y *ᵥ ψ z = ψ (y * z) from hf y z

theorem matrixToTensorAlgebra_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → MatrixToTensorAlgebra := by
  intro h0 _ hN ka K _ _ _ X Om _ _ k hX hk γ δ hP E _ _ _ _ e h1 h2
  obtain ⟨ψ, r, re, hr, hd⟩ := exists_regularRepresentation_det_eq_norm hk γ.val hP.1 e.1 h1 h2
  let : Algebra ka X.L := ((algebraMap K X.L).comp (algebraMap ka K)).toAlgebra
  have : IsScalarTower ka K X.L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ka X.kb X.L := .of_algebraMap_eq fun c => (hX.2.2.2.2.1 c).symm
  obtain ⟨Φ, hΦ⟩ := exists_tensor_linearEquiv_pi_tmul_apply (h0 ka K X ℚ k hX hk).2.2.2.2.1 hX.2.2.2.2.2.2 ψ
  have := hX.1
  have : Finite ka := .of_injective _ (algebraMap ka X.kb).injective
  have := Fintype.ofFinite ka
  let s := FiniteField.frobeniusAlgEquivOfAlgebraic ka X.kb
  have hZ := (((hN ka K X ℚ k hX hk δ).2 γ hP.1).2 hP).1
  let Act := fun (m : Matrix (Fin k) (Fin k) X.L) (u : X.kb ⊗[ka] E) => ∀ w, m *ᵥ Φ w = Φ (u * w)
  have A1 : ∀ y, Act (MatrixBaseChangeHom X (r y)) (1 ⊗ₜ y) := fun y w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, mulVec_add, ha, hb, mul_add, map_add]
    | tmul c z =>
      ext i
      simp [hΦ, ← hr, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have Am : ∀ {m m' u u'}, Act m u → Act m' u' → Act (m * m') (u * u') := fun h h' w => by rw [← mulVec_mulVec, h', h, mul_assoc]
  have Au : ∀ {m m' u}, Act m u → Act m' u → m = m' := fun h h' => Matrix.ext_iff_mulVec.2 fun v => by
    obtain ⟨w, rfl⟩ := Φ.surjective v; rw [h, h']
  have Av : ∀ {m u u'}, Act m u → Act m u' → u = u' := fun h h' => Φ.injective (by simpa using (h 1).symm.trans (h' 1))
  have A0 : Act 1 1 := fun w => by simp
  have Cy : ∀ (g : Matrix (Fin k) (Fin k) X.L), Commute (io X γ).val g → ∀ y, Commute (MatrixBaseChangeHom X (r y)) g := fun g hg y => by
    have hl : y ∈ Algebra.adjoin K {e.1} := h2 ▸ trivial
    induction hl using Algebra.adjoin_induction with
    | mem x hx => obtain rfl := hx; rw [re]; exact hg
    | algebraMap a =>
      have : MatrixBaseChangeHom X (r (algebraMap K E a)) = algebraMap K _ a := by
        rw [AlgHom.commutes]; ext i j; by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
      rw [this]; exact Algebra.commutes _ _
    | add a b _ _ ha hb => rw [map_add, map_add]; exact ha.add_left hb
    | mul a b _ _ ha hb => rw [map_mul, map_mul]; exact ha.mul_left hb
  have Ax : ∀ u, ∃ m, Act m u ∧ ∀ g, Commute (io X γ).val g → Commute m g := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨0, fun w => by simp, fun g _ => Commute.zero_left g⟩
    | add a b ha hb =>
      obtain ⟨m, h, h'⟩ := ha
      obtain ⟨n, i, i'⟩ := hb
      exact ⟨m + n, fun w => by rw [add_mulVec, h, i, add_mul, map_add], fun g hg => (h' g hg).add_left (i' g hg)⟩
    | tmul c z =>
      refine ⟨c • MatrixBaseChangeHom X (r z), fun w => ?_, fun g hg => (Cy g hg z).smul_left c⟩
      rw [smul_mulVec, A1, ← map_smul, ← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have Ag : ∀ g, Commute (io X γ).val g → Act g (Φ.symm (g *ᵥ Φ 1)) := fun g hg w => by
    obtain ⟨m, h, h'⟩ := Ax w
    rw [mul_comm, ← h, Φ.apply_symm_apply, mulVec_mulVec, (h' g hg).eq, ← mulVec_mulVec, h, mul_one]
  have T1 : ∀ w, X.θ ∘ Φ w = Φ (tt s w) := fun w => by
    ext i
    show X.θ _ = _
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    | tmul c z => simp [tt, hΦ, s, hX.2.2.2.2.2.1]
  have T2 : ∀ {g : G X k} {u}, Act g.val u → Act (tg X g).val (tt s u) := fun {g u} h w => by
    obtain ⟨w', e⟩ := Φ.surjective (X.θ.symm ∘ Φ w)
    obtain rfl : tt s w' = w := Φ.injective (by rw [← T1, e]; ext; simp)
    rw [← map_mul, ← T1, ← T1, ← h]
    ext i
    simp [tg, mulVec, dotProduct]
  have cv : ∀ {g : G X k}, Commute (io X γ) g ↔ Commute (io X γ).val g.val := Commute.units_val_iff.symm
  have hδ := Ag _ (cv.1 hP.2.1)
  have Nn : ∀ n, Act (nm (tg X) n δ).val (nm (tt s) n (Φ.symm (δ.val *ᵥ Φ 1))) ∧ Act ((tg X)^[n] δ).val ((tt s)^[n] (Φ.symm (δ.val *ᵥ Φ 1))) := fun n => by
    induction n with
    | zero => exact ⟨A0, hδ⟩
    | succ n ih =>
      rw [twistedNorm_succ, twistedNorm_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨Am ih.1 ih.2, T2 ih.2⟩
  let r' : Eˣ →* GL (Fin k) K := Units.map r.toMonoidHom
  have re' : r' e = γ := Units.ext re
  let ρ : Eˣ →* TwistedCentralizer₂ X δ := ((io X).comp r').codRestrict _ fun y => (hZ _).2 ⟨r' y, re' ▸ (Commute.all e y).map r', rfl⟩
  have Aρ : ∀ y, Act (ρ y).1.val (1 ⊗ₜ y.1) := fun y => A1 y.1
  have hi : Function.Injective ρ := fun a b h => Units.ext (by
    have : r a = r b := matrixBaseChangeHom_injective (X := X) (congrArg (fun c : TwistedCentralizer₂ X δ => c.1.val) h)
    have h' := hr a 1
    rw [this, hr] at h'
    simpa using h'.symm)
  have hs : Function.Surjective ρ := fun c => by
    obtain ⟨g, hg, e2⟩ := (hZ _).1 c.2
    have h3 := Ag _ (cv.1 (hg.map (io X)))
    have h4 : Φ.symm ((io X g).val *ᵥ Φ 1) = 1 ⊗ₜ ψ.symm (g.val *ᵥ ψ 1) := by
      rw [Φ.symm_apply_eq, Algebra.TensorProduct.one_def]
      ext i
      simp [hΦ, io, mulVec, dotProduct]
    have h5 : ψ.symm (g.val *ᵥ ψ 1) ≠ 0 := fun h => by
      have := congrArg (g⁻¹.val *ᵥ ·) (ψ.symm.map_eq_zero_iff.1 h)
      simp at this
    exact ⟨Units.mk0 _ h5, Subtype.ext (Units.ext (Au (Aρ _) (e2 ▸ h4 ▸ h3)))⟩
  have tr : ∀ {m u}, Act m u → ∀ v, Φ.symm (m *ᵥ v) = u * Φ.symm v := fun h v => by rw [Φ.symm_apply_eq, ← h, Φ.apply_symm_apply]
  refine ⟨s, _, Φ.symm, MulEquiv.ofBijective ρ ⟨hi, hs⟩, ?_, congrArg (io X) re', Av (Nn X.n).1 ?_, fun y => ?_, fun u hu => ?_, fun g hg => ?_,
    fun v => ⟨fun a => ?_, fun y => tr (Aρ y) v, tr hδ v, ?_⟩⟩
  · rw [eq_top_iff]
    intro g _
    obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow ka X.kb).2 g
    exact pow_mem (Subgroup.mem_zpowers _) _
  · rw [show nm (tg X) X.n δ = _ from hP.2.2, ← re']; exact A1 _
  · rw [← hd]; exact ((algebraMap K X.L).map_det _).symm
  · obtain ⟨u, rfl⟩ := hu
    obtain ⟨m, h, h'⟩ := Ax u.1
    obtain ⟨n, i, -⟩ := Ax u⁻¹.1
    exact ⟨⟨m, n, Au (by simpa using Am h i) A0, Au (by simpa using Am i h) A0⟩, cv.2 (h' _ rfl).symm, tr h⟩
  · refine ⟨_, IsUnit.of_mul_eq_one _ (Av (Am (Ag _ (cv.1 hg)) (Ag _ (cv.1 hg.inv_right))) ?_), tr (Ag _ (cv.1 hg))⟩
    rw [Units.mul_inv]; exact A0
  · rw [← tr (A1 _), AlgHom.commutes]
    congr 1; ext i
    simp [Matrix.algebraMap_eq_diagonal, mulVec_diagonal]
  · rw [Φ.symm_apply_eq, ← T1, Φ.apply_symm_apply]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
