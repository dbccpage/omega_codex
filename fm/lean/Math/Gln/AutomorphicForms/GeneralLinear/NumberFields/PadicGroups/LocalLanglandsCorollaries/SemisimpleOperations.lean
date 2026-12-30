import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.IsomorphismClasses

open Module LinearMap Submodule TensorProduct Matrix
open scoped Classical Kronecker ComplexOrder

noncomputable section
namespace GeneralLinearForms.LocalBijection.OperationsLc
open ClassesLc
variable {G V V' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} {U : Submodule ℂ V} {U' : Submodule ℂ V'} {n m : ℕ}

theorem hom_inl : Hom ρ (ρ.prod ρ') 1 (inl ℂ V V') := hom_one.2 fun g x => by simp [Representation.prod]
theorem hom_inr : Hom ρ' (ρ.prod ρ') 1 (inr ℂ V V') := hom_one.2 fun g x => by simp [Representation.prod]
theorem top_prod : (⊤ : Submodule ℂ (V × V')) = .map (inl ℂ V V') ⊤ ⊔ .map (inr ℂ V V') ⊤ := by simp [sup_range_inl_inr]
theorem semisimple_prod₂ (h : IsSemisimpleSubspace ρ ⊤) (h' : IsSemisimpleSubspace ρ' ⊤) : IsSemisimpleSubspace (ρ.prod ρ') ⊤ := top_prod (V := V) (V' := V') ▸ (h.map hom_inl (by simp)).sup (h'.map hom_inr (by simp))
theorem semisimple_dual₄ [FiniteDimensional ℂ V] (h : IsSemisimpleSubspace ρ ⊤) : IsSemisimpleSubspace ρ.dual ⊤ := semisimple_top_iff.2 fun U i => by
  obtain ⟨C, a, b⟩ := semisimple_top_iff.1 h U.dualCoannihilator fun g x m => (mem_dualCoannihilator _).2 fun l k => by simpa [Dual.transpose_apply] using (mem_dualCoannihilator _).1 m _ (i g⁻¹ l k)
  exact ⟨_, Subspace.dualCoannihilator_dualAnnihilator_eq (W := U) ▸ Subspace.isCompl_dualAnnihilator a, fun g l k => (mem_dualAnnihilator _).2 fun x m => (mem_dualAnnihilator _).1 k _ (b _ x m)⟩
theorem semisimple_of_unitary {u : G →* Matrix (Fin n) (Fin n) ℂ} (h : ∀ g, u g ∈ unitaryGroup (Fin n) ℂ) : IsSemisimpleSubspace (rep u) ⊤ := by
  let τ : Representation ℂ G (EuclideanSpace ℂ (Fin n)) := (toLpLinAlgEquiv (R := ℂ) (n := Fin n) 2 : _ →* End ℂ _).comp u
  have : IsSemisimpleSubspace τ ⊤ := semisimple_top_iff.2 fun U i => ⟨Uᗮ, U.isCompl_orthogonal, fun g x m => (mem_orthogonal ..).2 fun z k => by
    have : (u g)ᴴ = u g⁻¹ := left_inv_eq_right_inv (h g).1 (by rw [← map_mul, mul_inv_cancel, map_one])
    rw [← adjoint_inner_left]
    refine (mem_orthogonal ..).1 m _ ?_
    change adjoint (toEuclideanLin (u g)) z ∈ U
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, this]
    exact i g⁻¹ z k⟩
  simpa using this.map (f := (WithLp.linearEquiv 2 ℂ _).toLinearMap) (hom_one.2 fun _ _ => rfl) (by simp)

def kron (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (n * m)) (Fin (n * m)) ℂ := reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)
def kronHom (r : G →* Matrix (Fin n) (Fin n) ℂ) (r' : G →* Matrix (Fin m) (Fin m) ℂ) : G →* Matrix (Fin (n * m)) (Fin (n * m)) ℂ :=
  ⟨⟨fun g => kron (r g) (r' g), by simp [kron]⟩, fun g k => by simp [kron, mul_kronecker_mul]⟩
theorem exists_kron (n m : ℕ) : ∃ e : (Fin n → ℂ) ⊗[ℂ] (Fin m → ℂ) ≃ₗ[ℂ] Fin (n * m) → ℂ, ∀ A B x, toLin' (kron A B) (e x) = e (TensorProduct.map (toLin' A) (toLin' B) x) := by
  let b := ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin m))).reindex finProdFinEquiv
  refine ⟨b.equivFun, fun A B x => (congrArg (· *ᵥ ⇑(b.repr x)) ?_).trans (toMatrix_mulVec_repr b b _ x)⟩
  ext i j
  simp [b, kron, LinearMap.toMatrix_apply, mul_comm]

variable (ρ) in
inductive IsSumOfUnitaryTwists : Submodule ℂ V → Prop
  | bot : IsSumOfUnitaryTwists ⊥
  | sup {U W} : IsSumOfUnitaryTwists U → IsSumOfUnitaryTwists W → IsSumOfUnitaryTwists (U ⊔ W)
  | range {d} (u : G →* Matrix (Fin d) (Fin d) ℂ) c f : (∀ g, u g ∈ unitaryGroup (Fin d) ℂ) → (∀ g, c g ≠ 0) → Hom (rep u) ρ c f → IsSumOfUnitaryTwists (range f)
theorem IsSumOfUnitaryTwists.ss (h : IsSumOfUnitaryTwists ρ U) : IsSemisimpleSubspace ρ U := by
  induction h with
  | bot => exact .bot
  | sup _ _ a b => exact a.sup b
  | range u c f a b H => exact range_eq_map f ▸ (semisimple_of_unitary a).map H b
theorem IsSumOfUnitaryTwists.map (h : IsSumOfUnitaryTwists ρ U) {f} (H : Hom ρ ρ' 1 f) : IsSumOfUnitaryTwists ρ' (U.map f) := by
  induction h with
  | bot => exact map_bot f ▸ .bot
  | sup _ _ a b => exact Submodule.map_sup _ _ f ▸ a.sup b
  | range u c f' a b H' => exact range_comp f' f ▸ .range u c _ a b fun g x => by simp [H g, H' g]
theorem IsSumOfUnitaryTwists.tensor (h : IsSumOfUnitaryTwists ρ U) (h' : IsSumOfUnitaryTwists ρ' U') : IsSumOfUnitaryTwists (ρ.tprod ρ') (map₂ (mk ℂ V V') U U') := by
  induction h with
  | bot => rw [map₂_bot_left]; exact .bot
  | sup _ _ a b => rw [map₂_sup_left]; exact a.sup b
  | range u c f a b H =>
    induction h' with
    | bot => rw [map₂_bot_right]; exact .bot
    | sup _ _ a b => rw [map₂_sup_right]; exact a.sup b
    | range u' c' f' a' b' H' =>
      obtain ⟨e, k⟩ := exists_kron _ _
      rw [← TensorProduct.range_map, ← e.symm.range_comp]
      refine .range (kronHom u u') (c * c') _ (fun g => ?_) (by simp [b, b']) fun g x => ?_
      · simp [mem_unitaryGroup_iff, kronHom, kron, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, show u g * (u g)ᴴ = 1 from (a g).2, show u' g * (u' g)ᴴ = 1 from (a' g).2]
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [show rep (kronHom u u') g (e x) = e (TensorProduct.map (rep u g) (rep u' g) x) from k ..]
      induction x with
      | tmul y z => simp [H g, H' g, ← smul_tmul', smul_smul, mul_comm]
      | add y z p q => simp only [map_add, p, q, smul_add]
theorem IsSumOfUnitaryTwists.of [FiniteDimensional ℂ V] [TopologicalSpace G] (h : IsSemisimpleSubspace ρ ⊤) {ι} (s : Finset ι) (c : ι → G →* ℂ) (θ : ι → G → ℂ) (e : ∀ i, Cuspidal.Eff (θ i)) (t : ∀ g, trace ℂ V (ρ g) = (∑ i ∈ s, c i * θ i : G → ℂ) g) : IsSumOfUnitaryTwists ρ ⊤ := by
  obtain ⟨W, _, _, _, τ, a, b⟩ := s.sum_induction (fun i => c i * θ i) (fun φ : G → ℂ => ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W) (τ : Representation ℂ G W), IsSumOfUnitaryTwists τ ⊤ ∧ ∀ g, trace ℂ W (τ g) = φ g)
    (fun _ _ ⟨W, _, _, _, τ, a, b⟩ ⟨W', _, _, _, τ', a', b'⟩ => ⟨W × W', _, _, inferInstance, τ.prod τ', top_prod (V := W) (V' := W') ▸ (a.map hom_inl).sup (a'.map hom_inr), fun g => (trace_prodMap' ..).trans (by simp [b, b'])⟩)
    ⟨Unit, inferInstance, inferInstance, inferInstance, 1, Subsingleton.elim ⊥ (⊤ : Submodule ℂ Unit) ▸ .bot, by simp [finrank_zero_of_subsingleton]⟩ fun i _ => by
      obtain ⟨d, u, -, p, q⟩ := e i
      exact ⟨_, _, _, inferInstance, ⟨⟨fun g => c i g • rep u g, by simp⟩, fun g k => by simp [smul_smul, mul_comm]⟩, range_id (R := ℂ) (M := Fin d → ℂ) ▸ IsSumOfUnitaryTwists.range u (c i) _ p ne_zero fun _ _ => rfl,
        fun g => (map_smul ..).trans (congrArg (c i g * ·) ((trace_toLin'_eq _).trans (q g)))⟩
  obtain ⟨f, H⟩ := equiv a.ss h fun g => (b g).trans (t g).symm
  simpa using a.map H

end GeneralLinearForms.LocalBijection.OperationsLc
