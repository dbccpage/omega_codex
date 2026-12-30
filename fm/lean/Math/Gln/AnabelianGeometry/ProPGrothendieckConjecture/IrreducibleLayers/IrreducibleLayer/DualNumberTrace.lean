import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.WeakContinuity

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open Filter Module LinearMap ProPGrothendieck.MarkedExtensions₂ ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.MeasureValuedCocycles DualNumber TrivSqZeroExt
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} {U : Subgroup E} {V' V'' : Type} [AddCommGroup V'] [Module (PadicAlgCl p) V'] [AddCommGroup V''] [Module (PadicAlgCl p) V'']
  {ρ' : U →* End (PadicAlgCl p) V'} {ρ'' : U →* End (PadicAlgCl p) V''} (ax : W.Ax) (s' : W.IsSheafRepresentation ρ') (s'' : W.IsSheafRepresentation ρ'') {w' w'' : ℝ} (t' : W.WeightsSatisfy ρ' (· = w')) (t'' : W.WeightsSatisfy ρ'' (· = w''))
include ax s' s'' t' t''
theorem linHom_weight_eq_sub : W.IsSheafRepresentation (Representation.linHom ρ'' ρ') ∧ W.WeightsSatisfy (Representation.linHom ρ'' ρ') (· = w' - w'') := by
  obtain ⟨-, -, -, -, -, -, -, -, ph, -⟩ := ax
  obtain ⟨o, _, a', b'⟩ := sh_iff.1 s'
  obtain ⟨-, _, a'', b''⟩ := sh_iff.1 s''
  have iv : ∀ x v, ρ'' x (ρ'' x⁻¹ v) = v ∧ ρ'' x⁻¹ (ρ'' x v) = v := fun x v => by simp [← End.mul_apply, ← map_mul]
  have ai := a''.co continuous_inv
  have bi : ∀ᶠ x : U in nhds 1, x.1 ∈ W.Z → ρ'' x⁻¹ = 1 := b''.mono fun x u v => LinearMap.ext fun y => by simpa [u v] using (iv x y).1
  let H := Representation.linHom ρ'' ρ'
  have hH : ∀ x f, H x f = ρ' x ∘ₗ f ∘ₗ ρ'' x⁻¹ := fun _ _ => rfl
  have wH : W.WeightsSatisfy H (· = w' - w'') := fun x q α m e => ⟨_, rfl, by
    obtain ⟨f, z, a, e1, e2⟩ := w_cm (A := lcomp _ V' (ρ'' x)) (B := llcomp _ _ _ _ (ρ' x⁻¹)) (LinearMap.ext fun f => LinearMap.ext fun v => rfl) (α := α) (by
      rwa [show H x⁻¹ = lcomp _ V' (ρ'' x) * llcomp _ _ _ _ (ρ' x⁻¹) from LinearMap.ext fun f => LinearMap.ext fun v => by rw [hH, inv_inv]; rfl] at e)
    obtain ⟨v, c⟩ := (hasEigenvalue_of_comp_eq_smul z e1).exists_hasEigenvector
    obtain ⟨a0, c'⟩ := w_ne x c.2 c.apply_eq_smul
    obtain ⟨_, rfl, u⟩ := t'' x q _ m (w_ev c.2 c')
    obtain ⟨v, z⟩ := DFunLike.ne_iff.1 z
    obtain ⟨_, rfl, u'⟩ := t' x q (a⁻¹ * α) m (w_ev z (mul_smul a⁻¹ α (f v) ▸ (eq_inv_smul_iff₀ a0).2 (LinearMap.congr_fun e2 v)))
    rw [Real.rpow_sub (zero_lt_one.trans (ph _ _ m).1), ← u, ← u', ← div_pow, ← norm_div, ← map_div₀, mul_div_cancel_left₀ _ (inv_ne_zero a0)]⟩
  exact ⟨sh_iff.2 ⟨o, inferInstance, weaklyContinuous_linearMap_of_apply fun f => a'.bil (ai.lin (llcomp _ _ _ _ f)) (llcomp _ _ _ _), (b'.and bi).mono fun x u v => LinearMap.ext fun f => by rw [hH, u.1 v, u.2 v]; rfl⟩, wH⟩
theorem exists_eq_commutator_add_smul (lt : w'' < 1) (β : U → V'' →ₗ[PadicAlgCl p] End (PadicAlgCl p) V') (c : IsWeaklyContinuous (PadicAlgCl p) β) (m : ∀ x y l, β (x * y) l = ρ' x * β y l + β x (ρ'' y l) * ρ' y)
    (z : ∀ᶠ x : U in nhds 1, x.1 ∈ W.Z → ∀ l, ∃ t : PadicAlgCl p, β x l = t • ρ' x) (x : U) (g : x.1 ∈ W.G) (l) (f : ρ'' x⁻¹ l = l) : ∃ Z, ∃ t : PadicAlgCl p, β x l = Z * ρ' x - ρ' x * Z + t • ρ' x := by
  have h1 := linHom_weight_eq_sub ax s' s' t' t'
  have h2 := linHom_weight_eq_sub ax h1.1 s'' h1.2 t''
  obtain ⟨-, _, a', -⟩ := sh_iff.1 s'
  obtain ⟨-, _, a'', -⟩ := sh_iff.1 s''
  have iv : ∀ x, ρ' x * ρ' x⁻¹ = 1 ∧ ρ' x⁻¹ * ρ' x = 1 := fun x => by simp [← map_mul]
  let τ : End (PadicAlgCl p) (End (PadicAlgCl p) V') := (finrank (PadicAlgCl p) V' : PadicAlgCl p) • 1 - (trace _ _).smulRight 1
  have hτ : ∀ A, τ A = (finrank (PadicAlgCl p) V' : PadicAlgCl p) • A - trace _ _ A • 1 := fun _ => rfl
  obtain ⟨Z, hZ⟩ := (ax.2.2.2.2.2.2.2.2.2 U _ _ h2.1).2.2 _ (by linarith) h2.2 (fun x => τ ∘ₗ mulRight _ (ρ' x⁻¹) ∘ₗ β x ∘ₗ ρ'' x⁻¹)
    ⟨weaklyContinuous_linearMap_of_apply fun l => ((c.bil ((a''.co continuous_inv).lin (applyₗ l)) .id).bil (a'.co continuous_inv) (mul _ _)).lin τ, z.mono fun x u v => LinearMap.ext fun l => by
      obtain ⟨t, e⟩ := u v (ρ'' x⁻¹ l)
      show τ (β x _ * _) = 0
      rw [e, smul_mul_assoc, (iv x).1, map_smul, hτ, trace_one, sub_self, smul_zero]⟩ fun x y => LinearMap.ext fun l => by
      show τ (β _ _ * _) = τ (β x (ρ'' x⁻¹ l) * ρ' x⁻¹) + ρ' x * (τ (β y (ρ'' y⁻¹ (ρ'' x⁻¹ l)) * ρ' y⁻¹) * ρ' x⁻¹)
      rw [m, mul_inv_rev, map_mul ρ'', map_mul ρ', End.mul_apply, ← End.mul_apply (ρ'' y), ← map_mul ρ'', mul_inv_cancel, map_one, End.one_apply, add_mul, mul_assoc (β x _), ← mul_assoc (ρ' y), (iv y).1, one_mul, map_add, add_comm, mul_assoc, ← mul_assoc (β y _)]
      generalize β y _ * ρ' y⁻¹ = A
      rw [hτ A, hτ (_ * (A * _)), trace_mul_comm, mul_assoc, (iv x).2, mul_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, (iv x).1]
  have e : τ (β x (ρ'' x⁻¹ l) * ρ' x⁻¹) = ρ' x * (Z (ρ'' x⁻¹ l) * ρ' x⁻¹) - Z l := LinearMap.congr_fun (hZ x g) l
  replace e := congrArg (· * ρ' x) e
  simp only [f, hτ, sub_mul, smul_mul_assoc, mul_assoc, (iv x).2, mul_one, one_mul] at e
  obtain h | h := eq_or_ne (finrank (PadicAlgCl p) V') 0
  · have := finrank_zero_iff.1 h
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  replace h : (finrank (PadicAlgCl p) V' : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 h
  generalize (finrank (PadicAlgCl p) V' : PadicAlgCl p) = r at e h
  refine ⟨-r⁻¹ • Z l, r⁻¹ * trace _ _ (β x l * ρ' x⁻¹), ((eq_inv_smul_iff₀ h).2 (eq_add_of_sub_eq e)).trans ?_⟩
  rw [smul_mul_assoc, mul_smul_comm]
  module
end
set_option maxHeartbeats 400000 in
theorem snd_eq_zero_of_mul_det_eq_trace_pow (di : InnerDerivationScalarDeformation) {K H M : Type} [Field K] [AddCommGroup H] [Module K H] [Module.Finite K H] [AddCommGroup M] [Module K[ε] M] (Θ : H →+ M) (s : ∀ (a : K) h, Θ (a • h) = (TrivSqZeroExt.inl a : K[ε]) • Θ h)
    (i : ∀ a b, Θ a + (ε : K[ε]) • Θ b = 0 → a = 0 ∧ b = 0) (o : ∀ m, ∃ a b, m = Θ a + (ε : K[ε]) • Θ b) {A : End K[ε] M} {R Z : End K H} {t : K} (u : IsUnit R)
    (h : ∀ a, A (Θ a) = Θ (R a) + (ε : K[ε]) • Θ ((Z * R - R * Z + t • R) a)) {γ} (g : γ * A.det = A.trace _ _ ^ finrank K[ε] M) : γ.snd = 0 := by
  let b := finBasis K H
  have k : ∀ c : _ → K[ε], ∑ j, c j • Θ (b j) = Θ (∑ j, (c j).fst • b j) + (ε : K[ε]) • Θ (∑ j, (c j).snd • b j) := fun c => by
    simp only [map_sum, s, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· • _) (by ext <;> simp)
  have k' : ∀ x y, Θ x + (ε : K[ε]) • Θ y = ∑ j, (TrivSqZeroExt.inl (b.repr x j) + TrivSqZeroExt.inr (b.repr y j) : K[ε]) • Θ (b j) := fun x y => by rw [k]; simp
  obtain ⟨e, he⟩ : ∃ e : Basis _ K[ε] M, ⇑e = fun j => Θ (b j) := ⟨_, Basis.coe_mk (Fintype.linearIndependent_iff.2 fun c z j => have := i _ _ ((k c).symm.trans z)
    TrivSqZeroExt.ext (Fintype.linearIndependent_iff.1 b.linearIndependent _ this.1 j) (Fintype.linearIndependent_iff.1 b.linearIndependent _ this.2 j)) (fun m _ => by
      obtain ⟨x, y, rfl⟩ := o m
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (k' x y).symm⟩)⟩
  replace he : ∀ j, Θ (b j) = e j := congrFun he.symm
  have q : ∀ i j, toMatrix e e A i j = TrivSqZeroExt.inl (toMatrix b b R i j) + TrivSqZeroExt.inr (toMatrix b b (Z * R - R * Z + t • R) i j) := fun i j => by
    rw [toMatrix_apply, ← he, h, k', toMatrix_apply, toMatrix_apply]
    simp only [he]
    exact congrFun (e.repr_sum_self _) i
  have q1 : toMatrix b b R = (toMatrix e e A).map (·.fst) := Matrix.ext fun i j => by simp [q]
  have := Module.Finite.of_basis e
  have := Module.Free.of_basis e
  refine di K M _ e A (toMatrix b b Z) t γ _ (toMatrix b b (Z * R - R * Z + t • R)) ((isUnit_iff_isUnit_det A).2 (isUnit_iff_isUnit_fst.2 ?_)) q1 (Matrix.ext fun i j => by rw [Matrix.map_apply, q, snd_add, snd_inl, snd_inr, zero_add]) (by
    rw [map_add, map_sub, map_smul, toMatrix_mul b, toMatrix_mul b]) (by rwa [finrank_eq_card_basis e, Fintype.card_fin] at g)
  have := u.map LinearMap.det
  rw [← det_toMatrix b, q1] at this
  rw [← det_toMatrix e]
  exact ((fstHom K K K).toRingHom.map_det (toMatrix e e A)).symm.subst this
end ProPGrothendieck.IR.SingleIrreducibleLayer
