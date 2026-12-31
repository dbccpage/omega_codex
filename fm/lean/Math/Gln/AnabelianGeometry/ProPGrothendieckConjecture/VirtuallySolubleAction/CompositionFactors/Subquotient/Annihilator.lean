import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Subquotient.Matrices

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Submodule Finsupp Matrix
open scoped Kronecker
variable {C Γ X : Type} [Field C] [Group Γ] [AddCommGroup X] [Module C X] {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
omit [Group Γ] [Fintype I] [DecidableEq I] in
theorem linearCombination_matrix_apply (κ : Γ → Matrix I I C) (b : Γ →₀ C) (i j) : linearCombination C κ b i j = b.sum fun g s => s * κ g i j := by simp [linearCombination_apply, Finsupp.sum, Matrix.sum_apply]
theorem r_ker [Nonempty J] {κ : Γ → Matrix I I C} (β : Γ →* Matrix J J C) (m : ∀ g k, κ (g * k) = κ g * κ k) (o : κ 1 = 1) (s : span C (Set.range κ) = ⊤) (h : ∀ b, linearCombination C κ b = 0 → linearCombination C β b = 0) {a}
    (z : linearCombination C β a = 0) : linearCombination C κ a = 0 := by
  choose x hx using LinearMap.range_eq_top.1 ((range_linearCombination C).trans s)
  refine Matrix.ext fun u w => by_contra fun n => ?_
  have := h (∑ i, finsuppConvolution (finsuppConvolution (x (Matrix.single i u (linearCombination C κ a u w)⁻¹)) a) (x (Matrix.single w i 1)) - Finsupp.single 1 1) (by
    simp only [map_sub, map_sum, linearCombination_convolution_of_mul m, hx, single_mul_mul_single, inv_mul_cancel₀ n, mul_one, linearCombination_single, one_smul, o, sum_single_one, sub_self])
  simp [linearCombination_convolution_of_mul β.map_mul, z] at this
theorem r_dim [Nonempty J] [Nonempty L] (α : Γ →* Matrix I I C) (β : Γ →* Matrix J J C) (γ : Γ →* Matrix L L C) (s : span C (Set.range fun g => α g ⊗ₖ β g) = ⊤) (s' : span C (Set.range fun g => (α g⁻¹)ᵀ ⊗ₖ γ g) = ⊤)
    (h : ∀ b, linearCombination C (fun g => (α g⁻¹)ᵀ ⊗ₖ γ g) b = 0 → linearCombination C β b = 0) : ∀ g ∈ commutator Γ, α g = 1 := by
  have : Subsingleton I := ⟨fun u w => by_contra fun n => by
    obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 ((range_linearCombination C).trans s) (Matrix.single u w 1 ⊗ₖ 1)
    obtain ⟨t⟩ := ‹Nonempty L›
    have k : ∀ j, (a.sum fun g c => c * α g u j * (α g⁻¹ j w * γ g t t)) = if w = j then 1 else 0 := fun j => by
      have := congrFun (congrFun (r_ker β (fun g k => by rw [_root_.mul_inv_rev, map_mul, map_mul, transpose_mul, mul_kronecker_mul]) (by simp) s' h
        (a := (a.sum fun g c => Finsupp.single g (c * α g u j)) - Finsupp.single 1 (if w = j then 1 else 0)) (Matrix.ext fun x y => by
          have := congrFun (congrFun ha (u, x)) (j, y)
          rw [linearCombination_matrix_apply] at this
          by_cases e : w = j <;> simpa [-Finsupp.single_mul, Finsupp.sum, Matrix.sum_apply, sub_eq_zero, Matrix.single, mul_assoc, e] using this)) (w, t)) (j, t)
      by_cases e : w = j <;> simpa [-Finsupp.single_mul, Finsupp.sum, Matrix.sum_apply, sub_eq_zero, e] using this
    have := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => k j
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ w)] at this
    refine zero_ne_one ((Finset.sum_eq_zero fun g _ => ?_).symm.trans (Finset.sum_comm.trans this))
    have e := congrFun (congrFun (α.map_mul g g⁻¹) u) w
    rw [mul_inv_cancel, map_one, one_apply_ne n, Matrix.mul_apply] at e
    refine Eq.trans ?_ ((congrArg (a g * γ g t t * ·) e.symm).trans (mul_zero _))
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring⟩
  refine fun g m => Matrix.ext fun i j => ?_
  obtain rfl := Subsingleton.elim i j
  rw [one_apply_eq, ← det_eq_elem_of_subsingleton (α g)]
  exact congrArg Units.val (Abelianization.commutator_subset_ker (detMonoidHom.comp α).toHomUnits m)
variable (P : Γ → End C X)
def rCf (Z : Submodule C X) {n : ℕ} (α : Γ →* Matrix (Fin n) (Fin n) C) : Prop := span C (Set.range α) = ⊤ ∧ ∀ i j, ∃ c ∈ Z, ∃ f : X →ₗ[C] C, ∀ g, α g i j = f (P g c)
def conjugationOnEnd (g : Γ) : End C (End C X) := LinearMap.mulLeftRight C (P g, P g⁻¹)
variable {P}
theorem linearCombination_conjugationOnEnd_apply (b : Γ →₀ C) (F : End C X) (v : X) : linearCombination C (conjugationOnEnd P) b F v = b.sum fun g s => s • P g (F (P g⁻¹ v)) := by simp [r_ap, Finsupp.sum, conjugationOnEnd]
theorem r_cm {W T : Submodule C X} (a : isGroupInvariantSubmodule P W) (b : isGroupInvariantSubmodule P T) : isGroupInvariantSubmodule (conjugationOnEnd P) (W.compatibleMaps T) := fun g _ m c o => b g _ (m (a g⁻¹ c o))
theorem isGroupInvariantSubmodule.inf {W T : Submodule C X} (a : isGroupInvariantSubmodule P W) (b : isGroupInvariantSubmodule P T) : isGroupInvariantSubmodule P (W ⊓ T) := fun g c m => ⟨a g c m.1, b g c m.2⟩
theorem r_core [IsAlgClosed C] (an : rAn P) {B A Y D Z : Submodule C X} [FiniteDimensional C A] [FiniteDimensional C Y] [FiniteDimensional C Z] (sB : isGroupInvariantSubmodule P B) (sA : isGroupInvariantSubmodule P A) (sY : isGroupInvariantSubmodule P Y) (sD : isGroupInvariantSubmodule P D) (sZ : isGroupInvariantSubmodule P Z) (l : B ≤ A) (l' : D ≤ Z)
    (t : ∀ n m (α : Γ →* Matrix (Fin n) (Fin n) C) (β : Γ →* Matrix (Fin m) (Fin m) C), rCf P A α → (rCf P Y β → span C (Set.range fun g => α g ⊗ₖ β g) = ⊤) ∧ (rCf P Z β → span C (Set.range fun g => (α g⁻¹)ᵀ ⊗ₖ β g) = ⊤))
    (S : X →ₗ[C] X →ₗ[C] X) (h : ∀ v ∈ A, ∀ c ∈ Y, S v c ∈ Z ∧ (v ∈ B → S v c ∈ D) ∧ ∀ g, S (P g v) (P g c) - P g (S v c) ∈ D) (ne : ¬ ∀ v ∈ A, ∀ c ∈ Y, S v c ∈ D) :
    ∃ Y', isSimpleSubquotient P Y' Y ∧ (∀ c ∈ Y, (∀ v ∈ A, S v c ∈ D) → c ∈ Y') ∧ ∀ b : Γ →₀ C, (∀ g ∈ b.support, g ∈ commutator Γ) → annihilatesSubquotient P D Z b → annihilatesSubquotient P Y' Y b := by
  have iv : ∀ g v, P g (P g⁻¹ v) = v := fun g v => by rw [← End.mul_apply, ← an.2, inv_mul_cancel, an.1, End.one_apply]
  have an' : rAn (conjugationOnEnd P) := ⟨LinearMap.ext fun F => by simp [conjugationOnEnd, an.1], fun g k => LinearMap.ext fun F => by simp [conjugationOnEnd, an.2, mul_assoc]⟩
  have eq : ∀ v ∈ A, ∀ c ∈ Y, ∀ g, S v (P g c) - P g (S (P g⁻¹ v) c) ∈ D := fun v m c o g => by simpa only [iv] using (h _ (sA g⁻¹ v m) c o).2.2 g
  obtain ⟨Y', le, sp⟩ := r_top (P := P) (S' := Y ⊓ (A.compatibleMaps D).comap S.flip) (fun g c m => ⟨sY g c m.1, fun v o => by simpa using add_mem (eq v o c m.1 g) (sD g _ (m.2 (sA g⁻¹ v o)))⟩) sY
    (inf_lt_left.2 fun o => ne fun v m c k => o k m)
  refine ⟨Y', sp, fun c m o => le ⟨m, o⟩, ?_⟩
  let H := fun W' W T' T : Submodule C X => ∀ b, annihilatesSubquotient (conjugationOnEnd P) (W.compatibleMaps T') (W.compatibleMaps T ⊓ W'.compatibleMaps T') b → annihilatesSubquotient P Y' Y b
  obtain ⟨W', W, -, w, sW, j⟩ := exists_isSimpleSubquotient_of_invariant (P := P) (H · · D Z) (fun W'' W' W _ a b _ l k => (r_spl an sp an' ((r_cm b sZ).inf (r_cm a sD)) k).symm.imp_left fun o e q => o e fun F m =>
      ⟨(r_cm b sZ).kl e F m.1, q F ⟨fun c i => m.1 (l i), m.2⟩⟩) (fun W k => r_one an sp (k _ fun F m => by simpa [an'.1] using m.2)) _ B A ‹_› rfl sB sA l fun b k c m => le ⟨sY.kl b c m, fun v o => by
    have := k (S.flip c) ⟨fun v o => (h v o c m).1, fun v o => (h v (l o) c m).2.1 o⟩ o
    rw [mem_comap, linearCombination_conjugationOnEnd_apply] at this
    simpa [r_ap, Finsupp.sum, smul_sub] using add_mem (sum_mem fun g (_ : g ∈ b.support) => smul_mem _ (b g) (eq v o c m g)) this⟩
  obtain ⟨T', T, t1, t2, sT, j⟩ := exists_isSimpleSubquotient_of_invariant (P := P) (H W' W) (fun T'' T' T a b _ l _ k => (r_spl an sp an' ((r_cm sW.2.1 b).inf (r_cm sW.1 a)) k).imp_right fun o e q => o e fun F m =>
      ⟨q F ⟨m.1, fun c i => l (m.2 i)⟩, (r_cm sW.1 a).kl e F m.2⟩) (fun T k => r_one an sp (k _ fun F m => by simpa [an'.1] using m.1)) _ D Z ‹_› rfl sD sZ l' j
  have : FiniteDimensional C W := finiteDimensional_of_le w
  have : FiniteDimensional C T := finiteDimensional_of_le t2
  obtain ⟨_, α, a, f, a1, a2, a3, a4⟩ := exists_matrices_of_subquotient an sW
  obtain ⟨_, β, b, f', b1, b2, b3, b4⟩ := exists_matrices_of_subquotient an sp
  obtain ⟨_, γ, c, f'', c1, c2, c3, c4⟩ := exists_matrices_of_subquotient an sT
  have k : ∀ e, linearCombination C (fun g => (α g⁻¹)ᵀ ⊗ₖ γ g) e = 0 → annihilatesSubquotient P Y' Y e := fun e z => j e fun F m v o => by
    refine (c4 _ ((r_cm sW.2.1 sT.2.1).kl e F m.1 o)).1.2 fun t => ?_
    have q : ∀ g, f'' t (P g (F (P g⁻¹ v))) = ∑ s, ∑ j, ∑ i, f i v * f'' s (F (a j)) * ((α g⁻¹)ᵀ ⊗ₖ γ g) (j, s) (i, t) := fun g => by
      have u := sW.2.1 g⁻¹ v o
      have u' := m.2 (a4 _ u).2.1
      rw [(c4 _ (m.1 u)).2.2]
      refine Finset.sum_congr rfl fun s _ => ?_
      have := (c4 _ (sT.2.2.1.le u')).1.1 u' s
      rw [map_sub, map_sub, sub_eq_zero] at this
      simp only [this, map_sum, map_smul, (a4 v o).2.2, smul_eq_mul, Finset.sum_mul, kroneckerMap_apply, transpose_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [linearCombination_conjugationOnEnd_apply, Finsupp.sum, map_sum, map_smul, q, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_eq_zero fun s _ => Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => ?_)))
    have := congrArg (f i v * f'' s (F (a j)) * ·) ((linearCombination_matrix_apply _ e (j, s) (i, t)).symm.trans (congrFun (congrFun z _) _))
    simp only [Finsupp.sum, Finset.mul_sum, Matrix.zero_apply, mul_zero] at this
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans this
  have ta : rCf P A α := ⟨a1, fun i j => ⟨_, w (a2 i), _, fun g => a3 g i j⟩⟩
  have one := r_dim α β γ ((t _ _ α β ta).1 ⟨b1, fun i j => ⟨_, b2 i, _, fun g => b3 g i j⟩⟩) ((t _ _ α γ ta).2 ⟨c1, fun i j => ⟨_, t2 (c2 i), _, fun g => c3 g i j⟩⟩) fun e z => Matrix.ext fun i j => by
    simpa [linearCombination_matrix_apply, r_ap, Finsupp.sum, b3] using (b4 _ (sY.kl e _ (b2 i))).1.1 (k e z _ (b2 i)) j
  refine fun e m z => k e (Matrix.ext fun x y => ?_)
  have := congrArg ((1 : Matrix _ _ C) y.1 x.1 * ·) ((c4 _ (sT.2.1.kl e _ (c2 x.2))).1.1 (t1 (z _ (t2 (c2 x.2)))) y.2)
  simp only [r_ap, Finsupp.sum, map_sum, map_smul, ← c3, Finset.mul_sum, mul_zero, smul_eq_mul] at this
  rw [linearCombination_matrix_apply]
  exact (Finset.sum_congr rfl fun g o => by beta_reduce; rw [one _ (inv_mem (m g o)), kroneckerMap_apply, transpose_apply]; ring).trans this
end ProPGrothendieck.VirtuallySolubleAction
