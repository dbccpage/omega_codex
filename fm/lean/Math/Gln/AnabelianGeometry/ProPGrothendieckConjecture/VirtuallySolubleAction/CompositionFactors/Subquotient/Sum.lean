import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Subquotient.Annihilator

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Submodule Finsupp Matrix
open scoped Kronecker
variable {C Γ X E : Type} [Field C] [Group Γ] [AddCommGroup X] [Module C X] [AddCommGroup E] [Module C E] {P : Γ → End C X} (an : rAn P) {B B' D A Y Z : Submodule C X}
include an
theorem r_k2 {b b'} (h : annihilatesSubquotient P A Z b) (h' : annihilatesSubquotient P D A b') : annihilatesSubquotient P D Z (finsuppConvolution b b') := fun c m => by rw [linearCombination_convolution_of_antiMul an.2]; exact h' _ (h c m)
theorem r_id {I : Type} [Fintype I] [DecidableEq I] (sD : isGroupInvariantSubmodule P D) (sZ : isGroupInvariantSubmodule P Z) {κ : Γ → Matrix I I C} (m : ∀ g k, κ (g * k) = κ g * κ k) (s : span C (Set.range κ) = ⊤) {a} (k : annihilatesSubquotient P D Z a) (n : linearCombination C κ a ≠ 0) :
    ∃ b, annihilatesSubquotient P D Z b ∧ linearCombination C κ b = 1 := by
  choose x hx using LinearMap.range_eq_top.1 ((range_linearCombination C).trans s)
  obtain ⟨u, w, n⟩ : ∃ u w, linearCombination C κ a u w ≠ 0 := by simpa [← Matrix.ext_iff] using n
  refine ⟨∑ i, finsuppConvolution (finsuppConvolution (x (Matrix.single i u (linearCombination C κ a u w)⁻¹)) a) (x (Matrix.single w i 1)), fun c o => ?_, ?_⟩
  · rw [map_sum, LinearMap.sum_apply]
    exact sum_mem fun i _ => r_k2 an (r_k2 an (sZ.kl _) k) (sD.kl _) c o
  simp only [map_sum, linearCombination_convolution_of_mul m, hx, single_mul_mul_single, inv_mul_cancel₀ n, mul_one, sum_single_one]
theorem exists_sum_bilinear_translate_eq [IsAlgClosed C] [FiniteDimensional C A] [FiniteDimensional C Y] [FiniteDimensional C Z] (sB : isGroupInvariantSubmodule P B) (sA : isGroupInvariantSubmodule P A) (sB' : isGroupInvariantSubmodule P B') (sY : isGroupInvariantSubmodule P Y) (sD : isGroupInvariantSubmodule P D) (sZ : isGroupInvariantSubmodule P Z) (l : B ≤ A) (l'' : B' ≤ Y) (l' : D ≤ Z)
    (t : ∀ n m (α : Γ →* Matrix (Fin n) (Fin n) C) (β : Γ →* Matrix (Fin m) (Fin m) C), rCf P A α → (rCf P Y β → span C (Set.range fun g => α g ⊗ₖ β g) = ⊤) ∧ (rCf P Z β → span C (Set.range fun g => (α g⁻¹)ᵀ ⊗ₖ β g) = ⊤))
    (ne : ∀ T' T, B' ≤ T' → T ≤ Y → isSimpleSubquotient P T' T → ¬ ∀ b : Γ →₀ C, (∀ g ∈ b.support, g ∈ commutator Γ) → annihilatesSubquotient P D Z b → annihilatesSubquotient P T' T b) :
    ∃ b, annihilatesSubquotient P D Z b ∧ ∀ S : X →ₗ[C] X →ₗ[C] C, (∀ v ∈ B, S v = 0) → (∀ c ∈ B', S.flip c = 0) → ∀ v ∈ A, ∀ c ∈ Y, (b.sum fun g s => s * S (P g v) (P g c)) = S v c := by
  let Φ : Γ → End C (X →ₗ[C] X →ₗ[C] C) := fun g => ⟨⟨fun S => S.compl₁₂ (P g) (P g), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hΦ : ∀ g k, Φ (g * k) = Φ g * Φ k := fun g k => LinearMap.ext fun S => by simp only [Φ, an.2]; rfl
  have ev : ∀ b S v c, linearCombination C Φ b S v c = b.sum fun g s => s * S (P g v) (P g c) := fun b S v c => by simp [r_ap, Finsupp.sum]; rfl
  let N := fun W T : Submodule C X => W.compatibleMaps T.dualAnnihilator
  have hN : ∀ W T S, S ∈ N W T ↔ ∀ v ∈ W, ∀ c ∈ T, S v c = 0 := fun W T S => forall₂_congr fun v _ => mem_dualAnnihilator _
  have sN : ∀ {W T}, isGroupInvariantSubmodule P W → isGroupInvariantSubmodule P T → isGroupInvariantSubmodule Φ (N W T) := fun a b g S m => (hN ..).2 fun v o c k => (hN ..).1 m _ (a g v o) _ (b g c k)
  let H := fun W' W T' T : Submodule C X => ¬ ∃ u, annihilatesSubquotient P D Z (Finsupp.single 1 1 - u) ∧ annihilatesSubquotient Φ (N W T) (N W' T ⊓ N W T') u
  have mu : ∀ {u u'}, annihilatesSubquotient P D Z (Finsupp.single 1 1 - u) → annihilatesSubquotient P D Z (Finsupp.single 1 1 - u') → annihilatesSubquotient P D Z (Finsupp.single 1 1 - finsuppConvolution u u') := fun {u u'} a b c m => by
    simpa [linearCombination_convolution_of_antiMul an.2, an.1] using add_mem (b c m) (sD.kl u' _ (a c m))
  have p1 : ∀ S, linearCombination C Φ (Finsupp.single 1 1) S = S := fun S => by ext; rw [ev]; simp [an.1]
  by_contra no
  obtain ⟨W', W, -, w, sW, j⟩ := exists_isSimpleSubquotient_of_invariant (P := P) (H · · B' Y) (fun W'' W' W _ _ b _ l k => not_and_or.1 fun ⟨⟨u, u1, u2⟩, u', u3, u4⟩ => k ⟨_, mu u3 u1, fun S m => by
      rw [linearCombination_convolution_of_mul hΦ]; exact u4 _ ⟨u2 S ⟨m.1, fun v o => m.2 (l o)⟩, (sN b sB').kl u S m.2⟩⟩) (fun W k => k ⟨_, fun c _ => by simp, fun S m => (p1 S).symm ▸ m.1⟩) _ B A ‹_› rfl sB sA l fun ⟨u, u1, u2⟩ => no ⟨_, u1, fun S a b v m c o => by
    have := (hN ..).1 (u2 S ⟨(hN ..).2 fun v m c _ => by simp [a v m], (hN ..).2 fun v _ c o => DFunLike.congr_fun (b c o) v⟩) v m c o
    rw [← ev, map_sub, LinearMap.sub_apply, p1, LinearMap.sub_apply, LinearMap.sub_apply, this, sub_zero]⟩
  obtain ⟨T', T, t1, t2, sT, j⟩ := exists_isSimpleSubquotient_of_invariant (P := P) (H W' W) (fun T'' T' T _ _ b _ l k => not_and_or.1 fun ⟨⟨u, u1, u2⟩, u', u3, u4⟩ => k ⟨_, mu u3 u1, fun S m => by
      rw [linearCombination_convolution_of_mul hΦ]; exact u4 _ ⟨(sN sW.1 b).kl u S m.1, u2 S ⟨(hN ..).2 fun v o c k => (hN ..).1 m.1 v o c (l k), m.2⟩⟩⟩) (fun W k => k ⟨_, fun c _ => by simp, fun S m => (p1 S).symm ▸ m.2⟩) _ B' Y ‹_› rfl sB' sY l'' j
  have : FiniteDimensional C W := finiteDimensional_of_le w
  have : FiniteDimensional C T := finiteDimensional_of_le t2
  obtain ⟨_, α, a, f, a1, a2, a3, a4⟩ := exists_matrices_of_subquotient an sW
  obtain ⟨_, β, b, f', b1, b2, b3, b4⟩ := exists_matrices_of_subquotient an sT
  have ta : rCf P A α := ⟨a1, fun i j => ⟨_, w (a2 i), _, fun g => a3 g i j⟩⟩
  have s1 := (t _ _ α β ta).1 ⟨b1, fun i j => ⟨_, t2 (b2 i), _, fun g => b3 g i j⟩⟩
  let κ : Γ →* Matrix _ _ C := ⟨⟨fun g => α g ⊗ₖ β g, by simp⟩, fun g k => by simp only [map_mul, mul_kronecker_mul]⟩
  obtain ⟨R', R, r1, r2, sR, j⟩ := exists_isSimpleSubquotient_of_invariant (P := P) (fun R' R => ¬ ∃ e, annihilatesSubquotient P R' R e ∧ linearCombination C κ e = 1) (fun _ _ _ _ _ _ _ _ k => not_and_or.1 fun ⟨⟨u, u1, u2⟩, u', u3, u4⟩ =>
      k ⟨_, r_k2 an u3 u1, by rw [linearCombination_convolution_of_mul κ.map_mul, u2, u4, mul_one]⟩) (fun R k => k ⟨Finsupp.single 1 1, fun c m => by simpa [an.1], by simp⟩) _ D Z ‹_› rfl sD sZ l' fun ⟨e, e1, e2⟩ =>
    j ⟨Finsupp.single 1 1 - e, by rwa [sub_sub_cancel], fun S m => (hN ..).2 fun v o c k => by
      have q : ∀ g, S (P g v) (P g c) = ∑ j, ∑ i, ∑ t, ∑ s, f i v * f' s c * S (a j) (b t) * κ g (i, s) (j, t) := fun g => by
        have x := (hN ..).1 m.1 _ (a4 _ (sW.2.1 g v o)).2.1 _ (sT.2.1 g c k)
        have y := fun j => (hN ..).1 m.2 _ (a2 j) _ (b4 _ (sT.2.1 g c k)).2.1
        simp only [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, (a4 v o).2.2, (b4 c k).2.2, Finset.sum_mul] at x y
        simp only [x, y, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => show _ = _ * (α g i j * β g s t) by ring
      have z : linearCombination C κ (Finsupp.single 1 1 - e) = 0 := by simp [e2]
      simp only [ev, Finsupp.sum, q, Finset.mul_sum]
      refine Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => Finset.sum_comm.trans (Finset.sum_eq_zero fun t _ => Finset.sum_comm.trans (Finset.sum_eq_zero fun s _ => ?_))))
      have := congrArg (f i v * f' s c * S (a j) (b t) * ·) ((linearCombination_matrix_apply _ _ (i, s) (j, t)).symm.trans (congrFun (congrFun z _) _))
      simp only [Finsupp.sum, Finset.mul_sum, Matrix.zero_apply, mul_zero] at this
      exact (Finset.sum_congr rfl fun _ _ => by ring).trans this⟩
  have : FiniteDimensional C R := finiteDimensional_of_le r2
  obtain ⟨_, γ, c, f'', c1, c2, c3, c4⟩ := exists_matrices_of_subquotient an sR
  have k : ∀ e, annihilatesSubquotient P R' R e → linearCombination C κ e = 0 := fun e z => by_contra fun n => j (r_id an sR.1 sR.2.1 κ.map_mul s1 z n)
  have kl : ∀ {T' T n} {β : Γ → Matrix (Fin n) (Fin n) C} {f : _ → X →ₗ[C] C}, isGroupInvariantSubmodule P T → (∀ u ∈ T, (u ∈ T' ↔ ∀ j, f j u = 0) ∧ ∀ g j, f j (P g u) = ∑ i, f i u * β g i j) → ∀ e, linearCombination C β e = 0 → annihilatesSubquotient P T' T e :=
    fun {T' T n β f} s h e z u m => (h _ (s.kl e u m)).1.2 fun j => by
      simp only [r_ap, Finsupp.sum, map_sum, map_smul, (h u m).2, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => ?_)
      have := congrArg (f i u * ·) ((linearCombination_matrix_apply _ _ i j).symm.trans (congrFun (congrFun z _) _))
      simp only [Finsupp.sum, Finset.mul_sum, Matrix.zero_apply, mul_zero] at this
      exact (Finset.sum_congr rfl fun _ _ => by ring).trans this
  have one := r_dim ⟨⟨fun g => (α g⁻¹)ᵀ, by simp⟩, fun g k => by simp⟩ γ β ((t _ _ α γ ta).2 ⟨c1, fun i j => ⟨_, r2 (c2 i), _, fun g => c3 g i j⟩⟩) (by simpa using s1) fun e z =>
    r_ker κ γ.map_mul γ.map_one c1 (fun e z => k e (kl sR.2.1 (fun u m => ⟨(c4 u m).1, (c4 u m).2.2⟩) e z)) (show linearCombination C (fun g => α g ⊗ₖ β g) e = 0 by simpa using z)
  refine ne T' T t1 t2 sT fun e m z => kl sT.2.1 (fun u m => ⟨(b4 u m).1, (b4 u m).2.2⟩) e (Matrix.ext fun x y => ?_)
  refine (linearCombination_matrix_apply ..).trans (Eq.trans (Finset.sum_congr rfl fun g o => ?_) ((linearCombination_matrix_apply _ _ (0, x) (0, y)).symm.trans (congrFun (congrFun (k e fun c o => r1 (z c (r2 o))) _) _)))
  have : α g = 1 := by simpa using one _ (inv_mem (m g o))
  simp [κ, this]
theorem r_sup {I : Type} (M : I → Submodule C X) (s : ∀ i, isGroupInvariantSubmodule P (M i)) (sB : isGroupInvariantSubmodule P B) (h : isSimpleSubquotient P D Z) [FiniteDimensional C Z] (l : B ≤ D) (l' : Z ≤ B ⊔ ⨆ i, M i) : ∃ i, ∀ b, annihilatesSubquotient P B (M i) b → annihilatesSubquotient P D Z b := by
  classical
  by_contra! no
  let F := fun W => isGroupInvariantSubmodule P W ∧ ∃ b, annihilatesSubquotient P B W b ∧ ¬ annihilatesSubquotient P D Z b
  have sb : ∀ {W W'}, isGroupInvariantSubmodule P W → isGroupInvariantSubmodule P W' → isGroupInvariantSubmodule P (W ⊔ W') := fun {W W'} a b g => (sup_le (fun c m => mem_sup_left (a g c m)) fun c m => mem_sup_right (b g c m) : _ ≤ (W ⊔ W').comap (P g))
  have su : ∀ {W W'}, F W → F W' → F (W ⊔ W') := fun {W W'} ⟨a, b, b1, b2⟩ ⟨a', b', b3, b4⟩ => ⟨sb a a', by_contra fun n =>
    (r_spl an h an (sb sB a') fun e k => by_contra fun o => n ⟨e, k, o⟩).elim (fun k => b4 (k b' (sup_le (sB.kl b') b3 : _ ≤ B.comap (linearCombination C P b')))) fun k =>
      b2 (k b (sup_le (fun c m => mem_sup_left (b1 c m)) fun c m => mem_sup_right (a'.kl b c m) : _ ≤ (B ⊔ W').comap (linearCombination C P b)))⟩
  have f0 : F B := ⟨sB, _, sB.kl _, r_one an h⟩
  obtain ⟨t, ht⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ ((fg_iff_compact Z).1 ((fg_iff_finiteDimensional Z).2 ‹_›)) (fun i : Option I => i.elim B M) (by rwa [iSup_option])
  obtain ⟨-, b, b1, b2⟩ : F (t.sup fun i => i.elim B M) := Finset.sup_induction ⟨fun g c m => by simp [mem_bot C |>.1 m], _, fun c m => by simp [mem_bot C |>.1 m], r_one an h⟩ (fun _ a _ => su a) (by rintro (_ | i) -; exacts [f0, ⟨s i, no i⟩])
  exact b2 fun c m => l (b1 c (by rw [Finset.sup_eq_iSup]; exact ht m))
end ProPGrothendieck.VirtuallySolubleAction
