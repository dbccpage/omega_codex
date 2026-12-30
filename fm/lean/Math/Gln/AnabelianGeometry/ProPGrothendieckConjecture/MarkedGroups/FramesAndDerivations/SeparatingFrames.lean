import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.CommutatorForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FramesAtMarks.FrameForEachMark
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.CappedGroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.MarkedSurfaceGroups (ClosedSurfaceCharacters)
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem sd_cen (N : FrameMarks X) {c y} (h : y * N.x c * y⁻¹ = N.x c) {l} (o : l ∈ ClosedSurfaceCharacters p N.x) : l y = 1 := by
  obtain ⟨h1, -, h3⟩ := CuspedSurfaceGroupWeights.cuspDifferenceLowersWeight_holds₂ p X.odd X.Q _ _ _ _ _ X.pro N.ms
  have sf : N.x c ∈ ProcyclicUniformWeights.Cyc (N.x c) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  exact Subgroup.topologicalClosure_minimal (t := l.ker) _ (Subgroup.zpowers_le.2 (o.2 c)) (isClosed_singleton.preimage o.1) (h3 c c y _ (h1 c).1 sf (h.symm ▸ sf)).2
theorem mem_markCharacters_of_succ_marks_eq_one (N : FrameMarks X) {l : X.Q →* Multiplicative ℤ_[p]} (o : Continuous l) (h : ∀ c : Fin N.n, l (N.x c.succ) = 1) : l ∈ ClosedSurfaceCharacters p N.x := ⟨o, Fin.cases (by
  have := congrArg l N.ms.2.2.1
  rw [CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn, Finset.prod_eq_one fun i _ => by simp [mul_assoc], Fin.prod_univ_succ,
    Finset.prod_eq_one fun i _ => by exact h i] at this
  simpa using this) h⟩
theorem exists_element_separating_frames (M : FramedMarkedGroup X) (hg : 1 ≤ M.N.g) {c c'} (n : c ≠ c') : ∃ a, (∀ l ∈ ClosedSurfaceCharacters p M.N.x, ∀ y, l (M.B.κ (M.φ a) y) = l y) ∧
    ∃ τ : _ → M.B.Q, (∀ d, X.κ a (M.ζ d) = M.f (τ d) * M.ζ d) ∧ ∃ l ∈ ClosedSurfaceCharacters p M.N.x, l (τ c) ≠ l (τ c') := by
  obtain ⟨h, -⟩ | ⟨-, -, h⟩ := M.N.mo
  · omega
  obtain ⟨_, ⟨b, hb, rfl⟩, t, t', h1, h2, h3, l, o, h4⟩ := h c c' n
  have := M.B.inn.1
  obtain ⟨_, ⟨y, rfl⟩, _, ⟨a, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (((sup_comm _ _).trans M.auxiliaryFullCondition.2.2.2.2.1).ge (Subgroup.mem_top b))
  obtain ⟨q, rfl⟩ := M.N.fu.2.1 y
  have x : X.χ a = 1 := X.geo.2.2.1 (M.auxiliaryFullCondition.2.2.1.ge ((M.B.G.mul_mem_cancel_left (M.B.inn.2 ⟨_, rfl⟩)).1 hb))
  simp only [map_mul, MulAut.mul_apply, (M.N.fu.2.2 1 _).2, MulAut.conj_apply, map_inv, mul_inv_cancel_comm] at h1 h2 h3
  choose τ hτ using fun c => (M.lop a c).2
  replace hτ : ∀ c, X.κ a (M.ζ c) = M.f (τ c) * M.ζ c := fun c => by rw [hτ, inv_mul_cancel_right]
  have k : ∀ {d s}, q * M.B.κ (M.φ a) (M.N.x d) * q⁻¹ = s * M.N.x d * s⁻¹ → l s = l q * l (τ d) := fun {d s} e => by
    have u : M.B.κ (M.φ a) (M.N.x d) = τ d * M.N.x d * (τ d)⁻¹ := frame_map_injective₂ M (by
      rw [M.auxiliaryFullCondition.1, map_mul, map_mul, ← mul_inv_eq_iff_eq_mul.2 (M.gen.2.2.1 d _), map_mul, map_mul, map_inv, (M.lop a d).1, x, hτ]
      simp [mul_assoc])
    have := sd_cen M.N (c := d) (y := s⁻¹ * (q * τ d)) (by
      rw [show s⁻¹ * (q * τ d) * M.N.x d * (s⁻¹ * (q * τ d))⁻¹ = s⁻¹ * (q * (τ d * M.N.x d * (τ d)⁻¹) * q⁻¹) * s by group, ← u, e]; group) o
    rwa [map_mul, map_inv, inv_mul_eq_one, map_mul] at this
  exact ⟨a, h1, τ, hτ, l, o, fun e => h4 (by rw [k h2, k h3, e])⟩
theorem diagonal_one_neg_one_mem_sp (g : ℕ) : Matrix.diagonal (Sum.elim 1 (-1)) ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p] := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  ext (i | i) (j | j) <;> simp [Matrix.J]
theorem sd_of (sy : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.SymbolCalculus) : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.SymbolsPositiveGenus := by
  intro p _ X M hg c c' n
  obtain ⟨A, L, ψ, r, h, S, ⟨-, -, kk, ra, rζ, rκ, -⟩, hS, sq, -⟩ := exists_frame_for_each_mark cappedGroupAction_holds M hg
  obtain ⟨a, a1, τ, a2, m, o, a3⟩ := exists_element_separating_frames M hg n
  obtain ⟨w, hw⟩ := (sy p X M hg).1.1 _ (diagonal_one_neg_one_mem_sp M.N.g)
  obtain ⟨v, hv⟩ := k0_b6 unipotent_an_holds w (.single a 1)
  obtain ⟨l, cl, hl⟩ := sd_co (syA L.e ψ _ (h c))
  have cr : Continuous r := (hS c).2.1 ▸ (S c).cr
  have kx : ∀ i : Fin M.N.n, r (M.f (M.N.x i.succ)) = 1 := fun i => kk.ge (mark_succ_mem_capKernel M.N i)
  have ha : ∀ G : A.F, IsKilledByIteratedDifferences ⊤ 2 G → ∀ y, G (A.κ (ψ a) y) = G y := fun G b y => by
    obtain ⟨_, u, rfl⟩ := (S c).su y
    obtain ⟨x, rfl⟩ := (hS c).2.2.le u
    rw [(hS c).2.1, map_mul r, map_mul r, map_inv r, rζ, inv_one, one_mul, mul_one, ← rκ, ← M.auxiliaryFullCondition.1, hl G ⟨b.1, b.2⟩, hl G ⟨b.1, b.2⟩ (r (M.f x))]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [show l i (r (M.f _)) = l i (r (M.f x)) from a1 ((l i).comp (r.comp M.f)) (mem_markCharacters_of_succ_marks_eq_one M.N ((cl i).comp (cr.comp M.con.2.1)) fun k => (congrArg (l i) (kx k)).trans (map_one _)) x]
  have hb : ∀ d k (f : A.F), IsKilledByIteratedDifferences ⊤ k f → ev ((S d).T v) f = ev ((S d).T w) (eu (X := syA L.e ψ _ (h d)) (.single a 1) f) - eu (X := syA L.e ψ _ (h d)) (.single a 1) (ev ((S d).T w) f) := fun d k f b => by
    have := (S d).ad hv (c := k) ⟨b.1, b.2⟩
    rwa [(hS d).1, Finsupp.mapDomain_single] at this
  have tt : ∀ d, isCoderivationLevelThree (X := A) (ev (X := syA L.e ψ _ (h d)) ((S d).T w)) := fun d => isCoderivationLevelThree_of_evOp (X := syA L.e ψ _ (h d)) (ev_ev unipotent_an_holds ((S d).T w))
  have nn : ∀ d, isCoderivationLevelThree (X := A) (eu (X := syA L.e ψ _ (h d)) (.single a 1)) := fun d => isCoderivationLevelThree_of_evOp (X := syA L.e ψ _ (h d)) (evOp_eu _)
  have tw : ∀ d (G : A.F), IsKilledByIteratedDifferences ⊤ 2 G → ∀ y, ev ((S d).T w) G y = ∑ k, ((l k y).toAdd * (Sum.elim 1 (-1) : HandleIndex M.N.g → ℚ_[p]) k : ℚ_[p]) • (G (A.z (L.e k)) - G 1) := fun d G b y => by
    have b' := (tt d).1 _ _ b
    rw [hl _ ⟨b'.1, b'.2⟩, evOp_apply_one_eq_zero unipotent_an_holds (ev_ev unipotent_an_holds ((S d).T w)) (c := 2) ⟨b.1, b.2⟩, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul, sub_zero]
    refine congrArg _ ((Sy_iff_ev_eq_rightDifferenceAction.1 ((sq _ _ _).1 hw d).1 G ⟨b.1, b.2⟩ k).trans ?_)
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_smul]
    rw [show rightDifferenceAction (syA L.e ψ _ (h d)) (ia k) = _ from rightDifferenceAction_i (X := syA L.e ψ _ (h d)) k]
    simp
  choose s s1 s2 using fun d => exists_sy_and_hs unipotent_an_holds unipotent_k0_holds ((S d).T v) 1 fun f b => by
    have b' : IsKilledByIteratedDifferences (X := A) ⊤ 2 f := ⟨b.1, b.2⟩
    rw [hb d _ f b', sd_kill L.e ha b', sd_kill L.e ha ((tt d).1 _ _ b'), k0_zero (ev_ev unipotent_an_holds _), sub_self]
    exact (evP ⊤ 1).zero_mem
  refine ⟨s, ⟨v, (sq _ _ _).2 fun d => ⟨s1 d, (s2 d).2⟩⟩, fun e => a3 ?_⟩
  have z := commutatorForm_nondegenerate (X := syA L.e ψ _ (h c)) (fun k => (l k (r (X.κ a (M.ζ c')) * (r (X.κ a (M.ζ c)))⁻¹)).toAdd * (Sum.elim 1 (-1) : HandleIndex M.N.g → ℚ_[p]) k) fun F b i => by
    have b' : IsKilledByIteratedDifferences (X := A) ⊤ 3 F := ⟨b.1, b.2⟩
    have := sd_key (tt c) (tt c') (nn c) (nn c') (fun f u => funext fun y => (tw c f u y).trans (tw c' f u y).symm) (fun f u => sd_kill L.e ha u) (fun f u => sd_dif L.e ha u) b' (A.z (L.e i))
    rw [← hb c _ F b', ← hb c' _ F b', tw c _ (polynomial_two_commutatorForm b' _), commutatorForm_one_right, show ev ((S c).T v) F (A.z (L.e i)) = _ from s1 c F b i, show ev ((S c').T v) F (A.z (L.e i)) = _ from s1 c' F ⟨b.1, b.2⟩ i, e, sub_self] at this
    simp only [sub_zero] at this
    exact this.symm
  obtain ⟨m', cm, hm⟩ := exists_continuous_hom_padicInt_eq A.pro A.fr fun i => (m (M.B.z (M.N.e (.inl (L.e.symm i))))).toAdd
  have mm : ∀ y, m' (r (M.f y)) = m y := continuous_hom_ext_free_generators₂ M.B.pro M.B.fr (a := m'.comp (r.comp M.f)) (cm.comp (cr.comp M.con.2.1)) o.1 fun i => by
    obtain ⟨i | i, rfl⟩ := M.N.e.surjective i
    · show m' (r (M.f _)) = _
      rw [show M.f _ = M.a i from congrFun M.gen.1 _, ra]
      simpa using hm (L.e i)
    · rw [← M.N.gen]
      exact ((congrArg m' (kx i)).trans (map_one _)).trans (o.2 _).symm
  have y := hl (fun y => ((m' y).toAdd : ℚ_[p]) • (1 : ℂ_[p])) (polynomial_two_of_additive₂ ((continuous_subtype_val.comp (continuous_toAdd.comp cm)).smul continuous_const) fun x y => by simp [add_smul])
    (r (X.κ a (M.ζ c')) * (r (X.κ a (M.ζ c)))⁻¹)
  rw [Finset.sum_eq_zero fun k _ => by rw [(mul_eq_zero.1 (z k)).resolve_right (by rcases k with k | k <;> simp), zero_smul]] at y
  simp only [a2, map_mul, map_inv, rζ, mul_one, mm, map_one, toAdd_one, PadicInt.coe_zero, zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false, PadicInt.coe_eq_zero, toAdd_eq_zero, mul_inv_eq_one] at y
  exact y.symm
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
