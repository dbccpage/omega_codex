import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.SeriesOnDisc

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {ψ c ψ' c' : Q → ℂ_[p]}
theorem cocycle_comp_mulAut (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (κ : MulAut Q) (k : Continuous κ) (o : ∀ u, κ u ∈ O ↔ u ∈ O) : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ∘ κ) (c ∘ κ) :=
  ⟨h.1.comp k.continuousOn fun u m => (o u).2 m, h.2.1.comp k.continuousOn fun u m => (o u).2 m, by simpa using h.2.2.1, fun a m b n => by simpa using h.2.2.2 _ ((o a).2 m) _ ((o b).2 n)⟩
theorem cocycle_galoisExtendCompletion (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (σ : padicAbsGaloisGroup p) : NodalCurveWithGroup.IsCharacterCocyclePair O (galoisExtendCompletion σ ∘ ψ) (galoisExtendCompletion σ ∘ c) :=
  ⟨(galoisExtendCompletion_continuous σ).comp_continuousOn h.1, (galoisExtendCompletion_continuous σ).comp_continuousOn h.2.1, by simp [h.2.2.1], fun a m b n => by simp [h.2.2.2 a m b n]⟩
theorem cocycle_character_sub_one₂ (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ψ - 1) := ⟨h.1, h.1.sub continuousOn_const, h.2.2.1, fun a m b n => ⟨(h.2.2.2 a m b n).1, by simp [(h.2.2.2 a m b n).1]; ring⟩⟩
variable (X) in
def nearOneAutFilter : Filter X.Au where
  sets := {T | HoldsNearIdentity₃ X (· ∈ T)}
  univ_sets := ⟨∅, Set.finite_empty, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨S, h, k⟩ l => ⟨S, h, fun s hs => l (k s hs)⟩
  inter_sets := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ => ⟨S ∪ T, h.union h', fun s hs => ⟨k s (Fx_le_Fx_of_subset Set.subset_union_left hs), k' s (Fx_le_Fx_of_subset Set.subset_union_right hs)⟩⟩
theorem k2_nr {R : X.Au → Prop} : HoldsNearIdentity₃ X R ↔ ∀ᶠ s in nearOneAutFilter X, R s := Iff.rfl
variable (A : Cu X Q)
theorem k2_fil : (⨅ S : Finset X.Ω, principal {e : A.E | e.1.1 ∈ X.PointwiseFixingSubgroup S}) = comap (fun e => e.1.1) (nearOneAutFilter X) := by
  refine le_antisymm ?_ (le_iInf fun S => le_principal_iff.2 ⟨X.PointwiseFixingSubgroup S, ⟨S, S.finite_toSet, fun _ h => h⟩, le_rfl⟩)
  rintro T ⟨U, ⟨S, f, h⟩, k⟩
  exact mem_iInf_of_mem f.toFinset fun e o => k (h _ (by simpa using o))
theorem k2_pi {V : A.P} {g g' : X.Au} (h : g ∈ A.J) (h' : g' ∈ A.J) (e : g • V.1 = g' • V.1) : A.π g = A.π g' := by
  have := A.mp.ur V.1 V.2 _ (mul_mem (inv_mem h) h') (by rw [mul_smul, ← e, inv_smul_smul])
  rwa [A.mp.mul _ (inv_mem h) _ h', co_inv A.mp h, inv_mul_eq_one] at this
theorem form_eq_zero_of_zero_order_one {l : Q → ℂ_[p]} {V : A.P} (h : A.HasZeroOfOrderAtLeast O l V 1) : A.bz 1 l V = 0 := by
  obtain ⟨ρ, b, s, h⟩ := h
  have := h V s.2.1
  rw [sub_self, norm_zero, pow_one] at this
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left this (pow_pos (norm_pos_iff.2 s.1) _))
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) (hO : IsOpen (O : Set Q)) {s g : X.Au} {κ : MulAut Q} (ga : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t)
  (V : A.P) (hg : g ∈ A.LayerAutomorphismSet O) (e : s • V.1 = g • V.1)
include hp hO ga st hg e
theorem form_galois_equivariant_cyclotomicScalar (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c') (o : ∀ u, κ u ∈ O → ψ' (κ u) = X.res s • ψ u ∧ c' (κ u) = X.res s • c u) (b : A.bz ψ' (ψ' - 1) V = 0) :
    cyclotomicScalar (X.res s) * ψ' (A.π g) * A.bz ψ' c' V = X.res s • A.bz ψ c V := by
  have r := affine_matrix_cocycle_comp_openSubgroup A.mp ⟨O, hO⟩ z'
  have k := (fieldNaturality_holds p X hp _ _ _ 2 _ (affine_matrix_cocycle_comp_openSubgroup A.mp ⟨O, hO⟩ z) V.1 V.2).2.1 s
  rw [st, e, th_congr_germ (σ := fun s => !![(ψ' ∘ A.π) s, (c' ∘ A.π) s; 0, 1]) (gm_of_rc_of_forall_mem r fun a m => by
    have q := (ga.2 _ (ga.2 a m.1).2.1).2.2
    rw [show s * (s⁻¹ * a * s) * s⁻¹ = a by group] at q
    have w := o _ (q ▸ m.2)
    rw [← q] at w
    ext i j
    fin_cases i <;> fin_cases j
    · exact w.1.symm
    · exact w.2.symm
    · exact smul_zero (X.res s : padicAbsGaloisGroup p)
    · exact smul_one (X.res s : padicAbsGaloisGroup p))] at k
  have m := th_smul_mul_eq_mul_th fieldNaturality_holds hp V.2 r hg (mem_Fx_singleton_iff.1 (A.mp.ft hg.1))
  have t := cr_coboundary fieldNaturality_holds hp V.2 (rc_character_of_affine r) 1
  simp only [one_mul] at t
  rw [th_affine_eq fieldNaturality_holds hp V.2 r, t.symm.trans b] at m
  have n : ψ' (A.π g) ≠ 0 := left_ne_zero_of_mul_eq_one ((z'.2.2.2 _ hg.2 _ (inv_mem hg.2)).1.symm.trans (by rw [mul_inv_cancel, z'.2.2.1]))
  refine Eq.trans ?_ (congrFun (congrFun k 0) 1)
  generalize th X A.t (fun s => !![(ψ' ∘ A.π) s, (c' ∘ A.π) s; 0, 1]) (g • V.1) = T at m ⊢
  have m0 := congrFun (congrFun m 0) 0
  have m1 := congrFun (congrFun m 0) 1
  simp [Matrix.mul_apply, n] at m0 m1
  rw [m0, zero_mul, zero_add] at m1
  rw [Matrix.smul_apply, m1, smul_eq_mul, mul_assoc]; rfl
theorem k2_row [T2Space Q] {r : ℕ} (x : Fin (r + 1) → Q) (ch : SubgroupLayerCondition O)
    (ec4 : ∀ (ψ : Q → ℂ_[p]) w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ec O x ψ w) ∧ ec O x ψ w ∘ x = w ∧ (∀ u ∈ O, ‖ec O x ψ w u‖ ≤ ‖w‖) ∧ ∀ ψ' c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c → ψ' ∘ x = ψ ∘ x → c ∘ x = w → Set.EqOn ψ' ψ O ∧ Set.EqOn c (ec O x ψ w) O)
    (ri2 : ∀ ψ c V, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c V = A.yv O x ψ V ⬝ᵥ (c ∘ x)) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' 0) (o : ∀ u, ψ' (κ u) = X.res s • ψ u) (b : A.bz ψ' (ψ' - 1) V = 0) (k : Fin r) :
    cyclotomicScalar (X.res s) * ψ' (A.π g) * ∑ j, A.yv O x ψ' V j.succ * mx O x κ ψ' j k = (ψ' (x 0) - 1) * X.res s • A.yv O x ψ V k.succ := by
  have a := ec4 ψ (Pi.single k.succ 1) z
  have a' := ec4 _ (Pi.single k.succ 1) (cocycle_comp_mulAut z' κ ga.1 (ch κ ga.1))
  have ci : Continuous κ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) ga.1
  have y := cocycle_comp_mulAut a'.1 κ.symm ci (ch _ ci)
  rw [show (ψ' ∘ κ) ∘ κ.symm = ψ' from funext fun u => by simp] at y
  have q := (a'.2.2.2 _ _ (cocycle_galoisExtendCompletion a.1 (X.res s)) (funext fun i => (o _).symm) (funext fun i => by
    rw [Function.comp_assoc, a.2.1, Function.comp_apply, Pi.apply_single (fun _ => galoisExtendCompletion (X.res s)) (fun _ => map_zero _), map_one])).2
  have w := form_galois_equivariant_cyclotomicScalar A hp hO ga st V hg e a.1 y (fun u m => ⟨o u, by rw [Function.comp_apply, κ.symm_apply_apply]; exact (q ((ch κ ga.1 u).1 m)).symm⟩) b
  rw [ri2 _ _ _ y] at w
  rw [ri2 _ _ _ (cocycle_character_sub_one₂ z')] at b
  rw [show A.yv O x ψ V k.succ = A.bz ψ _ V from rfl, ← w]
  simp only [mx, Matrix.of_apply]
  generalize ec O x (ψ' ∘ κ) (Pi.single k.succ 1) ∘ κ.symm = d
  simp only [dotProduct, Fin.sum_univ_succ, Function.comp_apply, Pi.sub_apply, Pi.one_apply] at b ⊢
  rw [show ∑ j : Fin r, A.yv O x ψ' V j.succ * ((ψ' (x 0) - 1) * d (x j.succ) - (ψ' (x j.succ) - 1) * d (x 0)) =
    (ψ' (x 0) - 1) * ∑ j : Fin r, A.yv O x ψ' V j.succ * d (x j.succ) - d (x 0) * ∑ j : Fin r, A.yv O x ψ' V j.succ * (ψ' (x j.succ) - 1) from by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
  linear_combination (-(cyclotomicScalar (X.res s) * ψ' (A.π g) * d (x 0))) * b
end ProPGrothendieck.HyperbolicCurves
