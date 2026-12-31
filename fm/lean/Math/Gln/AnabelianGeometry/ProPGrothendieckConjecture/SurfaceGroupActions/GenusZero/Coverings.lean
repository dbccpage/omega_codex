import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.InnerDerivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.ExtendedHomomorphisms

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
theorem sum_fiber_eq_zero_of_sum_pow_mul_eq_zero {K n : Type} [Field K] [Fintype n] (x d : n → K) (h : ∀ j : ℕ, ∑ a, x a ^ j * d a = 0) (z : K) : ∑ a with x a = z, d a = 0 := by
  have e : ∀ P : Polynomial K, ∑ a, P.eval (x a) * d a = 0 := fun P => P.induction_on' (fun _ _ u v => by simp [add_mul, Finset.sum_add_distrib, u, v])
    fun j c => by simp [mul_assoc, ← Finset.mul_sum, h]
  have := e (∏ b ∈ (Finset.univ.image x).erase z, (.X - .C b))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this
  refine (mul_eq_zero.1 (.trans ?_ this)).resolve_left (Finset.prod_ne_zero_iff.2 fun b (m : b ∈ (Finset.univ.image x).erase z) => sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm)
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with u
  exacts [u ▸ rfl, by rw [Finset.prod_eq_zero (i := x a) (by simp [u]) (sub_self _), zero_mul]]
theorem exists_hom_eq_zero_of_kernels_cover {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {ι : Type} (s : Finset ι) (φ : ι → X.F) (h : ∀ i, IsZeroExtendedHom O (φ i)) (c : ∀ y ∈ O, ∃ i ∈ s, φ i y = 0) : ∃ i ∈ s, φ i = 0 := by
  let ψ : ι → O →* Multiplicative ℂ_[p] := fun i => .mk' (fun y => .ofAdd (φ i y)) fun x y => (h i).2.2 _ x.2 _ y.2
  obtain ⟨i, m, u⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (s := s) (H := fun i => (ψ i).ker) (g := 1) (Set.eq_univ_of_forall fun y => by simpa using! c y y.2)
  refine ⟨i, m, funext fun y => by_contra fun v => ?_⟩
  have := (map_pow _ _ _).symm.trans ((ψ i).ker.pow_index_mem ⟨y, by_contra fun w => v ((h i).2.1 y w)⟩)
  exact v ((nsmul_eq_zero_iff.1 (congrArg Multiplicative.toAdd this)).resolve_right u.1)
theorem NZ_of_AN_RP_OP_HA (an : LogarithmConvergenceBounds₂) (rp : FamiliesFromGenerators₂) (op : FamilyOperatorExists) (ha : LayerCohomologyBasis) : TraceKillingKillsHoms := by
  intro p _ X w ν T0 O f nt o0 tr st nm hf
  obtain ⟨T, o, pl, -⟩ := op p X w ν nt
  have t0 : ∀ (V : Subgroup X.Q) c f, IsOpen (V : Set X.Q) → IsKilledByIteratedDifferences V c f → T0 f = T f := fun V c f u m => by
    obtain ⟨k, r, φ, c, -, e, -⟩ := ((an p X).2 V c u).2.2
    obtain ⟨x, rfl⟩ := e _ m
    rw [o0 _ r φ c, o _ r φ c]
  have ho : ∀ f, IsZeroExtendedHom O f → IsZeroExtendedHom O (T f) := fun f m => by
    obtain ⟨d, r, φ, a, b⟩ := ha.1 p X O st
    have e := (ha.2 p X _ r φ O a b).2.2.1
    obtain ⟨x, rfl⟩ := (e f).2 m
    exact (e _).1 ⟨_, o _ r φ a x⟩
  have lb : ∀ f, IsZeroExtendedHom O f → ∀ j : ℕ, IsKilledByIteratedDifferences O (2 * j + 2) (f ^ (j + 1)) ∧ T (f ^ (j + 1)) = ((j + 1 : ℕ) : ℂ_[p]) • (f ^ j * T f) := fun f m j => by
    induction j with
    | zero => simpa using unipotent_two_of_extendedHom O f m
    | succ j i =>
      rw [pow_succ f (j + 1), (pl O _ _ _ st.1 i.1 (unipotent_mono (unipotent_two_of_extendedHom O f m) le_rfl (by omega))).2.1, i.2]
      exact ⟨degreeBelow_mul_of_add_eq _ _ _ _ _ rfl i.1 (unipotent_two_of_extendedHom O f m), funext fun y => by simp; ring⟩
  have := O.quotient_finite_of_isOpen st.1
  have := Fintype.ofFinite (X.Q ⧸ O)
  obtain ⟨g, g1, g2⟩ : ∃ s : X.Q ⧸ O → X.Q, (∀ x, (s x : X.Q ⧸ O) = x) ∧ s 1 = 1 := ⟨fun x => if x = 1 then 1 else x.out, fun x => by dsimp only; split_ifs with e <;> simp [e], if_pos rfl⟩
  obtain ⟨F, e⟩ : ∃ F : X.Q ⧸ O → X.F, ∀ a q, F a q = f ((g a)⁻¹ * q * g a) := ⟨_, fun _ _ => rfl⟩
  have hF : ∀ a, IsZeroExtendedHom O (F a) := fun a => ⟨(hf.1.comp (by fun_prop)).congr fun q => (e a q).symm, fun x m => (e a x).trans (hf.2.1 _ fun u => m (by simpa [mul_assoc] using nm.conj_mem _ u (g a))),
    fun x m y u => by rw [e, e, e, ← hf.2.2 _ (nm.conj_mem' _ m _) _ (nm.conj_mem' _ u _)]; simp [mul_assoc]⟩
  obtain ⟨c, P, ρ, c0, fa, fi, r⟩ := IK_of_AN an p X O f Unit _ g st.1 hf (by simpa only [g1] using! Function.bijective_id)
  obtain ⟨N, n⟩ := (rp.2 p X Unit _ ρ fa).2.2.2.1 fi
  have z : ∀ y (j : ℕ), ∑ a, F a y ^ j * T (F a) y = 0 := fun y j => by
    have u : ∑ a, (fun q => ρ q a a (.single () (j + 1))) = (c ^ (j + 1) / (j + 1).factorial) • ∑ a, F a ^ (j + 1) := funext fun q => by
      have := congrArg (MvPowerSeries.coeff (.single () (j + 1))) (trace_units_conj P (ρ q))
      simp only [trace, diag, map_sum, MvPowerSeries.coeff_apply, r] at this
      simp only [Finset.sum_apply, ← this, Finset.mul_sum, Pi.smul_apply, Pi.pow_apply, e, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with m
      exacts [by simp [mul_pow, mul_div_right_comm], by simp [hf.2.1 _ m]]
    have v := congrArg (MvPowerSeries.coeff (.single () (j + 1))) (tr _ ρ fa fi y)
    simp only [trace, diag, map_sum, MvPowerSeries.coeff_apply, cw, t0 _ _ _ N.isOpen (n _ _ _)] at v
    have : _ = (0 : ℂ_[p]) := (congrFun ((map_sum T _ _).symm.trans (congrArg T u)) y).symm.trans ((Finset.sum_apply _ _ _).trans v)
    simpa [(lb _ (hF _) j).2, ← Finset.mul_sum, c0, Nat.factorial_ne_zero, Nat.cast_add_one_ne_zero] using this
  obtain ⟨i, m, u⟩ := exists_hom_eq_zero_of_kernels_cover (O := O) {i | ∀ a ∈ i, F a ≠ f} (fun i : Option _ => i.elim (T f) (F · - f))
    (fun i => i.rec (ho f hf) fun a => (zeroExtendedHomsPadicComplex O).sub_mem (hF a) hf) fun y _ => by_contra fun k => k ⟨none, by simp, by
      have := sum_fiber_eq_zero_of_sum_pow_mul_eq_zero _ _ (z y) (f y)
      rw [Finset.sum_congr rfl (g := fun _ => T f y) fun a m => by
        rw [show F a = f from by_contra fun v => k ⟨a, by simpa using v, sub_eq_zero.2 (Finset.mem_filter.1 m).2⟩], Finset.sum_const, nsmul_eq_zero_iff] at this
      exact this.resolve_right (Finset.card_ne_zero_of_mem (a := 1) (by simp [e, g2]))⟩
  cases i
  exacts [(t0 O 2 f st.1 (unipotent_two_of_extendedHom O f hf)).trans u, absurd (sub_eq_zero.1 u) (by simpa using m)]
end ProPGrothendieck.SurfaceGroupOuterActions.K
