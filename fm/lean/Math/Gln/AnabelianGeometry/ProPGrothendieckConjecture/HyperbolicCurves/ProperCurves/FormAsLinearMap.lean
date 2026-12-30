import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.VanishingGerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ZerosLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
section
variable {R : Type} [Field R] {h : ℕ}
theorem mul_eq_zero_of_symplectic_single_swap (i : Ix h) (a : R) (w : Ix h → R) (u : sy (Pi.single i.swap a) w = 0) : a * w i = 0 := by
  rcases i with i | i <;> simpa [sy, Pi.single_apply] using u
theorem q3_ne (i : Ix h) : i ≠ i.swap := by rcases i with i | i <;> simp
def formLinearMap (u : Ix h → R) : (Ix h → R) →ₗ[R] R := ⟨⟨sy u, symplecticForm_add_right₂ u⟩, fun a v => symplecticForm_smul_right₂ a u v⟩
theorem q3_dim (u : Ix h → R) : 2 * h ≤ Module.finrank R (LinearMap.ker (formLinearMap u)) + 1 := by
  have a := (formLinearMap u).finrank_range_add_finrank_ker
  have b := (LinearMap.range (formLinearMap u)).finrank_le
  simp only [Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at a b
  omega
end
variable {p : ℕ} [Fact p.Prime]
theorem q3_sum (hp : p ≠ 2) {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (A : Cu X Q) {O : Subgroup Q}
    (o : IsOpen (O : Set Q)) {ψ : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {I : Type} (a : I → ℂ_[p]) (c : I → Q → ℂ_[p]) (hc : ∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (c j)) (s : Finset I) :
    NodalCurveWithGroup.IsCharacterCocyclePair O ψ (∑ j ∈ s, a j • c j) ∧ A.bz ψ (∑ j ∈ s, a j • c j) = ∑ j ∈ s, a j • A.bz ψ (c j) := by
  have co := fun c h => ((co_holds p X hp A.t A.B A.J Q A.π A.mp ⟨O, o⟩).2 ψ c h).2.1
  induction s using Finset.cons_induction with
  | empty => exact ⟨z, by simpa using co 0 z 1 0 z⟩
  | cons j s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih.2]
    refine ⟨⟨z.1, ((hc j).2.1.const_smul _).add ih.1.2.1, z.2.2.1, fun u hu w hw => ⟨(z.2.2.2 u hu w hw).1, ?_⟩⟩, co _ (hc j) _ _ ih.1⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ((hc j).2.2.2 u hu w hw).2, (ih.1.2.2.2 u hu w hw).2]
    ring
theorem q3_of (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (rj : ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows) (cq : ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (q2 : ProPGrothendieck.HyperbolicCurves.Q2) : ProPGrothendieck.HyperbolicCurves.Q3 := by
  obtain ⟨qe, qw, qv, qc, -⟩ := hB
  intro p _ Y S O h x sx ch X A tg nc _ r i e σ m en km ky
  have hp := Y.odd
  replace q2 := q2 p Y S O h x sx ch X A tg nc r i e σ m
  obtain ⟨e1, e2, e4⟩ := qe p Y S O h x sx ch
  obtain ⟨w1, w2⟩ := qw p Y S O h x sx ch
  replace rj := rj p Y S O h x sx ch X A i
  have xO : ∀ i, x i ∈ O := fun i => let ⟨z, hz, _⟩ := sx.2; hz i ▸ (z i).2
  have ks : ∀ (ψ : CharacterSpace₂ p O) j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 (kc O x i ψ.1 j) ∧ kc O x i ψ.1 j ∘ x = kv i j (ψ.1 ∘ x - 1) := fun ψ j =>
    Classical.epsilon_spec (p := fun c => NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c ∧ c ∘ x = kv i j (ψ.1 ∘ x - 1)) (((e4 ψ.1 _ ψ.2.1).2 (by rw [symplecticForm_koszulVector]; ring)).imp fun _ u => ⟨u.1, u.2.1⟩)
  have ne := fun j => (en.2 (e j)).1 ⟨j, rfl⟩
  have inj : ∀ f : AnalyticFunctionAlgebra₂ p O, (∀ ζ, Tr ζ → f.1 ζ = 0) → f = 0 := fun f u => by
    by_contra c
    exact (qc p Y S O h x sx ch).2.1 ⟨f.1, f.2, fun e => c (Subtype.ext e), fun ζ t e => e (u ζ t)⟩
  let δ : AnalyticFunctionAlgebra₂ p O := ⟨fun ψ => ψ.1 (x i) - 1, sub_mem (w1 (x i)) (one_mem _)⟩
  have δ0 : δ ≠ 0 := fun e => by
    obtain ⟨ψ, h⟩ := (e1 fun _ => p + 1).1 fun _ => by
      rw [add_sub_cancel_right, mp_norm_p]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    have : ψ.1 (x i) - 1 = 0 := congrFun (congrArg Subtype.val e) ψ
    rw [show ψ.1 (x i) = p + 1 from congrFun h i, add_sub_cancel_right, Nat.cast_eq_zero] at this
    exact (Fact.out : p.Prime).ne_zero this
  refine ⟨fun f h => inj f fun ζ t => h ⟨ζ, t⟩, fun ζ q h z => ?_, fun v H => ?_, δ, δ0, fun ζ H => ⟨fun y0 => ?_, fun S hS => ?_⟩⟩
  · refine congrFun ((zeros_lemma_holds p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ (isValueCombination_mvPolynomial_eval (fun V (j : Fin r) => A.bz ζ.1.1 (kc O x i ζ.1.1 (e j)) V) (fun j => (rj i).2.2.1 ζ.1 _ ζ.2 (ks ζ.1 _).1) q) ?_) z
    have h' := frequently_cofinite_iff_infinite.1 ((frequently_comap (f := fun V : A.P => X.ev V A.t)).1 h)
    refine Set.Infinite.mono ?_ h'
    rintro c ⟨V, u, w⟩
    exact ⟨V, w, u⟩
  · obtain ⟨l, k, V, lf, -⟩ := ky Set.univ univ_mem
    change Fin r → AnalyticFunctionAlgebra₂ p O at v
    obtain ⟨w3, w4⟩ := w2 l lf.hb.1
    have wt : ∀ a (s : Finset (Fin r)), IsAnalyticAlongLineWithGrowth l (1 / ((1 : ℕ) + 1) + 0) (∑ j ∈ s, (fun ψ : CharacterSpace₂ p O => A.bz ψ.1 (kc O x i ψ.1 (e j)) (V a)) * (v j).1) := fun a s => by
      have u := fun j => w4 _ _ (((rj j).2.2.2 l lf.hb.1).2 (V a) 1 _ one_pos (lf.hb.2.2 a) rfl).1
      induction s using Finset.cons_induction with
      | empty => simpa using ((u i).1 _ _ (w3 _ (zero_mem _))).1
      | cons j s _ ih =>
        rw [Finset.sum_cons]
        exact ((w4 _ _ ((u _).1 _ _ (w3 _ (v j).2)).1).1 _ _ ih).2 le_rfl
    refine funext fun j => (mul_eq_zero.1 (inj (δ * v j) fun ζ t => ?_)).resolve_left δ0
    obtain ⟨⟨f, hf, -⟩, u⟩ := (w4 _ _ (w3 _ (δ * v j).2)).2.2 ζ t
    rw [← (u f hf).2.1, germ_eq_zero_of_vanishing_off_zero hp lf.hb.1 t hf ((w4 _ _ (w3 _ (zero_mem _))).2.2 ζ t).1 fun n z ψ o z0 => ?_, map_zero]
    obtain ⟨c1, c2⟩ := q3_sum hp A sx.1 ψ.2.1 (fun j => (v j).1 ψ) _ (fun j => (ks ψ (e j)).1) .univ
    obtain ⟨β, hβ⟩ := lf.bb n z ψ _ o z0 c1 fun a => by
      have := qv p Y S O h x sx ch l _ _ lf.hb.1 (by norm_num) (wt a .univ) (fun ζ t => (Finset.sum_apply _ _ _).trans (H ⟨ζ, t⟩ (V a))) n z ψ o
      rw [c2]
      simpa [mul_comm] using this
    have b : ∀ u, ∑ k, (v k).1 ψ * ((ψ.1 (x i) - 1) * u (e k) - (ψ.1 (x (e k)) - 1) * u i) = β * sy u (ψ.1 ∘ x - 1) := fun u => by
      have : ∑ k, (v k).1 ψ • kv i (e k) (ψ.1 ∘ x - 1) = β • (ψ.1 ∘ x - 1) := funext fun a => by
        simpa [← (ks ψ _).2] using hβ _ (xO a)
      have := congrArg (formLinearMap u) this
      rw [map_sum, map_smul] at this
      simp only [map_smul] at this
      simpa [formLinearMap, symplecticForm_koszulVector] using this
    have b0 := b (Pi.single i.swap 1)
    have b1 := b (Pi.single (e j) 1)
    simp only [Pi.single_apply, (ne _).2, q3_ne i, (ne j).1.symm, en.1.eq_iff, if_false, mul_zero, sub_zero, Finset.sum_const_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at b0 b1
    change (ψ.1 (x i) - 1) * (v j).1 ψ = 0
    rcases mul_eq_zero.1 b0.symm with g | g
    · rw [mul_comm, b1, g, zero_mul]
    · rw [show ψ.1 (x i) - 1 = 0 by simpa using mul_eq_zero_of_symplectic_single_swap i 1 _ g, zero_mul]
  · obtain ⟨ζ, k, t⟩ := ζ
    replace H : ζ.1 (x i) - 1 ≠ 0 := H
    obtain ⟨l₀, -, -, hl₀, -⟩ := e2 ζ
    have z0 : ∀ V, A.bz ζ.1 (ζ.1 - 1) V = 0 := fun V => by
      simpa using congrFun (((rj i).2.2.2 l₀ hl₀).1 k 0 ζ ⟨by simp, fun u hu => by simp [pow_add, pow_mul, t u hu]⟩) V
    have i2 := fun c V u => (rj i).2.1 ζ.1 c V u (z0 V)
    have y2 : ∀ V, (fun k => A.bz ζ.1 (kc O x i ζ.1 k) V) = 0 := fun V => by
      have a := i2 _ V (ks ζ i).1
      rw [(ks ζ i).2, symplecticForm_koszulVector, sub_self, mul_eq_zero_iff_left H] at a
      have s : (fun k => A.bz ζ.1 (kc O x i ζ.1 k) V) = Pi.single i.swap (A.bz ζ.1 (kc O x i ζ.1 i.swap) V) := funext fun k => by
        by_cases c : k = i.swap
        · simp [c]
        rw [Pi.single_eq_of_ne c]
        by_cases c' : k = i
        · exact c' ▸ a
        obtain ⟨j, rfl⟩ := (en.2 k).2 ⟨c', c⟩
        exact congrFun (congrFun y0 V) j
      have := i2 (ζ.1 - 1) V ⟨ζ.2.1.1, ζ.2.1.1.sub continuousOn_const, ζ.2.1.2.2.1, fun u hu w hw => ⟨(ζ.2.1.2.2.2 u hu w hw).1, by
        simp only [Pi.sub_apply, Pi.one_apply, (ζ.2.1.2.2.2 u hu w hw).1]; ring⟩⟩
      rw [z0, mul_zero, s] at this
      rw [s, (mul_eq_zero_iff_right H).1 (mul_eq_zero_of_symplectic_single_swap i _ _ this.symm), Pi.single_zero]
    have fi : LinearMap.ker (formLinearMap (ζ.1 ∘ x - 1)) ≤ A.KernelCocycleValues O x ζ.1 := fun w u => by
      obtain ⟨c, c1, c2, -⟩ := (e4 ζ.1 w ζ.2.1).2 u
      refine Submodule.subset_span ⟨c, c1, c2, funext fun V => (mul_eq_zero_iff_left H).1 ?_⟩
      rw [i2 c V c1, y2]
      simp [sy]
    have a := Submodule.finrank_mono fi
    have b := q3_dim (ζ.1 ∘ x - 1)
    rw [cq p Y S O h x sx ch X A tg nc ζ ⟨k, t⟩] at a
    obtain ⟨-, z, -, c⟩ := sx
    have := c.1
    omega
  · obtain ⟨l, k, V, lf, hV⟩ := ky S hS
    obtain ⟨γ, P, a, u⟩ := q2 ζ l k V en km (sub_ne_zero.1 H) lf
    exact ⟨γ, P, _, u, fun _ => hV _⟩
end ProPGrothendieck.HyperbolicCurves
