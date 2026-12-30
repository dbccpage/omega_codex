import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem r9_holds : ProPGrothendieck.HyperbolicCurves.R9 := by
  rintro p _ Y S _ hh x fr ch X A tg _ rfl r i₀ η l n V en lf x0
  have hp := Y.odd
  have qe3 := (characterDiscOfFreeGroup_holds p Y S ⊤ hh x fr ch).2.2
  obtain ⟨hl, wv, zo⟩ := lf.hb
  obtain ⟨-, w1⟩ := (properRingLawsAndGerms_holds p Y S ⊤ hh x fr ch).2 l hl
  have ri2 := (koszulCocycleRows_holds p Y S ⊤ hh x fr ch X A i₀ i₀).2.1
  have ri4 := fun j => (koszulCocycleRows_holds p Y S ⊤ hh x fr ch X A i₀ j).2.2.2 l hl
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, dp_z0 hl.1, fun u o => (o trivial).elim⟩
  have tζ : ∀ u ∈ (⊤ : Subgroup Y.Q), ζ.1 u ^ p ^ 0 = 1 := fun u _ => one_pow _
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p ⊤, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ (⊤ : Subgroup Y.Q), ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl ζ o).imp fun _ a _ => a
    · exact ⟨ζ, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  have hΨ' : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 u = NormedSpace.exp (z * l u) := fun z o u => (hΨ z o u trivial).trans (one_mul _)
  have ow := fun z o => isExponentialOnLine_and_eq_one hp hl ζ o tζ (Ψ z) (hΨ z o)
  have gj : ∀ φ f, IsGermAt l ζ φ f → (f, φ ∘ Ψ) ∈ k2T p := fun φ f a => ⟨a.1, fun z o => (a.2 z _ o (hΨ z o)).symm⟩
  have gm : ∀ θ φ, IsAnalyticAlongLineWithGrowth l θ φ → ∃ f ∈ ExponentialSumRing (Set.range l), (f, φ ∘ Ψ) ∈ k2T p := fun θ φ o => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 θ φ o).2.2 ζ ⟨0, tζ⟩
    exact ⟨f, by simpa using (b f a).1, gj φ f a⟩
  choose R R1 R3 using fun i (j : Fin r) => gm _ _ ((ri4 (η j)).2 (V i) 1 _ one_pos (zo i) rfl).1
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  replace z1 := norm_pos_iff.1 z1
  have bz : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ i, A.bz (Ψ z).1 ((Ψ z).1 - 1) (V i) = 0 := fun z o i => by rw [(ri4 i₀).1 _ _ _ (ow z o).1, Pi.smul_apply, form_eq_zero_of_zero_order_one A (zo _), smul_zero]
  have d0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → z ≠ 0 → (Ψ z).1 (x i₀) - 1 ≠ 0 := fun z o u v => by
    have y := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ 0 (norm_mul_line_le_inv hl o (u := x i₀) trivial) (by simp)).2.1
    rw [NormedSpace.exp_zero, ← hΨ' z o, v, norm_zero, sub_zero, eq_comm, norm_eq_zero] at y
    exact mul_ne_zero u x0 y
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => A.bz (Ψ z0).1 (kc ⊤ x i₀ (Ψ z0).1 (η j)) (V i)) fun w o => by
    obtain ⟨c, a, a', -⟩ := (qe3 _ (∑ j, w j • kv i₀ (η j) ((Ψ z0).1 ∘ x - 1)) (Ψ z0).2.1).2 (by
      rw [symplectic_sum_smul_koszulVector]; exact Finset.sum_eq_zero fun j _ => by ring)
    obtain ⟨b, e⟩ := lf.bb _ _ _ _ (ow z0 z2).1 z1 a fun i => (mul_eq_zero.1 (by
      rw [ri2 _ _ _ a (bz z0 z2 i), a', symplectic_sum_smul_koszulVector, q2_y0 A (V i) x i₀ qe3 ri2 (Ψ z0).2.1 (bz z0 z2 i) (d0 z0 z2 z1)]
      refine Eq.trans ?_ ((congrArg (((Ψ z0).1 (x i₀) - 1) * ·) (congrFun o i)).trans (mul_zero _))
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
      exact Finset.sum_congr rfl fun j _ => by ring)).resolve_left (d0 z0 z2 z1)
    exact q2_inj en (d0 z0 z2 z1) b (a'.symm.trans (funext fun k => e _ trivial))
  have n0 : HoldsNearIdentity₃ X fun s => s A.t = A.t := ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  refine ⟨ι, fun i j e => by_contra fun o => hι (Matrix.det_zero_of_row_eq o (funext fun k => by simp [e])), .of fun i j => R (ι i) j, fun i j => R1 _ j,
    fun d => hι (det_eq_zero_on_disc_of_series_det _ (fun z => .of fun i (j : Fin r) => A.bz (Ψ z).1 (kc ⊤ x i₀ (Ψ z).1 (η j)) (V (ι i))) (fun i j => R3 _ j) d z0 z2),
    k2_nr.2 (((k2_nr.1 n0).and (k2_nr.1 wv.2)).mono fun s ⟨st, b⟩ κ g o M G u o1 hM i k => ?_)⟩
  obtain rfl : o = ζ := Subtype.ext o1
  have b : ∀ u, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u => by rw [b κ G u trivial, pow_one]; rfl
  have key : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 (κ u) = X.res s • (Ψ ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1 u := fun z o u => by
    rw [hΨ' z o, hΨ' _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u, k2_exp, b u]
  have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) (exp_mem_seriesOnDisc (hl.2 (A.π (g i)) trivial))) (sum_mem (t := Finset.univ) fun j _ => mul_mem (R3 (ι i) j) (gj _ _ (hM j k))))
    (mul_mem (pow_mem (sub_mem (exp_mem_seriesOnDisc (hl.2 (x i₀) trivial)) (one_mem _)) 2) (galoisSeries_mem_seriesOnDisc (X.res s) (R3 (ι i) k))) fun z o => by
      simp only [Prod.snd_mul, Prod.pow_snd, Pi.pow_apply, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply]
      by_cases z0 : z = 0
      · subst z0
        simp [my_apply, signedCocycleCoordinates, hΨ' 0 o]
      have w := q2_row A (V (ι i)) x i₀ qe3 ri2 (Ψ z).2.1 (bz z o _) (d0 z o z0) fr G st ⟨(u i).1, trivial⟩ (u i).2 en ch (Ψ _).2.1 (key z o) k
      rwa [hΨ' z o (A.π _), hΨ' z o (x i₀)] at w
  simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
  rw [smul_eq_C_mul]
  exact y
end ProPGrothendieck.HyperbolicCurves
