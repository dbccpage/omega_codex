import Gln.GaussianModel.AllRanks.DegreeOnePrimes.Hecke
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeIdeals
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Reduction

set_option backward.isDefEq.respectTransparency false

namespace Grand.Refine
open Filter Topology Matrix NumberField GaussianFoundations.Ideles
open RamanujanBound.Cusp (GA global dilate)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {k : ℕ} {I : Type} {l : Filter I} {g c : I → GA k F} {A C : GA k F}

structure Approaches (l : Filter I) (g : I → GA k F) (A : GA k F) : Prop where
  bounded : ∃ X, Tendsto (fun i => (g i).1) l (𝓝 X)
  basis : ∃ (M : I → GL (Fin k) F) (𝔭 : I → FPrime F) (ρ : I → ℝ), Tendsto 𝔭 l cofinite ∧ Tendsto (fun i => (g i * global (M i)).1) l (𝓝 A.1) ∧
    Tendsto (fun i => inorm (g i).det * ρ i) l (𝓝 (inorm A.det)) ∧ ∀ᶠ i in l, ∃ a b, ρ i ≤ ‖(𝔭 i).hom ((M i)⁻¹.1 a b)‖

theorem Approaches.mul_left (h : Approaches l g A) (t : Tendsto c l (𝓝 C)) : Approaches l (fun i => c i * g i) (C * A) := by
  obtain ⟨⟨X, x⟩, M, 𝔭, ρ, large, near, det, pole⟩ := h
  have v := (Units.continuous_val.tendsto _).comp t
  refine ⟨⟨_, v.mul x⟩, M, 𝔭, ρ, large, (v.mul near).congr fun _ => (mul_assoc ..).symm, ?_, pole⟩
  simpa only [map_mul, mul_assoc, Function.comp_apply] using (((continuous_inorm.comp GeneralLinearGroup.continuous_det).tendsto _).comp t).mul det

theorem exists_choice {X : Type*} {𝓕 : Filter X} [𝓕.IsCountablyGenerated] {P : ℝ → X → Prop} (h : ∀ V ∈ 𝓕, ∀ᶠ t in atBot, ∃ x ∈ V, P t x) :
    ∃ f, Tendsto f atBot 𝓕 ∧ ∀ᶠ t in atBot, P t (f t) := by
  obtain ⟨V, b⟩ := 𝓕.exists_antitone_basis
  have (t : ℝ) (N : ℕ) : ∃ x, ∀ m < N, (∃ x ∈ V m, P t x) → x ∈ V m ∧ P t x := by
    induction N with
    | zero => exact (h _ univ_mem).exists.elim fun _ e => e.imp (by simp)
    | succ N ih =>
      by_cases e : ∃ x ∈ V N, P t x
      · exact e.imp fun x a m l _ => ⟨b.2 (Nat.le_of_lt_succ l) a.1, a.2⟩
      · exact ih.imp fun x a m l o => a m ((Nat.le_of_lt_succ l).lt_of_ne fun s => e (s ▸ o)) o
  choose f p using fun t => this t ⌈-t⌉₊
  have (m : ℕ) : ∀ᶠ t in atBot, f t ∈ V m ∧ P t (f t) :=
    ((h _ (b.mem m)).and (tendsto_neg_atBot_atTop.eventually_gt_atTop (m : ℝ))).mono fun t a => p t m (Nat.lt_ceil.2 a.2) a.1
  exact ⟨f, b.1.tendsto_right_iff.2 fun m _ => (this m).mono fun _ => And.left, (this 0).mono fun _ => And.right⟩

theorem tendsto_place : Tendsto (FPrime.place (F := F)) cofinite cofinite := FPrime.place_injective.tendsto_cofinite

theorem norm_place (𝔭 : FPrime F) (a : F) : ‖algebraMap F (𝔭.place.adicCompletion F) a‖ = ‖𝔭.hom a‖ :=
  (FinitePlace.norm_embedding 𝔭.place a).trans (𝔭.adicAbv_place a)

theorem tendsto_primeIdele : Tendsto (fun 𝔭 : FPrime F => (primeIdele 𝔭.place).1) cofinite (𝓝 1) := by
  refine tendsto_sub_nhds_zero_iff.1 (hasBasis_small.tendsto_right_iff.2 fun N z => ?_)
  filter_upwards [FPrime.eventually_norm (Nat.cast_ne_zero (R := F).2 z)] with 𝔭 e
  refine ⟨by simp, fun v => ?_⟩
  obtain rfl | ne := eq_or_ne v 𝔭.place
  · rw [map_sub, ev_primeIdele, map_one, ← map_one (algebraMap F _), ← map_sub, ← map_natCast (algebraMap F _), norm_place, norm_place, e]
    exact 𝔭.mem_ring.1 (sub_mem (𝔭.coe_mem _) (one_mem _))
  · simp [ev_primeIdele_ne ne]

theorem exists_primes (u : Idele F) : ∃ (𝔭 : ℝ → FPrime F) (ϖ : ℝ → Fˣ), Tendsto 𝔭 atBot cofinite ∧
    Tendsto (fun t => (u * dilate F t).1 * algebraMap F _ (ϖ t)) atBot (𝓝 1) ∧ Tendsto (fun t => inorm (u * dilate F t) * ‖(𝔭 t).hom (ϖ t)‖⁻¹) atBot (𝓝 1) := by
  have := (MulOpposite.opHomeomorph (M := Adele F)).symm.secondCountableTopology
  have : SecondCountableTopology (Idele F) := Units.isEmbedding_embedProduct.secondCountableTopology
  obtain ⟨f, lim, e⟩ := exists_choice (𝓕 := comap (fun x : FPrime F × Idele F × Fˣ => (((x.1.p : ℕ) : ℝ), x.2.1)) (atTop ×ˢ 𝓝 1))
    (P := fun t x => u * dilate F t * GaussianFoundations.Ideles.diag x.2.2 = primeIdele x.1.place * x.2.1⁻¹) fun _ m => by
    obtain ⟨⟨B, V⟩, ⟨b, v⟩, sub⟩ := (((basis_sets _).prod (basis_sets _)).comap _).mem_iff.1 m
    have : Tendsto (fun t => ((u * dilate F t : Idele F) : GaussianFoundations.Ideles.Class F)) atBot (comap pos atTop) := by
      simp only [tendsto_comap_iff, Function.comp_def, QuotientGroup.mk_mul, pos_mul]
      refine tendsto_const_nhds.add_atTop ?_
      simpa [pos_mk] using tendsto_id.const_mul_atBot (Nat.cast_pos (α := ℝ).2 (Module.finrank_pos (R := ℚ) (M := F)))
    filter_upwards [this.eventually (FPrime.hecke (FPrime.tendsto_real.eventually_mem b) (QuotientGroup.isOpenMap_coe.image_mem_nhds v))] with t ⟨𝔭, b, w, v, e⟩
    obtain ⟨a, e⟩ := QuotientGroup.eq.1 (show ((u * dilate F t : Idele F) : GaussianFoundations.Ideles.Class F) = ↑(primeIdele 𝔭.place * w⁻¹) by
      rw [QuotientGroup.mk_mul _ (primeIdele _), QuotientGroup.mk_inv, eq_mul_inv_iff_mul_eq, e, mul_comm, inv_mul_cancel_right]; rfl)
    exact ⟨(𝔭, w, a), sub ⟨b, v⟩, eq_inv_mul_iff_mul_eq.1 e⟩
  obtain ⟨large, one⟩ := tendsto_prod_iff'.1 (tendsto_comap_iff.1 lim)
  replace large : Tendsto (fun t => (f t).1) atBot cofinite := tendsto_iff_eventually.2 fun _ h =>
    let ⟨B, b⟩ := (FPrime.eventually_iff.1 h).exists; (large.eventually_ge_atTop B).mono fun _ => b _
  replace one : Tendsto (fun t => (f t).2.1⁻¹) atBot (𝓝 1) := inv_one (G := Idele F) ▸ one.inv
  refine ⟨fun t => (f t).1, fun t => (f t).2.2, large, ?_, ?_⟩
  · exact .congr' (e.mono fun _ e => (congrArg Units.val e).symm)
      (mul_one (1 : Adele F) ▸ (tendsto_primeIdele.comp large).mul ((Units.continuous_val.tendsto _).comp one))
  refine ((continuous_inorm.tendsto' 1 1 (map_one _)).comp one).congr' ?_
  filter_upwards [e, one.eventually units_nhds, (tendsto_place.comp large).eventually (eventually_unit u)] with t e a b
  have x := congrArg inorm e
  have y := congrArg (fun x => ‖(fin (f t).1.place x).1‖) e
  simp only [map_mul, Units.val_mul, norm_mul, a, show ‖(fin (f t).1.place u).1‖ = 1 from b, dilate, fin_realIdele, Units.val_one, one_mul, mul_one,
    fin_diag, norm_place] at y
  rw [map_mul, inorm_diag, mul_one] at x
  rw [x, y.trans (norm_ev_primeIdele _), map_mul, inorm_primeIdele, mul_right_comm, mul_inv_cancel₀ (by simp [(f t).1.p.2.ne_zero]), one_mul]; rfl

theorem dilate_mem (t : ℝ) : (dilate F t).1 ∈ cube F t.exp := ⟨by rw [RamanujanBound.Cusp.arch_dilate, norm_algebraMap']; simp, fun _ => by simp⟩

theorem exists_units {𝔭 : ℝ → FPrime F} (large : Tendsto 𝔭 atBot cofinite) (x : Adele F) :
    ∃ b : ℝ → F, Tendsto (fun t => (dilate F t).1 * algebraMap F _ (b t)) atBot (𝓝 x) ∧ ∀ᶠ t in atBot, 1 ≤ ‖(𝔭 t).hom (b t)‖ := by
  obtain ⟨f, lim, e⟩ := exists_choice (𝓕 := comap (Prod.fst : Adele F × F → _) (𝓝 0))
    (P := fun t y => y.1 = (dilate F t).1 * algebraMap F _ y.2 - x ∧ 1 ≤ ‖(𝔭 t).hom y.2‖) fun _ m => by
    obtain ⟨N, z, sub⟩ := (hasBasis_small.comap _).mem_iff.1 m
    obtain ⟨r, -, dom⟩ := exists_domain_subset F
    have z' := Nat.cast_ne_zero (R := F).2 z
    filter_upwards [large.eventually (FPrime.eventually_norm z'), ((Real.tendsto_exp_atBot.const_mul ‖arch (N : Adele F)‖).mul_const (r + 1)).eventually_le_const
      (u := (N : ℝ)⁻¹) (by simp [z.bot_lt, Nat.pos_of_ne_zero z])] with t unit short
    obtain ⟨y, rfl⟩ : (N : Adele F) * (dilate F t).1 ∣ x := (IsUnit.mul (by simpa only [map_natCast] using z'.isUnit.map (algebraMap F (Adele F))) (Units.isUnit _)).dvd
    obtain ⟨a, m, l⟩ : ∃ a : F, -y + algebraMap F _ a ∈ cube F (r + 1) ∧ 1 ≤ ‖(𝔭 t).hom a‖ := by
      obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain (-y)
      obtain l | l := le_or_gt 1 ‖(𝔭 t).hom a‖
      · exact ⟨a, cube_mono (by simp) (dom m), l⟩
      refine ⟨a - 1, by rw [map_sub, map_one, ← add_sub_assoc]; exact sub_mem_cube (dom m) ⟨by simp, one_mem _⟩, ?_⟩
      rw [map_sub, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using l.ne)]; simp
    have : (N : Adele F) ∈ small F N ‖arch (N : Adele F)‖ := ⟨le_rfl, fun _ => by rw [map_natCast]⟩
    have := small_mono dvd_rfl short (mul_mem_small (mul_mem_small this (dilate_mem t)) m)
    exact ⟨(N * (dilate F t).1 * (-y + algebraMap F _ a), N * a), sub this, by simp only [map_mul, map_natCast]; ring, by rwa [map_mul, norm_mul, unit, one_mul]⟩
  exact ⟨fun t => (f t).2, tendsto_sub_nhds_zero_iff.1 ((tendsto_comap_iff.1 lim).congr' (e.mono fun _ => And.left)), e.mono fun _ => And.right⟩

theorem tendsto_dilate : Tendsto (fun t => (dilate F t).1) atBot (𝓝 (withArch 0 1)) :=
  tendsto_sub_nhds_zero_iff.1 <| hasBasis_small.tendsto_right_iff.2 fun N z =>
    (Real.tendsto_exp_atBot.eventually_le_const (u := (N : ℝ)⁻¹) (by simp [Nat.pos_of_ne_zero z])).mono fun t l => 
      ⟨by rw [map_sub, arch_withArch, sub_zero]; exact (dilate_mem t).1.trans l, fun _ => by simp⟩

open RamanujanBound.Cusp.Volume in
theorem approaches_corner (i : Fin k) (u : Idele F) : Approaches atBot (fun t => corner i (u * dilate F t)) 1 := by
  obtain ⟨𝔭, ϖ, large, one, det⟩ := exists_primes u
  have c : Continuous fun x : Adele F => diagonal (Pi.mulSingle i x : Fin k → _) := .matrix_diagonal (continuous_mulSingle (A := fun _ => Adele F) i)
  refine ⟨⟨_, (c.tendsto _).comp (tendsto_dilate.const_mul u.1)⟩, fun t => corner i (ϖ t), 𝔭, fun t => ‖(𝔭 t).hom (ϖ t)‖⁻¹, large, ?_,
    by simpa only [det_corner, map_one] using det, .of_forall fun t => ⟨i, i, by rw [← map_inv, coe_corner]; simp⟩⟩
  simp only [map_corner, ← map_mul]
  exact (c.tendsto' 1 1 (by simp)).comp one

end Grand.Refine
