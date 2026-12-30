import Gln.AnabelianGeometry.TeichmullerForms.Hecke.WeierstrassDivision

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Rueckert
open Filter Topology Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {x : E}

def analyticFunctions (x : E) : Subring (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  neg_mem' := AnalyticAt.neg

def nullIdeal (x : E) : Ideal (analyticFunctions x) where
  carrier := {f | ∀ᶠ y in 𝓝 x, f.1 y = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' hf hg := (Eventually.and hf hg).mono fun _ h => by simp [h.1, h.2]
  smul_mem' _ _ hf := Eventually.mono hf fun _ h => by simp [h]

def AnalyticGerm (x : E) := analyticFunctions x ⧸ nullIdeal x

instance instCommRingAnalyticGerm : CommRing (AnalyticGerm x) := Ideal.Quotient.commRing _

def germ : analyticFunctions x →+* AnalyticGerm x := Ideal.Quotient.mk _

theorem germ_surjective : Function.Surjective (germ (x := x)) := Ideal.Quotient.mk_surjective

theorem germ_eq_iff {f g : analyticFunctions x} : germ f = germ g ↔ ∀ᶠ y in 𝓝 x, f.1 y = g.1 y :=
  Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun _ => sub_eq_zero))

theorem exists_pullback {π : E → F} {y : F} (hπ : AnalyticAt ℂ π x) (h : π x = y) :
    ∃ φ : AnalyticGerm y →+* AnalyticGerm x,
      ∀ f, φ (germ f) = germ ⟨f.1 ∘ π, AnalyticAt.comp_of_eq f.2 hπ h⟩ := by
  subst h
  let φ : analyticFunctions (π x) →+* analyticFunctions x :=
    { toFun := fun f => ⟨f.1 ∘ π, AnalyticAt.comp f.2 hπ⟩
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨Ideal.quotientMap _ φ fun f hf => hπ.continuousAt.eventually (p := (f.1 · = 0)) hf, fun _ => rfl⟩

theorem eventually_eq_zero_of_lines {f : E → ℂ} (hf : AnalyticAt ℂ f x)
    (h : ∀ v : E, ∀ᶠ s in 𝓝 (0 : ℂ), f (x + s • v) = 0) : ∀ᶠ y in 𝓝 x, f y = 0 := by
  obtain ⟨r, hr, hf⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [ball_mem_nhds x hr] with y hy
  have : AnalyticOnNhd ℂ (fun s : ℂ => f (x + s • (y - x))) (closedBall 0 1) := by
    refine hf.comp (fun s _ => by fun_prop) fun s hs => ?_
    rw [mem_ball_iff_norm] at hy ⊢
    rw [add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hs)).trans_lt hy
  simpa using this.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall 0 1).isPreconnected
    (by simp) (h (y - x)) (x := 1) (by simp)

theorem isUnit_germ {f : analyticFunctions x} (h : f.1 x ≠ 0) : IsUnit (germ f) := by
  refine .of_mul_eq_one (germ ⟨f.1⁻¹, AnalyticAt.inv f.2 h⟩) ?_
  rw [← map_mul, ← map_one germ, germ_eq_iff]
  exact ((AnalyticAt.continuousAt f.2).eventually_ne h).mono fun _ => mul_inv_cancel₀

variable [FiniteDimensional ℂ E]

theorem exists_finite (f : analyticFunctions x) {v : E} {ℓ : E →L[ℂ] ℂ} (hℓ : ℓ v = 1)
    (hv : ¬ ∀ᶠ s in 𝓝 (0 : ℂ), f.1 (x + s • v) = 0) :
    ∃ φ : AnalyticGerm (0 : ℓ.ker) →+* AnalyticGerm x ⧸ Ideal.span {germ f}, φ.Finite := by
  have : CompleteSpace ℓ.ker := FiniteDimensional.complete ℂ _
  let L : E →L[ℂ] ℓ.ker := (ContinuousLinearMap.id ℂ E - ℓ.smulRight v).codRestrict _ (by simp [hℓ])
  let π (y : E) : ℓ.ker × ℂ := (L (y - x), ℓ (y - x))
  let ι (p : ℓ.ker × ℂ) : E := x + ℓ.ker.subtypeL p.1 + p.2 • v
  have hπ : AnalyticAt ℂ π x := ContDiffAt.analyticAt (by fun_prop)
  have hι : AnalyticAt ℂ ι 0 := ContDiffAt.analyticAt (by fun_prop)
  have hπx : π x = 0 := by simp [π]
  have hιπ (y) : ι (π y) = y := by
    change x + (y - x - ℓ (y - x) • v) + ℓ (y - x) • v = y
    abel
  have hcomp (g : analyticFunctions x) := AnalyticAt.comp_of_eq g.2 hι (by simp [ι])
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (mt analyticOrderAt_eq_top.1 hv)
  obtain ⟨φ, hφ⟩ := exists_pullback (y := (0 : ℓ.ker)) (analyticAt_fst.comp hπ) congr($hπx.1)
  let m := Ideal.Quotient.mk (Ideal.span {germ f})
  let _ := (m.comp φ).toAlgebra
  let z : analyticFunctions x := ⟨_, analyticAt_snd.comp hπ⟩
  refine ⟨m.comp φ, Module.Finite.of_surjective
    (Fintype.linearCombination _ fun j : Fin d => m (germ z) ^ (j : ℕ)) fun a => ?_⟩
  obtain ⟨g, rfl⟩ := (Ideal.Quotient.mk_surjective.comp germ_surjective) a
  obtain ⟨q, R, hq, hR, e⟩ := Weierstrass.division (d := d) (hcomp f) (by simp [hd, ι]) (hcomp g)
  let c (j : Fin d) := germ (x := (0 : ℓ.ker)) ⟨_, analyticAt_pi_iff.1 hR j⟩
  have : germ g = germ ⟨_, hq.comp_of_eq hπ hπx⟩ * germ f + ∑ j, φ (c j) * germ z ^ (j : ℕ) := by
    simp only [c, hφ, ← map_pow, ← map_mul, ← map_sum, ← map_add, germ_eq_iff]
    rw [← hπx] at e
    filter_upwards [hπ.continuousAt.eventually e] with y hy
    simpa [hιπ, Weierstrass.poly, z] using hy
  refine ⟨c, ?_⟩
  change ∑ j, m (φ (c j)) * m (germ z) ^ (j : ℕ) = m (germ g)
  simp [this, m]

variable (x) in
theorem isNoetherianRing : IsNoetherianRing (AnalyticGerm x) := by
  induction hn : Module.finrank ℂ E using Nat.strong_induction_on generalizing E with | _ n ih
  refine (isNoetherianRing_iff_ideal_fg _).2 fun I => ?_
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact Submodule.fg_bot
  obtain ⟨a, hfI, hf⟩ := I.ne_bot_iff.1 hI
  obtain ⟨f, rfl⟩ := germ_surjective a
  rw [← map_zero germ, Ne, germ_eq_iff] at hf
  obtain ⟨v, hv⟩ := not_forall.1 (mt (eventually_eq_zero_of_lines f.2) hf)
  rcases eq_or_ne v 0 with rfl | hv₀
  · rw [I.eq_top_of_isUnit_mem hfI (isUnit_germ (by simpa using hv))]
    exact Ideal.fg_top _
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℂ) hv₀
  have hker : ℓ.ker ≠ ⊤ := fun h => one_ne_zero (hℓ.symm.trans (h.ge trivial))
  have := ih _ (hn ▸ Submodule.finrank_lt hker) (0 : ℓ.ker) rfl
  obtain ⟨φ, hφ⟩ := exists_finite f hℓ hv
  have : IsNoetherianRing (AnalyticGerm x ⧸ Ideal.span {germ f}) := by
    algebraize [φ]
    exact .of_finite (AnalyticGerm (0 : ℓ.ker)) _
  refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := Ideal.Quotient.mk (.span {germ f}))
    (IsNoetherian.noetherian _) ?_ Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker, inf_eq_right.2 (I.span_singleton_le_iff_mem.2 hfI)]
  exact Submodule.fg_span_singleton _

theorem exists_eq_sum {f : ℕ → E → ℂ} (hf : ∀ n, AnalyticAt ℂ (f n) x) :
    ∃ (N : ℕ) (h : Fin N → E → ℂ), (∀ j, AnalyticAt ℂ (h j) x) ∧
      ∀ᶠ y in 𝓝 x, f N y = ∑ j, h j y * f j y := by
  let a (n : ℕ) := germ (x := x) ⟨f n, hf n⟩
  let I : ℕ →o Ideal (AnalyticGerm x) := ⟨fun n => .span (.range fun j : Fin n => a j),
    fun _ _ h => Ideal.span_mono (Set.range_subset_iff.2 fun j => ⟨j.castLE h, rfl⟩)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (isNoetherianRing x) I
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
    ((hN (N + 1) N.le_succ).ge (Ideal.subset_span ⟨Fin.last N, rfl⟩))
  obtain ⟨h, rfl⟩ := germ_surjective.comp_left c
  simp only [a, Function.comp_apply, ← map_mul, ← map_sum, germ_eq_iff] at hc
  exact ⟨N, fun j => (h j).1, fun j => (h j).2, hc.mono fun y hy => by simpa using hy.symm⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke.Rueckert
