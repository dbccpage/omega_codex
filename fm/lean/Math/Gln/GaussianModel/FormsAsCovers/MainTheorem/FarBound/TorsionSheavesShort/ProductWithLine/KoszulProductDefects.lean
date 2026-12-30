import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.NearlyRegular

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Link
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound Finset Tests.Filtration
open Summit.Model Summit.Model.Over
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {M : Y.Mod H} {a g : Deg H'}

noncomputable def breadth : Deg H' →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) ∘ₗ slopes

theorem breadth_convex (c : IsConvex a.1) : 0 ≤ breadth a := show 0 ≤ (slopes a).1 + (slopes a).2 by rw [(hasSlopes_of_convex c).eq]; linarith [(Line.hasEnds c).le]

theorem breadth_nonneg (h : ∀ x, a.1 (x.1, 0) ≤ a.1 x) : 0 ≤ breadth a :=
  have : Nonempty P := Divisors.nonempty P
  le_of_tendsto_of_tendsto (by simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (2 * a.1 (Classical.arbitrary P, 0))) ((hasSlopes a).fst_nhds.add (hasSlopes a).snd_nhds) <|
    (eventually_ge_atTop 0).mono fun υ pos => by dsimp; grw [← h (_, -υ), ← h (_, υ)]; exact le_of_eq (by ring)

theorem breadth_ends {t : ℝ} (e : ∀ x, g.1 x = t * |x.2|) : breadth g = 2 * t := show (slopes g).1 + (slopes g).2 = _ by
  rw [(HasSlopes.of_eq (w := (t, t)) 0 fun _ _ z => by simp [e, abs_of_pos z, mul_comm] : HasSlopes g.1 _).eq, two_mul]

namespace PolarisedCircleProduct
variable (T : PolarisedCircleProduct Y H H')

theorem defect_ends_eq_zero {t : ℚ} (p : 0 ≤ (t : ℝ)) (e : ∀ x, g.1 x = t * |x.2|) (h : tame M (T.mid a) = ⊤) (low : 0 ≤ (slopes a).1 + (slopes a).2) (high : (slopes a).1 + (slopes a).2 + 4 * t ≤ T.L) :
    rowKoszulLength (T.long M) (ends Y t) g a = 0 := by
  have same (a) : T.mid (a + g) = T.mid a := Subtype.ext (funext fun p => by simp [e])
  have up (a) : slopes (a + g) = slopes a + ((t : ℝ), (t : ℝ)) := by rw [map_add, (HasSlopes.of_eq (w := (t, t)) 0 fun _ _ z => by simp [e, abs_of_pos z, mul_comm] : HasSlopes g.1 _).eq]
  have act (a i v) : T.incl M (a + g) ((T.long M).act a (a + g) (Y.line.all.cen g (ends Y t i)) v) = Over.mul M _ _ (Y.const (oddConst Y (T.op (![-t, t] i)))) (T.incl M a v) := by
    rw [← T.incl_coord, Over.mul, add_sub_cancel_left]; rfl
    rw [add_sub_cancel_left]; intro x; fin_cases i <;> simp [e] <;> nlinarith [le_abs_self x.2, neg_le_abs x.2]
  have key {b c} (x : b = T.mid a) (y : c = b) : letI m a b t := Over.mul M a b (Y.const (oddConst Y (T.op t))); letI On a w v := onRow M a (T.cut (arc T.L (slopes w))) v = v
      (∀ v, m (T.mid a) b (-t) v = 0 → v = 0) ∧ (∀ u u', On b (a + g) u → On b (a + g) u' → m b c (-t) u' = m b c t u → ∃ v, On _ a v ∧ m (T.mid a) b (-t) v = u ∧ m _ b t v = u') ∧
      ∀ v, On c (a + g + g) v → ∃ u u', On b (a + g) u ∧ On b (a + g) u' ∧ m b c (-t) u' + m b c t u = v := by
    subst y x; simp only [up]
    exact ⟨(injective_iff_map_eq_zero _).1 ((Module.End.isUnit_iff _).1 ((T.op.val_isUnit (-t)).map (onRow M _))).1, T.exact (onRow M _) p low high⟩
  obtain ⟨x, y, z⟩ := key (same a) (same (a + g))
  have h₁ : tame M (T.mid (a + g)) = ⊤ := by rwa [same]
  have h₂ : tame M (T.mid (a + g + g)) = ⊤ := by rwa [same]
  rw [rowKoszulLength, ← FinVec.etaExpand_eq (Y.line.all.cen g <| ends Y t ·)]
  refine kos_pair Rk (of_mem ..) (of_mem ..) rfl rfl (fun v k => T.incl_injective (x _ ((act a 0 v).symm.trans (congrArg _ k)))) (fun u u' k => ?_) fun v => ?_
  · obtain ⟨v, m, i, j⟩ := y _ _ ((T.mem_row h₁).1 u.2) ((T.mem_row h₁).1 u'.2) ((act _ 0 u').symm.trans ((congrArg _ k).trans (act _ 1 u)))
    exact ⟨⟨v, (T.mem_row h).2 m⟩, T.incl_injective ((act a 0 _).trans i), T.incl_injective ((act a 1 _).trans j)⟩
  obtain ⟨u, u', m, m', k⟩ := z _ ((T.mem_row h₂).1 v.2)
  exact ⟨⟨u, (T.mem_row h₁).2 m⟩, ⟨u', (T.mem_row h₁).2 m'⟩, T.incl_injective ((congrArg₂ (· + ·) (act _ 0 _) (act _ 1 _)).trans k)⟩

end PolarisedCircleProduct

set_option maxHeartbeats 800000 in
theorem exists_kos_of_breadth (k r m : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Y : X.Over} {H H'} (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} {a Q g e : Deg H'} {t : ℚ} {η : ℝ}
    {y : Fin k → Subring.center Y.Ring} {x : Subring.center Y.Ring} {z : Fin r → Subring.center (Y.line.all.Alg H')},
    (∀ c : Deg H, IsOver M c ∧ tame M c = ⊤) → 0 ≤ breadth a ∧ 0 ≤ breadth Q ∧ 0 ≤ breadth g ∧ 0 ≤ breadth e → 0 ≤ t →
    (∀ x, Q.1 (x.1, 0) = Q.1 x ∧ g.1 x = t * |x.2| ∧ e.1 (x.1, 0) ≤ e.1 x) → (∀ i, (y i).1 ∈ Y.all.sec (T.mid Q)) → x.1 ∈ Y.all.sec (T.mid e) →
    (∀ i, (z i).1 ∈ Y.line.all.deg H' (Q + g + e)) → (∀ s ∈ Y.line.all.deg H' (Q + g + e), s ^ m ∈ Ideal.span (.range (z · |>.1))) →
    (∀ i ≤ n, ∀ j ≤ n, ∀ l ≤ n, letI b := a + i • Q + j • g + l • e; rowKoszulLength M y (T.mid Q) (T.mid b) ≤ .ofReal η ∧ (slopes b).1 + (slopes b).2 + 4 * t ≤ T.L ∧
      2 * Over.loss M (T.mid b) (T.mid (b + e)) x + |(slopes e).1 + (slopes e).2| / T.L * dim M (T.mid (b + e)) ≤ η) →
    kos Rk (T.times M) z (Q + g + e) a ≤ 2 ^ n * .ofReal η := by
  refine ⟨(m + m + 1) * (k + 2 + r + 1) + 18, fun {P} _ d X Y H H' T M a Q g e t η y x z rows ⟨ca, cQ, cg, ce⟩ p eq dy dx dz span h => ?_⟩
  let w i := Y.line.all.cen g (PolarisedCircleProduct.ends Y t i); let u := Y.line.all.cen e (raised x)
  let Ω (n : ℕ) := {a | ∀ i ≤ n, ∀ j ≤ n, ∀ l ≤ n, letI b := a + i • Q + j • g + l • e
    rowKoszulLength (T.long M) (raised <| y ·) Q b ≤ .ofReal η ∧ kos Rk (T.long M) w g b ≤ .ofReal η ∧ kos Rk (T.long M) ![u] e b ≤ .ofReal η}
  have anti : Antitone Ω := fun _ _ le _ h i _ j _ l _ => h i (by omega) j (by omega) l (by omega)
  have step (i j l : Fin 2) {s} (k : i.1 • Q + j.1 • g + l.1 • e = s) (n) : ∀ a ∈ Ω (n + 1), a + s ∈ Ω n := fun a h i' _ j' _ l' _ => by
    rw [show a + s + i' • Q + j' • g + l' • e = a + (i' + i) • Q + (j' + j) • g + (l' + l) • e by rw [← k]; module]
    exact h _ (by omega) _ (by omega) _ (by omega)
  have deg i : (w i * u).1 ∈ Y.line.all.deg H' (g + e) := SetLike.mul_mem_graded (of_mem ..) (of_mem ..)
  have first := kos_product Rk (M := T.long M) (y := w) (w := ![u]) (m := 1) (n := 18) (g := g) (g' := e) (Ω := Ω) (fun _ => of_mem ..) (Fin.forall_fin_one.2 (of_mem ..)) deg
    (fun i _ => Ideal.subset_span ⟨i, by simp⟩) ⟨anti, by rintro _ (rfl | rfl | rfl); exacts [step 0 1 0 (by simp), step 0 0 1 (by simp), step 0 1 1 (by simp)]⟩
    (fun a h => by simpa only [zero_smul, add_zero] using (h 0 le_rfl 0 le_rfl 0 le_rfl).2) rfl
  grw [kos_turn, pow_add, mul_assoc]
  refine kos_product Rk (y := (Y.line.all.cen Q <| raised <| y ·)) (g := Q) (Ω := (Ω <| · + 18)) (fun _ => of_mem ..) deg dz
    (fun i j => span _ (add_assoc Q g e ▸ SetLike.mul_mem_graded (of_mem ..) (deg j))) ⟨fun _ _ l => anti (by omega), ?_⟩
    (fun a h => ⟨le_mul_of_one_le_of_le (one_le_pow₀ one_le_two) (by simpa only [zero_smul, add_zero] using (h 0 bot_le 0 bot_le 0 bot_le).1), first a h⟩) rfl a fun i hi j hj l hl => ?_
  · rintro _ (rfl | rfl | rfl) n; exacts [step 1 0 0 (by simp) _, step 0 1 1 (by simp) _, step 1 1 1 (by simp) _]
  have c : 0 ≤ breadth (a + i • Q + j • g + l • e) := by simp only [map_add, map_nsmul]; positivity
  specialize h i hi j hj l hl
  generalize a + i • Q + j • g + l • e = b at h c
  refine ⟨(T.koszulDefect_raised_le dy (eq · |>.1) fun n => (rows _).2).trans h.1,
    (T.defect_ends_eq_zero (mod_cast p) (eq · |>.2.1) (rows (T.mid b)).2 c h.2.1).trans_le bot_le, (kos_single Rk (of_mem ..)).trans ?_⟩
  have := T.loss_long ⟨(rows (T.mid b)).1, (rows (T.mid (b + e))).1⟩ ⟨(rows (T.mid b)).2, (rows (T.mid (b + e))).2⟩ (mem_step (T.raised_mem (eq · |>.2.2) dx) b) (mem_step dx (T.mid b)) T.fn_raised
  rw [Over.loss, Over.mul, add_sub_cancel_left] at this
  grw [← h.2.2, ← this, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal (Rk_row_ne_top (T.finite_long (rows (T.mid b)).1.finite) _ _),
    ENNReal.ofReal_toReal (Rk_row_ne_top (T.finite_long (rows (T.mid (b + e))).1.finite) _ _)]
  rfl

end FormsAsCovers.Summit.Robustness.Link
