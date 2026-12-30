import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.LeftTranslation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.PointPairs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.PointClasses

namespace FormsAsCovers.Summit.Exact.Steady
open Finset Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size subst hessProd radial)
open FormsAsCovers.Infinity.True (long polys_long norm_long hasForm_sub converges_same)
open FormsAsCovers.Infinity.True.Single (IsUniform Modest mem_same)
open Polar (move Within)
open Newton (dom)
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X rename)
variable {P Y : Type} [Divisors P] {n m : ℕ} {F : Setup (whole P)} {Z H : (whole P).Convex} {A : Norm.Atlas n F.toFibre} {U : Ultrafilter Y} {ρ σ : Y → P}
  {h : Matrix (Fin n) (Fin n) ℂ} {x : Point n} {θ Θ : Tests.Poly P} {v : ExteriorFockSpace (Idx n)} {w : Point n → ExteriorFockSpace (Idx n)} {y₀ ε R : ℝ}

variable (F Z H) in
abbrev big : Setup (whole P) := long 0 (long 0 F Z) H

theorem polys_big (i : θ ∈ F.polys) : θ ∈ (big F Z H).polys := polys_long (polys_long i)

theorem norm_big {l} (i : θ ∈ F.polys) : ‖(big F Z H).cls l θ‖ ≤ ‖F.cls l θ‖ := (norm_long (polys_long i)).trans (norm_long i)

variable (A h ρ σ) in
def Carries : Prop := ∀ y x, A.At (ρ y) x → A.At (σ y) (move h 1 x)

theorem Carries.converges (k : Carries A ρ σ h) (conv : A.Converges (U.map ρ) x) : A.Converges (U.map σ) (move h 1 x) := fun _ o =>
  (eventually_map.1 (conv _ ((smooth_move h).continuous.tendsto x o))).mono fun y ⟨_, i, a⟩ => ⟨_, i, k y _ a⟩

theorem horizontal (f : HasForm A x m Θ v) : (∀ e, radial x e v = 0) ∧ HasDegree (2 * m) v := by
  have deg {k} {v : ExteriorFockSpace (Idx n)} (i : v ∈ Norm.products k) : HasDegree k v := by
    induction k generalizing v with
    | zero => obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 i; intro s ne; simp [← Norm.single_empty, card_eq_zero.not.1 ne]
    | succ k ih =>
      refine Submodule.iSup_induction (motive := HasDegree (k + 1)) _ i ?_ (fun _ _ => rfl) fun _ _ a b s ne => by simp [a s ne, b s ne]
      rintro a _ ⟨v, i, rfl⟩ s ne
      by_cases e : a ∈ s <;> simp [wedge, e]
      exact .inr (ih i _ (by have := card_erase_add_one e; omega))
  induction f with
  | zero => exact ⟨by simp, fun _ _ => rfl⟩
  | term c u k => exact ⟨by simp [Norm.radial_hessProd], deg (Submodule.smul_mem _ c (Norm.hessProd_mem k x))⟩
  | add _ _ a b => exact ⟨by simp [a.1, b.1], fun s ne => by simp [a.2 s ne, b.2 s ne]⟩

theorem Carries.exists_form (k : Carries A ρ σ h) (B : Twin (big F Z H) U ρ σ) (conv : A.Converges (U.map ρ) x) (i : x ∈ A.Ω) (j : move h 1 x ∈ A.Ω)
    (f : HasForm A (move h 1 x) m Θ v) : ∃ θ ξ, HasForm A x m θ (subst (translationPullbackMatrix h) v) ∧ HasForm A (move h 1 x) m ξ v ∧ B.Close θ ξ 0 := by
  induction f with
  | zero => exact ⟨0, 0, by simpa using .zero, .zero, B.of_norm (zero_mem _) (zero_mem _) (by simp only [map_zero, norm_zero, add_zero, le_rfl])⟩
  | add _ _ a b => obtain ⟨⟨_, _, a, b, c⟩, _, _, d, e, f⟩ := And.intro a b; exact ⟨_, _, map_add (subst (translationPullbackMatrix h)) .. ▸ a.add d, b.add e, B.add c f (by simp)⟩
  | term c _ g =>
    have reads {x} {f : F.coords} {k : Norm.Fn n} (e : Around A x fun p y => f.1 p = k.1 y) : A.Reads x (F.z * f.1) k := fun ε p => by
      constructor <;> exact True.Tubes.over_congr (Norm.Atlas.over_zero (u := fun _ _ => 0) p.le fun _ _ _ => rfl) (e.mono fun y h p l => by simp [h p l])
    choose a ea using fun s => exists_coord i (turn h (g s))
    choose b eb using fun s => exists_coord j (g s)
    refine ⟨c.re • ∏ s, X (F.z * (a s).1), _, by rw [map_smul, hessProd_turn]; exact .term c (fun s => ⟨_, (a s).2.one⟩) _ fun s => reads (ea s),
      .term c (fun s => ⟨_, (b s).2.one⟩) _ fun s => reads (eb s), ?_⟩
    simpa using B.smul c.re <| B.same (u := fun s => F.z * (a s).1) (v := fun s => F.z * (b s).1) (∏ s, X s)
      (Around.near (A := A) (Q := fun p => ∀ y, ρ y = p → ∀ s, (a s).1 p = (b s).1 (σ y))
        ((eventually_all.2 fun s => Eventually.and (ea s) (((smooth_move h).continuous.tendsto x).eventually (eb s))).mono fun _ e p l y eq s =>
          ((e s).1 p l).trans ((e s).2 _ (k y _ (eq ▸ l))).symm) conv i) univ_mem
      fun s => ⟨tame_div (a s).2.one, tame_div (b s).2.one, 0, zero_mem _, 0, zero_mem _, fun y e _ => congr($((B.z y).symm) * $(e y rfl s) + 0)⟩

theorem isCompact_within (R : ℝ) : IsCompact {x : Point n | Within R x} := by
  refine (isCompact_closedBall 0 R).of_isClosed_subset ?_ fun _ w => mem_closedBall_zero_iff.2 w.le
  rw [show {x : Point n | Within R x} = {x | ‖x‖ ≤ R} ∩ ((⋂ v, {x | ‖v‖ ≤ R * ‖(Matrix.of x.1).mulVec v‖}) ∩ {x | 1 ≤ R * ‖x.2.1‖}) from
    Set.ext fun x => ⟨fun w => ⟨w.1, Set.mem_iInter.2 w.2, w.3⟩, fun w => ⟨w.1, Set.mem_iInter.1 w.2.1, w.2.2⟩⟩]
  exact (isClosed_le (by fun_prop) continuous_const).inter ((isClosed_iInter fun v => isClosed_le continuous_const
    ((Continuous.matrix_mulVec (A := fun x : Point n => .of x.1) continuous_fst continuous_const).norm.const_mul R)).inter (isClosed_le continuous_const (by fun_prop)))

theorem exists_within {K : Set (Point n)} (c : IsCompact K) (sub : K ⊆ dom n) : ∀ᶠ R in atTop, ∀ x ∈ K, Within R x := by
  refine c.induction_on (p := fun K => ∀ᶠ R in atTop, ∀ x ∈ K, Within R x) (by simp) (fun _ _ s h => h.mono fun _ h x i => h x (s i))
    (fun _ _ a b => (a.and b).mono fun _ h x i => i.elim (h.1 x) (h.2 x)) fun x i => ?_
  have p := norm_pos_iff.2 (sub i).1
  have inv : ContinuousAt (fun x : Point n => Matrix.of.symm (Matrix.of x.1)⁻¹) x :=
    (continuousAt_matrix_inv (Matrix.of x.1) (by simpa using! continuousAt_inv₀ (sub i).2)).comp (f := Prod.fst) continuousAt_fst
  obtain ⟨R, h⟩ := ((continuousAt_id.norm.max (inv.norm.const_mul (n : ℝ))).max (continuousAt_snd.fst.norm.inv₀ p.ne')).isBoundedUnder_le
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((eventually_map.1 h).and (Newton.isOpen_dom.eventually_mem (sub i))), (eventually_ge_atTop R).mono fun S le y ⟨h, d⟩ => ?_⟩
  replace h := h.trans le
  simp only [max_le_iff] at h
  exact Polar.within_of_inv h.1.1 d.2 (fun i => h.1.2.trans' (by gcongr; exact norm_le_pi_norm (Matrix.of.symm _) i)) ((inv_le_iff_one_le_mul₀ (norm_pos_iff.2 d.1)).1 h.2)

theorem within_of_modest [NeZero n] (b : Modest R x) : Within (n * R) x :=
  have le : R ≤ n * R := le_mul_of_one_le_left (by linarith [b.two]) (mod_cast NeZero.one_le)
  Polar.within_of_inv (b.norm.trans le) b.det (fun i => by grw [(pi_norm_le_iff_of_nonempty _).2 (b.inv i)]) (by rw [b.unit]; linarith [b.two])

variable (A m w Θ ε) in
def Has (U : Ultrafilter P) : Prop := ∀ y ∈ A.Ω, A.Converges U y → ∃ v, HasForm A y m Θ v ∧ Size (A.short y) (2 * m) (w y - v) ε

theorem Has.norm_le {U : Ultrafilter P} {a} (k : Has m A Θ w ε U) (conv : A.Converges U x) (i : x ∈ A.Ω) (pos : ∀ᶠ p in U, 0 < F.z p) (s : Size (A.short x) (2 * m) (w x) a) :
    ‖F.cls (F.near F.z U) Θ‖ ≤ (a + ε) * rate F ^ m := let ⟨v, f, near⟩ := k x i conv; f.norm_le conv i pos (sub_sub_cancel (w x) v ▸ s.sub near)

theorem eventually_close [NeZero n] (fit : True.Fit A y₀) (domain : A.Ω = Polar.domain n y₀) (uniform : IsUniform A) (cont : ContinuousOn w (dom n)) (R : ℝ) (pε : 0 < ε) :
    ∀ᶠ h in 𝓝 1, ∀ {Y} {U : Ultrafilter Y} {ρ σ} (B : Twin (big F Z H) U ρ σ) {x θ ξ}, Carries A ρ σ h → A.Converges (U.map ρ) x → x ∈ A.Ω →
      Has m A θ w ε (U.map ρ) → Has m A ξ w ε (U.map σ) → (∀ v ∈ ({x, move h 1 x} : Set _), ∃ y, Same A.Γ v y ∧ (Within R y ∨ Size (A.short y) (2 * m) (w y) ε)) →
        B.Close θ ξ (4 * ε * rate F ^ m) := by
  obtain ⟨⟨C, uniform⟩, S, two, large⟩ := And.intro uniform (exists_ge_ge 2 (2 * R))
  obtain ⟨η, pη, le⟩ := ((Continuous.tendsto' (f := fun η => Fintype.card (Finset (Idx n)) * (η * (S ^ C) ^ (2 * m))) (by fun_prop) 0 0 (by simp)).eventually_le_const pε).exists_gt
  filter_upwards [eventually_slight, (isCompact_within S).eventually_forall_of_forall_eventually (x₀ := (1 : Matrix (Fin n) (Fin n) ℂ))
    (P := fun h x => ‖w x - subst (translationPullbackMatrix h) (w (move h 1 x))‖ ≤ η) fun x i => by
      have c := cont.continuousAt (Newton.isOpen_dom.mem_nhds ⟨i.ne, i.det⟩)
      exact ((c.tendsto.comp (continuous_snd.tendsto _)).sub ((continuous_subst.tendsto _).comp ((continuous_fst.tendsto _).prodMk_nhds
        (c.tendsto.comp (tendsto_move x))))).norm.eventually_le_const (by simpa [subst_one])] with h slight small Y U ρ σ B x θ ξ carries conv i a b cases
  have up {x} (i : x ∈ A.Ω) : move h 1 x ∈ A.Ω := domain ▸ move_mem slight.unit (domain ▸ i)
  have := rate_pos (F := F)
  by_cases! near : ∃ y, Same A.Γ x y ∧ Within (2 * R) y
  swap
  · obtain ⟨⟨y, s, k⟩, v, t, l⟩ := And.intro (cases _ (.inl rfl)) (cases _ (.inr rfl))
    have p := (a x i conv).choose_spec.1.mem; have q := (b _ (up i) (carries.converges conv)).choose_spec.1.mem
    refine B.of_norm (polys_big p) (polys_big q) ((add_le_add ((norm_big p).trans (a.norm_le (converges_same conv s) (mem_same fit i s) B.pos (k.resolve_left fun k => ?_)))
      ((norm_big q).trans (b.norm_le (converges_same (carries.converges conv) t) (mem_same fit (up i) t) B.pos_two (l.resolve_left fun k => ?_)))).trans_eq (by ring))
    · exact near y s (k.mono (by linarith [(norm_nonneg _).trans k.le]))
    obtain ⟨y, s, rfl⟩ := exists_same t
    exact near y s (slight.within k)
  obtain ⟨x, same, within⟩ := near
  replace conv := converges_same conv same; replace i := mem_same fit i same; replace within := within.mono large
  obtain ⟨⟨u, f, s⟩, v, g, t⟩ := And.intro (a x i conv) (b _ (up i) (carries.converges conv))
  obtain ⟨θ', ξ', f', g', close⟩ := carries.exists_form B conv i (up i) (add_sub_cancel v _ ▸ g.add (exists_form (up i) t).choose_spec)
  have flat := horizontal (hasForm_sub (add_sub_cancel u _ ▸ f.add (exists_form i s).choose_spec) f')
  have size := ((uniform S two x i within).form flat.1 flat.2 pη.le fun s _ => (norm_le_pi_norm _ s).trans (small x within)).of_le le
  replace f := hasForm_sub f f'; replace g := hasForm_sub g g'
  exact B.near close (polys_big f.mem) (polys_big g.mem) ((norm_big f.mem).trans (f.norm_le conv i B.pos (sub_sub_sub_cancel_left _ u (w x) ▸ size.sub s)))
    ((norm_big g.mem).trans (g.norm_le (carries.converges conv) (up i) B.pos_two (neg_sub _ v ▸ t.neg))) (by linarith [show 0 ≤ ε * rate F ^ m by positivity])

end FormsAsCovers.Summit.Exact.Steady
