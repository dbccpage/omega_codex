import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.SlopeAdditivity
import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.ApproximateModule

noncomputable section
namespace FiniteCoverTheory.Shadows.Probes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives MeasureTheory Finset Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Ω : SubField L} {S : Set Site} {ε p : ℝ} {D : Probes L Z}

variable (D Ω) in
def algebraic : Families (Pt.K (D := D)) where
  Mem W := ∃ X, D.locals Ω X ∧ ∀ x : D.Pt, x.Λ.lim X = W x
  top := ⟨_, Families.top _, by simp⟩
  inf := fun ⟨_, a, e⟩ ⟨_, b, k⟩ => ⟨_, Families.inf _ a b, fun x => by rw [x.Λ.lim_inf (locals_top a) (locals_top b), e, k]⟩
  map := fun {_ _ _ _ f _} ⟨_, a, e⟩ => ⟨_, Families.map _ (f := f) a, fun x => by rw [x.Λ.lim_map f (locals_top a), e]⟩
  comap := fun {_ _ _ _ f _} ⟨_, a, e⟩ => ⟨_, Families.comap _ (f := f) a, fun x => by rw [x.Λ.lim_comap f (locals_top a), e]⟩

instance : (D.algebraic Ω).HasSites :=
  ⟨fun g _ ⟨_, a, e⟩ => ⟨_, Families.perm_mem _ g a, fun x => by rw [x.Λ.lim_perm g (locals_top a), e]⟩,
    fun ⟨_, a, e⟩ => (Families.exists_support _ a).imp fun _ k => ⟨k.1, fun x => e x ▸ x.Λ.on_lim (locals_top a) (.of_forall k.2)⟩⟩

theorem exists_values {C : ℕ → ∀ ξ, (D.loc ξ).Sub Unit} (h : ∀ j, D.locals Ω (C j)) (e : 0 < ε) (b : ℕ) :
    ∃ F : ℕ → ℕ → L.Sheaf Unit, (∀ j, D.Made Ω (F j)) ∧ D.HoldsForFewIndices ε fun ξ => ¬∀ j ≤ b, dist (C j ξ) (D.value (F j) ξ) ≤ ε := by
  choose F m k using fun j => (h j).1 (ε / (b + 1)) (by positivity)
  have (n : ℕ) : D.HoldsForFewIndices (n * (ε / (b + 1))) fun ξ => ∃ j < n, ε / (b + 1) < dist (C j ξ) (D.value (F j) ξ) := by
    induction n with
    | zero => simp [HoldsForFewIndices]
    | succ n ih => exact (ih.or (k n)).mono (by simp [add_mul]) (by grind)
  have l : ε / (b + 1) ≤ ε := div_le_self e.le (by simp)
  exact ⟨F, m, (this (b + 1)).mono (le_of_eq (by push_cast; field_simp)) (by grind)⟩

def Likely (D : Probes L Z) (A : ℕ → Set L.Place) (V : ℕ → Set Z) (p : ℝ) : Prop := ∀ i, MeasurableSet (V i) ∧
  ∀ W, MeasurableSet W → W ⊆ V i → p * (D.P i).μ.real ((D.P i).ζ ⁻¹' W) ≤ (D.P i).μ.real ((D.P i).ζ ⁻¹' W ∩ A i)

variable {A : ℕ → Set L.Place} {U V : ℕ → Set Z}

theorem Likely.holdsForFewIndices_inter_le (k : D.Likely A V p) (u : ∀ i, MeasurableSet (U i)) {f g : Index L → ℝ} {a c : ℝ} (a0 : 0 ≤ a) (lt : c < p * a)
    (h : ∀ t > 0, ∀ᶠ i in D.𝒰, Integrable (f ⟨t, i, ·⟩) (D.P i).μ ∧ Integrable (g ⟨t, i, ·⟩) (D.P i).μ ∧ (D.P i).Galois (g ⟨t, i, ·⟩) ∧
      ∀ W, MeasurableSet W → ∫ v in (D.P i).ζ ⁻¹' W, f ⟨t, i, v⟩ ∂(D.P i).μ ≤ ∫ v in (D.P i).ζ ⁻¹' W, g ⟨t, i, v⟩ ∂(D.P i).μ + ε)
    (pos : ∀ ξ, 0 ≤ f ξ) (few : D.HoldsForFewIndices ε fun ξ => (D.P ξ.i).ζ ξ.v ∈ U ξ.i ∧ ξ.v ∈ A ξ.i ∧ f ξ < a) :
    D.HoldsForFewIndices ((1 + a) / (p * a - c) * ε) fun ξ => (D.P ξ.i).ζ ξ.v ∈ U ξ.i ∩ V ξ.i ∧ g ξ ≤ c := by
  filter_upwards [few, eventually_mem_nhdsWithin] with t few t0; filter_upwards [few, h t t0] with i few ⟨fi, gi, gal, le⟩
  obtain ⟨W, w, e⟩ := gal.exists_set (measurableSet_Iic (a := c))
  have w := ((u i).inter (k i).1).inter w; have m := (D.P i).measurable w
  refine (measureReal_congr (t := (D.P i).ζ ⁻¹' (U i ∩ V i ∩ W)) (e.mono fun v e => propext (and_congr_right' e.symm))).trans_le ?_
  have up := setIntegral_mono_on_ae gi.integrableOn (integrable_const c).integrableOn m (e.mono fun _ e m => e.1 m.2)
  have low := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => pos _) (fi.restrict (s := (D.P i).ζ ⁻¹' (U i ∩ V i ∩ W))) a
  rw [measureReal_restrict_apply' m] at low; rw [setIntegral_const, smul_eq_mul] at up
  have := ((k i).2 _ w fun _ m => m.1.2).trans ((measureReal_mono (by grind)).trans
    ((measureReal_union_le ({v | a ≤ f ⟨t, i, v⟩} ∩ (D.P i).ζ ⁻¹' (U i ∩ V i ∩ W)) _).trans (add_le_add_right few _)))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 lt)]; linarith [le _ w, mul_le_mul_of_nonneg_left this a0]

variable (o : ∀ i, (D.P i).Over Ω)
include o

theorem continuous_algebraic {W : ∀ x : D.Pt, x.K.Sub Unit} : D.algebraic Ω W → Continuous fun x => rk (W x) :=
  fun ⟨_, a, e⟩ => by simpa only [e] using continuous_rk_lim o a

theorem exists_chain {N : ℕ → ∀ x : D.Pt, x.K.Sub Unit} (s : ¬S.Countable) (h : ∀ j, D.algebraic Ω (N j) ∧ ∀ x, On S (N j x)) {x : D.Pt} {q : D.Pt → Prop}
    (near : ∀ᶠ y in 𝓝 x, q y) (e : 0 < ε) (a : ℕ) : ∃ F : ℕ → ℕ → L.Sheaf Unit, (∀ j, D.Made Ω (F j)) ∧ (∀ i, (D.P i).IsChain S (F · i)) ∧
      ∃ x, ∀ᶠ y in 𝓝 x, q y ∧ ∃ G, (fun j => y.Λ.lim (D.value (F j))) = cumulativeSteps a G ∧ ∀ j ≤ a, dist (N j y) (G j) ≤ ε := by
  obtain ⟨U, u, xu, sub⟩ := Pt.exists_cell near
  obtain ⟨δ, d, avoid⟩ := x.exists_avoid xu
  obtain ⟨η, n, l⟩ := exists_between (lt_min d e)
  choose C c eq using fun j => (h j).1
  obtain ⟨F, m, few⟩ := exists_values c n a
  obtain ⟨y, k⟩ := avoid _ (few.mono (lt_min_iff.1 l).1.le fun _ => id)
  have (j : ℕ) : ∃ g, (∀ i, Lies S (move g (F j i))) ∧ perm g (N j y) = N j y := by
    obtain ⟨A, ca, f⟩ := exists_lies (F j); obtain ⟨B, cb, n⟩ := exists_on (N j y)
    obtain ⟨g, e, i⟩ := exists_move_into (ca.union cb) s
    exact ⟨g, fun _ => Lies.mono (Lies.image (Lies.mono (f _) Set.subset_union_left) g) i, On.fixed (On.inter ((h j).2 y) (On.inr n)) e⟩
  choose g lies fix using this
  have m' j : D.Made Ω fun i => move (g j) (F j i) := fun i => Probe.sheaves_move (m j i) _
  have ch j : D.Made Ω fun i => (D.P i).chain a (fun j => move (g j) (F j i)) j := fun i => (D.P i).chain_mem (m' · i) (D.P i).isDiv_self.sheaves a j
  refine ⟨_, ch, fun i => (D.P i).isChain (lies · i) a, y, ?_⟩
  have (j) (ja : j ∈ Iic a) : ∀ᶠ z in 𝓝 y, dist (N j z) (z.Λ.lim (D.value fun i => move (g j) (F j i))) ≤ ε := by
    have f : D.algebraic Ω _ := ⟨_, (m' j).locals, fun _ => rfl⟩
    simp only [dist_eq_rk]
    refine (((continuous_algebraic o (Families.sup _ (h j).1 f)).fun_sub (continuous_algebraic o (Families.inf _ (h j).1 f))).tendsto y).eventually_le_const ?_
    rw [← dist_eq_rk, ← fix, funext (value_move _ _), y.Λ.lim_perm _ (locals_top (m j).locals), Emb.dist_eq, ← eq]
    exact (le_of_tendsto (y.Λ.tendsto_dist (locals_top (c j)) (locals_top (m j).locals)) (k.mono fun _ k => not_not.1 k.2 j (mem_Iic.1 ja))).trans_lt (lt_min_iff.1 l).2
  filter_upwards [(isOpen_cell u).mem_nhds (k.mono fun _ => And.left), (eventually_all_finset _).2 this] with z i d
  refine ⟨sub i, _, funext fun j => ?_, fun j l => d j (mem_Iic.2 l)⟩
  have l j := locals_top (m' j).locals
  rw [← lim_cumulativeSteps _ l]; exact z.Λ.lim_congr (locals_top (ch j).locals) (cumulativeSteps_mem l a j) (z.le (D.most_good.mono fun _ g => g.1.layer_chain g.2 a j))

variable (h : Closure Ω) {𝕜 k : Lin} [Tensor 𝕜] [Complete 𝕜] [Tensor k] {Λ : UltraOn D.𝒰 (smalls D.𝒰 Ω) 𝕜} [Λ.Termwise] {f : ∀ x : D.Pt, SitedFieldEmbedding 𝕜 x.K}
  (hf : ∀ x {ι : Type} [Finite ι] {X : ℕ → L.Sub ι}, smalls D.𝒰 Ω X → f x (Λ.lim X) = x.Λ.lim (D.red X))
include h hf

def fields : Fields 𝕜 (Pt.K (D := D)) where
  e := f
  𝒜 := D.algebraic Ω
  const Y := by obtain ⟨Y, s, rfl⟩ := Λ.surjective Y; exact ⟨D.red Y, locals_red s.1, fun x => (hf x s).symm⟩
  continuous := continuous_algebraic o
  adds {S N M Y x s c ε} a b s₁ s₂ n m flat bound := le_of_forall_pos_le_add fun δ d => by
    obtain ⟨Y, y, rfl⟩ := Λ.surjective Y
    obtain ⟨C, lip⟩ := exists_spread_le a b
    obtain ⟨η, p, l⟩ := exists_pos_mul_lt d (C + b * b + 1 + a)
    have cn := cumulativeSteps_mem (fun j => (n j).1) a; have cm := cumulativeSteps_mem (fun j => (m j).1) b
    have cy : D.algebraic Ω fun x => f x (Λ.lim Y) := ⟨D.red Y, locals_red y.1, fun x => (hf x y).symm⟩
    have r {W} := continuous_algebraic o (W := W)
    have cont : Continuous fun x => spread a b (cumulativeSteps a (N · x)) (cumulativeSteps b (M · x)) (f x (Λ.lim Y)) :=
      (((continuous_const.sub (r cy)).mul (continuous_finsetSum _ fun j _ => r (Families.inf _ (cn j) (Families.top _)))).add
        (continuous_finsetSum _ fun j _ => r (Families.inf _ (cm j) (Families.top _)))).sub
          (continuous_finsetSum _ fun _ _ => (r (Families.sup _ (Families.finsetSup _ fun _ _ => Families.inf _ (cn _) (cm _)) cy)).sub (r cy))
    obtain ⟨F, mf, cf, _, near⟩ := exists_chain o s₁ n (bound.and ((cont.tendsto x).eventually_const_lt (sub_lt_self _ p))) p a
    obtain ⟨G, mg, cg, z, near⟩ := exists_chain o s₂ m near p b
    obtain ⟨U, u, zu, sub⟩ := Pt.exists_cell near
    have := spread_values_le o h u mg (a := a) (b := b) (c := c) (e := ε + b * (b * η))
      (r := spread a b (cumulativeSteps a (N · x)) (cumulativeSteps b (M · x)) (f x (Λ.lim Y)) - η - C * η - c * rk (Λ.lim Y)) (fun z i X x => by
        obtain ⟨⟨⟨bound, -⟩, -⟩, G, e, d⟩ := sub i
        grw [e, ← hf z x, score_cumulativeSteps_le fun j l => (dist_comm ..).trans_le (d j l), bound, Emb.rk_eq, add_assoc])
      mf cf cg y (flat.eventually y (lt_add_of_pos_right s p)) ⟨z, zu⟩ fun z i => by
        obtain ⟨⟨⟨-, l⟩, F, e, d⟩, G, e', d'⟩ := sub i
        rw [e, e', ← hf z y, Emb.rk_eq]; linarith [lip d d' (f z (Λ.lim Y))]
    linarith

theorem raises {Λ' : UltraOn D.𝒰 (smalls D.𝒰 (⊤ : SubField L)) k} {j : SitedFieldEmbedding 𝕜 k} {e : ∀ x : D.Pt, SitedFieldEmbedding k x.K}
    (hj : ∀ {X : ℕ → L.Sub Unit}, smalls D.𝒰 Ω X → j (Λ.lim X) = Λ'.lim X) (he : ∀ x {X : ℕ → L.Sub Unit}, smalls D.𝒰 ⊤ X → e x (Λ'.lim X) = x.Λ.lim (D.red X))
    (like : D.Likely A V p) (p0 : 0 < p) {x} (xv : x ∈ D.cell V) : (fields o h hf).Raises j e {y | ∀ᶠ ξ : Index L in y.filter, ξ.v ∈ A ξ.i} p x := by
  intro b n m C X Y c a hC st c0 big best near
  choose C hC eC using hC
  choose Y y eY using fun l => Λ.surjective (Y l)
  obtain ⟨X, sx, steps, rfl⟩ : ∃ W : ℕ → ℕ → L.Sub Unit, (∀ u, smalls D.𝒰 ⊤ (W u)) ∧ (∀ i, Steps n (W · i)) ∧ (fun u => Λ'.lim (W u)) = X := by
    choose W s k using fun u => Λ'.surjective (X u)
    exact ⟨_, cumulativeSteps_mem s n, fun _ => steps_cumulativeSteps .., by simp only [lim_cumulativeSteps _ s, k]; exact st.cumulativeSteps_eq⟩
  simp only [← eC, ← eY, fields, hf _ (y _), hj (y _), he _ (sx _)] at best near ⊢
  have lim (z : D.Pt) {Ω X} (s : smalls D.𝒰 Ω X) := tendsto_score_limit z.Λ (fun u => locals_top (hC u)) (locals_smalls s) b
  have tg := tendsto_finsetSum (range m) fun l _ => lim x (y l)
  set g := ∑ l ∈ range m, score b (fun u => x.Λ.lim (C u)) (x.Λ.lim (D.red (Y l)))
  have g0 : 0 ≤ g := sum_nonneg fun _ _ => integralFlag_score_nonneg ..
  by_contra! lt
  obtain ⟨η, η0, gap⟩ := exists_pos_mul_lt (sub_pos.2 lt) (2 + 2 * p)
  obtain ⟨U, u, xu, sub⟩ := Pt.exists_cell near
  obtain ⟨δ, d, avoid⟩ := x.exists_avoid ((Eventually.and xu xv).and (tg.eventually_le_const (lt_add_of_pos_right g η0)))
  have small (C : ℝ) {d : ℝ} (p : 0 < d) : ∀ᶠ ε in 𝓝[>] 0, C * ε < d :=
    (((continuous_const_mul C).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const p
  obtain ⟨ε, (e0 : 0 < ε), e₁, e₂, e₃⟩ := (eventually_mem_nhdsWithin.and ((small (m * b) η0).and ((small (c * n * b) η0).and
    (small (1 + (1 + (a - 2 * η)) / (p * (a - 2 * η) - (g + 2 * η)) * 2) d)))).exists
  obtain ⟨F, mf, few⟩ := exists_values hC e0 b
  have key := like.holdsForFewIndices_inter_le u (ε := 2 * ε) (a := a - 2 * η) (c := g + 2 * η) (f := fun ξ => c * ∑ u ∈ Icc 1 n, (D.P ξ.i).meet ξ.t b (F · ξ.i) (X u ξ.i) ξ.v)
    (g := fun ξ => ∑ l ∈ range m, (D.P ξ.i).meet ξ.t b (F · ξ.i) (Y l ξ.i) ξ.v) (by nlinarith) (by linarith) (fun t t0 => ?_)
    (fun _ => mul_nonneg c0.le (sum_nonneg fun _ _ => integralFlag_score_nonneg ..)) (few.mono_most (by linarith) ?_)
  · obtain ⟨z, k⟩ := avoid _ ((few.or key).mono (by linarith) fun _ => id)
    obtain ⟨ξ, ⟨i, l⟩, k⟩ := k.exists
    refine k (or_not_of_imp (fun d => ⟨i, ?_⟩)).symm
    unfold Probe.meet; grw [functional_le_add_error (X := fun u => (D.P ξ.i).layer ξ.t ξ.v (F u ξ.i)) fun u l => (dist_comm ..).trans_le (d u l)]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; unfold red at l; linarith
  · obtain ⟨γ, γ0, e₄⟩ := exists_pos_mul_lt e0 (m * D.C * b)
    have sc {W} (s : smalls D.𝒰 Ω W) (l : ℕ) := ((tendsto_score_limit Λ' sx (smalls_top s) n).const_mul c).sub ((Λ.tendsto_rk s).const_mul (l - 2 : ℝ))
    choose ρ ρ0 max using fun l : ℕ => eventually_of_smalls (Ω := Ω) D.le_atTop
      (p := fun i W => c * score n (X · i) W - (l - 2) * rk W ≤ c * score n (X · i) (Y l i) - (l - 2) * rk (Y l i) + γ) fun W w =>
        ((sc w l).eventually_lt ((sc (y l) l).add_const γ) ((hj w ▸ best l _).trans_lt (lt_add_of_pos_right _ γ0))).mono fun _ => le_of_lt
    have low := (tendsto_finsetSum (Icc 1 n) fun u _ => (sx u).2).const_mul c
    filter_upwards [(eventually_all_finset (range m)).2 fun l _ => (max l).and ((low.add (y l).2).eventually_le_const (u := ρ l) (by simpa using ρ0 l)),
      ((low.div_const t).const_mul (b : ℝ)).eventually_le_const (u := ε) (by simpa)] with i max low
    have int := (D.P i).integrable_meet t0 b (F · i)
    refine ⟨(integrable_finsetSum _ fun _ _ => int _).const_mul c, integrable_finsetSum _ fun _ _ => int _,
      .sum fun l _ => (o i).meet t0 (mf · i) ((y l).1 i).1 ((y l).1 i).2, fun W w => ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun _ _ => (int _).restrict, integral_finsetSum _ fun _ _ => (int _).restrict]
    refine ((o i).sum_meets_le h w t0 (mf · i) (steps i) (fun u => ((sx u).1 i).2) c0 big (fun l => (y l).1 i)
      fun l m W a b k => (max l m).1 W a b (k.trans (max l m).2)).trans ?_
    grw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, D.real_le]; unfold Probe.meets; linarith
  · have k : ∀ᶠ ξ in D.most, (D.P ξ.i).ζ ξ.v ∈ U ξ.i → ξ.v ∈ A ξ.i → a - η ≤ c * ∑ u ∈ Icc 1 n, score b (C · ξ) (D.red (X u) ξ) :=
      most_of_pt fun z => Ultrafilter.eventually_imp.2 fun i => Ultrafilter.eventually_imp.2 fun s =>
        ((tendsto_finsetSum _ fun u _ => lim z (sx u)).const_mul c).eventually_const_le ((sub_lt_self _ η0).trans_le (sub i s))
    filter_upwards [k] with ξ k ⟨i, s, l⟩ d
    have k := k i s
    grw [functional_le_add_error d, sum_add_distrib] at k
    simp [Probe.meet, value, red] at k l; linarith

end FiniteCoverTheory.Shadows.Probes
