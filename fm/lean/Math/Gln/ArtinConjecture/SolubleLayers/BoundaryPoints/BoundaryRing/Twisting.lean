import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Content
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryExistence

noncomputable section

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P P.Disc IsLocalRing

variable {p : ℕ} [Fact p.Prime] {C T σ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C}

variable (B) in
def takes {l : Filter ℕ} (hl : l ≤ atTop) : Subalgebra C (B.F × (ℕ → C)) where
  carrier := {z | B.Takes l z.1 z.2}
  mul_mem' a b := ⟨mul_mem a.1 b.1, by
    filter_upwards [a.2, b.2, hl (B.ι_mul a.1 b.1)] with n a b h using h.trans (congrArg₂ _ a b)⟩
  add_mem' a b := ⟨add_mem a.1 b.1, by
    filter_upwards [a.2, b.2, hl (B.ι_add a.1 b.1)] with n a b h using h.trans (congrArg₂ _ a b)⟩
  algebraMap_mem' c := ⟨B.dagger.algebraMap_mem c, .of_forall fun n => B.ι_algebraMap n c⟩

theorem mem_takes {l : Filter ℕ} (hl : l ≤ atTop) {z u} (h : B.Takes l z u) : (z, u) ∈ takes B hl := h

theorem tendsto_of_takes {l : Filter ℕ} (hl : l ≤ atTop) {z u} (h : B.Takes l z u) : Tendsto (‖u ·‖) l (𝓝 ‖z‖) :=
  ((B.P1_1a h.1).mono_left hl).congr' (h.2.mono fun _ => congrArg _)

theorem takes_unique {z z' u u'} (h : B.Takes atTop z u) (h' : (z', u') ∈ takes B le_rfl) (e : ∀ n, u n = u' n) : z = z' := by
  have := sub_mem (mem_takes le_rfl h) h'
  rw [funext e, Prod.mk_sub_mk, sub_self] at this
  exact sub_eq_zero.1 (B.eq_zero_of_takes le_rfl this)

variable [Fintype σ] (ℓ : σ → ℚ_[p])

theorem norm_sub_le_of_isTw {y y' : Chars p σ → C} {a a'} (h : B.IsTw ℓ y a) (h' : B.IsTw ℓ y' a') {r : ℝ}
    (hr : ∀ χ, ‖y χ - y' χ‖ ≤ r) (m) : ‖a.coeff m - a'.coeff m‖ ≤ r := by
  have ⟨M, hM⟩ := h.1
  have ⟨M', hM'⟩ := h'.1
  refine norm_coeff_le (p := p) (a := a - a') ⟨M + M', fun m => norm_sub_le_of_le (hM m) (hM' m)⟩ (fun χ => ?_) m
  rw [ev_sub h.1 h'.1]
  exact le_of_tendsto' (tendsto_of_takes le_rfl (sub_mem (mem_takes le_rfl (h.2 χ)) (mem_takes le_rfl (h'.2 χ)))) fun _ => hr _

theorem gauss_of_isTw {y : MvPowerSeries σ C} {a} (ha : B.IsTw ℓ (ev y) a) {m} (hm : ∀ k, ‖y.coeff k‖ ≤ ‖y.coeff m‖) :
    gauss (ev a : Chars p σ → B.F) = ‖y.coeff m‖ := by
  have := B.complete
  have lim (χ) := tendsto_of_takes le_rfl (ha.2 χ)
  have le (χ) := le_of_tendsto' (lim χ) fun _ => norm_ev_le hm _
  refine (ciSup_le le).antisymm (not_lt.1 fun h => ?_)
  obtain ⟨c, h1, h2⟩ := exists_between h
  have lt (χ) := (le_ciSup (f := fun χ : Chars p σ => ‖ev a χ‖) ⟨_, Set.forall_mem_range.2 le⟩ χ).trans_lt h1
  obtain ⟨I, _, χ, H⟩ := cauchy p C m ‖y.coeff m‖ ((norm_nonneg _).trans (lt 1).le) h2
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => (lim (χ i)).eventually_le_const (lt _)).exists
  obtain ⟨b, b1, b2, b3⟩ := exists_translate hm (B.θ ℓ n)
  exact (H b b1 fun i => b3 _ ▸ hn i).ne (b2 m rfl)

variable [CommRing T] [CA.IsCNL T] {O : Over T B}

theorem Over.Pt.exists_isTw (x : O.Pt) (r : MvPowerSeries σ T) : ∃ a, B.IsTw ℓ (ev (r.map x.hom)) a :=
  let ⟨s, h, k⟩ := x.exists_gen; (B.exists_tw ℓ s h (r.map x.hom) fun _ => k _).imp fun _ h => h.1

variable (O) in
theorem exists_tw : ∃ t : MvPowerSeries σ T →+* O.Pt → Chars p σ → B.F,
    ∀ r x χ, B.Takes atTop (t r x χ) fun n => ev (r.map x.hom) (B.θ ℓ n * χ) := by
  have := B.complete
  choose a h using fun r (x : O.Pt) => x.exists_isTw ℓ r
  have k (r x χ) := mem_takes le_rfl ((h r x).2 χ)
  exact ⟨{ toFun r x := ev (a r x)
           map_one' := funext₂ fun x χ => takes_unique ((h _ x).2 χ) (one_mem (takes B le_rfl)) (by simp)
           map_zero' := funext₂ fun x χ => takes_unique ((h _ x).2 χ) (zero_mem (takes B le_rfl)) (by simp)
           map_mul' r s := funext₂ fun x χ => takes_unique ((h _ x).2 χ) (mul_mem (k r x χ) (k s x χ))
             fun _ => (evHom x.hom x.norm_le _).map_mul r s
           map_add' r s := funext₂ fun x χ => takes_unique ((h _ x).2 χ) (add_mem (k r x χ) (k s x χ))
             fun _ => (evHom x.hom x.norm_le _).map_add r s }, fun r x => (h r x).2⟩

variable (O) in
def Over.tw : MvPowerSeries σ T →+* O.Pt → Chars p σ → B.F := (exists_tw ℓ O).choose

theorem takes_tw (r) (x : O.Pt) (χ) : B.Takes atTop (O.tw ℓ r x χ) fun n => ev (r.map x.hom) (B.θ ℓ n * χ) :=
  (exists_tw ℓ O).choose_spec r x χ

theorem Over.Pt.norm_app (x : O.Pt) (u) : ‖x.app u‖ ≤ 1 :=
  (Over.IsCoeff.content (g := u.1) ⟨fun _ => u, by simp, fun _ => tendsto_const_nhds⟩).le_one x

variable (O) in
def Over.graph : Subring (MvPowerSeries σ T × MvPowerSeries σ O.tens) :=
  have := B.complete
  ⨅ (x : O.Pt) (χ : Chars p σ), (takes B le_rfl).toSubring.comap (((evHom x.app x.norm_app χ).comp (.snd _ _)).prod
    (RingHom.pi fun n => (evHom x.hom x.norm_le (B.θ ℓ n * χ)).comp (.fst _ _)))

theorem mem_graph {z} : z ∈ O.graph ℓ ↔ ∀ (x : O.Pt) (χ : Chars p σ),
    B.Takes atTop (ev (z.2.map x.app) χ) fun n => ev (z.1.map x.hom) (B.θ ℓ n * χ) := by
  simp only [Over.graph, Subring.mem_iInf]; rfl

variable (O) in
theorem tw_step (I : Ideal T) (r : MvPowerSeries σ T) (h : ∀ m, r.coeff m ∈ I) : ∃ z ∈ O.graph ℓ,
    (∀ m, z.2.coeff m ∈ I • (⊤ : Submodule T O.tens)) ∧ ∀ m, (r - z.1).coeff m ∈ I * maximalIdeal T := by
  obtain ⟨k, e, he⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  choose c hc using fun m => (Submodule.mem_span_range_iff_exists_fun T).1 (he.ge (h m))
  have H (i) : ∃ z ∈ O.graph ℓ, ∀ m, c m i - z.1.coeff m ∈ maximalIdeal T := by
    obtain ⟨w, hw⟩ : ∃ w : MvPowerSeries σ O.W, ∀ m, ¬ IsUnit (c m i - O.str (.C (w.coeff m))) :=
      Classical.skolem.1 fun m => O.residue (c m i)
    obtain ⟨s, hs, es⟩ := O.gen
    obtain ⟨a, h1, h2⟩ := B.exists_tw ℓ s hs (w.map O.W.subtype) fun m => es.le (w.coeff m).2
    obtain ⟨u, hu⟩ : ∃ u : MvPowerSeries σ O.tens, ∀ m (x : O.Pt), x.app (u.coeff m) = a.coeff m :=
      Classical.skolem.1 fun m => exists_const (Subring.closure_mono (Set.union_subset_union_right _
        (Set.image_mono fun c hc => es.ge (Subring.subset_closure (.inr hc)))) (h2 m))
    refine ⟨(w.map (O.str.comp MvPowerSeries.C), u), (mem_graph ℓ).2 fun x => ?_, hw⟩
    rw [show u.map x.app = a from MvPowerSeries.ext (hu · x),
      show (w.map (O.str.comp MvPowerSeries.C)).map x.hom = w.map O.W.subtype from MvPowerSeries.ext fun _ => x.lin _]
    exact h1.2
  choose z z1 z2 using H
  have mem (i) : e i ∈ I := he.le (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨∑ i, (.C (e i), .C (algebraMap _ _ (e i))) * z i, sum_mem fun i _ => mul_mem ((mem_graph ℓ).2 fun x χ => ?_) (z1 i),
    fun m => ?_, fun m => ?_⟩
  · simp only [MvPowerSeries.map_C, ev_C]
    exact (takes B le_rfl).algebraMap_mem (x (e i))
  · simp only [Prod.snd_sum, Prod.snd_mul, map_sum, MvPowerSeries.coeff_C_mul, ← Algebra.smul_def]
    exact sum_mem fun i _ => Submodule.smul_mem_smul (mem i) trivial
  · simp only [Prod.fst_sum, Prod.fst_mul, map_sum, MvPowerSeries.coeff_C_mul, map_sub, ← hc, ← Finset.sum_sub_distrib,
      smul_eq_mul, mul_comm (c _ _), ← mul_sub]
    exact sum_mem fun i _ => Ideal.mul_mem_mul (mem i) (z2 i m)

theorem tw_mem (r) : O.tw ℓ r ∈ O.ring σ := by
  have := B.complete
  choose a h using fun x : O.Pt => x.exists_isTw ℓ r
  refine mem_ring.2 ⟨a, fun m => ?_, funext₂ fun x χ => takes_unique (takes_tw ℓ r x χ) (mem_takes le_rfl ((h x).2 χ)) fun _ => rfl⟩
  choose! s s1 s2 s3 using tw_step ℓ O
  obtain ⟨z, z0, zs⟩ : ∃ z : ℕ → MvPowerSeries σ T × MvPowerSeries σ O.tens, z 0 = 0 ∧
    ∀ n, z (n + 1) = z n + s (maximalIdeal T ^ n) (r - (z n).1) := ⟨Nat.rec 0 fun n z => z + s (maximalIdeal T ^ n) (r - z.1), rfl, fun _ => rfl⟩
  have hz (n) : z n ∈ O.graph ℓ ∧ ∀ m, (r - (z n).1).coeff m ∈ maximalIdeal T ^ n := by
    induction n with
    | zero => simp [z0]
    | succ n ih => rw [zs, Prod.fst_add, ← sub_sub, pow_succ]; exact ⟨add_mem ih.1 (s1 _ _ ih.2), s3 _ _ ih.2⟩
  refine ⟨fun n => (z n).2.coeff m, fun n => ?_, fun x => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε =>
    (x.eventually hε).mono fun n hn => mem_closedBall_iff_norm.2 ?_⟩
  · simpa only [zs, Prod.snd_add, map_add, add_sub_cancel_left] using s2 _ _ (hz n).2 m
  refine norm_sub_le_of_isTw ℓ (y := ev ((z n).1.map x.hom)) (a := (z n).2.map x.app)
    ⟨⟨1, fun _ => x.norm_app _⟩, (mem_graph ℓ).1 (hz n).1 x⟩ (h x) (fun χ => ?_) m
  rw [norm_sub_rev, ← evHom_apply _ x.norm_le, ← evHom_apply _ x.norm_le, ← map_sub, evHom_apply]
  exact norm_ev_le (fun m => hn _ ((hz n).2 m)) χ

theorem gauss_tw (r : MvPowerSeries σ T) (x : O.Pt) : IsGreatest (Set.range fun m => ‖x (r.coeff m)‖) (gauss (O.tw ℓ r x)) := by
  have := B.complete
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨m, hm⟩ := exists_max x.hom x.norm_le (r.coeff ·)
  obtain ⟨a, h⟩ := x.exists_isTw ℓ r
  rw [show O.tw ℓ r x = ev a from funext fun χ => takes_unique (takes_tw ℓ r x χ) (mem_takes le_rfl (h.2 χ)) fun _ => rfl,
    gauss_of_isTw ℓ h hm]
  exact ⟨⟨m, rfl⟩, Set.forall_mem_range.2 hm⟩

theorem val_tw (x : ℕ → O.Pt) (ℓ : σ → ℚ_[p]) (r : MvPowerSeries σ T) :
    IsGreatest (Set.range fun m => limitNorm x (r.coeff m)) (val x (O.tw ℓ r)) := (val_spec (gauss_tw ℓ r) x).2

end ArtinSoluble.D.BoundaryPointRing
