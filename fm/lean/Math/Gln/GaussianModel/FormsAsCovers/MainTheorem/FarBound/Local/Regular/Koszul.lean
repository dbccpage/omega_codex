import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.SystemComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model Tests Tests.Sec
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Close)
open scoped ENNReal

section
variable {E E' R U ι σ : Type} [Ring E] [Ring E'] [Ring R] [AddCommGroup U] [Module R U] [Fintype ι] [DecidableEq ι] [Fintype σ] [LinearOrder σ]
  (G : Gauge R) (ρ : E →+* Module.End R U)

def matrix (g : ι → ι → E) : Module.End R (ι → U) := .pi fun i => ∑ j, ρ (g i j) ∘ₗ .proj j

theorem gauge_pi (N : ι → Submodule R U) : G (.pi univ N) ⊥ = ∑ i, G (N i) ⊥ := by rw [← G.pi, Submodule.pi_univ_bot]

theorem gauge_matrix {e g : ι → ι → E} (u : Hall.IsUnits e) (comm : ∀ i j k l, Commute (e i j) (g k l)) {N : ι → Submodule R U} (keep : ∀ i j k, ∀ v ∈ N k, ρ (e i j) v ∈ N k)
    (o : ι) : G ((Submodule.pi univ N).map (matrix ρ g)) ⊥ = Fintype.card ι * G (⨆ j, (N j).map (ρ (∑ i, e i o * g i j))) ⊥ := by
  have mul (i j k l v) : ρ (e i j) (ρ (e k l) v) = if j = k then ρ (e i l) v else 0 := by rw [← Module.End.mul_apply, ← map_mul, u.mul]; split <;> simp
  have swap (i j k l v) : ρ (g k l) (ρ (e i j) v) = ρ (e i j) (ρ (g k l) v) := LinearMap.congr_fun ((comm i j k l).map ρ).eq.symm v
  let Φ := matrix ρ (Function.swap e)
  have inv : Function.Involutive Φ := fun v => funext fun i => by simpa [Φ, matrix, mul, Function.swap] using congrArg (ρ · (v i)) u.sum
  have eq (v k) : Φ (matrix ρ g v) k = ∑ j, ρ (∑ i, e i o * g i j) (ρ (e o k) (v j)) := by simp [Φ, matrix, mul, swap, Function.swap]; exact Finset.sum_comm
  suffices ((Submodule.pi univ N).map (matrix ρ g)).map Φ = .pi univ fun _ => ⨆ j, (N j).map (ρ (∑ i, e i o * g i j)) by
    rw [← LinearMap.ker_eq_bot.2 inv.injective, ← G.map_bot, this, gauge_pi]; simp
  refine le_antisymm ?_ fun v m => ?_
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩ k -
    exact eq v k ▸ Submodule.sum_mem_iSup fun j => Submodule.mem_map_of_mem (keep _ _ _ _ (m j trivial))
  choose w sum using fun k => (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (fun j => (N j).map (ρ (∑ i, e i o * g i j))) (v k)).1 (by simpa using m k trivial)
  choose z mem same using fun k j => Submodule.mem_map.1 (w k j).2
  refine ⟨_, ⟨fun j => ∑ k, ρ (e k o) (z k j), fun j _ => sum_mem fun k _ => keep _ _ _ _ (mem k j), rfl⟩, funext fun k => ?_⟩
  simp [eq, ← sum, ← same, mul, swap]

def koszul (x : σ → E) (S T : Finset σ) : E := ∑ i ∈ S with S.erase i = T, RamanujanBound.Koszul.sign i S • x i

theorem matrix_koszul (x : σ → E) (c S) : matrix ρ (koszul x) c S = ∑ i ∈ S, RamanujanBound.Koszul.sign i S • ρ (x i) (c (S.erase i)) := by
  simp only [matrix, koszul, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, map_zsmul]
  simp only [Finset.sum_filter]; rw [Finset.sum_comm]; simp

def column (e : Finset σ → Finset σ → E) (x : σ → E) (T : Finset σ) : E := ∑ S, e S ∅ * koszul x S T

theorem map_column (f : E →+* E') (e) (x : σ → E) (T) : f (column e x T) = column (f <| e · ·) (f <| x ·) T := by simp [column, koszul]

def koszulHomologyLength₂ (x : σ → E) (N : ℕ → Submodule R U) : ℝ≥0∞ :=
  G (.pi univ (N ·.card) ⊓ (matrix ρ (koszul x)).ker) ((Submodule.pi univ (N ·.card)).map (matrix ρ (koszul x)))

theorem koszulHomologyLength_add_eq_sum {e} {x : σ → E} {N : ℕ → Submodule R U} (u : Hall.IsUnits e) (central : ∀ i, x i ∈ Subring.center E) (keep : ∀ i j k, ∀ v ∈ N k, ρ (e i j) v ∈ N k)
    (next : ∀ i k, ∀ v ∈ N k, ρ (x i) v ∈ N (k + 1)) :
    koszulHomologyLength₂ G ρ x N + 2 * Fintype.card (Finset σ) * G (⨆ T, (N T.card).map (ρ (column e x T))) ⊥ = ∑ T : Finset σ, G (N T.card) ⊥ := by
  let _ : Module (Subring.center E) U := .compHom U (ρ.comp (Subring.subtype _))
  have eq (c) : matrix ρ (koszul x) c = RamanujanBound.Koszul.d (fun i => (⟨_, central i⟩ : Subring.center E)) c := funext (matrix_koszul ρ x c)
  have le : (Submodule.pi univ (N ·.card)).map (matrix ρ (koszul x)) ≤ .pi univ (N ·.card) ⊓ (matrix ρ (koszul x)).ker := by
    rintro _ ⟨c, m, rfl⟩
    exact ⟨fun S _ => matrix_koszul ρ x c S ▸ sum_mem fun i k => zsmul_mem (Finset.card_erase_add_one k ▸ next i _ _ (m _ trivial) : _ ∈ N S.card) _, by simp [eq]⟩
  simp only [column]
  rw [mul_assoc, ← gauge_matrix G ρ (g := koszul x) (N := (N ·.card)) u (fun _ _ _ _ => Subring.mem_center_iff.1 (sum_mem fun i _ => zsmul_mem (central i) _) _)
    fun _ _ _ => keep _ _ _, two_mul, ← add_assoc, koszulHomologyLength₂, G.add_of_le le bot_le, G.map_bot, ← gauge_pi, add_comm, ← G.inf_right, inf_bot_eq]

end

section
variable {K F E ι : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [AddCommGroup E] [Module ℚ E] [Fintype ι] {d : ℕ} (C : Chart K F E d)
  {L R : Val E → ℝ} {Q : ι → Val E → ℝ} {a : ι → ℕ → F} {η r : ℝ}

theorem space_eq (p : IsPolytope R) : C.variety.space R = C.variety.Γ R := by
  have := Rk.add_of_le (C.variety.space_le_Γ R) bot_le
  rw [C.variety.Rk_Γ, Pads.Rk_space (C.even R p)] at this
  exact (C.variety.space_le_Γ R).antisymm (Rk.closed_closure _ (show Rk _ (C.variety.space R) = 0 by simpa using this))

theorem close_comb (p : IsPolytope R) (m : ∀ j, .mk late (a j) ∈ C.variety.𝒜 L) (l : ∀ j, L + Q j ≤ R) (z : 0 < η) :
    ∀ᶠ i : ℕ × ℕ in iteratedPairUltrafilter, Close K η (η * C.κ i.2) (comb (a · i.1) fun j => C.variety.pad (Q j) i.2) (od '' C.variety.pad R i.2) := by
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt z (Fintype.card ι)
  have le (j) : (C.variety.space (Q j)).map (C.variety.act (.mk late (a j))) ≤ C.variety.space R := by
    rw [space_eq C p]; exact Submodule.map_le_iff_le_comap.2 fun v k => C.variety.Γ_mono (l j) (m j _ v (C.variety.space_le_Γ _ k))
  have this (j : ι) := C.variety.axioms.eventually_excess ((Rk.eq_zero (le j)).trans_lt (ENNReal.ofReal_pos.2 ε0))
  refine eventually_pair_iff_eventually_eventually.2 ((eventually_all.2 this).mono fun i h => (eventually_all.2 h).mono fun m h => ?_)
  rw [mul_comm]
  exact .of_excess (by positivity) (((excess_iUnion ..).trans (Finset.sum_le_sum (g := fun _ => ε) fun j _ => h j)).trans_lt (by simpa using lt))

omit [Fintype ι] in
theorem Rk_comb_le (p : ∀ j, IsPolytope (Q j)) (r0 : 0 ≤ r) (h : ∀ η > 0, ∀ᶠ i : ℕ × ℕ in iteratedPairUltrafilter, HasFewFunctions K η (r * C.κ i.2) (comb (a · i.1) fun j => C.variety.pad (Q j) i.2)) :
    Rk (⨆ j, (C.variety.Γ (Q j)).map (C.variety.act (.mk late (a j)))) ⊥ ≤ .ofReal r := by
  refine (Rk.mono (iSup_le fun j => ?_) Ambient.of_empty.le).trans (Ambient.Rk_of_le (A := fun i : ℕ × ℕ => comb (a · i.1) fun j => C.variety.pad (Q j) i.2)
    (.of_near r0 fun η z => (h η z).mono fun i h => (close_empty.2 (h.weaken le_rfl (by rw [mul_comm]; gcongr; linarith))).2))
  rw [← space_eq C (p j), C.variety.map_space]
  exact Ambient.lim_mono fun _ => Submodule.span_mono (image_mono (subset_iUnion_of_subset j subset_rfl))

theorem flaw_eq_zero_of_isParams {x} (h : IsParams C.variety L x) (p : IsPolytope R) : koszulHomologyLength₂ Rk (Module.toModuleEnd _ _) (x · |>.1) (fun n => C.variety.Γ (R + n • L)) = 0 :=
  Rk.eq_zero fun c ⟨m, z⟩ => by
    have eq (c) : matrix (Module.toModuleEnd (Values K)ᵐᵒᵖ C.variety.Amb) (koszul (x · |>.1)) c = RamanujanBound.Koszul.d x c := funext (matrix_koszul _ _ c)
    obtain ⟨b, m, e⟩ := h.exact p 0 le_rfl c (by simpa using m) (congrFun ((eq c).symm.trans z))
    exact ⟨b, by simpa using m, (eq b).trans (funext fun T => (sub_eq_zero.1 (e T)).symm)⟩

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {L : P → ℝ}

theorem exists_above {ι : Type} {D : ι → _} {Q : ι → _} (q : ∀ j, X.Near (D j) (Q j)) (s : Finset ι) : ∃ E R, X.Near E R ∧ 0 < X.vol E ∧ ∀ j ∈ s, Q j ≤ R := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨_, (X.exists_near X.isConvex_first).imp fun _ h => ⟨h, X.vol_first, nofun⟩⟩
  | cons j s _ ih =>
  obtain ⟨E, R, e, p, l⟩ := ih
  exact ⟨_, _, (q j).sup e, p.trans_le (Free.vol_mono X e.1 ((q j).sup e).1 le_sup_right), (Finset.forall_mem_cons ..).2 ⟨le_sup_left, fun k m => le_sup_of_le_right (l k m)⟩⟩

theorem exists_spans {x} (h : X.self.all.IsChart L x) {e : Finset (Fin (d + 1)) → _ → X.k} (u : Hall.IsUnits e) : ∃ a : _ → ℕ × ℕ → X.F,
    (∀ T, mk₂ (a T) = column (fun i j => X.self.embed (emb X.k X.F (e i j))) (X.self.fn <| x ·) T ∧ mk₂ (a T) ∈ secs X L) ∧ ∃ R, X.Near L R ∧ ∀ ⦃D Q⦄, X.Near D Q →
      ∀ ρ > 0, 2 * Fintype.card (Finset (Fin (d + 1))) * ρ < ∑ T : Finset (Fin (d + 1)), X.vol (D + T.card • L) → Spans a (fun T => Q + T.card • R) ρ := by
  obtain ⟨R, x, near : X.Near L R, params, rfl⟩ := h
  let C (n) := (X.chart n).map X.self.change
  have pad (n Q i) : (C n).variety.pad Q i = (X.chart n).variety.pad Q i := self_pad n Q i
  let j : X.k →+* UltraPower X.F late := ((UltraPower.diag late).comp (emb X.k X.F)).toRingHom
  let b (T) : X.self.Ring := fun n => column (j <| e · ·) (x n · |>.1) T
  have const (n c) : j c ∈ (C n).variety.𝒜 0 := mem_of_eq_of_mem (emb_mk fun _ => c).symm ((C n).variety.const_mem _)
  have mem (T n) : b T n ∈ (C n).variety.𝒜 (R n) :=
    sum_mem fun S _ => zero_add (R n) ▸ (C n).variety.mul_mem (const n _) (sum_mem fun i _ => zsmul_mem ((params n).mem i) _)
  choose a eq using fun T n => UltraPower.mk_surjective late (b T n)
  refine ⟨fun T i => a T i.1 i.2, fun T => ?_, R, near, fun D Q q ρ ρ0 lt => ?_⟩
  · rw [show (mk₂ fun i => a T i.1 i.2) = X.self.fn (b T) from congrArg X.self.fn (funext (eq T))]
    refine ⟨.trans (congrArg _ (funext fun n => ?_)) (map_column X.self.fn (fun S T _ => j (e S T)) (fun i n => (x n i).1) T), fn_mem_secs_of_near near (mem T)⟩
    exact (map_column (Pi.evalRingHom _ n) (fun S T _ => j (e S T)) (fun i => show X.self.Ring from fun n => (x n i).1) T).symm
  have rows (T : Finset (Fin (d + 1))) : X.Near (D + T.card • L) (Q + T.card • R) := q.add (by simpa only [Nat.cast_smul_eq_nsmul] using near.nat T.card)
  obtain ⟨E, W, w, big, le⟩ := exists_above (fun T => near.add (rows T)) .univ
  obtain ⟨δ, δ0, gap⟩ := exists_pos_mul_lt (sub_pos.2 lt) (2 * Fintype.card (Finset (Fin (d + 1))) * (3 * X.vol E + 4))
  have close (n) {η} := close_comb (C n) (a := (a · n)) (Q := fun T => Q n + T.card • R n) (η := η) (w.2 n) (fun T => eq T n ▸ mem T n) fun T => le T (by simp) n
  suffices ∀ᶠ n in late, ∀ᶠ i : ℕ × ℕ in iteratedPairUltrafilter, ¬HasFewFunctions X.k δ (ρ * (C n).κ i.2) (comb (a · n i.1) fun T => (C n).variety.pad (Q n + T.card • R n) i.2) from
    ⟨E, W, w, big, δ, δ0, fun η z => eventually_pair_iff_eventually_eventually.2 <| this.mono fun n h => by simpa only [pad] using! eventually_pair_iff_eventually_eventually.1 (h.and (close n z))⟩
  filter_upwards [eventually_pair_iff_eventually_eventually.1 (pad_low (δ := 3 * δ) w (sub_lt_self _ δ0)), (X.self.tower.tendsto w).eventually_lt_const (lt_add_of_pos_right _ δ0),
    (tendsto_finsetSum .univ fun T _ => X.self.tower.tendsto (rows T)).eventually_const_lt
      (u := 2 * Fintype.card (Finset (Fin (d + 1))) * (ρ + δ * (3 * X.vol E + 4))) (by dsimp only; linarith)] with n low (up : (C n).variety.vol _ < X.vol E + δ) lt
  refine Ultrafilter.eventually_not.2 fun few => lt.not_ge ?_
  have sum := koszulHomologyLength_add_eq_sum Rk (Module.toModuleEnd _ (C n).variety.Amb) (x := (x n · |>.1)) (N := fun k => (C n).variety.Γ (Q n + k • R n)) (u.map j) (x n · |>.2)
    (fun _ _ _ v m => (C n).variety.Γ_mono (zero_add _).le (const n _ _ v m)) fun i k v m => (C n).variety.Γ_mono (le_of_eq (by module)) ((params n).mem i _ v m)
  have rank := Rk_comb_le (C n) (a := (a · n)) (r := ρ + δ * (3 * X.vol E + 4)) (fun T => (rows T).2 n) (by positivity) fun η η0 => by
    obtain ⟨θ, z, l⟩ := exists_between (lt_min δ0 (half_pos η0))
    rw [lt_min_iff] at l
    filter_upwards [few, close n z, tendsto_snd_pairFilter.eventually (low.and (eventually_hasFewFunctions_of_isPolytope (C n) (w.2 n) z))] with i few close h
    have f (Q) := (C n).variety.finite_pad Q i.2
    rw [tailChartSectionSet, ← self_pad] at h
    refine (few_part_of_not_few_whole (((f _).image od).union (finite_comb fun _ => f _)) subset_union_right ((h.2.of (.move odd (f _))).close close.union)
      (mt (fun k => (k.of ((Under.under_move_image odd (f _)).left (.of_subset subset_union_left))).weaken (by linarith) le_rfl) h.1) few).weaken (by linarith) ?_
    change _ + (_ - _ * ((C n).κ i.2 : ℝ)) ≤ _
    nlinarith [((C n).κ i.2).cast_nonneg (α := ℝ)]
  simp only [eq] at rank
  have := sum.ge.trans (add_le_add (flaw_eq_zero_of_isParams (C n) (params n) (q.2 n)).le (mul_le_mul_right rank _))
  exact (ENNReal.toReal_sum fun _ _ => ((C n).variety.Rk_Γ _).trans_ne ENNReal.ofReal_ne_top).ge.trans ((ENNReal.toReal_mono (by finiteness) this).trans_eq (by simp; positivity))

end FormsAsCovers.Summit.Far.Regular
