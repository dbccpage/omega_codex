import Gln.GaussianModel.AllRanks.Heights.FarHeight.Scalar
import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules
import Gln.GaussianModel.Foundations.CodesAndCurves.Length

noncomputable section

namespace Grand.FarPlace
open GaussianFoundations GaussianFoundations.Reduction Lin.Sub Maass RankTwoForms.Planes Filter Topology Finset NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Finite ι] [Finite κ] {s t ε δ d : ℝ}

theorem rk_le_loss {L K : Lin} [Ranked L] [Ranked K] (φ : Spec L K) (σ : L.Map Unit Unit) (e : L.Map (B × Unit) Unit) {ρ : B → L.Map Unit Unit}
    (z : ∀ b, φ (ρ b).graph ≤ ker .snd) : rk σ.range ≤ rk (σ - e.comp (.tuple ρ)).range + φ.mapLoss .snd σ.graph + φ.mapLoss .fst e.graph := by
  let J := ((Lin.Map.tuple ρ).pair (e.comp (.tuple ρ))).graph
  have zero {x} (m : x ∈ φ J) (b u) : x (.inr (.inl (b, u))) = 0 := by
    have := z b (mem_comap.1 (φ.le_comap (f := .pull (Sum.map id fun u => .inl (b, u))) (X := J) (Y := (ρ b).graph)
      (fun x m => by simp_all [J, Lin.Map.mem_graph, funext_iff]) m))
    simp_all [funext_iff]
  have eq : (φ J).map (.pull (Sum.map id .inr)) = φ (e.comp (.tuple ρ)).graph :=
    eq_of_le_of_rk_le (map_le_iff.2 (φ.le_comap fun x m => Lin.Sub.mem_comap.2 <| Lin.Map.mem_graph.2 <| funext fun u => by
      simpa using congrFun (Lin.Map.mem_graph.1 m) (.inr u)))
      (by rw [rk_map_eq fun x m h => by have := zero m; simp_all [funext_iff]]; simp [J])
  have le : (φ (e.comp (.tuple ρ)).graph).map .snd ≤ (φ e.graph).comap .inr := by
    rw [← eq, map_le_iff, map_le_iff]; intro x m
    simp only [Lin.Sub.mem_comap]
    convert Lin.Sub.mem_comap.1 (φ.le_comap (f := .snd) (X := J) (Y := e.graph) (fun x m => ?_) m) using 1
    · ext (⟨b, u⟩ | u) <;> simp [zero m]
    · rw [Lin.Sub.mem_comap, Mat.pull_app, ← Lin.Map.mem_graph.1 m]; simp [Lin.Map.mem_graph]
  have a := σ.dist_graph (e.comp (.tuple ρ))
  have b := rk_map_fst_add (φ e.graph)
  simp only [dist_eq_two_mul_excess, Lin.Map.rk_graph, φ.rk_eq] at a b
  rw [Spec.mapLoss, Spec.mapLoss, Lin.Map.graph_total, rk_top, Lin.Map.range, Lin.Map.image, relImage_top]
  linarith [rk_mono le, rk_le_rk_add_excess ((φ σ.graph).map .snd) ((φ (e.comp (.tuple ρ)).graph).map .snd),
    (excess_map_le₃ .snd _ _).trans (φ.excess_spec_le σ.graph (e.comp (.tuple ρ)).graph)]

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n]

section
variable {V : A → L.Div} (p : ∀ a, 0 ≤ V a) (j : Pairwise fun a b => V a ⊓ V b = 0)
include p j

theorem sum_mapLoss {X : L.Sub ι} (h : HasSize X s δ) (f : Mat ι κ) : ∑ a, ddeg (V a) * (red (V a)).mapLoss f X ≤ s + (∑ a, ddeg (V a)) * δ := by
  obtain ⟨Y, b, l, d⟩ := h
  have le a : (red (V a)).mapLoss f X ≤ (red (V a)).mapLoss f Y + δ := by
    rw [Spec.mapLoss, Spec.mapLoss]
    linarith [rk_le_rk_add_excess (X.map f) (Y.map f), excess_map_le₃ f X Y, rk_le_rk_add_excess ((red (V a) Y).map f) ((red (V a) X).map f),
      (excess_map_le₃ f _ _).trans ((red (V a)).excess_spec_le Y X), dist_eq_excess_add_excess Y X]
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le a) (divisor_degree_nonneg (p a))).trans ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  linarith [sum_mapLoss_le (S := univ) (fun a _ => p a) (j.set_pairwise _) f b, ht_nonneg (Bdl.map (f := f) b), ht_nonneg (show Bdl (Y ⊓ ker f) by in_class)]

theorem rk_le_of_vanish {σ : L.Map Unit Unit} {e : A → L.Map (B × Unit) Unit} {ρ : A → B → L.Map Unit Unit} (d0 : 0 < d) (l : d ≤ ∑ a, ddeg (V a))
    (z : ∀ a b, 0 < ddeg (V a) → distAt (V a) (ρ a b).graph (ker .snd) = 0) (hs : HasSize σ.graph s s) (ht : ∀ a, HasSize (e a).graph t t)
    (near : ∀ a, rk (σ - (e a).comp (.tuple (ρ a))).range ≤ ε) : rk σ.range ≤ ε + (1 + d⁻¹) * (s + Fintype.card A * t) := by
  have each a : ddeg (V a) * (rk σ.range - ε - t) ≤ ddeg (V a) * (red (V a)).mapLoss .snd σ.graph + t := by
    obtain o | o := (divisor_degree_nonneg (p a)).eq_or_lt
    · simpa [← o] using (ht a).size_nonneg
    have u := rk_le_loss (red (V a)) σ (e a) fun b => (dist_eq_zero.1 ((distAt_eq ⟨p a, o⟩ ..).symm.trans (z a b o))).le.trans (by simpa using (red (V a)).comap_le (⊥ : L.Sub Unit) (.snd : Mat (Unit ⊕ Unit) Unit))
    have v := sum_mapLoss (A := Unit) (fun _ => p a) Subsingleton.pairwise (ht a) .fst
    simp only [Fintype.sum_unique] at v
    grw [u, near a]; linarith
  have total := sum_le_sum (s := univ) fun a _ => each a
  simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at total
  have one : (1 : ℝ) ≤ Fintype.card A := mod_cast (nonempty_of_sum_ne_zero (d0.trans_le l).ne').card_pos
  have t0 := (ht (nonempty_of_sum_ne_zero (d0.trans_le l).ne').choose).size_nonneg
  have s0 := hs.size_nonneg
  have : rk σ.range - ε - t - s ≤ (∑ a, ddeg (V a))⁻¹ * (s + Fintype.card A * t) := (le_inv_mul_iff₀ (d0.trans_le l)).2 (by linarith [sum_mapLoss p j hs .snd])
  grw [← l] at this
  linarith [le_mul_of_one_le_left t0 one]

end

theorem distAt_number {K : Type} [Field K] [NumberField K] {e : K →+* Qbar} {D x} (h : HasLogs e D x) {S : Finset (HeightOneSpectrum (𝓞 K))} {z : _ → ℝ} {V}
    (o : PosDiv V) (v : V = ∑ 𝔭 ∈ S, z 𝔭 • (W.wide e).div (some 𝔭)) (l : ∀ 𝔭 ∈ S, D (.inr 𝔭) ≤ -z 𝔭) : distAt V (number W x).1.graph (ker .snd) = 0 := by
  have F : RankTwoForms.Planes.Frame W (.N τ) := Classical.arbitrary _
  obtain ⟨y, eq⟩ := ((h.poles.le (.inl (Classical.arbitrary _)) _ (lt_add_one _)).mono fun _ h => h.imp fun _ => And.left).choice
  have van : W.Vanishes V x := SumClosed.congr (AllFields.vanishes_of_abs e (h.poles.adm.congr (eq.mono fun _ => .symm)) o.nonneg v.le fun 𝔭 m c lt => by
    filter_upwards [eq, h.poles.le _ c ((l 𝔭 m).trans_lt lt)] with i a ⟨_, b, l⟩
    rwa [e.injective (a.trans b.symm)]) eq
  have zero {Ω : Lin} : (0 : Ω.Map Unit Unit).graph = ker .snd := by ext; simp [Lin.Map.mem_graph, eq_comm]
  rw [distAt_eq o, dist_eq_zero, h.val_eq F, ← F.op_block, F.red_graph _ _ (.scalar (van.integral_of_vanishes o.nonneg)), F.mod_eq_zero _ _ o (.scalar van), zero]
  simpa [Lin.Sub.prod] using ((red V).map_prod (⊤ : L.Sub Unit) (⊥ : L.Sub Unit)).symm

theorem rk_le_of_places (H : FarHeight W n) {P : ∀ k, Finset (HeightOneSpectrum (𝓞 (H.K k)))} {z : ∀ k, HeightOneSpectrum (𝓞 (H.K k)) → ℝ} {d' : ℝ} (z0 : 0 ≤ z)
    (d0 : 0 < d) (wt : ∀ᶠ k in H.𝒰, (∑ 𝔭 ∈ P k, z k 𝔭 / Module.finrank ℚ (H.K k)) / H.unit k ∈ Set.Icc d d') {φ : A → B → Test (Fin n) ℝ}
    (deep : ∀ᶠ k in H.𝒰, ∀ 𝔭 ∈ P k, ∃ a, ∀ b, (H.dir k).scalar 0 (H.window k) (φ a b) (.inr 𝔭) ≤ -z k 𝔭) {σ : H.world.Map Unit Unit}
    {e : A → H.world.Map (B × Unit) Unit} (hs : HasSize σ.graph s s) (ht : ∀ a, HasSize (e a).graph t t)
    (near : ∀ a, rk (σ - (e a).comp (.tuple fun b => (H.scalar 0 (φ a b)).1)).range ≤ ε) : rk σ.range ≤ ε + (1 + d⁻¹) * (s + Fintype.card A * t) := by
  classical
  let good k 𝔭 a := ∀ b, (H.dir k).scalar 0 (H.window k) (φ a b) (.inr 𝔭) ≤ -z k 𝔭
  let S a k := {𝔭 ∈ P k | ∃ h : ∃ a, good k 𝔭 a, h.choose = a}
  let U a k := ∑ 𝔭 ∈ S a k, z k 𝔭 • (W.wide (H.e k)).div (some 𝔭)
  have p k 𝔭 : 0 ≤ z k 𝔭 • (W.wide (H.e k)).div (some 𝔭) := smul_nonneg (z0 k 𝔭) ((W.wide _).div_nonneg _)
  have pos a k : 0 ≤ U a k := sum_nonneg fun 𝔭 _ => p k 𝔭
  replace wt : ∀ᶠ k in H.𝒰, ∑ a, ddeg (U a k) / H.unit k ∈ Set.Icc d d' := by
    filter_upwards [wt, deep] with k wt deep
    rw [← sum_div, ← map_sum]
    simp only [U, S, sum_filter]
    rw [sum_comm, map_sum]
    convert wt using 3 with 𝔭 m
    simp [exists_prop_of_true (show ∃ a, good k 𝔭 a from deep 𝔭 m), (W.wide _).divisorDegree_div, W.unit_wide, div_eq_mul_inv]
  choose V v using fun a => H.limit.exists_div (U a) (C := d') <| wt.mono fun k h => by
    rw [abs_of_nonneg (pos a k)]; exact (single_le_sum (fun a _ => div_nonneg (divisor_degree_nonneg (pos a k)) (H.unit_pos k).le) (mem_univ a)).trans h.2
  have lim a := H.limit.tendsto_divisorDegree (V a)
  simp only [v] at lim
  refine rk_le_of_vanish (V := V) (fun a => H.limit.div_nonneg_iff.2 (by simp only [v, pos, implies_true])) (fun a b ne => H.limit.div_ext fun k => ?_) d0
    (ge_of_tendsto (tendsto_finsetSum _ fun a _ => lim a) (wt.mono fun _ h => h.1)) (fun a b o => ?_) hs ht near
  · rw [Limit.term_inf, v, v, map_zero]
    refine inf_sum_eq_zero (pos a k) fun 𝔭 m => ?_
    rw [inf_comm]
    exact inf_sum_eq_zero (p k 𝔭) fun 𝔮 m' => Probe.smul_inf_smul (z0 k 𝔭) (z0 k 𝔮) ((W.wide _).div_inf fun h => by
      cases h; exact ne ((mem_filter.1 m').2.2.symm.trans (mem_filter.1 m).2.2))
  refine tendsto_nhds_unique_of_eventuallyEq ((H.origin.isNumber_scalar _).to_number.tendsto_distAt (H.limit.to_bot.comap _) o.ne') tendsto_const_nhds ?_
  filter_upwards [(lim a).eventually_const_lt o] with k l
  rw [v]
  refine distAt_number ((H.origin.isNumber_scalar _).logs k) ⟨pos a k, (div_pos_iff_of_pos_right (H.unit_pos k)).1 l⟩ rfl fun 𝔭 m => ?_
  obtain ⟨h, rfl⟩ := (mem_filter.1 m).2
  exact h.choose_spec b

end Grand.FarPlace
