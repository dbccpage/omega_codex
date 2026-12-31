import Gln.GaussianModel.AllRanks.Values.PrescribedDivisor

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology HaarGroup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {n : ℕ} [NeZero n] {P β J : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P]
  {C : Curve Ω (FarGroup n) P} {v : C.Var} {φ : Base.Flow v} {ψ ψ' : Profile (FarGroup n)} {l : Filter (Frame Ω (FarGroup n) P)}

def _root_.Grand.Lens.Scales (h : Lens φ) : Prop := ∀ {σ : Test (Fin n) ℝ} {τ : Exponent n} {β β'}, HasCompactSupport σ → ∫ x, σ x = 0 → Jets.Apart β σ →
  Jets.Apart β' σ → (∀ x, τ.val x = (∫ u, σ (u + x) * β (shift u)) - ∫ u, σ (u + x) * β' (shift u)) → ∀ c {ε : ℝ}, 0 < ε →
  ∀ᶠ l : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ T in h.bases c, ∀ F m m', Lens.Acts v σ β β' T δ F m m' →
    ((matrixClass (m ^ a * (m' ^ a)⁻¹) ^ l).map h.rationalConstantsEmbedding / h.ρ τ.val ^ (a * l)).Size (a * l * ε) ε

omit [Complete Ω] [IsRich Ω] in
theorem sizes_of_disc {k F : SubField Ω} (h : Height k F) {X Y : InvertibleMatrixClass Ω} {ρ} {N : ℕ} {ε : ℝ} (x : X.Over F) (y : Y.Over F) (p : 0 < N)
    (a : (X.map h.emb / ρ ^ N).Size (N * (ε / 2)) (ε / 2)) (b : disc (Y.map h.emb) ρ ≤ ε / 2 / N) : h.matrixSizes (X / Y ^ N) (ε * N) ε := by
  have one : (1 : ℝ) ≤ N := mod_cast p
  refine ⟨x.div (y.pow _), ?_⟩
  rw [InvertibleMatrixClass.map_div _ x (y.pow _), InvertibleMatrixClass.map_pow _ y]
  refine (a.trans (size_of_disc (ε := ε / 2) ?_)).mono (by nlinarith [HasSize.error_nonneg a]) (by simp)
  grw [disc_pow, disc_comm, b, mul_div_cancel₀ _ (by positivity)]

theorem Setup.acts [C.IsLine] {d : Linked n} (x : Setup v φ.neutral d.hψ.profile d.hψ'.profile) {y y' : ↥d.polesᶜ} {m m' : Auto Ω} {δ} (l : x.δ ≤ δ)
    (e : m.1.graph = x.c.ratio (x.T.K ((d.cell y).about v.base))) (e' : m'.1.graph = x.c.ratio (x.T.K ((d.cell y').about v.base))) :
    Lens.Acts v d.diff (d.cell y) (d.cell y') x.U δ x.F m m' :=
  have mem (ψ) := x.c.ratio_mem (fun j => φ.le_const (x.isFor.b j)) x.const.1 x.const.2.1 (x.mem.2 ψ)
  have dis (y : ↥d.polesᶜ) := Jets.disjoint_of_free (C.smul_injective v.base) (d.disjoint_cell y.2).2.symm
  ⟨x.full'.width, x.full'.top, x.dom, x.div.mono l l, by rw [e]; exact mem _, by rw [e']; exact mem _, (x.near (by simp) (dis y) e).trans l,
    (x.near (by simp) (dis y') e').trans l⟩

namespace Rational
variable (r : Rational φ l)
include r

section
variable {h : Lens φ} {c : ℝ} (b : h.IsBase c l id) (m : ψ' ∈ smooth n) {L : Filter (Setup v φ.neutral ψ ψ')} (le : Tendsto Setup.T L (l.map (flow φ 2)))
include b m le

theorem size_proj : ∃ s ≥ 0, ∀ t > 0, ∀ δ > 0, ∀ᶠ x in L, HasSize (h.flowed t x.c.x'.graph) (t * s) δ := by
  obtain ⟨s, s0, k⟩ := r.size_K b two_pos m
  refine ⟨s, s0, fun t p δ q => (le.eventually (k t p δ q)).mono fun x k => ?_⟩
  obtain ⟨N, n, e⟩ := x.proj
  rw [e, (h.flowed t).map_inf (v.const.comap (x.mem.2 _)) (v.const.comap (φ.le_const n)), (h.flowed t).map_comap _ (x.mem.2 _),
    (h.flowed t).map_comap _ (φ.le_const n), h.flowed_apply p, h.flowed_apply p, φ.emb_neutral p n]
  exact (k.1.comap _).inf_neutral (Neutral.comap (h.neutral n))

theorem isBase_setup (one : ψ'.mass = 1) : ∃ c, h.IsBase c L Setup.U := by
  obtain ⟨s, s0, k⟩ := r.size_proj b m le
  refine ⟨4 * c + 2 * s, fun t p U u => ?_⟩
  obtain ⟨T, base, takes⟩ := r.isBase b two_pos p (⊤ : Ω.Sub Unit)
  refine isBase_halves (base.comp le) (by positivity) fun δ q => ?_
  filter_upwards [u, k t p _ (half_pos q)] with x u k
  let ρ := h.hom.emb.comp (φ.emb t) fun _ _ _ => (φ.hom p).field
  have const {ι : Type} [Finite ι] {X : Ω.Sub ι} (c : v.const X) : h.var.const (ρ X) := h.hom.const (φ.const p c)
  obtain ⟨S, o, o', cS, K⟩ := x.down
  have cs := v.const_le x.const.2.2
  have e := ρ.graph_onMap cs
  refine ⟨u.mem, ⟨u.mem.1, by simp [takes_width u, x.full'.width], by simpa [x.full'.top, eq_comm] using u.maps.K_zero⟩, _, S, _, _,
    (x.c.cancel x.isFor.x' o o').pmap ρ ⟨cs, v.field.top⟩ v.field.bot (v.const_le (x.mem.2 _)), ρ.map_bot, h.var.rational_base.div (t • ψ'), by simp [one, p.le], cS,
    (takes_base (takes _ x.mem (by simp)).1 r.pointed h.takes x.mem ψ').symm, rfl, Cancel.pmap_new .., ⟨(congrArg (h.var.const ·) e).mpr (const x.const.2.2), const v.const.top⟩,
    (congrArg (fun X => HasSize (h.height.emb X) _ _) e).mpr ?_, fun α => ?_⟩
  · have cb (j) := φ.le_const (x.isFor.b j)
    have cx (j) := v.const.relComp x.const.2.1 (cb j)
    change HasSize (h.height.emb (h.hom.emb (φ.emb t _))) _ _
    rw [← h.flowed_apply p, Cross.graph_split, (h.flowed t).map_inter fun j => v.const.comap (cx j)]
    refine (HasSize.inter (s := fun _ => t * s + 0) (δ := fun _ => δ / 2 + 0) fun j => ?_).mono (by simp; linarith) (by simp; linarith)
    rw [(h.flowed t).map_comap _ (cx j), (h.flowed t).map_relComp x.const.2.1 (cb j)]
    exact (k.relComp (.of_neutral (by rw [h.flowed_apply p, φ.emb_neutral p (x.isFor.b j)]; exact h.neutral (x.isFor.b j)))).comap _
  obtain ⟨α, rfl⟩ := Level.surjective_ofEquiv (.refl _) t p α
  rw [← (takes _ x.mem (by simp)).1.maps.K, ← u.maps.K, K, add_comm, x.T.K_add (v.disjoint_about (v.rational_base.div ψ') α)]
  exact (Cancel.pmap_down _ ρ _ _ _ (v.field_K x.mem α)).ge.trans (congrArg _ (by simpa using ((x.c.cancel x.isFor.x' o o').down_inf_source (x.T.K (α.about v.pt))).symm)).le

end

variable [Finite β] [C.IsLine] {h : β → Lens φ} {c : β → ℝ} (b : ∀ i, (h i).IsBase (c i) l id) (d : Linked n)
include b

theorem exists_setups : ∃ L : Filter (Setup v φ.neutral d.hψ.profile d.hψ'.profile), L.NeBot ∧ Tendsto Setup.T L (l.map (flow φ 2)) ∧
    (∀ δ > 0, ∀ᶠ x in L, x.δ ≤ δ) ∧ (Fine L (fun i => (h i).toHeight) fun x => x.c.x.graph) ∧ Fine L (fun i => (h i).toHeight) fun x => x.c.x'.graph := by
  obtain ⟨s, first⟩ := r.exists_function (σ := d.hψ.profile) (σ' := d.hψ'.profile) b d.first.hψ.smooth d.first.hψ'.smooth d.first.hβ.smooth (by simp) (by simp) (by simp)
    d.first.disjoint_profile fun g => (d.first.τ_apply (shift.symm g)).symm.trans (by simp [Triple.τ, ← d.ψ_eq, ← d.ψ'_eq, IsBump.profile])
  choose z size using fun i => r.size_Γ (Unit ⊕ Unit) (b i) two_pos 2 (s i)
  let good (p : ℝ × Setup v φ.neutral d.hψ.profile d.hψ'.profile) := p.2.δ ≤ p.1 ∧
    ∃ Θ, v.const Θ ∧ p.2.c.x.graph = Θ.relComp p.2.c.x'.graph ∧ ∀ i, HasSize ((h i).rationalConstantsEmbedding Θ) (z i) p.1
  have key : ∀ δ > 0, ∀ᶠ T in l.map (flow φ 2), ∃ x, good (δ, x) ∧ x.T = T := fun δ p => by
    obtain ⟨η, q, size, le, le'⟩ := ((eventually_all.2 fun i => size i _ (half_pos p)).and ((eventually_le_nhds one_pos).and (eventually_le_nhds (by positivity : 0 < δ / 58)))).exists_gt
    obtain ⟨F, f, div, fin⟩ := first _ (lt_min (half_pos q) (Theta.accuracy_pos d.hψ.profile.mass_nonneg (half_pos q)))
    obtain ⟨B, e⟩ := (div.mono (min_le_right ..) (min_le_right ..)).exists_isEquation (half_pos q) (Jets.disjoint_of_free (C.smul_injective _) d.disjoint_profile) f
    obtain ⟨R, cR, o⟩ := exists_on F.1.graph
    filter_upwards [r.full_flow two_pos, r.off two_pos cR, eventually_all.2 fun i => size i B (.mono ⟨e.bdl, fun _ => e.target⟩ (by simp; linarith))
      (((fin i).move ((h i).hom.field e.bdl.1) (((h i).hom.emb.dist_eq f e.bdl.1).trans_le ((dist_comm ..).trans_le e.dist_le))).mono le_rfl (by grw [min_le_left, add_halves]))]
      with T m off size
    obtain ⟨x, rfl, small, Θ, g, c, graph, near⟩ := exists_stage r.full φ.rich φ.le_const φ.le_old e f (div.mono (min_le_left ..) (min_le_left ..)) (by simp) m.1 m.2
      (On.compl o off.symm)
    refine ⟨x, ⟨by dsimp only; linarith, Θ, c, graph, fun i => (((hasSize_perm g).2 (size i)).move ?_).mono le_rfl (add_halves δ).le⟩, rfl⟩
    rw [← (h i).rationalConstantsEmbedding.map_perm g (v.const_Γ ..), (h i).rationalConstantsEmbedding.dist_eq (v.const.perm_mem g (v.const_Γ ..)) c]; linarith
  have := r.neBot
  let L := comap (fun p => (p.1, p.2.T)) (𝓝 0 ×ˢ l.map (flow φ 2)) ⊓ 𝓟 {p | good p}
  have t : Tendsto (fun p => (p.1, p.2.T)) L (𝓝 0 ×ˢ l.map (flow φ 2)) := tendsto_inf_left tendsto_comap
  have g {δ : ℝ} (p : 0 < δ) : ∀ᶠ x in L, x.1 ≤ δ ∧ good x := (t.fst.eventually_le_const p).and (mem_inf_of_right (mem_principal_self _))
  have le : Tendsto Setup.T (L.map Prod.snd) _ := tendsto_map' t.snd
  have proj (i) : ∃ s, ∀ δ > 0, ∀ᶠ x in L.map Prod.snd, HasSize ((h i).rationalConstantsEmbedding x.c.x'.graph) s δ :=
    have ⟨s, _, k⟩ := r.size_proj (b i) d.hψ'.smooth le
    ⟨1 * s, fun δ p => (k 1 one_pos δ p).mono fun x k => by rwa [(h i).flowed_apply one_pos, φ.emb_one (v.const_le x.const.2.1)] at k⟩
  refine ⟨L.map Prod.snd, .map (frequently_iff_neBot.1 (frequently_comap.2 ?_)) _, le, fun δ p => eventually_map.2 ((g p).mono fun _ g => g.2.1.trans g.1),
    fine_of_forall (.of_forall fun x => x.const.1) fun i => ?_, fine_of_forall (.of_forall fun x => x.const.2.1) proj⟩
  · exact ((frequently_curry_iff _).2 ((frequently_gt_nhds 0).mono fun δ p => (key δ p).frequently.mono fun T ⟨x, g, e⟩ => ⟨(δ, x), by rw [e], g⟩)).filter_mono curry_le_prod
  obtain ⟨s, k⟩ := proj i
  refine ⟨z i + s, fun δ p => eventually_map.2 ?_⟩
  filter_upwards [g (half_pos p), eventually_map.1 (k _ (half_pos p))] with x ⟨le, _, Θ, c, e, size⟩ k
  rw [e, (h i).rationalConstantsEmbedding.map_relComp c x.2.const.2.1]
  exact ((size i).relComp k).mono le_rfl (by linarith)

theorem exists_links {𝒰 : Ultrafilter J} (scales : ∀ i, (h i).Scales) {u : Exponent n → J → InvertibleMatrixClass Ω} (const : ∀ σ j, (u σ j).Over v.const)
    (agree : ∀ i σ, Tendsto (fun j => disc ((u σ j).map (h i).rationalConstantsEmbedding) ((h i).ρ σ)) 𝒰 (𝓝 0)) :
    ∃ L : Filter (Setup v φ.neutral d.hψ.profile d.hψ'.profile), L.NeBot ∧ Tendsto Setup.T L (l.map (flow φ 2)) ∧
      Links (fun i => (h i).toHeight) 𝒰 L Setup.c (·.T.K (d.hψ.profile.about v.base)) (·.T.K (d.hψ'.profile.about v.base))
        (fun (y : ↥d.polesᶜ) x => x.T.K ((d.cell y).about v.base)) fun p => u (d.exponent p) := by
  obtain ⟨L, ne, le, small, f, f'⟩ := r.exists_setups b d
  have fine {ψ} (m : ψ ∈ smooth n) : Fine L (fun i => (h i).toHeight) (·.T.K (ψ.about v.base)) :=
    (r.fine_K b two_pos m).imp fun _ k δ p => le.eventually (k δ p)
  have dis {ψ ψ' : Profile (FarGroup n)} := Jets.disjoint_of_free (ψ := ψ) (ψ' := ψ') (C.smul_injective v.base)
  refine ⟨L, ne, le, Setup.isFor, fun x => ⟨x.const.1, x.const.2.1, fun _ => x.mem.2 _⟩, fun x => by simp [x.full.rk_K],
    fun y x => (d.disjoint_cell y.2).imp (x.full.isCompl (by simp) (by simp) ∘ dis) (x.full.isCompl (by simp) (by simp) ∘ dis),
    ⟨fine d.hψ.smooth, fine d.hψ'.smooth, f, f', fun y => fine (d.apart y.2).test⟩, fun y ε p => ?_, fun y ε p => ?_⟩
  · refine ((continuous_subtype_val.tendsto y).eventually ((d.tendsto_cell y).eventually_le_const p)).mono fun z k x => ?_
    grw [Frame.dist_K_about_le, x.full.unit, k]; linarith
  choose c base using fun i => r.isBase_setup (b i) d.hψ'.smooth le (by simp)
  refine Eventually.frequently ?_
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => scales i (τ := d.exponent y) (σ := d.diff) (d.hψ.compact.sub d.hψ'.compact) d.integral_diff
    (d.apart y.1.2) (d.apart y.2.2) (fun x => by rw [d.integral_cell, d.integral_cell]; simp [Linked.exponent, d.div_eq]) (c i) (half_pos p)] with k k0 H
  obtain ⟨a, a0, H⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 H)).exists
  obtain ⟨δ, δ0, H⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 H)).exists
  refine ⟨a, a0, (eventually_all.2 fun i => (agree i (d.exponent y)).eventually_le_const (by positivity : 0 < ε / 2 / (a * k : ℕ))).mono fun j unit => ?_⟩
  filter_upwards [small δ δ0, eventually_all.2 fun i => ((base i).tendsto (.of_forall Setup.mem')).eventually (H i)] with x small H m m' e e' i
  have acts := x.acts small e e'
  rw [← Nat.cast_mul]
  refine sizes_of_disc (h i).toHeight ((InvertibleMatrixClass.over_matrixClass_iff.2 (Auto.mul_mem (Auto.pow_mem acts.const a) (Auto.pow_mem (Auto.inv_mem acts.const') a))).pow k)
    (const ..) (Nat.mul_pos a0 k0) ?_ (unit i)
  rw [inv_pow, Nat.cast_mul]
  exact H i _ _ _ acts

end Rational
end Grand.Value
