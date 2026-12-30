import Gln.GaussianModel.AllRanks.Twisted.PolynomialFrame
import Gln.GaussianModel.AllRanks.Twisted.CrossingField

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function MeasureTheory ComplexConjugate
open GaussianFoundations.Integers (constants)

variable {k Ω E E' L : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor Ω] {δ δ' s : ℝ}

theorem Presents.mono {F : SubField Ω} {X a} (h : Presents F δ X a) (l : δ ≤ δ') : Presents F δ' X a :=
  let ⟨τ, Q, a, b, c, d, e⟩ := h; ⟨τ, Q, a, b, c, d, e.trans (mul_le_mul_of_nonneg_right l (rk_nonneg Q))⟩

theorem exists_auto_near (σ : SitedFieldEmbedding k Ω) {X : k.Sub (Unit ⊕ Unit)} {a : Auto Ω} (h : dist a.1.graph (σ X) ≤ δ) : ∃ b : Auto k, dist X b.1.graph ≤ 5 * δ := by
  obtain ⟨b, -, -, l⟩ := exists_extends (R := X) rich_top trivial Set.countable_empty (by simp)
  have c (f : Mat Unit _) (e : a.1.graph.comap f = ⊥) : rk (X.comap f) ≤ δ := by
    have := (dist_comap_le f ..).trans h; rwa [e, dist_of_le bot_le, rk_bot, sub_zero, ← σ.map_comap, σ.rk_eq] at this
  have r := (abs_le.1 ((abs_rk_sub_le ..).trans h)).2; rw [σ.rk_eq, Lin.Map.rk_graph] at r
  exact ⟨b, by rw [dist_eq_two_mul_excess, Lin.Map.rk_graph]; linarith [c _ (Auto.graphIso a).kernel, c _ (Auto.graphIso a).slack]⟩

variable [Complete Ω] [IsRich Ω] [World E] [Tame E] [World E'] [Tame E'] [World L] [Tame L] {G : HaarGroup} [Points G G] [Waves G] {V : Set G}
  {A : Curve k G G} {C : Curve L G G} {C' : Curve Ω G G} {q : Quad G}

theorem abs_mass_ripple (ψ : Profile G) (κ h θ ξ) : |(((PhaseProfile.ripple ψ κ h).turn θ).profileAtFrequency ξ).mass - (PhaseProfile.ripple ψ κ h).mass| ≤ ‖hat κ ξ‖ := by
  have i : Integrable fun u => κ u * conj (wave ξ u : ℂ) * conj (θ : ℂ) :=
    ψ.integrable.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall (by simpa using h))
  rw [PhaseProfile.mass_ripple, Divisor.mass_eq_integral, Divisor.mass_eq_integral, ← integral_sub (Divisor.integrable _) ψ.integrable]
  simp only [PhaseProfile.frequency_apply, PhaseProfile.turn_apply, PhaseProfile.ripple_apply, add_sub_cancel_left, Circle.coe_mul, _root_.map_mul, ← mul_assoc]
  exact (congrArg abs (integral_re i)).trans_le ((Complex.abs_re_le_norm _).trans (by simp [integral_mul_const, hat]))

theorem exists_basis (hV : V ∈ 𝓝 1) (pl : Plain V A) {e : SitedFieldEmbedding k L} {e' : SitedFieldEmbedding k Ω} (ab : LiesOver V A e C) (ab' : LiesOver V A e' C') {k₀ : SubField k}
    (rich : k₀.Rich) (ne : ∀ {ι : Type} [Finite ι] {X : k.Sub ι}, k₀ X → Neutral (e X))
    (x : Values E k (cocompact G)) {j : SitedFieldEmbedding k E} (ov : ∀ ξ, (x.val ξ).Over j (.id k)) (nj : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), Neutral (j X))
    (x' : Values E' Ω (cocompact G)) (ρ : SitedFieldEmbedding E E') (cρ : ∀ X : E.Sub Unit, cost (ρ X) ≤ cost X) (nρ : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), Neutral (ρ (j X)))
    (vρ : ∀ {ι : Type} [Finite ι] (ξ) (X : E.Sub ι), x'.val ξ (ρ X) = e' (x.val ξ X))
    (thick : ∀ S, ∀ δ > 0, ∃ K : PhaseProfile G → E.Sub Unit, ∀ᶠ ξ in cocompact G, Like A q.width S δ (·.profileAtFrequency ξ) (x.val ξ <| K ·))
    (thin : ∀ S, ∀ δ > 0, ∃ᶠ ε : ℝ in 𝓝[>] 0, ∃ Z : PhaseProfile G → E.Sub Unit, (∀ χ ∈ S, cost (Z χ) ≤ δ) ∧
      ∀ᶠ ξ in cocompact G, Like A ε S δ (ε • ·.profileAtFrequency ξ) (x.val ξ <| Z ·) ∧ ∀ χ ∈ S, cost (e (x.val ξ (Z χ))) ≤ δ)
    {T} (t : Whole C q.width T) (nT : Neutral (T.K q.ψ)) (s₀ : 0 ≤ s)
    (model : ∀ B, ∀ r > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ R : Set Site, R.Countable → T.sites ⊆ R → ∃ U, Whole C ε U ∧ Disjoint R U.sites ∧ ∀ χ ≤ ε • (B : Profile G),
      cost (U.K χ) ≤ r ∧ (χ.mass ≤ ε → cost (T.K q.ψ ⊓ T.D U χ) ≤ 2 * s * rk (T.K q.ψ) * (χ.mass / ε) + 4 * r))
    {c} {good : G → Auto E' → Prop} (lang : ∀ b, Crossed x' C' c (q.shear b) (good b)) {K : Set G} (cK : IsCompact K) {R : Set Site} (cR : R.Countable)
    (p : 0 < δ) (p' : 0 < δ') : ∃ (b : G) (Θ : Auto E) (τ : Auto L),
      (∃ a n : Auto E', good b a ∧ cost n.1.graph ≤ δ' ∧ dist (n • a.1.graph) (ρ Θ.1.graph) ≤ δ') ∧
      ∃ (I : Type) (_ : Fintype I) (θ : I → Circle) (Q : Partition L I), Q.In Neutral ∧ Q.In (On Rᶜ) ∧ ∑ i, rk (Q i) * (θ i : ℂ) = 0 ∧
        ∑ i, rk (Q i) * (θ i : ℂ) ^ 2 = 0 ∧ ∀ᶠ ξ in cocompact G ⊔ 𝓟 K, ‖hat q.κ ξ‖ ≤ δ * q.β.mass → ‖hat q.ν ξ‖ ≤ δ * q.β.mass →
          ∀ a, Presents (constants L) δ (Q.mix fun i => q.cross (T.K <| ·.profileAtFrequency ξ) (θ i)) a →
            ∃ n : Auto L, cost n.1.graph ≤ 3000 * (s + δ) ∧ dist (n • a.1.graph) (τ • e (x.val (ξ * b⁻¹) Θ.1.graph)) ≤ 3000 * δ := by
  have w := q.width_pos; have := q.β_pos
  obtain ⟨γ, γ₀, γ₁⟩ := exists_between (show 0 < min (δ / 1200) (δ' / 1200) by positivity)
  rw [lt_min_iff] at γ₁
  obtain ⟨-, T₀, t₀, -⟩ := (thick ∅ 1 one_pos).choose_spec.exists
  have c₀ := (T₀.countable.union T.countable).union cR
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c₀
  obtain ⟨T₁, t₁, sT, kT⟩ := t₀.exists_sites pl.full (c₀.union (Set.countable_range u)) fun ψ => On.inl (On.inl (On.inl (T₀.on_K ψ)))
  obtain ⟨P, B, r, rfl, bd, ⟨⟨Z, cZ, lZ⟩, md, deg, ε₁⟩, k₁, k₂, mo₁, mo₂⟩ := exists_shearData (η := γ * (q.β.mass / q.width) / 6000) hV rich t₁ (by positivity)
    fun S B r z => (thin S r z).and_eventually ((model B r z).and (((S.eventually_all.2 fun χ _ =>
      ((show Continuous fun ε => c χ * ε * q.width by fun_prop).tendsto' 0 0 (by simp)).eventually_le_const (half_pos z)).and
        (eventually_le_nhds one_pos)).filter_mono nhdsWithin_le_nhds))
  have rP : rk (P.T.K q.ψ) = q.β.mass / q.width := by rw [P.T.rk_K, t₁.unit, t₁.width, inv_mul_eq_div]; simp [Quad.width]
  have z : 0 < q.β.mass / q.width := by positivity
  obtain ⟨Z, hZ, lZ⟩ : ∃ Z : PhaseProfile G → E.Sub Unit, (∀ χ ∈ P.D.S₂, On P.sitesᶜ (Z χ) ∧ cost (Z χ) ≤ r) ∧
      ∀ᶠ ξ in cocompact G, Like A P.D.ε P.D.S₂ P.D.δ₂ (P.D.ε • ·.profileAtFrequency ξ) (x.val ξ <| Z ·) ∧ ∀ χ ∈ P.D.S₂, cost (e (x.val ξ (Z χ))) ≤ r := by
    obtain ⟨O, cO, o⟩ := exists_sites_finset P.D.S₂ Z
    obtain ⟨g, d⟩ := Site.exists_disjoint cO P.countable
    exact ⟨(perm g <| Z ·), fun χ m => ⟨On.compl (On.image (o χ m) g) d, by simpa using cZ χ m⟩,
      lZ.mono fun ξ ⟨⟨U, u, l⟩, h⟩ => ⟨Like.mono ⟨_, u.move g, by simpa using l⟩ le_rfl bd.le, by simpa using h⟩⟩
  obtain ⟨Y, S, ρ', ρ₀, oY, gl, gl'⟩ := P.exists_functions hV pl x ov nj ab ab' thick (fun χ m => (hZ χ m).1) (lZ.mono fun _ => And.left)
  have sub : T.sites ⊆ P.T.sites := sT ▸ fun s m => .inl (.inl (.inr m))
  obtain ⟨U, wU, dU, cU⟩ := md _ P.countable (sub.trans Set.subset_union_left)
  obtain ⟨𝒢, m𝒢, far⟩ := ShearData.PolynomialFramePair.exists_values (δ := δ) (j := j) ⟨t, nT, sub, ⟨_, _, sT.symm, Set.infinite_range_of_injective inj,
    Set.disjoint_right.2 (Set.forall_mem_range.2 new), fun ψ => ⟨On.inl (On.inr (T.on_K ψ)), kT ▸ On.inl (On.inl (T₀.on_K ψ))⟩⟩, wU, dU, fun χ l => (cU χ l).1,
    fun χ l => (cU χ l).2, s₀⟩ bd ab (x.push e) (fun ξ => ⟨by simp [(ov ξ).1]⟩) (k₁.map e ne) ρ₀ oY (fun χ m => (hZ χ m).1)
    (lZ.mono fun _ h => ⟨h.1.map ab, h.2⟩) gl (by rw [rP]; nlinarith only [z, γ₁.1, p])
  have cross := P.eventually_crossed (x := x') (j := ρ.comp j) (e := e') (Z := (ρ <| Z ·)) (Y := (ρ <| Y · ·)) (fun ξ => ⟨by simp [vρ, (ov ξ).1]⟩) hV pl ab'.toPlain
    ab'.whole nρ (fun χ m => ⟨ρ.on (hZ χ m).1, (cρ _).trans (hZ χ m).2, deg χ m⟩) ε₁ bd.pos (bd.price.trans P.D.δ₁_le)
    (by simpa only [vρ] using lZ.mono fun _ h => h.1.map ab') (fun a i => ρ.on (oY a i)) (by simpa only [vρ] using gl')
  obtain ⟨K', cK', out⟩ := mem_cocompact.1 m𝒢
  obtain ⟨b, cross, mb, clear⟩ := (cross.and (Eventually.and m𝒢 (cK'.inv.mul cK).compl_mem_cocompact)).exists
  obtain ⟨rank, far⟩ := far b mb
  obtain ⟨a, n, X, ga, pr, cn, dn⟩ := cross _ (lang b)
  rw [← P.map_ratio] at dn
  obtain ⟨O, cO, o⟩ := exists_sites (P.ratio j Y b)
  obtain ⟨d, dj⟩ := exists_cancel (E' := ⊥) (bot_lt_iff_ne_bot.2 fun e => by simp [← rP, e] at z) P.T.countable (Class.bot _) (P.T.on_K q.ψ) cO
  have := mul_pos γ₀ z
  obtain ⟨m, cm, dm⟩ := (pr.mono (δ' := γ) (by nlinarith only [rP ▸ rk_le_one (P.T.K q.ψ), γ₀])).exists_conj (s := γ) (V' := ⊤) (n := n) (mapCancel d (ρ.comp j))
    (mapCancel_in _ _ nρ) (ρ.on (On.compl o (by simpa using dj))) (by simp) (by rw [P.map_ratio]; exact cross_le)
    (by rw [Emb.rk_eq, rP]; linarith only [dn, this]) (by simp only [Emb.rk_eq]; linear_combination rank + this * (982 / 6000) - γ * rP)
    (by grw [cost_sizeBound_part_le, cost_sizeBound_top, Emb.rk_eq, rP]; linarith only [cn, this])
  rw [show (mapCancel d (ρ.comp j)).down (ρ (P.ratio j Y b)) = ρ ((mapCancel d j).down (P.ratio j Y b)) by
    rw [down_eq_preimage d (ρ.comp j), down_eq_preimage, Hom.map_relPreimage, ρ.map_left]; rfl] at dm
  obtain ⟨Θ, near⟩ := exists_auto_near ρ (Auto.smul_graph m a ▸ dm)
  obtain ⟨τ, far⟩ := far O d cO o dj.symm
  refine ⟨b, Θ, τ, ⟨a, m, ga, by linarith only [cm, γ₁.2, p'], (le_trans (dist_triangle ..) (add_le_add dm ((ρ.dist_eq ..).trans_le near))).trans
    (by linarith only [γ₁.2])⟩, _, inferInstance, P.phase, (P.dials.map e).Q, .prod (k₁.map e ne).1 (k₂.map e ne).1,
    (P.dials.map e).on_Q.subset (P.apart.mono_left (sT ▸ fun s m => .inl (.inr m))).subset_compl_left, ?_, ?_, ?_⟩
  · simp [Dials.rk_Q, ShearData.phase, ← Finset.mul_sum, Fintype.sum_prod_type, mo₁]
  · simp [Dials.rk_Q, ShearData.phase, ← Finset.mul_sum, Fintype.sum_prod_type, mul_pow, mo₂]
  refine Eventually.mono (p := (· * b⁻¹ ∈ 𝒢)) ⟨(Homeomorph.mulRight b⁻¹).map_cocompact.le m𝒢, fun ξ m => out fun h =>
    clear ⟨_, Set.inv_mem_inv.2 h, ξ, m, by simp⟩⟩ fun ξ m h₁ h₂ a pr => ?_
  have far := far _ m; rw [inv_mul_cancel_right] at far
  obtain ⟨n, cn, dn⟩ := far (fun χ m i => by
    rw [rP, mul_assoc, div_mul_cancel₀ _ w.ne']
    obtain rfl | rfl : χ = q.zeros ∨ χ = q.cell := by simpa [Quad.pair] using m
    exacts [(abs_mass_ripple ..).trans h₁, (abs_mass_ripple ..).trans h₂]) a pr
  have k := (((x.push e).val (ξ * b⁻¹)).dist_le ..).trans near; rw [← dist_smul τ] at k
  exact ⟨n, by linarith only [cn, s₀, p], (le_trans (dist_triangle ..) (add_le_add dn k)).trans (by linarith only [γ₁.1, p])⟩

end Grand.Twisted
