import Gln.GaussianModel.AllRanks.Units.SmoothCells

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Filter Topology Maass Function Jets MeasureTheory 𝔸

variable {n : ℕ} [NeZero n] {k Ω : Lin} [Tensor k] {ε : ℝ}

theorem Jets.exists_auto_below [Tensor Ω] (j : SitedFieldEmbedding k Ω) {u : Auto Ω} (h : ∃ Y, j Y = u.1.graph) : ∃ a : Auto k, j a.1.graph = u.1.graph := by
  obtain ⟨Y, e⟩ := h
  have g := e ▸ Auto.graphIso u
  obtain ⟨a, rfl⟩ := Auto.exists_graph (G := Y)
    ⟨j.eq_iff.1 (by simpa using g.1), j.eq_iff.1 (by simpa using g.2), j.eq_iff.1 (by simpa using g.3), j.eq_iff.1 (by simpa using g.4)⟩
  exact ⟨a, e⟩

theorem hasUnits_of_translates {𝓢 : Set (Sight n k)} (h : ∀ t ⊆ 𝓢, t.Finite → ∀ σ : Test (Fin n) ℝ, HasCompactSupport σ → ∫ x, σ x = 0 → ∀ x ∉ tsupport σ,
    ∀ y ∉ tsupport σ, ∀ ε > 0, ∃ u, ∀ s ∈ t, s.gap u (Test.translate (-x) σ - Test.translate (-y) σ) ≤ ε) : HasUnits 𝓢 := fun φ ε p t sub fin => by
  let U : AddSubmonoid (Test (Fin n) ℝ) := ⟨⟨{φ | ∀ ε > 0, ∃ u, ∀ s ∈ t, s.gap u φ ≤ ε}, fun a b ε p =>
    let ⟨u, a⟩ := a _ (half_pos p); let ⟨u', b⟩ := b _ (half_pos p)
    ⟨u * u', fun s m => (s.gap_mul ..).trans (by linarith [a s m, b s m])⟩⟩, fun ε p => ⟨1, by simp [p.le]⟩⟩
  choose C pos size using fun s : Sight n k => s.ρ.size_of_level φ.val.level_ne_zero
  obtain ⟨δ, q, lt⟩ := (eventually_mem_nhdsWithin.and (fin.eventually_all.2 fun s _ => small (fun δ => δ + C s * (δ + δ)) 0 p)).exists
  obtain ⟨σ, level, c, zero, near⟩ := φ.exists_cutoff dvd_rfl φ.val.level_ne_zero q
  obtain ⟨R, bound⟩ := c.isCompact.bddAbove_image continuous_real.norm.continuousOn
  obtain ⟨A, w, far, one, mean⟩ := Test.exists_far_mean σ.val σ.integral_eq level φ.val.level_ne_zero (R + 1) q
  have mem : σ.val - ∑ x ∈ A, w x • Test.translate x σ.val ∈ U := by
    nth_rw 1 [← one_smul ℝ σ.val, ← one, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine U.sum_mem fun x m => ?_
    have l : tsupport (w x • σ.val) ⊆ tsupport σ.val := tsupport_smul_subset_right (fun _ => w x) σ.val
    have := h t sub fin (w x • σ.val) (c.of_isClosed_subset (isClosed_tsupport _) l) (by simp [integral_const_mul]) 0 (fun m => zero (l m)) (-x)
      fun n => by have := bound ⟨_, l n, rfl⟩; simp only [map_neg, norm_neg] at this; linarith [(far x m).2.1]
    rwa [neg_neg, neg_zero, map_smul (Test.translate x), show Test.translate 0 (w x • σ.val) = w x • σ.val by ext; simp] at this
  refine (mem δ q).imp fun u gap s m => ((disc_triangle ..).trans (add_le_add (gap s m) ?_)).trans ((lt s m).trans (zero_add ε).le)
  rw [disc_comm]
  refine (InvertibleMatrixClass.Size.disc_le (s.ρ.sub .. ▸ size s _ (Test.level_sub_dvd dvd_rfl (Test.level_sub_dvd level
    (Test.level_sum_dvd fun x m => (Test.level_smul_dvd ..).trans (Test.level_translate_dvd level (far x m).2.2)))))).trans ?_
  have := pos s
  grw [← sub_add, map_add_le_add, near, mean, add_zero]

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Curve Ω (FarGroup n) P} {v : C.Var}
  {φ : Base.Flow v} {𝓗 : Set (Lens φ)} {l : Filter (Frame Ω (FarGroup n) P)} [l.NeBot] {σ : Test (Fin n) ℝ}
  (f : φ.Pointed) (free : Injective fun g : FarGroup n => g • v.base) (fresh : l ≤ Base.fresh v) (base : ∀ h ∈ 𝓗, ∃ c, h.IsBase c l id)
include f free fresh base

theorem Lens.exists_unit (fin : 𝓗.Finite) (c : HasCompactSupport σ) (z : ∫ x, σ x = 0) {x y} (ox : x ∉ tsupport σ) (oy : y ∉ tsupport σ) (p : 0 < ε) :
    ∃ u : Auto Ω, v.const u.1.graph ∧ ∀ h ∈ 𝓗, disc ((matrixClass u).map h.rationalConstantsEmbedding) (h.ρ (Test.translate (-x) σ - Test.translate (-y) σ)) ≤ 4 * ε := by
  have cell {x} (o : x ∉ tsupport σ) : ∃ β, Jets.Apart β σ ∧ ∀ h ∈ 𝓗, ∀ X,
      Mixes 1 β (fun g => h.ρ ((1 : ℝ) • Test.translate (-shift.symm g) σ)) X ε → disc X (h.ρ (Test.translate (-x) σ)) ≤ ε + ε := by
    obtain ⟨β, t, one, sub⟩ := exists_narrow (inter_mem ((isClosed_tsupport fun g => σ (shift.symm g)).compl_mem_nhds (x := shift x) o)
      (fin.eventually_all.2 fun h _ => (h.ρ.tendsto_disc σ (shift x)).eventually_le_const p))
    refine ⟨β, ⟨t, one, Set.disjoint_left.2 fun _ m => (sub m).1⟩, fun h m X mix => ?_⟩
    refine (mix _ (fun _ => ε) continuous_const fun u l => by simpa only [one_smul] using! (sub (subset_tsupport _ l.ne')).2 h m).trans ?_
    rw [integral_mul_const, ← Divisor.mass_eq_integral, one, one_mul]
  obtain ⟨β, a, mix⟩ := cell ox; obtain ⟨β', a', mix'⟩ := cell oy
  choose! C base using base
  choose s Θ using fun h : Lens φ => h.thetas.theta c z
  obtain ⟨w, (pos : 0 < w), main⟩ := (eventually_mem_nhdsWithin.and (fin.eventually_all.2 fun h _ =>
    h.cross f h.takes (h.thetas.isCell a 1) (h.thetas.isCell a' 1) (h.thetas.plenty h.free) (Θ h 1 one_pos).choose_spec (C h) one_pos p)).exists
  obtain ⟨θ, (q : 0 < θ), main⟩ := (eventually_mem_nhdsWithin.and (fin.eventually_all.2 main)).exists
  let τ : FarGroup n → ℝ := w⁻¹ • fun g => 1 * σ (shift.symm g)
  have auto {β} (a : Jets.Apart β σ) := eventually_auto_near (v := v) (β := β) (σ := τ) free
    (fun u l => by simp [τ, image_eq_zero_of_notMem_tsupport (a.disjoint.notMem_of_mem_left (subset_tsupport _ l.ne'))]) q
  obtain ⟨δ, ⟨r, le⟩, auto, auto'⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT q)).and ((auto a).and (auto a'))).exists
  obtain ⟨ψ, ψ', e⟩ : ∃ ψ ψ' : Profile (FarGroup n), ⇑ψ - ⇑ψ' = τ := by
    have k (t : ℝ) : ∃ ψ : Profile (FarGroup n), ∀ g, ψ g = max (t * σ (shift.symm g)) 0 :=
      ⟨.ofFun _ (fun _ => le_max_right ..) (by fun_prop) ((c.comp_homeomorph shift.symm).comp_left (g := fun x => max (t * x) 0) (by simp)), fun _ => rfl⟩
    exact ⟨(k w⁻¹).choose, (k (-w⁻¹)).choose, funext fun g => by rw [Pi.sub_apply, (k _).choose_spec, (k _).choose_spec]; simp [τ]⟩
  obtain ⟨F, field, div⟩ := exists_hasDiv (ψ := ψ) (ψ' := ψ') v.rational_base (by
    rw [← sub_eq_zero, Divisor.mass_eq_integral, Divisor.mass_eq_integral, ← integral_sub' ψ.integrable ψ'.integrable, e, ← integral_shift]
    simp [τ, integral_const_mul, z]) r
  rw [e] at div
  obtain ⟨T, ⟨mem, width, top⟩, off, main⟩ := (Eventually.and (fresh Base.fresh_frame) <| Eventually.and (fresh (Base.fresh_off F.1.graph)) <|
    fin.eventually_all.2 fun h m => ((base h m).tendsto (Eventually.mono (fresh Base.fresh_frame) fun _ h => h.1)).eventually (main h m)).exists
  obtain ⟨m, cm, dm⟩ := auto F T div ⟨mem, by simp [width, a.mass], top⟩ ⟨field, off⟩
  obtain ⟨m', cm', dm'⟩ := auto' F T div ⟨mem, by simp [width, a'.mass], top⟩ ⟨field, off⟩
  have cR := Auto.mul_mem cm (Auto.inv_mem cm')
  have graph := Auto.graph_map (φ.emb w).toPHom (v.const_le cR)
  have cu := graph ▸ φ.const pos cR
  refine ⟨_, cu, fun h i => ?_⟩
  obtain ⟨b, b', eq, k, k'⟩ := main h i F m m' ⟨field, off⟩ (div.mono le le) cm cm' dm dm'
  rw [InvertibleMatrixClass.map_eq h.rationalConstantsEmbedding (b := .map (h.flowed w).toPHom (m * m'⁻¹)) cu (by rw [graph, Auto.graph_map _ cR, h.flowed_apply pos]; rfl), ← InvertibleMatrixClass.map_matrixClass _ cR, eq,
    h.ρ.sub, div_eq_mul_inv]
  grw [disc_comp, matrixClass_inv, disc_inv, mix h i _ k, mix' h i _ k']; linarith

theorem Lens.hasUnits (j : SitedFieldEmbedding k Ω) (c) (onto : ∀ X : Ω.Sub (Unit ⊕ Unit), v.const X → ∃ Y, j Y = X) : HasUnits ((·.sight j c) '' 𝓗) := by
  refine hasUnits_of_translates fun t sub fin σ s z x ox y oy ε p => ?_
  obtain ⟨t, sub', fin', rfl⟩ := Set.exists_subset_image_finite_and.1 ⟨t, sub, fin, rfl⟩
  obtain ⟨u, const, h⟩ := Lens.exists_unit f free fresh (fun h m => base h (sub' m)) fin' s z ox oy (show 0 < ε / 4 by positivity)
  obtain ⟨a, e⟩ := Jets.exists_auto_below j (onto _ const)
  refine ⟨matrixClass a, Set.forall_mem_image.2 fun s m => ?_⟩
  rw [Sight.gap, InvertibleMatrixClass.emb_eq _ (b := .map s.rationalConstantsEmbedding.toPHom u) (by rw [Auto.graph_map _ const, ← e]; rfl), ← InvertibleMatrixClass.map_matrixClass _ const]
  exact (h s m).trans (by linarith)

end Grand
