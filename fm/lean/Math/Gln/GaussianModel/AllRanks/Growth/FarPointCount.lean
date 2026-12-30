import Gln.GaussianModel.AllRanks.Growth.LocalRelations

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Finset Real _root_.Grand.Count
open GaussianFoundations.Integers (constants)

section World

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {Y : FarRule L n Unit} {A : (Sht W n).Sub Unit}

theorem corank_pos (h : A ≠ ⊤) : 0 < 1 - rk A := by simpa using rk_strictMono h.lt_top

theorem Rule.Gives.eventually_counter (h : Y.Gives A) (ne : A ≠ ⊤) : ∀ᶠ M : ℝ in atTop, ∀ m ≥ 1, ∀ s, (2 * s + 41) * m ≤ (1 - rk A) * M →
    ∃ 𝒞 : Counter Y ((1 - rk A) * (1 + m⁻¹)), 𝒞.IsFar W ∧ 𝒞.δ = M⁻¹ ∧ 𝒞.width = M ^ 6 ∧ 𝒞.slack = s := by
  filter_upwards [Y.eventually_approx, eventually_gt_atTop 0] with M ⟨E⟩ M0 m m1 s le
  obtain ⟨x⟩ : Nonempty (GenericPoint W n) := inferInstance
  have := corank_pos ne
  refine ⟨⟨_, _, s, E, fun b => genericCount W ⟨E.toLayout, E.coeffs b⟩, by positivity, by positivity, by positivity,
    by nlinarith [rk_nonneg A, inv_le_one_of_one_le₀ m1], ?_⟩, fun _ => rfl, rfl, rfl, rfl⟩
  have near := (abs_le.1 (E.abs_rk_sub_le x.const x.model)).2
  rw [← h x.isGeneric, Emb.rk_eq, Formula.rank, x.isGeneric, x.isGeneric] at near
  rw [← div_le_div_iff₀ M0 (by positivity)] at le
  simp only [Approx.coeffs, ite_true, Bool.false_eq_true, ite_false]; linear_combination near + le

theorem eventually_unit_le {ρ : ℝ} (p : 0 < ρ) : ∀ᶠ m : ℝ in atTop, ∀ (I : Type) [Fintype I], Fintype.card I ≤ m → unit I (ρ * (1 + m⁻¹)) ≤ m ^ 2 * ρ ^ Fintype.card I := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (exp 1 / ρ)] with m m0 big I _ le
  have : (1 + m⁻¹) ^ Fintype.card I ≤ m * ρ := by grw [add_comm, add_one_le_exp, ← exp_nat_mul, le, mul_inv_cancel₀ m0.ne', (div_le_iff₀ p).1 big]
  grw [unit, mul_pow, this, le, ← le_add_of_nonneg_right (inv_nonneg.2 m0.le)]; exact le_of_eq (by field_simp)

variable (Y A) in
def IsCounted (c d : ℕ) : Prop := ∀ᶠ m : ℝ in atTop, ∀ {I : Type} [Fintype I] [Nonempty I] (F : Factors I Y.sites) (ξ : I → ℝ) (D : ℝ), Fintype.card I ≤ m → log D ≤ m →
  (∀ i, exp (ξ i) ∈ Set.Icc 1 D) → F.Counts W ξ (m ^ c * D ^ d * (1 - rk A) ^ Fintype.card I) ((1 - rk A) ^ Fintype.card I / m)

theorem exists_separated {P : ℝ → Prop} (h : ∃ᶠ ζ in atTop, P ζ) : ∃ ζ : ℕ → ℝ, (Pairwise fun b c => 1 ≤ |ζ b - ζ c|) ∧ ∀ b, P (ζ b) := by
  obtain ⟨ζ, p, far⟩ := exists_seq_of_forall_finset_exists P (· + 1 ≤ ·) fun s _ => (h.and_eventually (s.eventually_all.2 fun _ _ => eventually_ge_atTop _)).exists
  exact ⟨ζ, fun b c ne => ne.lt_or_gt.elim (fun l => le_abs.2 (.inr (by linarith [far _ _ l]))) fun l => le_abs.2 (.inl (by linarith [far _ _ l])), p⟩

theorem separated_sub (x : ℝ) : Pairwise fun b c : ℕ => 1 ≤ |x - b - (x - c)| := fun b c ne => by
  simp only [sub_sub_sub_cancel_left]; exact mod_cast Int.one_le_abs (z := c - b) (by omega)

end World

variable {L : Lin} [World L] [Arith L] {n c d : ℕ} [HasField n] [NeZero n] (H : FarHeight (matrices L) n) [IsSmall H] {Y : FarRule L n Unit} {A : (Sht (matrices L) n).Sub Unit}
  {σ : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)}

structure SwapsLegs (σ : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)) : Prop where
  const (C : (Const L).Sub Unit) : σ (Sht.const _ n C) = Sht.const _ n C
  flow (ξ) (X : (Sht (matrices L) n).Sub Unit) : σ (Sht.flow _ n ξ X) = Sht.flow _ n ξ (σ X)
  leg {Z : L.Sub Unit} : legField L n Z → σ (Sht.leg₁ L n Z) = Sht.leg₂ L n Z

omit [NeZero n] in
theorem frobOn_zero (Z : (legField L n).lin.Sub Unit) : frobOn L n 0 Z = (legField L n).incl Z := (closedFlow L).zero (legField_le_closure L n ((legField L n).incl_mem Z))

omit [NeZero n] in
theorem exists_frobOn (Z : (legField L n).lin.Sub Unit) (s : ℝ) : ∃ C, rk C = rk Z ∧ ∀ ξ, frobOn L n ξ C = frobOn L n (ξ + s) Z := by
  obtain ⟨C, e⟩ := exists_incl (legField_frob ((legField L n).incl_mem Z) s)
  have h (ξ) : frobOn L n ξ C = frobOn L n (ξ + s) Z := (congrArg (frob L ξ ·) e).trans ((closedFlow L).add _ _ (legField_le_closure L n ((legField L n).incl_mem Z))).symm
  exact ⟨C, by simpa using congr(rk $(h 0)), h⟩

theorem IsCounted.relations (h : IsCounted Y A c d) (gives : Y.Gives A) (ne : A ≠ ⊤) : ∀ᶠ m : ℝ in atTop,
    ∀ {I : Type} [Fintype I] [Nonempty I] (F : Factors I Y.sites) (ξ : I → ℝ) (D M R : ℝ), Fintype.card I ≤ m → log D ≤ m → (∀ i, exp (ξ i) ∈ Set.Icc 1 D) →
    m ^ 5 * (m ^ c * D ^ d) = M → (1 - rk A) ^ Fintype.card I = R → ∃ᶠ ζ in atTop, ∀ t ≥ 0, ∃ Z, (∀ M' ≥ M, Thick H Z (M * R / M') (M' ^ 8)⁻¹) ∧ 1 - rk Z ≤ M * R ∧
      exc (red (window H (M ^ 8)⁻¹ ζ) (H.diag ((legField L n).incl Z))) (red _ (F.join fun i => H.emb (Sht.flow _ n (t + ξ i) A))) ≤ 4 * (R / m) := by
  obtain ⟨_, K, -, K1, box⟩ := exists_boxed Y.labels
  obtain ⟨K', K0, thick⟩ := Y.exists_thick H
  have ρ0 := corank_pos ne
  filter_upwards [h, eventually_forall_ge_atTop.2 ((gives.eventually_counter ne).and Y.eventually_approx), eventually_unit_le ρ0, eventually_ge_atTop 7, eventually_ge_atTop K',
    eventually_ge_atTop (4 * K * fdeg n), eventually_ge_atTop (2 * (n + 3) * (7 + 9 * n + 35) : ℝ), eventually_ge_atTop ((2 * (7 + 9 * n) + 41) / (1 - rk A))]
    with m h large unit seven b1 b2 b3 b4 I _ _ F ξ D M R card logD range eM eR
  have R0 : 0 < R := eR ▸ by positivity
  have m1 : 1 ≤ m := by linarith
  have ν1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := c) m1) (one_le_pow₀ (n := d) ((range (Classical.arbitrary I)).1.trans (range _).2))
  replace h := h F ξ D card logD range
  replace unit := unit I card
  rw [eR] at h unit
  generalize m ^ c * D ^ d = ν at *
  have big : m * m ≤ M := by grw [← eM, ← ν1, mul_one, ← sq]; exact pow_le_pow_right₀ m1 (by norm_num)
  have le : m ≤ M := (le_mul_of_one_le_left (by positivity) m1).trans big
  have M1 := m1.trans le
  obtain ⟨𝒞, far, eδ, ew, es⟩ := (large M le).1 m m1 (7 + 9 * n) (by grw [(div_le_iff₀' ρ0).1 b4, mul_assoc, big])
  obtain ⟨Λ, few, often⟩ := h.exists_relations H (θ := (M ^ 8)⁻¹) gives far (fun i => one_le_exp_iff.1 (range i).1) (by positivity) es.ge (by
      rw [Counter.step, eδ, es, ← eM]
      calc _ ≤ (ν * R + ν * R) * ((n + 3) * ((7 + 9 * n + 35) * (m ^ 5 * ν)⁻¹ * (m ^ 2 * R))) := by
            have := unit_pos I 𝒞.ρ_pos
            gcongr; exact (div_le_self R0.le m1).trans (le_mul_of_one_le_left R0.le ν1)
        _ ≤ _ := by field_simp; linarith only [b3]) (one_pos.trans_le K1) (fun x m => (box x m).width) (by positivity)
    (inv_anti₀ two_pos (by linarith [le_self_pow₀ M1 (by norm_num : 8 ≠ 0)])) (by rw [Counter.depth, eδ, ew]; field_simp; linarith)
  refine often.mono fun ζ ⟨X, g, α, old, co, sh⟩ t t0 => ?_
  have e : (legField L n).incl (univ.inf fun b => F.join fun i => Y.special (g b) (α b) (t + ξ i)) = frobOn L n t (univ.inf fun b => F.join fun i => Y.special (g b) (α b) (ξ i)) := by
    simp only [← frobOn_zero, Hom.map_finsetInf, Factors.frobOn_special, zero_add]
  refine ⟨_, fun M' l => ?_, by rw [← (legField L n).incl.rk_eq, e, Emb.rk_eq, ← eM, mul_assoc]; exact co.trans (by gcongr; linarith [le_self_pow₀ m1 (by norm_num : 5 ≠ 0)]),
    by rw [e]; exact sh t t0⟩
  obtain ⟨E⟩ := (large M' (le.trans l)).2
  have := M1.trans l
  refine (Thick.finsetInf (ε := 7 * M'⁻¹ * Growth.unit I ((1 - rk A) * (1 + m⁻¹))) fun b θ mem x s s0 => ?_).mono ?_ le_rfl
  · have on (i) : On Y.sites (Y.special (g b) (α b) (t + ξ i)) := (legField L n).incl.on_iff.1 (Y.incl_special .. ▸ Y.on_val _ _)
    simp only [F.map_join]
    refine F.distAt_le (posDiv_window H mem.1 x) (fun i => SitedFieldEmbedding.on _ (on i)) (fun i => SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ (on i))) (fun i => ?_) 𝒞.ρ_pos fun i => ?_
    · rw [Emb.rk_eq, ← (legField L n).incl.rk_eq, Y.incl_special]
      exact le_trans (by rw [eδ]; gcongr; norm_num) (((old b).2 _).corank' (by linarith [n.cast_nonneg (α := ℝ)]))
    · exact (distAt_eq (posDiv_window H mem.1 x) ..).trans_le (thick E (by positivity) (old b).1 (add_nonneg t0 (one_le_exp_iff.1 (range i).1))
        (by field_simp; linarith) (Y.incl_special ..) θ mem x s s0)
  · grw [unit, card_fin, (le_div_iff₀ (by positivity)).2 few, ← eM]; field_simp; nlinarith only [seven]

namespace SwapsLegs

variable (swap : SwapsLegs σ) {H}
include swap

omit [IsSmall H]

theorem excess_le_add_excess_diag {Z : (legField L n).lin.Sub Unit} {ε θ t} (h : Thick H Z ε θ) (p : 0 < θ) (z : 0 ≤ t) (ζ B) :
    exc (red (window H θ ζ) (H.diag (frobOn L n (ζ + t) Z))) (red _ (H.emb (σ (Sht.flow _ n t B)))) ≤ ε + exc (H.diag ((legField L n).incl Z)) (H.emb B) := by
  grw [excess_triangle₄ _ (red _ (upper H t Z)), excess_le_dist₂, dist_comm, h θ ⟨p, le_rfl⟩ ζ t z, Spec.excess_spec_le]
  rw [show upper H t Z = H.emb (Sht.flow _ n t (Sht.leg₂ L n ((legField L n).incl Z))) from rfl, ← swap.leg ((legField L n).incl_mem Z), swap.flow,
    ← H.emb_leg₁ ((legField L n).incl_mem Z)]
  simp only [Emb.excess_hom_eq, le_rfl]

theorem hasRelations {Z : (legField L n).lin.Sub Unit} {B : (Sht (matrices L) n).Sub Unit} {ν ε} (ν0 : 0 < ν) (ε0 : 0 < ε) (pos : 0 < 1 - rk B) (co : 1 - rk Z ≤ ν * (1 - rk B))
    (sh : ∀ ξ, exc (H.diag (frobOn L n ξ Z)) (H.emb (σ B)) ≤ ε * (1 - rk B)) : HasRelations (Sht.consts _ n) (sys ⊤ B) (2 * ν) (2 * ε) := by
  obtain ⟨C, neutral, a, b⟩ := exists_neutral H.diag (mul_pos ν0 pos) (mul_pos ε0 pos) fun δ p => by
    obtain ⟨s, size⟩ := exists_hasSize ((legField L n).incl Z) (half_pos p)
    obtain ⟨ξ, small⟩ := ((tendsto_exp_atBot.mul_const s).eventually_lt_const ((zero_mul s).trans_lt (half_pos p))).exists
    refine ⟨frobOn L n ξ Z, ?_, by rwa [Emb.rk_eq], sh ξ⟩
    have := tiltHt_frob (legField_le_closure L n ((legField L n).incl_mem Z)) (inv_nonneg.2 (exp_nonneg ξ)) ξ
    rw [mul_inv_cancel₀ (exp_ne_zero ξ)] at this
    exact this.trans_lt (by grw [size.tiltHt_le (by positivity), mul_add, mul_inv_cancel_left₀ (exp_ne_zero ξ)]; linarith)
  obtain ⟨C, rfl⟩ := exists_incl (G := constants L) neutral
  refine hasRelations_top.2 ⟨Sht.const _ n C, ⟨C, trivial, rfl⟩, by simpa only [Emb.rk_eq, mul_assoc] using a, ?_⟩
  rwa [← σ.excess_hom_eq, ← H.emb.excess_hom_eq, swap.const, H.emb_const, mul_assoc]

end SwapsLegs

omit [NeZero n] [IsSmall H] in
theorem ht_flow_le (b : Bdl (H.emb A)) (ξ) : Bdl (H.emb (Sht.flow _ n ξ A)) ∧ ht (H.emb (Sht.flow _ n ξ A)) ≤ exp ξ * ht (H.emb A) :=
  hasSize_zero.1 ((H.hasSize_flow A ξ).2 (.of_height_le₂ b le_rfl))

omit [NeZero n] in
theorem Rule.Gives.on (h : Y.Gives A) : On Y.sites A :=
  let ⟨x⟩ : Nonempty (GenericPoint (matrices L) n) := inferInstance; x.isGeneric.emb.on_iff.1 (h x.isGeneric ▸ Y.on_val _ _)

namespace IsCounted

variable (h : IsCounted Y A c d) (gives : Y.Gives A) (ne : A ≠ ⊤) {q ε : ℝ}
include h gives ne

theorem dim_over_leg (b : Bdl (H.emb A)) (q1 : 1 < q) (pos : 0 < ε) : ∃ᶠ a : ℕ in atTop, ∀ B, sys ⊤ B = (Sht.scaling _ n).run (sys ⊤ A) q a →
    ∃ C : (thick H).lin.Sub Unit, 1 - rk C ≤ exp (((d + 1) * log q + ε) * a) * (1 - rk B) ∧
      ∀ _ : Unit, exc (H.diag ((legField L n).incl ((thick H).incl C))) (H.emb B) ≤ ε * (1 - rk B) := by
  have ⟨q0, lq⟩ := And.intro (one_pos.trans q1) (log_pos q1)
  refine remove_leg (e := fun _ : Unit => H.diag.comp ((legField L n).incl.comp (thick H).incl)) (H := ht (H.emb A)) (fun _ _ => H.neutral_diag _) _ H.emb ne q1 d.cast_nonneg
    (fun t l => (ht_flow_le H b _).imp_right (·.trans_eq (by rw [exp_log (by linarith)]))) (fun ε pos => Eventually.frequently ?_) pos
  have lim := tendsto_natCast_atTop_atTop.const_mul_atTop (add_pos one_pos lq)
  filter_upwards [lim.eventually (h.relations H gives ne), lim.eventually_ge_atTop 2, lim.eventually_ge_atTop (4 / ε), eventually_ne_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (((isLittleO_pow_exp_pos_mul_atTop (5 + c) pos).const_mul_left ((1 + log q) ^ (5 + c))).eventuallyLE)] with a rel two big a0 poly
  have := NeZero.mk a0
  obtain ⟨F⟩ := Factors.nonempty (Fin a) Y.countable
  have a1 := a.cast_nonneg (α := ℝ)
  obtain ⟨ζ, far, rel⟩ := exists_separated (rel F (fun i => log (q ^ i.1)) (q ^ a) _ _ (by simp; nlinarith) (by simp; linarith)
    (fun i => by rw [exp_log (by positivity)]; exact ⟨one_le_pow₀ q1.le, pow_le_pow_right₀ q1.le i.2.le⟩) rfl rfl)
  rw [← mul_pow, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at poly
  generalize (1 + log q) * a = m at *
  have v := windows H (θ := ((m ^ 5 * (m ^ c * (q ^ a) ^ d)) ^ 8)⁻¹) (by positivity)
    (by grw [← one_le_pow₀ (n := c) (one_le_two.trans two), ← q1, ← two]; norm_num) far
  refine ⟨_, v.pos, _, fun _ => v, fun b t t1 => ?_⟩
  obtain ⟨Z, thick, co, sh⟩ := rel b (log t) (log_nonneg t1)
  obtain ⟨C, -, e⟩ : (Growth.thick H).incl.range Z := (Growth.thick H).range_incl.symm ▸ fun δ p => by
    obtain ⟨M, ⟨l, z⟩, small⟩ := (((eventually_ge_atTop _).and (eventually_gt_atTop 0)).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const p)).exists
    exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by positivity))).mono fun _ => (thick M l).mono small
  have eq : sys ⊤ (F.join fun i => H.emb (Sht.flow _ n (log t + log (q ^ i.1)) A)) = sysMap H.emb ((Sht.scaling _ n).flow t ((Sht.scaling _ n).run (sys ⊤ A) q a)) := by
    simp [F.sys_join fun _ => SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ gives.on), Scaling.run, prod_range, Sht.flow_flow]
  have rank := congr(Sys.rank $eq)
  simp only [rank_sysMap, Scaling.rank_flow, Scaling.rank_run, Sys.rank_sys, Count.excess_top_eq_one_sub_rk] at rank
  replace e : (Growth.thick H).incl C = Z := e
  have := corank_pos ne
  subst e
  refine ⟨_, C, eq, ?_, fun _ => sh.trans ?_⟩ <;> rw [rank]
  · grw [← (Growth.thick H).incl.rk_eq, co, Fintype.card_fin, ← mul_assoc, ← pow_add, poly, add_mul, exp_add, mul_comm (exp _), mul_assoc (d : ℝ), exp_nat_mul,
      mul_comm (log q), exp_nat_mul, exp_log q0]
  · grw [Fintype.card_fin, ← big]; exact le_of_eq (by field_simp)

variable (swap : SwapsLegs σ) (b : Bdl (H.emb A)) (b' : Bdl (H.emb (σ A)))
include swap b b'

theorem dimOver (q1 : 1 < q) : (Sht.scaling _ n).DimOver (Sht.consts _ n) (sys ⊤ A) q (d + 2) := by
  have ρ0 := corank_pos ne
  have rep (a) : ∃ B, sys ⊤ B = (Sht.scaling _ n).run (sys ⊤ A) q a ∧ 0 < 1 - rk B := by
    obtain ⟨F⟩ := Factors.nonempty (Fin a) Y.countable
    have eq : sys ⊤ (F.join fun i => Sht.flow _ n (log (q ^ i.1)) A) = (Sht.scaling _ n).run (sys ⊤ A) q a := by
      simp [F.sys_join fun _ => SitedFieldEmbedding.on _ gives.on, Scaling.run, prod_range]
    exact ⟨_, eq, corank_pos (over_top.1 (eq ▸ Scaling.over_run _ (over_top.2 ne) q a))⟩
  intro ε pos
  refine (remove_leg (e := fun ξ => H.diag.comp (frobOn L n ξ)) (H := ht (H.emb (σ A))) (d := d + 1) (fun _ _ => H.neutral_diag _) (Sht.scaling _ n) (H.emb.comp σ) ne q1
    (by positivity) (fun t l => by simpa [swap.flow, exp_log (one_pos.trans_le l)] using ht_flow_le H b' (log t)) (fun ε pos => ?_) (half_pos pos)).mp ?_
  · refine (h.dim_over_leg H gives ne b q1 (half_pos pos)).mono fun a rel => ?_
    obtain ⟨B, eq, p⟩ := rep a
    obtain ⟨C, co, sh⟩ := rel B eq
    obtain ⟨θ, thick, θ0, half⟩ := (((Growth.thick H).incl_mem C _ (mul_pos (half_pos pos) p)).and (Ioc_mem_nhdsGT (inv_pos.2 two_pos))).exists
    have v (ξ) := windows H θ0 half (separated_sub ξ)
    refine ⟨_, (v 0).pos, _, v, fun k t t1 => ?_⟩
    obtain ⟨Z, r, e⟩ := exists_frobOn ((Growth.thick H).incl C) (log t - k)
    refine ⟨H.emb (σ (Sht.flow _ n (log t) B)), Z, by simp [← eq], ?_, fun ξ => ?_⟩ <;> simp only [Emb.rk_eq]
    · grw [r, Emb.rk_eq, co, half_le_self pos.le]
    · refine le_trans (le_of_eq ?_) ((swap.excess_le_add_excess_diag thick θ0 (log_nonneg t1) (ξ - k) B).trans (by linarith [sh ()]))
      rw [show ξ - k + log t = ξ + (log t - k) by ring, ← e]; rfl
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos pos))).eventually_ge_atTop 2] with a two rel
  obtain ⟨B, eq, p⟩ := rep a
  obtain ⟨Z, co, sh⟩ := rel B eq
  exact eq ▸ (swap.hasRelations (exp_pos _) (half_pos pos) p co sh).mono
    ((mul_le_mul_of_nonneg_right two (exp_nonneg _)).trans_eq ((exp_add ..).symm.trans (congrArg _ (by ring)))) (by linarith)

end IsCounted

end Grand.Growth
