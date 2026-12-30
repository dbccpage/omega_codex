import Gln.GaussianModel.AllRanks.Units.JetHeights
import Gln.GaussianModel.MaassForms.Curve.Divisor.DisjointCells

noncomputable section

namespace Grand.Jets
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass MeasureTheory

variable {Ω L : Lin} [World L] {ι α : Type} [Finite ι] [Fintype α] {S : Set Site} {Λ η ε : ℝ} {G : HaarGroup}

theorem tilt_mul_le_disc (p : 0 ≤ Λ) (X Y Z : InvertibleMatrixClass L) : (X * Z).tilt Λ ≤ (Y * Z).tilt Λ + (1 + Λ) * disc X Y := by
  obtain ⟨s, δ, h, e⟩ := (Y / Z⁻¹).exists_tilt p
  have := ((size_of_disc (le_refl (disc X Y))).trans h).tilt_le p
  rw [div_inv_eq_mul] at this e; linarith

def table (K : α → L.Sub Unit) (Z : α → L.Sub ι) : L.Sub ι := Finset.univ.inf fun k => Z k ⊔ (K k).pow ι

section
variable {K : α → L.Sub Unit} {Z : α → L.Sub ι}

theorem rk_table_le (i : ∀ k, Indep (Z k) (K k)) : rk (table K Z) ≤ Nat.card ι * rk (Finset.univ.inf K) + ∑ k, rk (Z k) * corank₂ (K k) := by
  rw [← rk_pow, pow_finsetInf]
  refine (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((exc_finsetInf_le_sum₂ ..).trans (Finset.sum_le_sum fun k _ => ?_)))
  rw [Roch.excess_sup_of_le₂ le_rfl, exc_pow_eq_rk_mul_one_sub (i k)]; simp [corank₂]

theorem tiltHt_table_le (p : 0 ≤ Λ) (i : ∀ k, Indep (Z k) (K k)) :
    tiltHt Λ (table K Z) ≤ ∑ k, (2 * corank₂ (Z k) * tiltHt Λ (K k) + corank₂ (K k) * tiltHt Λ (Z k)) := by
  unfold table
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact (tiltHt_neutral p (Class.top _)).le
  | cons k s n h =>
    rw [Finset.inf_cons, Finset.sum_cons]
    refine (tiltHt_inf_le p ..).trans (add_le_add (le_trans (le_of_eq (congrArg _ ?_))
      ((Theta.tiltHt_le_of_size p (·.reindex (.punitProd ι))).trans (tiltHt_both_le p (i k).symm))) h)
    rw [both, reindex_sup, sup_comm]; congr 1 <;> ext <;> simp

theorem apply_mem_of_indep {f : L.Map Unit Unit} {K : L.Sub Unit} (i : Indep f.graph K) {x} (m : x ∈ K) : f x ∈ K := by
  have e := map_inf_pow i .fst
  rw [f.graph_total, top_inf_eq, pow_unit] at e
  obtain ⟨y, h⟩ := mem_map_fst.1 (e.ge m)
  rw [pow_sum] at h; simp only [rel_inf, Lin.Map.rel_graph, rel_prod, pow_unit] at h
  exact h.1 ▸ h.2.2

theorem graph_mul_eq_image (z a : Auto L) : (z * a).1.graph = (Lin.Map.prod 1 z.1).image a.1.graph := by
  ext x; rw [Lin.Map.mem_image, Lin.Map.mem_graph]; constructor
  · exact fun h => ⟨Sum.elim (x <| .inl ·) (a.1 (x <| .inl ·)), by simp [Lin.Map.mem_graph], by simp_all [funext_iff]⟩
  · rintro ⟨y, h, rfl⟩; simpa using congrArg z.1 (Lin.Map.mem_graph.1 h)

theorem exists_mix [IsRich L] {a : α → Auto L} {R : L.Sub (Unit ⊕ Unit)} (p : 0 ≤ Λ) (c : S.Countable) (oK : ∀ k, On S (K k)) (oa : ∀ k, On Sᶜ (a k).1.graph)
    (one : ∑ k, corank₂ (K k) ≤ 1) (r : rk R = 1) (e : exc R (table K fun k => (a k).1.graph) + rk (Finset.univ.inf K) ≤ η) :
    ∃ b : Auto L, dist b.1.graph R ≤ 4 * η ∧ ∀ Z, (matrixClass b * Z).tilt Λ ≤ ∑ k, corank₂ (K k) * (matrixClass (a k) * Z).tilt Λ + 2 * ∑ k, tiltHt Λ (K k) + 10 * Λ * η := by
  have ker (f : Mat Unit (Unit ⊕ Unit)) (h : ∀ k, (a k).1.graph.comap f = ⊥) : rk (R.comap f) ≤ η := by
    have x := excess_comap_le₄ f R (table K fun k => (a k).1.graph)
    nth_rw 1 [table] at x
    simp only [comap_finsetInf, fun k => comap_sup_pow (On.indep_compl (oK k) (oa k)).symm f, h, bot_sup_eq, pow_unit] at x
    linarith [rk_le_rk_add_excess (R.comap f) (Finset.univ.inf K)]
  obtain ⟨θ, -, bij, d⟩ := rich_top.exists_bijective_near (R := R) trivial
  replace d : dist θ.graph R ≤ 4 * η := by
    rw [r, Nat.card_unique, Nat.cast_one] at d
    linarith [ker .inr fun _ => by simp, ker .inl fun k => (relPreimage_bot _).symm.trans ((Lin.Map.injective_iff _).1 (Auto.bijective (a k)).1)]
  rw [← Auto.val_ofMap θ bij] at d
  generalize Auto.ofMap θ bij = b at d
  refine ⟨b, d, fun Z => ?_⟩
  obtain ⟨U, cU, ob, oU⟩ := Site.exists_large ((eventually_on b.1.graph).and (eventually_all.2 fun k => eventually_on (a k).1.graph))
  obtain ⟨z, oz, rfl⟩ := Z.exists_off (c.union cU)
  have t {a : Auto L} (o : On U a.1.graph) : (matrixClass a * matrixClass z).tilt Λ = tiltHt Λ (z * a).1.graph := by rw [mul_comm, ← matrixClass_mul_of_indep (by sites), InvertibleMatrixClass.tilt_matrixClass]
  have j (k) : Indep z.1.graph (K k) := by sites [oK k]
  have i (k) := Auto.indep_mul (j k) (On.indep_compl (oK k) (oa k)).symm
  have x : exc (z * b).1.graph (table K fun k => (z * a k).1.graph) ≤ exc b.1.graph (table K fun k => (a k).1.graph) := by
    simp only [graph_mul_eq_image]
    refine (excess_mono₃ le_rfl (Finset.le_inf fun k m => (Lin.Map.image_mono _ (Finset.inf_le m)).trans ?_)).trans (Lin.Map.excess_image_le₄ ..)
    rw [Lin.Map.image_sup, pow_sum, Lin.Map.image_prod, Lin.Map.image_one, pow_unit]
    exact sup_le_sup_left (Lin.Sub.prod_mono le_rfl (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (apply_mem_of_indep (j k) m))) _
  have y := rk_table_le i; have h := tiltHt_table_le p i
  have k (a : Auto L) : corank₂ a.1.graph = 1 := by norm_num [corank₂]
  simp only [Lin.Map.rk_graph, Nat.card_sum, Nat.card_unique, Nat.cast_one, Nat.cast_add, one_mul, k, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum] at y h
  have f : dist (z * b).1.graph (table K fun k => (z * a k).1.graph) ≤ 10 * η := by
    rw [dist_eq_two_mul_excess, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one]
    linarith [excess_triangle₄ b.1.graph R (table K fun k => (a k).1.graph), excess_le_dist₂ b.1.graph R]
  simp only [t ob, t (oU _)]
  linarith [tiltHt_le_add p (z * b).1.graph (table K fun k => (z * a k).1.graph), mul_le_mul_of_nonneg_left f p]

end

def Mixes (Λ : ℝ) (β : Profile G) (ρ : G → InvertibleMatrixClass L) (b : InvertibleMatrixClass L) (η : ℝ) : Prop :=
  ∀ (Z : InvertibleMatrixClass L) (g : G → ℝ), Continuous g → (∀ u, 0 < β u → (ρ u * Z).tilt Λ ≤ g u) → (b * Z).tilt Λ ≤ (∫ u, β u * g u) + η

namespace Mixes
variable {β : Profile G} {ρ : G → InvertibleMatrixClass L} {a b : Auto L} {X : InvertibleMatrixClass L}

theorem mono (h : Mixes Λ β ρ X η) (l : η ≤ ε) : Mixes Λ β ρ X ε := fun Z g c k => (h Z g c k).trans (add_le_add le_rfl l)

protected theorem mul (h : Mixes Λ β ρ (matrixClass b) η) (p : 0 ≤ Λ) (a : Auto L) : Mixes Λ β ρ (matrixClass (a * b)) (η + tiltHt Λ a.1.graph) := fun Z g c k => by
  have : (matrixClass (a * b) * Z).tilt Λ ≤ (matrixClass a).tilt Λ + (matrixClass b * Z).tilt Λ := InvertibleMatrixClass.tilt_le_add p fun x y => by
    simpa using InvertibleMatrixClass.Size.comp_mul (X := 1) (by simpa using x) y
  rw [InvertibleMatrixClass.tilt_matrixClass] at this; linarith [h Z g c k]

theorem move (h : Mixes Λ β ρ (matrixClass b) η) (p : 0 ≤ Λ) (d : dist b.1.graph a.1.graph ≤ ε) : Mixes Λ β ρ (matrixClass a) (η + Λ * ε) := fun Z g c k => by
  obtain ⟨s, δ, x, e⟩ := (matrixClass b * Z).exists_tilt p
  linarith [(x.move d).tilt_le p, h Z g c k]

end Mixes

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {H : General v L}

theorem isRich_of_general_point (H : General v L) : IsRich L := by
  have r := v.rich.range H.emb
  rw [show H.emb.range = ⊤ from top_le_iff.1 fun _ _ X _ => H.surjective X] at r
  exact ⟨r.1, r.2⟩

theorem exists_mixes {A : Ω.Sub (Unit ⊕ Unit)} {β : Profile G} {ρ : G → InvertibleMatrixClass L} (free : Function.Injective fun g : G => g • v.base) (one : β.mass = 1)
    (f : v.field A) (r : rk A = 1) (p : 0 ≤ Λ) (q : 0 < η) (h : ∀ u, 0 < β u → relDisc (H.emb (v.val (u • v.base) A)) (ρ u) < η) :
    ∃ (n : ℕ) (γ : Fin n → Profile G), ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ T, Fills v T ((w • β).about v.base) → On T.sitesᶜ A →
      ∑ k, tiltHt Λ (H.emb (T.K ((w • γ k).about v.base))) ≤ η →
      ∃ b : Auto L, dist b.1.graph (H.emb (v.reduce T ((w • β).about v.base) A)) ≤ 12 * η ∧ Mixes Λ β ρ (matrixClass b) ((33 * Λ + 5) * η) := by
  have := isRich_of_general_point H
  obtain ⟨V, nV, δ, pos, thin⟩ := eventually_thin.1 (v.dist_reduce_val f q)
  obtain ⟨n, α, x, a, apart, le, full⟩ := β.exists_packing (inter_mem nV (v.dist_val_smul f q)) q
  have low (k) : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ g, (w • α k) g ≤ δ := by
    obtain ⟨c, l⟩ := (α k).exists_apply_le
    filter_upwards [small (· * c) 0 pos, self_mem_nhdsWithin] with w e (z : 0 < w) g
    simpa [z.le] using (mul_le_mul_of_nonneg_left (l g) z.le).trans e
  refine ⟨n, fun k => (α k).about (x k), ?_⟩
  filter_upwards [eventually_all.2 low, self_mem_nhdsWithin] with w low (z : 0 < w) T F o ker
  let E k := (w • α k).about (x k • v.base)
  have eE (k) : (w • (α k).about (x k)).about v.base = E k := by simp only [E, Divisor.about_smul, Divisor.about_about]
  have part (k) : (α k).about (x k) ≤ β := (Finset.single_le_sum (f := fun k => (α k).about (x k)) (fun _ _ => zero_le) (Finset.mem_univ k)).trans le
  have sub (k) : E k ≤ (w • β).about v.base := eE k ▸ Divisor.about_mono (Divisor.le_def.2 fun g => by
    simpa only [Divisor.smul_apply] using mul_le_mul_of_nonneg_left (Divisor.le_def.1 (part k) g) (le_max_right w 0)) _
  have width : T.width = w := by simpa [z.le, one] using F.mass.symm
  have unit : T.unit = w⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [z.le, one] using F.unit_mul)
  have total : ∑ k, (α k).mass ≤ 1 := by simpa [one] using Divisor.mass_mono le
  have cK (k) : v.const (T.K (E k)) := v.const_K F.mem ((v.rational_base.smul _).div _)
  have cV (u : G) := v.const_val (v.rational_base.smul u) f
  have cR := v.const_reduce F.mem F.mass.le ⟨f, o⟩ (v.rational_base.div _)
  have corkK (k) : corank₂ (H.emb (T.K (E k))) = (α k).mass := by
    rw [corank₂, H.emb.rk_eq (cK k), T.rk_K_of_le ((Divisor.mass_mono (sub k)).trans F.mass.le)]; simp [E, width, unit, z.le, mul_sub, z.ne']
  have oK (k) : On T.sites (H.emb (T.K (E k))) := H.emb.toPPoint.on (cK k) (T.on_K _)
  have oV (u : G) : On T.sitesᶜ (H.emb (v.val (u • v.base) A)) := H.emb.toPPoint.on (cV u) ((v.val _).on f o)
  have auto (k) : ∃ m : Auto L, On T.sitesᶜ m.1.graph ∧ dist m.1.graph (H.emb (v.val (x k • v.base) A)) ≤ η := by
    obtain ⟨m, l⟩ := exists_relDisc_lt (h _ (a k).2.2)
    obtain ⟨g, e, o⟩ := exists_perm_off T.countable (oV (x k)) m.1.graph
    exact ⟨Auto.copy g m, by rwa [Auto.graph_copy], by rw [Auto.graph_copy, ← e, Emb.dist_eq]; linarith [disc_nonneg (matrixClass m) (ρ (x k))]⟩
  choose m om near using auto
  obtain ⟨b, d, mix⟩ := exists_mix (η := 3 * η) p T.countable oK om (by simpa only [corkK]) ((H.emb.rk_eq cR).trans ((F.spec.rk_eq ⟨f, o⟩).trans r)) <| by
    have s := exc_finsetInf_le_sum₂ Finset.univ (fun _ => H.emb (v.reduce T ((w • β).about v.base) A)) fun k => (m k).1.graph ⊔ (H.emb (T.K (E k))).pow _
    replace s := ((excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans s).trans (Finset.sum_le_sum (g := fun k => 2 * η * (α k).mass) fun k _ => by
      have t := thin (w • α k) (Divisor.mass_pos.1 (by simp [z.le, z, Divisor.mass_pos, (a k).1]))
        (fun g n => ((a k).2.1 (subset_tsupport _ (right_ne_zero_of_mul n))).1) (low k) T F.mem
        (by simpa only [E, Divisor.mass_about] using (Divisor.mass_mono (sub k)).trans F.mass.le) o (x k • v.base)
      replace t := (excess_mono₃ (v.reduce_anti F.mem F.mass.le ⟨f, o⟩ (sub k)) ((Roch.mark_eq ..).trans_le inf_le_left)).trans ((excess_le_dist₂ ..).trans t)
      rw [← H.emb.exc_apply_apply cR (Class.sup _ (cV _) (Class.pow _ (cK k))), H.emb.map_sup (cV _) (Class.pow _ (cK k)), H.emb.map_pow (cK k)] at t
      refine ((excess_triangle₄ ..).trans (add_le_add t le_rfl)).trans ?_
      have e : 1 - rk (H.emb (T.K (E k))) = (α k).mass := by simpa [corank₂] using corkK k
      grw [excess_sup_pow₂ (On.indep_compl (oK k) (oV _)).symm (On.indep_compl (oK k) (om k)).symm, e, excess_le_dist₂, dist_comm, near]
      · rw [unit, Divisor.mass_smul, max_eq_left z.le]; exact le_of_eq (by field_simp; ring)
      all_goals exact Divisor.mass_nonneg _)
    have e := T.K_sum (s := Finset.univ) (E := E) fun i _ j _ n => Divisor.disjoint_about fun u m u' m' e => apart n u
      (closure_mono (fun _ => right_ne_zero_of_mul) m) u' (closure_mono (fun _ => right_ne_zero_of_mul) m') (free (by simpa only [smul_eq_mul, mul_smul] using e))
    have mass : (∑ k, E k).mass = w * ∑ k, (α k).mass := by simp [E, z.le, Finset.mul_sum]
    rw [F.top, top_inf_eq] at e; rw [← Finset.mul_sum] at s
    rw [← H.emb.map_finsetInf fun k _ => cK k, H.emb.rk_eq (Class.finsetInf _ fun k _ => cK k), ← e, T.rk_K_of_le (by rw [mass, width]; nlinarith), mass, unit, width, ← mul_one_sub, inv_mul_cancel_left₀ z.ne', table]
    nlinarith
  refine ⟨b, by linarith, fun Z g c l => (mix Z).trans ?_⟩
  have point (u) : ∑ k, (α k).about (x k) u * (matrixClass (m k) * Z).tilt Λ ≤ β u * g u + β u * ((1 + Λ) * (3 * η)) := by
    have s := Divisor.le_def.1 le u
    obtain e | pos := (β.nonneg u).eq_or_lt
    · simp only [fun k => ((Divisor.le_def.1 (part k) u).trans e.ge).antisymm (Divisor.nonneg ..)]; simp [← e]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right s (add_nonneg ((InvertibleMatrixClass.tilt_nonneg _ p).trans (l u pos)) (by positivity))).trans (mul_add ..).le)
    rw [Divisor.sum_apply, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    obtain e | n := eq_or_ne ((α k).about (x k) u) 0
    · simp only [e, zero_mul, le_rfl]
    refine mul_le_mul_of_nonneg_left ((tilt_mul_le_disc p _ (ρ u) Z).trans (add_le_add (l u pos) (mul_le_mul_of_nonneg_left ?_ (by positivity)))) (Divisor.nonneg ..)
    have y := ((a k).2.1 (subset_tsupport _ (Divisor.about_group_apply (α k) (x k) u ▸ n))).2 (x k • v.base)
    rw [smul_smul, inv_mul_cancel_right, ← H.emb.dist_eq (cV _) (cV _)] at y
    grw [← relDisc_graph, relDisc_move _ (H.emb (v.val (u • v.base) A)), h u pos, (dist_triangle_right ..).trans (add_le_add (near k) y)]; linarith
  have i : Integrable fun u => β u * g u := (β.continuous.mul c).integrable_of_hasCompactSupport β.hasCompactSupport.mul_right
  have := integral_mono (integrable_finsetSum _ fun k _ => (Divisor.integrable _).mul_const _) (i.add (β.integrable.mul_const _)) point
  rw [integral_finsetSum _ fun k _ => (Divisor.integrable _).mul_const _, integral_add' i (β.integrable.mul_const _)] at this
  simp only [integral_mul_const, ← Divisor.mass_eq_integral, Divisor.mass_about, one] at this
  simp only [eE] at ker; simp only [corkK]; linarith

end Grand.Jets
