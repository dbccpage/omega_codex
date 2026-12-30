import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.Selection
import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.WideFactors
import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.ConstrainedPolynomials
import Gln.GaussianModel.FiniteCovers.Probes.Layers.StripHeight

noncomputable section
namespace FiniteCoverTheory.Cost.Exchange
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set Real Probes Probes.Layers

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {ι : Type} [Fintype ι] {X : L.Sub Unit} {α : Z → ℝ}
  {χ : ι → Z → ℝ} {A : ι → L.Sub Unit} {b : Bool} {w w₁ k : ℕ} {s c h u v : ℝ}

theorem exists_fills (n : 0 < w) (f : ∀ i, P.Fin (χ i)) (a : ∀ i, Value P (!b) s (A i)) (x : P.Rat X) (bd : Bdl X)
    (on : ∀ S, On S (obey P b w (fun i => Z.adj (χ i)) A) → On S X) : ∃ c : ℝ, ∀ W ≥ w, ∃ (Y M : L.Sub Unit) (g : Equiv.Perm Site),
      Y ≤ P.T W w ∧ Bdl Y ∧ W * ht Y = w * ht X ∧ W * rk Y = w * rk X ∧ Disjoint P.sites (g '' (P.F W).sites) ∧
        On P.sitesᶜ (perm g (obey P (!b) W χ A)) ∧ M ≤ P.Γ W (perm g (obey P (!b) W χ A)) ∧
          Fills ((P.F W).copy g) Y M (w * exc X (obey P b w (fun i => Z.adj (χ i)) A) + c / W) := by
  refine ⟨w * (ht X + ∑ i, (ht (lift P b w (A i)) + ht (P.K w (Z.adj (χ i))))), fun W l => ?_⟩
  have N := n.trans_le l
  obtain ⟨R, d, c, o⟩ := On.exists_countable_family fun i => (a i).off
  obtain ⟨e, r⟩ := P.exists_isWidthChange n N le_rfl (Nat.cast_le.2 l) c d
  obtain ⟨T, t, oT⟩ := exists_on (e X)
  obtain ⟨g, fix, new⟩ := exists_copy c (P.F W).countable ((P.countable_sites.union c).union t)
    ((subset_compl_iff_disjoint_right.1 d).mono_right (P.sites_le W))
  have apart : Disjoint P.sites (g '' (P.F W).sites) := new.mono_left (subset_union_left.trans subset_union_left)
  have cp := Factor.copy_spec (P.F W) g
  set G := (P.F W).copy g
  have off {Y : L.Sub Unit} (h : On ((P.F W).sites ∪ R) Y) : On G.sitesᶜ Y :=
    On.mono h (((union_subset_union_left R (P.sites_le W)).trans subset_union_left).trans new.subset_compl_right)
  have off' {Y : L.Sub Unit} (h : On ((P.F W).sites ∪ R) Y) : On P.sitesᶜ (perm g Y) :=
    On.mono (On.copy (union_comm .. ▸ h) fix) (union_subset d apart.subset_compl_left)
  have low {Y} (h : On ((P.F w).sites ∪ R) Y) : P.Below w w R Y := ⟨P.T_width n ▸ le_top, h⟩
  have on : On ((P.F w).sites ∪ R) X := on _ (on_glue o ..)
  have self {Y} (h : On ((P.F w).sites ∪ R) Y) (y : P.Rat Y) (bd : Bdl Y) (o : On G.sitesᶜ (e Y)) : Fills G (e Y) (G.Γ (e Y)) (w * ht Y / W) := by
    rw [← (r.bdl (low h) bd).2, mul_div_cancel_left₀ _ (by positivity)]
    exact .self ⟨P.c.reg_of_alg (r.rat (low h) y), o⟩ (r.bdl (low h) bd).1
  have key (t : Finset ι) : ∃ M, M ≤ P.Γ W (perm g (glue t (fun i => P.K W (χ i)) fun i => lift P (!b) W (A i))) ∧
      Fills G (e (X ⊓ glue t (fun i => P.K w (Z.adj (χ i))) fun i => lift P b w (A i))) M
        (w * (ht X + ∑ i ∈ t, (ht (lift P b w (A i)) + ht (P.K w (Z.adj (χ i))))) / W) := by
    induction t using Finset.cons_induction with
    | empty => exact ⟨_, by simp [glue, Plane.Γ], by simpa [glue] using self on x bd (On.mono oT (subset_union_right.trans new.subset_compl_right))⟩
    | cons i t _ ih =>
      obtain ⟨M, le, fl⟩ := ih
      have v := on_lift (P := P) (w := w) (b := b) (o i)
      have k : On ((P.F w).sites ∪ R) (P.K w (Z.adj (χ i))) := On.inl ((P.F w).on_K _)
      have q := Class.inf _ on (on_glue (P := P) (w := w) (b := b) o t fun i => Z.adj (χ i))
      have ev := map_lift (b := b) r (a i).rat (o i); have ek := r.map_K (Z.adj (χ i))
      rw [P.T_width n, inf_top_eq] at ev ek
      have fv := self v (rat_lift (a i).rat) (bundle_lift (a i).bdl) (ev ▸ off (Class.inf _ (on_lift (o i)) (On.inl ((P.F W).on_T _))))
      have fk := self k (P.rat_K _ _) (P.isBundle_K w (f i).adj) (ek ▸ off (On.inl (Class.inf _ ((P.F W).on_K _) ((P.F W).on_T _))))
      have all := ((fv.lattice fk).1.lattice fl).2
      simp only [glue, Finset.inf_cons, Finset.sum_cons] at q all le ⊢
      rw [inf_left_comm, r.map_inf (low (Class.sup _ v k)) (low q), r.map_sup (low v) (low k)]
      refine ⟨_, ?_, all.off, all.const, all.le, all.rk_le.trans_eq (by ring)⟩
      rw [Hom.map_inf, Hom.map_sup, Plane.Γ, Factor.Γ_inf, ev, ek]
      refine inf_le_inf (sup_le ((G.Γ_mono inf_le_left).trans (le_trans (le_of_eq ?_) ((P.F W).Γ_mono le_sup_left)))
        ((G.Γ_mono inf_le_left).trans (le_trans (le_of_eq ?_) ((P.F W).Γ_mono le_sup_right)))) le
      · cases b
        · have : G.Γ (A i) = perm g (P.Γ W (A i)) := by rw [← cp.Γ, On.fixed (o i) fix]
          exact this.trans (P.Γ_const W (this ▸ G.const_Γ _) (off' (on_lift (b := true) (o i)))).symm
        · exact (G.Γ_const ((P.F W).const_Γ _) (off (on_lift (b := true) (o i)))).trans (congrArg _ (On.fixed (o i) fix).symm)
      · exact (Factor.symm (F := P.F W) (G := G) (apart.mono_left (P.sites_le W)) (f i).1.adj).trans (by rw [adj_adj, cp.K])
  obtain ⟨M, le, fl⟩ := key .univ
  have ob : On _ (obey P b w (fun i => Z.adj (χ i)) A) := on_glue o ..
  have rk := r.rk_eq (low on)
  change Fills G (e (X ⊓ obey P b w (fun i => Z.adj (χ i)) A)) _ _ at fl
  refine ⟨e X, M, g, ?_, (r.bdl (low on) bd).1, (r.bdl (low on) bd).2, rk, apart, off' (on_glue o ..), le,
    ⟨P.c.reg_of_alg (r.rat (low on) x), On.mono oT (subset_union_right.trans new.subset_compl_right)⟩, fl.const,
    fl.le.trans (G.Γ_mono (r.map_inf (low on) (low ob) ▸ inf_le_left)), ?_⟩
  · have t := r.map_T (Class.top _) le_rfl; have i := r.map_inf (low on) (low (Class.top _))
    simp only [P.T_width n, top_inf_eq, inf_top_eq] at t i
    rw [← t, i]; exact inf_le_right
  · have h := fl.rk_le
    change G.width * _ ≤ _
    rw [cp.width, P.width N] at h ⊢
    rw [excess_eq_rank_sub_rank_inf₂]; linarith [r.rk_eq (low (Class.inf _ on ob))]

variable (n₁ : 0 < w₁) (n : 0 < w) (f : P.Fin α) (p : 0 < h) (near : ∀ z, 0 < α z → α z ≤ h ∧ Z.pos z + log h ∈ Icc (-1 / 2) 0)
  (le : ∀ i, χ i ≤ α) (a : ∀ i, Value P (!b) s (A i)) (m : mass α + s ≤ w) (pk : 0 < k)
  (fee : HasPenalisedSubbundle (12 * k * h) w v (obey P b w₁ (fun i => Z.adj (χ i)) A)) (lt : w₁ * v < w * u) (pc : 0 ≤ c)
include n₁ n f p near le a m pk fee lt pc

theorem transpose_fin (fin : ∀ i, P.Fin (χ i)) : HasPenalisedSubbundle c w₁ (u + c * ((u + 1) / k)) (obey P (!b) w χ A) := by
  obtain ⟨X, x, on, bd, fee⟩ := fee.exists_rat (by positivity) (rat_obey (fun i => (a i).rat) _)
  obtain ⟨C, wide⟩ := exists_fills n₁ fin a x bd on
  obtain ⟨η, pη, eη⟩ : ∃ η > 0, w₁ * v + 3 * k * η = w * u :=
    ⟨(w * u - w₁ * v) / (3 * k), div_pos (sub_pos.2 lt) (by positivity), by field_simp; ring⟩
  obtain ⟨W, ⟨h1, small, big⟩, l, l₁⟩ := ((tendsto_natCast_atTop_atTop.eventually <| (eventually_h1 f pη).and <|
    ((tendsto_id.const_div_atTop (12 * h * C)).eventually (ge_mem_nhds pη)).and (eventually_ge_atTop (12 * h + 2))).and <|
      (eventually_ge_atTop w).and (eventually_ge_atTop w₁)).exists
  have N := n.trans_le l
  have pW := (Nat.cast_pos (α := ℝ)).2 N
  obtain ⟨Y, M, g, low, y, hY, rY, apart, off, sec, fl⟩ := wide W l₁
  have cp := Factor.copy_spec (P.F W) g
  set G := (P.F W).copy g
  have d : Disjoint G.sites (P.F W).sites := (apart.mono_left (P.sites_le W)).symm
  have wG : G.width = W := cp.width.trans (P.width N)
  have lG : (w : ℝ) ≤ G.width := wG ▸ Nat.cast_le.2 l
  have one : mass (strip 1 0 1 : Z → ℝ) = 1 := by rw [mass_strip zero_le_one, one_mul]
  have loss := excess_le_of_fills P d cp.width f (γ := strip 1 0 1) (γ' := strip (3 * h) (-log h - 1) 2) (Crossings.square_finite_band _ zero_le_one)
    (Crossings.square_finite_band _ (by positivity)) (fun z u hz hu => by
      obtain ⟨a, b, c⟩ := near z hz
      have : 1 / Z.exp z ≤ 2 * h := by
        have := add_one_le_exp (Z.pos z + log h)
        rw [exp_add, exp_log p] at this
        rw [div_le_iff₀ (Z.exp_pos z), Flow.exp]; linarith
      simp only [strip_apply, Z.pos_mul] at hu ⊢
      split_ifs at hu with i
      · rw [ite_eq_left i, ite_eq_left ⟨by linarith, by linarith⟩]; linarith
      · exact absurd hu (lt_irrefl _))
    (by rw [one, P.width N]; linarith) (by rw [mass_strip zero_le_two, P.width N]; constructor <;> linarith) fl sec
    (cp.K _ ▸ (perm g).mono (le_glue_iff.2 fun i _ => le_sup_of_le_right (P.K_anti W (fin i).profile f.profile (le i))))
  rw [P.width N, mass_strip zero_le_two] at loss
  have rB := G.rk_T lG; have rM := G.rk_Γ_T Y lG fl.off
  rw [wG] at rB rM; rw [max_eq_left w.cast_nonneg] at rB
  obtain ⟨X₂, b₂, low₂, hv, ex⟩ := exists_bundle P (M := G.Γ Y ⊓ G.T w) (B := G.T w) (x := w₁) (k := k) (v := (w * (w₁ - u) + k * η) / W)
    (c := w * ((u + 1) / k) / W) N (open_strip zero_le_one 0 1).profile one (Class.inf _ (G.const_Γ _) (G.const_T _))
    (P.c.alg_perm.2 (rat_obey (b := !b) (w := W) (fun i => (a i).rat) χ)) off (G.const_T _) (On.mono (G.on_T _) apart.subset_compl_left)
    (le_inf inf_le_right (inf_le_of_left_le ((G.Γ_mono low).trans_eq (G.Γ_const ((P.F W).const_T _) (On.mono ((P.F W).on_T _) d.subset_compl_left)))))
    ⟨w₁.cast_nonneg, Nat.cast_le.2 l₁⟩ (by
      have ex := excess_mono₃ (inf_le_left (a := G.Γ Y) (b := G.T w)) (le_refl (P.Γ W (perm g (obey P (!b) W χ A)) ⊔ P.K W (strip 1 0 1)))
      have loss := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ex pW.le) pW.le).trans loss
      have k0 := k.cast_nonneg (α := ℝ)
      rw [id, mul_div_assoc] at small; rw [jetCorank_unit_eq_one_sub_rk] at fee
      rw [div_le_iff₀ pW, rM]
      linarith [mul_le_mul_of_nonneg_left loss k0, mul_le_mul_of_nonneg_left (h1 G wG) k0, mul_le_mul_of_nonneg_left small k0,
        mul_le_mul_of_nonneg_left (le_h0_bot y le_rfl w) pW.le, congr(w * $rY), mul_le_mul_of_nonneg_left fee w₁.cast_nonneg]) (by
      rw [lt_div_iff₀ pW, sub_mul, show k * (w * ((u + 1) / k) / W) * W = w * (u + 1) by field_simp]
      linarith [congr((w₁ + 1) * $rB), (by positivity : 0 < k * η)])
  obtain ⟨X', b', ht', rk', ex', -⟩ := exists_narrow (X := perm g⁻¹ X₂) n l a (fun i => (fin i).profile)
    (fun i => le_trans (by gcongr; exact integral_mono (fin i).profile.integrable f.profile.integrable (le i)) m) (Invariant.bdl_perm _ b₂)
    (by rwa [← (perm g).le_iff, perm_perm_inv, ← cp.T])
  rw [← (perm g).excess_hom_eq (perm g⁻¹ X₂), perm_perm_inv] at ex'
  rw [Invariant.ht_perm _ b₂] at ht'; rw [Emb.rk_eq] at rk'
  rw [div_le_iff₀ pW] at hv; rw [le_div_iff₀ pW] at ex
  have pw := (Nat.cast_pos (α := ℝ)).2 n
  refine ⟨X', b', add_le_add (le_of_mul_le_mul_left ?_ pw) (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (by linarith) pw) pc)⟩
  rw [jetCorank_unit_eq_one_sub_rk]; linarith [congr(w₁ * $rk'), (by positivity : 0 < k * η)]

theorem transpose (o : ∀ i, IsOpenProfile (χ i)) : HasPenalisedSubbundle c w₁ (u + c * ((u + 1) / k)) (obey P (!b) w χ A) := by
  have pw := (Nat.cast_pos (α := ℝ)).2 n
  obtain ⟨u', lt, lt'⟩ := exists_between ((div_lt_iff₀' pw).2 lt)
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt (div_pos (sub_pos.2 lt') (Nat.cast_pos.2 pk)) (Fintype.card ι : ℝ)
  choose φ el within ex using fun i => (P.F w).exists_elementary (o i) pε
  have sub i := (within i).le (o i)
  obtain ⟨X, x, hx⟩ := transpose_fin (χ := φ) n₁ n f p near (fun i => (sub i).trans (le i)) a m pk (fee.imp fun X h => ⟨h.1, le_trans (by
    gcongr
    exact Finset.inf_mono_fun fun i _ => sup_le_sup_left (P.K_anti w₁ (within i).profile.adj (o i).profile.adj fun z =>
      mul_le_mul_of_nonneg_left (sub i _) (inv_pos.2 (Z.exp_pos z)).le) _) h.2⟩) ((div_lt_iff₀' pw).1 lt) pc fun i => (el i).fin
  have e : exc (obey P (!b) w φ A) (obey P (!b) w χ A) ≤ Fintype.card ι * ε := (excess_finsetInf_le_sum₆ ..).trans <|
    (Finset.sum_le_sum (g := fun _ => ε) fun i _ => (excess_sup_sup ..).trans (by rw [excess_self₃, zero_add]; exact ex i)).trans (by simp)
  have := (excess_triangle₄ X (obey P (!b) w φ A) _).trans (add_le_add le_rfl (e.trans small.le))
  refine ⟨X, x, ?_⟩
  rw [show (u + 1) / k = (u' + 1) / k + (u - u') / k by ring]
  linarith [mul_le_mul_of_nonneg_left this pc]

end FiniteCoverTheory.Cost.Exchange
