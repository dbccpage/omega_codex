import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ResidueField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {x : Pt p R} {r ρ ρ' ε : ℝ}
namespace PerfectoidKunneth

theorem exists_pt {G α : Type} [CommRing G] [Algebra ℂ_[p] G] (l : Filter α) [l.NeBot] (e : G →ₐ[ℂ_[p]] α → ℂ_[p])
    (h : ∀ F, ∃ r, Tendsto (‖e F ·‖) l (𝓝 r)) : ∃ y : Pt p G, ∀ F, Tendsto (‖e F ·‖) l (𝓝 (y F)) := by
  choose n h using h
  exact ⟨⟨n, fun F => ge_of_tendsto' (h F) (by simp), fun F G => tendsto_nhds_unique (h _) (by simpa using (h F).mul (h G)),
    fun F G => le_of_tendsto_of_tendsto' (h _) ((h F).max (h G)) fun _ => by rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _,
    fun c => tendsto_nhds_unique (h _) (by simp)⟩, h⟩

variable (x) in
theorem exists_val {G : Type} [CommRing G] [Algebra ℂ_[p] G] (e : G →ₐ[ℂ_[p]] (R → ℂ_[p]) → ℂ_[p]) (an : ∀ F, x.IsAnalyticNear (e F)) (T : R → G)
    (hT : ∀ a u, e (T a) u = u a) : ∃ v : G →ₐ[ℂ_[p]] x.H, (∀ a, v (T a) = x.ev a) ∧ ∀ F, Tendsto (‖e F ·‖) x.near (𝓝 ‖v F‖) := by
  obtain ⟨y, hy⟩ := exists_pt x.near e fun F => (an F).exists_tendsto
  have ev (P : MvPolynomial R ℂ_[p]) (u) : e (P.aeval T) u = P.eval u := by induction P using MvPolynomial.induction_on <;> simp_all
  have n (P : MvPolynomial R ℂ_[p]) : y (P.aeval T) = x (P.aeval id) := tendsto_nhds_unique (hy _) (by simpa only [ev] using x.tendsto_eval P)
  have k (P : MvPolynomial R ℂ_[p]) : y.ev (T (P.aeval id)) = y.ev (P.aeval T) := by
    rw [← sub_eq_zero, ← map_sub, Pt.ev_eq_zero]; simpa using n (.X (P.aeval id) - P)
  let φ : R →ₐ[ℂ_[p]] y.H := .ofLinearMap ⟨⟨fun a => y.ev (T a), fun a b => by simpa using k (.X a + .X b)⟩, fun c a => by simpa using k (c • .X a)⟩
    (by simpa using k 1) fun a b => by simpa using k (.X a * .X b)
  obtain ⟨i, i1, i2⟩ := Pt.exists_liftH (x := x) φ (Pt.ext fun a => by simpa [φ] using n (.X a))
  have (F : G) : y.ev F ∈ Set.range i := by
    refine (AddMonoidHomClass.isometry_of_norm i i1).isClosedEmbedding.isClosed_range.closure_subset (Metric.mem_closure_range_iff.2 fun ε e0 => ?_)
    obtain ⟨N, m, h⟩ := an F
    obtain ⟨P, Q, h⟩ := h _ (half_pos e0)
    simp only [← ev] at h
    have Q0 := (one_pos.trans_le (ge_of_tendsto (hy _) (eventually_of_mem m fun u m => (h u m).1))).ne'
    refine ⟨x.ev (P.aeval id) / x.ev (Q.aeval id), lt_of_le_of_lt ?_ (half_lt_self e0)⟩
    rw [map_div₀, (i2 _).trans (k P), (i2 _).trans (k Q), dist_eq_norm, sub_div' (mt y.ev_eq_zero.1 Q0), ← map_mul, ← map_sub, norm_div, y.norm_ev, y.norm_ev]
    refine le_of_tendsto ((hy _).div (hy _) Q0) (eventually_of_mem m fun u m => ?_)
    simpa [sub_div' (norm_pos_iff.1 (one_pos.trans_le (h u m).1))] using (h u m).2
  choose v hv using this
  have j : Function.Injective i := i.injective
  exact ⟨.ofLinearMap ⟨⟨v, fun _ _ => j (by simp [hv])⟩, fun _ _ => j (by simp [hv, Algebra.smul_def])⟩ (j (by simp [hv])) fun _ _ => j (by simp [hv]),
    fun a => j ((hv _).trans (i2 a).symm), fun F => by simpa [← i1, hv] using hy F⟩

variable (x) in
theorem exists_val' : ∃ v : AnalyticGerms₂.germs x.near →ₐ[ℂ_[p]] x.H, (∀ a, v ⟨_, x.thick.coord a⟩ = x.ev a) ∧ ∀ F : AnalyticGerms₂.germs x.near, Tendsto (‖F.1 ·‖) x.near (𝓝 ‖v F‖) :=
  exists_val x (AnalyticGerms₂.germs x.near).val (fun F => Pt.isAnalytic_iff_mem_germs.2 F.2) _ fun _ _ => rfl

variable (x) in
def Val (F : CylinderFunction ℂ_[p] R) (v : x.H) : Prop := ∃ G : AnalyticGerms₂.germs x.near, G.1 = F ∧ (exists_val' x).choose G = v

namespace Val
variable {F G : CylinderFunction ℂ_[p] R} {v w : x.H}
theorem exists_val_of_isAnalytic (h : x.IsAnalyticNear F) : ∃ v, Val x F v := ⟨_, ⟨F, Pt.isAnalytic_iff_mem_germs.1 h⟩, rfl, rfl⟩
theorem isAnalytic_of_value : Val x F v → x.IsAnalyticNear F := fun ⟨G, a, _⟩ => a ▸ Pt.isAnalytic_iff_mem_germs.2 G.2
theorem tendsto : Val x F v → Tendsto (‖F ·‖) x.near (𝓝 ‖v‖) := fun ⟨G, a, b⟩ => by rw [← a, ← b]; exact (exists_val' x).choose_spec.2 G
theorem X (a : R) : Val x (.X a) (x.ev a) := ⟨⟨_, x.thick.coord a⟩, rfl, (exists_val' x).choose_spec.1 a⟩
theorem const (c : ℂ_[p]) : Val x (algebraMap _ _ c) (algebraMap _ _ c) := ⟨algebraMap _ _ c, rfl, AlgHom.commutes _ _⟩
theorem zero : Val x 0 0 := by simpa using const (x := x) 0
theorem one : Val x 1 1 := by simpa using const (x := x) 1
theorem add : Val x F v → Val x G w → Val x (F + G) (v + w) := fun ⟨A, a, b⟩ ⟨B, c, d⟩ => ⟨A + B, congrArg₂ (· + ·) a c, by rw [map_add, b, d]⟩
theorem sub : Val x F v → Val x G w → Val x (F - G) (v - w) := fun ⟨A, a, b⟩ ⟨B, c, d⟩ => ⟨A - B, congrArg₂ (· - ·) a c, by rw [map_sub, b, d]⟩
theorem mul : Val x F v → Val x G w → Val x (F * G) (v * w) := fun ⟨A, a, b⟩ ⟨B, c, d⟩ => ⟨A * B, congrArg₂ (· * ·) a c, by rw [map_mul, b, d]⟩
theorem sum {ι : Type} {s : Finset ι} {F : ι → CylinderFunction ℂ_[p] R} {v : ι → x.H} (h : ∀ i ∈ s, Val x (F i) (v i)) : Val x (∑ i ∈ s, F i) (∑ i ∈ s, v i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (ih h.2)
theorem inv {a : R} (e0 : 0 < ε) (h : ε < x a) : Val x (.inv ε a) (x.ev a)⁻¹ := by
  obtain ⟨v, k⟩ := exists_val_of_isAnalytic (Pt.isAnalytic_cylinderInv h)
  rwa [← eq_inv_of_mul_eq_one_left (norm_sub_eq_zero_iff.1 (tendsto_nhds_unique ((k.mul (X a)).sub one).tendsto (tendsto_const_nhds.congr'
    (((x.tendsto_coord a).eventually_const_lt h).mono fun u l => by simp [CylinderFunction.inv_apply, e0, l, norm_pos_iff.1 (e0.trans l)]))))]
theorem frac (c : IsCompact Z) (a : R) {b : R} (h : ∀ x ∈ Z, x b ≠ 0) : ∃ F, ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, Val y F (y.ev a / y.ev b) := by
  obtain ⟨δ, d0, H⟩ := c.exists_forall_le' (Pt.continuous_val b).continuousOn fun x m => (x.nonneg b).lt_of_ne' (h x m)
  simp only [div_eq_mul_inv]
  exact ⟨_, fun x m => ((Pt.continuous_val b).continuousAt.eventually_const_lt ((half_lt_self d0).trans_le (H x m))).mono fun y l => (X a).mul (inv (half_pos d0) l)⟩
theorem dense (v : x.H) (e0 : 0 < ε) : ∃ F w, Val x F w ∧ ‖v - w‖ < ε := by
  obtain ⟨a, b, n, h⟩ := x.exists_frac_near v e0
  obtain ⟨F, k⟩ := frac (isCompact_singleton (x := x)) a (b := b) (by simpa)
  exact ⟨F, _, (k x rfl).self_of_nhds, h⟩
theorem _root_.ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth.residueFieldMap_eval {y : Pt p S} (e : y.comap f = x) (a) : Pt.mapH f y e (x.ev a) = y.ev (f a) := Pt.liftH_ev ..
theorem _root_.ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth.norm_residueFieldMap {y : Pt p S} (e : y.comap f = x) (a) : ‖Pt.mapH f y e a‖ = ‖a‖ := Pt.norm_liftH ..
theorem rename (h : Val x F v) {y : Pt p S} (e : y.comap f = x) : Val y (CylinderFunction.rename f F) (Pt.mapH f y e v) := by
  obtain ⟨w, k⟩ := exists_val_of_isAnalytic (x := y) (F := CylinderFunction.rename f F) (Pt.IsAnalyticNear.rename (f := f) (F := F) (e ▸ h.isAnalytic_of_value))
  suffices H : w = Pt.mapH f y e v from H ▸ k
  refine eq_of_forall_dist_le fun ε e0 => ?_
  obtain ⟨a, b, n, l⟩ := x.exists_frac_near v e0
  have eb : y (f b) = x b := by rw [← e]; rfl
  refine (dist_triangle_max _ (Pt.mapH f y e (x.ev a / x.ev b)) _).trans (max_le (le_of_eq_of_le ?_ l.le) ?_)
  · rw [dist_eq_norm, map_div₀, residueFieldMap_eval, residueFieldMap_eval, sub_div' (mt x.ev_eq_zero.1 n), sub_div' (mt y.ev_eq_zero.1 (eb ▸ n)), norm_div, norm_div,
      tendsto_nhds_unique ((k.mul (X (f b))).sub (X (f a))).tendsto (((h.mul (X b)).sub (X a)).tendsto.comp (e ▸ y.tendsto_comp f))]
    simp [eb]
  · rw [dist_eq_norm', ← map_sub, norm_residueFieldMap]; exact l.le
theorem small_iff {ω : Form ℂ_[p] R} (h : Val x (Form.body ω) v) (r0 : 0 < r) : ω ∈ x.smallForms r ↔ ‖v‖ < r := by
  refine ⟨fun ⟨c, c1, k⟩ => (le_of_tendsto h.tendsto k).trans_lt (mul_lt_of_lt_one_left r0 c1), fun l => ?_⟩
  obtain ⟨c, a, b⟩ := exists_between l
  exact ⟨c / r, (div_lt_one r0).2 b, h.tendsto.eventually_le_const (by rwa [div_mul_cancel₀ _ r0.ne'])⟩
end Val
end ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth
