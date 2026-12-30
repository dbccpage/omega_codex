import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.GermValue
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.SoftComplexSums
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LocalCochainCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {x : Pt p R} {r ρ ρ' ε : ℝ}
namespace PerfectoidKunneth
variable {φ ψ : AlexanderSpanierDeRhamCochain p R} {k : ℤ} {F : CylinderFunction ℂ_[p] R} {v w : x.H} {s : ℝ}

theorem Val.null_iff (h : Val x F v) (r0 : 0 < r) : AlexanderSpanierDeRhamCochain.fn F ∈ (small r).null x ↔ ‖v‖ < r := by
  rw [← Val.small_iff (ω := .fn F) (by simpa using h) r0]
  exact ⟨fun n => (AlexanderSpanierCochain₃.loc_nil n).2, fun n => Calc.loc_form ⟨Calc.fn_mem_analyticForms_iff.2 h.isAnalytic_of_value, n⟩⟩

theorem Val.mul_null (h : Val x F v) (r0 : 0 < r) (s0 : 0 < s) (l : ‖v‖ ≤ s) (n : φ ∈ (small (r / s)).null x) : AlexanderSpanierDeRhamCochain.fn F * φ ∈ (small r).null x := by
  have := (AlexanderSpanierDeRhamCochain.bdd_mul_small (AlexanderSpanierDeRhamCochain.bdd_mono (AlexanderSpanierDeRhamCochain.bdd_fn h.isAnalytic_of_value h.tendsto) l) n s0 (by positivity)).1
  rwa [mul_div_cancel₀ _ s0.ne'] at this

theorem D_fn_mul (h : x.IsAnalyticNear F) (r0 : 0 < r) (g : φ ∈ deRhamComplex.reg x) : AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.fn F * φ) - AlexanderSpanierDeRhamCochain.fn F * AlexanderSpanierDeRhamCochain.D φ ∈ (small r).null x := by
  rw [AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_fn F), zpow_zero, one_smul, add_sub_cancel_right]
  exact AlexanderSpanierDeRhamCochain.small_mono (AlexanderSpanierDeRhamCochain.reg_mul_small g (AlexanderSpanierDeRhamCochain.small_D_fn h)).2 le_rfl r0.le

theorem closed_fn (c : IsCompact Z) (h : ∀ x ∈ Z, x.IsAnalyticNear F) : (small r).Closed Z 0 (AlexanderSpanierDeRhamCochain.fn F) :=
  ⟨⟨AlexanderSpanierDeRhamCochain.deg_fn F, fun x m => AlexanderSpanierDeRhamCochain.reg_fn (h x m), Z, le_rfl, c, fun _ m => (m.2 m.1).elim⟩, fun x m => AlexanderSpanierDeRhamCochain.small_D_fn (h x m)⟩

theorem exact_zero (d : φ ∈ deRhamComplex.deg 0) : (small r).Exact Z 0 φ ↔ ∀ x ∈ Z, φ ∈ (small r).null x :=
  ⟨fun ⟨_, b, c, n⟩ => by rwa [show b = 0 from (isSoft_deRham.deg_neg (0 - 1) (by simp)).le c.deg, map_zero, sub_zero] at n, exact_null d⟩

theorem exact_cone (c : (small r).Closed Z k φ) (m : x ∈ Z) : (small r).Exact {x} k (φ - AlexanderSpanierDeRhamCochain.form (φ.val x [])) :=
  ⟨sub_mem c.deg (AlexanderSpanierDeRhamCochain.deg_form (AlexanderSpanierCochain₃.Hom.nil c.deg.2 x)), AlexanderSpanierCochain₃.cone x φ, ⟨AlexanderSpanierCochain₃.deg_cone c.deg x, forall_eq.2 (AlexanderSpanierCochain₃.loc_cone (c.reg x m)), _, le_rfl, isCompact_singleton,
    fun _ m => (m.2 m.1).elim⟩, forall_eq.2 ((congrArg (· ∈ (small r).null x) (AlexanderSpanierDeRhamCochain.cone_D φ x)).mp (AlexanderSpanierCochain₃.loc_cone (c.closed x m)))⟩

theorem vanishes_point (k0 : k ≠ 0) : (small r).Vanishes {x} k := fun φ c => by
  have d := AlexanderSpanierCochain₃.Hom.nil c.deg.2 x
  exact (exact_congr (exact_cone c (Set.mem_singleton x))).2 (exact_null (AlexanderSpanierDeRhamCochain.deg_form d)
    (forall_eq.2 (Calc.loc_form ⟨AlexanderSpanierCochain₃.loc_nil (c.reg x rfl), 0, by simp [Form.body_of_deg d k0]⟩)))

variable (r x φ v) in
def Rep : Prop := ∃ F, Val x F v ∧ φ - AlexanderSpanierDeRhamCochain.fn F ∈ (small r).null x

theorem Val.rep (h : Val x F v) : Rep x r (AlexanderSpanierDeRhamCochain.fn F) v := ⟨F, h, by rw [sub_self]; exact zero_mem _⟩
theorem Rep.zero : Rep x r 0 0 := by simpa using (Val.zero (x := x)).rep (r := r)
theorem exists_rep (c : (small r).Closed Z 0 φ) (m : x ∈ Z) : ∃ v, Rep x r φ v := by
  obtain ⟨v, h⟩ := Val.exists_val_of_isAnalytic (x := x) (F := Form.body (φ.val x [])) (by rw [Form.body_eq_coeff]; exact AlexanderSpanierCochain₃.loc_nil (c.reg x m) _)
  have e := exact_cone c m
  rw [← Form.fn_body (AlexanderSpanierCochain₃.Hom.nil c.deg.2 x)] at e
  exact ⟨v, _, h, (exact_zero e.deg).1 e x rfl⟩

namespace Rep
theorem null_iff (h : Rep x r φ v) (r0 : 0 < r) : φ ∈ (small r).null x ↔ ‖v‖ < r := by
  obtain ⟨F, h, n⟩ := h
  rw [← h.null_iff r0, ← add_mem_cancel_left (y := AlexanderSpanierDeRhamCochain.fn F) n, sub_add_cancel]
theorem exact_iff (h : Rep x r φ v) (r0 : 0 < r) (d : φ ∈ deRhamComplex.deg 0) : (small r).Exact {x} 0 φ ↔ ‖v‖ < r := (exact_zero d).trans (forall_eq.trans (h.null_iff r0))
theorem sub : Rep x r φ v → Rep x r ψ w → Rep x r (φ - ψ) (v - w) := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sub c, by rw [map_sub, sub_sub_sub_comm]; exact sub_mem b d⟩
theorem add : Rep x r φ v → Rep x r ψ w → Rep x r (φ + ψ) (v + w) := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, by rw [map_add, add_sub_add_comm]; exact add_mem b d⟩
theorem sum {ι : Type} {s : Finset ι} {φ : ι → AlexanderSpanierDeRhamCochain p R} {v : ι → x.H} (h : ∀ i ∈ s, Rep x r (φ i) (v i)) : Rep x r (∑ i ∈ s, φ i) (∑ i ∈ s, v i) := by
  choose! F a b using h
  exact ⟨_, .sum a, by rw [map_sum, ← Finset.sum_sub_distrib]; exact sum_mem b⟩
theorem map {y : Pt p S} (e : y.comap f = x) : Rep x r φ v → Rep y r (AlexanderSpanierDeRhamCochain.map f φ) (Pt.mapH f y e v) := fun ⟨_, a, b⟩ =>
  ⟨_, a.rename e, by rw [← AlexanderSpanierDeRhamCochain.map_fn, ← map_sub]; exact AlexanderSpanierDeRhamCochain.small_map (by rwa [e])⟩
theorem mul (h : Val x F v) (r0 : 0 < r) (s0 : 0 < s) (l : ‖v‖ ≤ s) : Rep x (r / s) φ w → Rep x r (AlexanderSpanierDeRhamCochain.fn F * φ) (v * w) := fun ⟨_, a, b⟩ =>
  ⟨_, h.mul a, by rw [map_mul, ← mul_sub]; exact h.mul_null r0 s0 l b⟩
end Rep

theorem bij_proper {A : Type} [AddCommGroup A] {𝒞 : Cx (Pt p R) A} (sf : 𝒞.IsSoft) (r0 : 0 < r) (hZ : IsSpace Z) (h : IsProper f Z' Z) {T : A →+ AlexanderSpanierDeRhamCochain p S}
    (hT : 𝒞.IsHom (small r) (Pt.comap f) Z' 0 T) (v : ∀ x ∈ Z, ∀ k ≠ 0, 𝒞.Vanishes {x} k ∧ (small r).Vanishes (above f Z' {x}) k)
    (inj : ∀ x ∈ Z, ∀ a, 𝒞.Closed {x} 0 a → (small r).NullOn (above f Z' {x}) (T a) → a ∈ 𝒞.null x)
    (surj : ∀ x ∈ Z, ∀ b, (small r).Closed (above f Z' {x}) 0 b → ∃ a, 𝒞.Closed {x} 0 a ∧ (small r).NullOn (above f Z' {x}) (b - T a)) (k) :
    𝒞.Bij (small r) T Z k Z' k := by
  suffices H : 𝒞.Bij (small r) T Z k Z' (k + 0) by rwa [add_zero] at H
  refine sf.bij_of_fibres hZ (isSoft_small r0.le) (fun y m => ?_) hT h.maps
    (fun V a c => ⟨_, fun _ m => m.1, h.compact V a c, fun y m n => (m.2 ⟨m.1, n⟩).elim⟩) (fun x m k => ?_) k
  · obtain ⟨K, a, b, c⟩ := hZ _ (h.maps m)
    exact ⟨_, fun _ m => m.1, h.compact K a b, inter_mem self_mem_nhdsWithin (hT.cont.continuousWithinAt.tendsto_nhdsWithin h.maps c)⟩
  have cl (a) (c : 𝒞.Closed {x} k a) : (small r).Closed (above f Z' {x}) k (T a) :=
    ⟨⟨by simpa using hT.deg k a c.deg, fun y m => hT.reg k a c.deg y m.1 (c.reg _ m.2), _, le_rfl, h.compact _ (by simpa) isCompact_singleton, fun _ m => (m.2 m.1).elim⟩,
      fun y m => by simpa using add_mem (hT.d k a c.deg y m.1 (c.reg _ m.2)) (hT.null _ _ (sf.d_deg _ _ c.deg) y m.1 (c.closed _ m.2))⟩
  rw [add_zero]
  rcases ne_or_eq k 0 with k0 | rfl
  · obtain ⟨v, w⟩ := v x m k k0
    exact ⟨cl, fun a c => iff_of_true (w _ (cl a c)) (v a c), fun b c => ⟨0, .zero, w _ (c.sub (cl 0 .zero))⟩⟩
  refine ⟨cl, fun a c => (exact_zero (cl a c).deg).trans ⟨fun n => exact_null c.deg (forall_eq.2 (inj x m a c n)), fun ⟨_, b, cb, n⟩ y m => ?_⟩,
    fun b c => (surj x m b c).imp fun a k => ⟨k.1, exact_null (c.sub (cl a k.1)).deg k.2⟩⟩
  rw [show b = 0 from (sf.deg_neg (0 - 1) (by simp)).le cb.deg, map_zero, sub_zero] at n
  exact hT.null 0 a c.deg y m.1 (n _ m.2)

theorem bij_iso (h : IsIso f Z' Z) (hZ : IsSpace Z) (r0 : 0 < r) (k : ℤ) : (small r).Bij (small r) (AlexanderSpanierDeRhamCochain.map f) Z k Z' k := by
  refine bij_proper (T := (AlexanderSpanierDeRhamCochain.map f).toAddMonoidHom) (isSoft_small r0.le) r0 hZ h.toIsProper ⟨Pt.continuous_comap f, fun k _ d => by rw [add_zero]; exact AlexanderSpanierDeRhamCochain.deg_map d,
    fun _ _ _ _ _ => AlexanderSpanierDeRhamCochain.reg_map, fun _ _ _ _ _ => AlexanderSpanierDeRhamCochain.small_map, fun _ a _ y _ _ => (congrArg (· ∈ (small r).null y) (sub_eq_zero.2 (AlexanderSpanierDeRhamCochain.D_map f a))).mpr (zero_mem _)⟩
    (fun x m k k0 => ?_) (fun x m φ => ?_) (fun x m φ => ?_) k
  all_goals
    obtain ⟨y, n, e⟩ := h.bij.surjOn m
    rw [show above f Z' {x} = {y} from Set.eq_singleton_iff_unique_mem.2 ⟨⟨n, e⟩, fun z m => h.bij.injOn m.1 n (m.2.trans e.symm)⟩]
  · exact ⟨vanishes_point k0, vanishes_point k0⟩
  · intro c z
    obtain ⟨v, a⟩ := exists_rep c (Set.mem_singleton x)
    rw [a.null_iff r0, ← norm_residueFieldMap e, ← (a.map e).null_iff r0]; exact z y rfl
  · intro c
    obtain ⟨v, a⟩ := exists_rep c (Set.mem_singleton y)
    obtain ⟨v, rfl⟩ := (Pt.denseAt_iff e).1 (h.dense y n) v
    obtain ⟨F, w, b, l⟩ := Val.dense v r0
    exact ⟨AlexanderSpanierDeRhamCochain.fn F, closed_fn isCompact_singleton (forall_eq.2 b.isAnalytic_of_value), forall_eq.2 (((a.sub (b.rep.map e)).null_iff r0).2 (by rwa [← map_sub, norm_residueFieldMap]))⟩

theorem chain_mono (c : (small s).Chain Z k φ) (s0 : 0 ≤ s) (l : s ≤ r) : (small r).Chain Z k φ :=
  ⟨c.deg, c.reg, c.supp.imp fun _ k => ⟨k.1, k.2.1, fun x m => AlexanderSpanierDeRhamCochain.small_mono (k.2.2 x m) s0 l⟩⟩
theorem closed_mono (c : (small s).Closed Z k φ) (s0 : 0 ≤ s) (l : s ≤ r) : (small r).Closed Z k φ :=
  ⟨chain_mono c.toChain s0 l, fun x m => AlexanderSpanierDeRhamCochain.small_mono (c.closed x m) s0 l⟩
theorem exact_mono (c : (small s).Exact Z k φ) (s0 : 0 ≤ s) (l : s ≤ r) : (small r).Exact Z k φ :=
  ⟨c.deg, c.prim.imp fun _ k => ⟨chain_mono k.1 s0 l, fun x m => AlexanderSpanierDeRhamCochain.small_mono (k.2 x m) s0 l⟩⟩

theorem closed_smul (c : (small (r / s)).Closed Z k φ) (r0 : 0 < r) (s0 : 0 < s) {a : ℂ_[p]} (l : ‖a‖ ≤ s) : (small r).Closed Z k (a • φ) := by
  have n {x} {φ : AlexanderSpanierDeRhamCochain p R} (n : φ ∈ (small (r / s)).null x) : a • φ ∈ (small r).null x := by
    rw [Algebra.smul_def, ← AlexanderSpanierDeRhamCochain.fn.commutes]; exact (Val.const a).mul_null r0 s0 (by simpa) n
  exact ⟨⟨AlexanderSpanierDeRhamCochain.deg_smul c.deg a, fun x m => AlexanderSpanierDeRhamCochain.reg_smul (c.reg x m) a, c.supp.imp fun _ k => ⟨k.1, k.2.1, fun x m => n (k.2.2 x m)⟩⟩,
    fun x m => (congrArg (· ∈ (small r).null x) (AlexanderSpanierDeRhamCochain.D.map_smul a φ)).mpr (n (c.closed x m))⟩

theorem exact_open (hZ : IsSpace Z) (c : (small s).Chain Z k φ) (s0 : 0 ≤ s) (l : s < r) (e : (small r).Exact Z k φ) : ∀ᶠ r' in 𝓝 r, (small r').Exact Z k φ := by
  obtain ⟨-, b, cb, n⟩ := e
  obtain ⟨⟨K, K1, K2, K3⟩, L, L1, L2, L3⟩ := And.intro c.supp cb.supp
  obtain ⟨U, U1, U2⟩ : ∃ U, K ∪ L ⊆ interior U ∧ IsCompact (Z ∩ closure U) := by
    refine (K2.union L2).induction_on ⟨∅, by simp⟩ (fun _ _ s => Exists.imp fun _ => And.imp_left s.trans) (fun _ _ ⟨U, a, b⟩ ⟨V, c, d⟩ =>
      ⟨U ∪ V, (Set.union_subset_union a c).trans subset_interior_union, by simpa [Set.inter_union_distrib_left] using b.union d⟩) fun x m => ?_
    obtain ⟨V, a, b, c⟩ := hZ x (Set.union_subset K1 L1 m)
    obtain ⟨U, mU, cl, s⟩ := exists_mem_nhds_isClosed_subset (mem_nhdsWithin_iff_eventually.1 c)
    refine ⟨_, nhdsWithin_le_nhds (interior_mem_nhds.2 mU), U, le_rfl, ?_⟩
    rw [cl.closure_eq, show Z ∩ U = V ∩ U from Set.ext fun y => and_congr_left fun m => ⟨s m, @a y⟩]; exact b.inter_right cl
  have sf := isSoft_small (p := p) (R := R) (s0.trans l.le)
  have d := sf.cut_deg U _ b cb.deg
  have o (x) (m : x ∉ closure U) := isSoft_deRham.cut_out U x b m
  have N (x) (m : x ∈ Z) : φ - AlexanderSpanierDeRhamCochain.D (deRhamComplex.cut U b) ∈ (small r).null x := by
    rw [eq_sub_of_add_eq (isSoft_deRham.cut_compl U b), map_sub, ← sub_add]
    exact add_mem (n x m) (AlexanderSpanierDeRhamCochain.small_D ((em (x ∈ L)).elim (fun k => sf.cut_out _ _ _ (by simpa using U1 (.inr k))) fun k => sf.cut_null _ _ _ (L3 x ⟨m, k⟩)))
  have := U2.eventually_forall_of_forall_eventually (x₀ := r) (P := fun r x => φ - AlexanderSpanierDeRhamCochain.D (deRhamComplex.cut U b) ∈ (small r).null x) fun x m =>
    AlexanderSpanierCochain₃.eventually_loc (k := k) ((deRhamComplex.deg k).sub_mem c.deg (sub_add_cancel k 1 ▸ AlexanderSpanierDeRhamCochain.deg_D d)) (N x m.1) continuousAt_snd fun a ⟨u, c, c1, v⟩ => by
      filter_upwards [(eventually_gt_nhds (mul_lt_of_lt_one_left (s0.trans_lt l) c1)).prod_nhds ((Calc.eventually_mem_analyticForms u).and ((Pt.isOpen_near _).eventually_mem v))] with z h
      exact ⟨h.2.1, Calc.small_of_le h.2.2 fun _ => h.1⟩
  filter_upwards [this, eventually_ge_nhds l] with r' H l'
  exact ⟨c.deg, deRhamComplex.cut U b, ⟨d, fun x m => sf.cut_reg _ _ _ (cb.reg x m), _, fun _ m => m.1, U2, fun x m => AlexanderSpanierDeRhamCochain.small_of_null (o x fun k => m.2 ⟨m.1, k⟩)⟩,
    fun x m => (em _).elim (fun k => H x ⟨m, k⟩) fun k => sub_mem (AlexanderSpanierDeRhamCochain.small_mono (K3 x ⟨m, fun e => k (interior_subset_closure (U1 (.inl e)))⟩) s0 l')
      (AlexanderSpanierDeRhamCochain.small_D (AlexanderSpanierDeRhamCochain.small_of_null (o x k)))⟩

end ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth
