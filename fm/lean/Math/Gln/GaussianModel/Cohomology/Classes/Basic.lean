import Gln.GaussianModel.Cohomology.Classes.Defs
import Gln.GaussianModel.Cohomology.Classes.Sheaf.Main
import Gln.GaussianModel.Cohomology.Classes.Sheaf.AdditiveExtension
import Mathlib.Analysis.Normed.Operator.Extend

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Filter CategoryTheory

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {E F G : X.Rep R} {g h : X.G}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {S T : ClassSpace X R →L[ℝ] B}

theorem _root_.RamanujanBound.Variety.Rep.IsSheaf.built (s : E.IsSheaf) (hh : X.Generated h ∨ X.Ample h) (g : X.G) (d : ℕ) :
    ∃ c, E.Built (fun F => F.Syzygy d ∧ F.RegularFrom h g) c :=
  let ⟨_, a, ha, r⟩ := s; let ⟨_, _, b⟩ := exists_built ha hh a g d; ⟨_, b R E r⟩

theorem Fits.cost {p : Seminorm ℝ (Chain X R)} (f : Fits p) : Cost fun (E : X.Rep R) c => E.IsSheaf ∧ p (chain E) ≤ c := by
  refine cost_sizeBound_of_triangle_inequalities (fun E n => ?_) fun E F G s x z => ?_
  · have s := isSheaf_of_null n
    simpa using f.add ((Like.refl E).short n) s s s
  · have e := abs_sub_map_le_sub p (chain F) (chain E + chain G)
    rw [f.add s x (s.isSheaf₂ x z) z, abs_nonpos_iff, sub_eq_zero] at e
    rw [e]
    exact ⟨by simpa using map_sub_le_add p (chain E + chain G) (chain G), map_add_le_add .., by
      simpa [add_comm (p _) (p (chain E))] using map_sub_le_add p (chain E + chain G) (chain E)⟩

@[elab_as_elim] theorem chain_induction {P : Chain X R → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ (E : X.Rep R) (c : ℝ), P (c • chain E)) (x : Chain X R) : P x :=
  Finsupp.induction_linear (motive := P) x zero add fun E c => (congrArg P (Finsupp.smul_single_one E c)).mp (single E c)

theorem bddAbove_fits : BddAbove {p : Seminorm ℝ (Chain X R) | Fits p} := by
  have (x : Chain X R) : ∃ c, ∀ p, Fits p → p x ≤ c := by
    refine chain_induction ⟨0, by simp⟩ (fun x y ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, fun _ f => (map_add_le_add ..).trans (add_le_add (p _ f) (q _ f))⟩) (fun E a => ?_) x
    by_cases s : E.IsSheaf
    · obtain ⟨c, b⟩ := s.built (.inr X.ample_pol) 0 0
      exact ⟨‖a‖ * (1 * c), fun p f => by
        rw [map_smul_eq_mul]; exact mul_le_mul_of_nonneg_left (b.cost f.cost zero_le_one fun _ s h => ⟨s, by simpa using f.le h.2⟩).2 (norm_nonneg a)⟩
    · exact ⟨0, fun p f => by rw [map_smul_eq_mul, f.junk s, mul_zero]⟩
  choose c h using this
  exact Seminorm.bddAbove_iff.2 ⟨c, Set.forall_mem_image.2 fun p f x => h x p f⟩

theorem Fits.le_norm {p : Seminorm ℝ (Chain X R)} (f : Fits p) (x : Chain X R) : p x ≤ ‖incl X R x‖ :=
  (le_csSup bddAbove_fits f x).trans_eq ((incl X R).norm_map x).symm

theorem norm_incl_le {x : Chain X R} {c : ℝ} (h : ∀ p, Fits p → p x ≤ c) : ‖incl X R x‖ ≤ c :=
  have : Nonempty {p : Seminorm ℝ (Chain X R) | Fits p} := ⟨0, fun _ => rfl, fun _ => size_nonneg _, fun _ _ _ _ => rfl⟩
  ((incl X R).norm_map x).trans_le ((Seminorm.sSup_apply bddAbove_fits).trans_le (ciSup_le fun p => h p p.2))

theorem cl_def (E : X.Rep R) : E.cl = incl X R (chain E) := by unfold cl; rfl

theorem cl_of_not (h : ¬E.IsSheaf) : E.cl = 0 := norm_le_zero_iff.1 (cl_def E ▸ norm_incl_le fun _ f => (f.junk h).le)

theorem additive_cl : Rep.Additive (cl : X.Rep R → ClassSpace X R) := fun _ _ _ s x y z => by
  simpa only [cl_def, map_sub, map_add, norm_le_zero_iff, sub_eq_zero] using norm_incl_le fun _ f => (f.add s x y z).le

theorem _root_.RamanujanBound.Variety.Rep.Short.cl (s : E.Short F G) (a : E.IsSheaf) (b : G.IsSheaf) : F.cl = E.cl + G.cl := additive_cl s a (s.isSheaf₂ a b) b

theorem _root_.RamanujanBound.Variety.Rep.Like.cl (e : E.Like F) : E.cl = F.cl :=
  (em _).elim (additive_cl.like e) fun n => (cl_of_not n).trans (cl_of_not (mt e.symm.isSheaf n)).symm

theorem cl_of_null (h : X.Null E) : E.cl = 0 := additive_cl.null h
theorem cl_prod (a : E.IsSheaf) (b : F.IsSheaf) : (E.prod F).cl = E.cl + F.cl := (short_prod E F).cl a b
theorem cl_pi {ι : Type} [Fintype ι] {L : ι → X.Rep R} (s : ∀ i, (L i).IsSheaf) : (Rep.pi L).cl = ∑ i, (L i).cl := additive_cl.pi s
theorem norm_cl_le (r : E.Standard) : ‖E.cl‖ ≤ E.size := cl_def E ▸ norm_incl_le fun _ f => f.le r

omit [NormedSpace ℝ B] in
theorem _root_.RamanujanBound.Variety.Rep.Built.norm_le {P : X.Rep R → Prop} {μ : X.Rep R → B} {c C : ℝ} (b : E.Built P C) (a : Rep.Additive μ) (h0 : 0 ≤ c)
    (H : ∀ F, P F → ‖μ F‖ ≤ c * F.size) : ‖μ E‖ ≤ c * C := by
  refine (b.cost (cost_sizeBound_of_triangle_inequalities (ν := (‖μ ·‖)) (fun _ n => norm_eq_zero.2 (a.null n)) fun E F G s x z => ?_) h0 fun F s p => ⟨s, H F p⟩).2
  simp only [a s x (s.isSheaf₂ x z) z]
  exact ⟨norm_le_add_norm_add .., norm_add_le .., by simpa only [add_comm] using norm_le_add_norm_add (μ G) (μ E)⟩

theorem exists_norm_cl_le (hh : X.Ample h) (g : X.G) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
    E.RegularFrom h g → ‖E.cl‖ ≤ C * E.size := by
  obtain ⟨C, h0, H⟩ := exists_built hh (.inr X.ample_pol) g 0 0
  exact ⟨C, h0, fun R _ _ _ _ E r => by simpa using (H R E r).norm_le additive_cl zero_le_one fun _ p => by simpa using norm_cl_le p.2⟩

theorem norm_chain_le (L : Chain X R →ₗ[ℝ] B) {μ : X.Rep R → B} (a : Rep.Additive μ) (junk : ∀ E : X.Rep R, ¬E.IsSheaf → L (chain E) = 0)
    (e : ∀ E : X.Rep R, E.IsSheaf → L (chain E) = μ E) {C : ℝ} (h0 : 0 ≤ C) (b : ∀ E : X.Rep R, E.Standard → ‖μ E‖ ≤ C * E.size) (x : Chain X R) :
    ‖L x‖ ≤ C * ‖incl X R x‖ := by
  refine ge_of_tendsto (x := nhdsWithin C (.Ioi C)) ((tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun D l => ?_)
  have pos : 0 < D := h0.trans_lt l
  have val (x : Chain X R) : (normSeminorm ℝ B).comp (D⁻¹ • L) x = D⁻¹ * ‖L x‖ := by simp [norm_smul, pos.le]
  refine (inv_mul_le_iff₀ pos).1 (val x ▸ Fits.le_norm ⟨fun n => ?_, fun r => ?_, fun s x y z => ?_⟩ x) <;> rw [val]
  · simp [junk _ n]
  · rw [inv_mul_le_iff₀ pos, e _ (r.isSheaf X.ample_pol)]
    exact (b _ r).trans (mul_le_mul_of_nonneg_right (le_of_lt l) (size_nonneg _))
  · simp [e, x, y, z, a s x y z]

theorem dense_incl : DenseRange (incl X R) := (hull X R).dense

theorem exists_lift [CompleteSpace B] {μ : X.Rep R → B} (a : Rep.Additive μ) {C : ℝ} (h0 : 0 ≤ C) (b : ∀ E : X.Rep R, E.Standard → ‖μ E‖ ≤ C * E.size) :
    ∃ T : ClassSpace X R →L[ℝ] B, (∀ x, ‖T x‖ ≤ C * ‖x‖) ∧ ∀ E : X.Rep R, E.IsSheaf → T E.cl = μ E := by
  classical
  obtain ⟨L, e⟩ : ∃ L : Chain X R →ₗ[ℝ] B, ∀ E, L (chain E) = if E.IsSheaf then μ E else 0 :=
    ⟨Finsupp.linearCombination ℝ fun E : X.Rep R => if E.IsSheaf then μ E else 0, fun E => (Finsupp.linearCombination_single ..).trans (one_smul ..)⟩
  have le := norm_chain_le L a (by simp +contextual [e]) (by simp +contextual [e]) h0 b
  exact ⟨L.extendOfNorm (incl X R).toLinearMap, L.norm_extendOfNorm_apply_le dense_incl C le, fun E s =>
    cl_def E ▸ (L.extendOfNorm_eq (e := (incl X R).toLinearMap) dense_incl ⟨C, le⟩ _).trans (by simp [e, s])⟩

theorem additive_apply (T : ClassSpace X R →L[ℝ] B) : Rep.Additive fun E : X.Rep R => T E.cl := fun _ _ _ s x _ z => by simp only [s.cl x z, map_add]

theorem norm_le_of_standard {C : ℝ} (h0 : 0 ≤ C) (b : ∀ E : X.Rep R, E.Standard → ‖T E.cl‖ ≤ C * E.size) (x : ClassSpace X R) : ‖T x‖ ≤ C * ‖x‖ :=
  dense_incl.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) (norm_chain_le (T.toLinearMap ∘ₗ (incl X R).toLinearMap) (additive_apply T)
    (fun E n => by simp [← cl_def, cl_of_not n]) (by simp [cl_def]) h0 b)

theorem exists_lift_regular [CompleteSpace B] {μ : X.Rep R → B} (hh : X.Generated h ∨ X.Ample h)
    (a : AdditiveOn (fun E => E.IsSheaf ∧ E.RegularFrom h g) μ) {h' g' : X.G} (hh' : X.Ample h') {C : ℝ}
    (b : ∀ E : X.Rep R, E.RegularFrom h g → E.RegularFrom h' g' → ‖μ E‖ ≤ C * E.size) :
    ∃ T : ClassSpace X R →L[ℝ] B, ∀ E : X.Rep R, E.IsSheaf ∧ E.RegularFrom h g → T E.cl = μ E := by
  obtain ⟨ν, a, e⟩ := a.extend hh
  obtain ⟨n, x, y⟩ := ((eventually_regularFrom X.ample_pol X.ample_pol hh 0 g).and (eventually_regularFrom X.ample_pol X.ample_pol (.inr hh') 0 g')).exists
  obtain ⟨D, h0, H⟩ := exists_built X.ample_pol (.inr X.ample_pol) 0 (0 + -(n • X.pol)) 0
  refine (exists_lift a (C := |C| * D) (by positivity) fun E r => ?_).imp fun T t E p => (t.2 E p.1).trans (e E p)
  refine ((H R E r).norm_le a (abs_nonneg C) fun F p => ?_).trans_eq (mul_assoc ..).symm
  have x : F.RegularFrom h g := by simpa using x R _ (regularFrom_twist.2 p.2)
  rw [e F ⟨p.1, x⟩]
  exact (b F x (by simpa using y R _ (regularFrom_twist.2 p.2))).trans (mul_le_mul_of_nonneg_right (le_abs_self C) F.size_nonneg)

universe u in
theorem exists_norm_le (hh : X.Ample h) (g : X.G) (d : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R]
    (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] (T : ClassSpace X R →L[ℝ] B), ∀ c ≥ (0 : ℝ),
      (∀ E : X.Rep R, E.Syzygy d → E.RegularFrom h g → ‖T E.cl‖ ≤ c * E.size) → ∀ x, ‖T x‖ ≤ C * c * ‖x‖ := by
  obtain ⟨C, h0, H⟩ := exists_built X.ample_pol (.inr hh) 0 g d
  exact ⟨C, h0, fun R _ _ _ _ B _ _ T c c0 b => norm_le_of_standard (by positivity) fun E r =>
    ((H R E r).norm_le (additive_apply T) c0 fun F p => b F p.1 p.2).trans_eq (by ring)⟩

theorem cost_subadditiveBound_mem_submodule (A : Submodule ℝ (ClassSpace X R)) : Cost fun (E : X.Rep R) _ => E.IsSheaf ∧ E.cl ∈ A where
  left s a b _ := ⟨s.isSheaf₁ a.1 b.1, (add_mem_cancel_right b.2).1 (s.cl (s.isSheaf₁ a.1 b.1) b.1 ▸ a.2)⟩
  middle s a b _ := ⟨s.isSheaf₂ a.1 b.1, s.cl a.1 b.1 ▸ add_mem a.2 b.2⟩
  right s a b _ := ⟨s.isSheaf₃ a.1 b.1, (add_mem_cancel_left a.2).1 (s.cl a.1 (s.isSheaf₃ a.1 b.1) ▸ b.2)⟩
  null n := ⟨isSheaf_of_null n, cl_of_null n ▸ zero_mem _⟩

theorem cl_mem {A : Submodule ℝ (ClassSpace X R)} (hh : X.Generated h ∨ X.Ample h) (g : X.G) (d : ℕ)
    (H : ∀ E : X.Rep R, E.Syzygy d → E.RegularFrom h g → E.cl ∈ A) (E : X.Rep R) : E.cl ∈ A :=
  (em E.IsSheaf).elim (fun s => ((s.built hh g d).choose_spec.cost (cost_subadditiveBound_mem_submodule A) le_rfl fun F s p => ⟨s, H F p.1 p.2⟩).2) fun n => cl_of_not n ▸ zero_mem _

theorem incl_mem {A : Submodule ℝ (ClassSpace X R)} (H : ∀ E : X.Rep R, E.cl ∈ A) : ∀ x, incl X R x ∈ A :=
  chain_induction (by simp) (by simp +contextual [add_mem]) fun E c => by simpa [cl_def] using A.smul_mem c (H E)

theorem mem_of_cl {A : Submodule ℝ (ClassSpace X R)} (c : IsClosed (A : Set (ClassSpace X R))) (H : ∀ E : X.Rep R, E.cl ∈ A) (x : ClassSpace X R) : x ∈ A :=
  dense_incl.induction_on x c (incl_mem H)

theorem exists_seminorm {V : Type*} [AddCommGroup V] [Module ℝ V] (P : V → ℝ → Prop) (pos : ∀ {x r}, P x r → 0 ≤ r) (zero : P 0 0) (all : ∀ x, ∃ r, P x r)
    (add : ∀ {x y r s}, P x r → P y s → P (x + y) (r + s)) (smul : ∀ {x r} (c : ℝ), P x r → P (c • x) (|c| * r)) :
    ∃ p : Seminorm ℝ V, (∀ {x r}, P x r → p x ≤ r) ∧ ∀ {x t}, p x < t → ∃ r < t, P x r := by
  have (x : V) : Nonempty {r // P x r} := nonempty_subtype.2 (all x)
  have le {x r} (h : P x r) : ⨅ r : {r // P x r}, r.1 ≤ r := ciInf_le (f := fun r : {r // P x r} => r.1) ⟨0, Set.forall_mem_range.2 fun r => pos r.2⟩ ⟨r, h⟩
  refine ⟨.ofSMulLE (fun x => ⨅ r : {r // P x r}, r.1) (le_antisymm (le zero) (le_ciInf fun r => pos r.2))
    (fun x y => le_ciInf_add_ciInf fun a b => le (add a.2 b.2)) fun c x => ?_, le, fun l => let ⟨r, l⟩ := exists_lt_of_ciInf_lt l; ⟨r.1, l, r.2⟩⟩
  rw [Real.mul_iInf_of_nonneg (norm_nonneg c)]
  exact le_ciInf fun a => le (smul c a.2)

def Combines {ι : Type*} (P : ι → Prop) (v : ι → B) (w : ι → ℝ) (x : B) (r : ℝ) : Prop :=
  ∃ c : ι →₀ ℝ, (∀ i ∈ c.support, P i) ∧ (c.sum fun i a => a • v i) = x ∧ (c.sum fun i a => |a| * w i) ≤ r

namespace Combines
variable {ι : Type*} {P : ι → Prop} {v : ι → B} {w : ι → ℝ} {x y : B} {r s : ℝ}

theorem zero (z : x = 0) : Combines P v w x 0 := ⟨0, by simp [z]⟩
theorem of {i : ι} (p : P i) : Combines P v w (v i) (w i) := ⟨.single i 1, by simp [p]⟩

theorem smul (c : ℝ) : Combines P v w x r → Combines P v w (c • x) (|c| * r) := fun ⟨a, p, e, l⟩ =>
  ⟨c • a, fun i m => p i (Finsupp.support_smul m), by simp [← e, Finsupp.sum_smul_index, Finsupp.smul_sum, mul_smul],
    by simpa [Finsupp.sum_smul_index, Finsupp.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left l (abs_nonneg c)⟩

theorem add (pos : ∀ i, 0 ≤ w i) : Combines P v w x r → Combines P v w y s → Combines P v w (x + y) (r + s) := by
  classical
  rintro ⟨a, p, rfl, l⟩ ⟨b, q, rfl, m⟩
  refine ⟨a + b, fun i h => (Finset.mem_union.1 (Finsupp.support_add h)).elim (p i) (q i), Finsupp.sum_add_index' (by simp) (by simp [add_smul]),
    le_trans ?_ (add_le_add l m)⟩
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_add, Finsupp.sum_of_support_subset a (Finset.subset_union_left (s₂ := b.support)),
    Finsupp.sum_of_support_subset b (Finset.subset_union_right (s₁ := a.support)), ← Finset.sum_add_distrib]
  · exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (abs_add_le ..) (pos i)).trans_eq (add_mul ..)
  all_goals simp

end Combines

theorem exists_approx (x : ClassSpace X R) {ε : ℝ} (hε : 0 < ε) : ∃ c : X.Rep R →₀ ℝ, (∀ E ∈ c.support, E.Standard) ∧
    ‖x - c.sum fun E a => a • E.cl‖ < ε ∧ (c.sum fun E a => |a| * E.size) < ‖x‖ + ε := by
  let A : Submodule ℝ (ClassSpace X R) := ⟨⟨⟨{x | ∃ r, Combines (ι := X.Rep R) (·.Standard) (·.cl) (·.size) x r}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add size_nonneg b⟩⟩, _, .zero rfl⟩,
    fun c _ ⟨_, a⟩ => ⟨_, a.smul c⟩⟩
  obtain ⟨p, le, lt⟩ := exists_seminorm (fun x => Combines (ι := X.Rep R) (·.Standard) (·.cl) (·.size) (incl X R x))
    (fun ⟨_, _, _, l⟩ => (Finset.sum_nonneg fun E _ => mul_nonneg (abs_nonneg _) (size_nonneg E)).trans l) (.zero (map_zero _))
    (incl_mem (A := A) (cl_mem (.inr X.ample_pol) 0 0 fun E _ r => ⟨_, .of (i := E) r⟩))
    (fun a b => by rw [map_add]; exact a.add size_nonneg b) fun c a => by rw [map_smul]; exact a.smul c
  have zero {x : Chain X R} (z : incl X R x = 0) : p x = 0 := (le (.zero z)).antisymm (apply_nonneg p x)
  have fits : Fits p := ⟨fun n => zero (by rw [← cl_def, cl_of_not n]), fun {E} r => le (by rw [← cl_def]; exact .of (i := E) r),
    fun s x _ z => zero (by simp only [map_sub, map_add, ← cl_def, s.cl x z, sub_self])⟩
  obtain ⟨y, d⟩ := dense_incl.exists_dist_lt x hε
  rw [dist_eq_norm] at d
  obtain ⟨r, l, c, std, e, b⟩ := lt ((fits.le_norm y).trans_lt (show _ < ‖x‖ + ε by linarith [norm_le_insert x (incl X R y)]))
  exact ⟨c, std, by rwa [e], b.trans_lt l⟩

theorem mem_of_twist {A : Submodule ℝ (ClassSpace X R)} (c : IsClosed (A : Set (ClassSpace X R))) (hh : X.Ample h) (d : ℕ)
    (H : ∀ E : X.Rep R, E.Syzygy d → ∀ᶠ n : ℕ in atTop, (E.twist (n • h)).cl ∈ A) (x : ClassSpace X R) : x ∈ A := by
  refine mem_of_cl c (cl_mem (.inr hh) 0 d fun E s _ => ?_) x
  obtain ⟨m, w, S, pos, e⟩ := hh.exists_system'
  obtain ⟨n, H⟩ := eventually_atTop.1 (H E s)
  refine ((cost_subadditiveBound_mem_submodule A).untwist (E := E) (n := n) S le_rfl fun j _ => ⟨s.isSheaf.twist _, ?_⟩).2
  rw [e, smul_smul]
  exact H _ (le_mul_of_le_of_one_le (by omega) (by omega))

theorem ext_twist (hh : X.Ample h) (d : ℕ) (H : ∀ E : X.Rep R, E.Syzygy d → ∀ᶠ n : ℕ in atTop, S (E.twist (n • h)).cl = T (E.twist (n • h)).cl) :
    S = T := ContinuousLinearMap.ext (mem_of_twist (A := S.toLinearMap.eqLocus T.toLinearMap) (isClosed_eq S.continuous T.continuous) hh d H)

theorem ext_regular (hh : X.Generated h ∨ X.Ample h) (g : X.G) (d : ℕ) (H : ∀ E : X.Rep R, E.Syzygy d → E.RegularFrom h g → S E.cl = T E.cl) :
    S = T := ContinuousLinearMap.ext (mem_of_cl (A := S.toLinearMap.eqLocus T.toLinearMap) (isClosed_eq S.continuous T.continuous) (cl_mem hh g d H))

theorem ext_syzygy (d : ℕ) (H : ∀ E : X.Rep R, E.Syzygy d → S E.cl = T E.cl) : S = T := ext_regular (.inr X.ample_pol) 0 d fun E s _ => H E s
theorem ext_sheaf (H : ∀ E : X.Rep R, E.IsSheaf → S E.cl = T E.cl) : S = T := ext_syzygy 0 H

theorem exists_twist (g : X.G) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
    E.Standard → ‖(E.twist g).cl‖ ≤ C * E.size := by
  obtain ⟨C, c0, a⟩ := exists_norm_cl_le X.ample_pol (-g)
  obtain ⟨D, d0, b⟩ := exists_size_twist_le g
  exact ⟨C * D, by positivity, fun R _ _ _ _ E r => (a R _ (by simpa)).trans (by rw [mul_assoc]; gcongr; exact b R E (r.isSheaf X.ample_pol))⟩

@[simp] theorem twist_cl (g : X.G) (E : X.Rep R) : twist g E.cl = (E.twist g).cl := by
  obtain ⟨C, h0, H⟩ := exists_twist g
  by_cases s : E.IsSheaf
  · exact lift_cl ((exists_lift (fun _ _ _ s x _ z => (s.twist g).cl (x.twist g) (z.twist g)) h0 (H R)).imp fun _ => And.right) s
  · rw [cl_of_not s, cl_of_not (mt isSheaf_twist.1 s), map_zero]

@[simp] theorem twist_zero (x : ClassSpace X R) : twist 0 x = x :=
  congr($(ext_sheaf (S := twist 0) (T := .id ℝ (ClassSpace X R)) fun E _ => (twist_cl ..).trans (E.like_twist_zero rfl).cl) x)

@[simp] theorem twist_twist (g h : X.G) (x : ClassSpace X R) : twist g (twist h x) = twist (g + h) x :=
  congr($(ext_sheaf (R := R) (S := twist g ∘L twist h) (T := twist (g + h)) fun E _ => by simpa using (E.like_twist h g _ (add_comm ..)).cl) x)

theorem exists_norm_twist_le (g : X.G) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (x : ClassSpace X R),
    ‖twist g x‖ ≤ C * ‖x‖ :=
  let ⟨C, h0, b⟩ := exists_twist g; ⟨C, h0, fun R _ _ _ _ => norm_le_of_standard h0 (by simpa using b R)⟩

theorem abs_chi_le_size (E : X.Rep R) (r : E.Standard) : ‖E.chi 0‖ ≤ 1 * E.size := by
  obtain z | pos := X.width.eq_zero_or_pos
  · simp [Rep.chi, z, E.size_nonneg]
  · simpa [r.fine.chi, r.fine.total, abs_of_nonneg (E.dimH_nonneg 0 0)] using E.total_le_size pos

theorem chi_cl (s : E.IsSheaf) : chi E.cl = E.chi 0 := lift_cl ((exists_lift (additive_chi 0) zero_le_one abs_chi_le_size).imp fun _ => And.right) s
theorem chi_twist_cl (s : E.IsSheaf) (g : X.G) : chi (twist g E.cl) = E.chi g := by simp [chi_cl (s.twist g)]

theorem abs_chi_le (x : ClassSpace X R) : |chi x| ≤ ‖x‖ := by
  simpa using norm_le_of_standard (T := chi) zero_le_one (fun E r => chi_cl (r.isSheaf X.ample_pol) ▸ abs_chi_le_size E r) x

end GaussianCohomology.ClassSpace
