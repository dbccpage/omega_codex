import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.Pol
open Function Topology Filter ArtinAllFields.Cx.Lc

section
variable {k : Type} [NormedField k] [IsUltrametricDist k]

def rounding₂ (x : k) : k := invFun (fun y : k => ‖y‖) ‖x‖

@[simp] theorem norm_round (x : k) : ‖rounding₂ x‖ = ‖x‖ := invFun_eq (f := fun y : k => ‖y‖) ⟨x, rfl⟩
theorem rnd_eq_of_norm_eq {x y : k} (h : ‖x‖ = ‖y‖) : rounding₂ x = rounding₂ y := by rw [rounding₂, h, rounding₂]
@[simp] theorem round_zero₂ : rounding₂ (0 : k) = 0 := by rw [← norm_eq_zero, norm_round, norm_zero]

theorem exists_norm_one_rnd_eq_mul (x : k) : ∃ u : k, ‖u‖ = 1 ∧ rounding₂ x = u * x := by
  obtain rfl | h := eq_or_ne x 0
  exacts [⟨1, by simp⟩, ⟨rounding₂ x / x, by simp [h]⟩]

theorem eventually_rnd_eq {x : k} (h : x ≠ 0) : ∀ᶠ y in 𝓝 x, rounding₂ y = rounding₂ x :=
  ((IsUltrametricDist.isOpen_sphere 0 (norm_ne_zero_iff.2 h)).eventually_mem (by simp)).mono fun y m => rnd_eq_of_norm_eq (by simpa using m)

theorem continuous_round : Continuous (rounding₂ (k := k)) := continuous_iff_continuousAt.2 fun x => by
  obtain rfl | h := eq_or_ne x 0
  · rw [ContinuousAt, round_zero₂, tendsto_zero_iff_norm_tendsto_zero]; simpa using tendsto_norm_zero
  · exact EventuallyEq.continuousAt (eventually_rnd_eq h)

structure IsUnif (ϖ : k) : Prop where
  ne : ϖ ≠ 0
  lt : ∀ x c : k, c ≠ 0 → (‖ϖ * x‖ < ‖c‖ ↔ ‖x‖ ≤ ‖c‖)
end

variable {R Z V : Type} {F : V → Type} [CommRing R] [TopologicalSpace Z] [∀ v, NontriviallyNormedField (F v)]

variable (R Z) in
def schwartzFunctions₂ : Submodule R (Z → R) where
  carrier := {κ | IsSch .univ κ}
  zero_mem' := IsSch.zero
  add_mem' := IsSch.add
  smul_mem' r _ h := IsSch.const_smul h r

variable (Z F) in
structure Lines where
  t : Z → ∀ v, F v
  set : (∀ v, F v) → Z → Z
  cont_t : Continuous t
  cont_set : Continuous (uncurry set)
  t_set : ∀ c z, t (set c z) = c
  set_t : ∀ z, set (t z) z = z
  set_set : ∀ c c' z, set c (set c' z) = set c z

namespace Lines
attribute [simp] t_set set_t set_set
variable (E : Lines Z F) {v w : V} {T : Finset V} {κ : Z → R}

def put (v : V) (c : F v) (z : Z) : Z := E.set (update (E.t z) v c) z
def sc (h : ∀ v, F v) (z : Z) : Z := E.set (h * E.t z) z

theorem cont_at (v) : Continuous (E.t · v) := (continuous_apply v).comp E.cont_t
theorem continuous_uncurry_put (v) : Continuous (uncurry (E.put v)) := E.cont_set.comp₂ (E.cont_t.snd'.update v continuous_fst) continuous_snd

variable (R) in
def A (v : V) (f : F v → F v) : Module.End R (Z → R) := 1 - LinearMap.funLeft R R fun z => E.put v (f (E.t z v)) z

theorem A_apply (f z) : E.A R v f κ z = κ z - κ (E.put v (f (E.t z v)) z) := rfl

theorem A_comm (h : v ≠ w) (f g) : Commute (E.A R v f) (E.A R w g) := LinearMap.ext fun κ => funext fun z => by
  simp [A_apply, put, h, h.symm, update_comm h]; ring

theorem A_comm' (a b) : Commute (E.A R v (a * ·)) (E.A R w (b * ·)) := by
  obtain rfl | h := eq_or_ne v w
  · exact LinearMap.ext fun κ => funext fun z => by simp [A_apply, put, mul_left_comm a]; ring
  · exact E.A_comm h _ _

variable (R) in
def Δ (T : Finset V) (f : ∀ v, F v → F v) : Module.End R (Z → R) := T.noncommProd (fun v => E.A R v (f v)) fun _ _ _ _ h => E.A_comm h _ _

variable (R) in
abbrev δ (T : Finset V) (h : ∀ v, F v) : Module.End R (Z → R) := E.Δ R T fun v x => h v * x

@[simp] theorem Δ_empty (f) : E.Δ R ∅ f = 1 := Finset.noncommProd_empty ..
theorem Δ_insert (h : v ∉ T) (f) : E.Δ R (insert v T) f κ = E.A R v (f v) (E.Δ R T f κ) :=
  LinearMap.congr_fun (Finset.noncommProd_insert_of_notMem _ _ _ _ h) κ
theorem Δ_congr {f g} (h : ∀ v ∈ T, f v = g v) : E.Δ R T f = E.Δ R T g := Finset.noncommProd_congr rfl (fun v m => by rw [h v m]) _
theorem A_Δ (h : v ∉ T) (f g) : E.A R v f (E.Δ R T g κ) = E.Δ R T g (E.A R v f κ) :=
  LinearMap.congr_fun (Finset.noncommProd_commute T _ _ _ fun w m => E.A_comm (ne_of_mem_of_not_mem m h).symm f (g w)).eq κ
theorem A_δ (a h) : E.A R v (a * ·) (E.δ R T h κ) = E.δ R T h (E.A R v (a * ·) κ) :=
  LinearMap.congr_fun (Finset.noncommProd_commute T _ _ _ fun w _ => E.A_comm' a (h w)).eq κ

theorem δ_comm (T' h h') : E.δ R T h (E.δ R T' h' κ) = E.δ R T' h' (E.δ R T h κ) := by
  induction T using Finset.induction with
  | empty => simp [δ]
  | insert v T m ih => rw [E.Δ_insert m, E.Δ_insert m, ih, A_δ]

theorem δ_split [Fintype V] (h h') : E.δ R .univ (T.piecewise h h') κ = E.δ R T h (E.δ R Tᶜ h' κ) := by
  rw [← T.union_compl]
  exact LinearMap.congr_fun ((Finset.noncommProd_union_of_disjoint disjoint_compl_right _ _).trans (congrArg₂ (· * ·)
    (E.Δ_congr (g := fun v x => h v * x) (by simp +contextual)) (E.Δ_congr (g := fun v x => h' v * x) (by simp +contextual)))) κ

theorem Δ_apply (f z) : E.Δ R T f κ z = ∑ T' ∈ T.powerset, (-1) ^ T'.card * κ (E.set (T'.piecewise (fun v => f v (E.t z v)) (E.t z)) z) := by
  induction T using Finset.induction generalizing κ with
  | empty => simp
  | insert v T m ih =>
    rw [E.Δ_insert m, E.A_Δ m, ih, Finset.sum_powerset_insert m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T' h => ?_
    simp [A_apply, put, Finset.notMem_of_mem_powerset_of_notMem h m, Finset.piecewise_insert]; ring

theorem δ_apply (h z) : E.δ R T h κ z = ∑ T' ∈ T.powerset, (-1) ^ T'.card * κ (E.sc (T'.piecewise h 1) z) := by
  rw [Δ_apply]
  refine Finset.sum_congr rfl fun T' _ => congrArg (fun c => _ * κ (E.set c z)) (funext fun v => ?_)
  by_cases m : v ∈ T' <;> simp [m]

variable [∀ v, IsUltrametricDist (F v)]

theorem delta_round {u : ∀ v, F v} (hu : ∀ v, ‖u v‖ = 1) : E.δ R T u (E.Δ R T (fun _ => rounding₂) κ) = E.δ R T u κ := by
  induction T using Finset.induction with
  | empty => simp
  | insert v T m ih =>
    simp only [δ, E.Δ_insert m, ← E.A_Δ m] at ih ⊢
    ext z
    simp [ih, A_apply, put, rnd_eq_of_norm_eq (x := u v * E.t z v) (y := E.t z v) (by simp [hu])]

def Inv (v : V) (κ : Z → R) : Prop := ∀ u, ‖u‖ = 1 → E.A R v (u * ·) κ = 0
def Van (v : V) (κ : Z → R) : Prop := ∀ z, E.t z v = 0 → κ z = 0

theorem van_Δ (m : v ∈ T) {f : ∀ v, F v → F v} (h : f v 0 = 0) : E.Van v (E.Δ R T f κ) := fun z e => by
  rw [← T.insert_erase m, E.Δ_insert (by simp), A_apply, e, h, ← e]; simp [put]

theorem van_δ (k : E.Van v κ) (h) : E.Van v (E.δ R T h κ) := fun z e => by
  rw [δ_apply]; exact Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (k _ (by simp [sc, e]))

theorem bounded (h : κ ∈ schwartzFunctions₂ R Z) (v) : ∃ r, ∀ z, κ z ≠ 0 → ‖E.t z v‖ ≤ r :=
  (IsCompact.exists_bound_of_continuousOn h.2 (E.cont_at v).continuousOn).imp fun _ k z ne => k z (subset_tsupport _ ne)

variable [∀ v, ProperSpace (F v)]

theorem mem_schwartzFunctions_of_isLocallyConstant (h : κ ∈ schwartzFunctions₂ R Z) {κ' : Z → R} (lc : IsLocallyConstant κ') (v r) (k : ∀ z, κ' z ≠ 0 → ‖E.t z v‖ ≤ r ∧ ∃ c, κ (E.put v c z) ≠ 0) :
    κ' ∈ schwartzFunctions₂ R Z := by
  refine ⟨lc, (((isCompact_closedBall 0 r).prod h.2).image (E.continuous_uncurry_put v)).of_isClosed_subset isClosed_closure fun z m => ?_, Set.subset_univ _⟩
  obtain ⟨le, c, ne⟩ := k z ((lc.isOpen_fiber 0).isClosed_compl.closure_subset m)
  exact ⟨(E.t z v, _), ⟨by simpa, subset_tsupport _ ne⟩, by simp [put]⟩

theorem A_mem (h : κ ∈ schwartzFunctions₂ R Z) {f : F v → F v} (c : Continuous f) {a : F v} (ha : a ≠ 0) (e : ∀ x, ‖f x‖ = ‖a * x‖) : E.A R v f κ ∈ schwartzFunctions₂ R Z := by
  obtain ⟨r, b⟩ := E.bounded h v
  refine sub_mem h (E.mem_schwartzFunctions_of_isLocallyConstant h (h.1.comp_continuous ((E.continuous_uncurry_put v).comp₂ (c.comp (E.cont_at v)) continuous_id)) v (r / ‖a‖) fun z ne => ⟨?_, _, ne⟩)
  rw [le_div_iff₀' (norm_pos_iff.2 ha)]
  simpa [put, e] using b _ ne

theorem Δ_mem (h : κ ∈ schwartzFunctions₂ R Z) {f : ∀ v, F v → F v} (c : ∀ v, Continuous (f v)) {a : ∀ v, F v} (ha : ∀ v, a v ≠ 0) (e : ∀ v x, ‖f v x‖ = ‖a v * x‖) :
    E.Δ R T f κ ∈ schwartzFunctions₂ R Z := by
  induction T using Finset.induction with
  | empty => simpa
  | insert v T m ih => rw [E.Δ_insert m]; exact E.A_mem ih (c v) (ha v) (e v)

theorem δ_mem (h : κ ∈ schwartzFunctions₂ R Z) {a : ∀ v, F v} (ha : ∀ v, a v ≠ 0) : E.δ R T a κ ∈ schwartzFunctions₂ R Z := E.Δ_mem h (by fun_prop) ha fun _ _ => rfl

variable {ϖ : ∀ v, F v} (hϖ : ∀ v, IsUnif (ϖ v))
include hϖ

theorem δ_inj (h : κ ∈ schwartzFunctions₂ R Z) (e : E.δ R T ϖ κ = 0) : κ = 0 := by
  induction T using Finset.induction with
  | empty => simpa [δ] using e
  | insert v T m ih =>
    rw [E.Δ_insert m] at e
    have h := E.δ_mem (T := T) h fun v => (hϖ v).ne
    refine ih (funext fun z => ?_)
    simp only [δ] at h ⊢
    generalize E.Δ R T _ κ = κ at h e
    have key (c) : κ (E.put v c z) = κ (E.put v 0 z) := by
      have lim := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ϖ v) (by simpa using (hϖ v).lt 1 1)).mul_const c
      rw [zero_mul] at lim
      obtain ⟨k, hk⟩ := (lim.eventually ((h.1.comp_continuous ((E.continuous_uncurry_put v).uncurry_right z)).eventually_eq 0)).exists
      refine .trans ?_ hk
      clear hk
      induction k with
      | zero => simp
      | succ k ih => exact ih.trans (by simpa [A_apply, put, sub_eq_zero, pow_succ', mul_assoc] using congrFun e (E.put v (ϖ v ^ k * c) z))
    obtain ⟨r, b⟩ := E.bounded h v
    obtain ⟨c, lt⟩ := NormedField.exists_lt_norm (F v) r
    have := b (E.put v c z)
    rw [key, ← key (E.t z v)] at this
    simpa [put, lt.not_ge] using this

theorem inv_of_δ (h : κ ∈ schwartzFunctions₂ R Z) (i : E.Inv v (E.δ R T ϖ κ)) : E.Inv v κ := fun u hu =>
  E.δ_inj hϖ (T := T) (E.A_mem h (by fun_prop) (a := u) (by rintro rfl; simp at hu) fun _ => rfl) (by rw [← A_δ, i u hu])

theorem solve_one (h : κ ∈ schwartzFunctions₂ R Z) (i : E.Inv v κ) (z : E.Van v κ) :
    ∃ κ' ∈ schwartzFunctions₂ R Z, E.A R v (ϖ v * ·) κ' = κ ∧ ∀ w ≠ v, E.Van w κ → E.Van w κ' := by
  obtain ⟨C, hC, all⟩ : ∃ C : Finset (F v), (∀ c ∈ C, c ≠ 0 ∧ rounding₂ c = c) ∧ ∀ z, κ z ≠ 0 → rounding₂ (E.t z v) ∈ C := by
    obtain ⟨C, a, b⟩ := (IsSch.isTest h (s := {0}ᶜ) (by simp)).1.elim_nhds_subcover (fun z => {y | rounding₂ (E.t y v) = rounding₂ (E.t z v)})
      fun y ne => ((E.cont_at v).tendsto y).eventually (eventually_rnd_eq (mt (z y) ne))
    exact ⟨C.image fun z => rounding₂ (E.t z v), Finset.forall_mem_image.2 fun y m =>
      ⟨by rw [← norm_ne_zero_iff, norm_round, norm_ne_zero_iff]; exact mt (z y) (a y m), rnd_eq_of_norm_eq (norm_round _)⟩, fun y ne => by simpa [eq_comm] using b ne⟩
  refine ⟨∑ c ∈ C, fun z => if ‖E.t z v‖ < ‖c‖ then -κ (E.put v c z) else 0, sum_mem fun c _ => ?_, funext fun y => ?_, fun w ne k y e => ?_⟩
  · refine E.mem_schwartzFunctions_of_isLocallyConstant h ?_ v ‖c‖ fun z ne => ⟨(ite_ne_right_iff.1 ne).1.le, c, neg_ne_zero.1 (ite_ne_right_iff.1 ne).2⟩
    convert (LocallyConstant.indicator ⟨_, (h.1.comp_continuous ((E.continuous_uncurry_put v).uncurry_left c)).neg⟩
      ((IsUltrametricDist.isClopen_ball 0 ‖c‖).preimage (E.cont_at v))).2
    simp [Set.indicator]
  · rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl (g := fun c => if rounding₂ (E.t y v) = c then κ y else 0) fun c m => ?_]
    · simpa [not_imp_comm, eq_comm (a := (0 : R))] using all y
    simp only [A_apply, put, t_set, update_self, (hϖ v).lt _ c (hC c m).1, update_idem, set_set]
    by_cases e : rounding₂ (E.t y v) = c
    · obtain ⟨u, hu, k⟩ := exists_norm_one_rnd_eq_mul (E.t y v)
      simpa [← e, put, ← k] using (sub_eq_zero.1 (congrFun (i u hu) y)).symm
    · have : ‖E.t y v‖ ≠ ‖c‖ := fun k => e ((rnd_eq_of_norm_eq k).trans (hC c m).2)
      simp [e, this.le_iff_lt]
  · simp [show ∀ c, κ (E.put v c y) = 0 from fun c => k _ (by simp [put, ne, e])]

theorem solve (h : κ ∈ schwartzFunctions₂ R Z) (k : ∀ v ∈ T, E.Inv v κ ∧ E.Van v κ) : ∃ κ' ∈ schwartzFunctions₂ R Z, E.δ R T ϖ κ' = κ := by
  induction T using Finset.induction generalizing κ with
  | empty => exact ⟨κ, h, by simp [δ]⟩
  | insert v T m ih =>
    rw [Finset.forall_mem_insert] at k
    obtain ⟨κ, h₁, rfl, z⟩ := E.solve_one hϖ h k.1.1 k.1.2
    obtain ⟨κ, h₂, rfl⟩ := ih h₁ fun w hw => ⟨E.inv_of_δ hϖ (T := insert v ∅) h₁ (by rw [E.Δ_insert (by simp)]; simpa using (k.2 w hw).1),
      z w (ne_of_mem_of_not_mem hw m) (k.2 w hw).2⟩
    exact ⟨κ, h₂, E.Δ_insert m _⟩

end Lines
end ArtinAllFields.Zeta.Pol
