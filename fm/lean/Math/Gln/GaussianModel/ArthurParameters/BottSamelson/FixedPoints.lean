import Gln.GaussianModel.ArthurParameters.BottSamelson.Chart
import Gln.GaussianModel.ArthurParameters.BottSamelson.LefschetzFormula
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Basic

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound Variety
open scoped MatrixGroups
variable {k K R P P' I : Type} [Field k] [Field K] [Algebra k K] [CommRing R] [AddCommGroup P] [AddCommGroup P'] {T : Tower k P} {d j : ℕ} {e e' : ℕ → Bool}

namespace Tower
variable (T)

theorem weight_congr (h : ∀ j < d, e j = e' j) : T.weight e d = T.weight e' d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.forall_lt_succ_right] at h; simp only [weight, ih h.1, h.2]

theorem weight_chartDeg (l : j < d) : T.weight e d (chartDeg e T.γ j) = if e j then -T.weight e j (T.slope j) else T.weight e j (T.slope j) := by
  rw [← T.weight_of_le e l.le fun _ => T.slope_eq_zero, ← sub_zero (T.weight e d (chartDeg ..)), ← T.weight_unit e l]
  cases h : e j <;> simp [chartDeg, degrees, h]

theorem weight_chartDeg_of_ne (l : j < d) (ne : e j ≠ e' j) : T.weight e' d (chartDeg e T.γ j) = 0 := by
  rw [← T.weight_unit e' l, chartDeg]; grind

theorem exists_scale {m : Gal R} (h : IsNormal d e m) : ∃ χ c, ∀ j < d, scale (fun j a => plain P d (T.γ j a)) χ (chart e c) j = m j := by
  have (j) (l : j < d) : ∃ z : Rˣ, z = if e j then -m j 1 0 else m j 0 0 := by
    have := h j l; have := SL2.det_eq (m j)
    split_ifs at *; exacts [IsUnit.of_mul_eq_one (m j 0 1) (by grind only), IsUnit.of_mul_eq_one (m j 1 1) (by grind only)]
  choose! z unit using this
  have (i) (l : i ≤ d) : ∃ χ : AddChar (Fin d → ℤ) R, ∀ j < i, χ (plain P d (T.γ j (if e j then 1 else 0))) = z j := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨χ, p⟩ := ih (by omega)
      obtain ⟨u, q⟩ := χ.val_isUnit (plain P d (T.γ i (if e i then 1 else 0)))
      have (j) (k : j ≤ i) (a) : plain P d (T.γ j a) ⟨i, l⟩ = if i = j then 1 else 0 := by fin_cases a <;> simp [plain, degrees, T.slope_eq_zero k, Pi.single_apply]
      obtain ⟨ψ, r⟩ : ∃ ψ : AddChar (Fin d → ℤ) R, ∀ g, ψ g = ((u⁻¹ * z i) ^ g ⟨i, l⟩).1 := ⟨⟨fun g => ((u⁻¹ * z i) ^ g ⟨i, l⟩).1, by simp, by simp [zpow_add]⟩, fun _ => rfl⟩
      exact ⟨χ * ψ, Nat.forall_lt_succ_right.2 ⟨fun j k => by simp [r, p j k, this j k.le, k.ne'], by simp [r, this i le_rfl, ← q]⟩⟩
  obtain ⟨χ, p⟩ := this d le_rfl
  refine ⟨χ, fun j => χ (-plain P d (chartDeg e T.γ j)) * m j (if e j then 0 else 1) 0, fun j l => ?_⟩
  have inv (a) : χ (plain P d (T.γ j a)) * χ (-plain P d (T.γ j a)) = 1 := by simp [← χ.map_add_eq_mul]
  have p := (p j l).trans (unit j l); have h := h j l; have := SL2.det_eq (m j); have := inv 0; have := inv 1
  cases f : e j <;> simp [f] at p h <;> apply SL2.ext <;> simp [scale, chart, chartDeg, f] <;> grind only

variable (d) in
def Isolates (ξ : P →+ ℤ) : Prop := ∀ e, ∀ j < d, ξ (T.weight e j (T.slope j)) ≠ 0

variable {T} in
theorem Isolates.exists_chart {ξ} (h : T.Isolates d ξ) (m : Gal K) : ∃ e c χ, T.Same d (scale (fun j a => plain P d (T.γ j a)) χ (chart e c)) m ∧
    ∀ j < d, c j ≠ 0 → 0 < ξ (T.weight e d (chartDeg e T.γ j)) := by
  suffices ∃ e n, T.Same d m n ∧ ∀ j < d, n j (if e j then 1 else 0) 1 = 0 ∧ (n j (if e j then 0 else 1) 0 ≠ 0 → 0 < ξ (T.weight e d (chartDeg e T.γ j))) by
    obtain ⟨e, n, same, p⟩ := this
    obtain ⟨χ, c, f⟩ := T.exists_scale fun j l => (p j l).1
    exact ⟨e, c, χ, (Same.of_eq f).trans same.symm, fun j l ne => (p j l).2 (by rw [← f j l]; cases h : e j <;> simp [chart, h, ne, (χ.val_isUnit _).ne_zero])⟩
  induction d with
  | zero => exact ⟨default, m, fun _ => nofun, fun _ => nofun⟩
  | succ d ih =>
    obtain ⟨e, n, same, p⟩ := ih fun e j l => h e j (by omega)
    obtain ⟨a, f⟩ : ∃ a, SL2.upper (-T.coef d m n) * m d = a := ⟨_, rfl⟩
    obtain ⟨b, ne, pos⟩ : ∃ b : Bool, a (if b then 1 else 0) 0 ≠ 0 ∧ (a (if b then 0 else 1) 0 ≠ 0 → 0 < ξ (if b then -T.weight e d (T.slope d) else T.weight e d (T.slope d))) := by
      have := SL2.det_eq a; have := h e d d.lt_succ_self
      simp; grind only
    let l := Function.update n d (a * SL2.upper (-(a (if b then 1 else 0) 1 / a (if b then 1 else 0) 0)))
    have eq (i) (k : i < d) : n i = l i := (Function.update_of_ne k.ne _ _).symm
    have past {j} (k : j ≤ d) : T.weight (Function.update e d b) j = T.weight e j := T.weight_congr fun i l => Function.update_of_ne (by omega) _ _
    refine ⟨Function.update e d b, l, Nat.forall_lt_succ_right.2 ⟨same.trans (.of_eq eq), ?_⟩, Nat.forall_lt_succ_right.2 ⟨fun j k => ?_, ?_⟩⟩
    · rw [T.cocycle same (Same.of_eq eq), T.coef_eq_zero eq]
      simp only [l, ← f, Function.update_self, SL2.mul_apply]; simp
    · simpa only [← eq j k, T.weight_chartDeg k, T.weight_chartDeg (k.trans d.lt_succ_self), past k.le, Function.update_of_ne k.ne] using p j k
    · simp only [l, T.weight_chartDeg d.lt_succ_self, past le_rfl, Function.update_self, SL2.mul_apply]
      exact ⟨by simp [mul_div_cancel₀ _ ne], by simpa using pos⟩

namespace Model
variable {T} (M : T.Model d) [DecidableEq P'] [IsAddTorsionFree P'] (ρ : P →+ P') {J : Finset ℕ}

def action : Action P' M.X where
  part := M.deg ((plain P d).prod (ρ.comp (.snd _ _)))
  graded := (M.variety ((plain P d).prod (ρ.comp (.snd _ _)))).graded
  part_le _ _ := forms_comp (AddMonoidHom.fst (Fin d → ℤ) P')
  irr_homog := (M.variety ((plain P d).prod (ρ.comp (.snd _ _)))).irr_homog

theorem mem_part {f : M.A} {g} (h : f.1 ∈ forms k T.γ g) : f ∈ (M.action ρ).part (plain P d g, ρ g.2) := forms_comp ((plain P d).prod (ρ.comp (.snd _ _))) h

variable (P d) in
def extend : (Fin d → ℤ) →+ (ℕ → ℤ) × P := .mk' (fun g => (fun j => if h : j < d then g ⟨j, h⟩ else 0, 0)) fun _ _ => by ext <;> simp; split_ifs <;> rfl

variable (T d e) in
def subWeight : (Fin d → ℤ) × P' →+ P' := (ρ.comp ((T.weight e d).comp (extend P d))).coprod (.id _)

omit [DecidableEq P'] [IsAddTorsionFree P'] in
theorem subWeight_mk (p) : subWeight T d e ρ (0, p) = p := by simp [subWeight]

omit [DecidableEq P'] [IsAddTorsionFree P'] in
theorem subWeight_plain (g) : subWeight T d e ρ (plain P d g, ρ g.2) = ρ (T.weight e d g) := by
  have (d) (g : (ℕ → ℤ) × P) (z : ∀ i < d, g.1 i = 0) : T.weight e d g = g.2 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Nat.forall_lt_succ_right] at z; simpa [weight, z.2] using ih z.1
  have := this d (g - extend P d (plain P d g)) (by simp +contextual [extend, plain])
  rw [map_sub, sub_eq_iff_eq_add'] at this
  simp [this, subWeight, extend]

variable [Fintype I] {ρ} {ξ : P' →+ ℤ} (iso : T.Isolates d (ξ.comp ρ)) {ε : I → ℕ → Bool} (all : ∀ e : ℕ → Bool, ∃! i, ∀ j < d, ε i j = e j)

def fixed : (M.action ρ).Fixed I where
  v i := M.coords (chart (ε i) 0)
  wt i := subWeight T d (ε i) ρ
  wt_mk _ := subWeight_mk ρ
  wt_eq_zero {i} _ _ m ne := by
    obtain ⟨g, rfl, f, p, q⟩ := M.exists_fine _ m (RingHom.ker (M.coords (chart (ε i) (0 : ℕ → k))).eval).toAddSubmonoid ne
    exact (subWeight_plain ρ g).trans (by rw [T.weight_eq_zero _ (M.le f.2) p q, map_zero])
  injective i i' h := (all (ε i')).unique (fun j l => by_contra fun ne => iso (ε i) j l <| by
    have := congr(ξ $((subWeight_plain ρ (chartDeg (ε i) T.γ j)).symm.trans ((DFunLike.congr_fun h _).trans (subWeight_plain ρ _))))
    rw [T.weight_chartDeg l, T.weight_chartDeg_of_ne l ne] at this
    split_ifs at this <;> simpa using this) fun _ _ => rfl
  limit y := by
    obtain ⟨m, v⟩ := M.coords_surjective ((M.action ρ).point y).coords
    obtain ⟨e, c, χ, same, pos⟩ := iso.exists_chart m
    obtain ⟨i, eq, -⟩ := all e
    refine ⟨i, fun g (a : M.A) mem z => ?_⟩
    have : value (chart e 0) a.1 = value (chart e c) a.1 := by_contra fun ne => by
      obtain ⟨g, rfl, f, p, q⟩ := M.exists_fine _ mem (AlgHom.equalizer (M.coords (chart e 0)).eval (M.coords (chart e c)).eval).toAddSubmonoid ne
      exact q ((T.value_limit e (M.le f.2) p _ pos).2.trans (ite_eq_left (congr(ξ $((subWeight_plain ρ g).symm.trans
        (by rw [subWeight, ← T.weight_congr eq]; exact z))).trans ξ.map_zero)))
    refine Ideal.algebraMap_residueField_eq_zero.symm.trans ((Eq.congr_left congr(($v).eval a).symm).trans (show value m a.1 = 0 ↔ value (chart (ε i) (0 : ℕ → k)) a.1 = 0 from ?_))
    rw [← M.le a.2 _ _ _ same, show value (scale _ χ _) a.1 = _ from (M.action ρ).part_le _ mem _ χ _, (χ.val_isUnit _).mul_right_eq_zero,
      ← map_eq_zero (Algebra.ofId k ((M.action ρ).point y).ideal.ResidueField), map_value, map_chart]
    exact (this.symm.trans (M.le a.2 _ _ _ (.of_eq fun j l => by simp [chart, eq j l]))).congr_left

variable [UniqueSums P]

variable (ρ e J) in
def stackFace : (M.action ρ).stack.Point := (M.action ρ).forget.pt (M.face e J)

omit [UniqueSums P] in
theorem value_part {f : M.A} {g} (h : f ∈ (M.action ρ).part g) [Algebra k R] (χ : AddChar P' R) (c) :
    value (chart e fun j => χ (ρ (T.weight e d (chartDeg e T.γ j))) * c j) f.1 = χ (subWeight T d e ρ g) * value (chart e c) f.1 := by_contra fun ne => by
  obtain ⟨g, rfl, f, p, q⟩ := M.exists_fine _ h ⟨⟨{f | value (chart e fun j => χ (ρ (T.weight e d (chartDeg e T.γ j))) * c j) f.1 =
    χ (subWeight T d e ρ g) * value (chart e c) f.1}, by simp +contextual [mul_add]⟩, by simp⟩ ne
  exact q ((T.value_chart e (M.le f.2) p (χ.compAddMonoidHom ρ) c).trans (congrArg (χ · * _) (subWeight_plain ρ g)).symm)

theorem point_stackFace : (M.action ρ).point (M.stackFace e ρ J) = M.face e J := by
  refine le_antisymm (Ideal.toIdeal_homogeneousCore_le _ _) (le_of_forms fun g f h m => ?_)
  obtain ⟨x, mem, sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (((M.action ρ).iSup_part (g, 0)).ge h)
  let φ := IsScalarTower.toAlgHom k (MvPolynomial ℕ k) (AddMonoidAlgebra (MvPolynomial ℕ k) P')
  let c (j) := genericChar _ P' (ρ (T.weight e d (chartDeg e T.γ j))) * φ.toRingHom (general k J j)
  let v : M.X.A →ₐ[k] _ := (value (chart e c)).comp M.A.val
  have z : v f = 0 := by
    have := congr(MvPolynomial.aeval c $((M.mem_face e J h).1 m))
    rw [map_value, map_chart, map_zero] at this
    refine .trans (congrArg (fun c => value (chart e c) f.1) (funext fun j => ?_)) this
    by_cases m : j ∈ J; exacts [by simp [general, m], by simp [general, m, c]]
  have (p : _) : v (x p) = .single (subWeight T d e ρ (g, 0) - p) (value (chart e (general k J)) (x p).1) := (M.value_part (mem p) _ _).trans <| by
    rw [← map_chart, ← show φ _ = value (Gal.map φ.toRingHom _) _ from map_value φ _ _, show subWeight T d e ρ ((g, 0) - (0, p) : M.X.G × P') = subWeight T d e ρ (g, 0) - p from
      (map_sub (subWeight T d e ρ) (g, 0) (0, p)).trans (congrArg _ (subWeight_mk ρ p))]
    simp [φ, genericChar, AddMonoidAlgebra.single_mul_single]
  refine sum ▸ sum_mem fun p s => ((M.action ρ).forget.mem_pt (mem p)).2 ((M.mem_face e J ((M.action ρ).part_le _ (mem p))).2 ?_)
  rw [← sum, Finsupp.sum, map_sum] at z
  simpa [this, Finsupp.single_apply, s, -Finsupp.mem_support_iff] using congr(($z).coeff (subWeight T d e ρ (g, 0) - p))

theorem mem_stackFace {a} : a ∈ (M.stackFace e ρ J).ideal ↔ a ∈ (M.face e J).ideal := .of_eq congr(a ∈ $(M.point_stackFace (ρ := ρ) (e := e) (J := J)).ideal)

theorem pt_fixed (i) : (M.fixed iso all).pt i = M.stackFace (ε i) ρ ∅ := by rw [stackFace, face_empty]; exact Coords.pt_map _ _

theorem term_face {F : Type} [Field F] {χ : AddChar P' F} (inj : Function.Injective χ) (i) (sub : ∀ j ∈ J, j < d) :
    (∏ j ∈ J, (1 - χ (-ρ (T.weight (ε i) d (chartDeg (ε i) T.γ j))))) * (M.fixed iso all).term inj i (M.stackFace (ε i) ρ J).sheaf = 1 := by
  classical
  induction J using Finset.induction with
  | empty => rw [← M.pt_fixed iso all, Action.Fixed.term_pt]; simp
  | insert j J no ih =>
    obtain ⟨g, a, mem, wt, p, q, r⟩ := M.exists_cut (ε i) _ (sub j (by simp)) (J.mem_insert_self j) sub
    rw [Finset.erase_insert no] at q r
    rw [Finset.prod_insert no, mul_right_comm, ← wt, ← subWeight_plain, mul_comm]
    exact congr(_ * $((M.fixed iso all).term_cut inj (y := M.stackFace (ε i) ρ (insert j J)) (z := M.stackFace (ε i) ρ J) (i := i) (M.mem_part ρ mem) (mt M.mem_stackFace.1 p)
      (fun _ m => M.mem_stackFace.2 (M.face_anti _ (J.subset_insert j) (M.mem_stackFace.1 m))) (M.mem_stackFace.2 q) fun g f h m =>
      have ⟨u, a, b, c⟩ := r _ f ((M.action ρ).part_le _ h) (M.mem_stackFace.1 m)
      ⟨u, M.pt_fixed iso all i ▸ mt M.mem_stackFace.1 a, b, M.mem_stackFace.2 c⟩)).trans (ih fun j m => sub j (by simp [m]))

theorem dim_face (sub : ∀ j ∈ J, j < d) : (M.face e J).dim = J.card := by
  induction J using Finset.induction with
  | empty => rw [face_empty]; exact Point.dim_eq_zero.2 (Coords.isMax_pt _)
  | insert j J no ih =>
    obtain ⟨g, a, mem, -, p, q, r⟩ := M.exists_cut e _ (sub j (by simp)) (J.mem_insert_self j) sub
    rw [Finset.erase_insert no] at q r
    have le := M.face_anti e (J.subset_insert j)
    obtain ⟨y, low, high, m, dim⟩ := Point.krull (fun _ : Unit => (⟨_, a, forms_comp (plain P d) mem⟩ : M.X.Form)) le fun _ => q
    obtain rfl := high.antisymm <| le_of_forms fun g f h z => have ⟨u, n, b, c⟩ := r g f h z
      (y.isPrime.mem_or_mem ((Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ b (m ()))).1 (low c))).resolve_left fun h => n (M.face_anti e J.empty_subset (high h))
    rw [Finset.card_insert_of_notMem no, ← ih fun j m => sub j (by simp [m])]
    exact dim.antisymm (Point.dim_lt (le.lt_of_ne fun h => p (h.ge q)))

theorem mem_of_face_le (le : M.face e J ≤ M.face e' ∅) (l : j < d) (pre : ∀ i < j, e i = e' i) (ne : e j ≠ e' j) : j ∈ J := by
  have key (K : Type) [Field K] [Algebra k K] (n : Gal K) (normal : IsNormal d e n) (h : ∀ f : M.A, value n f.1 = 0 → value (chart e' (0 : ℕ → k)) f.1 = 0) :
      n j (if e j then 0 else 1) 0 ≠ 0 := by
    have loc {A : Type} [CommRing A] [Algebra k A] (v : A →ₐ[k] k) (w : A →ₐ[k] K) (h : ∀ f, w f = 0 → v f = 0) : ∃ (O : Type) (_ : CommRing O) (_ : Algebra k O)
        (u : A →ₐ[k] O) (φ : O →ₐ[k] k) (ψ : O →ₐ[k] K), (∀ a, IsUnit (φ a) → IsUnit a) ∧ ∀ f, φ (u f) = v f ∧ ψ (u f) = w f := by
      have := RingHom.ker_isPrime v
      let φ : Localization.AtPrime (RingHom.ker v) →ₐ[k] k := IsLocalization.liftAlgHom (M := (RingHom.ker v).primeCompl) (f := v) fun a => Ne.isUnit a.2
      exact ⟨_, inferInstance, inferInstance, IsScalarTower.toAlgHom .., φ, IsLocalization.liftAlgHom (M := (RingHom.ker v).primeCompl) (f := w) fun a => Ne.isUnit (mt (h _) a.2),
        (IsLocalHom.of_surjective φ.toRingHom fun c => ⟨_, φ.commutes c⟩).1, by simp [φ]⟩
    obtain ⟨O, _, _, u, φ, ψ, loc, val⟩ := loc ((value (chart e' 0)).comp M.A.val) ((value n).comp M.A.val) h
    obtain ⟨s, mem, no⟩ := Set.not_subset.1 (M.coords (chart e' (0 : ℕ → k))).relevant
    obtain ⟨m, f⟩ := M.lift u (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ mem) (loc _ ((val s).1 ▸ Ne.isUnit no)))
    obtain ⟨m', s, q⟩ := (M.same fun a => by rw [← map_value, f]; exact (val a).1).exists_normal (m := m) φ loc (isNormal_chart (e := e') 0)
    have same := (s.map ψ).symm.trans (M.same (m' := n) fun a => by rw [← map_value, f]; exact (val a).2)
    replace q := q.map (ψ : O →+* K)
    generalize m'.map (ψ : O →+* K) = m at q same
    have c := T.coef_eq_zero (IsNormal.eq (e := e) (fun i k => pre i k ▸ q i (k.trans l)) (fun i k => normal i (k.trans l)) (same.mono l.le))
    have := same j l; have := q j l; have := SL2.det_eq (m j)
    clear s f val loc; grind only
  let D := AddMonoidAlgebra (MvPolynomial ℕ k) (Fin d → ℤ)
  let n : Gal D := orbit (fun j a => plain P d (T.γ j a)) (chart e (general k J))
  refine by_contra fun no => key _ (n.map (algebraMap D (FractionRing D))) ((((isNormal_chart _).map _).scale _ _).map _) (fun f z => ?_)
    (by cases h : e j <;> simp [n, orbit, chart, h, general, no])
  replace z := IsFractionRing.to_map_eq_zero_iff.1 ((map_value (IsScalarTower.toAlgHom k D (FractionRing D)) n f.1).trans z)
  classical
  let x := DirectSum.decompose (M.deg (plain P d)) f
  rw [← DirectSum.sum_support_decompose (M.deg (plain P d)) f, AddSubmonoidClass.coe_finsetSum, map_sum] at z ⊢
  refine Finset.sum_eq_zero fun g m => (Coords.mem_pt (M.coords (chart e' (0 : ℕ → k))) (x g).2).1 (M.face_empty e' ▸ le ((M.mem_face e J (x g).2).2 ?_))
  rw [Finset.sum_congr rfl fun g _ => value_orbit (f := (x g).1.1) (x g).2 _] at z
  simpa [Finsupp.single_apply, m, -DFinsupp.mem_support_toFun] using congr(($z).coeff g)

end Model
end Tower
end ArthurParameters.Word
