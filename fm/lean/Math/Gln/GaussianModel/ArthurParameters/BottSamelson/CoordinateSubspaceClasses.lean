import Gln.GaussianModel.ArthurParameters.Chow.TorusLimit
import Gln.GaussianModel.ArthurParameters.Satake.DivisorDuality
import Gln.GaussianModel.ArthurParameters.Trace.Defs
import Gln.GaussianModel.ArthurParameters.BottSamelson.FixedPoints
import Gln.GaussianModel.ArthurParameters.BottSamelson.Multiplicity
import Mathlib.Order.PiLex

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word.Basis
open RamanujanBound Variety Chow Satake Trace Cartan Chevalley
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n} {u w : List C.Node} {j : ℕ} {ε ε' : Satake.Sub w}

def bits (ε : Satake.Sub w) (j : ℕ) : Bool := ε.1.getD j false

theorem bits_ext (h : ∀ j < w.length, bits ε j = bits ε' j) : ε = ε' :=
  Sub.ext (List.ext_getElem (ε.2.trans ε'.2.symm) fun j p q => by simpa only [bits, List.getD_eq_getElem _ _ p, List.getD_eq_getElem _ _ q] using h j (ε.2 ▸ p))

variable (w) in
theorem exists_bits (e : ℕ → Bool) : ∃! ε : Satake.Sub w, ∀ j < w.length, bits ε j = e j := existsUnique_of_exists_of_unique
  ⟨⟨(List.range w.length).map e, by simp⟩, by simp +contextual [bits]⟩ fun _ _ p q => bits_ext fun j l => (p j l).trans (q j l).symm

theorem path_bits (l : j ≤ w.length) : path w (bits ε) j = walk (w.take j) ε.1 := by
  induction j with
  | zero => simp [path]
  | succ j ih => rw [path_succ w _ l, ih (by omega), (divisor_eq ε j l).2, bits]; cases ε.1.getD j false <;> rfl

def cls : (ι → ℤ) × ℤ →+ Frac ι := Satake.wt.coprod (.mk' (fun j => (j : Frac ι) * δ) (by simp [add_mul]))

theorem cls_root (a : C.AffRoot) : cls (a.root.wt, a.level) = root a := rfl
theorem cls_mem (p) : cls p ∈ Satake.forms ι 1 := add_mem (wt_mem _) (mul_mem_forms (int_mem _) δ_mem)

theorem cls_injective : Function.Injective (cls (ι := ι)) := (injective_iff_map_eq_zero _).2 fun ⟨μ, j⟩ e => by
  have : wtP μ + (j : Pol ι) * MvPolynomial.X none = 0 := frac_injective (by simpa [cls, frac_wtP, δ] using e)
  exact Prod.ext (funext fun i => by simpa using congr(atCo (Pi.single i 1) 0 $this)) (by simpa using congr(atCo 0 1 $this))

theorem value_forms {r d} (h : r ∈ Satake.forms ι d) (ne : d ≠ 0) : HasValue (MvPolynomial.aeval (0 : Option ι → ℂ)) r 0 := by
  obtain ⟨p, h, rfl⟩ := h
  simpa [MvPolynomial.constantCoeff_eq, MvPolynomial.IsWeightedHomogeneous.coeff_eq_zero h 0 (by simpa using ne.symm)] using hasValue_frac (MvPolynomial.aeval (0 : Option ι → ℂ)) p

theorem line_eq (ε : Satake.Sub w) : ∀ j (_ : j < w.length), line w ε.1 j = if bits ε j then root (walk (w.take j) ε.1 • w[j].aff) else 0 := by
  induction w, ε using Sub.induction with
  | nil => nofun
  | step s w b ε ih => rintro (_ | j) l; exacts [by simp [line, bits], by simp [line, ih j (by simpa using l), bits, mul_smul]]

variable (G k) in
theorem cls_weight (ε : Satake.Sub w) (g) : cls ((G.tower w k).weight (bits ε) w.length g) = bundle ε (plain _ _ g) + cls g.2 := by
  have key (g) := congr(cls $(Tower.Model.subWeight_plain (T := G.tower w k) (d := w.length) (e := bits ε) (.id _) g)).symm.trans (map_add _ _ _)
  refine (key g).trans (congrArg (· + _) (DFunLike.congr_fun (unit_ext (e := cls.comp (((G.tower w k).weight (bits ε) _).comp (Tower.Model.extend _ _))) fun j l => ?_) _))
  have e : plain ((ι → ℤ) × ℤ) w.length (Pi.single j 1, 0) = unit j := funext fun _ => Pi.single_apply ..
  refine .trans (.symm (.trans (e ▸ key (Pi.single j 1, 0)) (add_eq_left.2 (map_zero _)))) ?_
  rw [bundle, comb_unit _ l, line_eq ε j l, ← path_bits l.le]
  have p := G.weight_chartDeg w k (bits ε) l; have q := (G.tower w k).weight_unit (bits ε) l
  cases h : bits ε j <;> simp only [chartDeg, h, path_succ w _ l] at p q
  exacts [congr(cls $q).trans (map_zero _), congr(cls $p).trans (by rw [map_neg, cls_root]; simp [mul_smul])]

variable (G w k) in
theorem exists_isolates : ∃ ξ : _ →+ ℤ, (G.tower w k).Isolates w.length (ξ.comp (.id _)) := (exists_positive C).imp fun ξ pos e j l => by
  rw [show (G.tower w k).slope j = rootDeg w j w[j].aff by simp [tower, Chevalley.slope, l], G.weight_rootDeg w k e le_rfl, ξ.comp_id]
  obtain p | p := em (path w e j • w[j].aff).Pos
  · rw [map_neg, neg_ne_zero]; exact (pos _ p).ne'
  · simpa only [AffRoot.neg_root, Root.neg_wt, AffRoot.neg_level, Prod.neg_mk] using (pos _ (AffRoot.neg_pos.2 p)).ne'

variable (G w k) in
abbrev action := (G.model w k).action (.id ((ι → ℤ) × ℤ))

variable (G w k) in
abbrev fixed : (action k G w).Fixed (Satake.Sub w) := (G.model w k).fixed (exists_isolates k G w).choose_spec (exists_bits w)

variable (G k) in
def origin (ε : Satake.Sub w) : (G.B w k).Point := pt G w (chart (bits ε) 0)

theorem chamber_origin_eq_affLift_walk (l : j ≤ w.length) : ch j (origin k G ε) = G.affLift (loop k) (walk (w.take j) ε.1) := by
  obtain ⟨_, rfl, z, f⟩ := G.chamber_chart w (bits ε) (c := (0 : ℕ → k)) (H := ⊥) l (by simp)
  rw [origin, chamber_point l, f, QuotientGroup.mk_mul_of_mem _ (G.affTorus_mem _ z), one_mul, path_bits l]

def mu (y : (action k G w).stack.Point) : Satake.Sub w → Frac ι := (fixed k G w).mult cls_injective y

theorem localises_mu (y) : Localises (.single ((action k G w).point y) 1) bundle (mu y) := fun P => by
  have (ε : Satake.Sub w) : cls.comp (((fixed k G w).wt ε).comp (.inl _ _)) = bundle ε := AddMonoidHom.ext fun (g : Fin w.length → ℤ) =>
    (congrArg cls (add_zero _)).trans ((cls_weight k G ε (Tower.Model.extend _ w.length g)).trans (by simp [Tower.Model.extend, plain]; rfl))
  have h := (fixed k G w).hasValue_mult cls_injective (fun p => value_forms (cls_mem p) one_ne_zero) y P
  simp only [this] at h; exact h

theorem le_origin {y} (ne : mu y ε ≠ 0) : (action k G w).point y ≤ origin k G ε := fun _ m =>
  Ideal.toIdeal_homogeneousCore_le _ _ ((Coords.pt_map _ (action k G w).forget).le (not_imp_comm.1 ((fixed k G w).mult_eq_zero cls_injective) ne m))

theorem localises_zero : Localises (0 : Chow.Cycle (G.B w k)) bundle 0 := fun _ => by simpa using .zero

theorem localises_add {z z' : Chow.Cycle (G.B w k)} {μ μ' r c} (h : HasValue (MvPolynomial.aeval 0) r (c : ℂ)) (p : Localises z bundle μ) (q : Localises z' bundle μ') :
    Localises (c • z + z') bundle fun ε => r * μ ε + μ' ε := fun P => by
  simpa [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] using (h.mul (p P)).add (q P)

theorem exists_multiplicities (J : Ideal (G.B w k).A) [(action k G w).stack.Homog J] {z} (o : z ∈ on ((G.B w k).zeros J)) :
    ∃ μ, Localises z bundle μ ∧ ∀ ε, origin k G ε ∉ (G.B w k).zeros J → μ ε = 0 := by
  obtain ⟨z, p, e⟩ := exists_invariant (action k G w) J o
  simp only [Localises, ← e]
  clear e
  induction z using Finsupp.induction with
  | zero => exact ⟨0, localises_zero, by simp⟩
  | single_add x c z no ne ih =>
    obtain ⟨m, y, rfl⟩ := @p x (by simp_all)
    obtain ⟨μ, l, h⟩ := ih ((add_mem_cancel_left (Finsupp.single_mem_supported ℂ c (by exact ⟨m, y, rfl⟩))).1 p)
    refine ⟨_, Finsupp.smul_single_one ((action k G w).point y) c ▸ localises_add (r := c • 1) (by simpa using HasValue.one.smul (F := ℂ) c) (localises_mu y) l, fun ε no => ?_⟩
    rw [h ε no, not_imp_comm.1 (le_origin (y := y) (ε := ε)) fun le => no fun _ a => le (m a)]; simp

variable (G k) in
def psi (ε : Satake.Sub w) (J : Finset ℕ) (x : Satake.Sub w) : Frac ι := ∏ j ∈ J, cls ((G.tower w k).weight (bits x) w.length (chartDeg (bits ε) (G.tower w k).γ j))

theorem psi_mul_mu {J : Finset ℕ} (sub : ∀ j ∈ J, j < w.length) : psi k G ε J ε * mu ((G.model w k).stackFace (bits ε) (.id _) J) ε = 1 := by
  have (f : ℕ → (ι → ℤ) × ℤ) (J : Finset ℕ) : Leads (∏ j ∈ J, (1 - expChar cls (-f j))) J.card (∏ j ∈ J, cls (f j)) := by
    induction J using Finset.cons_induction with
    | empty => exact .one
    | cons j J _ ih =>
      have := leads_exp_sub cls (-f j)
      rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, add_comm, ← neg_sub]
      exact Leads.mul (i := 1) ⟨neg_mem this.1, by rw [HahnSeries.coeff_neg, this.2, map_neg, neg_neg]⟩ ih
  refine ((this _ J).mul ((fixed k G w).leads_term cls_injective _ ε)).2.symm.trans ?_
  rw [Tower.Model.point_stackFace, Tower.Model.dim_face _ sub, add_neg_cancel]
  exact congr(($((G.model w k).term_face (exists_isolates k G w).choose_spec (exists_bits w) (expChar_injective cls_injective) ε sub)).coeff 0).trans (by simp)

variable (G k) in
theorem value_psi {μ : Satake.Sub w → Frac ι} {D : Chow.Sym (Fin w.length → ℤ) → ℂ} (h : ∀ P, HasValue (MvPolynomial.aeval 0) (∑ x, μ x * Sym.lift (bundle x) P) (D P)) (ε J) :
    HasValue (MvPolynomial.aeval 0) (∑ x, psi k G ε J x * μ x) (D (∏ j ∈ J, c₁ (plain _ _ (chartDeg (bits ε) (G.tower w k).γ j)))) := by
  induction J using Finset.cons_induction generalizing μ D with
  | empty => simpa [psi] using h 1
  | cons j J _ ih =>
    simp only [psi, Finset.prod_cons, mul_comm (cls _), mul_assoc]
    generalize chartDeg (bits ε) _ j = g
    refine ih (D := fun P => D (c₁ _ * P)) fun P => ?_
    convert (h (c₁ (plain _ _ g) * P)).add ((value_forms (cls_mem g.2) one_ne_zero).mul (h P)) using 1
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp [cls_weight]; ring
    · simp

variable (w) in
structure Order where
  free : Satake.Sub w → Finset ℕ
  lt : ∀ {ε}, ∀ j ∈ free ε, j < w.length
  iff : ∀ {ε ε' j}, j < w.length → (∀ i < j, bits ε i = bits ε' i) → (bits ε j = bits ε' j ↔ (j ∈ free ε ↔ j ∈ free ε'))

namespace Order
variable (O : Order w)

def rank (ε : Satake.Sub w) : Lex (Fin w.length → Bool) := toLex fun j => j.1 ∈ O.free ε

theorem prefix_eq (h : ∀ i : Fin w.length, i < j → O.rank ε i = O.rank ε' i) (l : j ≤ w.length) (i) : i < j → bits ε i = bits ε' i := by
  induction i using Nat.strong_induction_on with | _ i ih
  exact fun p => (O.iff (p.trans_le l) fun k q => ih k q (q.trans p)).2 (decide_eq_decide.1 (h ⟨i, p.trans_le l⟩ p))

theorem rank_injective : Function.Injective O.rank := fun _ _ e => bits_ext (O.prefix_eq (fun i _ => congr_fun e i) le_rfl)

variable (G k) in
abbrev cell (ε : Satake.Sub w) := (G.model w k).face (bits ε) (O.free ε)
variable (G k) in
abbrev mu (ε : Satake.Sub w) := Basis.mu ((G.model w k).stackFace (bits ε) (.id _) (O.free ε))

theorem localises (ε) : Localises (.single (O.cell k G ε) 1) bundle (O.mu k G ε) := by
  simpa only [Tower.Model.point_stackFace] using localises_mu ((G.model w k).stackFace (bits ε) (.id _) (O.free ε))

theorem cell_le (ne : O.mu k G ε ε' ≠ 0) : O.cell k G ε ≤ origin k G ε' := (Tower.Model.point_stackFace _).ge.trans (le_origin ne)

variable (G k) in
theorem triangular (h : O.rank ε' < O.rank ε) : psi k G ε (O.free ε) ε' = 0 ∧ O.mu k G ε' ε = 0 := by
  obtain ⟨j, p, q⟩ := h
  replace p := O.prefix_eq p j.2.le
  replace q : j.1 ∉ O.free ε' ∧ j.1 ∈ O.free ε := by simpa [rank, Bool.lt_iff] using q
  have ne : bits ε' j ≠ bits ε j := by simp [O.iff j.2 p, q]
  exact ⟨Finset.prod_eq_zero q.2 (by rw [Tower.weight_chartDeg_of_ne _ j.2 ne.symm, map_zero]),
    by_contra fun no => q.1 ((G.model w k).mem_of_face_le ((O.cell_le no).trans (Tower.Model.face_empty ..).ge) j.2 p ne)⟩

theorem exists_top {A : Type} [Zero A] {μ : Satake.Sub w → A} (ne : μ ≠ 0) : ∃ ε, μ ε ≠ 0 ∧ ∀ x, O.rank ε < O.rank x → μ x = 0 :=
  have ⟨ε, p, q⟩ := Set.exists_max_image {x | μ x ≠ 0} O.rank (Set.toFinite _) (Function.ne_iff.1 ne)
  ⟨ε, p, fun x l => by_contra fun no => l.not_ge (q x no)⟩

theorem sum_psi {μ : Satake.Sub w → Frac ι} (top : ∀ x, O.rank ε < O.rank x → μ x = 0) : ∑ x, psi k G ε (O.free ε) x * μ x = psi k G ε (O.free ε) ε * μ ε :=
  Fintype.sum_eq_single ε fun x ne => mul_eq_zero.2 ((O.rank_injective.ne ne).lt_or_gt.imp (O.triangular k G · |>.1) (top x))

theorem exists_cycle {S} (up : IsUpperSet S) (cl : ∀ ε, origin k G ε ∈ S → O.cell k G ε ∈ S) {μ : Satake.Sub w → Frac ι} (sub : ∀ ε, origin k G ε ∉ S → μ ε = 0)
    {D : _ → ℂ} (h : ∀ P, HasValue (MvPolynomial.aeval 0) (∑ x, μ x * Sym.lift (bundle x) P) (D P)) : ∃ z ∈ on S, Localises z bundle μ := by
  have : Finite (Lex (Fin w.length → Bool)) := inferInstanceAs (Finite (Fin w.length → Bool))
  obtain ⟨r, lt⟩ : ∃ r, ∀ ε, μ ε ≠ 0 → WithTop.some (O.rank ε) < r := ⟨⊤, by simp⟩
  induction r using WellFoundedLT.induction generalizing μ D with | _ r ih
  obtain rfl | ne := eq_or_ne μ 0
  · exact ⟨0, zero_mem _, localises_zero⟩
  obtain ⟨ε, ne, top⟩ := O.exists_top ne
  have mem := cl ε (not_imp_comm.1 (sub ε) ne)
  have val := O.sum_psi (k := k) (G := G) top ▸ value_psi k G h ε (O.free ε)
  obtain ⟨z, o, l⟩ := ih _ (lt ε ne) (μ := fun x => μ x - psi k G ε (O.free ε) ε * μ ε * O.mu k G ε x)
    (fun x no => by simp [sub x no, not_imp_comm.1 (O.cell_le (ε := ε) (ε' := x)) fun le => no (up le mem)])
    (fun P => by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc (_ * μ ε), ← Finset.mul_sum]; exact (h P).sub (val.mul (O.localises (k := k) (G := G) ε P)))
    fun x no => WithTop.coe_lt_coe.2 <| not_le.1 fun le => no <| by
      obtain e | l := le.eq_or_lt
      · rw [← O.rank_injective e, mul_right_comm, psi_mul_mu O.lt, one_mul, sub_self]
      · simp [top x l, O.triangular k G l]
  exact ⟨_, add_mem (Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℂ 1 mem)) o, by simpa only [add_sub_cancel] using localises_add val (O.localises ε) l⟩

theorem eq_zero {z} (o : z ∈ on (.range (O.cell k G))) (e : degree z = 0) : z = 0 := by
  rw [on, Finsupp.supported_eq_span_single, ← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at o
  obtain ⟨c, rfl⟩ := o
  obtain rfl | ne := eq_or_ne c 0
  · simp
  obtain ⟨ε, ne, top⟩ := O.exists_top ne
  have val (x) := value_psi k G (O.localises (k := k) (G := G) x) ε (O.free ε)
  generalize ∏ j ∈ O.free ε, c₁ (plain _ w.length (chartDeg (bits ε) (G.tower w k).γ j)) = P at val
  have one := val ε
  rw [O.sum_psi fun _ l => (O.triangular k G l).2, psi_mul_mu O.lt] at one
  replace e := congr($e P)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply] at e
  rw [Fintype.sum_eq_single ε fun x no => ?_, one.unique .one] at e
  · exact (ne (by simpa using e)).elim
  refine smul_eq_zero.2 ((O.rank_injective.ne no).symm.lt_or_gt.imp (top x) fun l => (val x).unique ?_)
  rw [O.sum_psi fun _ p => (O.triangular k G (l.trans p)).2, (O.triangular k G l).2, mul_zero]; exact .zero
end Order

theorem _root_.ArthurParameters.Word.Tower.Model.face_range_le {P : Type} [AddCommGroup P] [UniqueSums P] {T : Tower k P} {d} (M : T.Model d) (e x) : M.face e (.range d) ≤ x :=
  le_of_forms fun g (f : M.A) h m => Set.mem_of_eq_of_mem (show f = 0 by
    have loc {A : Type} [CommRing A] [IsDomain A] [Algebra k A] (v : A →ₐ[k] k) : ∃ (O : Type) (_ : CommRing O) (_ : Algebra k O)
        (u : A →ₐ[k] O) (φ : O →ₐ[k] k), Function.Injective u ∧ (∀ a, IsUnit (φ a) → IsUnit a) ∧ ∀ f, φ (u f) = v f := by
      have := RingHom.ker_isPrime v
      let φ : Localization.AtPrime (RingHom.ker v) →ₐ[k] k := IsLocalization.liftAlgHom (M := (RingHom.ker v).primeCompl) (f := v) fun a => Ne.isUnit a.2
      exact ⟨_, inferInstance, inferInstance, IsScalarTower.toAlgHom .., φ, FaithfulSMul.algebraMap_injective _ _,
        (IsLocalHom.of_surjective φ.toRingHom fun c => ⟨_, φ.commutes c⟩).1, by simp [φ]⟩
    obtain ⟨O, _, _, u, φ, inj, loc, val⟩ := loc ((value (chart e 0)).comp M.A.val)
    obtain ⟨s, mem, no⟩ := Set.not_subset.1 (M.coords (chart e (0 : ℕ → k))).relevant
    obtain ⟨l, v⟩ := M.lift u (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ mem) (loc _ (val s ▸ Ne.isUnit no)))
    obtain ⟨l', s, q⟩ := (M.same fun a => by rw [← map_value, v]; exact val a).exists_normal (m := l) φ loc (isNormal_chart (e := e) 0)
    obtain ⟨χ, c, eq⟩ := T.exists_scale q
    have := congr(MvPolynomial.aeval c $((M.mem_face e _ h).1 m))
    rw [map_value, map_chart, map_zero, M.le f.2 _ _ (chart e c) (.of_eq fun j l => by simp [chart, Tower.Model.general, l])] at this
    exact inj (by rw [← v, M.le f.2 _ _ _ (s.trans (.symm (.of_eq eq))), show value (Word.scale _ χ _) f.1 = _ from h _ χ _]; simp [this])) (show (0 : M.A) ∈ (x.ideal : Set M.X.A) from x.ideal.zero_mem)

theorem hasClass_one {x : (G.B w k).Point} (bot : IsBot x) : HasClass (.single x 1) 1 := by
  have face (ε : Satake.Sub w) := (G.model w k).point_stackFace (ρ := .id _) (e := bits ε) (J := .range w.length)
    |>.trans (((G.model w k).face_range_le (bits ε) x).antisymm (bot _))
  obtain ⟨ε₀, -⟩ := exists_bits w default
  rw [HasClass, ← face ε₀]
  refine (congrArg _ (funext fun ε => ?_)).mpr (localises_mu (k := k) (G := G) _)
  rw [show (G.model w k).stackFace (bits ε₀) (.id _) _ = (G.model w k).stackFace (bits ε) (.id _) (.range w.length) from Point.ext congr($((face ε₀).trans (face ε).symm).ideal),
    eq_inv_of_mul_eq_one_right (psi_mul_mu (by simp)), Pi.one_apply, one_div, inv_inj, psi]
  refine .trans ?_ (Finset.prod_congr rfl fun j m => show (2 * line w ε.1 j - w[j]?.elim 0 fun s => root (walk (w.take j) ε.1 • s.aff)) = _ by
    rw [Finset.mem_range] at m
    rw [G.weight_chartDeg w k _ m, map_neg, cls_root, path_succ w _ m, path_bits m.le, line_eq ε j m]
    split_ifs <;> simp [m, mul_smul, two_mul])
  clear * -
  induction w, ε using Sub.induction with
  | nil => simp [tangent]
  | step s w b ε ih =>
    have : tangent (Sub.cons (s := s) (b, ε)) = Satake.step s.aff b • tangent ε * (2 * (if b then root s.aff else 0) - root s.aff) := by
      cases b <;> simp [tangent, euler_cons, pow_succ] <;> ring
    rw [this, ih, List.length_cons, Finset.prod_range_succ', Finset.smul_prod']
    exact congrArg₂ _ (Finset.prod_congr rfl fun j m => by simp [line, Finset.mem_range.1 m, two_mul, mul_smul, smul_sub]) (by simp [line])

end ArthurParameters.Word.Basis
