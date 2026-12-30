import Gln.GaussianModel.ArthurParameters.Chow.SheafCycle

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Variety k} [X.Projective] [Y.Projective] {S T : Set X.Point} {x y : X.Point} {g h : X.G}
  {a b : X.Coords k → k} {r p r' p' : X.A} {v : X.Coords k}

theorem eq_of_points {R : Type} [CommRing R] [IsReduced R] [Algebra k R] [Algebra.FiniteType k R] {r s : R} (h : ∀ φ : R →ₐ[k] k, φ r = φ s) : r = s := by
  have := isJacobsonRing_of_finiteType (A := k) (B := R)
  refine sub_eq_zero.1 ((this.out (Ideal.isRadical_bot (R := R))).le (Ideal.mem_sInf.2 fun I ⟨_, _⟩ => Ideal.Quotient.eq.1 ?_))
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ I)
  let i : R ⧸ I →ₐ[k] k := IsAlgClosed.lift
  exact i.injective (h (i.comp (Ideal.Quotient.mkₐ k I)))

def Ratio (x : X.Point) (a : X.Coords k → k) (r p : X.A) : Prop := ∀ v : X.Coords k, x ≤ v.pt → a v * v.eval p = v.eval r

def Homogeneous (S : Set X.Point) (g : X.G) (a : X.Coords k → k) : Prop :=
  ∀ {v w : X.Coords k} (χ : AddChar X.G k), v.pt ∈ S → (∀ g, ∀ b ∈ X.deg g, w.eval b = χ g * v.eval b) → a w = χ g * a v

structure IsRoot (S : Set X.Point) (g : X.G) (a : X.Coords k → k) : Prop where
  homog : Homogeneous S g a
  regular (R : Type) [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] (u : X.A →ₐ[k] R) : X.irr.map u = ⊤ →
    (∃ x ∈ S, ∀ b ∈ x.ideal, u b = 0) → ∃ n ≠ 0, ∃ r : R, ∀ (φ : R →ₐ[k] k) (v : X.Coords k), v.eval = φ.comp u → a v ^ n = φ r

theorem IsSection.isRoot (h : IsSection S g a) : IsRoot S g a :=
  ⟨h.1, fun R _ _ _ _ u p q => ⟨1, one_ne_zero, by simpa using h.2 R u p q⟩⟩

theorem IsSection.mono (h : IsSection S g a) (l : T ⊆ S) : IsSection T g a :=
  ⟨fun χ m => h.1 χ (l m), fun R _ _ _ _ u p q => h.2 R u p (q.imp fun _ => And.imp_left (@l _))⟩

theorem isSection_form (S) (s : X.Form) : IsSection S s.deg (·.eval s.val) :=
  ⟨fun _ _ h => h _ _ s.mem, fun _ _ _ _ _ u _ _ => ⟨u s.val, by simp +contextual⟩⟩

theorem IsSection.mul (p : IsSection S g a) (q : IsSection S h b) : IsSection S (g + h) fun v => a v * b v :=
  ⟨fun χ m e => by rw [p.1 χ m e, q.1 χ m e, χ.map_add_eq_mul]; ring, fun R _ _ _ _ u i j =>
    have ⟨r, p⟩ := p.2 R u i j; have ⟨s, q⟩ := q.2 R u i j; ⟨r * s, fun φ v e => by simp [p φ v e, q φ v e]⟩⟩

theorem IsSection.add (p : IsSection S g a) (q : IsSection S g b) : IsSection S g fun v => a v + b v :=
  ⟨fun χ m e => by rw [p.1 χ m e, q.1 χ m e]; ring, fun R _ _ _ _ u i j =>
    have ⟨r, p⟩ := p.2 R u i j; have ⟨s, q⟩ := q.2 R u i j; ⟨r + s, fun φ v e => by simp [p φ v e, q φ v e]⟩⟩

theorem IsSection.comap (h : IsSection S g a) (f : Map Y X) [f.Linear] : IsSection (f.pt ⁻¹' S) (f.deg g) fun v => a (v.map f) := by
  refine ⟨fun χ m e => h.1 (χ.compAddMonoidHom f.deg) (by simpa using m) fun g b m => e _ _ (f.map_mem m), fun R _ _ _ _ u top ⟨y, m, z⟩ => ?_⟩
  refine (h.2 R (u.comp f.alg) ?_ ⟨_, m, fun b m => z _ (core_le (X := X) (I := y.ideal.comap f.ring) m)⟩).imp fun r h φ v e => h φ _ (by simp [e]; rfl)
  refine Ideal.radical_eq_top.1 (top_le_iff.1 (top.ge.trans ((Ideal.map_mono f.irr_le).trans ((Ideal.map_radical_le u).trans ?_))))
  exact Ideal.radical_mono (Ideal.map_map f.ring u.toRingHom).le

theorem Ratio.mono (h : Ratio x a r p) (l : x ≤ y) : Ratio y a r p := fun v m => h v (l.trans m)

theorem Ratio.mem_iff (h : Ratio x a r p) (n : p ∉ x.ideal) : r ∈ x.ideal ↔ ∀ v : X.Coords k, x ≤ v.pt → v.eval p ≠ 0 → a v = 0 :=
  mem_iff_eval.trans (forall₂_congr fun v l => by have := n; rw [← h v l, mul_eq_zero, or_iff_not_imp_right])

theorem Ratio.proj (e : Ratio x a r p) (hom : Homogeneous (Ici x) g a) (h) : Ratio x a (X.O.proj (h + g) r) (X.O.proj h p) := fun v l => by
  obtain ⟨_, _⟩ := exists_linearOrder X.G
  let ψ : AddChar X.G (AddMonoidAlgebra k X.G) := ⟨(.single · 1), rfl, by simp [AddMonoidAlgebra.single_mul_single]⟩
  let o := scale ((Algebra.ofId k _).comp v.eval) ψ
  have val {g b} (m : b ∈ X.deg g) : o b = .single g (v.eval b) := by simp [o, scale_apply _ _ m, ψ, AddMonoidAlgebra.single_mul_single]
  have co (b g) : (o b).coeff g = v.eval (X.O.proj g b) := by
    induction b using X.O.induction with
    | mem h b m => simp [val m, X.O.proj_eq_ite m, Finsupp.single_apply, apply_ite v.eval]
    | add _ _ p q => simp [p, q]
  have : o p * .single g (a v) = o r := eq_of_points (k := k) fun φ => by
    obtain ⟨w, pt, sc⟩ := v.exists_scale (φ.toMonoidHom.compAddChar ψ)
    have single (g c) : φ (.single g c) = φ (ψ g) * c := by simpa [ψ, mul_comm] using map_smul φ c (ψ g)
    have this (b) : φ (o b) = w.eval b := by
      induction b using X.O.induction with
      | mem h b m => rw [val m, single, sc _ _ m]; rfl
      | add _ _ p q => simp [p, q]
    rw [map_mul, this, this, single, ← e w (pt ▸ l), hom _ l sc, mul_comm]; rfl
  simpa [co, mul_comm] using congr(($this).coeff (h + g))

theorem Ratio.exists_forms (e : Ratio x a r p) (hom : Homogeneous (Ici x) g a) (n : p ∉ y.ideal) :
    ∃ r p : X.Form, p.val ∉ y.ideal ∧ r.deg = p.deg + g ∧ Ratio x a r.val p.val :=
  have ⟨h, n⟩ := not_forall.1 (mt (X.O.mem_of_proj_mem (S := y.ideal)) n)
  ⟨⟨_, _, X.O.proj_mem (h + g) r⟩, ⟨_, _, X.O.proj_mem h p⟩, n, rfl, e.proj hom h⟩

theorem exists_chart_ring (l : x ≤ y) : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.FiniteType k R) (u : X.A →ₐ[k] R),
    X.irr.map u = ⊤ ∧ (∀ b ∈ x.ideal, u b = 0) ∧ ∀ (a : X.Coords k → k) (r : R), (∀ (φ : R →ₐ[k] k) (v : X.Coords k), v.eval = φ.comp u → a v = φ r) →
      ∃ r, ∃ p ∉ y.ideal, Ratio x a r p := by
  obtain ⟨s, irr, n⟩ := y.exists_form
  let t := Ideal.Quotient.mk x.ideal s.val
  have : IsDomain (Localization.Away t) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mt Ideal.Quotient.eq_zero_iff_mem.1 (mt (@l _) n)))
  refine ⟨Localization.Away t, _, this, _, .trans (S := X.A ⧸ x.ideal) inferInstance inferInstance,
    (IsScalarTower.toAlgHom k (X.A ⧸ x.ideal) _).comp (Ideal.Quotient.mkₐ k _),
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ irr) (IsLocalization.Away.algebraMap_isUnit t),
    fun b m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m], fun a r h => ?_⟩
  obtain ⟨j, c, e⟩ := IsLocalization.Away.surj t r
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨c * s.val, s.val ^ (j + 1), mt (y.isPrime.mem_of_pow_mem _) n, fun v l => ?_⟩
  by_cases z : v.eval s.val = 0
  · simp [z]
  let φ : Localization.Away t →ₐ[k] k := IsLocalization.liftAlgHom (M := .powers t) (f := Ideal.Quotient.liftₐ x.ideal v.eval fun _ => eval_eq_zero l)
    (by rintro ⟨_, i, rfl⟩; exact map_pow (F := _ →ₐ[k] k) _ t i ▸ (Ne.isUnit z).pow i)
  have val (b) : φ (algebraMap _ _ (Ideal.Quotient.mk x.ideal b)) = v.eval b := IsLocalization.lift_eq ..
  have e := congrArg φ e
  rw [map_mul, map_pow, val, val, ← h φ v (AlgHom.ext fun b => (val b).symm)] at e
  simp [← e, pow_succ, mul_assoc]

theorem IsRoot.exists_ratio (h : IsRoot S g a) (u : IsUpperSet S) (m : x ∈ S) (l : x ≤ y) :
    ∃ n ≠ 0, ∃ r p : X.Form, p.val ∉ y.ideal ∧ r.deg = p.deg + n • g ∧ Ratio x (a · ^ n) r.val p.val := by
  obtain ⟨R, _, _, _, _, i, top, z, H⟩ := exists_chart_ring l
  obtain ⟨n, ne, r, e⟩ := h.2 R i top ⟨x, m, z⟩
  obtain ⟨r, p, no, e⟩ := H (a · ^ n) r e
  exact ⟨n, ne, e.exists_forms (fun χ l e => by simp [h.1 χ (u l m) e, mul_pow, χ.map_nsmul_eq_pow]) no⟩

theorem IsSection.exists_ratio (h : IsSection S g a) (u : IsUpperSet S) (m : x ∈ S) (fin : T.Finite) (le : T ⊆ Ici x) :
    ∃ r p : X.Form, (∀ y ∈ T, p.val ∉ y.ideal) ∧ r.deg = p.deg + g ∧ Ratio x a r.val p.val := by
  have hom : Homogeneous (Ici x) g a := fun χ l => h.1 χ (u l m)
  let I : Ideal X.A := ⟨⟨⟨{p | ∃ r, Ratio x a r p}, fun ⟨r, p⟩ ⟨s, q⟩ => ⟨r + s, fun v l => by simp [mul_add, p v l, q v l]⟩⟩, 0, by simp [Ratio]⟩,
    fun c _ ⟨r, p⟩ => ⟨c * r, fun v l => by simp [← p v l, mul_left_comm]⟩⟩
  have : X.Homog I := .of_mod (X.O.homog_of_proj fun h _ ⟨_, e⟩ => ⟨_, e.proj hom h⟩)
  obtain ⟨H, amp⟩ := X.exists_ample
  obtain ⟨n, p, deg, ⟨r, e⟩, no⟩ := (amp.avoid (I := I) fin (fun y t z => by
    obtain ⟨R, _, _, _, _, i, top, kill, H⟩ := exists_chart_ring (le t)
    obtain ⟨r, e⟩ := h.2 R i top ⟨x, m, kill⟩
    obtain ⟨r, p, no, e⟩ := H a r e
    exact no (z ⟨r, e⟩)) 0).exists
  exact ⟨⟨_, _, X.O.proj_mem (0 + n • H + g) r⟩, ⟨_, p, deg⟩, no, rfl, by simpa only [X.O.proj_of_mem deg] using e.proj hom (0 + n • H)⟩

namespace Divisor
variable (D : Divisor X)

@[simps] def ofForm (s : X.Form) : Divisor X := ⟨univ, isUpperSet_univ, s.deg, _, isSection_form _ s⟩

@[simps] def comap (f : Map Y X) [f.Linear] : Divisor Y := ⟨_, D.upper.preimage fun _ _ => f.pt_mono, _, _, D.isSection.comap f⟩

theorem isUpperSet_zeros : IsUpperSet D.zeros := fun _ _ l h => ⟨D.upper l h.1, fun v m => h.2 v (l.trans m)⟩

@[simp] theorem zeros_zero : (zero g).zeros = univ := by simp [zeros]
@[simp] theorem zeros_ofForm {s : X.Form} : x ∈ (ofForm s).zeros ↔ s.val ∈ x.ideal := by simp [zeros, mem_iff_eval (x := x)]

variable {D}

theorem exists_ratio (m : x ∈ D.dom) (l : x ≤ y) : ∃ r p : X.Form, p.val ∉ y.ideal ∧ r.deg = p.deg + D.deg ∧ Ratio x D.val r.val p.val := by
  simpa using D.isSection.exists_ratio D.upper m (finite_singleton y) (by simpa)

theorem mem_zeros (m : x ∈ D.dom) (e : Ratio x D.val r p) (n : p ∉ x.ideal) : x ∈ D.zeros ↔ r ∈ x.ideal := by
  refine ⟨fun h => (e.mem_iff n).2 fun v l _ => h.2 v l, fun h => ⟨m, fun v l => ?_⟩⟩
  obtain ⟨r', p', no, -, e'⟩ := exists_ratio m l
  have : r'.val * p ∈ x.ideal := mem_iff_eval.2 fun w l => by rw [map_mul, ← e' w l, mul_right_comm, e w l, eval_eq_zero l h, zero_mul]
  exact (e'.mem_iff (mt (@l _) no)).1 ((x.isPrime.mem_or_mem this).resolve_right n) v l (mt (v.mem_pt p'.mem).2 no)

theorem pt_mem_zeros (m : v.pt ∈ D.dom) : v.pt ∈ D.zeros ↔ D.val v = 0 := by
  obtain ⟨r, p, no, -, e⟩ := exists_ratio m le_rfl
  simp [mem_zeros m e no, v.mem_pt r.mem, ← e v le_rfl, mt (v.mem_pt p.mem).2 no]

theorem _root_.ArthurParameters.Chow.Ratio.comap {f : Map Y X} [f.Linear] {y} (e : Ratio (f.pt y) a r p) : Ratio y (fun v => a (v.map f)) (f.ring r) (f.ring p) :=
  fun v l => e (v.map f) (by simpa using f.pt_mono l)

@[simp] theorem zeros_comap (f : Map Y X) [f.Linear] : (D.comap f).zeros = f.pt ⁻¹' D.zeros := by
  suffices ∀ y, f.pt y ∈ D.dom → (y ∈ (D.comap f).zeros ↔ f.pt y ∈ D.zeros) from Set.ext fun y => ⟨fun h => (this y h.1).1 h, fun h => (this y h.1).2 h⟩
  intro y m
  obtain ⟨r, p, no, -, e⟩ := exists_ratio m le_rfl
  rw [mem_zeros m e no, mem_zeros (D := D.comap f) m e.comap (mt (f.mem_pt p.mem).2 no), f.mem_pt r.mem]

variable (D) in
structure Frac (x : X.Point) (r p : X.Form) : Prop where
  mem : x ∈ D.dom
  num : r.val ∉ x.ideal
  den : p.val ∉ x.ideal
  deg : r.deg = p.deg + D.deg
  ratio : x ∉ D.zeros → Ratio x D.val r.val p.val

theorem exists_frac (m : x ∈ D.dom) (fin : T.Finite) (le : T ⊆ Ici x) : ∃ r p, D.Frac x r p ∧ ∀ y ∈ T, p.val ∉ y.ideal := by
  by_cases z : x ∈ D.zeros
  · obtain ⟨h, amp⟩ := X.exists_ample
    have := amp.avoid (I := ⊤) (fin.insert x) (by simp)
    obtain ⟨n, ⟨r, a, -, b⟩, p, c, -, d⟩ := ((this D.deg).and (this 0)).exists
    exact ⟨⟨_, r, a⟩, ⟨_, p, c⟩, ⟨m, b x (.inl rfl), d x (.inl rfl), by dsimp only; abel, absurd z⟩, fun y t => d y (.inr t)⟩
  obtain ⟨r, p, no, d, e⟩ := D.isSection.exists_ratio D.upper m (fin.insert x) (insert_subset self_mem_Ici le)
  exact ⟨r, p, ⟨m, mt (mem_zeros m e (no x (.inl rfl))).2 z, no x (.inl rfl), d, fun _ => e⟩, fun y t => no y (.inr t)⟩

variable (D) in
def meet : Module.End ℂ (Cycle X) := Finsupp.linearCombination ℂ fun x => Classical.epsilon fun z => ∃ r p, D.Frac x r p ∧ z = div x r - div x p

theorem exists_meet (m : x ∈ D.dom) : ∃ r p, D.Frac x r p ∧ D.meet (.single x 1) = div x r - div x p := by
  obtain ⟨r, p, h, -⟩ := exists_frac m finite_empty (empty_subset _)
  rw [meet, Finsupp.linearCombination_single, one_smul]
  exact Classical.epsilon_spec (p := fun z => ∃ r p, D.Frac x r p ∧ z = div x r - div x p) ⟨_, r, p, h, rfl⟩

namespace Frac
variable {r p : X.Form}

theorem meet (h : D.Frac x r p) (s : x ∈ D.zeros → x ∈ S) : D.meet (.single x 1) ≡ div x r - div x p [SMOD rat S] := by
  obtain ⟨r', p', h', e⟩ := exists_meet h.mem
  suffices div x (r' * p) ≡ div x (r * p') [SMOD rat S] by
    rw [SModEq.sub_mem, div_form_mul h'.num h.den, div_form_mul h.num h'.den] at this
    rw [e, SModEq.sub_mem]; convert this using 1; abel
  by_cases z : x ∈ D.zeros
  · exact div_rat (s z) (x.isPrime.mul_notMem h'.num h.den) (x.isPrime.mul_notMem h.num h'.den) (by simp only [Form.deg_mul, h.deg, h'.deg]; abel)
  · rw [div_congr (t := r * p') one_ne_zero fun v l => by simp only [Form.val_mul, map_mul, ← h.ratio z v l, ← h'.ratio z v l]; ring]

theorem meet_eq (h : D.Frac x r p) (z : x ∉ D.zeros) : D.meet (.single x 1) = div x r - div x p := by simpa [rat] using h.meet (S := ∅) z

theorem comap {f : Map Y X} [f.Linear] {y} (h : D.Frac (f.pt y) r p) : (D.comap f).Frac y (f.form r) (f.form p) :=
  ⟨h.mem, mt (f.mem_pt r.mem).2 h.num, mt (f.mem_pt p.mem).2 h.den, by simp [h.deg], fun z => (h.ratio (by simpa using z)).comap⟩

end Frac

theorem meet_ofForm {s : X.Form} (n : s.val ∉ x.ideal) : (ofForm s).meet (.single x 1) = div x s := by
  simpa using Frac.meet_eq (D := ofForm s) (r := s) (p := 1) ⟨trivial, n, x.ideal.one_notMem, by simp, by simp [Ratio]⟩ (by simpa)

theorem meet_single_on (m : x ∈ D.dom) : D.meet (.single x 1) ∈ on {y | x ⋖ y ∧ y ∈ D.zeros} := fun y s => by
  obtain ⟨r, p, h, e⟩ := exists_meet m
  have c : x ⋖ y := sub_mem (on_mono (div_on h.num) inter_subset_left) (on_mono (div_on h.den) inter_subset_left) (e ▸ s)
  refine ⟨c, by_contra fun no => Finsupp.mem_support_iff.1 s ?_⟩
  have z := mt (D.isUpperSet_zeros c.le) no
  obtain ⟨r, p, h, n⟩ := exists_frac m (finite_singleton y) (by simpa using c.le)
  simp [h.meet_eq z, div_apply_eq_zero c.le (n y rfl), div_apply_eq_zero c.le (mt (mem_zeros (D.upper c.le m) ((h.ratio z).mono c.le) (n y rfl)).2 no)]

theorem meet_on (u : IsUpperSet S) (le : S ⊆ D.dom) {z} (o : z ∈ on S) : D.meet z ∈ on (S ∩ D.zeros) :=
  on_mem _ o fun _ m => on_mono (meet_single_on (le m)) fun _ h => ⟨u h.1.le m, h.2⟩

theorem meet_prod {ι : Type} [Fintype ι] {E : ι → Divisor X} (m : x ∈ D.dom) (n : ∀ i, x ∈ (E i).dom) (deg : D.deg = ∑ i, (E i).deg) {κ : k} (ne : κ ≠ 0)
    (h : x ∉ S → x ∉ D.zeros ∧ ∀ v : X.Coords k, x ≤ v.pt → D.val v = κ * ∏ i, (E i).val v) :
    D.meet (.single x 1) ≡ ∑ i, (E i).meet (.single x 1) [SMOD rat S] := by
  classical
  choose r p f e using fun i => exists_meet (n i)
  have prod {r : ι → X.Form} (n : ∀ i, (r i).val ∉ x.ideal) (t : Finset ι) : (∏ i ∈ t, r i).val ∉ x.ideal ∧ div x (∏ i ∈ t, r i) = ∑ i ∈ t, div x (r i) := by
    induction t using Finset.induction with
    | empty => exact ⟨x.ideal.one_notMem, by simp⟩
    | insert i t no ih => rw [Finset.prod_insert no, Finset.sum_insert no, div_form_mul (n i) ih.1, ih.2]; exact ⟨x.isPrime.mul_notMem (n i) ih.1, rfl⟩
  obtain ⟨⟨a, b⟩, c, d⟩ := And.intro (prod (fun i => (f i).num) .univ) (prod (fun i => (f i).den) .univ)
  simp only [e, Finset.sum_sub_distrib, ← b, ← d]
  by_cases s : x ∈ S
  · obtain ⟨r, p, g, e⟩ := exists_meet m
    exact e ▸ (Frac.meet (D := zero D.deg) ⟨trivial, g.num, g.den, g.deg, by simp⟩ fun _ => s).symm.trans
      (Frac.meet ⟨trivial, a, c, by simp [deg, (f _).deg, Finset.sum_add_distrib], by simp⟩ fun _ => s)
  rw [← div_congr (s := ⟨_, κ • _, Submodule.smul_mem _ κ (∏ i, r i).mem⟩) (t := ∏ i, r i) ne (by simp)]
  refine Frac.meet ⟨m, mt (Submodule.smul_mem_iff (x.ideal.restrictScalars k) ne).1 a, c, by simp [deg, (f _).deg, Finset.sum_add_distrib], fun z v l => ?_⟩ (absurd · (h s).1)
  simp only [Form.val_prod, map_smul, smul_eq_mul, mul_assoc, map_prod, (h s).2 v l, ← Finset.prod_mul_distrib]
  exact congrArg (κ * ·) <| Finset.prod_congr rfl fun i t =>
    (f i).ratio (fun q => z ⟨m, fun v l => ((h s).2 v l).trans (mul_eq_zero_of_right _ (Finset.prod_eq_zero t (q.2 v l)))⟩) v l

theorem meet_of_deg {E : Divisor X} (m : S ⊆ D.dom) (n : S ⊆ E.dom) (e : D.deg = E.deg) {z} (o : z ∈ on S) : D.meet z ≡ E.meet z [SMOD rat S] :=
  on_smod _ _ o fun x s => by simpa using meet_prod (S := S) (E := fun _ : Unit => E) (m s) (fun _ => n s) (by simpa) one_ne_zero (absurd s)

end Divisor
end ArthurParameters.Chow
