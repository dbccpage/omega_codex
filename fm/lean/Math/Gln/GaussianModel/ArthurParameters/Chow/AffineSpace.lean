import Gln.GaussianModel.ArthurParameters.Chow.Degree

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)

def Closed {R : Type} [CommRing R] (N : PrimeSpectrum R → Prop) : Prop := ∀ P : PrimeSpectrum R, ∀ f ∉ P.asIdeal, ∀ Q, Minimal (fun Q => P ≤ Q ∧ f ∈ Q.asIdeal) Q →
  (∀ Q' ≠ Q, Minimal (fun Q => P ≤ Q ∧ f ∈ Q.asIdeal) Q' → N Q') → N Q

def NoCycles (R : Type) [CommRing R] : Prop := ∀ N : PrimeSpectrum R → Prop, Closed N → ∀ P, P.asIdeal ≠ ⊥ → N P

section
open Polynomial
variable {R A : Type} [CommRing R] [CommRing A]

theorem NoCycles.congr (h : NoCycles R) (e : A ≃+* R) : NoCycles A := fun N c P ne => by
  let o : PrimeSpectrum R ≃o PrimeSpectrum A := PrimeSpectrum.comapEquiv e.symm
  have mem (Q f) : e.symm f ∈ (o Q).asIdeal ↔ f ∈ Q.asIdeal := show e (e.symm f) ∈ Q.asIdeal ↔ _ by simp
  have min (P f Q) : Minimal (fun Q => o P ≤ Q ∧ e.symm f ∈ Q.asIdeal) (o Q) ↔ Minimal (fun Q => P ≤ Q ∧ f ∈ Q.asIdeal) Q := by
    simp only [Minimal, o.surjective.forall, o.le_iff_le, mem]
  obtain ⟨P, rfl⟩ := o.surjective P
  exact h (N ∘ o) (fun P f n Q m H => c (o P) (e.symm f) (by rwa [mem]) _ ((min ..).2 m) (o.surjective.forall.2 fun _ n m => H _ (n <| congrArg o ·) ((min ..).1 m))) P
    fun z => ne (eq_bot_iff.2 (e.symm.surjective.forall.2 fun f => by simp [mem, z]))

theorem covBy_of_minimal [IsNoetherianRing R] {P Q : PrimeSpectrum R} {f} (n : f ∉ P.asIdeal) (m : Minimal (fun Q => P ≤ Q ∧ f ∈ Q.asIdeal) Q) : P ⋖ Q := by
  refine ⟨m.1.1.lt_of_ne fun e => n (e ▸ m.1.2), fun M a b => ?_⟩
  have le := Ideal.map_height_le_one_of_mem_minimalPrimes (I := P.asIdeal) (p := Q.asIdeal) (x := f)
    ⟨⟨Q.2, by simpa using m.1⟩, fun I h => m.2 (y := ⟨I, h.1⟩) ⟨le_sup_left.trans (α := Ideal R) h.2, h.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))⟩⟩
  have step {M N : PrimeSpectrum R} (a : P ≤ M) (b : M < N) : (M.1.map (Ideal.Quotient.mk P.1)).height + 1 ≤ (N.1.map (Ideal.Quotient.mk P.1)).height := by
    have := Ideal.isPrime_map_quotientMk_of_isPrime (I := P.1) (p := M.1) a
    have := Ideal.isPrime_map_quotientMk_of_isPrime (I := P.1) (p := N.1) (a.trans b.le)
    refine Ideal.height_add_one_le_of_lt_of_isPrime ((Ideal.map_mono b.le).lt_of_not_ge fun l => b.not_ge fun x h => ?_)
    exact (Ideal.mem_quotient_iff_mem a).1 (l (Ideal.mem_map_of_mem _ h))
  exact absurd ((add_le_add (le_add_self.trans (step le_rfl a)) le_rfl).trans ((step a.le b).trans le)) (by decide)

theorem exists_equation (P : Ideal R[X]) : ∃ f ∈ P, ∀ Q : Ideal R[X], Q.IsPrime → f ∈ Q → (∀ c, C c ∈ Q ↔ C c ∈ P) → P ≤ Q := by
  classical
  let p (n) := ∃ f ∈ P, (∀ m > n, f.coeff m = 0) ∧ C (f.coeff n) ∉ P
  obtain ⟨f, mem, H⟩ : ∃ f ∈ P, ∀ n, p n → ∃ d ≤ n, (∀ m > d, f.coeff m = 0) ∧ C (f.coeff d) ∉ P := by
    by_cases h : ∃ n, p n
    exacts [(Nat.find_spec h).imp fun _ a => ⟨a.1, fun _ b => ⟨_, Nat.find_le b, a.2⟩⟩, ⟨0, zero_mem _, fun n a => absurd ⟨n, a⟩ h⟩]
  refine ⟨f, mem, fun Q prime fQ same g => ?_⟩
  suffices ∀ n (g : R[X]), (∀ m ≥ n, g.coeff m = 0) → g ∈ P → g ∈ Q from this (g.natDegree + 1) g fun _ => coeff_eq_zero_of_natDegree_lt
  intro n
  induction n with
  | zero => exact fun g z _ => (Polynomial.ext fun m => (z m m.zero_le).symm : 0 = g) ▸ zero_mem _
  | succ n ih =>
    intro g z m
    by_cases c : C (g.coeff n) ∈ P
    · exact (Q.sub_mem_iff_left (Q.mul_mem_right (X ^ n) ((same _).2 c))).1
        (ih _ (by simp only [coeff_sub, coeff_C_mul_X_pow]; grind) (sub_mem m (P.mul_mem_right _ c)))
    obtain ⟨d, le, z', no⟩ := H n ⟨g, m, z, c⟩
    refine (prime.mem_or_mem ((Q.sub_mem_iff_left (Q.mul_mem_left (C (g.coeff n) * X ^ (n - d)) fQ)).1
      (ih _ (fun i l => ?_) (sub_mem (P.mul_mem_left (C (f.coeff d)) m) (P.mul_mem_left _ mem))))).resolve_left (mt (same _).1 no)
    simp only [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', show n - d ≤ i by omega, ↓reduceIte]
    obtain rfl | lt := eq_or_lt_of_le l
    exacts [by rw [Nat.sub_sub_self le, mul_comm, sub_self], by simp [z i lt, z' (i - (n - d)) (by omega)]]

theorem NoCycles.polynomial [IsNoetherianRing R] (h : NoCycles R) : NoCycles R[X] := fun N c P ne => by
  let up (P : PrimeSpectrum R) : PrimeSpectrum R[X] := ⟨P.1.map C, inferInstance⟩
  let down := PrimeSpectrum.comap (C (R := R))
  have gc : GaloisConnection up down := fun _ _ => Ideal.map_le_iff_le_comap
  have mem (P f) : C f ∈ (up P).asIdeal ↔ f ∈ P.asIdeal := ⟨fun m => by simpa using Ideal.mem_map_C_iff.1 m 0, Ideal.mem_map_of_mem _⟩
  have le {P Q} (l : up P ≤ up Q) : P ≤ Q := fun _ m => (mem ..).1 (l ((mem ..).2 m))
  have vertical := h (N ∘ up) fun P f n Q m H => c (up P) (C f) (by rwa [mem]) _
    ⟨⟨gc.monotone_l m.1.1, (mem ..).2 m.1.2⟩, fun M a l => gc.l_le (m.2 ⟨gc.le_u a.1, a.2⟩ fun _ h => (mem ..).1 (l h))⟩ fun M n a => by
      have e : up (down M) = M := a.eq_of_le ⟨gc.monotone_l (gc.le_u a.1.1), (mem ..).2 a.1.2⟩ (gc.l_u_le M)
      exact e ▸ H (down M) (fun q => n (q ▸ e.symm)) ⟨⟨gc.le_u a.1.1, a.1.2⟩, fun K b l => le (e.le.trans (a.2 ⟨gc.monotone_l b.1, (mem ..).2 b.2⟩ (gc.l_le l)))⟩
  obtain ⟨f, m, H⟩ := exists_equation P.1
  by_cases n : f ∈ (up (down P)).asIdeal
  · have e := (gc.l_u_le P).antisymm (H _ (up _).2 n (mem _))
    exact e ▸ vertical (down P) fun z => ne (by rw [← e]; exact (congrArg (Ideal.map C) z).trans Ideal.map_bot)
  refine c _ f n P ⟨⟨gc.l_u_le P, m⟩, fun Q a l => H _ Q.2 a.2 fun _ => ⟨@l _, (gc.le_u a.1 ·)⟩⟩ fun Q ne a => ?_
  have no : ¬down Q ≤ down P := fun l => ne (a.eq_of_le ⟨gc.l_u_le P, m⟩ (H _ Q.2 a.1.2 fun _ => ⟨@l _, (gc.le_u a.1.1 ·)⟩)).symm
  exact ((covBy_of_minimal n a).eq_or_eq (gc.monotone_l (gc.le_u a.1.1)) (gc.l_u_le Q)).resolve_left (no <| le ·.le) ▸
    vertical (down Q) fun z => no (z.trans_le bot_le)

theorem noCycles (k σ : Type) [Field k] [Finite σ] : NoCycles (MvPolynomial σ k) :=
  Finite.induction_empty_option (P := fun σ => NoCycles (MvPolynomial σ k)) (fun e h => h.congr (MvPolynomial.renameEquiv k e.symm).toRingEquiv)
    (.congr (fun _ _ P ne => absurd (Ideal.eq_bot_of_prime P.1) ne) (MvPolynomial.isEmptyRingEquiv k _))
    (fun h => h.polynomial.congr (MvPolynomial.optionEquivLeft k _).toRingEquiv) σ

end

variable {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R] {X : Variety k} [X.Projective] {x y : X.Point}

theorem NoCycles.single_mem (h : NoCycles R) (u : X.A →ₐ[k] R) (top : X.irr.map u = ⊤) (gen : ∀ t : X.Form, t.val ∈ x.ideal ↔ u t.val = 0) {s : X.Form}
    (one : u s.val = 1) (onto : ∀ f, ∃ (n : ℕ) (r : X.Form), r.deg = n • s.deg ∧ u r.val = f) (lt : x < y) :
    .single y 1 ∈ on {w | x ≤ w ∧ s.val ∈ w.ideal} ⊔ rat (Ici x) := by
  set N := on {w | x ≤ w ∧ s.val ∈ w.ideal} ⊔ rat (Ici x)
  choose n r deg val using onto
  let pt (P : PrimeSpectrum R) : X.Point := .of (P.1.comap u) fun l => P.2.ne_top (top_le_iff.1 (top ▸ Ideal.map_le_iff_le_comap.2 l))
  have mem (P) (t : X.Form) : t.val ∈ (pt P).ideal ↔ u t.val ∈ P.1 := mem_core t.mem
  have le {P Q} : pt P ≤ pt Q ↔ P ≤ Q := ⟨fun l f => by simpa only [mem, val] using @l (r f).val, fun l => le_of_forms fun t => by simpa only [mem] using @l _⟩
  have ge (P) : x ≤ pt P := le_of_forms fun t m => by simp only [mem, (gen t).1 m, zero_mem]
  have off (P) : s.val ∉ (pt P).ideal := by rw [mem, one]; exact P.1.one_notMem
  have surj {y} (l : x ≤ y) (no : s.val ∉ y.ideal) : ∃ P, pt P = y := by
    have key {a b : X.Form} (i j : ℕ) (d : a.deg + i • s.deg = b.deg + j • s.deg) (e : u a.val = u b.val) (m : a.val ∈ y.ideal) : b.val ∈ y.ideal :=
      (y.isPrime.mem_or_mem ((y.ideal.sub_mem_iff_right (y.ideal.mul_mem_right (s.val ^ i) m)).1 (l ((gen ⟨_, _, sub_mem (a * s ^ i).mem
        (X.mul_mem b.mem (s ^ j).mem d.symm)⟩).2 (by simp [one, e]))))).resolve_right (mt (y.isPrime.mem_of_pow_mem j) no)
    have mul (f g) : (r (f * g)).val ∈ y.ideal ↔ (r f).val ∈ y.ideal ∨ (r g).val ∈ y.ideal := .trans
      ⟨key (b := r f * r g) (n f + n g) (n (f * g)) (by simp only [deg, Form.deg_mul]; module) (by simp [val]),
        key (a := r f * r g) (n (f * g)) (n f + n g) (by simp only [deg, Form.deg_mul]; module) (by simp [val])⟩ y.isPrime.mul_mem_iff_mem_or_mem
    let P : PrimeSpectrum R := ⟨⟨⟨⟨{f | (r f).val ∈ y.ideal}, fun {f g} a b =>
      key (a := ⟨(n f + n g) • s.deg, _, add_mem (X.mul_mem (r f).mem (X.pow_mem s.mem (n g)) (by rw [deg]; module))
        (X.mul_mem (r g).mem (X.pow_mem s.mem (n f)) (by rw [deg]; module))⟩) (n (f + g)) (n f + n g) (by simp only [deg]; module) (by simp [val, one])
        (add_mem (y.ideal.mul_mem_right _ a) (y.ideal.mul_mem_right _ b))⟩, key (a := ⟨(r 0).deg, 0, zero_mem _⟩) 0 0 rfl (by simp [val]) (zero_mem _)⟩,
      fun _ _ m => (mul ..).2 (.inr m)⟩, (Ideal.ne_top_iff_one _).2 fun m => y.ideal.one_notMem (key (a := r 1) (b := 1) 0 (n 1) (by simp [deg]) (by simp [val]) m), (mul _ _).1⟩
    refine ⟨P, Point.ext_forms fun t => ?_⟩
    obtain ⟨H, amp⟩ := X.exists_ample
    have := amp.avoid (I := ⊤) (toFinite {y, pt P}) (by simp)
    obtain ⟨j, ⟨a, da, -, na⟩, b, db, -, nb⟩ := ((this t.deg).and (this 0)).exists
    have d : (t * Form.mk _ b db * r (u a)).deg + n (u t.val * u b) • s.deg = (Form.mk _ a da * r (u t.val * u b)).deg + n (u a) • s.deg := by
      simp only [deg, Form.deg_mul]; module
    have := Iff.intro (key _ _ d (by simp [val, mul_comm])) (key _ _ d.symm (by simp [val, mul_comm]))
    have A : (r (u a)).val ∉ y.ideal := mt (mem P (Form.mk _ a da)).2 (na _ (.inr rfl))
    have B : (r (u b)).val ∉ y.ideal := mt (mem P ⟨_, b, db⟩).2 (nb _ (.inr rfl))
    simp only [Form.val_mul, y.isPrime.mul_mem_iff_mem_or_mem, mul, A, B, na y (.inl rfl), nb y (.inl rfl), or_false, false_or] at this
    exact (mem P t).trans this.symm
  have bound {y} (l : x ≤ y) (m : s.val ∈ y.ideal) : .single y 1 ∈ N := Submodule.mem_sup_left (single_on (by exact ⟨l, m⟩) 1)
  by_cases m : s.val ∈ y.ideal
  · exact bound lt.le m
  obtain ⟨P, rfl⟩ := surj lt.le m
  refine h (fun P => .single (pt P) 1 ∈ N) (fun P f no Q min H => ?_) P fun z => lt.not_ge (le_of_forms fun t => by simp [mem, gen, z])
  have no : (r f).val ∉ (pt P).ideal := by rwa [mem, val]
  have ne : div (pt P) (r f) (pt Q) ≠ 0 := by
    have m : (r f).val ∈ (pt Q).ideal := by simpa only [mem, val] using min.1.2
    refine (div_apply_ne_zero no).2 ⟨covBy_iff.2 ⟨le.2 min.1.1, Point.dim_of_minimal (y := pt Q) no ⟨⟨le.2 min.1.1, m⟩, fun y a l => ?_⟩⟩, m⟩
    obtain ⟨M, rfl⟩ := surj ((ge P).trans a.1) (mt (@l _) (off Q))
    exact le.2 (min.2 (by simpa only [le, mem, val] using a) (le.1 l))
  have all : div (pt P) (r f) ∈ N := (N.sub_mem_iff_left (div_form_pow (off P) (n f) ▸ nsmul_mem (Submodule.mem_sup_left
    (on_mono (T := {w | x ≤ w ∧ s.val ∈ w.ideal}) (div_on (off P)) fun _ a => ⟨(ge P).trans a.1.le, a.2⟩)) _)).1
    (Submodule.mem_sup_right (SModEq.sub_mem.1 (div_rat (S := Ici x) (t := s ^ n f) (ge P) no (mt ((pt P).isPrime.mem_of_pow_mem _) (off P)) (deg f))))
  rw [← Finsupp.single_add_erase (pt Q) (div _ _), N.add_mem_iff_left, ← Finsupp.smul_single_one, N.smul_mem_iff ne] at all
  · exact all
  classical
  refine on_mem .id (Finsupp.mem_supported_support ℂ _) fun y a => ?_
  simp only [Finsupp.support_erase, Finset.mem_coe, Finset.mem_erase, Finsupp.mem_support_iff, div_apply_ne_zero no] at a
  obtain ⟨ne, c, z⟩ := a
  by_cases m : s.val ∈ y.ideal
  · exact bound ((ge P).trans c.le) m
  obtain ⟨M, rfl⟩ := surj ((ge P).trans c.le) m
  exact H M (ne <| congrArg pt ·) ⟨⟨le.1 c.le, by rwa [mem, val] at z⟩, fun K a l =>
    le.1 ((c.eq_or_eq (le.2 a.1) (le.2 l)).resolve_left fun e => no (by rw [← e, mem, val]; exact a.2)).ge⟩

theorem exists_boundary {σ : Type} [Finite σ] (u : X.A →ₐ[k] MvPolynomial σ k) (top : X.irr.map u = ⊤) (gen : ∀ t : X.Form, t.val ∈ x.ideal ↔ u t.val = 0)
    (s : X.Form) (coord : ∀ i, ∀ y ≥ x, s.val ∉ y.ideal → ∃ n ≠ 0, ∃ r p : X.Form, r.deg = p.deg ∧ p.val ∉ y.ideal ∧ u r.val = .X i ^ n * u p.val) (lt : x < y) :
    ∃ z ∈ on {w | x ≤ w ∧ s.val ∈ w.ideal}, .single y 1 ≡ z [SMOD rat (Ici x)] := by
  let P := space k (Option σ)
  let t (i : Option σ) := (X.snd P).form ⟨(1 : ℤ), MvPolynomial.X i, MvPolynomial.isWeightedHomogeneous_X k _ i⟩
  have irr : P.irr = Ideal.span (range (MvPolynomial.X (R := k) (σ := Option σ))) :=
    show ∏ _ : Unit, Ideal.span (MvPolynomial.X (R := k) (σ := Option σ) '' .univ) = _ by simp
  obtain ⟨v, left, right⟩ : ∃ v : (X.prod P).A →ₐ[k] MvPolynomial σ k, (∀ a, v ((X.fst P).ring a) = u a) ∧ ∀ i, v (t i).val = i.elim 1 .X :=
    ⟨Algebra.TensorProduct.productMap u (MvPolynomial.aeval (Option.elim · 1 .X)), fun _ => Algebra.TensorProduct.productMap_left_apply ..,
      fun i => (Algebra.TensorProduct.productMap_right_apply ..).trans (MvPolynomial.aeval_X _ i)⟩
  have top' : (X.prod P).irr.map v = ⊤ := top_le_iff.1 (top.ge.trans (Ideal.map_le_iff_le_comap.2 fun a m => by
    have : (X.fst P).ring a * (t none).val ∈ (X.prod P).irr :=
      Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ m) (Ideal.mem_map_of_mem (X.snd P).ring (irr.ge (Ideal.subset_span ⟨none, rfl⟩)))
    simpa only [map_mul, left, right, Option.elim, mul_one, Ideal.mem_comap] using Ideal.mem_map_of_mem v this))
  have := RingHom.ker_isPrime v
  obtain ⟨w, mem⟩ : ∃ w : (X.prod P).Point, ∀ t : (X.prod P).Form, t.val ∈ w.ideal ↔ v t.val = 0 :=
    ⟨.of (RingHom.ker v) fun l => top_ne_bot (top'.symm.trans ((Ideal.map_eq_bot_iff_le_ker v).2 l)), fun t => mem_core t.mem⟩
  obtain rfl : (X.fst P).pt w = x := Point.ext_forms fun t => (Map.mem_pt _ t.mem).trans ((mem ((X.fst P).form t)).trans (by rw [Map.form_val, left, gen]))
  obtain ⟨z, ⟨l, rfl⟩, max⟩ := exists_maximal_of_wellFoundedGT _ ((X.fst P).exists_ge lt.le)
  obtain ⟨n, ne, e⟩ := direct_single (X.fst P) z
  have ne : (n : ℂ) ≠ 0 := mod_cast ne.2 ((Map.dim_pt_eq_iff _).2 fun y a e => (max ⟨l.trans a, e⟩ a).antisymm a)
  obtain ⟨a, o, b, r, sum⟩ := Submodule.mem_sup.1 <| (noCycles k σ).single_mem (s := t none) (y := z) v top' mem (right none) (fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨0, ⟨0, algebraMap k _ c, SetLike.algebraMap_mem_graded ..⟩, (zero_nsmul _).symm, v.commutes c⟩
    | add _ _ A B =>
      obtain ⟨⟨i, a, p, rfl⟩, j, b, q, rfl⟩ := And.intro A B
      exact ⟨i + j, ⟨_, _, add_mem (Variety.mul_mem _ a.mem (Variety.pow_mem _ (t none).mem j) (by rw [p, add_nsmul]))
        (Variety.mul_mem _ (Variety.pow_mem _ (t none).mem i) b.mem (by rw [q, add_nsmul]))⟩, rfl, by simp [right]⟩
    | mul_X _ i A => obtain ⟨j, a, p, rfl⟩ := A; exact ⟨j + 1, a * t i, by rw [succ_nsmul, ← p]; rfl, by simp [right]⟩) (l.lt_of_ne fun e => lt.ne (congrArg _ e))
  refine ⟨(n : ℂ)⁻¹ • direct (X.fst P) a, Submodule.smul_mem _ _ (direct_on _ (S := {y | w ≤ y ∧ (t none).val ∈ y.ideal})
    (fun y ⟨l, m⟩ => ⟨Map.pt_mono _ l, by_contra fun no => ?_⟩) o), ?_⟩
  · refine (X.snd P).irr_not_le y (irr.le.trans (Ideal.span_le.2 (range_subset_iff.2 (Option.rec m fun i => ?_))))
    obtain ⟨n, ne, r, p, d, no, e⟩ := coord i _ (Map.pt_mono _ l) no
    have := l ((mem ⟨_, _, sub_mem (t i ^ n * (X.fst P).form p).mem (Variety.mul_mem _ (t none ^ n).mem ((X.fst P).map_mem (d ▸ r.mem)) rfl)⟩).2
      (by simp only [map_sub, map_mul, map_pow, Form.val_mul, Form.val_pow, Map.form_val, left, right, e, Option.elim]; simp))
    exact y.isPrime.mem_of_pow_mem n ((y.isPrime.mem_or_mem ((y.ideal.sub_mem_iff_left (y.ideal.mul_mem_right _
      (y.ideal.pow_mem_of_mem m n (Nat.pos_of_ne_zero ne)))).1 this)).resolve_right (mt (Map.mem_pt _ p.mem).2 no))
  rw [← inv_smul_smul₀ ne (Finsupp.single _ _), ← e, ← sum]
  exact (direct_rat _ (mapsTo_Ici _) (SModEq.sub_mem.2 (by simpa))).smul _

end ArthurParameters.Chow
