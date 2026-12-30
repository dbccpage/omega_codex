import Gln.ArtinConjecture.AllFields.GaloisPoints.DimensionByDerivations
import Gln.ArtinConjecture.AllFields.GaloisPoints.Semicontinuity
noncomputable section
namespace ArtinAllFields.Gal.TriangularWordDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Finset
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R α : Type} [CommRing R]

theorem sum_mem {G : Submonoid (Mat n R)} (sd : Bool) (φ : Fin (n + 1) × Fin (n + 1) → R) (s : Finset (Fin (n + 1) × Fin (n + 1)))
    (h : ∀ c ∈ s, 1 + Matrix.single c.1 c.2 (φ c) ∈ G ∧ ¬ Out sd c.1 c.2) : 1 + ∑ c ∈ s, Matrix.single c.1 c.2 (φ c) ∈ G := by
  induction s using induction_on_max_value fun c : Fin (n + 1) × Fin (n + 1) => if sd then (c.1 + c.2 : ℤ) else -(c.1 + c.2)
  · simp
  rename_i c s hc mx ih
  rw [forall_mem_insert] at h
  have : Matrix.single c.1 c.2 (φ c) * ∑ c ∈ s, Matrix.single c.1 c.2 (φ c) = 0 := (mul_sum ..).trans <| sum_eq_zero fun d hd => by
    apply Matrix.single_mul_single_of_ne
    have a := mx d hd; have b := h.1.2; have e := (h.2 d hd).2
    have : ¬ (c.1 = d.1 ∧ c.2 = d.2) := fun e => hc (Prod.ext e.1 e.2 ▸ hd)
    cases sd <;> simp only [Out, Bool.false_eq_true, if_true, if_false] at a b e <;> omega
  convert mul_mem h.1.1 (ih h.2) using 1
  rw [sum_insert hc, add_mul, one_mul, mul_add, this, mul_one]; abel

variable (n) in
abbrev Pos (sd : Bool) : Type := {c : Fin (n + 1) × Fin (n + 1) // ¬ Out sd c.1 c.2}
def dg {sd} (i : Fin (n + 1)) : Pos n sd := ⟨(i, i), by simp [Out]⟩
theorem card_pos (sd) : Fintype.card (Pos n sd) * 2 = (n + 1) * (n + 2) := by
  have : Fintype.card (Pos n sd) = Fintype.card {c : Fin (n + 1) × Fin (n + 1) // c.1 ≤ c.2} := by
    cases sd
    exacts [Fintype.card_congr ((Equiv.prodComm _ _).subtypeEquiv (by simp [Out])), Fintype.card_congr (.subtypeEquivRight (by simp [Out]))]
  rw [this, ← Fintype.card_congr Sym2.sortEquiv, Sym2.card, Fintype.card_fin, ← Nat.add_one_mul_choose_eq, Nat.choose_one_right, mul_comm]

def letter {sd} (u : Rˣ) (c : Pos n sd × Bool) : Mat n R := 1 + Matrix.single c.1.1.1 c.1.1.2 ((bif c.2 then u else u⁻¹).1 - 1)
def val (u : R) (c : Fin (n + 1) × Fin (n + 1)) (m : ℕ) : R := u ^ m * if c.1 = c.2 then 1 else u - 1

theorem exists_mem {sd} {u : Rˣ} {G : Submonoid (Mat n R)} (h : ∀ c : Pos n sd × Bool, letter u c ∈ G) (a : Pos n sd → ℕ) :
    ∃ x ∈ G, ∀ c : Pos n sd, x c.1.1 c.1.2 = val u.1 c.1 (a c) := by
  obtain ⟨a, rfl⟩ := Subtype.val_injective.surjective_comp_right a
  have d (i : Fin (n + 1)) (x : R) : 1 + Matrix.single i i (x - 1) = .diagonal fun j => if i = j then x else 1 := by
    ext j l; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply]; clear * -; grind
  refine ⟨_, sum_mem sd (fun c => val u.1 c (a c) - (1 : Mat n R) c.1 c.2) {c | ¬ Out sd c.1 c.2} fun ⟨i, l⟩ m => ⟨?_, (mem_filter.1 m).2⟩, fun c => ?_⟩
  swap
  · simp [Matrix.sum_apply, Matrix.single_apply, ← Prod.ext_iff, c.2]
  generalize a _ = k
  have U := h (dg i, true)
  have U' := h (dg i, false)
  simp only [letter, dg, d, cond_true, cond_false] at U U'
  obtain rfl | ne := eq_or_ne i l
  · simpa [val, d, Matrix.diagonal_pow, Pi.pow_def] using pow_mem U k
  induction k with
  | zero => simpa [val, ne, letter] using h (⟨_, (mem_filter.1 m).2⟩, true)
  | succ k ih =>
    convert mul_mem (mul_mem U ih) U' using 1
    ext x y
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, val, if_neg ne, pow_succ]
    clear * - ne; have := u.mul_inv; grind

variable [IsCNL R]

theorem exists_min {I : Ideal R} {z : Point R} (h : I ≤ z.ker) : ∃ y : Point R, y.ker ∈ I.minimalPrimes ∧ y.ker ≤ z.ker :=
  let ⟨P, m⟩ := Ideal.exists_minimalPrimes_le h
  have := m.1.1.1
  ⟨.ofPrime P, by rwa [Point.ker_ofPrime]⟩

theorem exists_params (m : ℕ) (I : Set R) (h : ∀ z : Point R, I ⊆ z.ker → z.dim ≤ m) :
    ∃ Z : Finset R, (∀ x ∈ Z, x ∈ maximalIdeal R) ∧ #Z ≤ m ∧ ∀ z : Point R, I ⊆ z.ker → (∀ x ∈ Z, x ∈ z.ker) → z.dim = 0 := by
  classical
  induction m generalizing I with
  | zero => exact ⟨∅, by simpa using h⟩
  | succ m ih =>
    obtain ⟨x, hx, av⟩ := Set.not_subset.1 (mt (Ideal.subset_union_prime_finite (f := id) (I := maximalIdeal R)
      (((Ideal.span I).finite_minimalPrimes_of_isNoetherianRing R).sep (¬ maximalIdeal R ≤ ·)) ⊥ ⊥ fun _ a _ _ => a.1.1.1).1 fun ⟨_, a, c⟩ => a.2 c)
    obtain ⟨Z, a, c, H⟩ := ih (insert x I) fun z l => by
      rw [Set.insert_subset_iff] at l
      obtain ⟨y, mn, le⟩ := exists_min (Ideal.span_le.2 l.2)
      obtain lt | e := le.lt_or_eq
      · exact Nat.le_of_lt_succ ((Point.dim_lt lt).trans_le (h y (Ideal.span_le.1 mn.1.2)))
      have : z.ker.IsMaximal := (maximalIdeal.isMaximal R).eq_of_le (J := z.ker) Ideal.IsPrime.ne_top'
        (by_contra fun c => av (Set.mem_iUnion₂.2 ⟨z.ker, ⟨e ▸ mn, c⟩, l.1⟩)) ▸ inferInstance
      simp [Point.dim, ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 this)]
    refine ⟨insert x Z, ?_⟩
    simp only [forall_mem_insert]
    exact ⟨⟨hx, a⟩, (card_insert_le _ _).trans (by omega), fun z l k => H z (Set.insert_subset k.1 l) k.2⟩

theorem cuts {ϖ : R} (hϖ : ϖ ∈ maximalIdeal R) (u : Finset R) (hu : ∀ x ∈ u, x ∈ maximalIdeal R) (Q : α → Point R) (big : ∀ a, #u < (Q a).dim)
    (h : ∀ a (z : Point R), (Q a).ker ≤ z.ker → (∀ x ∈ u, x ∈ z.ker) → ϖ ∈ z.ker → z.dim = 0) :
    ∃ C : α → Point R, (∀ a, (Q a).ker ≤ (C a).ker ∧ (∀ x ∈ u, x ∈ (C a).ker) ∧ ϖ ∉ (C a).ker) ∧
      ∀ z : Point R, ⨅ a, (C a).ker ≤ z.ker → ∃ y : Point R, ⨅ a, (Q a).ker ≤ y.ker ∧ z.dim + #u ≤ y.dim := by
  classical
  induction u using Finset.induction generalizing Q with
  | empty => exact ⟨Q, fun a => ⟨le_rfl, by simp, fun m => (big a).ne' (h a _ le_rfl (by simp) m)⟩, fun z l => ⟨z, l, le_rfl⟩⟩
  | insert x u hx ih =>
    simp only [forall_mem_insert, card_insert_of_notMem hx] at hu h big ⊢
    choose Q' l m d using fun a => (Q a).exists_cut {x} fun _ a => mem_singleton.1 a ▸ hu.1
    simp only [mem_singleton, forall_eq, card_singleton] at m d
    obtain ⟨C, c, H⟩ := ih hu.2 Q' (fun a => Nat.lt_of_succ_lt_succ ((big a).trans_le (d a))) fun a z le k => h a z ((l a).trans le) ⟨le (m a), k⟩
    refine ⟨C, fun a => ⟨(l a).trans (c a).1, ⟨(c a).1 (m a), (c a).2.1⟩, (c a).2.2⟩, fun z le => ?_⟩
    obtain ⟨y, le, k⟩ := H z le
    obtain ⟨y', mn, le'⟩ := exists_min ((iInf_mono l).trans le)
    refine ⟨y', mn.1.2, k.trans_lt (Point.dim_lt (le'.lt_of_ne fun e => ?_))⟩
    obtain ⟨s, hs, k⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes mn (e.ge (le (Ideal.mem_iInf.2 m)))
    refine hs (Ideal.mem_iInf.2 fun a => (Ideal.IsPrime.mem_or_mem' (Ideal.mem_iInf.1 k a)).resolve_left fun c => ?_)
    obtain ⟨w, l, m, d⟩ := (Q a).exists_cut (insert ϖ u) ((forall_mem_insert ..).2 ⟨hϖ, hu.2⟩)
    rw [forall_mem_insert] at m
    have := h a w l ⟨l c, m.2⟩ m.1; have := big a; have := card_insert_le ϖ u
    omega

theorem grid {ϖ q : R} (hϖ : ϖ ∈ maximalIdeal R) (X : α → ℕ → R) (C : (α → ℕ) → Point R) (h : ∀ a, ϖ ∉ (C a).ker ∧ q ∈ (C a).ker ∧ ∀ c, X c (a c) ∈ (C a).ker)
    (inj : ∀ (z : Point R) c k l, k < l → q ∈ z.ker → X c k ∈ z.ker → X c l ∈ z.ker → ϖ ∈ z.ker) (s : Finset α) (a₀ : α → ℕ) :
    ∃ z : Point R, ⨅ a : {a : α → ℕ // ∀ c ∉ s, a c = a₀ c}, (C a).ker ≤ z.ker ∧ ϖ ∉ z.ker ∧ #s < z.dim := by
  classical
  induction s using Finset.induction generalizing a₀ with
  | empty =>
    refine ⟨C a₀, iInf_le_of_le ⟨a₀, fun _ _ => rfl⟩ le_rfl, (h _).1, (Point.dim_lt (z := .ofPrime (maximalIdeal R)) ?_).pos⟩
    rw [Point.ker_ofPrime]; exact (le_maximalIdeal Ideal.IsPrime.ne_top').lt_of_ne fun e => (h _).1 (e.ge hϖ)
  | insert c s hc ih =>
    choose z l ne d using fun m => ih (Function.update a₀ c m)
    have x m : X c m ∈ (z m).ker := l m (Ideal.mem_iInf.2 fun a => by simpa [a.2 c hc] using (h a).2.2 c)
    set I := ⨅ a : {a : α → ℕ // ∀ e ∉ insert c s, a e = a₀ e}, (C a).ker
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective (f := fun m => (z m).ker) (.of_lt_imp_ne fun k m lt e =>
      ne k (inj _ c k m lt (l k (Ideal.mem_iInf.2 fun a => (h a).2.1)) (x k) (e.ge (x m))))).exists_notMem_finite (I.finite_minimalPrimes_of_isNoetherianRing R)
    obtain ⟨y, mn, le⟩ := exists_min (I := I) (z := z m) fun t ht => l m (Ideal.mem_iInf.2 fun a => Ideal.mem_iInf.1 ht ⟨a.1, fun e k => by
      rw [mem_insert, not_or] at k; simp [a.2 e k.2, k.1]⟩)
    exact ⟨y, mn.1.2, fun a => ne m (le a), Nat.lt_of_le_of_lt (card_insert_of_notMem hc ▸ d m) (Point.dim_lt (le.lt_of_ne fun e => hm (by rwa [e] at mn)))⟩

theorem val_inj {u : Rˣ} (hu : u.1 - 1 ∈ maximalIdeal R) (z : Point R) (hp : (p : R) ∈ z.ker) {c : Fin (n + 1) × _} {k l} (lt : k < l)
    (e : z.f (val u c k) = z.f (val u c l)) : u.1 - 1 ∈ z.ker := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  simp only [val, map_mul, mul_eq_mul_right_iff] at e
  obtain e | e := e
  · refine (RingHom.sub_mem_ker_iff _).2 (Univ.eq_of_pow_eq (p := p) z.f (by simpa using hp) (Ideal.Quotient.eq.2 hu) rfl (m := m) (by omega) ?_)
    simpa [pow_add, (u.isUnit.map z.f).ne_zero] using e
  · split_ifs at e
    exacts [by simp at e, e]

set_option maxHeartbeats 600000 in
theorem dense [ResFin p R] [IsDomain R] {V : Type} [Fintype V] (side : V → Bool) {r : ℕ}
    (hr : (n + 1) * (n + 2) ≤ r) (M : V → Fin (r + 1) → Mat n R) (ht : ∀ v a, M v a ∈ tri n R (side v))
    (h1 : ∀ v a i l, (M v a - 1) i l ∈ maximalIdeal R) (y : Point R) (hy : (p : R) ∈ y.ker)
    (hd : ∀ z : Point R, (p : R) ∈ z.ker → (∀ v a, (M v a).map z.f = 1) →
      2 * z.dim + Fintype.card V * (r + 1) * ((n + 1) * (n + 2)) ≤ 2 * y.dim) {f : R}
    (hf : ∀ w : V → List (Fin r), f ∈ Ideal.span {x | ∃ v i l, (M v 0 - ((w v).map fun a => M v a.succ).prod) i l = x}) :
    f = 0 := by
  classical
  obtain _ | ⟨⟨v₀⟩⟩ := isEmpty_or_nonempty V
  · simpa using hf fun _ => []
  have (v : V) : ∃ π : Fin r → Pos n (side v) × Bool, Function.Surjective π :=
    have : Nonempty (Pos n (side v)) := ⟨dg 0⟩
    ⟨_, Function.invFun_surjective (Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_prod, Fintype.card_bool, card_pos, Fintype.card_fin])).some.2⟩
  choose π su using this
  obtain ⟨a₀, e₀⟩ := su v₀ (dg 0, true)
  obtain ⟨u, hu⟩ : IsUnit (M v₀ a₀.succ 0 0) := isUnit_of_mem_nonunits_one_sub_self _ (by simpa using neg_mem (h1 v₀ a₀.succ 0 0))
  have hϖ : u.1 - 1 ∈ maximalIdeal R := hu ▸ h1 v₀ a₀.succ 0 0
  let C := (v : V) × Pos n (side v)
  have cC : Fintype.card C * 2 = Fintype.card V * ((n + 1) * (n + 2)) := by rw [Fintype.card_sigma, sum_mul]; simp only [card_pos]; simp
  have sub (z : Point R) a c : a - c ∈ z.ker ↔ z.f a = z.f c := RingHom.sub_mem_ker_iff _
  have ext (z : Point R) v a x (t : x ∈ tri n R (side v)) (h : ∀ c : Pos n (side v), M v a c.1.1 c.1.2 - x c.1.1 c.1.2 ∈ z.ker) :
      z.f.mapMatrix (M v a) = z.f.mapMatrix x := Matrix.ext fun i l => (em (Out (side v) i l)).elim
    (fun o => congrArg z.f ((ht v a i l o).trans (t i l o).symm)) fun o => (sub ..).1 (h ⟨(i, l), o⟩)
  have t1 s : 1 ∈ tri n R s := fun i l o => Matrix.one_apply_ne (by rintro rfl; simp [Out] at o)
  have l1 (z : Point R) (h : u.1 - 1 ∈ z.ker) v a : z.f.mapMatrix (letter u (π v a)) = 1 := by
    rw [sub] at h
    obtain ⟨c, _ | _⟩ := π v a <;> rw [letter, map_add] <;> simp [h]
  let X := Set.range fun c : C × Fin (r + 1) => (M c.1.1 c.2 - 1) c.1.2.1.1 c.1.2.1.2
  replace hd (z : Point R) (h : insert (p : R) X ⊆ z.ker) : z.dim + (Fintype.card C * r + Fintype.card C) ≤ y.dim := by
    have := hd z (h (.inl rfl)) fun v a => (ext z v a 1 (t1 _) fun c => h (.inr ⟨(⟨v, c⟩, a), rfl⟩)).trans (map_one _)
    rw [mul_right_comm, ← cC] at this; linarith
  obtain ⟨o, ho⟩ : ∃ o : Point R, o.ker = maximalIdeal R := ⟨_, Point.ker_ofPrime _⟩
  obtain ⟨g, hg⟩ : ∃ o : Point R, o.ker = ⊥ := ⟨_, Point.ker_ofPrime _⟩
  have := hd o (ho ▸ Set.insert_subset (ResFin.p_mem p R) (Set.range_subset_iff.2 fun _ => h1 _ _ _ _))
  obtain ⟨Z, mZ, cZ, hZ⟩ := exists_params _ _ fun z h => Nat.le_sub_of_add_le (hd z h)
  obtain ⟨U, mU, cU, hU⟩ : ∃ U : Finset R, (∀ x ∈ U, x ∈ maximalIdeal R) ∧ #U + Fintype.card C < g.dim ∧ ∀ z : Point R, (∀ x ∈ U, x ∈ z.ker) →
      (p : R) ∈ z.ker ∧ (∀ x ∈ Z, x ∈ z.ker) ∧ ∀ v a, z.f.mapMatrix (M v a.succ) = z.f.mapMatrix (letter u (π v a)) := by
    let L := univ.image fun c : C × Fin r => M c.1.1 c.2.succ c.1.2.1.1 c.1.2.1.2 - letter u (π c.1.1 c.2) c.1.2.1.1 c.1.2.1.2
    have er (s : Finset R) (I : Ideal R) : (∀ x ∈ s.erase 0, x ∈ I) ↔ ∀ x ∈ s, x ∈ I := forall_congr' fun x => by by_cases e : x = 0 <;> simp [e]
    refine ⟨erase {(p : R)} 0 ∪ (Z ∪ L.erase 0), ?_, ?_, ?_⟩ <;> try simp only [forall_mem_union, er, mem_singleton, forall_eq]
    · exact ⟨ResFin.p_mem p R, mZ, forall_mem_image.2 fun c _ => ho.le ((sub ..).2 (((sub ..).1 (ho.ge (h1 _ _ _ _))).trans
        (congrFun₂ ((map_one o.f.mapMatrix).trans (l1 o (ho.ge hϖ) c.1.1 c.2).symm) _ _)))⟩
    · have a : #(L.erase 0) < Fintype.card C * r :=
        (card_erase_lt_of_mem (mem_image.2 ⟨(⟨v₀, dg 0⟩, a₀), mem_univ _, by simp [e₀, letter, dg, hu]⟩)).trans_le (card_image_le.trans (by simp))
      have : y.dim + #(erase {(p : R)} 0) ≤ g.dim := by
        by_cases e : (p : R) = 0
        · simpa [e] using Point.dim_le (z := y) (hg.trans_le bot_le)
        · simpa [Ne.symm e] using Point.dim_lt (z := y) (hg.trans_lt (Ne.bot_lt fun c => e (c.le hy)))
      have := card_union_le Z (L.erase 0); have := card_union_le (erase {(p : R)} 0) (Z ∪ L.erase 0)
      omega
    · exact fun z h => ⟨h.1, h.2.1, fun v a => ext z v _ _ (add_mem (t1 _) fun i l o => if_neg fun e => (π v a).1.2 (by rwa [e.1, e.2]))
        fun c => h.2.2 _ (mem_image.2 ⟨(⟨v, c⟩, a), mem_univ _, rfl⟩)⟩
  have (a : C → ℕ) : ∃ Q : Point R, f ∈ Q.ker ∧ g.dim ≤ Q.dim + Fintype.card C ∧ ∀ z : Point R, Q.ker ≤ z.ker → (∀ x ∈ U, x ∈ z.ker) →
      ∀ c : C, M c.1 0 c.2.1.1 c.2.1.2 - val u.1 c.2.1 (a c) ∈ z.ker := by
    have (v : V) := exists_mem (u := u) (G := MonoidHom.mrange (FreeMonoid.lift fun a => letter u (π v a))) ((su v).forall.2 fun a => ⟨.of a, rfl⟩) fun c => a ⟨v, c⟩
    simp only [MonoidHom.mem_mrange, exists_exists_eq_and, FreeMonoid.lift_apply] at this
    choose w hw using this
    let W v := ((w v).toList.map fun a => M v a.succ).prod
    have o1 v a : o.f.mapMatrix (M v a) = 1 := (ext o v a 1 (t1 _) fun _ => ho.ge (h1 _ _ _ _)).trans (map_one _)
    obtain ⟨Q, -, m, d⟩ := g.exists_cut (univ.image fun c : C => M c.1 0 c.2.1.1 c.2.1.2 - W c.1 c.2.1.1 c.2.1.2) (forall_mem_image.2 fun c _ =>
      have : o.f.mapMatrix (M c.1 0) = o.f.mapMatrix (W c.1) := by simp only [W, map_list_prod, List.map_map, Function.comp_def, o1]; simp
      ho.le ((sub ..).2 (congrFun₂ this _ _)))
    replace m c := m _ (mem_image_of_mem _ (mem_univ c))
    refine ⟨Q, Ideal.span_le.2 ?_ (hf fun v => (w v).toList), d.trans (Nat.add_le_add_left card_image_le _), fun z l k c => ?_⟩
    · rintro _ ⟨v, i, l, rfl⟩
      exact (sub ..).2 (congrFun₂ (ext Q v 0 (W v) (List.prod_induction (· ∈ tri n R _) (fun _ _ a c => triangularAlgebraMul_eq_mul_of_triangular 0 a c ▸ (triangularAlgebraMul_mem_triangular 0 a c).1) (t1 _)
        (List.forall_mem_map.2 fun _ _ => ht _ _)) fun c => m ⟨v, c⟩) i l)
    · have : z.f.mapMatrix (W c.1) = z.f.mapMatrix ((w c.1).toList.map fun a => letter u (π c.1 a)).prod := by
        simp only [W, map_list_prod, List.map_map, Function.comp_def, (hU z k).2.2]
      rw [sub, (sub ..).1 (l (m c)), ← hw c.1 c.2]; exact congrFun₂ this _ _
  choose Q fQ dQ hQ using this
  have fin a (z : Point R) (l : (Q a).ker ≤ z.ker) (k : ∀ x ∈ U, x ∈ z.ker) (m : u.1 - 1 ∈ z.ker) : z.dim = 0 := by
    obtain ⟨a₁, a₂, a₃⟩ := hU z k
    refine hZ z (Set.insert_subset a₁ (Set.range_subset_iff.2 fun ⟨c, i⟩ => (sub ..).2 ?_)) a₂
    induction i using Fin.cases with
    | zero => rw [(sub ..).1 (hQ a z l k c)]; simp [val, apply_ite z.f, (sub ..).1 m, Matrix.one_apply]
    | succ i => exact congrFun₂ (((a₃ c.1 i).trans (l1 z m _ _)).trans (map_one z.f.mapMatrix).symm) _ _
  obtain ⟨K, hK, H⟩ := cuts hϖ U mU Q (fun a => Nat.lt_of_add_lt_add_right (cU.trans_le (dQ a))) fin
  obtain ⟨z, l, -, d⟩ := grid hϖ (fun (c : C) m => M c.1 0 c.2.1.1 c.2.1.2 - val u.1 c.2.1 m) K
    (fun a => ⟨(hK a).2.2, (hU _ (hK a).2.1).1, hQ a _ (hK a).1 (hK a).2.1⟩)
    (fun z c k l lt hp a b => val_inj hϖ z hp lt (((sub ..).1 a).symm.trans ((sub ..).1 b))) univ 0
  obtain ⟨x, l, d'⟩ := H z fun _ t => l (Ideal.mem_iInf.2 fun a => Ideal.mem_iInf.1 t a.1)
  obtain ⟨w, l', m, d''⟩ := (Q 0).exists_cut (insert (u.1 - 1) U) ((forall_mem_insert ..).2 ⟨hϖ, mU⟩)
  rw [forall_mem_insert] at m
  by_contra ne
  have := Point.dim_lt (z := x) (hg.trans_lt (Ne.bot_lt fun c => ne (c.le (l (Ideal.mem_iInf.2 fQ)))))
  have := fin 0 w l' m.2 m.1; have := card_insert_le (u.1 - 1) U; have := dQ 0
  rw [card_univ] at d
  omega

end ArtinAllFields.Gal.TriangularWordDensity
