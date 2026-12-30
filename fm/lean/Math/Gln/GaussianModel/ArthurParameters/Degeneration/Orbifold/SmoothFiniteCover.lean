import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.Bertini
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Function Filter
variable {k ι : Type} [Field k] {V W : Variety k} {θ : W.G} {J : ι → Ideal W.A}

theorem ideal_pt {f : Map V W} (h : Injective f.deg) (y : V.Point) : (f.pt y).ideal = y.ideal.comap f.ring :=
  le_antisymm core_le fun a m => W.O.mem_of_proj_mem fun g => (f.mem_pt (W.O.proj_mem g a)).2 <|
    W.O.proj_comm V.O f.ring h (fun _ _ => f.map_mem) g a ▸ V.O.proj_mem_of_mem (S := y.ideal) m _

theorem IsOrbifoldAmple.comap (h : IsOrbifoldAmple W θ) {f : Map V W} (s : Surjective f.deg) : IsOrbifoldAmple V (f.deg θ) := fun y => s.forall.2 fun g =>
  let ⟨m, n, pos, h⟩ := h (f.pt y) g
  ⟨m, n, pos, by simpa using f.mem_cone h⟩

theorem IsOrbifoldAmple.nsmul (h : IsOrbifoldAmple W θ) {N : ℕ} (p : 0 < N) : IsOrbifoldAmple W (N • θ) := fun y g =>
  let ⟨m, n, pos, h⟩ := h y g
  ⟨N * m, n, by positivity, by convert nsmul_mem h N using 1; module⟩

section
open scoped Nat

theorem IsOrbifoldAmple.eventually (h : IsOrbifoldAmple W θ) (g : W.G) : ∀ᶠ n : ℕ in atTop, W.Generated (n ! • (g + n • θ)) := by
  obtain ⟨_, s, H, cover⟩ := exists_forms_of_closed (X := W) isClosed_univ
    (P := fun s => ∀ᶠ n : ℕ in atTop, ∀ y : W.Point, s.val ∉ y.ideal → n ! • (g + n • θ) ∈ y.cone) fun x _ => by
      obtain ⟨⟨m, i, pos, a, ha, na⟩, j, l, pos', b, hb, nb⟩ := And.intro (h x g) (h x θ)
      refine ⟨⟨_, _, W.mul_mem ha hb rfl⟩, x.isPrime.mul_notMem na nb, ?_⟩
      filter_upwards [eventually_ge_atTop i, eventually_ge_atTop (m * (j + l))] with n le le' y ne
      obtain ⟨c, e⟩ := Nat.dvd_factorial (by positivity) le'
      obtain ⟨d, q⟩ := Nat.exists_eq_add_of_le (le.trans (Nat.le_mul_of_pos_left n pos))
      convert add_mem (nsmul_mem (Point.mem_cone.2 ⟨a, ha, mt (Ideal.mul_mem_right _ _) ne⟩) ((j + l) * c))
        (nsmul_mem (Point.mem_cone.2 ⟨b, hb, mt (Ideal.mul_mem_left _ _) ne⟩) (c * d)) using 1
      rw [e]; linear_combination (norm := module) ((j + l) * c) • congr($q • θ)
  exact (eventually_all.2 H).mono fun _ H y => (cover y trivial).elim (H · y)

theorem IsOrbifoldAmple.generated (h : IsOrbifoldAmple W θ) : ∃ N, 0 < N ∧ W.Generated ((N : ℕ) • θ) :=
  (h.eventually θ).exists.elim fun n H => ⟨n ! * (n + 1), by positivity, by convert H using 1; module⟩

theorem IsOrbifoldAmple.exists_add (h : IsOrbifoldAmple W θ) (g : W.G) : ∃ n : ℕ, IsOrbifoldAmple W (g + n • θ) := (h.eventually g).exists.elim fun n H => ⟨n + 1, fun y l =>
  let ⟨a, b, pos, h⟩ := h y l
  ⟨n ! * a, n ! * b, by positivity, by convert add_mem (nsmul_mem h n !) (H.nsmul b y) using 1; module⟩⟩

end

variable (W J) in
structure Cover where
  V : Variety k
  [domain : IsDomain V.A]
  f : Map V W
  [linear : f.Linear]
  [affine : f.Affine]
  finite : f.ring.Finite
  injective : Injective f.ring
  deg : Bijective f.deg
  sm (y : V.Point) : IsQuotientSmoothAt k (f.pt y).ideal ⊥ → IsQuotientSmoothAt k y.ideal ⊥ ∧ ∀ i, IsQuotientSmoothAt k (f.pt y).ideal (J i) → IsQuotientSmoothAt k y.ideal ((J i).map f.ring)

attribute [instance] Cover.domain Cover.linear Cover.affine

namespace Cover
variable (c : Cover W J)

instance [IsDomain W.A] : Inhabited (Cover W J) := ⟨W, .id W, .id _, injective_id, bijective_id, by simp +contextual⟩

abbrev comp (d : Cover c.V fun i => (J i).map c.f.ring) : Cover W J :=
  ⟨d.V, c.f.comp d.f, d.finite.comp c.finite, d.injective.comp c.injective, d.deg.comp c.deg, fun y => by
    rw [Map.pt_comp]
    exact fun h => (d.sm y (c.sm _ h).1).imp_right fun H i s => (J i).map_map c.f.ring d.f.ring ▸ H i ((c.sm _ h).2 i s)⟩

instance [Algebra.FiniteType k W.A] : Algebra.FiniteType k c.V.A := c.f.finiteType_of c.finite.to_finiteType
instance [AddGroup.FG W.G] : AddGroup.FG c.V.G := AddGroup.fg_of_surjective c.deg.2

theorem fg_zero [Algebra.FiniteType k W.A] (h : (W.deg 0).FG) : (c.V.deg 0).FG := by
  have := Algebra.FiniteType.isNoetherianRing k W.A
  refine c.f.sumsOf.fg_deg c.finite (c.deg.2.forall.2 fun g => ⟨(W.deg g).map c.f.alg.toLinearMap, .map _ ?_, fun s e => ⟨_, c.deg.1 e ▸ s.mem, rfl⟩⟩) 0
  obtain ⟨t, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := W.A) (W.deg g : Set W.A)).1 (IsNoetherian.noetherian _)
  exact W.O.fg_deg_of_span (ι := t) (d := fun _ => g) (v := Subtype.val) (fun i => l i.2)
    (fun a ha => by simpa using e.le (Submodule.subset_span ha)) fun _ => by simpa using h

theorem strictMono : StrictMono c.f.pt := fun x y l => by
  let := c.f.ring.toAlgebra
  obtain ⟨a, m⟩ := SetLike.exists_of_lt (show x.ideal < y.ideal from l)
  show (c.f.pt x).ideal < (c.f.pt y).ideal
  rw [ideal_pt c.deg.1, ideal_pt c.deg.1]
  exact Ideal.under_lt_under_of_integral_mem_sdiff l.le m (c.finite.to_isIntegral a)

theorem surjective : Surjective c.f.pt := fun x => by
  let := c.f.ring.toAlgebra
  have : Algebra.IsIntegral W.A c.V.A := ⟨c.finite.to_isIntegral⟩
  obtain ⟨Q, p, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := c.V.A) x.ideal
    (((RingHom.injective_iff_ker_eq_bot _).1 c.injective).trans_le bot_le)
  exact ⟨.of Q fun l => x.relevant ((Ideal.map_le_iff_le_comap.1 (c.affine.out.trans (p.radical_le_iff.2 l))).trans e.le), c.f.pt_of_eq (SetLike.ext_iff.1 e)⟩

end Cover

theorem IsQuotientSmoothAt.minimal [PerfectField k] {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {p I Q : Ideal A} [p.IsPrime] (h : IsQuotientSmoothAt k p I)
    (min : Q ∈ I.minimalPrimes) (l : Q ≤ p) : ∀ a ∈ Q, ∃ b ∉ p, b * a ∈ I := fun a m => by
  obtain ⟨P, prime, e⟩ := h.exists_prime (min.1.2.trans l)
  exact (e a).1 (min.2 ⟨prime, fun a m => (e a).2 ⟨1, p.one_notMem, by simpa⟩⟩
    (fun a m => ((e a).1 m).elim fun b h => (min.1.1.mem_or_mem (min.1.2 h.2)).resolve_left (mt (l ·) h.1)) m)

theorem isUnit_of_deg [IsDomain W.A] (fg : (W.deg 0).FG) {a} (m : a ∈ W.deg 0) (n : a ≠ 0) : IsUnit a :=
  (IsIntegral.of_mem_of_fg ((W.deg 0).toSubalgebra W.one_mem fun _ _ a b => W.mul_mem a b) fg a m).isUnit n

theorem exists_root {A : Type} [CommRing A] [IsDomain A] {F : MvPolynomial Unit A} {N : ℕ} (pos : 0 < N) (ne : F.coeff (.single () N) ≠ 0)
    (unit : ∀ i, F.coeff (.single () (N + i)) ≠ 0 → IsUnit (F.coeff (.single () (N + i)))) :
    ∃ Q ∈ (Ideal.span {F}).minimalPrimes, Injective (algebraMap A (_ ⧸ Q)) ∧ Module.Finite A (_ ⧸ Q) := by
  obtain ⟨P, rfl⟩ := (MvPolynomial.uniqueAlgEquiv A Unit).symm.surjective F
  simp only [MvPolynomial.coeff_uniqueAlgEquiv_symm, Finsupp.single_eq_same] at ne unit
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le (P.le_natDegree_of_ne_zero ne)
  replace unit : IsUnit P.leadingCoeff := (e ▸ unit i) (P.leadingCoeff_ne_zero.2 (by rintro rfl; simp at ne))
  have inj := algebraMap_injective_of_field_isFractionRing A (AlgebraicClosure (FractionRing A)) (FractionRing A) (AlgebraicClosure (FractionRing A))
  obtain ⟨ξ, root⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective _ inj P fun h => by have := P.natDegree_eq_of_degree_eq_some (n := 0) h; omega
  let φ := (Polynomial.aeval (R := A) ξ).comp (MvPolynomial.uniqueAlgEquiv A Unit).toAlgHom
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, min, le⟩ := Ideal.exists_minimalPrimes_le (I := .span {(MvPolynomial.uniqueAlgEquiv A Unit).symm P}) (J := RingHom.ker φ)
    ((Ideal.span_singleton_le_iff_mem _).2 ((congrArg _ ((MvPolynomial.uniqueAlgEquiv A Unit).apply_symm_apply P)).trans root))
  refine ⟨Q, min, (injective_iff_map_eq_zero _).2 fun a z => (map_eq_zero_iff _ inj).1 ((φ.commutes a).symm.trans (le (Ideal.Quotient.eq_zero_iff_mem.1 z))), ?_⟩
  have := (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul unit).finite_quotient
  have l : Ideal.span {unit.unit⁻¹ • P} ≤ Q.comap (MvPolynomial.uniqueAlgEquiv A Unit).symm.toAlgHom :=
    (Ideal.span_singleton_le_iff_mem _).2 (Submodule.smul_of_tower_mem _ _ (min.1.2 (Ideal.mem_span_singleton_self _)))
  exact .of_surjective (Ideal.quotientMapₐ Q _ l).toLinearMap (Ideal.quotientMap_surjective (H := l) (AlgEquiv.surjective _))

open MvPolynomial in
theorem IsOrbifoldAmple.step [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra.FiniteType k W.A] [IsDomain W.A] [AddGroup.FG W.G] [Finite ι] (h : IsOrbifoldAmple W θ)
    (fg : (W.deg 0).FG) (J : ι → Ideal W.A) {T : Set W.Point} (fin : T.Finite) : ∃ c : Cover W J, ∀ y, c.f.pt y ∈ T → c.f.deg θ ∈ y.cone := by
  obtain rfl | ⟨x, -⟩ := T.eq_empty_or_nonempty
  · exact ⟨default, nofun⟩
  obtain ⟨M, pos, gen⟩ := h.generated
  let P := W.poly fun _ : Unit => θ
  let π : Map P W := W.polyMap _
  have : Algebra.FiniteType k P.A := inferInstanceAs (Algebra.FiniteType k (MvPolynomial Unit W.A))
  have : AddGroup.FG P.G := ‹AddGroup.FG W.G›
  obtain ⟨N, pos', H⟩ := bertini p ((h.nsmul pos).comap (f := π) surjective_id) (gen.comap π) fun i : Option ι => (i.elim ⊥ J).map π.ring
  let U (d) (I : Ideal W.A) : Submodule k P.A := (I.restrictScalars k).comap ((lcoeff W.A d).restrictScalars k)
  obtain ⟨F, hF, avoid, smooth⟩ := H _ ((fin.image (U 0 ·.ideal)).insert (U (.single () (N * M)) ⊥)) <| Set.forall_mem_insert.2
    ⟨⟨_, W.monomial_mem_iInf (fun _ : Unit => θ) (l := N • M • θ) W.one_mem (.single () (N * M)) (by rw [Finsupp.weight_single]; module),
      show (monomial (.single () (N * M)) (1 : W.A)).coeff (.single () (N * M)) ≠ 0 by simp⟩, Set.forall_mem_image.2 fun y _ =>
      (gen.nsmul N y).elim fun a m => ⟨_, π.map_mem m.1, show (C a : MvPolynomial Unit W.A).coeff 0 ∉ y.ideal by simpa using m.2⟩⟩
  have mem := (W.mem_poly (g := N • M • θ) _).1 hF
  obtain ⟨(Q : Ideal P.A), min, inj, finite⟩ := exists_root (F := F) (Nat.mul_pos pos' pos) (avoid _ (.inl rfl)) fun i n => by
    obtain ⟨s, hs, n'⟩ := gen.nsmul i x
    exact (isUnit_pow_iff pos.ne').1 (isUnit_of_mul_isUnit_left (isUnit_of_deg fg
      (W.mul_mem (W.pow_mem (mem _) M) hs (by rw [Finsupp.weight_single]; module)) (mul_ne_zero (pow_ne_zero _ n) fun z => n' (z ▸ zero_mem _))))
  have : Q.IsPrime := min.1.1
  have m : F ∈ Q := min.1.2 (Ideal.mem_span_singleton_self _)
  have : P.Homog Q := by
    rw [le_antisymm (α := Ideal P.A) (min.2 ⟨inferInstanceAs (P.core Q).IsPrime, (Ideal.span_singleton_le_iff_mem _).2 ((mem_core hF).2 m)⟩ (core_le (X := P))) core_le]
    infer_instance
  have : IsDomain (P.cut Q).A := Ideal.Quotient.isDomain _
  have : π.Affine := ⟨Ideal.le_radical⟩
  refine ⟨⟨P.cut Q, π.comp (P.cutMap Q), RingHom.finite_algebraMap.2 finite, inj, bijective_id, fun y s => ?_⟩, fun y hy => ?_⟩
  · have cut (i : Option ι) (s : IsQuotientSmoothAt k ((π.comp (P.cutMap Q)).pt y).ideal (i.elim ⊥ J)) : IsQuotientSmoothAt k ((P.cutMap Q).pt y).ideal ((i.elim ⊥ J).map π.ring ⊔ .span {F}) := by
      rw [Map.pt_comp, ideal_pt (f := π) injective_id] at s
      exact IsQuotientSmoothAt.cut (A := P.A) s.poly (smooth i _)
    have loc := IsQuotientSmoothAt.minimal (I := .span {F}) (by simpa using cut none s) min ((P.range_pt_cut Q).le ⟨y, rfl⟩)
    suffices ∀ i : Option ι, IsQuotientSmoothAt k ((π.comp (P.cutMap Q)).pt y).ideal (i.elim ⊥ J) → IsQuotientSmoothAt k y.ideal ((i.elim ⊥ J).map (π.comp (P.cutMap Q)).ring) from
      ⟨by simpa using this none s, fun i => this (some i)⟩
    intro i s
    replace s := (cut i s).congr (J' := _ ⊔ Q) (sup_le_sup_left min.1.2 _) fun a m => by
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 m
      exact (loc c hc).imp fun b => .imp_right fun m => mul_add b a c ▸ Submodule.add_mem_sup (Ideal.mul_mem_left _ b ha) m
    rw [ideal_pt_cut, sup_comm, ← Ideal.comap_map_quotientMk, Ideal.map_map] at s
    exact (sm_comap_iff_of_surjective _ (Ideal.Quotient.mkₐ_surjective k Q)).1 s
  refine (P.cutMap Q).mem_cone ⟨_, (W.polyVar _ ()).mem, fun z => avoid _ (.inr ⟨_, hy, rfl⟩) ?_⟩
  have key (q : Ideal (MvPolynomial Unit W.A)) (z : X () ∈ q) (F) : F - C (constantCoeff F) ∈ q := by
    induction F using MvPolynomial.induction_on with
    | C => simp
    | add _ _ a b => simpa only [map_add, add_sub_add_comm] using add_mem a b
    | mul_X F => simpa using q.mul_mem_left F z
  rw [Map.pt_comp]
  exact (π.mem_pt (mem 0)).2 ((Submodule.sub_mem_iff_right _ ((P.range_pt_cut Q).le ⟨y, rfl⟩ m)).1 (key _ z F))

end ArthurParameters.Cut.Orbifold₂
