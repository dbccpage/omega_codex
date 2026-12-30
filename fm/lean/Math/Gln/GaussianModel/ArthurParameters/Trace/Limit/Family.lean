import Gln.GaussianModel.ArthurParameters.Trace.Limit.DivisorLocalRing
import Gln.GaussianModel.ArthurParameters.Chow.FunctionField
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Multiplicity
import Gln.GaussianModel.Ramanujan.Variety.Smooth.LaurentChart

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Module Function IsLocalRing RamanujanBound Variety
open Algebra (trdeg EssFiniteType)
open Chow (trdeg_field)
variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] {B : Variety k} [B.Projective] [IsDomain B.A] {τ : K}

theorem exists_quotient {O : Type} [CommRing O] [Algebra k O] (Γ : Subalgebra k (K × O)) (R : Subalgebra k K) (mem : ∀ {r}, r ∈ R ↔ ∃ s, (r, s) ∈ Γ)
    (onto : ∀ s, ∃ r, (r, s) ∈ Γ) : ∃ (J : Ideal O) (f : R →ₐ[k] O ⧸ J), (∀ s, s ∈ J ↔ (0, s) ∈ Γ) ∧ Surjective f ∧ (∀ r, f r = 0 → (r.1, 0) ∈ Γ) ∧
      ∀ (r : R) s, (r.1, s) ∈ Γ → f r = Ideal.Quotient.mk J s := by
  let J : Ideal O := ⟨⟨⟨{s | (0, s) ∈ Γ}, fun p q => by simpa using Γ.add_mem p q⟩, Γ.zero_mem⟩, fun c s m => by simpa using Γ.mul_mem (onto c).choose_spec m⟩
  let π : Γ →ₐ[k] R := ((AlgHom.fst k K O).comp Γ.val).codRestrict R fun z => mem.2 ⟨z.1.2, z.2⟩
  have sur : Surjective π := fun r => (mem.1 r.2).elim fun _ m => ⟨⟨_, m⟩, rfl⟩
  let g := (Ideal.Quotient.mkₐ k J).comp ((AlgHom.snd k K O).comp Γ.val)
  have le : RingHom.ker π.toRingHom ≤ RingHom.ker g.toRingHom := by
    rintro ⟨⟨r, s⟩, m⟩ e
    obtain rfl : r = 0 := congrArg Subtype.val e
    exact Ideal.Quotient.eq_zero_iff_mem.2 m
  obtain ⟨f, hf⟩ : ∃ f : R →ₐ[k] O ⧸ J, ∀ (r : R) s, (r.1, s) ∈ Γ → f r = Ideal.Quotient.mk J s :=
    ⟨π.liftOfSurjective sur g le, fun r s m => π.liftOfSurjective_apply sur g le ⟨_, m⟩⟩
  refine ⟨J, f, fun _ => .rfl, ?_, fun r z => ?_, hf⟩
  · rintro ⟨s⟩; obtain ⟨r, m⟩ := onto s; exact ⟨⟨r, mem.2 ⟨s, m⟩⟩, hf _ s m⟩
  obtain ⟨s, m⟩ := mem.1 r.2
  have : s ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 ((hf r s m).symm.trans z)
  simpa using Γ.sub_mem m (y := (0, s)) this

variable (B τ) in
structure Family where
  ι : Type
  [monoid : AddCommMonoid ι]
  M : ι → Submodule k (K × B.A)
  [graded : SetLike.GradedMonoid M]
  deg : ι → B.G
  mem {i a} : a ∈ M i → a.2 ∈ B.deg (deg i)
  ne : τ ≠ 0
  τ_mem : (τ, 0) ∈ M 0
  U : Set B.Point
  lower : IsLowerSet U
  div {y i r} : y ∈ U → (r, 0) ∈ M i → ∃ j, ∃ u ∈ M j, u.2 ∉ y.ideal ∧ ∃ b, (u.1 * r / τ, b) ∈ M (j + i)
  ample {y z} (i) : y ∈ U → z ∈ U → ∃ j, ∀ x ∈ ({y, z} : Set _), ∀ l ∈ ({j, j + i} : Set _), ∃ u ∈ M l, u.2 ∉ x.ideal
  enough {y g s t} : y ∈ U → s ∈ B.deg g → t ∈ B.deg g → t ∉ y.ideal → ∃ i, ∃ a ∈ M i, ∃ b ∈ M i, b.2 ∉ y.ideal ∧ a.2 * t = b.2 * s

attribute [instance] Family.monoid Family.graded

namespace Family
variable (F : Family B τ) (y : B.Point) (V : ValuationSubring K) {i j : F.ι} {a b : K × B.A}

theorem mul (p : a ∈ F.M i) (q : b ∈ F.M j) : a * b ∈ F.M (i + j) := SetLike.mul_mem_graded p q

def ideal : Ideal B.A := .span {b | ∃ i, (0, b) ∈ F.M i}

instance : B.Homog F.ideal := B.homog_span fun _ ⟨_, m⟩ => ⟨_, F.mem m⟩

def ratios : IntermediateField k K := .adjoin k {r | ∃ i, ∃ a ∈ F.M i, ∃ b ∈ F.M i, a.1 / b.1 = r}

def Over : Prop := ∀ i, ∀ a ∈ F.M i, ∀ b ∈ F.M i, b.2 ∉ y.ideal →
  V.valuation a.1 ≤ V.valuation b.1 ∧ (a.2 ∈ y.ideal → V.valuation a.1 < V.valuation b.1)

def Tends (φ : ResidueField V →+* L) (w : B.Coords L) : Prop := ∀ i, ∀ a ∈ F.M i, ∀ b ∈ F.M i, w.eval b.2 ≠ 0 →
  b.1 ≠ 0 ∧ ∃ r : V, r = a.1 / b.1 ∧ φ (residue V r) = w.eval a.2 / w.eval b.2

def graph : Subalgebra k (K × y.Local) where
  carrier := {z | ∃ i, ∃ a ∈ F.M i, ∃ b ∈ F.M i, b.2 ∉ y.ideal ∧ a.1 = z.1 * b.1 ∧ algebraMap _ y.Ring a.2 = z.2 * algebraMap _ y.Ring b.2}
  algebraMap_mem' c := ⟨0, _, SetLike.algebraMap_mem_graded F.M c, 1, SetLike.one_mem_graded _, y.ideal.one_notMem, by simp [← IsScalarTower.algebraMap_apply]⟩
  mul_mem' := fun ⟨i, a, p, b, q, n, e, f⟩ ⟨j, c, r, d, s, m, g, h⟩ =>
    ⟨_, _, F.mul p r, _, F.mul q s, y.isPrime.mul_notMem n m, by simp [e, g]; ring, by simp [f, h]; ring⟩
  add_mem' := fun ⟨i, a, p, b, q, n, e, f⟩ ⟨j, c, r, d, s, m, g, h⟩ =>
    ⟨_, _, add_mem (F.mul p s) (F.mul q r), _, F.mul q s, y.isPrime.mul_notMem n m, by simp [e, g]; ring, by simp [f, h]; ring⟩

def ring : Subalgebra k K := ((AlgHom.fst ..).comp (F.graph y).val).range

variable {F y V} {r : K} {s : y.Local}

theorem mem_ring : r ∈ F.ring y ↔ ∃ s, (r, s) ∈ F.graph y := ⟨fun ⟨z, e⟩ => ⟨z.1.2, e ▸ z.2⟩, fun ⟨_, m⟩ => ⟨⟨_, m⟩, rfl⟩⟩

theorem fst_ne (l : F.ideal ≤ y.ideal) (m : b ∈ F.M i) (n : b.2 ∉ y.ideal) : b.1 ≠ 0 := fun e => n (l (Ideal.subset_span ⟨i, e ▸ m⟩))

theorem isUnit_iff (n : b.2 ∉ y.ideal) (e : algebraMap _ y.Ring a.2 = s * algebraMap _ y.Ring b.2) : IsUnit s ↔ a.2 ∉ y.ideal := by
  rw [← y.isUnit_ring_iff, e, IsUnit.mul_iff, and_iff_left (y.isUnit_ring_iff.2 n)]; exact (isUnit_map_iff (algebraMap y.Local y.Ring) s).symm

theorem exists_ratio (l : F.ideal ≤ y.ideal) (p : a ∈ F.M i) (q : b ∈ F.M i) (n : b.2 ∉ y.ideal) :
    ∃ s : y.Local, (a.1 / b.1, s) ∈ F.graph y ∧ algebraMap _ y.Ring a.2 = s * algebraMap _ y.Ring b.2 := by
  obtain ⟨s, e⟩ := exists_eq_mul_left_of_dvd ((y.isUnit_ring_iff.2 n).dvd (a := algebraMap _ y.Ring a.2))
  exact ⟨⟨s, _, _, F.mem p, _, F.mem q, y.isUnit_ring_iff.2 n, e.symm⟩, ⟨i, a, p, b, q, n, (div_mul_cancel₀ _ (fst_ne l q n)).symm, e⟩, e⟩

theorem exists_fst (u : y ∈ F.U) (s) : ∃ r, (r, s) ∈ F.graph y ∨ ¬F.ideal ≤ y.ideal := by
  obtain ⟨g, c, hc, t, ht, unit, e⟩ := s.2
  obtain ⟨i, a, p, b, q, n, f⟩ := F.enough u hc ht (y.isUnit_ring_iff.1 unit)
  refine ⟨a.1 / b.1, or_not_of_imp fun l => ⟨i, a, p, b, q, n, (div_mul_cancel₀ _ (fst_ne l q n)).symm, unit.mul_left_injective ?_⟩⟩
  have := congr(algebraMap _ y.Ring $f)
  simp only [map_mul] at this ⊢; linear_combination this - algebraMap _ y.Ring b.2 * e

theorem τ_graph : (τ, 0) ∈ F.graph y := ⟨0, _, F.τ_mem, 1, SetLike.one_mem_graded _, y.ideal.one_notMem, by simp⟩

theorem exists_pair (u : y ∈ F.U) (i) : ∃ j, ∃ a ∈ F.M j, a.2 ∉ y.ideal ∧ ∃ b ∈ F.M (j + i), b.2 ∉ y.ideal :=
  have ⟨j, h⟩ := F.ample i u u; have ⟨a, p, n⟩ := h y (.inl rfl) j (.inl rfl); ⟨j, a, p, n, h y (.inl rfl) _ (.inr rfl)⟩

section
variable (u : y ∈ F.U) (l : F.ideal ≤ y.ideal)
include u l

theorem adjoin_ring : IntermediateField.adjoin k (F.ring y : Set K) = F.ratios := by
  refine le_antisymm (IntermediateField.adjoin.mono _ _ _ fun r m => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · obtain ⟨s, i, a, p, b, q, n, e, -⟩ := mem_ring.1 m
    exact ⟨i, a, p, b, q, div_eq_of_eq_mul (fst_ne l q n) e⟩
  rintro _ ⟨i, a, p, b, q, rfl⟩
  obtain ⟨j, c, r, n, d, s, m⟩ := exists_pair u i
  have mem {a} (p : a ∈ F.M i) := IntermediateField.subset_adjoin k (F.ring y : Set K) (mem_ring.2 ((exists_ratio l (F.mul r p) s m).imp fun _ => And.left))
  refine Set.mem_of_eq_of_mem ?_ (div_mem (mem p) (mem q))
  rw [div_div_div_cancel_right₀ (fst_ne l s m)]; exact (mul_div_mul_left _ _ (fst_ne l r n)).symm

theorem exists_reduction : ∃ (J : Ideal y.Local) (f : F.ring y →ₐ[k] y.Local ⧸ J), J.map (algebraMap _ y.Ring) = F.ideal.map (algebraMap _ _) ∧
    Surjective f ∧ RingHom.ker f = .span {⟨τ, mem_ring.2 ⟨0, τ_graph⟩⟩} ∧ ∀ (r : F.ring y) s, (r.1, s) ∈ F.graph y → f r = Ideal.Quotient.mk J s := by
  obtain ⟨J, f, hJ, sur, ker, hf⟩ := exists_quotient (F.graph y) (F.ring y) mem_ring fun s => (exists_fst u s).imp fun _ h => h.resolve_right (· l)
  refine ⟨J, f, le_antisymm (Ideal.map_le_iff_le_comap.2 fun s m => ?_) (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)), sur, le_antisymm (fun r z => ?_) ?_, hf⟩
  · obtain ⟨i, a, p, b, q, n, e, f⟩ := (hJ s).1 m
    refine (Ideal.mul_unit_mem_iff_mem (F.ideal.map (algebraMap _ y.Ring)) (y.isUnit_ring_iff.2 n)).1 (Set.mem_of_eq_of_mem f.symm (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, ?_⟩)))
    exact e.trans (zero_mul _) ▸ p
  · rintro b ⟨i, p⟩
    obtain ⟨j, c, r, n, d, s, m⟩ := exists_pair u i
    obtain ⟨s, m, e⟩ := exists_ratio l (F.mul r p) s m
    refine (Ideal.unit_mul_mem_iff_mem (J.map (algebraMap _ y.Ring)) (y.isUnit_ring_iff.2 n)).1 (Set.mem_of_eq_of_mem ((map_mul ..).symm.trans e) (Ideal.mul_mem_right _ _ ?_))
    exact Ideal.mem_map_of_mem (algebraMap y.Local y.Ring) ((hJ s).2 (by simpa using m))
  · obtain ⟨i, a, p, b, q, n, e, g⟩ := ker r z
    obtain ⟨j, c, t, no, d, h⟩ := F.div (r := a.1) u ((show a = (a.1, 0) from Prod.ext rfl (by simpa using g)) ▸ p)
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, mem_ring.2 ((exists_ratio l h (F.mul t q) (y.isPrime.mul_notMem no n)).imp fun _ => And.left)⟩, Subtype.ext ?_⟩
    have := F.ne; have := fst_ne l t no; have := fst_ne l q n
    simp [e]; field_simp
  · exact (Ideal.span_singleton_le_iff_mem _).2 (hf _ 0 τ_graph)

theorem exists_centre : ∃ ψ : F.ring y →ₐ[k] field y.coords, IsCentre (F.ring y) ψ ⟨τ, mem_ring.2 ⟨0, τ_graph⟩⟩ ∧
    ∀ (r : F.ring y) s, (r.1, s) ∈ F.graph y → (ψ r ≠ 0 ↔ IsUnit s) := by
  obtain ⟨J, f, e, sur, -, hf⟩ := exists_reduction u l
  have ratio {s : y.Ring} {a b} (n : b ∉ y.ideal) (e : s * algebraMap _ _ b = algebraMap B.A _ a) : y.coords.eval a / y.coords.eval b = residue _ s :=
    div_eq_of_eq_mul (mt Ideal.algebraMap_residueField_eq_zero.1 n) (congrArg (residue _) e.symm)
  let χ : y.Local →ₐ[k] field y.coords := ((IsScalarTower.toAlgHom k y.Ring y.ideal.ResidueField).comp y.Local.val).codRestrict _
    fun ⟨_, g, a, p, b, q, n, e⟩ => ⟨g, a, p, b, q, mt Ideal.algebraMap_residueField_eq_zero.1 (y.isUnit_ring_iff.1 n), ratio (y.isUnit_ring_iff.1 n) e⟩
  have onto : Surjective χ := by
    rintro ⟨_, g, a, p, b, q, n, rfl⟩
    have n := mt Ideal.algebraMap_residueField_eq_zero.2 n
    obtain ⟨s, e⟩ := exists_eq_mul_left_of_dvd ((y.isUnit_ring_iff.2 n).dvd (a := algebraMap _ y.Ring a))
    exact ⟨⟨s, g, a, p, b, q, y.isUnit_ring_iff.2 n, e.symm⟩, Subtype.ext (ratio n e.symm).symm⟩
  have unit (s) : χ s ≠ 0 ↔ IsUnit s := Subtype.coe_ne_coe.symm.trans ((residue_ne_zero_iff_isUnit s.1).trans (isUnit_map_iff (algebraMap y.Local y.Ring) s))
  have zero (s) (m : s ∈ J) : χ s = 0 := Subtype.ext <| (residue_eq_zero_iff s.1).2 <|
    Localization.AtPrime.map_eq_maximalIdeal.le (Ideal.map_mono l (e.le (Ideal.mem_map_of_mem _ m)))
  let ψ := (Ideal.Quotient.liftₐ J χ zero).comp f
  have hψ (r : F.ring y) (s) (m : (r.1, s) ∈ F.graph y) : ψ r = χ s := congrArg (Ideal.Quotient.liftₐ J χ zero) (hf r s m)
  refine ⟨ψ, ⟨(Ideal.Quotient.lift_surjective_of_surjective J (f := χ.toRingHom) zero onto).comp sur, fun {r} ne => ?_, fun e => F.ne (congrArg Subtype.val e),
    (hψ _ 0 τ_graph).trans (map_zero χ)⟩, fun r s m => hψ r s m ▸ unit s⟩
  obtain ⟨s, m⟩ := mem_ring.1 r.2
  rw [hψ r s m, unit] at ne
  obtain ⟨i, a, p, b, q, n, e, g⟩ := m
  have no := (isUnit_iff n g).1 ne
  exact .of_mul_eq_one ⟨_, mem_ring.2 ((exists_ratio l q p no).imp fun _ => And.left)⟩ <| Subtype.ext <|
    (mul_div_assoc ..).symm.trans ((div_eq_one_iff_eq (fst_ne l p no)).2 e.symm)

theorem dim_le {d : ℕ} (t : trdeg k K ≤ d + 1) : y.dim ≤ d := by
  obtain ⟨ψ, c, -⟩ := exists_centre u l
  simpa using (c.trdeg_le (trdeg_field _).ge).trans t

theorem mult_eq (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [EssFiniteType k K] (t : trdeg k K ≤ y.dim + 1) : {V | F.Over y V}.Finite ∧
    finrank F.ratios K * y.mult (B.A ⧸ F.ideal) = ∑ᶠ V ∈ {V | F.Over y V}, order V τ * finrank (residues V (F.ring y)) (ResidueField V) := by
  obtain ⟨J, f, e, sur, ker, -⟩ := exists_reduction u l
  obtain ⟨ψ, c, unit⟩ := exists_centre u l
  have iso := (Ideal.quotientEquivAlgOfEq k ker).symm.trans (Ideal.quotientKerAlgEquivOfSurjective sur)
  generalize hτ : (⟨τ, _⟩ : F.ring y) = τ' at iso c
  have quot {R : Type} [CommRing R] (I : Ideal R) : length R (R ⧸ I) = length (R ⧸ I) (R ⧸ I) := length_eq_of_surjective Ideal.Quotient.mk_surjective
  have len : length y.Ring (y.Stalk (B.A ⧸ F.ideal)) = Ring.ord _ τ' := by
    rw [y.length_quot, ← e, (Algebra.TensorProduct.quotIdealMapEquivTensorQuot y.Ring J).toLinearEquiv.length_eq, length_baseChange, y.map_maximalIdeal_local,
      length_eq_one_iff.2 (isSimpleModule_iff_isCoatom.2 (maximalIdeal.isMaximal y.Ring).1), mul_one, Ring.ord, quot, quot]
    exact WithBot.coe_injective (by simp only [coe_length]; exact Order.krullDim_eq_of_orderIso iso.toRingEquiv.idealComapOrderIso)
  have fin : length y.Ring (y.Stalk (B.A ⧸ F.ideal)) ≠ ⊤ := Point.length_ne_top (V := B.O.quot F.ideal) .of_finite fun x m lt =>
    (dim_le (F.lower lt.le u) ((supp_quot_ring (I := F.ideal)).le m) t).not_gt (Point.dim_lt lt)
  rw [len, Ring.ord, quot, length_ne_top_iff, ← isArtinianRing_iff_isFiniteLength] at fin
  suffices {V | F.Over y V} = places (F.ring y) τ by
    subst hτ; rw [Point.mult, len, this, ← adjoin_ring u l]; exact c.sum_places p (by simpa using (trdeg_field y.coords).ge) t
  subst hτ
  refine Set.ext fun V => ⟨fun o => ⟨fun r m => ?_, ?_⟩, fun h i a p b q n => ?_⟩
  · obtain ⟨s, i, a, p, b, q, n, e, -⟩ := mem_ring.1 m
    have := (o i a p b q n).1
    rwa [e, map_mul, mul_le_iff_le_one_left (V.valuation.pos_iff.2 (fst_ne l q n)), V.valuation_le_one_iff] at this
  · simpa using (o 0 _ F.τ_mem 1 (SetLike.one_mem_graded _) y.ideal.one_notMem).2 (zero_mem _)
  obtain ⟨s, m, e⟩ := exists_ratio l p q n
  have pos := V.valuation.pos_iff.2 (fst_ne l q n)
  have r := mem_ring.2 ⟨s, m⟩
  rw [← div_le_one₀ pos, ← div_lt_one₀ pos, ← map_div₀, V.valuation_le_one_iff]
  exact ⟨h.1 r, fun z => (V.valuation_lt_one_iff ⟨_, h.1 r⟩).1 fun v => (isUnit_iff n e).1 ((unit ⟨_, r⟩ s m).1
    (IsUnit.map (M := F.ring y) ψ ((@length_place K _ (F.ring y).toSubring c.isLocalRing _ fin V h).1.1 ⟨_, r⟩ v)).ne_zero) z⟩

end

theorem Over.le (o : F.Over y V) : F.ideal ≤ y.ideal := Ideal.span_le.2 fun _ ⟨i, m⟩ => by_contra fun n => ((o i 0 (zero_mem _) _ m n).2 (zero_mem _)).false

variable (F V) in
def weight (f : B.Point → ℂ) : ℂ := ∑ᶠ (y) (_ : y ∈ F.U ∧ F.Over y V), finrank (residues V (F.ring y)) (ResidueField V) * f y

variable (F) in
theorem sum_mult (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [EssFiniteType k K] {d : ℕ} (t : trdeg k K ≤ d + 1) {f : B.Point → ℂ}
    (h : ∀ y, f y ≠ 0 → y ∈ F.U ∧ y.dim = d) : finrank F.ratios K * ∑ᶠ y : B.Point, y.mult (B.A ⧸ F.ideal) * f y = ∑ᶠ V, order V τ * F.weight V f := by
  classical
  obtain ⟨T, gen⟩ := exists_finset_generic (B.isClosed_zeros F.ideal)
  obtain ⟨S, hS⟩ : ∃ S : Finset B.Point, ∀ y, y ∈ S ↔ f y ≠ 0 ∧ F.ideal ≤ y.ideal := by
    refine ⟨{y ∈ T | f y ≠ 0 ∧ F.ideal ≤ y.ideal}, fun y => Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨ne, l⟩ => ?_)⟩
    obtain ⟨x, m, le⟩ := (gen y).1 l
    exact Point.eq_of_dim_le le ((dim_le (F.lower le (h y ne).1) ((gen x).2 ⟨x, m, le_rfl⟩) t).trans (h y ne).2.ge) ▸ m
  have key (y) (m : y ∈ S) := have ⟨ne, l⟩ := (hS y).1 m; mult_eq (h y ne).1 l p ((h y ne).2 ▸ t)
  have w (V) : F.weight V f = ∑ y ∈ S, if F.Over y V then finrank (residues V (F.ring y)) (ResidueField V) * f y else 0 := by
    rw [← Finset.sum_filter]
    exact finsum_cond_eq_sum_of_cond_iff _ fun {y} ne => by have := right_ne_zero_of_mul ne; simpa [hS, this, (h y this).1] using Over.le
  simp only [w, Finset.mul_sum]
  rw [finsum_sum_comm _ _ fun y m => (key y m).1.subset (by simp +contextual [Set.subset_def]), finsum_eq_sum_of_support_subset (s := S), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun y m => ?_
    obtain ⟨fin, e⟩ := key y m
    rw [← mul_assoc, ← Nat.cast_mul, e, finsum_mem_eq_finite_toFinset_sum _ fin, finsum_eq_sum_of_support_subset (s := fin.toFinset) _ (by simp +contextual [Set.subset_def]),
      Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (by simp +contextual [mul_assoc])
  · exact fun y ne => (hS y).2 ⟨right_ne_zero_of_mul ne, (supp_quot_ring (I := F.ideal)).le (by_contra fun n => ne (by simp [Point.mult_of_notMem n]))⟩

namespace Tends
variable {φ : ResidueField V →+* L} {w : B.Coords L} (t : F.Tends V φ w)
include t

theorem centre : F.Over w.pt V := fun i a p b q n => by
  rw [w.mem_pt (F.mem q)] at n
  obtain ⟨ne, r, e, f⟩ := t i a p b q n
  have pos := V.valuation.pos_iff.2 ne
  rw [← div_le_one₀ pos, ← div_lt_one₀ pos, ← map_div₀, ← e, w.mem_pt (F.mem p), ← V.valuation_lt_one_iff, ← residue_eq_zero_iff, ← map_eq_zero φ, f]
  exact ⟨V.valuation_le_one r, by simp +contextual⟩

theorem unique (v : w.pt ∈ F.U) (u : y ∈ F.U) (o : F.Over y V) : y = w.pt := by
  suffices ∀ y ∈ F.U, ∀ z ∈ F.U, F.Over y V → F.Over z V → y ≤ z from le_antisymm (this _ u _ v o t.centre) (this _ v _ u t.centre o)
  have same {y z} (u : y ∈ F.U) (v : z ∈ F.U) (o : F.Over y V) (o' : F.Over z V) {i a} (p : a ∈ F.M i) (m : a.2 ∈ y.ideal) : a.2 ∈ z.ideal := by_contra fun n => by
    obtain ⟨j, h⟩ := F.ample i u v
    obtain ⟨⟨b, q, nb⟩, c, r, nc⟩ := And.intro (h z (.inr rfl) j (.inl rfl)) (h y (.inl rfl) _ (.inr rfl))
    exact ((o _ _ (F.mul q p) c r nc).2 (Ideal.mul_mem_left _ _ m)).not_ge (o' _ c r _ (F.mul q p) (z.isPrime.mul_notMem nb n)).1
  refine fun y u z v o o' => B.le_of_forms fun s m => ?_
  obtain ⟨g, l, -, gen, -, gen', e⟩ := B.exists_ample.choose_spec.exists_sub s.deg
  obtain ⟨⟨d, hd, nd⟩, c, hc, nc⟩ := And.intro (gen y) (gen' z)
  obtain ⟨i, a, p, b, q, n, f⟩ := F.enough u (B.mul_mem hc s.mem (by simp [e])) hd nd
  have := same u v o o' p ((y.isPrime.mem_or_mem (f ▸ Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ m))).resolve_right nd)
  exact by_contra fun no => z.isPrime.mul_notMem (mt (same v u o' o q) n) (z.isPrime.mul_notMem nc no) (f ▸ Ideal.mul_mem_right _ _ this)

theorem map_residues (v : w.pt ∈ F.U) : (residues V (F.ring w.pt)).map φ = (field w).toSubfield := by
  refine le_antisymm (Subfield.map_le_iff_le_comap.2 (Subfield.closure_le.2 ?_)) ?_
  · rintro _ ⟨r, m, rfl⟩
    obtain ⟨s, i, a, p, b, q, n, e, -⟩ := mem_ring.1 m
    rw [w.mem_pt (F.mem q)] at n
    obtain ⟨ne, r', f, g⟩ := t i a p b q n
    obtain rfl : r' = r := Subtype.ext (f.trans (div_eq_of_eq_mul ne e))
    exact ⟨_, _, F.mem p, _, F.mem q, n, g.symm⟩
  rintro _ ⟨g, c, hc, d, hd, ne, rfl⟩
  obtain ⟨i, a, p, b, q, n, e⟩ := F.enough v hc hd (mt (w.mem_pt hd).1 ne)
  have nz := mt (w.mem_pt (F.mem q)).2 n
  obtain ⟨-, r, f, g⟩ := t i a p b q nz
  refine ⟨_, Subfield.subset_closure ⟨r, mem_ring.2 (f ▸ (exists_ratio t.centre.le p q n).imp fun _ => And.left), rfl⟩, ?_⟩
  rw [g, div_eq_div_iff nz ne, ← map_mul, e, map_mul, mul_comm]

theorem weight (v : w.pt ∈ F.U) (f) : F.weight V f = (field w).toSubfield.relfinrank φ.fieldRange * f w.pt := by
  rw [Family.weight, finsum_eq_single _ w.pt fun y ne => by simp [show ¬(y ∈ F.U ∧ F.Over y V) from fun h => ne (t.unique v h.1 h.2)], ← t.map_residues v,
    φ.fieldRange_eq_map, Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]
  simp [v, t.centre]

end Tends
end Family
end ArthurParameters.Limit
