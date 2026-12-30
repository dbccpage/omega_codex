import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.FiniteQuotients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineLiftingRing
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

open IsLocalRing

section Glue
variable (E : PField p) (T : Type) [CommRing T] [IsLocalRing T] [Algebra (LocalLiftingRing.OE E) T]

def T0 : Subring T where
  carrier := {t | ∃ o : LocalLiftingRing.OE E, t - algebraMap (LocalLiftingRing.OE E) T o ∈ maximalIdeal T}
  mul_mem' := by
    rintro a b ⟨o, ho⟩ ⟨o', ho'⟩
    refine ⟨o * o', ?_⟩
    have e : a * b - algebraMap (LocalLiftingRing.OE E) T (o * o') =
        a * (b - algebraMap (LocalLiftingRing.OE E) T o') + algebraMap (LocalLiftingRing.OE E) T o' * (a - algebraMap (LocalLiftingRing.OE E) T o) := by
      rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ho') (Ideal.mul_mem_left _ _ ho)
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨o, ho⟩ ⟨o', ho'⟩
    refine ⟨o + o', ?_⟩
    have e : a + b - algebraMap (LocalLiftingRing.OE E) T (o + o') =
        (a - algebraMap (LocalLiftingRing.OE E) T o) + (b - algebraMap (LocalLiftingRing.OE E) T o') := by
      rw [map_add]; ring
    rw [e]; exact Ideal.add_mem _ ho ho'
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨o, ho⟩
    refine ⟨-o, ?_⟩
    have e : -a - algebraMap (LocalLiftingRing.OE E) T (-o) = -(a - algebraMap (LocalLiftingRing.OE E) T o) := by rw [map_neg]; ring
    rw [e]; exact (Ideal.neg_mem_iff _).2 ho

def Sk (k : ℕ) : Subring (T ⧸ maximalIdeal T ^ (k + 1)) := (T0 E T).map (Ideal.Quotient.mk _)

variable {E T}

theorem maximalIdeal_pow_succ_ne_top (k : ℕ) : maximalIdeal T ^ (k + 1) ≠ ⊤ := fun h =>
  (maximalIdeal.isMaximal T).ne_top (top_le_iff.1 (h ▸ Ideal.pow_le_self (Nat.succ_ne_zero k)))

theorem isUnit_mk {t : T} (k : ℕ) : IsUnit (Ideal.Quotient.mk (maximalIdeal T ^ (k + 1)) t) ↔ IsUnit t := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  by_contra ht
  have htm : t ∈ maximalIdeal T := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 ht)
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 h
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hu
  have h1 : t * v - 1 ∈ maximalIdeal T := Ideal.pow_le_self (Nat.succ_ne_zero k) hu
  have h2 : t * v ∈ maximalIdeal T := Ideal.mul_mem_right _ _ htm
  have h3 : (1 : T) ∈ maximalIdeal T := by simpa using Ideal.sub_mem _ h2 h1
  exact (maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).2 h3)

variable [IsNoetherianRing T] [Finite (ResidueField T)]

instance finS (k : ℕ) : Finite (Sk E T k) := by
  haveI := quot_finite T (k + 1)
  exact Subtype.finite

theorem isUnit_S {k : ℕ} (x : Sk E T k) : IsUnit x ↔ IsUnit (x : T ⧸ maximalIdeal T ^ (k + 1)) := by
  refine ⟨fun h => h.map (Sk E T k).subtype, fun h => ?_⟩
  have hinj : Function.Injective (fun y : Sk E T k => x * y) := fun a b hab => by
    have e := congrArg Subtype.val hab
    simp only [Subring.coe_mul] at e
    exact Subtype.ext (h.mul_left_cancel e)
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) 1
  exact isUnit_iff_exists_inv.2 ⟨y, hy⟩

instance locS (k : ℕ) : IsLocalRing (Sk E T k) := by
  haveI : Nontrivial (T ⧸ maximalIdeal T ^ (k + 1)) :=
    ⟨⟨0, 1, fun h => maximalIdeal_pow_succ_ne_top k ((Ideal.eq_top_iff_one _).2 (Ideal.Quotient.eq_zero_iff_mem.1 h.symm))⟩⟩
  haveI : Nontrivial (Sk E T k) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨t, -, ht⟩ := Subring.mem_map.1 a.2
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self t with h | h
  · left; rw [isUnit_S, ← ht]; exact (isUnit_mk k).2 h
  · right
    rw [isUnit_S]
    have e : ((1 - a : Sk E T k) : T ⧸ maximalIdeal T ^ (k + 1)) = Ideal.Quotient.mk _ (1 - t) := by
      rw [map_sub, map_one, ht]; rfl
    rw [e]; exact (isUnit_mk k).2 h

variable (E T) in
def algS (k : ℕ) : LocalLiftingRing.OE E →+* Sk E T k :=
  ((Ideal.Quotient.mk _).comp (algebraMap (LocalLiftingRing.OE E) T)).codRestrict (Sk E T k) fun o =>
    Subring.mem_map.2 ⟨_, ⟨o, by simp⟩, rfl⟩

instance algebraTruncatedQuotient (k : ℕ) : Algebra (LocalLiftingRing.OE E) (Sk E T k) := (algS E T k).toAlgebra

theorem coe_algebraMap_truncatedSubring (k : ℕ) (o : LocalLiftingRing.OE E) :
    ((algebraMap (LocalLiftingRing.OE E) (Sk E T k) o : Sk E T k) : T ⧸ maximalIdeal T ^ (k + 1)) =
      Ideal.Quotient.mk _ (algebraMap (LocalLiftingRing.OE E) T o) := rfl

theorem nonunit_S {k : ℕ} (x : Sk E T k) (t : T) (ht : (x : T ⧸ maximalIdeal T ^ (k + 1)) = Ideal.Quotient.mk _ t)
    (hm : t ∈ maximalIdeal T) : x ∈ maximalIdeal (Sk E T k) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_S, ht, isUnit_mk]
  exact (mem_maximalIdeal _).1 hm

theorem exists_sub_algebraMap_mem_maximalIdeal_truncated (k : ℕ) (a : Sk E T k) :
    ∃ o : LocalLiftingRing.OE E, a - algebraMap (LocalLiftingRing.OE E) (Sk E T k) o ∈ maximalIdeal (Sk E T k) := by
  obtain ⟨t, ⟨o, ho⟩, ht⟩ := Subring.mem_map.1 a.2
  refine ⟨o, nonunit_S _ (t - algebraMap (LocalLiftingRing.OE E) T o) ?_ ho⟩
  rw [map_sub, ht]; rfl

end Glue

section Lift
variable {E : PField p} {T : Type} [CommRing T] [IsLocalRing T] [Algebra (LocalLiftingRing.OE E) T]
  [IsNoetherianRing T] [Finite (ResidueField T)]
  {n : ℕ} {H : Subgroup CharactersWithLocalConditions.G} {σ : AutomorphyLiftingStatement.Rep n T}
  (res : ∀ g ∈ H, ∀ i l, ((σ g : Matrix (Fin n) (Fin n) T) - 1) i l ∈ maximalIdeal T)

include res in
theorem lift_entry_mem_subring {g : CharactersWithLocalConditions.G} (hg : g ∈ H) (i l : Fin n) : (σ g : Matrix (Fin n) (Fin n) T) i l ∈ T0 E T := by
  refine ⟨(1 : Matrix (Fin n) (Fin n) (LocalLiftingRing.OE E)) i l, ?_⟩
  have h := res g hg i l
  rw [Matrix.sub_apply] at h
  convert h using 2
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

include res in
variable (E) in
def TruncatedRepMatrix (k : ℕ) {g : CharactersWithLocalConditions.G} (hg : g ∈ H) : Matrix (Fin n) (Fin n) (Sk E T k) := fun i l =>
  ⟨Ideal.Quotient.mk _ ((σ g : Matrix (Fin n) (Fin n) T) i l), Subring.mem_map.2 ⟨_, lift_entry_mem_subring res hg i l, rfl⟩⟩

theorem mapMatrix_Ak_eq_quotient (k : ℕ) {g : CharactersWithLocalConditions.G} (hg : g ∈ H) :
    (Sk E T k).subtype.mapMatrix (TruncatedRepMatrix E res k hg) = (Ideal.Quotient.mk _).mapMatrix (σ g : Matrix (Fin n) (Fin n) T) := rfl

theorem isUnit_det_Ak (k : ℕ) {g : CharactersWithLocalConditions.G} (hg : g ∈ H) : IsUnit (TruncatedRepMatrix E res k hg).det := by
  rw [isUnit_S]
  change IsUnit ((Sk E T k).subtype (TruncatedRepMatrix E res k hg).det)
  rw [RingHom.map_det, mapMatrix_Ak_eq_quotient, ← RingHom.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (σ g).isUnit).map _

include res in
variable (E) in
open Classical in
def σk (k : ℕ) : AutomorphyLiftingStatement.Rep n (Sk E T k) := fun g =>
  if hg : g ∈ H then Matrix.GeneralLinearGroup.mk'' (TruncatedRepMatrix E res k hg) (isUnit_det_Ak res k hg) else 1

theorem σk_val (k : ℕ) {g : CharactersWithLocalConditions.G} (hg : g ∈ H) : (σk E res k g : Matrix (Fin n) (Fin n) (Sk E T k)) = TruncatedRepMatrix E res k hg := by
  classical
  simp only [σk, dif_pos hg]; rfl

theorem σk_coe (k : ℕ) {g : CharactersWithLocalConditions.G} (hg : g ∈ H) (i l : Fin n) :
    (((σk E res k g : Matrix (Fin n) (Fin n) (Sk E T k)) i l : Sk E T k) : T ⧸ maximalIdeal T ^ (k + 1)) =
      Ideal.Quotient.mk _ ((σ g : Matrix (Fin n) (Fin n) T) i l) := by
  rw [σk_val res k hg]; rfl

theorem σk_sub_coe (k : ℕ) {g : CharactersWithLocalConditions.G} (hg : g ∈ H) (i l : Fin n) :
    ((((σk E res k g : Matrix (Fin n) (Fin n) (Sk E T k)) - 1) i l : Sk E T k) : T ⧸ maximalIdeal T ^ (k + 1)) =
      Ideal.Quotient.mk _ (((σ g : Matrix (Fin n) (Fin n) T) - 1) i l) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, AddSubgroupClass.coe_sub, σk_coe res k hg, map_sub, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

include res in
theorem one_eq (hom : AutomorphyLiftingStatement.IsHom H σ) : σ 1 = 1 := by
  have h := hom 1 H.one_mem 1 H.one_mem
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem isLift_σk (hom : AutomorphyLiftingStatement.IsHom H σ) (cont : LocalLiftingRing.Cont H (maximalIdeal T) σ) (k : ℕ) :
    LocalLiftingRing.IsLift E H (fun _ => 1) (maximalIdeal (Sk E T k)) (σk E res k) where
  hom a ha b hb := by
    refine Matrix.GeneralLinearGroup.ext fun i l => ?_
    have e : (Sk E T k).subtype.mapMatrix (σk E res k (a * b) : Matrix (Fin n) (Fin n) (Sk E T k)) =
        (Sk E T k).subtype.mapMatrix ((σk E res k a : Matrix (Fin n) (Fin n) (Sk E T k)) * (σk E res k b : Matrix (Fin n) (Fin n) (Sk E T k))) := by
      rw [map_mul, σk_val res k (H.mul_mem ha hb), σk_val res k ha, σk_val res k hb, mapMatrix_Ak_eq_quotient, mapMatrix_Ak_eq_quotient, mapMatrix_Ak_eq_quotient,
        ← map_mul, hom a ha b hb, Units.val_mul]
    have e2 := congrFun (congrFun e i) l
    rw [Units.val_mul]
    exact Subtype.ext e2
  cont N := by
    obtain ⟨U, hU, hUs⟩ := cont (k + 1)
    refine ⟨U, hU, fun g hgU hg i l => ?_⟩
    have z : ((σk E res k g : Matrix (Fin n) (Fin n) (Sk E T k)) - 1) i l = 0 := by
      apply Subtype.ext
      rw [σk_sub_coe res k hg, Ideal.Quotient.eq_zero_iff_mem.2 (hUs g hgU hg i l)]; rfl
    rw [z]; exact Ideal.zero_mem _
  red g hg i l := by
    refine ⟨(1 : Matrix (Fin n) (Fin n) (LocalLiftingRing.OE E)) i l, ?_, ?_⟩
    · refine nonunit_S _ (((σ g : Matrix (Fin n) (Fin n) T) - 1) i l) ?_ (res g hg i l)
      rw [AddSubgroupClass.coe_sub, σk_coe res k hg, coe_algebraMap_truncatedSubring, ← map_sub, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

end Lift

theorem smul_top_mem {T : Type} [CommRing T] {I : Ideal T} {x : T} : x ∈ I • (⊤ : Submodule T T) ↔ x ∈ I := by
  refine ⟨fun h => Submodule.smul_le.2 (fun r hr y _ => Ideal.mul_mem_right y I hr) h, fun h => ?_⟩
  simpa using Submodule.smul_mem_smul h (Submodule.mem_top (x := (1 : T)))

section Univ
variable {E : PField p} [FiniteDimensional ℚ_[p] E] {T : Type} [CommRing T] [IsLocalRing T] [Algebra (LocalLiftingRing.OE E) T]
  [IsNoetherianRing T] [Finite (ResidueField T)]
  (hlam : ∀ o : LocalLiftingRing.OE E, ‖(o : PadicAlgCl p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) T o ∈ maximalIdeal T)

include hlam in
theorem algebraMap_mem_maximalIdeal_truncated_of_norm_lt (k : ℕ) (o : LocalLiftingRing.OE E) (ho : ‖(o : PadicAlgCl p)‖ < 1) :
    algebraMap (LocalLiftingRing.OE E) (Sk E T k) o ∈ maximalIdeal (Sk E T k) :=
  nonunit_S _ _ (coe_algebraMap_truncatedSubring k o) (hlam o ho)

def truncatedQuotientCNL (k : ℕ) : LocalLiftingRing.CompleteNoetherianLocalAlgebra E := finiteLocalCNL (Sk E T k) (algebraMap_mem_maximalIdeal_truncated_of_norm_lt hlam k) (exists_sub_algebraMap_mem_maximalIdeal_truncated k)

variable {n : ℕ} {H : Subgroup CharactersWithLocalConditions.G} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : AutomorphyLiftingStatement.Rep n R.R} (hu : LocalLiftingRing.IsUniv E H (fun _ => 1) R ρ)
  {σ : AutomorphyLiftingStatement.Rep n T} (hom : AutomorphyLiftingStatement.IsHom H σ) (cont : LocalLiftingRing.Cont H (maximalIdeal T) σ)
  (res : ∀ g ∈ H, ∀ i l, ((σ g : Matrix (Fin n) (Fin n) T) - 1) i l ∈ maximalIdeal T)

include hu hom cont in
theorem existsUnique_map_to_truncatedQuotient (k : ℕ) : ∃! f : R.R →ₐ[LocalLiftingRing.OE E] (truncatedQuotientCNL hlam k).R,
    ∀ g ∈ H, LocalLiftingRing.push (f : R.R →+* (truncatedQuotientCNL hlam k).R) ρ g = (σk E res k g : GL (Fin n) (truncatedQuotientCNL hlam k).R) :=
  hu.2 (truncatedQuotientCNL hlam k) (σk E res k) (isLift_σk res hom cont k)

def gk (k : ℕ) : R.R →+* Sk E T k :=
  ((existsUnique_map_to_truncatedQuotient hlam hu hom cont res k).exists.choose : R.R →ₐ[LocalLiftingRing.OE E] (truncatedQuotientCNL hlam k).R).toRingHom

theorem gk_algebraMap (k : ℕ) (o : LocalLiftingRing.OE E) :
    gk hlam hu hom cont res k (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (LocalLiftingRing.OE E) (Sk E T k) o :=
  (existsUnique_map_to_truncatedQuotient hlam hu hom cont res k).exists.choose.commutes o

theorem push_gk_eq (k : ℕ) {g : CharactersWithLocalConditions.G} (hg : g ∈ H) : LocalLiftingRing.push (gk hlam hu hom cont res k) ρ g = σk E res k g :=
  (existsUnique_map_to_truncatedQuotient hlam hu hom cont res k).exists.choose_spec g hg

theorem eq_gk_of_push_eq (k : ℕ) (f : R.R →+* Sk E T k) (hf : ∀ o : LocalLiftingRing.OE E, f (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (LocalLiftingRing.OE E) (Sk E T k) o)
    (hp : ∀ g ∈ H, LocalLiftingRing.push f ρ g = σk E res k g) : f = gk hlam hu hom cont res k := by
  let fA : R.R →ₐ[LocalLiftingRing.OE E] (truncatedQuotientCNL hlam k).R := { toRingHom := f, commutes' := hf }
  have := (existsUnique_map_to_truncatedQuotient hlam hu hom cont res k).unique (y₁ := fA) hp (existsUnique_map_to_truncatedQuotient hlam hu hom cont res k).exists.choose_spec
  exact congrArg AlgHom.toRingHom this

variable (E T) in
def πk {k k' : ℕ} (h : k ≤ k') : Sk E T k' →+* Sk E T k :=
  ((Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))).comp (Sk E T k').subtype).codRestrict (Sk E T k)
    fun x => by
      obtain ⟨t, ht, e⟩ := Subring.mem_map.1 x.2
      exact Subring.mem_map.2 ⟨t, ht, by simp [← e, Ideal.Quotient.factor_mk]⟩

theorem πk_coe {k k' : ℕ} (h : k ≤ k') (x : Sk E T k') :
    ((πk E T h x : Sk E T k) : T ⧸ maximalIdeal T ^ (k + 1)) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h)) (x : T ⧸ maximalIdeal T ^ (k' + 1)) := rfl

theorem projection_comp_gk {k k' : ℕ} (h : k ≤ k') :
    (πk E T h).comp (gk hlam hu hom cont res k') = gk hlam hu hom cont res k := by
  refine eq_gk_of_push_eq hlam hu hom cont res k _ (fun o => ?_) (fun g hg => ?_)
  · apply Subtype.ext
    rw [RingHom.comp_apply, πk_coe, gk_algebraMap, coe_algebraMap_truncatedSubring, coe_algebraMap_truncatedSubring, Ideal.Quotient.factor_mk]
  · refine Matrix.GeneralLinearGroup.ext fun i l => Subtype.ext ?_
    have e : (((LocalLiftingRing.push (gk hlam hu hom cont res k') ρ g : Matrix (Fin n) (Fin n) (Sk E T k')) i l : Sk E T k') :
        T ⧸ maximalIdeal T ^ (k' + 1)) = (((σk E res k' g : Matrix (Fin n) (Fin n) (Sk E T k')) i l : Sk E T k') :
        T ⧸ maximalIdeal T ^ (k' + 1)) := by rw [push_gk_eq hlam hu hom cont res k' hg]
    change ((πk E T h (gk hlam hu hom cont res k' ((ρ g : Matrix (Fin n) (Fin n) R.R) i l)) : Sk E T k) : T ⧸ maximalIdeal T ^ (k + 1)) = _
    rw [πk_coe, σk_coe res k hg]
    change Ideal.Quotient.factor _ (((LocalLiftingRing.push (gk hlam hu hom cont res k') ρ g : Matrix (Fin n) (Fin n) (Sk E T k')) i l : Sk E T k') : T ⧸ maximalIdeal T ^ (k' + 1)) = _
    rw [e, σk_coe res k' hg, Ideal.Quotient.factor_mk]

theorem coe_gk_eq_factor {k k' : ℕ} (h : k ≤ k') (r : R.R) :
    ((gk hlam hu hom cont res k r : Sk E T k) : T ⧸ maximalIdeal T ^ (k + 1)) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
        ((gk hlam hu hom cont res k' r : Sk E T k') : T ⧸ maximalIdeal T ^ (k' + 1)) := by
  rw [← projection_comp_gk hlam hu hom cont res h]; rfl

def truncationLift₃ (k : ℕ) (r : R.R) : T :=
  (Ideal.Quotient.mk_surjective ((gk hlam hu hom cont res k r : Sk E T k) : T ⧸ maximalIdeal T ^ (k + 1))).choose

theorem truncationLift₃_spec (k : ℕ) (r : R.R) :
    Ideal.Quotient.mk (maximalIdeal T ^ (k + 1)) (truncationLift₃ hlam hu hom cont res k r) = gk hlam hu hom cont res k r :=
  (Ideal.Quotient.mk_surjective _).choose_spec

theorem liftk_sub_mem_maximalIdeal_pow {k k' : ℕ} (h : k ≤ k') (r : R.R) :
    truncationLift₃ hlam hu hom cont res k' r - truncationLift₃ hlam hu hom cont res k r ∈ maximalIdeal T ^ (k + 1) := by
  rw [← Ideal.Quotient.eq, truncationLift₃_spec, coe_gk_eq_factor hlam hu hom cont res h, ← truncationLift₃_spec hlam hu hom cont res k' r,
    Ideal.Quotient.factor_mk]

variable [IsAdicComplete (maximalIdeal T) T]

theorem eq_of_mk {x y : T} (h : ∀ k, Ideal.Quotient.mk (maximalIdeal T ^ (k + 1)) x = Ideal.Quotient.mk _ y) : x = y := by
  refine sub_eq_zero.1 (IsHausdorff.haus (I := maximalIdeal T) inferInstance (x - y) fun m => ?_)
  rw [SModEq.sub_mem, sub_zero, smul_top_mem]
  cases m with
  | zero => simp
  | succ k => exact Ideal.Quotient.eq.1 (h k)

theorem exists_lim (r : R.R) : ∃ L : T, ∀ k, Ideal.Quotient.mk (maximalIdeal T ^ (k + 1)) L = gk hlam hu hom cont res k r := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal T) inferInstance
    (f := fun m => truncationLift₃ hlam hu hom cont res (m - 1) r) (fun {a b} hab => by
      rw [SModEq.sub_mem, smul_top_mem]
      cases a with
      | zero => simp
      | succ a =>
        have := liftk_sub_mem_maximalIdeal_pow hlam hu hom cont res (k := a) (k' := b - 1) (by omega) r
        rw [← neg_sub]; exact Ideal.neg_mem_iff _ |>.2 (by simpa using this))
  refine ⟨L, fun k => ?_⟩
  have := hL (k + 1)
  rw [SModEq.sub_mem, smul_top_mem] at this
  rw [← truncationLift₃_spec hlam hu hom cont res k r, eq_comm, Ideal.Quotient.eq]
  simpa using this

def GluedLimitHom : R.R →+* T where
  toFun r := (exists_lim hlam hu hom cont res r).choose
  map_one' := eq_of_mk fun k => by
    rw [(exists_lim hlam hu hom cont res 1).choose_spec k, map_one, map_one]; rfl
  map_mul' a b := eq_of_mk fun k => by
    rw [(exists_lim hlam hu hom cont res (a * b)).choose_spec k, map_mul, map_mul,
      (exists_lim hlam hu hom cont res a).choose_spec k, (exists_lim hlam hu hom cont res b).choose_spec k]; rfl
  map_zero' := eq_of_mk fun k => by
    rw [(exists_lim hlam hu hom cont res 0).choose_spec k, map_zero, map_zero]; rfl
  map_add' a b := eq_of_mk fun k => by
    rw [(exists_lim hlam hu hom cont res (a + b)).choose_spec k, map_add, map_add,
      (exists_lim hlam hu hom cont res a).choose_spec k, (exists_lim hlam hu hom cont res b).choose_spec k]; rfl

theorem Fg_spec (k : ℕ) (r : R.R) :
    Ideal.Quotient.mk (maximalIdeal T ^ (k + 1)) (GluedLimitHom hlam hu hom cont res r) = gk hlam hu hom cont res k r :=
  (exists_lim hlam hu hom cont res r).choose_spec k

end Univ

theorem glue {E : PField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {H : Subgroup CharactersWithLocalConditions.G} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : AutomorphyLiftingStatement.Rep n R.R}
    (hu : LocalLiftingRing.IsUniv E H (fun _ => 1) R ρ)
    {T : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [IsAdicComplete (IsLocalRing.maximalIdeal T) T]
    [Finite (IsLocalRing.ResidueField T)] [Algebra (LocalLiftingRing.OE E) T]
    (hlam : ∀ o : LocalLiftingRing.OE E, ‖(o : PadicAlgCl p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) T o ∈ IsLocalRing.maximalIdeal T)
    {σ : AutomorphyLiftingStatement.Rep n T} (hom : AutomorphyLiftingStatement.IsHom H σ) (cont : LocalLiftingRing.Cont H (IsLocalRing.maximalIdeal T) σ)
    (res : ∀ g ∈ H, ∀ i l, ((σ g : Matrix (Fin n) (Fin n) T) - 1) i l ∈ IsLocalRing.maximalIdeal T) :
    ∃ F : R.R →+* T, (∀ o : LocalLiftingRing.OE E, F (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (LocalLiftingRing.OE E) T o) ∧
      ∀ g ∈ H, LocalLiftingRing.push F ρ g = σ g := by
  refine ⟨GluedLimitHom hlam hu hom cont res, fun o => eq_of_mk fun k => ?_, fun g hg => ?_⟩
  · rw [Fg_spec, gk_algebraMap, coe_algebraMap_truncatedSubring]
  · refine Matrix.GeneralLinearGroup.ext fun i l => eq_of_mk fun k => ?_
    have e : (((LocalLiftingRing.push (gk hlam hu hom cont res k) ρ g : Matrix (Fin n) (Fin n) (Sk E T k)) i l : Sk E T k) :
        T ⧸ maximalIdeal T ^ (k + 1)) = (((σk E res k g : Matrix (Fin n) (Fin n) (Sk E T k)) i l : Sk E T k) :
        T ⧸ maximalIdeal T ^ (k + 1)) := by rw [push_gk_eq hlam hu hom cont res k hg]
    change Ideal.Quotient.mk _ (GluedLimitHom hlam hu hom cont res ((ρ g : Matrix (Fin n) (Fin n) R.R) i l)) = _
    rw [Fg_spec, ← σk_coe (E := E) res k hg, ← e]; rfl

end ArtinAllFieldsProofs.CrystallineLiftingRing
