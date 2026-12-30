import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.PowerResidueSymbolLogarithm
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Meta.IdeleCharacterComponents
open Ch _root_.ArtinAllFields.Cx Lc Function
open ArtinSoluble.Z.K.Ad (val)
variable {q : ℕ} {K A : Type} [Field K] [NumberField K] [AddCommGroup A] {σ : K} {S T : Set (Pl K)} {v : Pl K} {ψ : (Af K)ˣ →* Multiplicative A} {x y : (Af K)ˣ}

theorem ideleComponent_surjective (v : Pl K) : Surjective (evU v) := fun y => by
  let f : v.adicCompletion K →* Af K := ⟨⟨RestrictedProduct.mulSingle (fun v : Pl K => v.adicCompletionIntegers K) v,
    RestrictedProduct.mulSingle_one ..⟩, RestrictedProduct.mulSingle_mul _ _⟩
  exact ⟨Units.map f y, Units.ext (Pi.mulSingle_eq_same (M := fun v : Pl K => v.adicCompletion K) v y.1)⟩

theorem part_congr (e : evU v x = evU v y) : part {v} x = part {v} y := idele_ext fun w => by
  rcases eq_or_ne w v with rfl | ne <;> simp [*]

theorem finite_val (x : (Af K)ˣ) : {v | val v x.1 ≠ 1}.Finite := Filter.eventually_cofinite.1 (IsDedekindDomain.FiniteAdeleRing.isUnit_iff.1 x.isUnit).2
theorem ordAt_mul (v : Pl K) (x y) : ordAt v (x * y) = ordAt v x + ordAt v y := by simp only [Tm.ordAt_eq, map_mul, Tm.ord_mul]
theorem ordAt_zero : ordAt v x = 0 ↔ val v x.1 = 1 := Tm.ord_zero (x := evU v x)
theorem val_princ (x : Kˣ) : val v (princ x).1 = v.valuation K x := Tm.val_princ x
theorem ordAt_unif : ordAt v (unif v) = 1 := by rw [ordAt, valuation_unif]; simp

theorem cls_one (h : IsClassFn S ψ) (k : ∀ v ∈ T, v ∉ S ∧ val v x.1 = 1) : ψ (part T x) = 1 := by
  have := h.unram 1 (part T x) fun v _ => by rw [valuation_part, ite_eq_right_iff]; exact fun m => (k v m).2
  rwa [part_part, (Set.inter_eq_right (s := Sᶜ)).2 fun v m => (k v m).1, one_mul, map_one] at this

theorem sum_parts (fin : S.Finite) (h : IsClassFn S ψ) (T : Set (Pl K)) (x) : (ψ (part T x)).toAdd = ∑ᶠ v ∈ T, (ψ (part {v} x)).toAdd := by
  obtain ⟨s, e⟩ := ((fin.union (finite_val x)).inter_of_right T).exists_finset
  have o : ∀ v ∈ T \ s, v ∉ S ∧ val v x.1 = 1 := fun v m => by simpa [e, m.1] using m.2
  have : part T x = (∏ v ∈ s, part {v} x) * part (T \ s) x := idele_ext fun v => by
    by_cases m : v ∈ s
    · simp [m, ((e v).1 m).1]
    · simp [m]
  rw [this, map_mul, cls_one h o, mul_one, map_prod, toAdd_prod]
  exact (finsum_mem_eq_sum_of_subset _ (fun v m => by_contra fun n => m.2 (toAdd_eq_zero.2 (cls_one h (by rintro _ rfl; exact o _ ⟨m.1, n⟩))))
    fun v m => ((e v).1 m).1).symm

theorem part_unr (h : IsClassFn S ψ) (n : v ∉ S) (x) : (ψ (part {v} x)).toAdd = ordAt v x • (ψ (unif v)).toAdd := by
  have := cls_one h (T := {v}) (x := x / unif v ^ ordAt v x) (by
    rintro v rfl
    exact ⟨n, ordAt_zero.1 (by rw [Tm.hom_div (ordAt_mul v), Tm.hom_zpow (ordAt_mul v), ordAt_unif]; simp)⟩)
  rw [map_div, map_div, div_eq_one, map_zpow, map_zpow] at this
  rw [this, toAdd_zpow, unif, part_part, Set.inter_self]

theorem cls_princ (h : IsClassFn S ψ) (x) : ψ (princ x) = 1 := by simpa using h.princ 1 x

theorem zero_of_unif {f : Kˣ → A} (h : ∀ x y, f (x * y) = f x + f y) (k : ∀ x, ordAt v (princ x) = 1 → f x = 0) (x) : f x = 0 := by
  obtain ⟨ϖ, o⟩ : ∃ ϖ, ordAt v (princ ϖ) = 1 := by
    have := ordAt_unif (v := v)
    rw [unif, ordAt, valuation_part, if_pos (by rfl)] at this
    exact ⟨_, this⟩
  have := k (x * ϖ ^ (1 - ordAt v (princ x))) (by rw [map_mul, map_zpow, ordAt_mul, Tm.hom_zpow (ordAt_mul v), o]; simp)
  rwa [h, Tm.hom_zpow h, k ϖ o, smul_zero, add_zero] at this

theorem irred (odd : Odd q) {d : Kˣ} (o : ordAt v (princ d) = 1) : Irreducible (Polynomial.X ^ q - Polynomial.C d.val) :=
  X_pow_sub_C_irreducible_of_odd odd fun l pr _ b e => by
    obtain ⟨b, rfl⟩ := (isUnit_pow_iff pr.ne_zero).1 ⟨d, e.symm⟩
    rw [← show b ^ (l : ℤ) = d from Units.ext (by simpa), map_zpow, Tm.hom_zpow (ordAt_mul v)] at o
    exact pr.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨_, o.symm⟩)

structure IsKum (σ : K) (Ψ : Kˣ → (Af K)ˣ →* Multiplicative (ZMod q)) : Prop where
  mul : ∀ d d' x, Ψ (d * d') x = Ψ d x * Ψ d' x
  alt : ∀ d v, ordAt v (princ d) = 1 → Ψ d (part {v} (princ d)) = 1
  loc : ∀ d v z, z ^ q = evU v (princ d) → ∀ x, Ψ d (part {v} x) = 1
  cls : ∀ S ⊇ wild q K, ∀ d, IsSUnit S (princ d) → IsClassFn S (Ψ d)
  res : ∀ S ⊇ wild q K, ∀ d, IsSUnit S (princ d) → ∀ v ∉ S,
    v.valuation K ((d : K) ^ ((Ideal.absNorm v.asIdeal - 1) / q) - σ ^ (Ψ d (unif v)).toAdd.val) < 1

variable {Ψ : Kˣ → (Af K)ˣ →* Multiplicative (ZMod q)} (k : IsKum σ Ψ) (h : Ok q σ S)
include k h

theorem IsKum.tame_eq (n : v ∉ S) (x y) : tame q σ v x y = (Ψ x (part {v} (princ y))).toAdd := by
  obtain ⟨ℓ, l⟩ := h.exists_log n
  rw [l.tame_eq, ← sub_eq_zero]
  revert x
  refine zero_of_unif (v := v) (fun a b => by simp only [map_mul, l.mul, ordAt_mul, k.mul, toAdd_mul]; module) fun x ox => ?_
  revert y
  refine zero_of_unif (v := v) (fun a b => by simp only [map_mul, l.mul, ordAt_mul, toAdd_mul]; module) fun y oy => ?_
  obtain ⟨u, rfl⟩ : ∃ u, y * u = x := mul_left_surjective y x
  have ou : val v (princ u).1 = 1 := ordAt_zero.1 (by rw [map_mul, ordAt_mul] at ox; omega)
  have su : IsSUnit {v}ᶜ (princ u) := fun w m => by rwa [show w = v by simpa using m]
  have wi : wild q K ⊆ {v}ᶜ := Set.subset_compl_singleton_iff.2 fun m => n (h.lev.wild m)
  rw [ox, k.mul, k.alt y v oy, one_mul, part_unr (k.cls _ wi u su) (by simp), oy, map_mul, map_mul, l.mul,
    (l.rat_iff ((val_princ u).symm.trans ou) _).2 (k.res _ wi u su v (by simp))]
  module

theorem IsKum.sym_eq (x y) (pw : ∀ v ∈ S, ∃ z, z ^ q = evU v (princ x)) : sym q σ S x y = 0 := by
  have c := k.cls (S ∪ {v | val v (princ x).1 ≠ 1}) (fun v m => .inl (h.lev.wild m)) x fun v n => not_not.1 fun e => n (.inr e)
  have s := sum_parts (h.lev.finite.union (finite_val _)) c
  have := congrArg Multiplicative.toAdd (cls_princ c y)
  rw [← part_mul_compl S (princ y), map_mul, toAdd_mul, s S, s Sᶜ,
    finsum_mem_of_eqOn_zero fun v m => (pw v m).elim fun z e => toAdd_eq_zero.2 (k.loc x v z e _), zero_add] at this
  exact (finsum_mem_congr rfl fun v n => k.tame_eq h n x y).trans this

end ArtinAllFields.EF.Sh.Meta.IdeleCharacterComponents
