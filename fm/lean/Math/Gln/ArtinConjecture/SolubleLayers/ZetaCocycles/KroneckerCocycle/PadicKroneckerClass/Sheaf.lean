import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.PadicKroneckerClass
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' n'' I I' : Type} [Fintype n] [Fintype n']
  [Fintype n''] {S : Smoothing k n} {U : I → Set (n → Af k)} {T T' Z : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]}
  {R : Subring ℂ_[p]} {r : ℕ}
variable {a : ℂ_[p]} {s : List I}

variable (k n p) in
abbrev Fn : Type := (n → Af k) → ℂ_[p]

theorem sec_anti (h : F ∈ X.sec R T) (l : T' ⊆ T) : F ∈ X.sec R T' :=
  ⟨fun ε hε => let ⟨L, a, c, G, b, d, e⟩ := h.1 ε hε; ⟨L, a, c, G, b, fun _ m => d ⟨l m.1, m.2⟩, fun x m => e x ⟨l m.1, m.2⟩⟩,
    fun x m => h.2 x ⟨l m.1, m.2⟩⟩

theorem etale_core : T ∩ zeroAt X.conn ⊆ X.core T := fun _ h => ⟨h.1, fun i w m => h.2 i w m.1⟩

variable (X R T) in
def O : Subring (Fn k p n) where
  carrier := {F | ∀ T' ⊆ T, X.IsTube T' → F ∈ X.sec R T'}
  zero_mem' _ _ t := t.const_mem R.zero_mem
  one_mem' _ _ t := t.const_mem R.one_mem
  add_mem' a b T l t := ⟨(a T l t).1.add (b T l t).1, fun x m => R.add_mem ((a T l t).2 x m) ((b T l t).2 x m)⟩
  mul_mem' a b T l t := ⟨(a T l t).1.mul (b T l t).1, fun x m => R.mul_mem ((a T l t).2 x m) ((b T l t).2 x m)⟩
  neg_mem' {F} a T l t := ⟨by rw [← neg_one_mul F]; exact (t.const_mem (R.neg_mem R.one_mem)).1.mul (a T l t).1, fun x m => R.neg_mem ((a T l t).2 x m)⟩

theorem O.of (h : F ∈ X.sec R T) : F ∈ O X T R := fun _ l _ => sec_anti h l
theorem O.sec (h : F ∈ O X T R) (t : X.IsTube T) : F ∈ X.sec R T := h T subset_rfl t
theorem O.anti (l : T' ⊆ T) (h : F ∈ O X T R) : F ∈ O X T' R := fun _ m => h _ (m.trans l)
theorem O.top (h : F ∈ O X T R) : F ∈ O X T ⊤ := fun _ m t => ⟨(h _ m t).1, fun _ _ => trivial⟩
theorem O.smul (ha : a ∈ R) (h : F ∈ O X T R) : a • F ∈ O X T R := (O X T R).mul_mem (x := fun _ => a) (fun _ _ t => t.const_mem ha) h
theorem O.congr (h : F ∈ O X T R) (e : EqOn F F' T) : F' ∈ O X T R := fun T' l t =>
  ⟨fun ε hε => let ⟨L, a, c, G, b, d, f⟩ := (h T' l t).1 ε hε; ⟨L, a, c, G, b, d, fun x m => e (l m.1) ▸ f x m⟩,
    fun x m => e (l m.1) ▸ (h T' l t).2 x m⟩

variable (X R S T) in
def SheafSections₂ : AddSubgroup (Fn k p n) where
  carrier := {F | F ∈ O X T R ∧ X.HasSpec S T F}
  zero_mem' := ⟨zero_mem _, by simp [CMTypeData.HasSpec]⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun ν h x m => by simp [mul_add, Finset.sum_add_distrib, a.2 ν h x m, b.2 ν h x m]⟩
  neg_mem' a := ⟨neg_mem a.1, fun ν h x m => by simp [a.2 ν h x m]⟩

theorem SheafSections₂.anti (l : T' ⊆ T) (h : F ∈ SheafSections₂ X S T R) : F ∈ SheafSections₂ X S T' R := ⟨O.anti l h.1, fun ν k x m => h.2 ν k x ⟨l m.1, m.2⟩⟩
theorem SheafSections₂.top (h : F ∈ SheafSections₂ X S T R) : F ∈ SheafSections₂ X S T ⊤ := ⟨O.top h.1, h.2⟩
theorem SheafSections₂.smul (ha : a ∈ R) (h : F ∈ SheafSections₂ X S T R) : a • F ∈ SheafSections₂ X S T R :=
  ⟨O.smul ha h.1, fun ν k x m => by simp [mul_left_comm _ a, ← Finset.mul_sum, h.2 ν k x m]⟩

variable (X T a) in
def FunctionsZeroModulo : AddSubgroup (Fn k p n) where
  carrier := {F | ∀ x ∈ X.core T, ‖F x‖ ≤ ‖a‖}
  zero_mem' := by simp
  add_mem' a b x m := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a x m) (b x m))
  neg_mem' := by simp

theorem mem_small_iff_norm_le : F ∈ FunctionsZeroModulo X T a ↔ ∀ x ∈ X.core T, ‖F x‖ ≤ ‖a‖ := .rfl
theorem mem_small_zero_iff : F ∈ FunctionsZeroModulo X T 0 ↔ ∀ x ∈ X.core T, F x = 0 := by simp [mem_small_iff_norm_le]
theorem FunctionsZeroModulo.anti (l : T' ⊆ T) (h : F ∈ FunctionsZeroModulo X T a) : F ∈ FunctionsZeroModulo X T' a := fun x m => h x ⟨l m.1, m.2⟩
theorem FunctionsZeroModulo.zero (h : F ∈ FunctionsZeroModulo X T 0) : F ∈ FunctionsZeroModulo X T a := fun x m => (h x m).trans (by simp)
theorem FunctionsZeroModulo.smul (a : ℂ_[p]) (h : F ∈ FunctionsZeroModulo X T 0) : a • F ∈ FunctionsZeroModulo X T 0 := fun x m => by simp [mem_small_zero_iff.1 h x m]

variable (X S T) in
structure ST : Prop where
  tube : X.IsTube T
  stable : S.Stable T

theorem ST.inter (h : ST X S T) (h' : ST X S T') : ST X S (T ∩ T') := ⟨h.1.inter h'.1, fun x m t k => ⟨h.2 x m.1 t k, h'.2 x m.2 t k⟩⟩
theorem ST.inter_meet (h : ST X S T) (hU : ∀ i, ST X S (U i)) (s) : ST X S (T ∩ meet U s) := by
  induction s with
  | nil => simpa
  | cons i s ih => rw [meet_cons, inter_left_comm]; exact (hU i).inter ih
theorem st_meet (hU : ∀ i, ST X S (U i)) (h : s.length ≠ 0) : ST X S (meet U s) := by
  obtain _ | ⟨i, s⟩ := s
  exacts [(h rfl).elim, by rw [meet_cons]; exact (hU i).inter_meet hU s]

variable (X S) in
structure IsProj (e : Fn k p n →ₗ[ℂ_[p]] Fn k p n) : Prop where
  mem : ∀ {T R F}, ST X S T → R = Witt p ∨ R = ⊤ → F ∈ O X T R → e F ∈ SheafSections₂ X S T R
  fix : ∀ {T R F}, ST X S T → F ∈ SheafSections₂ X S T R → F - e F ∈ FunctionsZeroModulo X T 0
  small : ∀ {T R F a}, ST X S T → F ∈ O X T R → F ∈ FunctionsZeroModulo X T a → e F ∈ FunctionsZeroModulo X T a

theorem exists_proj (hS : S.Good X) : ∃ e, IsProj X S e := (CMTypeData.exists_projector hS).imp fun _ h =>
  ⟨fun t hR m => (h _ t.1 t.2 _ hR _ (O.sec m t.1)).imp O.of And.left,
    fun t m => mem_small_zero_iff.2 fun _ k => sub_eq_zero.2 ((h _ t.1 t.2 ⊤ (.inr rfl) _ (O.sec (O.top m.1) t.1)).2.2.1 m.2 k).symm,
    fun t m => (h _ t.1 t.2 ⊤ (.inr rfl) _ (O.sec (O.top m) t.1)).2.2.2 _⟩

theorem isFin_empty : X.IsFin (∅ : Set (n → Af k)) := ⟨∅, isCompact_empty, isOpen_empty, by simp⟩

variable (X S U Z) in
structure Cov : Prop where
  good : S.Good X
  fin : X.IsFin Z
  stable : S.Stable Z
  tube : ∀ i, ST X S (U i)
  cover : ∃ s : Finset I, Zᶜ ⊆ ⋃ i ∈ s, U i

variable (X S U R r a) in
def IsQuotientCechExactAt : Prop := ∀ c : List I → Fn k p n, (∀ s, s.length = r → c s ∈ SheafSections₂ X S (meet U s) R) →
  (∀ s, s.length = r + 1 → cob c s ∈ FunctionsZeroModulo X (meet U s) a) →
  ∃ b : List I → Fn k p n, b [] = 0 ∧ (∀ s, b s ∈ SheafSections₂ X S (meet U s) R) ∧ ∀ s, s.length = r → c s - cob b s ∈ FunctionsZeroModulo X (meet U s) a

def add (T : Set (n → Af k)) (U : I → Set (n → Af k)) (i : Option I) : Set (n → Af k) := i.elim T U

@[simp] theorem meet_some : meet (add T U) (s.map some) = meet U s := meet_map _ _

theorem pure_or (s : List (Option I)) : (∃ t : List I, t.map some = s) ∨ none ∈ s :=
  or_iff_not_imp_right.2 fun h => (range_list_map some).ge fun i m => Option.ne_none_iff_exists.1 fun e => h (e ▸ m)

def ext₀ : (List I → Fn k p n) →ₗ[ℂ_[p]] List (Option I) → Fn k p n where
  __ := Function.ExtendByZero.hom _ (List.map some)
  map_smul' a c := by simpa using! Function.extend_smul a (List.map some) c 0

@[simp] theorem ext₀_some (c : List I → Fn k p n) : ext₀ c (s.map some) = c s := (Option.some_injective I).list_map.extend_apply _ _ _
theorem ext₀_none (c : List I → Fn k p n) {s} (h : none ∈ s) : ext₀ c s = 0 :=
  Function.extend_apply' (f := List.map some) _ _ _ fun ⟨t, e⟩ => by simp [← e] at h

theorem cob_ext₀ (P : Set (n → Af k) → AddSubgroup (Fn k p n)) (anti : ∀ {T T' F}, T' ⊆ T → F ∈ P T → F ∈ P T') {c} {s : List (Option I)}
    (m : none ∈ s) (h : ∀ t : List I, t.length + 1 = s.length → c t ∈ P (T ∩ meet U t)) : cob (ext₀ c) s ∈ P (meet (add T U) s) :=
  cob_mem fun t ht l => by
    obtain ⟨t, rfl⟩ | k := pure_or t
    · rw [ext₀_some]; exact anti (T := T ∩ meet U t) (fun x hx => ⟨hx none m, meet_some.le (meet_anti ht hx)⟩) (h t (by simpa using l))
    · simp [ext₀_none _ k]

namespace Cov
variable (C : Cov X S U Z)
include C

theorem shrink (t : X.IsTube T) (l : Z ⊆ T) : ∃ T' ⊆ T, ST X S T' ∧ Z ⊆ T' :=
  ⟨_, fun x (h : ∀ t ∈ S.trans, x + t ∈ T) => by simpa using h 0 ⟨fun _ _ _ => rfl, S.Λ.zero_mem⟩, ⟨t.exists_stable C.good,
    fun x h t a u b => by
      rw [add_assoc]; exact h _ ⟨fun i w m => (congrArg₂ (· + ·) (a.1 i w m) (b.1 i w m)).trans (add_zero 0), S.Λ.add_mem a.2 b.2⟩⟩,
    fun x m t h => l (C.stable x m t h)⟩

theorem exists_nbhd : ∃ T, ST X S T ∧ Z ⊆ T :=
  let ⟨_, t, l, _⟩ := CMTypeData.exists_tube C.fin isFin_empty (by simp); (C.shrink t l).imp fun _ => And.right

theorem add (t : ST X S T) (l : Z ⊆ T) : Cov X S (add T U) ∅ :=
  ⟨C.good, isFin_empty, nofun, Option.rec t C.tube, C.cover.elim fun s h => ⟨s.insertNone, fun x _ => by
    by_cases m : x ∈ Z
    · exact mem_iUnion₂.2 ⟨none, by simp, l m⟩
    · obtain ⟨i, a, b⟩ := mem_iUnion₂.1 (h m); exact mem_iUnion₂.2 ⟨some i, by simpa, b⟩⟩⟩

theorem ex_empty (e : Z = ∅) (hR : R = Witt p ∨ R = ⊤) (ha : a ∈ R) (hr : r ≠ 0) : IsQuotientCechExactAt X S U R r a := fun c m z => by
  obtain ⟨b, h₁, h₂⟩ := CMTypeData.exactAt_spec hR C.good (fun i => (C.tube i).1) (fun i => (C.tube i).2) (by simpa [e] using C.cover) ha r c
    (by rintro (_ | ⟨i, s⟩) l; exacts [(hr l.symm).elim, ⟨O.sec (m _ l).1 (st_meet C.tube (by simp)).1, (m _ l).2⟩]) z
  refine ⟨fun s => if s.length + 1 = r then b s else 0, ite_eq_right_iff.2 (h₁ []), fun s => ?_, fun s l => ?_⟩
  · dsimp only; split_ifs with l
    · cases s; exacts [by rw [show b [] = 0 from h₁ [] l]; exact zero_mem _, And.imp_left O.of (h₁ _ l)]
    · exact zero_mem _
  · rw [cob_congr (c' := b) fun t _ k => if_pos (k.trans l)]; exact h₂ s l

theorem ex (h : Z = ∅ ∨ r < dim k n) (hR : R = Witt p ∨ R = ⊤) (ha : a ∈ R) (hr : r ≠ 0) : IsQuotientCechExactAt X S U R r a := fun c m z => by
  obtain ⟨T, t, le⟩ := C.exists_nbhd
  obtain ⟨e, he⟩ := exists_proj C.good
  have st := t.inter_meet C.tube
  have m' := fun s l => SheafSections₂.anti (inter_subset_right (s := T)) (m s l)
  obtain ⟨u, u₁, u₂⟩ := CMTypeData.exactAt_tube hR t.1 (fun i => (C.tube i).1) C.fin C.cover ha h c
    (fun s l => O.sec (m' s l).1 (st s).1) fun s l => FunctionsZeroModulo.anti inter_subset_right (z s l)
  obtain ⟨b, b₀, b₁, b₂⟩ := (C.add t le).ex_empty rfl hR ha hr
    (fun s => ext₀ (fun s => c s - cob (fun t => e (u t)) s) s + cob (ext₀ fun t => e (u t)) s) (fun s l => by
      obtain ⟨s, rfl⟩ | k := pure_or s
      · simpa [cob_map] using m s (by simpa using l)
      rw [ext₀_none _ k, zero_add]
      exact cob_ext₀ (SheafSections₂ X S · R) SheafSections₂.anti k fun t k => he.mem (st t) hR (O.of (u₁ t (k.trans l)))) fun s l => by
      rw [cob_add, cob_cob, add_zero]
      obtain ⟨s, rfl⟩ | k := pure_or s
      · simpa [cob_map, cob_sub] using z s (by simpa using l)
      refine cob_ext₀ (FunctionsZeroModulo X · a) FunctionsZeroModulo.anti k fun s k => ?_
      replace l : s.length = r := by omega
      simpa [map_cob] using add_mem (FunctionsZeroModulo.zero (he.fix (st s) (m' s l))) (he.small (st s) (sub_mem (m' s l).1
        (cob_mem fun t ht k => O.anti (inter_subset_inter_right _ (meet_anti ht)) (O.of (u₁ t (k.trans l))))) (u₂ s l))
  exact ⟨fun s => b (s.map some), b₀, fun s => by simpa using b₁ (s.map some), fun s l => by simpa [cob_map] using b₂ (s.map some) (by simpa)⟩

end Cov
end ArtinSoluble.Z.K.PadicKroneckerClass
