import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open RamanujanBound Variety Filter
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective]
  {R Ω : Type} [CommRing R] [Algebra k R] [Field Ω] [Algebra k Ω] {α : R →ₐ[k] Ω} {V : ValuationSubring Ω} {x : X.Point} {g : X.G} {b : X.A}

variable (k) in
theorem exists_point [Algebra.FiniteType k R] (P : Ideal R) [h : P.IsPrime] {r} (ne : r ∉ P) : ∃ a : R →ₐ[k] k, (∀ r ∈ P, a r = 0) ∧ a r ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  rw [← this.out h.isRadical, Ideal.jacobson, Ideal.mem_sInf] at ne
  push Not at ne
  obtain ⟨M, ⟨le, _⟩, ne⟩ := ne
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ M)
  exact ⟨(IsAlgClosed.lift : R ⧸ M →ₐ[k] k).comp (Ideal.Quotient.mkₐ k M), by simpa [Ideal.Quotient.eq_zero_iff_mem] using ⟨le, ne⟩⟩

theorem exists_prime (int : ∀ r, α r ∈ V) : ∃ P : Ideal R, P.IsPrime ∧ ∀ r, r ∈ P ↔ V.valuation (α r) < 1 :=
  ⟨(IsLocalRing.maximalIdeal V).comap (α.toRingHom.codRestrict V int), inferInstance, fun _ => V.valuation_lt_one_iff _⟩

variable (α V) in
def Special (a : R →ₐ[k] k) : Prop := ∀ r, V.valuation (α r) < 1 → a r = 0

theorem exists_special [Algebra.FiniteType k R] (int : ∀ r, α r ∈ V) (r) (ne : ¬V.valuation (α r) < 1) : ∃ a, Special α V a ∧ a r ≠ 0 := by
  obtain ⟨P, _, e⟩ := exists_prime int
  simpa only [Special, ← e] using exists_point k P ((e r).not.2 ne)

theorem exists_pole {c : Ω} (h : ¬IsIntegral k c) : ∃ V : ValuationSubring Ω, (∀ c, algebraMap k Ω c ∈ V) ∧ c ∉ V := by
  have : IsIntegrallyClosedIn (integralClosure k Ω).toSubring Ω := inferInstanceAs (IsIntegrallyClosedIn (integralClosure k Ω) Ω)
  exact (Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure k Ω).toSubring) h).imp fun _ =>
    And.imp_left fun le c => le ((integralClosure k Ω).algebraMap_mem c)

variable (k R) in
structure Hartogs : Prop where
  two : 2 ≤ Algebra.trdeg k R
  dvd {a b : R} : a ≠ 0 → (∀ (P : Ideal R) [P.IsPrime], (∀ c, a ∣ c * b → c ∈ P) → ∀ r, IsIntegral k (algebraMap R P.ResidueField r)) → a ∣ b

variable (X R) in
structure Param where
  eval : X.A →ₐ[k] R
  top : X.irr.map eval = ⊤

namespace Param
variable (φ : Param X R)

def coords (α : R →ₐ[k] Ω) : X.Coords Ω := ⟨α.comp φ.eval, fun h => RingHom.ker_ne_top α (top_unique (φ.top ▸ Ideal.map_le_iff_le_comap.2 h))⟩

abbrev pt (α : R →ₐ[k] Ω) : X.Point := (φ.coords α).pt

theorem mem_pt (h : b ∈ X.deg g) : b ∈ (φ.pt α).ideal ↔ α (φ.eval b) = 0 := Coords.mem_pt _ h

def generic [IsDomain R] : X.Point := φ.pt (IsScalarTower.toAlgHom k R (FractionRing R))

theorem mem_generic [IsDomain R] (h : b ∈ X.deg g) : b ∈ φ.generic.ideal ↔ φ.eval b = 0 := by simp [generic, φ.mem_pt h]

theorem generic_le [IsDomain R] : φ.generic ≤ φ.pt α := le_of_forms fun s h => by simp [φ.mem_pt s.mem, (φ.mem_generic s.mem).1 h]

theorem generic_mem [IsDomain R] [Algebra.FiniteType k R] {T} (c : IsClosed T) (h : ∀ a : R →ₐ[k] k, φ.pt a ∈ T) : φ.generic ∈ T :=
  zeros_vanishing c ▸ le_of_forms fun s m => (φ.mem_generic s.mem).2 <| by_contra fun ne =>
    have ⟨a, _, ne⟩ := exists_point k ⊥ ne; ne ((φ.mem_pt s.mem).1 (mem_vanishing.1 m _ (h a)))

variable (α V) in
def Centre (x : X.Point) : Prop := x.IsCentre (V.valuation.comap (α.comp φ.eval).toRingHom)

variable (α) in
theorem exists_centre (int : ∀ c, algebraMap k Ω c ∈ V) : ∃ x, φ.Centre α V x :=
  Variety.exists_centre _ (by simpa [V.valuation_le_one_iff] using int) fun h => (φ.coords α).relevant fun _ m => by simpa [coords] using h m

theorem exists_valuation (l : φ.pt α ≤ x) : ∃ V, φ.Centre α V x :=
  Dim.exists_valuation X.deg (α.comp φ.eval).toRingHom x.ideal fun _ _ h z => l ((φ.mem_pt h).2 z)

namespace Centre
variable {φ} (c : φ.Centre α V x)
include c

theorem const (a) : algebraMap k Ω a ∈ V := by
  simpa [V.valuation_le_one_iff] using (c (SetLike.algebraMap_mem_graded X.deg a) X.one_mem x.ideal.one_notMem).1

theorem ne_zero (h : b ∈ X.deg g) (ne : b ∉ x.ideal) : α (φ.eval b) ≠ 0 := fun z => by simpa [z] using (c (zero_mem _) h ne).2 (zero_mem _)

variable (int : ∀ r, α r ∈ V)
include int

theorem mem_iff (h : b ∈ X.deg g) : b ∈ x.ideal ↔ V.valuation (α (φ.eval b)) < 1 := by
  obtain ⟨P, prime, e⟩ := exists_prime int
  let y : X.Point := .of (P.comap φ.eval) fun h => prime.ne_top (top_unique (φ.top ▸ Ideal.map_le_iff_le_comap.2 h))
  have mem {g b} (h : b ∈ X.deg g) : b ∈ y.ideal ↔ _ := (mem_core h).trans (e (φ.eval b))
  refine Point.IsCentre.unique c (z := y) (fun g a b p q ne => ?_) ▸ mem h
  have := not_lt.1 ((mem q).not.1 ne)
  exact ⟨((V.valuation_le_one_iff _).2 (int _)).trans this, fun m => ((mem p).1 m).trans_le this⟩

theorem le {a} (h : Special α V a) : x ≤ φ.pt a := le_of_forms fun s m => (φ.mem_pt s.mem).2 (h _ ((c.mem_iff int s.mem).1 m))

theorem mem [Algebra.FiniteType k R] {T} (closed : IsClosed T) (h : ∀ a, Special α V a → φ.pt a ∈ T) : x ∈ T :=
  zeros_vanishing closed ▸ le_of_forms fun s m => (c.mem_iff int s.mem).2 <| by_contra fun ne =>
    have ⟨a, p, ne⟩ := exists_special int _ ne; ne ((φ.mem_pt s.mem).1 (mem_vanishing.1 m _ (h a p)))

omit int in
theorem congr [IsDomain R] [Algebra.FiniteType k R] {ψ : Param X R} (h : ∀ a : R →ₐ[k] k, ψ.pt a = φ.pt a) : ψ.Centre α V x := by
  have cross {g a b} (p : a ∈ X.deg g) (q : b ∈ X.deg g) : φ.eval a * ψ.eval b = ψ.eval a * φ.eval b := sub_eq_zero.1 <| by_contra fun ne => by
    obtain ⟨a, -, ne⟩ := exists_point k ⊥ ne
    obtain ⟨χ, e⟩ : ∃ χ : AddChar X.G k, ∀ g, ∀ b ∈ X.deg g, a (ψ.eval b) = χ g * a (φ.eval b) := Coords.pt_eq_iff.1 (h a)
    exact ne (by simp only [map_sub, map_mul, e _ _ p, e _ _ q]; ring)
  obtain ⟨y, c'⟩ := ψ.exists_centre α c.const
  intro g a b p q ne
  obtain ⟨l, ⟨s, hs, ns⟩, t, ht, nt⟩ : ∃ l ∈ x.cone, g + l ∈ y.cone :=
    have ⟨_, amp⟩ := X.exists_ample; have ⟨_, p, q⟩ := (amp.generated.and (amp y g)).exists; ⟨_, p x, q⟩
  have pos : α (ψ.eval b) ≠ 0 := fun z => by simpa [z, c.ne_zero q ne, c.ne_zero hs ns, c'.ne_zero ht nt] using congr(α $(cross (X.mul_mem q hs) ht))
  have e : V.valuation (α (ψ.eval a)) / V.valuation (α (ψ.eval b)) = V.valuation (α (φ.eval a)) / V.valuation (α (φ.eval b)) := by
    rw [← map_div₀ V.valuation, ← map_div₀ V.valuation, (div_eq_div_iff pos (c.ne_zero q ne)).2 (by rw [← map_mul, ← cross p q, map_mul])]
  have u := V.valuation.pos_iff.2 pos
  have v := V.valuation.pos_iff.2 (c.ne_zero q ne)
  exact (c p q ne).imp (fun h => (div_le_one₀ u).1 (e ▸ (div_le_one₀ v).2 h)) fun h m => (div_lt_one₀ u).1 (e ▸ (div_lt_one₀ v).2 (h m))

end Centre

def map {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) : Param X S := ⟨f.comp φ.eval, by rw [← Ideal.map_mapₐ, φ.top, Ideal.map_top]⟩

structure IsCell (T : Set X.Point) : Prop where
  notMem (a : R →ₐ[k] k) : φ.pt a ∉ T
  injective {a a' : R →ₐ[k] k} : φ.pt a = φ.pt a' → a = a'
  proper {Ω : Type} [Field Ω] [Algebra k Ω] {α : R →ₐ[k] Ω} {V x} : φ.Centre α V x → x ∉ T → ∀ r, α r ∈ V

variable {φ} {T : Set X.Point} [Algebra.FiniteType k R] (h : φ.IsCell T)
include h

theorem IsCell.iff (closed : IsClosed T) (c : φ.Centre α V x) : x ∉ T ↔ ∀ r, α r ∈ V :=
  ⟨h.proper c, fun int m => have ⟨a, p, _⟩ := exists_special int 1 (by simp); h.notMem a (Point.mem_of_isClosed closed m (c.le int p))⟩

theorem IsCell.exists_pt [IsDomain R] (l : φ.generic ≤ x) (max : IsMax x) (ne : x ∉ T) : ∃ a : R →ₐ[k] k, x = φ.pt a :=
  have ⟨_, c⟩ := φ.exists_valuation l; (exists_special (h.proper c ne) 1 (by simp)).imp fun _ p => max.eq_of_le (c.le (h.proper c ne) p.1)

end Param
end ArthurParameters.Carrier.Extend
