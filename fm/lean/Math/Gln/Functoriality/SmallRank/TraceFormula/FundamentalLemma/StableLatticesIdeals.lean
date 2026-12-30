import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
section
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.StableLatticeUnit

section Gen
variable {O E B : Type} [CommRing O] [CommRing E] [CommRing B] [Module O B]
  (Φ : E →+* B) (u : Bˣ)

def aI : Ideal E where
  carrier := {s | ∃ t, Φ s = u * Φ t}
  add_mem' := by
    rintro x y ⟨t, ht⟩ ⟨t', ht'⟩
    exact ⟨t + t', by simp [map_add, ht, ht', mul_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨t, ht⟩
    exact ⟨c * t, by simp [smul_eq_mul, ht]; ring⟩

theorem mem_unitPreimageIdeal (s : E) : s ∈ aI Φ u ↔ ∃ t, Φ s = u * Φ t := Iff.rfl

variable (hO : ∀ r : O, ∃ e : E, ∀ y : B, r • y = Φ e * y)

def ofI (I : Ideal E) : Submodule O B where
  carrier := {y | ∃ s ∈ I, y = ((u⁻¹ : Bˣ) : B) * Φ s}
  add_mem' := by
    rintro x y ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s + t, I.add_mem hs ht, by simp [mul_add]⟩
  zero_mem' := ⟨0, I.zero_mem, by simp⟩
  smul_mem' := by
    rintro r x ⟨s, hs, rfl⟩
    obtain ⟨e, he⟩ := hO r
    exact ⟨e * s, I.mul_mem_left e hs, by rw [he, map_mul]; ring⟩

theorem mem_latticeOfIdeal (I : Ideal E) (y : B) : y ∈ ofI Φ u hO I ↔ ∃ s ∈ I, y = ((u⁻¹ : Bˣ) : B) * Φ s := Iff.rfl

def IsSandwichedStableLattice (L : Submodule O B) : Prop :=
  (∀ e, ∀ y ∈ L, Φ e * y ∈ L) ∧ (∀ e, Φ e ∈ L) ∧ (∀ y ∈ L, ∃ t, (u : B) * y = Φ t)

theorem sub_mem_unitPreimageIdeal {s t : E} (h : Φ s = Φ t) : s - t ∈ aI Φ u := ⟨0, by simp [h]⟩

theorem mem_of_mem_latticeOfIdeal {I : Ideal E} (hI : aI Φ u ≤ I) {v : E} (h : ((u⁻¹ : Bˣ) : B) * Φ v ∈ ofI Φ u hO I) :
    v ∈ I := by
  obtain ⟨s, hs, he⟩ := h
  have : Φ v = Φ s := by
    have := congrArg (fun z => (u : B) * z) he
    simpa [← mul_assoc] using this
  have h2 := hI (sub_mem_unitPreimageIdeal Φ u this)
  simpa using I.add_mem h2 hs

variable {β : E} (hβ : Φ β = u)
include hβ

theorem bij : Set.BijOn (ofI Φ u hO) {I | aI Φ u ≤ I} {L | IsSandwichedStableLattice Φ u L} := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI
    refine ⟨?_, ?_, ?_⟩
    · rintro e y ⟨s, hs, rfl⟩
      exact ⟨e * s, I.mul_mem_left e hs, by rw [map_mul]; ring⟩
    · intro e
      refine ⟨β * e, hI ⟨e, by rw [map_mul, hβ]⟩, ?_⟩
      rw [map_mul, hβ, ← mul_assoc]; simp
    · rintro y ⟨s, hs, rfl⟩
      exact ⟨s, by rw [← mul_assoc]; simp⟩
  · intro I hI J hJ hIJ
    apply le_antisymm
    · intro s hs
      have : ((u⁻¹ : Bˣ) : B) * Φ s ∈ ofI Φ u hO J := hIJ ▸ ⟨s, hs, rfl⟩
      exact mem_of_mem_latticeOfIdeal Φ u hO hJ this
    · intro s hs
      have : ((u⁻¹ : Bˣ) : B) * Φ s ∈ ofI Φ u hO I := hIJ ▸ ⟨s, hs, rfl⟩
      exact mem_of_mem_latticeOfIdeal Φ u hO hI this
  · rintro L ⟨h1, h2, h3⟩
    let I : Ideal E :=
      { carrier := {s | ((u⁻¹ : Bˣ) : B) * Φ s ∈ L}
        add_mem' := by
          intro x y hx hy
          simpa [mul_add] using L.add_mem hx hy
        zero_mem' := by simp
        smul_mem' := by
          intro c x hx
          have := h1 c _ hx
          simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul]
          convert this using 1; ring }
    refine ⟨I, ?_, ?_⟩
    · rintro s ⟨t, ht⟩
      show ((u⁻¹ : Bˣ) : B) * Φ s ∈ L
      rw [ht, ← mul_assoc]; simpa using h2 t
    · ext y
      constructor
      · rintro ⟨s, hs, rfl⟩; exact hs
      · intro hy
        obtain ⟨t, ht⟩ := h3 y hy
        refine ⟨t, ?_, ?_⟩
        · show ((u⁻¹ : Bˣ) : B) * Φ t ∈ L
          rw [← ht, ← mul_assoc]; simpa using hy
        · rw [← ht, ← mul_assoc]; simp

end Gen

section Card
theorem card_quot {G H : Type} [AddCommGroup G] [AddCommGroup H] (G0 : AddSubgroup G) (H0 : AddSubgroup H)
    (f : G →+ H) (hf : Function.Surjective f) (h : ∀ x, f x ∈ H0 ↔ x ∈ G0) :
    Nat.card (G ⧸ G0) = Nat.card (H ⧸ H0) := by
  have hle : G0 ≤ H0.comap f := fun x hx => (h x).2 hx
  refine Nat.card_congr (Equiv.ofBijective (QuotientAddGroup.map G0 H0 f hle) ⟨?_, ?_⟩)
  · intro x y hxy
    induction x using QuotientAddGroup.induction_on
    induction y using QuotientAddGroup.induction_on
    simp only [QuotientAddGroup.map_mk] at hxy
    rw [QuotientAddGroup.eq] at hxy ⊢
    rw [← map_neg, ← map_add] at hxy; exact (h _).1 hxy
  · intro z
    induction z using QuotientAddGroup.induction_on with
    | H z => obtain ⟨x, rfl⟩ := hf z; exact ⟨x, rfl⟩

variable {O E B : Type} [CommRing O] [CommRing E] [CommRing B] [Module O B]
  (Φ : E →+* B) (u : Bˣ) (hO : ∀ r : O, ∃ e : E, ∀ y : B, r • y = Φ e * y)

theorem card_latticeOfIdeal_quotient (RR : Submodule O B) (hR : ∀ y, y ∈ RR ↔ ∃ e, Φ e = y) (I : Ideal E) :
    Nat.card (ofI Φ u hO I ⧸ RR.comap (ofI Φ u hO I).subtype) =
      Nat.card (I ⧸ Submodule.comap (Submodule.subtype I) (aI Φ u)) := by
  let f : I →+ ofI Φ u hO I :=
    { toFun := fun s => ⟨((u⁻¹ : Bˣ) : B) * Φ (s : E), (s : E), s.2, rfl⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := by intro x y; exact Subtype.ext (by simp [mul_add]) }
  symm
  refine card_quot (Submodule.comap (Submodule.subtype I) (aI Φ u)).toAddSubgroup (RR.comap (ofI Φ u hO I).subtype).toAddSubgroup
    f ?_ ?_
  · rintro ⟨y, s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩
  · intro x
    show ((u⁻¹ : Bˣ) : B) * Φ x ∈ RR ↔ (x : E) ∈ aI Φ u
    rw [hR, mem_unitPreimageIdeal]
    constructor
    · rintro ⟨e, he⟩; exact ⟨e, by rw [he, ← mul_assoc]; simp⟩
    · rintro ⟨e, he⟩; exact ⟨e, by rw [he, ← mul_assoc]; simp⟩
def wt {E : Type} [CommRing E] (q : ℕ) (𝔞 I : Ideal E) : ℤ :=
  (-1 : ℤ) ^ Nat.log q (Nat.card (I ⧸ Submodule.comap (Submodule.subtype I) 𝔞))
end Card

section Dual
variable {O E B : Type} [CommRing O] [CommRing E] [CommRing B] [Module O B] [StarRing E] [StarRing B]
  (Φ : E →+* B) (u : Bˣ) (hO : ∀ r : O, ∃ e : E, ∀ y : B, r • y = Φ e * y)

def DL (L : Submodule O B) : Prop := ∀ y, y ∈ L ↔ ∀ x ∈ L, ∃ t, (u : B) * star x * y = Φ t
def IsSelfDualIdeal (I : Ideal E) : Prop := ∀ v, v ∈ I ↔ ∀ w ∈ I, star w * v ∈ aI Φ u

variable (hs : ∀ e, star (Φ e) = Φ (star e)) (hsu : star (u : B) = u)
include hs hsu

theorem star_inv : star ((u⁻¹ : Bˣ) : B) = ((u⁻¹ : Bˣ) : B) := by
  have h : star ((u⁻¹ : Bˣ) : B) * (u : B) = 1 := by
    rw [← hsu, ← star_mul]; simp
  calc star ((u⁻¹ : Bˣ) : B) = star ((u⁻¹ : Bˣ) : B) * (u : B) * ((u⁻¹ : Bˣ) : B) := by
        rw [mul_assoc]; simp
    _ = _ := by rw [h, one_mul]

theorem keyD (I : Ideal E) (v : E) :
    (∀ x ∈ ofI Φ u hO I, ∃ t, (u : B) * star x * (((u⁻¹ : Bˣ) : B) * Φ v) = Φ t) ↔
      ∀ w ∈ I, star w * v ∈ aI Φ u := by
  have e1 : ∀ w t, ((u : B) * star (((u⁻¹ : Bˣ) : B) * Φ w) * (((u⁻¹ : Bˣ) : B) * Φ v) = Φ t ↔
      Φ (star w * v) = u * Φ t) := by
    intro w t
    rw [star_mul, star_inv Φ u hs hsu, hs, map_mul]
    have : (u : B) * (Φ (star w) * ((u⁻¹ : Bˣ) : B)) * (((u⁻¹ : Bˣ) : B) * Φ v) =
        ((u⁻¹ : Bˣ) : B) * (Φ (star w) * Φ v) := by
      calc _ = ((u : B) * ((u⁻¹ : Bˣ) : B)) * ((u⁻¹ : Bˣ) : B) * (Φ (star w) * Φ v) := by ring
        _ = _ := by simp
    rw [this]
    constructor
    · intro h; rw [← h, ← mul_assoc]; simp
    · intro h; rw [h, ← mul_assoc]; simp
  constructor
  · intro h w hw
    obtain ⟨t, ht⟩ := h _ ⟨w, hw, rfl⟩
    exact ⟨t, (e1 w t).1 ht⟩
  · rintro h x ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := h w hw
    exact ⟨t, (e1 w t).2 ht⟩

variable {β : E} (hβ : Φ β = u)
include hβ

theorem dual_iff (I : Ideal E) (hI : aI Φ u ≤ I) : DL Φ u (ofI Φ u hO I) ↔ IsSelfDualIdeal Φ u I := by
  have one_mem : (1 : B) ∈ ofI Φ u hO I := ⟨β, hI ⟨1, by simp [hβ]⟩, by simp [hβ]⟩
  have hb : ∀ y, (∀ x ∈ ofI Φ u hO I, ∃ t, (u : B) * star x * y = Φ t) →
      ∃ v, y = ((u⁻¹ : Bˣ) : B) * Φ v := by
    intro y hy
    obtain ⟨t, ht⟩ := hy 1 one_mem
    exact ⟨t, by rw [← ht]; simp [← mul_assoc]⟩
  constructor
  · intro h v
    rw [← keyD Φ u hO hs hsu, ← h]
    exact ⟨fun hv => ⟨v, hv, rfl⟩, mem_of_mem_latticeOfIdeal Φ u hO hI⟩
  · intro h y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (keyD Φ u hO hs hsu I v).2 ((h v).1 hv)
    · intro hy
      obtain ⟨v, rfl⟩ := hb y hy
      exact ⟨v, (h v).2 ((keyD Φ u hO hs hsu I v).1 hy), rfl⟩
end Dual
end UnitaryTraceFormula.StableLatticeUnit
end
end
section
open Polynomial UnitaryTraceFormula.Fl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.StableLatticeUnit

variable {F : Type} [NormedField F]

theorem mem_integerRing_iff_of_ultrametric [IsUltrametricDist F] (x : F) : x ∈ oF F ↔ ‖x‖ ≤ 1 := by
  let T : Subring F :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {x y} hx hy => by
        show ‖x * y‖ ≤ 1
        rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simpa using hx }
  have : oF F = T := Subring.closure_eq T
  rw [this]; rfl

abbrev PS (F : Type) [NormedField F] := Polynomial (oF F)

variable {A : Type} [CommRing A] [Algebra F A]

def φX (F : Type) [NormedField F] [Algebra F A] (X : A) : PS F →+* A := (aeval X).toRingHom

theorem φX_C (X : A) (r : oF F) : φX F X (C r) = algebraMap F A r := by simp [φX]; rfl

theorem φX_X (X : A) : φX F X Polynomial.X = X := by simp [φX]

theorem hOX (X : A) : ∀ r : oF F, ∃ e : PS F, ∀ y : A, r • y = φX F X e * y :=
  fun r => ⟨C r, fun y => by rw [φX_C, Algebra.smul_def]; rfl⟩

theorem mem_monogenicOrder_iff (X : A) (y : A) : y ∈ MonogenicOrder (F := F) X ↔ ∃ s, φX F X s = y := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨Polynomial.X ^ i, by simp [φX]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy => obtain ⟨s, rfl⟩ := hx; obtain ⟨t, rfl⟩ := hy; exact ⟨s + t, by simp⟩
    | smul r x _ hx =>
      obtain ⟨s, rfl⟩ := hx; obtain ⟨e, he⟩ := hOX (F := F) X r
      exact ⟨e * s, by rw [he, map_mul]⟩
  · rintro ⟨s, rfl⟩
    show aeval X s ∈ _
    rw [aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem stab {X : A} {Λ : Submodule (oF F) A} (hX : ∀ y ∈ Λ, X * y ∈ Λ) :
    ∀ e, ∀ y ∈ Λ, φX F X e * y ∈ Λ := by
  intro e
  induction e using Polynomial.induction_on with
  | C r => intro y hy; obtain ⟨e, he⟩ := hOX (F := F) X r; rw [φX_C]
           have := Λ.smul_mem r hy; rwa [Algebra.smul_def] at this
  | add p q hp hq => intro y hy; rw [map_add, add_mul]; exact Λ.add_mem (hp y hy) (hq y hy)
  | monomial n r ih =>
    intro y hy
    have := hX _ (ih y hy)
    convert this using 1
    simp only [map_mul, map_pow, φX_X, pow_succ]; ring

variable {lam : A →ₗ[F] F} {X : A}

theorem int_of_R (hl : IsSelfDualOrder lam X) {y : A} (hy : y ∈ MonogenicOrder (F := F) X) : ‖lam y‖ ≤ 1 := by
  have := (hl y).2 hy 1 ((mem_monogenicOrder_iff X 1).2 ⟨1, map_one _⟩)
  simpa using this

theorem linearLatticeSet_eq (hl : IsSelfDualOrder lam X) (c : Aˣ) :
    {Λ : Submodule (oF F) A | MonogenicOrder X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam ((c : A) * y)‖ ≤ 1} =
      {L | IsSandwichedStableLattice (φX F X) c L} := by
  ext Λ
  constructor
  · rintro ⟨hR, hX, hl'⟩
    refine ⟨stab hX, fun e => hR ((mem_monogenicOrder_iff X _).2 ⟨e, rfl⟩), fun y hy => ?_⟩
    obtain ⟨t, ht⟩ := (mem_monogenicOrder_iff X _).1 ((hl _).1 fun x hx => by
      obtain ⟨e, rfl⟩ := (mem_monogenicOrder_iff X x).1 hx
      have := hl' _ (stab hX e y hy)
      rwa [show φX F X e * ((c : A) * y) = (c : A) * (φX F X e * y) by ring])
    exact ⟨t, ht.symm⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨e, rfl⟩ := (mem_monogenicOrder_iff X y).1 hy; exact h2 e
    · have := h1 Polynomial.X y hy; rwa [φX_X] at this
    · obtain ⟨t, ht⟩ := h3 y hy; rw [ht]; exact int_of_R hl ((mem_monogenicOrder_iff X _).2 ⟨t, rfl⟩)

def GeneralLinearIdealCount (q : ℕ) (𝔞 : Ideal (PS F)) : ℤ :=
  ∑ᶠ (I : Ideal (PS F)) (_ : I ∈ {I : Ideal (PS F) | 𝔞 ≤ I}), wt q 𝔞 I

theorem linearLatticeCount_eq_generalLinearIdealCount (q : ℕ) (hl : IsSelfDualOrder lam X) (c : Aˣ) {β : PS F} (hβ : φX F X β = c) :
    LinearLatticeCount q lam X c = GeneralLinearIdealCount q (aI (φX F X) c) := by
  unfold LinearLatticeCount GeneralLinearIdealCount
  rw [linearLatticeSet_eq hl c]
  symm
  apply finsum_mem_eq_of_bijOn (ofI (φX F X) c (hOX X)) (bij _ _ _ hβ)
  intro I hI
  unfold len wt
  rw [card_latticeOfIdeal_quotient (φX F X) c (hOX X) (MonogenicOrder X) (mem_monogenicOrder_iff X)]

theorem linearCount_zero (q : ℕ) (hl : IsSelfDualOrder lam X) (c : Aˣ) (hc : (c : A) ∉ MonogenicOrder (F := F) X) : LinearLatticeCount q lam X c = 0 := by
  unfold LinearLatticeCount
  convert finsum_mem_empty
  ext Λ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hR, hX, hl'⟩
  apply hc
  refine (hl _).1 fun x hx => ?_
  rw [mul_comm]; exact hl' x (hR hx)

end UnitaryTraceFormula.StableLatticeUnit
end
end
section
open Polynomial UnitaryTraceFormula.Fl QuadraticAlgebra
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.StableLatticeUnit

variable {F : Type} [NormedField F] {a b : F} (ha : a ∈ oF F) (hb : b ∈ oF F)

abbrev QuadraticIntegerAlgebra := QuadraticAlgebra (PS F) (C ⟨a, ha⟩) (C ⟨b, hb⟩)

def idK (𝔞 : Ideal (PS F)) : Ideal (QuadraticIntegerAlgebra ha hb) where
  carrier := {e | e.re ∈ 𝔞 ∧ e.im ∈ 𝔞}
  add_mem' := fun hx hy => ⟨𝔞.add_mem hx.1 hy.1, 𝔞.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨𝔞.zero_mem, 𝔞.zero_mem⟩
  smul_mem' := fun c x hx => by
    refine ⟨?_, ?_⟩
    · show c.re * x.re + C ⟨a, ha⟩ * c.im * x.im ∈ 𝔞
      exact 𝔞.add_mem (𝔞.mul_mem_left _ hx.1) (𝔞.mul_mem_left _ hx.2)
    · show c.re * x.im + c.im * x.re + C ⟨b, hb⟩ * c.im * x.im ∈ 𝔞
      exact 𝔞.add_mem (𝔞.add_mem (𝔞.mul_mem_left _ hx.2) (𝔞.mul_mem_left _ hx.1)) (𝔞.mul_mem_left _ hx.2)

def UnitaryIdealCount {E : Type} [CommRing E] [StarRing E] (𝔟 : Ideal E) : ℕ :=
  Nat.card {I : Ideal E // 𝔟 ≤ I ∧ ∀ v, v ∈ I ↔ ∀ w ∈ I, star w * v ∈ 𝔟}

variable {A : Type} [CommRing A] [Algebra F A] (X : A)

def ΦK : QuadraticIntegerAlgebra ha hb →+* QuadraticBaseChange₂ a b A where
  toFun z := ⟨φX F X z.re, φX F X z.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' := by intro z w; ext <;> simp
  map_mul' := by intro z w; ext <;> simp [φX_C]

theorem ΦK_re (z : QuadraticIntegerAlgebra ha hb) : (ΦK ha hb X z).re = φX F X z.re := rfl
theorem ΦK_im (z : QuadraticIntegerAlgebra ha hb) : (ΦK ha hb X z).im = φX F X z.im := rfl

omit ha hb in
theorem smul_eq_quadratic_algebraMap_mul (r : oF F) (y : QuadraticBaseChange₂ a b A) : r • y = (⟨algebraMap F A r, 0⟩ : QuadraticBaseChange₂ a b A) * y := by
  ext
  · show r • y.re = algebraMap F A r * y.re + algebraMap F A a * 0 * y.im
    rw [Algebra.smul_def]; simp only [mul_zero, zero_mul, add_zero]; rfl
  · show r • y.im = algebraMap F A r * y.im + 0 * y.re + algebraMap F A b * 0 * y.im
    rw [Algebra.smul_def]; simp only [mul_zero, zero_mul, add_zero]; rfl

theorem hOK : ∀ r : oF F, ∃ e : QuadraticIntegerAlgebra ha hb, ∀ y : QuadraticBaseChange₂ a b A, r • y = ΦK ha hb X e * y := by
  intro r
  refine ⟨⟨C r, 0⟩, fun y => ?_⟩
  rw [smul_eq_quadratic_algebraMap_mul]; congr 1; ext <;> simp [ΦK_re, ΦK_im, φX_C]

theorem hsK : ∀ e, star (ΦK ha hb X e) = ΦK ha hb X (star e) := by
  intro e; ext <;> simp [ΦK_re, ΦK_im, φX_C]

def uK (a b : F) (c : Aˣ) : (QuadraticBaseChange₂ a b A)ˣ := Units.map (algebraMap A (QuadraticBaseChange₂ a b A)).toMonoidHom c

theorem coe_uK_eq_mk (c : Aˣ) : ((uK a b c : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = ⟨c, 0⟩ := rfl

theorem star_unit_eq_self (c : Aˣ) : star ((uK a b c : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = uK a b c := by
  rw [coe_uK_eq_mk]; ext <;> simp

theorem hβK (c : Aˣ) {β : PS F} (hβ : φX F X β = c) : ΦK ha hb X ⟨β, 0⟩ = uK a b c := by
  rw [coe_uK_eq_mk]; ext <;> simp [ΦK_re, ΦK_im, hβ]

theorem aIK (c : Aˣ) : aI (ΦK ha hb X) (uK a b c) = idK ha hb (aI (φX F X) c) := by
  ext e
  constructor
  · rintro ⟨t, ht⟩
    have h1 := congrArg QuadraticAlgebra.re ht
    have h2 := congrArg QuadraticAlgebra.im ht
    simp [ΦK_re, ΦK_im, coe_uK_eq_mk] at h1 h2
    exact ⟨⟨t.re, h1⟩, ⟨t.im, h2⟩⟩
  · rintro ⟨⟨t1, h1⟩, ⟨t2, h2⟩⟩
    exact ⟨⟨t1, t2⟩, by rw [coe_uK_eq_mk]; ext <;> simp [ΦK_re, ΦK_im, h1, h2]⟩

variable {ha hb X}

theorem mul_mem_of_stable_generators {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (h : ∀ y ∈ L, (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L ∧ (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L) :
    ∀ e, ∀ y ∈ L, ΦK ha hb X e * y ∈ L := by
  have h0 : ∀ s, ∀ y ∈ L, (⟨φX F X s, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L := by
    intro s
    induction s using Polynomial.induction_on with
    | C r =>
      intro y hy
      convert L.smul_mem r hy using 1
      rw [smul_eq_quadratic_algebraMap_mul, φX_C]
    | add p q hp hq =>
      intro y hy
      convert L.add_mem (hp y hy) (hq y hy) using 1
      ext <;> simp <;> ring
    | monomial n r ih =>
      intro y hy
      convert (h _ (ih y hy)).1 using 1
      ext <;> simp [pow_succ, φX_X] <;> ring
  intro e y hy
  convert L.add_mem (h0 e.re y hy) (h _ (h0 e.im y hy)).2 using 1
  ext <;> simp [ΦK_re, ΦK_im] <;> ring


variable {lam : A →ₗ[F] F}

theorem isIntegralQuadraticElement_baseChangeFunctional (hl : IsSelfDualOrder lam X) (t : QuadraticIntegerAlgebra ha hb) : IsIntegralQuadraticElement (baseChangeFunctional lam (ΦK ha hb X t)) := by
  unfold IsIntegralQuadraticElement baseChangeFunctional
  exact ⟨int_of_R hl ((mem_monogenicOrder_iff X _).2 ⟨t.re, rfl⟩), int_of_R hl ((mem_monogenicOrder_iff X _).2 ⟨t.im, rfl⟩)⟩

theorem mem_quadraticIntegerImage_of_selfDual (hl : IsSelfDualOrder lam X) (z : QuadraticBaseChange₂ a b A)
    (h : ∀ s, IsIntegralQuadraticElement (baseChangeFunctional lam ((⟨φX F X s, 0⟩ : QuadraticBaseChange₂ a b A) * z))) : ∃ t : QuadraticIntegerAlgebra ha hb, z = ΦK ha hb X t := by
  have h' : ∀ s, ‖lam (φX F X s * z.re)‖ ≤ 1 ∧ ‖lam (φX F X s * z.im)‖ ≤ 1 := by
    intro s; have := h s; unfold IsIntegralQuadraticElement baseChangeFunctional at this; simpa using this
  have h1 : z.re ∈ MonogenicOrder (F := F) X := (hl _).1 fun x hx => by
    obtain ⟨s, rfl⟩ := (mem_monogenicOrder_iff X x).1 hx; exact (h' s).1
  have h2 : z.im ∈ MonogenicOrder (F := F) X := (hl _).1 fun x hx => by
    obtain ⟨s, rfl⟩ := (mem_monogenicOrder_iff X x).1 hx; exact (h' s).2
  obtain ⟨t1, ht1⟩ := (mem_monogenicOrder_iff X _).1 h1
  obtain ⟨t2, ht2⟩ := (mem_monogenicOrder_iff X _).1 h2
  exact ⟨⟨t1, t2⟩, by ext <;> simp [ΦK_re, ΦK_im, ht1, ht2]⟩

theorem dual_condition_iff (hl : IsSelfDualOrder lam X) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hst : ∀ e, ∀ y ∈ L, ΦK ha hb X e * y ∈ L) (c : Aˣ) (y : QuadraticBaseChange₂ a b A) :
    (∀ x ∈ L, IsIntegralQuadraticElement (baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y))) ↔
      ∀ x ∈ L, ∃ t, ((uK a b c : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * star x * y = ΦK ha hb X t := by
  rw [coe_uK_eq_mk]
  constructor
  · intro h x hx
    apply mem_quadraticIntegerImage_of_selfDual hl
    intro s
    have := h _ (hst (star (⟨s, 0⟩ : QuadraticIntegerAlgebra ha hb)) x hx)
    have e0 : ΦK ha hb X ⟨s, 0⟩ = ⟨φX F X s, 0⟩ := by ext <;> simp [ΦK_re, ΦK_im]
    have e : (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star (ΦK ha hb X (star ⟨s, 0⟩) * x) * y =
        (⟨φX F X s, 0⟩ : QuadraticBaseChange₂ a b A) * ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y) := by
      rw [star_mul, hsK, star_star, e0]; ring
    rwa [e] at this
  · intro h x hx
    obtain ⟨t, ht⟩ := h x hx
    rw [ht]; exact isIntegralQuadraticElement_baseChangeFunctional hl t

def P1 (lam : A →ₗ[F] F) (X : A) (c : Aˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : Prop :=
  (∀ y ∈ L, (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L ∧ (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L) ∧ 1 ∈ L ∧
    ∀ y, y ∈ L ↔ ∀ x ∈ L, IsIntegralQuadraticElement (baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y))

theorem p1_iff (hl : IsSelfDualOrder lam X) (c : Aˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) :
    P1 lam X c L ↔ IsSandwichedStableLattice (ΦK ha hb X) (uK a b c) L ∧ DL (ΦK ha hb X) (uK a b c) L := by
  constructor
  · rintro ⟨hS, h1, hD⟩
    have hst := mul_mem_of_stable_generators (ha := ha) (hb := hb) hS
    have hdc := fun y => dual_condition_iff hl hst c y
    refine ⟨⟨hst, fun e => by simpa using hst e 1 h1, fun y hy => ?_⟩, fun y => (hD y).trans (hdc y)⟩
    obtain ⟨t, ht⟩ := (hdc y).1 ((hD y).1 hy) 1 h1
    exact ⟨t, by simpa using ht⟩
  · rintro ⟨⟨hst, h2, h3⟩, hD⟩
    have eX : (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) = ΦK ha hb X ⟨Polynomial.X, 0⟩ := by
      ext <;> simp [ΦK_re, ΦK_im, φX_X]
    have eω : (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) = ΦK ha hb X ⟨0, 1⟩ := by ext <;> simp [ΦK_re, ΦK_im]
    refine ⟨fun y hy => ⟨by rw [eX]; exact hst _ y hy, by rw [eω]; exact hst _ y hy⟩,
      by simpa using h2 1, fun y => (hD y).trans (dual_condition_iff hl hst c y).symm⟩

theorem unitaryLatticeCount_eq_idealCount (hl : IsSelfDualOrder lam X) (c : Aˣ) {β : PS F} (hβ : φX F X β = c) :
    UnitaryLatticeCount (a := a) (b := b) lam X c = UnitaryIdealCount (idK ha hb (aI (φX F X) c)) := by
  rw [← aIK ha hb X c]
  have e1 : {L // P1 lam X c L} ≃ {L // IsSandwichedStableLattice (ΦK ha hb X) (uK a b c) L ∧ DL (ΦK ha hb X) (uK a b c) L} :=
    Equiv.subtypeEquivRight (p1_iff hl c)
  have hB := bij (O := oF F) (ΦK ha hb X) (uK a b c) (hOK ha hb X) (hβK ha hb X c hβ)
  have hd := fun I hI => dual_iff (O := oF F) (ΦK ha hb X) (uK a b c) (hOK ha hb X) (hsK ha hb X) (star_unit_eq_self c)
    (hβK ha hb X c hβ) I hI
  have hb2 : Set.BijOn (ofI (O := oF F) (ΦK ha hb X) (uK a b c) (hOK ha hb X))
      {I | aI (ΦK ha hb X) (uK a b c) ≤ I ∧ IsSelfDualIdeal (ΦK ha hb X) (uK a b c) I}
      {L | IsSandwichedStableLattice (ΦK ha hb X) (uK a b c) L ∧ DL (ΦK ha hb X) (uK a b c) L} := by
    refine ⟨fun I hI => ⟨hB.mapsTo hI.1, (hd I hI.1).2 hI.2⟩, fun I hI J hJ h => hB.injOn hI.1 hJ.1 h, ?_⟩
    rintro L ⟨hT, hD⟩
    obtain ⟨I, hI, rfl⟩ := hB.surjOn hT
    exact ⟨I, ⟨hI, (hd I hI).1 hD⟩, rfl⟩
  unfold UnitaryLatticeCount UnitaryIdealCount
  exact (Nat.card_congr e1).trans (Nat.card_congr (hb2.equiv _).symm)

include ha hb in
theorem unitaryLatticeCount_eq_zero_of_not_mem (hl : IsSelfDualOrder lam X) (c : Aˣ) (hc : (c : A) ∉ MonogenicOrder (F := F) X) :
    UnitaryLatticeCount (a := a) (b := b) lam X c = 0 := by
  unfold UnitaryLatticeCount
  rw [Nat.card_eq_zero]; left; constructor
  rintro ⟨L, hL⟩
  obtain ⟨⟨hst, h2, h3⟩, -⟩ := (p1_iff (ha := ha) (hb := hb) hl c L).1 hL
  obtain ⟨t, ht⟩ := h3 1 (by simpa using h2 1)
  apply hc
  have := congrArg QuadraticAlgebra.re ht
  simp [coe_uK_eq_mk, ΦK_re] at this
  exact (mem_monogenicOrder_iff X _).2 ⟨t.re, this.symm⟩

end UnitaryTraceFormula.StableLatticeUnit
end
end
section
open Polynomial UnitaryTraceFormula.Fl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.StableLatticeUnit

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem fracRing : IsFractionRing (oF F) F := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by simpa using Subtype.ext h⟩⟩
  · have : (y : oF F) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    exact IsUnit.mk0 _ (fun h => this (Subtype.ext h))
  · by_cases hz : ‖z‖ ≤ 1
    · exact ⟨(⟨z, (mem_integerRing_iff_of_ultrametric z).2 hz⟩, 1), by simp; rfl⟩
    · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      have hi : z⁻¹ ∈ oF F := (mem_integerRing_iff_of_ultrametric _).2 (by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hz)))
      have hne : (⟨z⁻¹, hi⟩ : oF F) ≠ 0 := fun h => inv_ne_zero hz0 (congrArg Subtype.val h)
      refine ⟨(1, ⟨⟨z⁻¹, hi⟩, mem_nonZeroDivisors_of_ne_zero hne⟩), ?_⟩
      show z * z⁻¹ = 1
      exact mul_inv_cancel₀ hz0

theorem intClosed : IsIntegrallyClosed (oF F) := by
  have := fracRing (F := F)
  rw [isIntegrallyClosed_iff F]
  intro x hx
  refine ⟨⟨x, (mem_integerRing_iff_of_ultrametric x).2 ?_⟩, rfl⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨p, hp, hpx⟩ := hx
  set n := p.natDegree
  have hn : n ≠ 0 := by
    intro h0
    have h1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp h0
    simp [h1] at hpx
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hp, map_one, one_mul] at hpx
  have key : x ^ n = -∑ i ∈ Finset.range n, algebraMap (oF F) F (p.coeff i) * x ^ i := by
    linear_combination hpx
  have hb : ‖∑ i ∈ Finset.range n, algebraMap (oF F) F (p.coeff i) * x ^ i‖ ≤ ‖x‖ ^ (n - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty (by simp; omega)
    intro i hi
    rw [norm_mul, norm_pow]
    have h1 : ‖algebraMap (oF F) F (p.coeff i)‖ ≤ 1 := (mem_integerRing_iff_of_ultrametric _).1 (p.coeff i).2
    have h2 : ‖x‖ ^ i ≤ ‖x‖ ^ (n - 1) :=
      pow_le_pow_right₀ hlt.le (by simp at hi; omega)
    calc _ ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact h2
  have h3 : ‖x‖ ^ n ≤ ‖x‖ ^ (n - 1) := by rw [← norm_pow, key, norm_neg]; exact hb
  have h4 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ hlt (by omega)
  linarith

theorem dvd_map_iff {P s : PS F} (hPm : P.Monic) :
    P.map (algebraMap (oF F) F) ∣ s.map (algebraMap (oF F) F) ↔ P ∣ s := by
  have hinj : Function.Injective (algebraMap (oF F) F) := Subtype.val_injective
  constructor
  · intro hd
    rw [← modByMonic_eq_zero_iff_dvd hPm]
    apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_zero, map_modByMonic _ hPm]
    exact (modByMonic_eq_zero_iff_dvd (hPm.map _)).2 hd
  · exact fun hd => Polynomial.map_dvd _ hd

variable {A : Type} [CommRing A] [Algebra F A]

theorem φX_map (X : A) (s : PS F) : φX F X s = aeval X (s.map (algebraMap (oF F) F)) := by
  simp [φX, aeval_map_algebraMap]

theorem exists_P {X : A} (hfd : FiniteDimensional F A) (had : Algebra.adjoin F {X} = ⊤)
    (hint : IsIntegral (oF F) X) :
    ∃ P : PS F, P.Monic ∧ P.natDegree = Module.finrank F A ∧ ∀ s, φX F X s = 0 ↔ P ∣ s := by
  have := fracRing (F := F)
  have := intClosed (F := F)
  have hXF : IsIntegral F X := IsIntegral.of_finite F X
  have hfm : (minpoly F X).Monic := minpoly.monic hXF
  obtain ⟨Q, hQm, hQ⟩ := hint
  have hdvd : minpoly F X ∣ Q.map (algebraMap (oF F) F) :=
    minpoly.dvd F X (by rw [aeval_map_algebraMap, aeval_def]; exact hQ)
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hQm hdvd
  rw [hfm.leadingCoeff, C_1, mul_one] at hP
  have hinj : Function.Injective (algebraMap (oF F) F) := Subtype.val_injective
  have hPm : P.Monic := monic_of_injective hinj (hP ▸ hfm)
  refine ⟨P, hPm, ?_, ?_⟩
  · have h1 : P.natDegree = (minpoly F X).natDegree := by rw [← hP, natDegree_map_eq_of_injective hinj]
    rw [h1]
    let h : IsAdjoinRootMonic A (minpoly F X) :=
      { map := aeval X
        map_surjective := fun y => by
          have : y ∈ Algebra.adjoin F {X} := had ▸ Algebra.mem_top
          rw [Algebra.adjoin_singleton_eq_range_aeval] at this
          exact this
        ker_map := minpoly.ker_aeval_eq_span_minpoly F X
        monic := hfm }
    exact h.finrank.symm
  · intro s
    rw [φX_map, ← minpoly.dvd_iff, ← hP]
    exact dvd_map_iff hPm

end UnitaryTraceFormula.StableLatticeUnit
end
end
section
open Polynomial UnitaryTraceFormula.Fl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.StableLatticeUnit

variable {F : Type} [NormedField F] [IsUltrametricDist F] {w : oF F}

theorem max_of (hw1 : ‖(w : F)‖ < 1) (M : Ideal (oF F)) (hM : M.IsMaximal) : w ∈ M := by
  by_contra h
  obtain ⟨y, i, hi, hyi⟩ := hM.exists_inv h
  have h1 : (1 : F) = i + y * w := by
    have := congrArg Subtype.val hyi
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
    linear_combination -this
  have hyw : ‖(y : F) * w‖ < 1 := by
    rw [norm_mul]
    calc ‖(y : F)‖ * ‖(w : F)‖ ≤ 1 * ‖(w : F)‖ :=
          mul_le_mul_of_nonneg_right ((mem_integerRing_iff_of_ultrametric _).1 y.2) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hw1
  have hi1 : 1 ≤ ‖(i : F)‖ := by
    have := IsUltrametricDist.norm_add_le_max (i : F) (y * w)
    rw [← h1, norm_one] at this
    rcases le_max_iff.1 this with h | h
    · exact h
    · linarith
  have hi0 : (i : F) ≠ 0 := by intro h; rw [h, norm_zero] at hi1; linarith
  have hu : IsUnit i := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(i : F)⁻¹, (mem_integerRing_iff_of_ultrametric _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_inv]; exact inv_le_one_of_one_le₀ hi1
    · show (i : F) * (i : F)⁻¹ = 1
      exact mul_inv_cancel₀ hi0
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hi hu)

theorem unit_mod (hw1 : ‖(w : F)‖ < 1) (P : PS F) (hm : P.Monic) (g : PS F) :
    ∃ v, P ∣ (1 + C w * g) * v - 1 := by
  haveI : Module.Finite (oF F) (AdjoinRoot P) := (AdjoinRoot.powerBasis' hm).finite
  haveI : Algebra.IsIntegral (oF F) (AdjoinRoot P) := Algebra.IsIntegral.of_finite _ _
  have hu : IsUnit (AdjoinRoot.mk P (1 + C w * g)) := by
    by_contra h
    obtain ⟨M, hM, hy⟩ := exists_max_ideal_of_mem_nonunits h
    have h1 := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := oF F) M
    have h2 : w ∈ M.comap (algebraMap (oF F) (AdjoinRoot P)) := max_of hw1 _ h1
    have h3 : AdjoinRoot.mk P (C w * g) ∈ M := by
      rw [map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]; exact M.mul_mem_right _ h2
    have h4 : (1 : AdjoinRoot P) ∈ M := by
      have := M.sub_mem hy h3; simpa using this
    exact hM.ne_top ((Ideal.eq_top_iff_one _).2 h4)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨v', rfl⟩ := AdjoinRoot.mk_surjective v
  refine ⟨v', ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, hv, map_one, sub_self]

theorem aI_eq_span_pair {B : Type} [CommRing B] (φ : PS F →+* B) (u : Bˣ) {P β : PS F}
    (hker : ∀ s, φ s = 0 ↔ P ∣ s) (hβ : φ β = u) : aI φ u = Ideal.span {β, P} := by
  ext s
  rw [Ideal.mem_span_pair, mem_unitPreimageIdeal]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨d, hd⟩ := (hker (s - β * t)).1 (by rw [map_sub, map_mul, hβ, ht, sub_self])
    exact ⟨t, d, by linear_combination -hd⟩
  · rintro ⟨t, d, rfl⟩
    have hP : φ P = 0 := (hker P).2 dvd_rfl
    exact ⟨t, by rw [map_add, map_mul, map_mul, hβ, hP]; ring⟩

theorem span_eq (hw1 : ‖(w : F)‖ < 1) {P β D : PS F} (m : ℕ) (hm : C (w ^ m) ∈ Ideal.span {β, P})
    (hP' : (P + C (w ^ (m + 1)) * D).Monic) :
    Ideal.span {β, P} = Ideal.span ({β, P + C (w ^ (m + 1)) * D} : Set (PS F)) := by
  obtain ⟨t0, d0, h0⟩ := Ideal.mem_span_pair.1 hm
  have e1 : P + C (w ^ (m + 1)) * D = P + (t0 * β + d0 * P) * (C w * D) := by
    rw [h0, pow_succ, C_mul]; ring
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (by simp), ?_⟩
    obtain ⟨v, e, he⟩ := unit_mod hw1 _ hP' (d0 * D)
    have : P = ((P + C (w ^ (m + 1)) * D) - t0 * β * (C w * D)) * v -
        (P + C (w ^ (m + 1)) * D) * (P * e) := by
      linear_combination (-v) * e1 + (-P) * he
    have hb : β ∈ Ideal.span ({β, P + C (w ^ (m + 1)) * D} : Set (PS F)) := Ideal.subset_span (by simp)
    have hp : P + C (w ^ (m + 1)) * D ∈ Ideal.span ({β, P + C (w ^ (m + 1)) * D} : Set (PS F)) :=
      Ideal.subset_span (by simp)
    have key : ((P + C (w ^ (m + 1)) * D) - t0 * β * (C w * D)) * v -
        (P + C (w ^ (m + 1)) * D) * (P * e) ∈ Ideal.span ({β, P + C (w ^ (m + 1)) * D} : Set (PS F)) :=
      Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.sub_mem _ hp (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ hb)))) (Ideal.mul_mem_right _ _ hp)
    rw [← this] at key
    exact key
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (by simp), ?_⟩
    have hb : β ∈ Ideal.span ({β, P} : Set (PS F)) := Ideal.subset_span (by simp)
    have hp : P ∈ Ideal.span ({β, P} : Set (PS F)) := Ideal.subset_span (by simp)
    show P + C (w ^ (m + 1)) * D ∈ _
    rw [e1]
    exact Ideal.add_mem _ hp (Ideal.mul_mem_right _ _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb)
      (Ideal.mul_mem_left _ _ hp)))

end UnitaryTraceFormula.StableLatticeUnit
end
end
section
open Polynomial UnitaryTraceFormula.Fl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.StableLatticeUnit

variable {F : Type} [NormedField F] [IsUltrametricDist F] {w : oF F}
variable {A : Type} [CommRing A] [Algebra F A]

theorem exists_pow {X : A} (had : Algebra.adjoin F {X} = ⊤) (hw1 : ‖(w : F)‖ < 1) (c : Aˣ) :
    ∃ m, C (w ^ m) ∈ aI (φX F X) c := by
  obtain ⟨g, hg⟩ : ∃ g : F[X], aeval X g = ((c⁻¹ : Aˣ) : A) := by
    have : ((c⁻¹ : Aˣ) : A) ∈ Algebra.adjoin F {X} := had ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this
  set B := ∑ i ∈ g.support, ‖g.coeff i‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (B + 1) by positivity) hw1
  have hcoef : ∀ i, ‖(w : F) ^ m * g.coeff i‖ ≤ 1 := by
    intro i
    have hB : ‖g.coeff i‖ ≤ B := by
      by_cases hi : i ∈ g.support
      · exact Finset.single_le_sum (f := fun i => ‖g.coeff i‖) (fun j _ => norm_nonneg _) hi
      · rw [notMem_support_iff.1 hi, norm_zero]; exact hB0
    rw [norm_mul, norm_pow]
    calc ‖(w : F)‖ ^ m * ‖g.coeff i‖ ≤ (1 / (B + 1)) * B :=
          mul_le_mul hm.le hB (norm_nonneg _) (by positivity)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  have hsub : (↑(C ((w : F) ^ m) * g).coeffs : Set F) ⊆ oF F := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 hx
    rw [coeff_C_mul]; exact (mem_integerRing_iff_of_ultrametric _).2 (hcoef i)
  refine ⟨m, (C ((w : F) ^ m) * g).toSubring (oF F) hsub, ?_⟩
  have e : ((C ((w : F) ^ m) * g).toSubring (oF F) hsub).map (algebraMap (oF F) F) = C ((w : F) ^ m) * g :=
    map_toSubring _ _ _
  rw [φX_map, φX_map, e, Polynomial.map_C, aeval_C, map_mul, aeval_C, hg, mul_left_comm, Units.mul_inv,
    mul_one]
  rfl

theorem sep_add_C [CharZero F] (f : F[X]) (h0 : f.natDegree ≠ 0) :
    ∃ S : Finset (AlgebraicClosure F), ∀ t : F, algebraMap F (AlgebraicClosure F) t ∉ S → (f + C t).Separable := by
  classical
  have hd : derivative f ≠ 0 := fun h => h0 (derivative_eq_zero.mp h)
  refine ⟨((derivative f).map (algebraMap F (AlgebraicClosure F))).roots.toFinset.image
    (fun ρ => -(aeval ρ f)), fun t ht => ?_⟩
  rw [separable_def, derivative_add, derivative_C, add_zero,
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F)]
  intro ρ
  by_contra hc
  push_neg at hc
  apply ht
  refine Finset.mem_image.2 ⟨ρ, ?_, ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hd), IsRoot.def, eval_map_algebraMap]
    exact hc.2
  · have := hc.1
    rw [map_add, aeval_C] at this
    linear_combination -this

theorem exists_sep [CharZero F] (hw0 : (w : F) ≠ 0) (hw1 : ‖(w : F)‖ < 1) (P : PS F) (hP : P.Monic)
    (k : ℕ) : ∃ D : PS F, (P + C (w ^ k) * D).Monic ∧ (P + C (w ^ k) * D).natDegree = P.natDegree ∧
      ((P + C (w ^ k) * D).map (algebraMap (oF F) F)).Separable := by
  by_cases h0 : P.natDegree = 0
  · refine ⟨0, ?_⟩
    have := eq_one_of_monic_natDegree_zero hP h0
    subst this
    simp [separable_one]
  · have hfdeg : (P.map (algebraMap (oF F) F)).natDegree = P.natDegree :=
      natDegree_map_eq_of_injective Subtype.val_injective _
    obtain ⟨S, hS⟩ := sep_add_C (P.map (algebraMap (oF F) F)) (by rw [hfdeg]; exact h0)
    have : ∃ j, algebraMap F (AlgebraicClosure F) ((w : F) ^ (k + j)) ∉ S := by
      by_contra hall
      push_neg at hall
      have hinj : Function.Injective
          (fun j : ℕ => (⟨algebraMap F (AlgebraicClosure F) ((w : F) ^ (k + j)), hall j⟩ : S)) := by
        intro i j hij
        have h1 := congrArg Subtype.val hij
        simp only at h1
        have h2 := (algebraMap F (AlgebraicClosure F)).injective h1
        have h3 : ‖(w : F)‖ ^ (k + i) = ‖(w : F)‖ ^ (k + j) := by rw [← norm_pow, ← norm_pow, h2]
        have := pow_right_injective₀ (norm_pos_iff.2 hw0) hw1.ne h3
        omega
      haveI := Finite.of_injective _ hinj
      exact not_finite ℕ
    obtain ⟨j, hj⟩ := this
    have hdeg : degree (C (w ^ (k + j))) < degree P :=
      lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero h0))
    refine ⟨C (w ^ j), ?_, ?_, ?_⟩
    · rw [← C_mul, ← pow_add]; exact hP.add_of_left hdeg
    · rw [← C_mul, ← pow_add, natDegree_add_C]
    · rw [← C_mul, ← pow_add, Polynomial.map_add, Polynomial.map_C]
      have e : algebraMap (oF F) F (w ^ (k + j)) = (w : F) ^ (k + j) := rfl
      rw [e]
      exact hS _ hj

end UnitaryTraceFormula.StableLatticeUnit
end
end
section
open Polynomial UnitaryTraceFormula.Fl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.StableLatticeUnit

variable {F : Type} [NormedField F] [IsUltrametricDist F] {P : PS F} (hP : P.Monic)

def monicTopCoefficientFunctional : AdjoinRoot (P.map (algebraMap (oF F) F)) →ₗ[F] F :=
  (Polynomial.lcoeff F ((P.map (algebraMap (oF F) F)).natDegree - 1)).comp (AdjoinRoot.modByMonicHom (hP.map _))

theorem monicTopCoefficientFunctional_mk (g : F[X]) :
    monicTopCoefficientFunctional hP (AdjoinRoot.mk _ g) = (g %ₘ P.map (algebraMap (oF F) F)).coeff ((P.map (algebraMap (oF F) F)).natDegree - 1) := by
  simp [monicTopCoefficientFunctional, AdjoinRoot.modByMonicHom_mk]

theorem φM (s : PS F) : φX F (AdjoinRoot.root (P.map (algebraMap (oF F) F))) s =
    AdjoinRoot.mk _ (s.map (algebraMap (oF F) F)) := by
  rw [φX_map, AdjoinRoot.aeval_eq]

include hP in
theorem eval_root_eq_zero_iff_dvd (s : PS F) : φX F (AdjoinRoot.root (P.map (algebraMap (oF F) F))) s = 0 ↔ P ∣ s := by
  rw [φM, AdjoinRoot.mk_eq_zero, dvd_map_iff hP]

theorem norm_monicTopCoefficientFunctional_le_one (s : PS F) : ‖monicTopCoefficientFunctional hP (AdjoinRoot.mk _ (s.map (algebraMap (oF F) F)))‖ ≤ 1 := by
  rw [monicTopCoefficientFunctional_mk, ← map_modByMonic _ hP, coeff_map]
  exact (mem_integerRing_iff_of_ultrametric _).1 (Subtype.prop _)

theorem coeffs_int : ∀ d ≤ (P.map (algebraMap (oF F) F)).natDegree, ∀ g : F[X], (∀ i, d ≤ i → g.coeff i = 0) →
    (∀ s : PS F, ‖monicTopCoefficientFunctional hP (AdjoinRoot.mk _ (s.map (algebraMap (oF F) F) * g))‖ ≤ 1) → ∀ i, ‖g.coeff i‖ ≤ 1 := by
  set f := P.map (algebraMap (oF F) F) with hfdef
  have hf : f.Monic := hP.map _
  set n := f.natDegree
  have hnn : (P.map (algebraMap (oF F) F)).natDegree = n := rfl
  intro d
  induction d with
  | zero => intro _ g hg _ i; rw [hg i (Nat.zero_le _), norm_zero]; exact zero_le_one
  | succ d ih =>
    intro hd g hg hs
    set r := g.coeff d
    have hr : ‖r‖ ≤ 1 := by
      have h1 := hs (Polynomial.X ^ (n - 1 - d))
      rw [Polynomial.map_pow, Polynomial.map_X, monicTopCoefficientFunctional_mk] at h1
      have hlt : degree (Polynomial.X ^ (n - 1 - d) * g) < degree f := by
        rw [degree_eq_natDegree (Polynomial.Monic.ne_zero hf), degree_lt_iff_coeff_zero]
        intro i hi
        rw [coeff_X_pow_mul']
        split_ifs with h
        · exact hg _ (by omega)
        · rfl
      rw [(modByMonic_eq_self_iff hf).2 hlt, coeff_X_pow_mul', if_pos (by omega)] at h1
      have : n - 1 - (n - 1 - d) = d := by omega
      rwa [this] at h1
    have hg1 : ∀ i, d ≤ i → (g - C r * Polynomial.X ^ d).coeff i = 0 := by
      intro i hi
      rw [coeff_sub, coeff_C_mul_X_pow]
      rcases eq_or_lt_of_le hi with h | h
      · subst h; simp [r]
      · rw [if_neg (by omega), hg i (by omega), sub_zero]
    have hs1 : ∀ s : PS F, ‖monicTopCoefficientFunctional hP (AdjoinRoot.mk _ (s.map (algebraMap (oF F) F) * (g - C r * Polynomial.X ^ d)))‖ ≤ 1 := by
      intro s
      have e : s.map (algebraMap (oF F) F) * (g - C r * Polynomial.X ^ d) =
          s.map (algebraMap (oF F) F) * g - C r * (s * Polynomial.X ^ d).map (algebraMap (oF F) F) := by
        rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]; ring
      rw [e, map_sub, map_mul (AdjoinRoot.mk _) (C r), AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_sub, map_smul,
        smul_eq_mul]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hs s) ?_)
      rw [norm_neg, norm_mul]
      exact mul_le_one₀ hr (norm_nonneg _) (norm_monicTopCoefficientFunctional_le_one hP _)
    have h1 := ih (by omega) _ hg1 hs1
    intro i
    by_cases hi : i = d
    · rw [hi]; exact hr
    · have := h1 i
      rwa [coeff_sub, coeff_C_mul_X_pow, if_neg hi, sub_zero] at this

end UnitaryTraceFormula.StableLatticeUnit
end
end
section
open Polynomial UnitaryTraceFormula.Fl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.StableLatticeUnit

variable {F : Type} [NormedField F] [IsUltrametricDist F] {P : PS F} (hP : P.Monic)

theorem selfDualOrder_adjoinRoot : IsSelfDualOrder (monicTopCoefficientFunctional hP) (AdjoinRoot.root (P.map (algebraMap (oF F) F))) := by
  have hf : (P.map (algebraMap (oF F) F)).Monic := hP.map _
  intro y
  constructor
  · intro hy
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    have hyg : AdjoinRoot.mk (P.map (algebraMap (oF F) F)) p =
        AdjoinRoot.mk (P.map (algebraMap (oF F) F)) (p %ₘ P.map (algebraMap (oF F) F)) := by
      have := AdjoinRoot.mk_leftInverse hf (AdjoinRoot.mk _ p)
      rw [AdjoinRoot.modByMonicHom_mk] at this
      exact this.symm
    have hc := coeffs_int hP _ le_rfl (p %ₘ P.map (algebraMap (oF F) F))
      (fun i hi => coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_modByMonic_lt p hf)
        (by rw [degree_eq_natDegree (Polynomial.Monic.ne_zero hf)]; exact_mod_cast hi)))
      (fun s => by
        have := hy _ ((mem_monogenicOrder_iff _ _).2 ⟨s, rfl⟩)
        rwa [φM, hyg, ← map_mul] at this)
    have hsub : (↑(p %ₘ P.map (algebraMap (oF F) F)).coeffs : Set F) ⊆ oF F := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 hx
      exact (mem_integerRing_iff_of_ultrametric _).2 (hc i)
    have e : ((p %ₘ P.map (algebraMap (oF F) F)).toSubring (oF F) hsub).map (algebraMap (oF F) F) =
        p %ₘ P.map (algebraMap (oF F) F) := map_toSubring _ _ _
    exact (mem_monogenicOrder_iff _ _).2 ⟨_, by rw [φM, e, hyg]⟩
  · intro hy x hx
    obtain ⟨s, rfl⟩ := (mem_monogenicOrder_iff _ _).1 hx
    obtain ⟨t, rfl⟩ := (mem_monogenicOrder_iff _ _).1 hy
    rw [← map_mul, φM]
    exact norm_monicTopCoefficientFunctional_le_one hP _

theorem jacquetRallisData_adjoinRoot {q : ℕ} {ϖ a b : F} (hLF : LF F q ϖ) (hQE : IsUnramifiedQuadratic F a b) :
    Dat F q ϖ a b (AdjoinRoot (P.map (algebraMap (oF F) F))) (AdjoinRoot.root _) (monicTopCoefficientFunctional hP) :=
  ⟨hLF, hQE, (AdjoinRoot.powerBasis' (hP.map _)).finite, AdjoinRoot.adjoinRoot_eq_top,
    ⟨P, hP, (eval_root_eq_zero_iff_dvd hP P).2 dvd_rfl⟩, selfDualOrder_adjoinRoot hP⟩

omit [IsUltrametricDist F] in
include hP in
theorem finM : Module.finrank F (AdjoinRoot (P.map (algebraMap (oF F) F))) = P.natDegree := by
  rw [(AdjoinRoot.isAdjoinRootMonic _ (hP.map _)).finrank]
  exact natDegree_map_eq_of_injective Subtype.val_injective _

omit [IsUltrametricDist F] in
theorem isReduced_adjoinRoot_of_separable (hs : (P.map (algebraMap (oF F) F)).Separable) :
    IsReduced (AdjoinRoot (P.map (algebraMap (oF F) F))) := by
  have hrad : IsRadical (P.map (algebraMap (oF F) F)) := hs.squarefree.isRadical
  refine ⟨fun x ⟨k, hk⟩ => ?_⟩
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hk
  exact AdjoinRoot.mk_eq_zero.2 (hrad k p hk)

end UnitaryTraceFormula.StableLatticeUnit
end
end
section
open Polynomial UnitaryTraceFormula.Fl UnitaryTraceFormula.StableLatticeUnit
set_option linter.unusedVariables false
noncomputable section

theorem UnitaryTraceFormula.Fl.jr2 : JacquetRallisLocalConstancy := by
  intro n hr F _ q ϖ a b A _ _ X lam hD hn c _
  obtain ⟨hLF, hQE, hfd, had, hint, hl⟩ := hD
  haveI := hLF.ultra
  haveI := hLF.ch
  have ha : a ∈ oF F := (mem_integerRing_iff_of_ultrametric a).2 hQE.1
  have hb : b ∈ oF F := (mem_integerRing_iff_of_ultrametric b).2 hQE.2.1
  by_cases hc : (c : A) ∈ MonogenicOrder (F := F) X
  swap
  · rw [linearCount_zero q hl c hc, unitaryLatticeCount_eq_zero_of_not_mem (ha := ha) (hb := hb) hl c hc]; rfl
  obtain ⟨β, hβ⟩ := (mem_monogenicOrder_iff X _).1 hc
  obtain ⟨P, hPm, hPn, hker⟩ := exists_P hfd had hint
  let w : oF F := ⟨ϖ, (mem_integerRing_iff_of_ultrametric ϖ).2 hLF.lt.le⟩
  have hw1 : ‖(w : F)‖ < 1 := hLF.lt
  have hw0 : (w : F) ≠ 0 := hLF.ne
  obtain ⟨m, hm⟩ := exists_pow had hw1 c
  obtain ⟨D, hP'm, hP'n, hsep⟩ := exists_sep hw0 hw1 P hPm (m + 1)
  rw [aI_eq_span_pair (φX F X) c hker hβ] at hm
  have h𝔞 : aI (φX F X) c = Ideal.span {β, P + C (w ^ (m + 1)) * D} := by
    rw [aI_eq_span_pair (φX F X) c hker hβ]; exact span_eq hw1 m hm hP'm
  have hu : IsUnit (φX F (AdjoinRoot.root ((P + C (w ^ (m + 1)) * D).map (algebraMap (oF F) F))) β) := by
    obtain ⟨t0, d0, h0⟩ := Ideal.mem_span_pair.1 (h𝔞 ▸ (aI_eq_span_pair (φX F X) c hker hβ).symm ▸ hm)
    have e := congrArg (φX F (AdjoinRoot.root ((P + C (w ^ (m + 1)) * D).map (algebraMap (oF F) F)))) h0
    rw [map_add, map_mul, map_mul, (eval_root_eq_zero_iff_dvd hP'm _).2 dvd_rfl, mul_zero, add_zero, φX_C] at e
    have hw : ((w ^ m : oF F) : F) ≠ 0 := by
      rw [SubmonoidClass.coe_pow]; exact pow_ne_zero _ hw0
    have hU := (IsUnit.mk0 _ hw).map (algebraMap F (AdjoinRoot ((P + C (w ^ (m + 1)) * D).map (algebraMap (oF F) F))))
    rw [← e] at hU
    exact isUnit_of_mul_isUnit_right hU
  have hβ' : φX F (AdjoinRoot.root ((P + C (w ^ (m + 1)) * D).map (algebraMap (oF F) F))) β = hu.unit := rfl
  have h𝔞' := aI_eq_span_pair _ hu.unit (eval_root_eq_zero_iff_dvd hP'm) hβ'
  have hfin : Module.finrank F (AdjoinRoot ((P + C (w ^ (m + 1)) * D).map (algebraMap (oF F) F))) = n := by
    rw [finM hP'm, hP'n, hPn, hn]
  have key := hr F q ϖ a b _ (AdjoinRoot.root _) (monicTopCoefficientFunctional hP'm) (jacquetRallisData_adjoinRoot hP'm hLF hQE) hfin (isReduced_adjoinRoot_of_separable hsep) hu.unit
    (Set.mem_univ _)
  rw [linearLatticeCount_eq_generalLinearIdealCount q hl c hβ, unitaryLatticeCount_eq_idealCount (ha := ha) (hb := hb) hl c hβ, h𝔞, ← h𝔞', ← linearLatticeCount_eq_generalLinearIdealCount q (selfDualOrder_adjoinRoot hP'm) hu.unit hβ',
    ← unitaryLatticeCount_eq_idealCount (ha := ha) (hb := hb) (selfDualOrder_adjoinRoot hP'm) hu.unit hβ']
  exact key

end
end
