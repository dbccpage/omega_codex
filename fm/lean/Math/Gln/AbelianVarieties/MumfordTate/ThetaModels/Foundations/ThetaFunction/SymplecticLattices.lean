import Mathlib.Data.Rat.Star
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.Embedding
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Height.SmallGenerator
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.FrobeniusBasis
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SectionSpace
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SymplecticChange

section

section
open Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgNumberField} [NumberField M] {E : ℚ →
    AlgNumbers} {θ : RatVector n → AlgNumbers}
  {Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)} {e : AlgNumbers →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RatVector n)} {R : Finset (RatVector n)} {F : RealVector n → ℂ}

theorem ex_two_mul_eq_one_iff (t : ℚ) : expPiI (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [expPiI, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def symplecticMap (n : Type) [Fintype n] : RatVector n →ₗ[ℚ] RatVector n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ ratSymplectic (fun _ _ _ => by simp [ratSymplectic]; ring) (fun _ _ _ => by
    simp [ratSymplectic]; ring)
    (fun _ _ _ => by simp [ratSymplectic]; ring) (fun _ _ _ => by simp [ratSymplectic]; ring)

omit [DecidableEq n] in
theorem symplectic_eq_bilinForm (a b : RatVector n) : ratSymplectic a b = symplecticMap n a b := rfl

theorem mem_integralLattice_of_symplectic_int {a : RatVector n} (h : ∀ b ∈ integralLattice n,
    ∃ z : ℤ, ratSymplectic a b = z) : a ∈ integralLattice n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine mem_integralLattice_iff_forall_int.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [ratSymplectic] using h (0, Pi.single i 1) (mem_integralLattice_iff_forall_int.2 ⟨fun _ =>
      ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ :=
      h (Pi.single i 1, 0) (mem_integralLattice_iff_forall_int.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [ratSymplectic, neg_eq_iff_eq_neg] using hz⟩

end Abc.ThetaFunction

end

section
open Abc.ComplexTorus Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgNumberField} [NumberField M] {E : ℚ →
    AlgNumbers} {θ : RatVector n → AlgNumbers}
  {Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)} {e : AlgNumbers →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RatVector n)} {R : Finset (RatVector n)} {F : RealVector n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure IsHyperbolicFamily (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  uu : ∀ i j, β (u i) (u j) = 0
  vv : ∀ i j, β (v i) (v j) = 0
  uv : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem IsHyperbolicFamily.linearIndependent (_alt : ∀ x y,
    β x y = -β y x) (G : IsHyperbolicFamily β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.vv, G.uv] using congrArg (fun x => β x (v i)) ha
  · simpa [G.uu, G.uv] using congrArg (β (u i)) ha

theorem IsHyperbolicFamily.exists_option (alt : ∀ x y, β x y = -β y x) (nd : ∀ x,
    (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : IsHyperbolicFamily β Λ u v) {w : W}
      (hΛ : w ∈ Λ)
    (hw : symplecticProjection β u v w ≠ 0) :
      ∃ u' v' : Option κ → W, IsHyperbolicFamily β Λ u' v' := by
  have vu : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.uv]; split_ifs <;> simp
  have orth : ∀ w j, β (symplecticProjection β u v w) (u j) = 0 ∧
    β (symplecticProjection β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [symplecticProjection, LinearMap.sum_apply, G.uu, G.vv, G.uv, vu]
  have sm : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, symplecticProjection β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => sm hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => sm hw (G.mem i).1 (G.mem i).2))
  have hx := orth w
  have hx' := mem w hΛ
  generalize symplecticProjection β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, y1, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := orth y
  have a : β x (symplecticProjection β u v y) = d := by simp [symplecticProjection, hx, y2]
  have hy' := mem y y1
  generalize symplecticProjection β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have sw : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, sw hx, G.uu]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, sw hy, G.vv]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, sw hy, G.uv]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem exists_hyperbolicPairs_spanning [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      IsHyperbolicFamily β Λ u v ∧ ∀ w ∈ Λ, symplecticProjection β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      IsHyperbolicFamily β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.exists_option alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.linearIndependent alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def standardBasis (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (RatVector n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def symplecticBilin (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (RatVector n) :=
  LinearMap.mk₂ ℚ ratSymplectic (fun _ _ _ => by simp [ratSymplectic]; ring) (fun _ _ _ => by
    simp [ratSymplectic]; ring)
    (fun _ _ _ => by simp [ratSymplectic]; ring) fun _ _ _ => by simp [ratSymplectic]; ring

omit [DecidableEq n] in
theorem ratStandardBasis_repr (a : RatVector n) :
    ∀ i, (standardBasis n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [standardBasis]

theorem symplectic_ratStandardBasis (a : RatVector n) (i : n) :
    ratSymplectic a (standardBasis n (.inr i)) = a.1 i ∧
      ratSymplectic a (standardBasis n (.inl i)) = -a.2 i := by
  simp [standardBasis, ratSymplectic, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem ratSymplecticBilin_swap (a b : RatVector n) :
    symplecticBilin n a b = -symplecticBilin n b a := by
  simp [symplecticBilin, ratSymplectic, dotProduct_comm]

omit [DecidableEq n] in
theorem mem_integralLattice_iff_repr {a : RatVector n} :
    a ∈ integralLattice n ↔ ∀ i, ∃ z : ℤ, (standardBasis n).repr a i = z := by
  simp [integralLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    ratStandardBasis_repr,
    eq_comm]

theorem ratStandardBasis_mem_integralLattice (i) : standardBasis n i ∈ integralLattice n :=
    mem_integralLattice_iff_repr.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem exists_int_symplectic_of_mem_integralLattice {a b : RatVector n}
    (ha : a ∈ integralLattice n) (hb : b ∈ integralLattice n) : ∃ z : ℤ, ratSymplectic a b = z := by
  choose x hx using mem_integralLattice_iff_repr.1 ha
  choose y hy using mem_integralLattice_iff_repr.1 hb
  simp only [ratStandardBasis_repr] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [ratSymplectic, dotProduct, ← hx, ← hy]

theorem eq_zero_of_symplectic_basis_eq_zero {ι : Type} (v : Module.Basis ι ℚ (RatVector n))
    {a : RatVector n} (h : ∀ i, ratSymplectic (v i) a = 0) :
    a = 0 := by
  have : (symplecticBilin n).flip a = 0 := v.ext h
  have k := fun i => (ratSymplecticBilin_swap a (standardBasis n i)).trans
    (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (symplectic_ratStandardBasis a i).1.symm.trans
    ((k _).trans neg_zero))
    (funext fun i =>
      neg_eq_zero.1 ((symplectic_ratStandardBasis a i).2.symm.trans ((k _).trans neg_zero)))

end Abc.ThetaFunction

end

section
open Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : AlgNumberField} [NumberField M]
  {E : ℚ → AlgNumbers} {θ : RatVector n → AlgNumbers} {Φ : AbsGalois M →* AddMonoid.End
    (RatVector n ⧸ integralLattice n)} {θ' : RatVector n' → AlgNumbers}
  {Φ' : AbsGalois M →* AddMonoid.End (RatVector n' ⧸ integralLattice n')} {e : AlgNumbers →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem symplectic_rational_antisymm (a b : RatVector n) :
    ratSymplectic a b = -ratSymplectic b a := by simp [ratSymplectic, dotProduct_comm]

theorem mem_of_symplectic_pairing_int {l : ℕ} (l0 : l ≠ 0) {Q : AddSubgroup (RatVector n)}
    (h : integralLattice n ≤ Q) {x : RatVector n}
    (hx : l • x ∈ integralLattice n) (k : ∀ b ∈ integralLattice n,
      (∀ y ∈ Q, l • y ∈ integralLattice n → ∃ z : ℤ, ratSymplectic b y = z) →
      ∃ z : ℤ, ratSymplectic x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : RatVector n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 l0
  have key : ∀ y : RatVector n, l • y ∈ integralLattice n →
    (f y = 0 ↔ ∃ z : ℤ, ratSymplectic y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_integralLattice_iff_forall_int.1 hy
    choose u hu using h1
    choose v hv using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace hv : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (hv i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : RatVector n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : RatVector n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← hv] <;>
        field_simp
    have e' : ratSymplectic y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [ratSymplectic, dotProduct, ← hu, ← hv, mul_assoc, mul_left_comm]
    have : f y = (ratSymplectic y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ integralLattice n → ∃ z : ℤ, ratSymplectic (-(l • t), l • s) y = z :=
    fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [symplectic_rational_antisymm, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (mem_integralLattice_of_symplectic_int fun y a =>
    q y (h a) (nsmul_mem a l)) q))

end Abc.ThetaFunction

end

end

section

section
open Abc.Galois Abc.HeightBound
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace Abc.ThetaFunction

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgNumberField} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ →
    AlgebraicNumbers}

structure ThetaModel (M : AlgNumberField) (e : AlgebraicNumbers →+* ℂ) (ε : ℚ →
    AlgebraicNumbers) (n : Type) [Fintype n] [DecidableEq n] where
  θ : RatVector n → AlgebraicNumbers
  Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)
  Ω : Matrix n n ℂ
  c : ℂ
  av : IsAlgebraicTheta ε θ Φ
  md : IsComplexModel e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem toRealVector_rat_smul (t : ℚ) (a : RatVector n) :
    toRealVector (t • a) = (t : ℝ) • toRealVector a := by ext <;> simp [toRealVector]

structure IsStableSelfDual (Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n))
    (l : ℕ) (L : AddSubgroup (RatVector n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, ratSymplectic a b = z
  le : ∀ a ∈ L, l • a ∈ integralLattice n
  stab : ∀ g (a a' : RatVector n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end Abc.ThetaFunction

end

end

section
open Abc.Galois
open Module Matrix
noncomputable section
namespace Abc.ThetaFunction.Null

theorem exists_algebraic_expPiI (e : AlgNumbers →+* ℂ) :
    ∃ E : ℚ → AlgNumbers, ∀ t, e (E t) = expPiI t := by
  choose E hE using fun t : ℚ => exists_apply_eq_of_isAlgebraic e (isAlgebraic_expPiI_ratCast t)
  exact ⟨E, hE⟩

end Abc.ThetaFunction.Null

end

end

section
open Abc.Galois
open Module Matrix
open scoped InnerProductSpace
noncomputable section
namespace Abc.ThetaFunction

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgNumberField} [NumberField M] {e : AlgNumbers →+* ℂ} {ε : ℚ →
    AlgNumbers}

theorem isComplexLinear_id : IsComplexLinear Ω Ω (LinearMap.id : RatVector n →ₗ[ℚ] RatVector n) :=
  ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem isComplexLinear_comp {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    {φ : RatVector n →ₗ[ℚ] RatVector n'}
    {ψ : RatVector n' →ₗ[ℚ] RatVector m} (k : IsComplexLinear Ω Ω' φ)
      (k' : IsComplexLinear Ω' W ψ) : IsComplexLinear Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def blockIncl (i : ι) : RatVector (m i) →ₗ[ℚ] RatVector (Σ i, m i) where
  toFun a := blockVector (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

theorem blockProj_blockIncl (i j : ι) (a : RatVector (m j)) :
    blockProj i (blockIncl j a) = Pi.single (M := fun i => RatVector (m i)) j a i :=
  rfl

theorem isComplexLinear_blockProj (i : ι) :
    IsComplexLinear (blockDiagonal' W) (W i) (blockProj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (block_period_blockDiagonal (toRealVector a) i).symm⟩

theorem isComplexLinear_blockIncl (i : ι) :
    IsComplexLinear (W i) (blockDiagonal' W) (blockIncl i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i),
      fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (block_period_blockDiagonal (Ω := W) (toRealVector (blockIncl i a)) j) x).trans
      ?_
    exact congrFun (Pi.apply_single (fun j => periodHom (W j)) (fun _ => map_zero _) i a j) x⟩

theorem blockProj_blockMap (y : ∀ i, RatVector (m i) →ₗ[ℚ] RatVector (m i)) (i a) :
    blockProj i (blockMap y a) = y i (blockProj i a) := rfl

end

end Abc.ThetaFunction

end

end

section
open Abc.Galois Abc.HeightBound
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace Abc.ThetaFunction

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgNumberField} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ →
    AlgebraicNumbers}

theorem IsStableSelfDual.nsmul_mem {Φ : AbsGalois M →* AddMonoid.End
    (RatVector n ⧸ integralLattice n)} {l : ℕ} {L : AddSubgroup (RatVector n)}
    (h : IsStableSelfDual Φ l L) {a : RatVector n} (ha : a ∈ integralLattice n) : l • a ∈ L :=
      (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := exists_int_symplectic_of_mem_integralLattice ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change symplecticBilin n _ _ = symplecticBilin n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem IsStableSelfDual.exists_symplectic_equiv {Φ : AbsGalois M →* AddMonoid.End
    (RatVector n ⧸ integralLattice n)} {l : ℕ} {L : AddSubgroup (RatVector n)}
    (h : IsStableSelfDual Φ l L) : ∃ T : RatVector n ≃ₗ[ℚ] RatVector n,
      (∀ a b, ratSymplectic (T a) (T b) = ratSymplectic a b) ∧ ∀ a, T a ∈ L ↔
        a ∈ integralLattice n := by
  have hl := h.ne
  have l0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ integralLattice n, l • a ∈ L := fun _ => h.nsmul_mem
  obtain ⟨κ, _, _, u, v, G, hG⟩ :=
    exists_hyperbolicPairs_spanning (β := symplecticBilin n) (Λ := L) ratSymplecticBilin_swap
    (fun x hx =>
    eq_zero_of_symplectic_basis_eq_zero (standardBasis n) fun i => by
      have := hx _ (m _ (ratStandardBasis_mem_integralLattice i))
      rw [map_nsmul, ratSymplecticBilin_swap] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (standardBasis n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ l0, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (ratStandardBasis_mem_integralLattice i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.linearIndependent ratSymplecticBilin_swap) sp
  have c := Fintype.card_congr ((standardBasis n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (standardBasis n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (standardBasis n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (standardBasis n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (symplecticBilin n).comp T T = symplecticBilin n :=
    LinearMap.BilinForm.ext_basis (standardBasis n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.uu]
      simp [symplecticBilin, standardBasis, ratSymplectic]
    · rw [t1, t2, G.uv]
      simp [symplecticBilin, standardBasis, ratSymplectic, Pi.single_apply, eq_comm]
    · rw [t2, t1, ratSymplecticBilin_swap, G.uv]
      simp [symplecticBilin, standardBasis, ratSymplectic, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.vv]
      simp [symplecticBilin, standardBasis, ratSymplectic])
  replace k : ∀ a b, ratSymplectic (T a) (T b) = ratSymplectic a b :=
    fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => mem_integralLattice_iff_repr.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [ratStandardBasis_repr, Sum.elim_inl, ← (symplectic_ratStandardBasis a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (symplectic_ratStandardBasis a i).2] at hz
      exact ⟨-z, by rw [ratStandardBasis_repr, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (standardBasis n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := mem_integralLattice_iff_repr.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end Abc.ThetaFunction

end

end

section
open Abc.Galois
open Module Matrix
noncomputable section
namespace Abc.ThetaFunction.Null

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev TorsionAction (L : AlgNumberField) (n : Type) :=
  AbsGalois L →* AddMonoid.End (RatVector n ⧸ integralLattice n)

def ActsOnCoordinates {L : AlgNumberField} (E : ℚ → AlgNumbers) (θ : RatVector n →
    AlgNumbers) (Φ : TorsionAction L n) : Prop :=
  ∀ τ (a a' : RatVector n), Φ τ a = a' → ∃ c : AlgNumbers, c ≠ 0 ∧
    (fun b => τ.1 (ratCoordinate 4 E θ a b)) = c • ratCoordinate 4 E θ a'

end Abc.ThetaFunction.Null

end

end

section
open Abc.AbelianVariety Abc.Galois
open Matrix Module
noncomputable section
namespace Abc.ThetaFunction

variable {K M L : AlgNumberField} [NumberField K] [NumberField M] [NumberField L] {A : Variety K}
    {e : AlgNumbers →+* ℂ}
  {ε : ℚ → AlgNumbers} {g l : ℕ} {π : RatVector (Fin g) →+ GeometricPoint A} {n ι : Type}
    [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RatVector n →ₗ[ℚ] RatVector (Fin g)}

theorem finite_torsion_quotient_lattice {N g : ℕ} (N0 : N ≠ 0) :
    {y : RatVector (Fin g) ⧸ integralLattice (Fin g) | N • y = 0}.Finite ∧
    {y : RatVector (Fin g) ⧸ integralLattice (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : RatVector (Fin g) ⧸ integralLattice (Fin g) | N • y = 0} ⊆
      Set.range fun b : LevelIndex (Fin g) N =>
        (ratCharacteristic b : RatVector (Fin g) ⧸ integralLattice (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := exists_sub_characteristic_mem N0 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end Abc.ThetaFunction

end

end

end
