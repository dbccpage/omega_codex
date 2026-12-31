import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def limitAlgebraClassComponent (S : W4Base p Cp G) (b : padicRationalSpace p S.h) (x : S.Ainf) : S.PS :=
  aedeca_psi S b (Classical.choose (Ideal.Quotient.mk_surjective (I := Ideal.span S.rel) x))

theorem limitAlgebraClassComponent_mk (S : W4Base p Cp G) (b : padicRationalSpace p S.h)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    limitAlgebraClassComponent S b (Ideal.Quotient.mk _ y) = aedeca_psi S b y := by
  unfold limitAlgebraClassComponent
  have h := Classical.choose_spec
    (Ideal.Quotient.mk_surjective (I := Ideal.span S.rel) (Ideal.Quotient.mk _ y))
  have h1 : Classical.choose (Ideal.Quotient.mk_surjective (I := Ideal.span S.rel)
      (Ideal.Quotient.mk _ y)) - y ∈ Ideal.span S.rel := Ideal.Quotient.eq.mp h
  have h0 := aedeca_psi_ideal S b h1
  rw [map_sub, sub_eq_zero] at h0
  exact h0

def classComponentHom (S : W4Base p Cp G) (b : padicRationalSpace p S.h) : S.Ainf →+ S.PS where
  toFun := limitAlgebraClassComponent S b
  map_zero' := by
    have := limitAlgebraClassComponent_mk S b 0
    rw [map_zero, map_zero] at this
    exact this
  map_add' x y := by
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span S.rel) x
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span S.rel) y
    rw [← map_add, limitAlgebraClassComponent_mk, limitAlgebraClassComponent_mk, limitAlgebraClassComponent_mk, map_add]

theorem classComponentHom_apply (S : W4Base p Cp G) (b : padicRationalSpace p S.h) (x : S.Ainf) :
    classComponentHom S b x = limitAlgebraClassComponent S b x := rfl

open Classical in
theorem limitAlgebraClassComponent_mono (S : W4Base p Cp G) (b a : padicRationalSpace p S.h) (f : S.PS) :
    limitAlgebraClassComponent S b (S.mono a f) =
      if a - b ∈ AddSubgroup.closure S.T then f * S.expLin (S.lin (a - b)) else 0 := by
  rw [W4Base.mono, limitAlgebraClassComponent_mk, aedeca_psi_single]

theorem limitAlgebraClassComponent_mul0 (S : W4Base p Cp G) (b : padicRationalSpace p S.h) (k : S.PS) (x : S.Ainf) :
    limitAlgebraClassComponent S b (S.mono 0 k * x) = k * limitAlgebraClassComponent S b x := by
  classical
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span S.rel) x
  rw [W4Base.mono, ← map_mul, limitAlgebraClassComponent_mk, limitAlgebraClassComponent_mk]
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | single a f =>
    rw [AddMonoidAlgebra.single_mul_single, zero_add, aedeca_psi_single, aedeca_psi_single]
    split_ifs
    · ring
    · simp

theorem limitAlgebraClassComponent_sum (S : W4Base p Cp G) {s : Finset (padicRationalSpace p S.h)} {f : padicRationalSpace p S.h → S.PS}
    (hdist : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b)
    {b : padicRationalSpace p S.h} (hb : b ∈ s) :
    limitAlgebraClassComponent S b (∑ c ∈ s, S.mono c (f c)) = f b := by
  have : ∑ c ∈ s, S.mono c (f c) =
      Ideal.Quotient.mk _ (∑ c ∈ s, AddMonoidAlgebra.single c (f c)) := by
    rw [map_sum]; rfl
  rw [this, limitAlgebraClassComponent_mk, aedeca_psi_sum S hdist hb]

def componentNormalForm (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ F : Subfield Cp, IsClosed (F : Set Cp) → S.F' ≤ F →
    ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) → ∀ x ∈ S.A n F,
    ∃ (s : Finset (padicRationalSpace p S.h)) (u : padicRationalSpace p S.h → S.PS),
      (∀ b ∈ s, b ∈ S.lat n ∧ u b ∈ S.PolydiscTateAlgebra F) ∧
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) ∧
      x = ∑ b ∈ s, S.mono b (u b)

def gaussNormMulExpEq (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ t ∈ AddSubgroup.closure S.T, ∀ f ∈ S.PolydiscTateAlgebra ⊤,
    S.gauss (f * S.expLin (S.lin t)) = S.gauss f

def galoisPreservesSmallSubgroup (S : W4Base p Cp G) : Prop :=
  ∀ (σ : G) (t : padicRationalSpace p S.h), t ∈ AddSubgroup.closure S.T → S.act σ t ∈ AddSubgroup.closure S.T

def actionPreservesGaussNorm (S : W4Base p Cp G) : Prop :=
  (∀ (σ : G) (k : S.PS), k ∈ S.PolydiscTateAlgebra ⊤ → S.gauss (S.semilinearActPowerSeries σ k) = S.gauss k) ∧
  (∀ (σ : G) (F : Subfield Cp), IsClosed (F : Set Cp) → (∀ x ∈ F, σ • x ∈ F) →
    ∀ k ∈ S.PolydiscTateAlgebra F, S.semilinearActPowerSeries σ k ∈ S.PolydiscTateAlgebra F)

def subgroupPreservesFixedAlgebra {S : W4Base p Cp G} (D : LeafData S) : Prop :=
  ∀ H : Subgroup G, ∀ σ ∈ H, ∀ n : ℕ, ∀ x ∈ S.A n (S.fix H), D.actA σ x ∈ S.A n (S.fix H)

def orderModSmallSubgroup (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ (a : padicRationalSpace p S.h) (ν0 : ℕ), (p : ℚ_[p]) ^ (ν0 - 1) • a ∉ S.T →
    ∃ ν : ℕ, ν0 ≤ ν ∧ (p : ℚ_[p]) ^ ν • a ∈ S.T ∧ (p : ℚ_[p]) ^ (ν - 1) • a ∉ S.T

def lowOrderMemLattice (S : W4Base p Cp G) : Prop :=
  ∀ (n0 ν0 : ℕ) (a : padicRationalSpace p S.h), S.T ⊆ (S.lat n0 : Set (padicRationalSpace p S.h)) →
    (p : ℚ_[p]) ^ (ν0 - 1) • a ∈ S.T → a ∈ S.lat (n0 + ν0)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
