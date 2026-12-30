import Gln.GaussianModel.AllRanks.Units.Defs
import Gln.GaussianModel.AllRanks.Heights.FarHeight.Scalar
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Defs

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n]

def Operator.fourierOperator : Operator n := ⟨Test.realPartFourierTransform, by
  obtain ⟨C, p, h⟩ := (Operator.act (twist n)).bound
  obtain ⟨D, q, k⟩ := (Operator.mirror (n := n)).bound
  exact ⟨C * D, mul_nonneg p q, fun φ => Test.fmirror_eq φ ▸ (h (Operator.mirror φ)).trans ((mul_le_mul_of_nonneg_left (k φ) p).trans_eq (mul_assoc ..).symm)⟩⟩

@[simp] theorem Operator.fmirror_apply (φ : Test (Fin n) ℝ) : Operator.fourierOperator φ = Test.realPartFourierTransform φ := rfl

def FarHeight.scalars (H : FarHeight W n) : Scalars n H.world := ⟨H.scalar 0, H.origin.on_scalar, H.origin.scalar_add, _, (FarHeight.chebConst_pos n).le,
  fun φ => (H.origin.size_rho_le φ φ.level_ne_zero dvd_rfl).mono (by simp [Test.chebNorm, mul_assoc]) le_rfl⟩

@[simp] theorem FarHeight.scalars_apply (H : FarHeight W n) (φ) : H.scalars.rho φ = H.rho 0 φ := rfl

abbrev FarHeight.sight (H : FarHeight W n) : Sight n (Sht W n) := ⟨H.world, H.emb, H.scalars⟩

namespace Sight

abbrev flow (s : Sight n (Sht W n)) (ξ : ℝ) : Sight n (Sht W n) := s.comp (Sht.flow W n ξ) (.smul (Real.exp ξ))

abbrev act (s : Sight n (Sht W n)) (g : GL (Fin n) 𝔸) : Sight n (Sht W n) := s.comp (Sht.act W g) (.act g)

abbrev mirror (s : Sight n (Sht W n)) (m : Mirror W n) : Sight n (Sht W n) := s.comp m.emb .fourierOperator

inductive IsFar : Sight n (Sht W n) → Prop
  | second (H : FarHeight W n) : IsFar H.sight
  | first (H : FarHeight W n) (m : Mirror W n) : IsFar (H.sight.mirror m)
  | protected flow {s} : IsFar s → ∀ ξ, IsFar (s.flow ξ)
  | protected act {s} : IsFar s → ∀ g : linearGL n, IsFar (s.act g)

end Sight

variable (W n) in
class HasFarUnits : Prop where
  out : HasUnits {s : Sight n (Sht W n) | s.IsFar}

end Grand
