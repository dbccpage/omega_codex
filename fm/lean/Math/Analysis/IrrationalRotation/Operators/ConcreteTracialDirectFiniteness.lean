import analysis.irrational_rotation.operators.TracialDirectFiniteness
import analysis.irrational_rotation.rotation.RotationTrace
import analysis.irrational_rotation.product.ProductTracialVector

namespace OAI

noncomputable section

namespace Invariant233

theorem Rotation.algebra_isDedekindFiniteMonoid (θ : ℝ) :
    IsDedekindFiniteMonoid (Rotation.algebra θ) :=
  (Rotation.vacuum_faithfulTracial θ).isDedekindFiniteMonoid

theorem ProductModel.factor_isDedekindFiniteMonoid (θ : ℕ → ℝ) :
    IsDedekindFiniteMonoid (ProductModel.factor θ) :=
  (ProductModel.traceVector_faithfulTracial θ).isDedekindFiniteMonoid

end Invariant233

end

end OAI
