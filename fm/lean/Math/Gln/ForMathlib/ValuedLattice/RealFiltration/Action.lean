import Gln.ForMathlib.ValuedLattice.RealFiltration.Map

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

variable {G L L' : Type*} [Monoid G] [CompleteMetricLattice L] [MulAction G L] [IsValuedAction G L]
  [CompleteMetricLattice L'] [MulAction G L'] [IsValuedAction G L']

variable (L) in
def IsValuedAction.toMetricLatticeHom (g : G) : MetricLatticeHom L L :=
  ⟨⟨fun a => g • a, .of_map_inf (IsValuedAction.smul_inf g)⟩, IsValuedAction.val_smul g,
    IsValuedAction.smul_top g⟩

namespace RealFiltration

noncomputable instance instMulAction : MulAction G (RealFiltration L) where
  smul g x := x.map (IsValuedAction.toMetricLatticeHom L g)
  one_smul x := ext fun a => one_smul G (x.step a)
  mul_smul g h x := ext fun a => mul_smul g h (x.step a)

variable (g : G) (x y : RealFiltration L)

theorem smul_eq_map : g • x = x.map (IsValuedAction.toMetricLatticeHom L g) := rfl

theorem step_group_smul (a : ℝ) : (g • x).step a = g • x.step a := rfl

instance : IsIsometricSMul G (RealFiltration L) :=
  ⟨fun g => isometry_map (IsValuedAction.toMetricLatticeHom L g) (IsValuedAction.smul_inf g)⟩

instance : SMulCommClass G ℝ≥0 (RealFiltration L) :=
  ⟨fun g t x => map_smul (IsValuedAction.toMetricLatticeHom L g) t x⟩

theorem map_group_smul {f : MetricLatticeHom L L'} (equivariant : ∀ a, f (g • a) = g • f a) :
    (g • x).map f = g • x.map f :=
  ext fun a => equivariant (x.step a)

end RealFiltration
