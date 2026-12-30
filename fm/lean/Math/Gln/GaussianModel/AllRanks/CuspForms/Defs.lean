import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.WhittakerRepresentation
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CongruenceSubgroups
import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.ConvolutionGrowth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

def detNorm : GA n E →* ℝ := inorm.comp GeneralLinearGroup.det

def detRoot : GA n E →* ℝ where
  toFun g := detNorm g ^ (Module.finrank ℚ E : ℝ)⁻¹
  map_one' := by simp
  map_mul' g h := by rw [map_mul]; exact Real.mul_rpow (inorm_pos _).le (inorm_pos _).le

def scale (t : ℝ) : GA n E := Spectrum.centre (dilate E t)

def dual {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] : GL ι R →* GL ι R where
  toFun g := ⟨g⁻¹.1ᵀ, g.1ᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one], by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  map_one' := Units.ext transpose_one
  map_mul' _ _ := Units.ext (transpose_mul ..)

variable (n) in
def unitsOff (S : Finset (Place E)) : Subgroup (GA n E) := ⨅ p ∉ S, (maximalCompact n p).comap (comp p)

def shortest (g : GA n E) : ℝ := sInf {r | ∃ ξ : Fin n → E, ξ ≠ 0 ∧ ∀ j, (rat ξ ᵥ* g.1) j ∈ cube E r}

def height (g : GA n E) : ℝ := max 1 (detRoot g / shortest g ^ n)

structure IsCusp (f : GA n E → ℂ) : Prop where
  continuous : Continuous f
  bounded : ∃ C, ∀ g, ‖f g‖ ≤ C
  left (γ g) : f (global γ * g) = f g
  cuspidal (k) : 0 < k → k < n → ∀ g, ∫ x, f (unipotent k x * g) ∂box n E = 0

structure IsForm (S : Finset (Place E)) (α : Place E → Fin n → ℂ) (f : GA n E → ℂ) : Prop extends IsCusp f where
  satake : ∀ p ∉ S, HasSatake p f (α p)

def Decays (f : GA n E → ℂ) : Prop := ∀ k : ℕ, ∃ C, ∀ g, height g ^ k * ‖f g‖ ≤ C

def mean {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : GA n E → V) : V := ∫ g in detPos ⁻¹' Set.Ioc 0 1, u g ∂vol n E

end Grand.Cusp
