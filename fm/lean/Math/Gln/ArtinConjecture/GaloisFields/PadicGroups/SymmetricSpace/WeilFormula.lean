import Gln.ArtinConjecture.GaloisFields.PadicGroups.SymmetricSpace.CompactLifting
set_option autoImplicit false
open MeasureTheory Matrix Topology
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.NormalisedInvariantMeasureExistence
open ArtinGalois.EllipticWhittakerLocal

section abstract
variable {Gr Hr : Type*} [Group Gr] [Group Hr] [MeasurableSpace Gr] [MeasurableSpace Hr]
  [MeasurableMul₂ Gr] [MeasurableInv Hr] (lam : Measure Gr) (ν : Measure Hr) [SFinite lam] [SFinite ν]
  [lam.IsMulLeftInvariant] [ν.IsInvInvariant] (j : Hr →* Gr) (hj : Measurable j)
include hj

theorem weil (Fn ψ1 ψ2 : Gr → ℝ≥0∞) (hF : Measurable Fn) (h1 : Measurable ψ1) (h2 : Measurable ψ2)
    (hinv : ∀ x g, Fn (j x * g) = Fn g) :
    ∫⁻ g, Fn g * ψ1 g * ∫⁻ x, ψ2 (j x * g) ∂ν ∂lam = ∫⁻ g, Fn g * ψ2 g * ∫⁻ x, ψ1 (j x * g) ∂ν ∂lam := by
  have m1 : Measurable (Function.uncurry fun (g : Gr) (x : Hr) => Fn g * ψ1 g * ψ2 (j x * g)) :=
    ((hF.comp measurable_fst).mul (h1.comp measurable_fst)).mul
      (h2.comp ((hj.comp measurable_snd).mul measurable_fst))
  have m2 : Measurable (Function.uncurry fun (g : Gr) (x : Hr) => Fn g * ψ2 g * ψ1 (j x⁻¹ * g)) :=
    ((hF.comp measurable_fst).mul (h2.comp measurable_fst)).mul
      (h1.comp ((hj.comp measurable_snd.inv).mul measurable_fst))
  have e1 : ∀ g, Fn g * ψ1 g * ∫⁻ x, ψ2 (j x * g) ∂ν = ∫⁻ x, Fn g * ψ1 g * ψ2 (j x * g) ∂ν := fun g =>
    (lintegral_const_mul _ (h2.comp ((hj.mul measurable_const)))).symm
  have e2 : ∀ g, Fn g * ψ2 g * ∫⁻ x, ψ1 (j x * g) ∂ν = ∫⁻ x, Fn g * ψ2 g * ψ1 (j x⁻¹ * g) ∂ν := fun g => by
    have e : ∫⁻ x, ψ1 (j x * g) ∂ν = ∫⁻ x, ψ1 (j x⁻¹ * g) ∂ν :=
      (lintegral_inv_eq_self (μ := ν) (fun x => ψ1 (j x * g))).symm
    rw [e]
    exact (lintegral_const_mul _ (h1.comp ((hj.comp measurable_inv).mul measurable_const))).symm
  simp_rw [e1, e2]
  rw [lintegral_lintegral_swap m1.aemeasurable, lintegral_lintegral_swap m2.aemeasurable]
  congr 1; funext x
  rw [← lintegral_mul_left_eq_self (μ := lam) _ (j x)⁻¹]
  congr 1; funext g
  rw [← map_inv, hinv, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_right_comm]

end abstract

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {N : ℕ}

abbrev IntegralGLSubgroup₂ (N : ℕ) : Subgroup (Q.x.G N) := SymplecticTransfer.IntegralGLSubgroup Q.x.v (Fin N)

theorem isOpen_integralGLSubgroup : IsOpen (IntegralGLSubgroup₂ Q N : Set (Q.x.G N)) := SymplecticTransfer.integralGLSubgroup_open
theorem isCompact_integralGLSubgroup : IsCompact (IntegralGLSubgroup₂ Q N : Set (Q.x.G N)) := SymplecticTransfer.integralGLSubgroup_compact

def rel (N : ℕ) : Setoid (Q.x.G N) where
  r g g' := ∃ x k, k ∈ IntegralGLSubgroup₂ Q N ∧ g' = ι Q N x * g * k
  iseqv := {
    refl := fun g => ⟨1, 1, (IntegralGLSubgroup₂ Q N).one_mem, by simp⟩
    symm := fun {g g'} ⟨x, k, hk, e⟩ => ⟨x⁻¹, k⁻¹, (IntegralGLSubgroup₂ Q N).inv_mem hk, by
      rw [e, map_inv]; group⟩
    trans := fun {g g' g''} ⟨x, k, hk, e⟩ ⟨y, l, hl, e'⟩ => ⟨y * x, k * l, (IntegralGLSubgroup₂ Q N).mul_mem hk hl, by
      rw [e', e, map_mul]; group⟩ }

def rep (g : Q.x.G N) : Q.x.G N := (Quotient.mk (rel Q N) g).out

theorem rep_rel (g : Q.x.G N) : ∃ x k, k ∈ IntegralGLSubgroup₂ Q N ∧ g = ι Q N x * rep Q g * k :=
  Quotient.mk_out (s := rel Q N) g

theorem rep_eq {g g' : Q.x.G N} (x : Q.y.G N) (k : Q.x.G N) (hk : k ∈ IntegralGLSubgroup₂ Q N) (e : g' = ι Q N x * g * k) :
    rep Q g' = rep Q g := by
  unfold rep
  congr 1
  exact (Quotient.sound (s := rel Q N) ⟨x, k, hk, e⟩).symm

def RepresentativeCosetUnion (N : ℕ) : Set (Q.x.G N) := {g | ∃ k ∈ IntegralGLSubgroup₂ Q N, g = rep Q g * k}

def T (g : Q.x.G N) : Set (Q.y.G N) := {y | g⁻¹ * ι Q N y * g ∈ IntegralGLSubgroup₂ Q N}

theorem T_open (g : Q.x.G N) : IsOpen (T Q g) :=
  (isOpen_integralGLSubgroup Q).preimage ((continuous_const.mul (ι_cont Q)).mul continuous_const)

theorem one_mem_T (g : Q.x.G N) : (1 : Q.y.G N) ∈ T Q g := by
  simp only [T, Set.mem_ofPred_eq, map_one, mul_one, inv_mul_cancel]; exact (IntegralGLSubgroup₂ Q N).one_mem

theorem T_compact (g : Q.x.G N) : IsCompact (T Q g) := by
  let h : Q.x.G N ≃ₜ Q.x.G N := (Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)
  have hc : IsCompact (h ⁻¹' (IntegralGLSubgroup₂ Q N : Set (Q.x.G N))) := h.isCompact_preimage.2 (isCompact_integralGLSubgroup Q)
  exact ι_preimage_compact Q hc

theorem T_right (g k : Q.x.G N) (hk : k ∈ IntegralGLSubgroup₂ Q N) : T Q (g * k) = T Q g := by
  ext y
  simp only [T, Set.mem_ofPred_eq]
  have e : (g * k)⁻¹ * ι Q N y * (g * k) = k⁻¹ * (g⁻¹ * ι Q N y * g) * k := by group
  rw [e]
  constructor
  · intro h
    have := (IntegralGLSubgroup₂ Q N).mul_mem ((IntegralGLSubgroup₂ Q N).mul_mem hk h) ((IntegralGLSubgroup₂ Q N).inv_mem hk)
    simpa [mul_assoc] using this
  · intro h
    exact (IntegralGLSubgroup₂ Q N).mul_mem ((IntegralGLSubgroup₂ Q N).mul_mem ((IntegralGLSubgroup₂ Q N).inv_mem hk) h) hk

theorem T_left (x : Q.y.G N) (g : Q.x.G N) : T Q (ι Q N x * g) = (fun y => x⁻¹ * y * x) ⁻¹' T Q g := by
  ext y
  simp only [T, Set.mem_ofPred_eq, Set.mem_preimage, map_mul, map_inv]
  constructor <;> intro h <;> convert h using 1 <;> group

end ArtinGaloisProofs.NormalisedInvariantMeasureExistence
