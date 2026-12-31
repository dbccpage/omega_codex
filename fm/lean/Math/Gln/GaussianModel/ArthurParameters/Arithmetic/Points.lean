import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LocalRings
import Mathlib.MeasureTheory.Group.ModularCharacter

set_option backward.isDefEq.respectTransparency false
noncomputable section
scoped[ArthurParameters.Arithmetic] notation "SL[" n ", " R "]" => Matrix.SpecialLinearGroup n R

namespace ArthurParameters.Chevalley
open MeasureTheory Matrix Topology
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)

theorem exists_of_entries (f : R →+* S) (inj : Function.Injective f) {g} (m : g ∈ G.scheme S) (h : ∀ a b, g a b ∈ f.range) :
    ∃ k ∈ G.scheme R, GeneralLinearGroup.map f k = g := by
  choose k e using h
  have e : (of k).map f = g := Matrix.ext e
  have d : (of k).det = 1 := inj (by simpa [f.map_det, e] using G.det_eq_one m)
  have e : GeneralLinearGroup.map f (SpecialLinearGroup.toGL ⟨_, d⟩) = g := Units.ext e
  exact ⟨_, G.mem_scheme_of_map f inj (e ▸ m), e⟩

variable (R) in
class Generates : Prop where eq : G.scheme R = G.points R

instance [IsLocalRing R] : G.Generates R := ⟨G.scheme_eq_points⟩

theorem mem_map_points [G.Generates R] (f : R →+* S) (inj : Function.Injective f) {g} (m : g ∈ G.points S) :
    g ∈ (G.points R).map (GeneralLinearGroup.map f) ↔ ∀ a b, g a b ∈ f.range :=
  ⟨fun ⟨_, _, e⟩ a b => ⟨_, congr($e a b)⟩, fun h => Generates.eq (G := G) (R := R) ▸ G.exists_of_entries f inj (G.points_le_scheme m) h⟩

def toSpecialLinearGroup₂ : G.points R →* Matrix.SpecialLinearGroup n R := .mk' (fun g => ⟨g.1, G.det_points g.2⟩) fun _ _ => rfl

def mapPoints (f : R →+* S) : G.points R →* G.points S :=
  ((GeneralLinearGroup.map f).comp (Subgroup.subtype _)).codRestrict _ fun g => G.map_mem_points f g.2

@[simp] theorem coe_mapPoints (f : R →+* S) (g) : (G.mapPoints f g).1 = .map f g := rfl

theorem hom_eq_one (f : ℚ →+* R) {A : Type} [CommMonoid A] (χ : G.points R →* A) (g) : χ g = 1 := by
  have key (α) (c : R) : G.x α c ∈ χ.toHomUnits.ker.map (G.points R).subtype := by
    let z (i) := Units.map f.toMonoidHom (.mk0 2 two_ne_zero) ^ α.co i
    have e := G.torus_mul_x α z (f 3⁻¹ * c)
    rw [show (char α.wt z).1 * (f 3⁻¹ * c) = c + f 3⁻¹ * c by
      have : f 2 ^ 2 * f 3⁻¹ = f 1 + f 3⁻¹ := by rw [← map_pow, ← map_mul, ← map_add]; norm_num
      simpa [z, zpow_ofNat, add_mul, mul_assoc] using congr($this * c), x_add] at e
    have e : (⟨_, G.torus_mem z⟩ * ⟨_, G.x_mem α _⟩ : G.points R) = ⟨_, G.x_mem α c⟩ * ⟨_, G.x_mem α _⟩ * ⟨_, G.torus_mem z⟩ := Subtype.ext e
    replace e := congrArg χ.toHomUnits e
    rw [map_mul, map_mul, map_mul, mul_comm, mul_assoc, right_eq_mul] at e
    exact ⟨_, e, rfl⟩
  obtain ⟨k, h, e⟩ := G.points_le (fun _ c => ⟨key _ c, key _ c⟩) g.2
  exact Subtype.ext e ▸ congr(($(MonoidHom.mem_ker.1 h)).1)

section Topology
variable [TopologicalSpace R]

instance (priority := high) : MeasurableSpace (G.points R) := borel _
instance (priority := high) : BorelSpace (G.points R) := ⟨rfl⟩

variable [IsTopologicalRing R] [T2Space R]

omit [Fintype n] [DecidableEq n] [T2Space R] in
theorem continuous_poly (P) : Continuous fun X : Matrix n n R => ev X P := by
  induction P using MvPolynomial.induction_on <;> simp_all [ev] <;> fun_prop

theorem isClosed_zeros : IsClosed {X : Matrix n n R | ∀ P ∈ G.ideal, ev X P = 0} := by
  convert isClosed_biInter fun P (_ : P ∈ G.ideal) => isClosed_eq (continuous_poly (R := R) P) (continuous_const (y := 0)); ext; simp

theorem isClosed_scheme : IsClosed (G.scheme R : Set (GL n R)) := G.isClosed_zeros.preimage Units.continuous_val

variable [G.Generates R]

theorem isClosedEmbedding_points : IsClosedEmbedding fun g : G.points R => g.1.1 := by
  refine ⟨⟨.of_comp (g := fun X => (X, MulOpposite.op X.adjugate)) (by fun_prop) (by fun_prop) ?_, Units.val_injective.comp Subtype.val_injective⟩, ?_⟩
  · convert Units.isInducing_embedProduct.comp (IsInducing.subtypeVal (t := (G.points R : Set (GL n R))))
    exact funext fun g => Prod.ext rfl (congrArg MulOpposite.op (inv_eq_adjugate (G.det_points g.2)).symm)
  · convert G.isClosed_zeros (R := R)
    refine Set.ext fun X => ⟨fun ⟨g, e⟩ => e ▸ G.points_le_scheme g.2, fun h => ?_⟩
    exact ⟨⟨SpecialLinearGroup.toGL ⟨X, by simpa [RingHom.map_det, sub_eq_zero] using h _ G.det_mem_ideal⟩, Generates.eq.le h⟩, rfl⟩

instance [LocallyCompactSpace R] : LocallyCompactSpace (G.points R) :=
  have : LocallyCompactSpace (Matrix n n R) := inferInstanceAs (LocallyCompactSpace (n → n → R))
  G.isClosedEmbedding_points.locallyCompactSpace

instance [SecondCountableTopology R] : SecondCountableTopology (G.points R) :=
  have : SecondCountableTopology (Matrix n n R) := inferInstanceAs (SecondCountableTopology (n → n → R))
  G.isClosedEmbedding_points.secondCountableTopology

theorem unimodular [LocallyCompactSpace R] [SecondCountableTopology R] (f : ℚ →+* R) (μ : Measure (G.points R)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := ⟨fun g => by rw [Measure.map_right_mul_eq_modularCharacterFun_smul, show Measure.modularCharacterFun g = 1 from
      G.hom_eq_one f Measure.modularCharacter g, one_smul]⟩

end Topology

@[fun_prop] theorem continuous_x [TopologicalSpace R] [IsTopologicalRing R] (α) : Continuous (G.x (R := R) α) :=
  (G.continuous_sl α).comp (.subtype_mk (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _)

end ArthurParameters.Chevalley
