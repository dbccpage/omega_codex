import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.InverseEigenvalues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
noncomputable section
namespace ArtinAllFieldsProofs.SphericalHeckeFrame
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra k 𝔅] [StarRing 𝔅]
  [StarModule k 𝔅]

theorem cP2 (w : Pl k) : cP (cP w) = w := by
  exact AutomorphyLiftingStatement.cPl_cPl w

theorem localComponent_star_eq_one_of_conjPlace (Z : Fr k n 𝔅) {u : Pl k} {a : FiniteAdelicUnits₃ k 𝔅} (h : prW (cP u) a = 1) : prW u (star a) = 1 := by
  have := Z.star_loc (cP u) a 1 (by rw [h, map_one])
  rwa [cP2, star_one, map_one] at this

theorem unitary_ext_of_components₂ (Z : Fr k n 𝔅) {w : Pl k} {g g' : FiniteAdelicUnitaryGroup₃ k 𝔅} (h : prW w g.1 = prW w g'.1)
    (ho : ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = prW u g'.1) : g = g' := by
  refine Subtype.ext (Z.ext _ _ fun u => ?_)
  by_cases hu : u = w
  · subst hu; exact h
  by_cases hu' : u = cP w
  · subst hu'
    have e1 : ∀ q : FiniteAdelicUnitaryGroup₃ k 𝔅, star (q.1 : FiniteAdelicUnits₃ k 𝔅) = (q.1)⁻¹ := fun q => eq_inv_of_mul_eq_one_left q.2
    have := Z.star_loc w g.1 g'.1 h
    rw [e1, e1, map_inv, map_inv, inv_inj] at this
    exact this
  exact ho u hu hu'

theorem exists_unitary_gl_component_eq (Z : Fr k n 𝔅) {w : Pl k} (hw : w ∉ Z.SB) (hc : cP w ≠ w) (x : GLv (Fin (2 * n + 1)) w) :
    ∃ g : FiniteAdelicUnitaryGroup₃ k 𝔅, Z.gl hw (prW w g.1) = x ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1 := by
  set X : (LocalisedAlgebra 𝔅 w)ˣ := Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom x with hX
  set a : FiniteAdelicUnits₃ k 𝔅 := Z.inc w X with ha
  have sa : ∀ u, u ≠ cP w → prW u (star a) = 1 := fun u hu =>
    localComponent_star_eq_one_of_conjPlace Z (Z.inc_ne w X (cP u) fun e => hu (by rw [← e, cP2]))
  have cm : Commute a (star a) := Z.ext _ _ fun u => by
    by_cases hu : u = cP w
    · rw [map_mul, map_mul, Z.inc_ne w X u (by rw [hu]; exact hc), one_mul, mul_one]
    · rw [map_mul, map_mul, sa u hu, one_mul, mul_one]
  have hg : star (a * (star a)⁻¹) * (a * (star a)⁻¹) = 1 := by
    rw [star_mul, star_inv, star_star, show a⁻¹ * star a * (a * (star a)⁻¹) = a⁻¹ * (star a * a) * (star a)⁻¹ by group,
      ← cm.eq]
    group
  refine ⟨⟨a * (star a)⁻¹, hg⟩, ?_, fun u hu hu' => ?_⟩
  · show Z.gl hw (prW w (a * (star a)⁻¹)) = x
    rw [map_mul (prW w), map_inv, sa w (Ne.symm hc), inv_one, mul_one, Z.inc_self]
    exact Units.ext ((Z.ψ w hw).apply_symm_apply _)
  · show prW u (a * (star a)⁻¹) = 1
    rw [map_mul, map_inv, sa u hu', inv_one, mul_one, Z.inc_ne w X u hu]

theorem gl_inj (Z : Fr k n 𝔅) {w : Pl k} (hw : w ∉ Z.SB) : Function.Injective (Z.gl hw) := fun a b h =>
  Units.ext ((Z.ψ w hw).injective (congrArg Units.val h))

def el (Z : Fr k n 𝔅) {w : Pl k} (hw : w ∉ Z.SB) (x : GLv (Fin (2 * n + 1)) w) : FiniteAdelicUnitaryGroup₃ k 𝔅 :=
  Classical.epsilon fun g : FiniteAdelicUnitaryGroup₃ k 𝔅 => Z.gl hw (prW w g.1) = x ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1

section el
variable (Z : Fr k n 𝔅) {w : Pl k} (hw : w ∉ Z.SB) (hc : cP w ≠ w)
include hc

theorem el_component_eq_and_trivial_away (x : GLv (Fin (2 * n + 1)) w) :
    Z.gl hw (prW w (el Z hw x).1) = x ∧ ∀ u, u ≠ w → u ≠ cP w → prW u (el Z hw x).1 = 1 :=
  Classical.epsilon_spec (p := fun g : FiniteAdelicUnitaryGroup₃ k 𝔅 => Z.gl hw (prW w g.1) = x ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1)
    (exists_unitary_gl_component_eq Z hw hc x)

theorem splitPlaceElement_mul (x y : GLv (Fin (2 * n + 1)) w) : el Z hw (x * y) = el Z hw x * el Z hw y := by
  refine unitary_ext_of_components₂ Z (w := w) ?_ fun u h1 h2 => ?_
  · apply gl_inj Z hw
    rw [Subgroup.coe_mul, map_mul, map_mul, (el_component_eq_and_trivial_away Z hw hc _).1, (el_component_eq_and_trivial_away Z hw hc x).1, (el_component_eq_and_trivial_away Z hw hc y).1]
  · rw [Subgroup.coe_mul, map_mul, (el_component_eq_and_trivial_away Z hw hc _).2 u h1 h2, (el_component_eq_and_trivial_away Z hw hc x).2 u h1 h2,
      (el_component_eq_and_trivial_away Z hw hc y).2 u h1 h2, one_mul]

theorem exists_eq_el_mul_commuting (g : FiniteAdelicUnitaryGroup₃ k 𝔅) : ∃ h : FiniteAdelicUnitaryGroup₃ k 𝔅, g = el Z hw (Z.gl hw (prW w g.1)) * h ∧
    ∀ x, h * el Z hw x = el Z hw x * h := by
  set e := el Z hw (Z.gl hw (prW w g.1)) with he
  have hw1 : prW w (e⁻¹ * g).1 = 1 := by
    rw [Subgroup.coe_mul, map_mul, Subgroup.coe_inv, map_inv, gl_inj Z hw (el_component_eq_and_trivial_away Z hw hc _).1, inv_mul_cancel]
  have pm : ∀ (u : Pl k) (a b : FiniteAdelicUnitaryGroup₃ k 𝔅), prW u (a * b).1 = prW u a.1 * prW u b.1 := fun u a b => by
    rw [Subgroup.coe_mul, map_mul]
  refine ⟨e⁻¹ * g, by group, fun x => unitary_ext_of_components₂ Z (w := w) ?_ fun u h1 h2 => ?_⟩
  · rw [pm, pm w (el Z hw x), hw1, one_mul, mul_one]
  · rw [pm, pm u (el Z hw x), (el_component_eq_and_trivial_away Z hw hc x).2 u h1 h2, one_mul, mul_one]

theorem good_of_loc {M : Rp (FiniteAdelicUnitaryGroup₃ k 𝔅)} {N : Submodule ℂ M.Y} {σ : Rp (GLv (Fin (2 * n + 1)) w)}
    (hL : IsSplitLocalComponent₂ M N w (Z.pull hw σ)) : σ.Good := by
  obtain ⟨hs, ⟨hnt, hi⟩, -⟩ := hL
  let m : GLv (Fin (2 * n + 1)) w →* (LocalisedAlgebra 𝔅 w)ˣ := Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom
  have hm : ∀ x, Z.gl hw (m x) = x := fun x => Units.ext ((Z.ψ w hw).apply_symm_apply _)
  have hcont : Continuous m := by
    refine Units.continuous_map ?_
    exact IsModuleTopology.continuous_of_linearMap (Z.ψ w hw).symm.toLinearMap
  refine ⟨fun ξ => ?_, hnt, fun W hW => hi W fun g => hW _⟩
  have : {x | σ.π x ξ = ξ} = m ⁻¹' {g | (Z.pull hw σ).π g ξ = ξ} := by
    ext x
    show σ.π x ξ = ξ ↔ σ.π (Z.gl hw (m x)) ξ = ξ
    rw [hm]
  rw [this]
  exact (hs ξ).preimage hcont

theorem fix_span {M : Rp (FiniteAdelicUnitaryGroup₃ k 𝔅)} {N : Submodule ℂ M.Y} {σ : Rp (GLv (Fin (2 * n + 1)) w)}
    (hN : IsIrreducibleSubrepresentation M N) (hL : IsSplitLocalComponent₂ M N w (Z.pull hw σ)) {y : M.Y} (hy : y ∈ N)
    (hK : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), M.π (el Z hw x) y = y) :
    ∃ j : σ.Y →ₗ[ℂ] M.Y, (∀ x v, j (σ.π x v) = M.π (el Z hw x) (j v)) ∧
      y ∈ Submodule.span ℂ {z | ∃ h : FiniteAdelicUnitaryGroup₃ k 𝔅, (∀ x, h * el Z hw x = el Z hw x * h) ∧
        ∃ v, (∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), σ.π x v = v) ∧ z = M.π h (j v)} := by
  have hg := good_of_loc Z hw hc hL
  obtain ⟨hs, hi, j, j0, jN, jeq⟩ := hL
  change σ.Y →ₗ[ℂ] M.Y at j
  have jeq' : ∀ x v, j (σ.π x v) = M.π (el Z hw x) (j v) := fun x v => by
    have h : j (σ.π (Z.gl hw (prW w (el Z hw x).1)) v) = M.π (el Z hw x) (j v) :=
      jeq (el Z hw x) (el_component_eq_and_trivial_away Z hw hc x).2 v
    rwa [(el_component_eq_and_trivial_away Z hw hc x).1] at h
  refine ⟨j, jeq', ?_⟩
  set P : Set M.Y := {z | ∃ h : FiniteAdelicUnitaryGroup₃ k 𝔅, (∀ x, h * el Z hw x = el Z hw x * h) ∧ ∃ v, z = M.π h (j v)} with hP
  have Pst : ∀ g, ∀ z ∈ Submodule.span ℂ P, M.π g z ∈ Submodule.span ℂ P := by
    intro g z hz
    refine (Submodule.span_le (p := (Submodule.span ℂ P).comap (M.π g))).2 ?_ hz
    rintro _ ⟨h, hh, v, rfl⟩
    obtain ⟨h', e, hh'⟩ := exists_eq_el_mul_commuting Z hw hc (g * h)
    refine Submodule.subset_span ⟨h', hh', σ.π (Z.gl hw (prW w (g * h).1)) v, ?_⟩
    rw [jeq', ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hh', ← e]
  have Ple : Submodule.span ℂ P ≤ N := Submodule.span_le.2 (by
    rintro _ ⟨h, -, v, rfl⟩; exact hN.2.1 h _ (jN v))
  have Pne : Submodule.span ℂ P ≠ ⊥ := fun e => j0 (LinearMap.ext fun v => by
    have : M.π 1 (j v) ∈ Submodule.span ℂ P := Submodule.subset_span ⟨1, fun x => by rw [one_mul, mul_one], v, rfl⟩
    rw [e, Submodule.mem_bot, map_one, Module.End.one_apply] at this
    simpa using this)
  have PN := (hN.2.2 _ Ple Pst).resolve_left Pne
  rw [← PN, Submodule.mem_span_set'] at hy
  obtain ⟨r, c, z, rfl⟩ := hy
  choose h hh v hv using fun i => (z i).2
  have : CompactSpace (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) := UnitarySimilitudeShimura.HeckePolynomialTransfer.compactSpace_integralGL₃
  obtain ⟨Q, _, _, q, hq⟩ := DefiniteUnitaryGroup.avg (σ.π.comp (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))).subtype) (Finset.univ.image v) fun u _ =>
    (hg.1 u).preimage continuous_subtype_val
  have key : (Fintype.card Q : ℂ) • (∑ i, c i • (z i : M.Y)) = ∑ i, c i • M.π (h i) (j (∑ a, σ.π (q a).1 (v i))) := by
    have := Finset.sum_congr rfl (fun (a : Q) (_ : a ∈ Finset.univ) => hK (q a).1 (q a).2)
    simp only [map_sum, map_smul, hv] at this
    rw [Finset.sum_comm] at this
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at this
    simp only [hv]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [jeq', ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hh]
  refine (Submodule.smul_mem_iff _ (s := (Fintype.card Q : ℂ)) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 ?_
  rw [key]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h i, hh i, _, ?_, rfl⟩)
  exact fun x hx => hq (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i)) ⟨x, hx⟩

end el
end ArtinAllFieldsProofs.SphericalHeckeFrame
