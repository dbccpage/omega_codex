import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Library
open ProPGrothendieck ProPGrothendieck.HyperbolicCurves ProPGrothendieck.PadicSimpsonCocycles

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {t : Character p Q}

def point (ht : IsOpen (t.ker : Set Q)) : CharacterSpace₂ p (⊤ : Subgroup Q) :=
  ⟨fun u => algebraMap (PadicAlgCl p) ℂ_[p] (t u),
    ⟨((continuous_algebraMap _ _).comp (Units.continuous_val.comp (continuous_of_continuousAt_one t
      (Filter.EventuallyEq.continuousAt (y := 1) (ht.mem_nhds t.ker.one_mem))))).continuousOn,
      continuousOn_const, by simp only [map_one, Units.val_one],
      fun a _ b _ => ⟨by simp only [map_mul, Units.val_mul], by simp⟩⟩, fun _ h => (h trivial).elim⟩

theorem point_apply (ht : IsOpen (t.ker : Set Q)) (u : Q) :
    (point ht).1 u = algebraMap (PadicAlgCl p) ℂ_[p] (t u) := rfl

theorem point_eq_one (ht : IsOpen (t.ker : Set Q)) {u : Q} : (point ht).1 u = 1 ↔ t u = 1 := by
  rw [point_apply, map_eq_one_iff _ (RingHom.injective _), Units.val_eq_one]

theorem isCocycle_iff (ht : IsOpen (t.ker : Set Q)) {c : Q → ℂ_[p]} : IsCocycle t c ↔ NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (point ht).1 c :=
  have h := (point ht).2.1
  ⟨fun hc => ⟨h.1, hc.1.continuousOn, h.2.2.1, fun a ha b hb => ⟨(h.2.2.2 a ha b hb).1, hc.2 a b⟩⟩,
    fun hc => ⟨continuousOn_univ.1 hc.2.1, fun a b => (hc.2.2.2 a trivial b trivial).2⟩⟩

omit [IsTopologicalGroup Q] in
theorem apply_commutator {c : Q → ℂ_[p]} (hc : IsCocycle t c) (a b : Q) : c (a * b * a⁻¹ * b⁻¹) =
    (algebraMap (PadicAlgCl p) ℂ_[p] (t a) - 1) * c b - (algebraMap (PadicAlgCl p) ℂ_[p] (t b) - 1) * c a := by
  have h := hc.2 (a * b * a⁻¹ * b⁻¹) (b * a)
  rw [show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group, show t (a * b * a⁻¹ * b⁻¹) = 1 by simp, Units.val_one,
    map_one, hc.2 a b, hc.2 b a] at h
  linear_combination -h

theorem exists_point_eq {ζ : CharacterSpace₂ p (⊤ : Subgroup Q)} (torsion : Tr ζ) :
    ∃ (t : Character p Q) (ht : IsOpen (t.ker : Set Q)), point ht = ζ := by
  obtain ⟨m, hm⟩ := torsion
  obtain ⟨ε, hε⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ m)
  have inj := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  choose i lt hi using fun u => (hε.map_of_injective inj).eq_pow_of_pow_eq_one (hm u trivial)
  simp only [← map_pow] at hi
  let f : Q →* PadicAlgCl p := ⟨⟨fun u => ε ^ i u, inj (by rw [hi, map_one, ζ.2.1.2.2.1])⟩,
    fun a b => inj (by simp only [map_mul, hi, (ζ.2.1.2.2.2 a trivial b trivial).1])⟩
  have finite : (Set.range ζ.1).Finite :=
    ((Set.finite_Iio (p ^ m)).image fun j => algebraMap (PadicAlgCl p) ℂ_[p] (ε ^ j)).subset
      (Set.range_subset_iff.2 fun u => ⟨_, lt u, hi u⟩)
  refine ⟨f.toHomUnits, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, Subtype.ext (funext hi)⟩
  filter_upwards [((finite.inter_of_left {1}ᶜ).isClosed.preimage
    (continuousOn_univ.1 ζ.2.1.1)).isOpen_compl.mem_nhds fun h => h.2 ζ.2.1.2.2.1] with u hu
  exact Units.ext (inj ((hi u).trans ((not_not.1 fun h => hu ⟨⟨u, rfl⟩, h⟩).trans (map_one _).symm)))

theorem dense_closure_basis [CompactSpace Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q}
    (free : HyperbolicCurves.Fr p ⊤ x) : Dense (Subgroup.closure (Set.range x) : Set Q) := fun u =>
  e1_gen free ((Subgroup.closure (Set.range x)).topologicalClosure.subgroupOf ⊤)
    (isClosed_closure.preimage continuous_subtype_val)
    (fun i _ h => subset_closure (Subgroup.subset_closure ⟨i, h.symm⟩)) ⟨u, trivial⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Library
