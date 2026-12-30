import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.ArtinStatement
import Gln.GaussianModel.FiniteCovers.Assembly.CoverTheorems
import Gln.GaussianModel.FiniteCovers.Assembly.ArtinRepresentations

open Filter Matrix

namespace GeneralLinearForms.Link.I
open RamanujanSelberg LanglandsGroupStatements

variable {K : Type} [Field K] [NumberField K]

theorem polynomial_eq (α : Pl K → Multiset ℂ) (v : Pl K) : FiniteCoverTheory.Statement.polynomial α 0 v = pol (α v) := by
  simp [FiniteCoverTheory.Statement.polynomial, pol]

theorem isArtin {α : Pl K → Multiset ℂ} {d : ℕ} (h : FiniteCoverTheory.Statement.IsArtin α d) : IsArtin α d :=
  let ⟨r, f, e⟩ := h; ⟨r, f, e.mono fun v e => polynomial_eq α v ▸ e⟩

theorem galois {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
    {ι : QuaternionForms.WeilReal →ₜ* Z.carrier} (hE : LanglandsGroupTheory.Equipped L) (hA : LanglandsGroupTheory.IsAbsolute N) (hι : FiniteCoverTheory.IsInfinite N ι) (Λ : LanglandsGroupTheory.Labels N K)
    (d : ℕ) (r : Param (GaloisGroup K) d) (hr : (Set.range r).Finite) :
    ∃ α, LanglandsGroupTheory.Represents Θ α ∧ ∀ᶠ v in cofinite, HasPolynomial (fun σ => Unitary.toUnits (r σ)) v (pol (α v)) := by
  obtain ⟨k, _, ⟨e⟩⟩ := FiniteCoverTheory.Join.exists_subfield K
  obtain ⟨L', _, _, _, _, S, Λ', n, -, m, -⟩ := FiniteCoverTheory.Join.exists_moved hE hA hι Λ e
  obtain ⟨g, hg⟩ := FiniteCoverTheory.Join.exists_identifies e
  let r' : Param k.fixingSubgroup d := ⟨r.toMonoidHom.comp g.symm.toMonoidHom, r.continuous.comp g.symm.continuous⟩
  obtain ⟨U, hU, eU⟩ := isOpen_induced_iff.1 (FiniteCoverTheory.Join.isOpen_ker r' (hr.subset fun _ ⟨x, h⟩ => ⟨g.symm x, h⟩))
  have h1 : (1 : GaussianFoundations.Motives.GalQ) ∈ U := (Set.ext_iff.1 eU 1).2 (map_one r')
  obtain ⟨α, hα⟩ := FiniteCoverTheory.Join.exists_eigenvalues (Λ := Λ') (r'.comp (FiniteCoverTheory.Join.toGalois n))
  refine ⟨α, ⟨Z, N, _, LanglandsGroupTheory.Labels.Represents.comap ⟨d, _, hα⟩ m Function.surjective_id⟩, ?_⟩
  have h : ∀ᶠ v in cofinite, ∃ u, Λ'.IsFrob v u ∧ FiniteCoverTheory.Statement.HasPolynomial ((Unitary.toUnits.comp r'.toMonoidHom) ∘ g) v (r' (FiniteCoverTheory.Join.toGalois n u)).val.charpoly :=
   Maass.Legs.eventually_primesAbove.1 (((FiniteCoverTheory.Join.eventually_hasPolynomial n hg (Unitary.toUnits.comp r'.toMonoidHom)).and
    (FiniteCoverTheory.Join.eventually_inertia (hU.mem_nhds h1))).mono fun p ⟨h, i⟩ v hv =>
      let ⟨_, u, _, _, a⟩ := h (fun σ hσ => (congrArg Unitary.toUnits ((Set.ext_iff.1 eU σ).1 (i hσ))).trans (map_one _)) v hv
      ⟨u, a⟩)
  filter_upwards [h, hα] with v ⟨u, hu, h⟩ hα
  have e1 : (Unitary.toUnits.comp r'.toMonoidHom) ∘ g = fun σ => Unitary.toUnits (r σ) :=
    funext fun σ => congrArg (fun x => Unitary.toUnits (r x)) (g.symm_apply_apply σ)
  rw [← polynomial_eq, ← FiniteCoverTheory.Join.polynomial_zero (hα u hu), ← e1]
  exact h

end GeneralLinearForms.Link.I
