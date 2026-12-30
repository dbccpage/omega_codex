import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.BoundaryLeadingForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Places
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open Filter Function Chars
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) [NormedAlgebra ℚ_[p] C]
  {κ G : Type} [Fintype κ] [DecidableEq κ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] {L : LimitField p} {S T : Set (Place p)}

theorem goodElt_frob (le : L ≤ D.K) {w : Place p} {φ} (g : D.Good w) (f : w.IsFrob L φ) : D.IsNontrivialInGamma φ := by
  obtain ⟨ψ, h⟩ := w.exists_isFrob D.K
  obtain ⟨r, e⟩ : w.resDeg D.K ∣ w.resDeg L := by apply Place.resDeg_dvd; exact le
  have r₀ : r ≠ 0 := right_ne_zero_of_mul (e ▸ (w.resDeg_pos L).ne')
  obtain ⟨m, n⟩ := (D.goodElt_pow h.1 r₀).2 ((D.good_iff g.1 h).1 g)
  have : D.toΓ ((⟨_, m⟩ : D.GK)⁻¹ * ⟨φ, le f.1⟩) = 1 := toTor_inertia g.1 (by exact (Place.Aux.of_le h f le e).1)
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact ⟨le f.1, this ▸ n⟩

theorem exists_eval_ne (hι : IsPoint ι) (inj : Injective ι) {g : G} (n : g ≠ 1) {H : Polynomial C} (h : H ≠ 0) : ∃ χ : Chars G C, H.eval (χ g : C) ≠ 0 := by
  by_contra! z
  have := isDomain_holAlg G C
  let x : holAlg G C C := ⟨fun χ => χ g, Hol.apply g⟩
  have i : IsIntegral C x := IsAlgebraic.isIntegral ⟨H, h, Subtype.ext (funext fun χ =>
    (Polynomial.aeval_algHom_apply ((Pi.evalAlgHom C (fun _ => C) χ).comp (holAlg G C C).val) x H).symm.trans (z χ))⟩
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one C x (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible i))
  have one (χ : Chars G C) : (χ g : C) = 1 := (congrArg (·.1 χ) e).symm.trans (congrArg (·.1 1) e)
  have := IsFiniteZpModule.isTopologicalGroup (p := p) (G := G)
  refine n (Iwasawa.of_injective (A := O.WW) (sub_eq_zero.1 (hι.eq_zero (C := C) inj 1 fun ξ _ => (map_sub (hι.evHom (1 * ξ)) _ _).trans ?_)))
  exact sub_eq_zero.2 (((ev_of ι g _).trans (by simp [one])).trans (ev_of ι 1 _).symm)

variable [D.B.Over L.toSubgroup] [lv : Fact (IsLevel L.toSubgroup S)] [lT : Fact (IsLevel L.toSubgroup T)] (ok : P.Ok L.toSubgroup)

theorem map_toCl' (le : S ⊆ T) (g : L.toSubgroup) : Cl.map le_rfl le (toCl _ _ g) = toCl _ S g := congrArg (toCl _ S) (Subtype.ext (by simp))

theorem blk_map (le : S ⊆ T) (χ : Chars (Cl L.toSubgroup S) C) : P.blk ok false (χ.comp (Cl.map le_rfl le)) = P.blk ok false χ := by
  have this (v u) : Cl.map le_rfl le (Multivectors.localToClassGroup D.B L T v u) = Multivectors.localToClassGroup D.B L S v u := by rw [D.B.comp_apply, D.B.comp_apply, map_toCl']
  ext v i u; simp [Multivectors.blk, this]

end ArtinSoluble.L.Purity₂.Tr
