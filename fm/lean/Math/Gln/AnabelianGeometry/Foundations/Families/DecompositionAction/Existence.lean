import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DecompositionAction.FrobeniusPowers

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionCurveAction

open B HR FamCut FiniteSubfieldExponents FiniteOrbitPowers DecompositionFixesFiniteField RestrictedFrobeniusPowers FrobeniusDatumAction

variable {p l n g : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K} {c : Fin n → π.ker} {u : ValuationSubring (HE.Cl K)}

theorem main [hp : Fact p.Prime] [CharP (HE.Cl K) p] (D : Dat p l n g π c u) : ∃ tr, IsDecompositionActionOnCurve D tr := by
  have hd : 1 ≤ D.d := D.hFr.1
  obtain ⟨_, h2, h3, h4, h5, _⟩ := D.hF
  obtain ⟨φ, hφ⟩ := restr D.ph h2 h3
  have hP := exists_iterate_eq_self_of_finite_orbit₄ D.ph φ hφ h5
  have hk : ∀ x : kF (K := K) p, φ (algebraMap _ D.L x) = algebraMap _ D.L (x ^ (p ^ D.d)) := by
    intro x
    apply (algebraMap D.L (twT (kF (K := K) p) D.L D.A l (Set.range D.S))).injective
    rw [← hφ, h4, map_pow, map_pow]
  have hex : ∀ h : HE.GK K, HE.act h u = u → ∀ N, 1 ≤ N → ∃ a, IsFrobeniusPowerOnFiniteSubfield p D.d (sg h) N a :=
    fun h hh N hN => ex (sg h) hd hN (fun x hx => fix u hp.out D.hD h hh x hx)
  have hJ : ∀ (h : HE.GK K) (hh : HE.act h u = u), ∀ N M, 1 ≤ N → 1 ≤ M → N ∣ M →
      ChosenEndomorphismExponent p D.d (sg h) M % N = ChosenEndomorphismExponent p D.d (sg h) N % N :=
    fun h hh N M hN hM hNM => compat hd hN hNM (pw_Jf_of_exists (hex h hh M hM)) (pw_Jf_of_exists (hex h hh N hN))
  have hS : ∀ i m (z : D.L), (⇑φ)^[m] z ∈ (D.S i).1 ↔ z ∈ (D.S i).1 := by
    intro i m
    induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [Function.iterate_succ_apply', keep D.S D.ph D.hK φ hφ i, ih]
  refine ⟨fun h hh => trE φ hP (hJ h hh), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h h' hh hh' hm x
    obtain ⟨hM, hx⟩ := per_spec φ hP x
    have hy := iter_per φ hx (ChosenEndomorphismExponent p D.d (sg h') (per φ hP x))
    show trE φ hP (hJ (h * h') hm) x = trE φ hP (hJ h hh) (trE φ hP (hJ h' hh') x)
    rw [orbitwisePowerEquiv_eq_iterate φ hP (hJ h' hh') hM hx, orbitwisePowerEquiv_eq_iterate φ hP (hJ h hh) hM hy, orbitwisePowerEquiv_eq_iterate φ hP (hJ _ hm) hM hx,
      ← Function.iterate_add_apply]
    apply iter_cong φ hx
    have hc := comp (pw_Jf_of_exists (hex h hh _ hM)) (pw_Jf_of_exists (hex h' hh' _ hM))
    exact endomorphism_exponent_mod_unique hd hM (pw_Jf_of_exists (hex _ hm _ hM)) (fun y hy' => hc y hy')
  · intro h hh x y hxy
    obtain ⟨hM, hz⟩ := per_spec φ hP (algebraMap _ D.L x)
    show trE φ hP (hJ h hh) _ = _
    rw [orbitwisePowerEquiv_eq_iterate φ hP (hJ h hh) hM hz, iterate_on_constants φ hk]
    rw [iterate_on_constants φ hk] at hz
    have hx1 := (algebraMap (kF (K := K) p) D.L).injective hz
    have hx2 : (x : HE.Cl K) ^ (p ^ (D.d * per φ hP (algebraMap _ D.L x))) = x := by
      have := congrArg Subtype.val hx1
      simpa using this
    have hs := pw_Jf_of_exists (hex h hh _ hM) x hx2
    congr 1
    apply Subtype.ext
    rw [hxy, ← galoisRingHom_apply, hs]
    simp
  · intro h hh hI x
    obtain ⟨hM, hx⟩ := per_spec φ hP x
    show trE φ hP (hJ h hh) x = x
    rw [orbitwisePowerEquiv_eq_iterate φ hP (hJ h hh) hM hx]
    exact iter_cong φ hx (endomorphism_exponent_mod_unique hd hM (pw_Jf_of_exists (hex h hh _ hM)) (zero (inertia_fixes_finite_subfield hd hM h hI.2)))
  · intro h hh i
    ext y
    rw [ValuationSubring.mem_comap]
    show (trE φ hP (hJ h hh)).symm y ∈ (D.S i).1 ↔ y ∈ (D.S i).1
    obtain ⟨hM, hx⟩ := per_spec φ hP ((trE φ hP (hJ h hh)).symm y)
    have hz := RingEquiv.apply_symm_apply (trE φ hP (hJ h hh)) y
    conv_rhs => rw [← hz]
    rw [orbitwisePowerEquiv_eq_iterate φ hP (hJ h hh) hM hx, hS]
  · intro h hh x
    exact finite_orbit_orbitwisePowerEquiv φ hP (hJ h hh) x
  · intro h hh hF x
    obtain ⟨hM, hx⟩ := per_spec φ hP x
    show D.ph (algebraMap D.L _ x) = algebraMap D.L _ (trE φ hP (hJ h hh) x)
    rw [orbitwisePowerEquiv_eq_iterate φ hP (hJ h hh) hM hx, hφ]
    congr 1
    exact (iter_cong φ hx (endomorphism_exponent_mod_unique hd hM (pw_Jf_of_exists (hex h hh _ hM)) (one (frobenius_acts_as_pow_on_finite_subfield hd hM h hF.2.2)))).symm
  · intro x
    obtain ⟨hM, hx⟩ := per_spec φ hP x
    set Z : Set (HE.Cl K) := {y | y ^ (p ^ (D.d * per φ hP x)) = y} with hZ
    have hZf : Z.Finite := fin_roots (two_le hd hM)
    have : Finite Z := hZf.to_subtype
    have hFD : FiniteDimensional K (IntermediateField.adjoin K Z) :=
      IntermediateField.finiteDimensional_adjoin (fun y _ => Algebra.IsIntegral.isIntegral y)
    refine ⟨(IntermediateField.adjoin K Z).fixingSubgroup,
      IntermediateField.fixingSubgroup_isOpen _, fun h hh hN => ?_⟩
    have hfx : ∀ y : HE.Cl K, y ^ (p ^ (D.d * per φ hP x)) = y → sg h y = y := fun y hy =>
      (IntermediateField.mem_fixingSubgroup_iff _ h).1 hN y (IntermediateField.subset_adjoin K Z hy)
    show trE φ hP (hJ h hh) x = x
    rw [orbitwisePowerEquiv_eq_iterate φ hP (hJ h hh) hM hx]
    exact iter_cong φ hx (endomorphism_exponent_mod_unique hd hM (pw_Jf_of_exists (hex h hh _ hM)) (zero hfx))

end DecompositionCurveAction
end G
end PadicSections
