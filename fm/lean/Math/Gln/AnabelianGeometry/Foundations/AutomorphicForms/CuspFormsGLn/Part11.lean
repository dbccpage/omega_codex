import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.Part04
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.SchurExistence
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem ne_zero_piecewise_of_update_ne_zero {W : Fam ka K k → Om} {S : Finset (P ka K)} {d g : Fam ka K k} (h : ∀ z ∈ S, ∀ g, W g ≠ 0 → W (Function.update g z (d z)) ≠ 0)
    (n : W g ≠ 0) : W (fun V => if V ∈ S then d V else g V) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using n
  | insert z T hz ih =>
    have := h z (by simp) _ (ih fun y hy => h y (by simp [hy]))
    convert this using 2
    funext U
    by_cases hU : U = z
    · subst hU; simp
    · simp [hU]

theorem formDeterminedByMirabolicWhittaker_of_lemmas : ShintaniFormulaPlacewise → Lo.IwasawaCartanDecomposition → G1 → WhittakerFunctionUniqueness₂ → FormDeterminedByMirabolicWhittaker := by
  intro sw iw g1 wu ka K Om _ _ _ _ gen K0 om ψ k fr sq S N φ W A pi hsq hpi E hW H g hg
  have ac := (adelic_group_properties_holds ka K Om gen K0 om ψ (k + 1) fr).2.1
  have rφ : ∀ h, IsInPrincipalCongruenceLevel N h → ∀ x, IsAdelicFamily x → φ (x * h) = 1 * φ x := fun h hh x hx => by
    have := E.1.2 x hx 1 trivial h hh
    rwa [show (cst 1 : Fam ka K (k + 1)) = 1 from rfl, one_mul, ← one_mul (φ x)] at this
  have rW : ∀ h, IsInPrincipalCongruenceLevel N h → ∀ x, W (x * h) = W x := fun h hh x => by
    rw [whittaker_mul_right_eq_mul wu fr hW (ad_of_forall_mem_Kx fun V => (hh V).1) (rφ h hh), one_mul]
  set t := tp pi (t0 k K0) with ht
  have step : ∀ z, z ∉ S → ∀ x, W x ≠ 0 → W (Function.update x z (t z)) ≠ 0 := fun z hz x nx e => by
    obtain ⟨-, ψv, fv, -⟩ := (g1 ka K Om gen K0 om ψ k fr).1 z _ (hpi z)
    obtain ⟨n, a, h, hh, hn, ex⟩ := (iw K z.1 (pi z) Om ψv (k + 1) fv (x z)).1
    obtain ⟨N0, A0, ei⟩ := E.2 z hz
    obtain ⟨s, hs, -⟩ := SymmetricFunctionAlgebra.schurFunctionExistsUnique_holds Om (k + 1) (A z) ei.1 A0
    have ax : IsAdelicFamily x := by_contra fun H => nx (hW.2.1 x H)
    have a' : IsAdelicFamily (Function.update x z (t z)) := by
      rw [← mul_inv_cancel_left (x z) (t z), update_mul_eq_update_mul_mulSingle₂, Function.update_eq_self]
      exact adelic_mul ax (adelic_mulSingle _ _)
    have s1 := sw ka K Om gen K0 om ψ k fr sq S N φ W A pi hsq hpi E hW z hz s hs _ (fun i => a i - t0 k K0 i z) a' (by simp [ht])
    have p : t z * Lo.pw (pi z) (fun i => a i - t0 k K0 i z) = Lo.pw (pi z) a := by
      rw [ht, tp, ← diagonalPower_add]; simp
    rw [e, mul_zero, ← update_mul_eq_update_mul_mulSingle₂, p] at s1
    have kn : IsInPrincipalCongruenceLevel N (Pi.mulSingle z h : Fam ka K (k + 1)) := fun V => by
      by_cases hV : V = z
      · subst hV; rw [N0, Pi.mulSingle_eq_same]; exact cong_zero_of_mem_Kx hh
      · rw [Pi.mulSingle_eq_of_ne hV]; exact cong_one₂ _ _
    apply nx
    rw [← Function.update_eq_self z x, ex, update_mul_eq_update_mul_mulSingle₂, rW _ kn, apply_update_unipotent_mul hW nx z n _ hn, s1, mul_zero]
  have key : ∀ x : Fam ka K (k + 1), (∀ z ∈ S, IsMirabolicMatrix (x z)) → W x = 0 := fun x mx => by_contra fun nx => by
    have ax : IsAdelicFamily x := by_contra fun H => nx (hW.2.1 x H)
    have fi : IsAdelicFamily (x⁻¹ * t) := adelic_mul (adelic_inv ax) (adelic_torus_power _ _)
    set T := (Set.Finite.toFinset fi).filter (· ∉ S) with hT
    refine ne_zero_piecewise_of_update_ne_zero (S := T) (d := t) (fun z hz => step z (Finset.mem_filter.1 hz).2) nx ?_
    rw [← rW (fun V => if V ∈ S ∨ V ∈ T then 1 else (x V)⁻¹ * t V) fun V => ?_]
    · refine H _ fun V => ?_
      by_cases hV : V ∈ S
      · have : V ∉ T := fun c => (Finset.mem_filter.1 c).2 hV
        simpa [hV, this] using mx V hV
      · by_cases hV' : V ∈ T <;> simp [hV, hV']
    · dsimp only
      split_ifs with hV
      · exact cong_one₂ _ _
      · rw [not_or] at hV
        rw [(E.2 V hV.1).1]
        refine cong_zero_of_mem_Kx (by_contra fun c => hV.2 ?_)
        exact Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset fi).2 c, hV.1⟩
  obtain ⟨γ, hγ⟩ := ((g1 ka K Om gen K0 om ψ (k + 1) fr).2 S).2 g (S.sup fun z => (N z).toNat)
  have kn : IsInPrincipalCongruenceLevel N (fun V => if V ∈ S then (γ * g V)⁻¹ else 1) := fun V => by
    dsimp only
    split_ifs with hV
    · have l : (N V).toNat ≤ S.sup fun z => (N z).toNat := Finset.le_sup (f := fun z => (N z).toNat) hV
      refine cong_inv₂ (cong_of_cong_add (b := (S.sup fun z => (N z).toNat : ℕ) - N V) (E.1.1 V) (by omega) ?_)
      rw [add_sub_cancel]; exact hγ V hV
    · exact cong_one₂ _ _
  rw [← E.1.2 g hg γ trivial _ kn, (hW.2.2 _ (adelic_mul (adelic_mul (ac γ).1 hg) (ad_of_forall_mem_Kx fun V => (kn V).1))).2]
  refine finsum_eq_zero_of_forall_eq_zero fun c => finsum_eq_if.trans (ite_eq_right_iff.2 fun hc => key _ fun z hz => ?_)
  simp only [Pi.mul_apply, cst, if_pos hz, mul_inv_cancel, mul_one]
  exact mir_iff_mem_mirabolicSubgroup.2 (inv_mem (mir_iff_mem_mirabolicSubgroup.1 hc))
end PadicSections.G.FunctionFieldLanglands.B2
