import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Functoriality

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr)
open QuaternionForms (WeilGroup)

theorem s_place : St_place := by
  intro K _ _ M L _ _ Θ N Λ c gal hc hF hg v
  have fd := Twisted.liftingCondition M
  have lr (p) := ((fd.rules K).2.2.2 p).1
  have up {p : Nat.Primes} {t : K →+* PadicAlgCl p} {x g} (a : M.DefinesPadicEmbedding x t) (m : g ∈ CompletionLanglandsSubgroup t) : ∃ u : Λ.group, u.1 = x⁻¹ * M.j p g * x :=
    ⟨c.symm ⟨_, ((lr p).mem x t g a).2 m⟩, by rw [← hc, c.apply_symm_apply]⟩
  obtain ⟨p, t, pl⟩ := (fd.named K).1 v
  obtain ⟨x, hx⟩ := (lr p).ex t
  obtain ⟨g, m, dg⟩ := (((fd.named K).2 p t).2 v pl).1.2
  obtain ⟨w, hw⟩ := up hx m
  refine ⟨{u | ∃ (p : Nat.Primes) (t : K →+* PadicAlgCl p) (x : _) (g : LG p), PlaceOf t v ∧ M.DefinesPadicEmbedding x t ∧ WeilGroup.deg g.1 = 0 ∧ u.1 = x⁻¹ * M.j p g * x}, w, fun d ρ a Y b cor hY sat => ?_, fun E _ _ _ _ j e fix Q σ hQ fr => ?_⟩
  · have ch := ModelCorollaries.Statement.isChar_mat (ρ.comp (c.symm : M.H K →ₜ* Λ.group))
    let φ : C(M.H K, ℂ) := ⟨fun u => (ρ (c.symm u)).1.trace, ch.continuous⟩
    have tr : M.Tr φ a := ⟨⟨d, ch⟩, (LFunctionPoles₂.corresponds_iff.1 cor).mono fun v k u f i => by
      rw [← k (c.symm u) ((hF _ _).2 (by simpa using f)), ← map_pow]; rfl⟩
    have key {p : Nat.Primes} {t : K →+* PadicAlgCl p} {x g} {u : Λ.group} (i : ℕ) (pl : PlaceOf t v) (hx : M.DefinesPadicEmbedding x t) (dg : WeilGroup.deg g.1 = primeDegreeK v * i)
        (hu : u.1 = x⁻¹ * M.j p g * x) : (ρ u).1.trace = FunctorialLifts₂.ps i b := by
      rw [← hc] at hu
      rw [← fd.good K Y a hY p t v b pl sat g (((lr p).mem x t g hx).1 (hu ▸ (c u).2)) i dg, fd.well K φ a tr, (lr p).eq x t φ g hx fun u w => by
        simp only [φ, ContinuousMap.coe_mk, map_mul, map_inv, LFunctionPoles₂.trace_eq_sum, ST.roots_conj'], ← hu]
      rw [Automorphic.Curve.extend, dite_eq_left (c u).2]
      exact congrArg (fun u => (ρ u).1.trace) (c.symm_apply_apply u).symm
    have pw (i : ℕ) : (ρ w ^ i).1.trace = FunctorialLifts₂.ps i b := by
      rw [← map_pow]
      exact key (g := g ^ i) i pl hx (by simp [QuaternionForms.Local.Fields.deg_pow, dg, mul_comm]) (by simpa [hw] using conj_pow (a := x⁻¹) (b := M.j p g) (i := i))
    refine ⟨?_, Mod.ps_inj fun i => (uni_pow _ i).trans (pw i)⟩
    rintro u ⟨p, t, x, g, pl, hx, dg, hu⟩
    exact ST.eq_one_of_trace _ (by rw [key 0 pl hx (by simpa using dg) hu, ← pw]; simp)
  · obtain ⟨p, t, pl⟩ := (fd.named E).1 Q
    obtain ⟨ι, hι⟩ : ∃ ι : Qbar →+* PadicAlgCl p, ∀ y, ι (j y) = t y := by
      let := j.toAlgebra
      let := t.toAlgebra
      have : Algebra.IsAlgebraic E Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
      let ι : Qbar →ₐ[E] PadicAlgCl p := IsAlgClosed.lift
      exact ⟨ι, ι.commutes⟩
    obtain ⟨x, hx⟩ := (lr p).all ι
    obtain ⟨pl', -, h⟩ := Twisted.s_dec K E p t Q pl
    obtain ⟨g, dg, li⟩ := (h σ 0).1 fr
    have a : M.DefinesPadicEmbedding x (t.comp (algebraMap K E)) := fun y => by rw [hx, ← e]; exact hι _
    obtain ⟨u, hu⟩ := up (g := g) a (Subgroup.mem_iInf.2 fun y => (li _).symm.trans (congrArg t (σ.commutes y)))
    ext y
    have := fix u ⟨p, _, x, g, hQ ▸ pl', a, dg, hu⟩ y
    rw [hg, hu, map_mul, map_mul, map_inv, mul_assoc, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply] at this
    refine t.injective ?_
    rw [li, ← hι, ← hx, ← M.usual, this, hx, hι]; rfl

end GeneralLinearForms.Link.SatoTateComponents
