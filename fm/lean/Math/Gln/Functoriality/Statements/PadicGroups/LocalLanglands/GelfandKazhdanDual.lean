import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GelfandKazhdanLemma
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.LinkedSegments
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
open NumberField MeasureTheory Matrix LocalCorrespondence LocalCorrespondence.LF
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCorrespondence
namespace GelfandKazhdanDual
open SymplecticTransfer LocalHarmonicAnalysis.WeilRepresentationPresentation
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL.Ld (gm pull pψ)
open AutomorphicRepresentationsGL.Red (th)
variable {x : LF} {n : ℕ}
theorem dual_iso_transposeInverse_of_generic_point {pt : Pt} {ψ : AddChar pt.K Circle} (G : GoodPsi pt ψ) {ρ ρ' : Rp (GLv (Fin n) pt.v)} (g : ρ.Good)
    (g' : ρ'.Good) (d : AutomorphicRepresentationsGL.IsDual ρ ρ') (a : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π) : AutomorphicRepresentationsGL.IsIsomorphicRep (th ρ) ρ' := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have u := LocalHarmonicAnalysis.ClassTwistDual.isDualClass_of_isDual g g' d
  have a' := (LocalHarmonicAnalysis.LinkedSegments.generic_iff_isGenericClass g').2 (LocalHarmonicAnalysis.ClassTwistDual.IsDualClass₂.gp H u ((LocalHarmonicAnalysis.LinkedSegments.generic_iff_isGenericClass g).1 a))
  exact LocalHarmonicAnalysis.DescendingProductExponents.gelfand_kazhdan_of_generic_pair G g g' d a a'
theorem dual_iso_transposeInverse_of_generic {ρ ρ' : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (g' : ρ'.Good) (d : AutomorphicRepresentationsGL.IsDual ρ ρ')
    {ψ : AddChar x.K Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1) (a : AutomorphicRepresentationsGL.Generic ρ ψ) : AutomorphicRepresentationsGL.IsIsomorphicRep (th ρ) ρ' := by
  obtain ⟨pt, c, tp⟩ := LocalFieldPointExistence.ex_pt x
  have G : GoodPsi pt (pψ c ψ) := ⟨hc.comp tp.cont, fun h => h1 (AddChar.ext _ _ fun b => by
    have := DFunLike.congr_fun h (c.symm b)
    simpa [pψ] using this)⟩
  have a' : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.IsGenericRepresentation (pψ c ψ) (pull c ρ).π := by
    obtain ⟨W, hW, h0⟩ := a
    refine AutomorphicRepresentationsGL.Red.gen_iff.1 ⟨_, (AutomorphicRepresentationsGL.Ld.whittakerModel_pullback (c := c) ρ ψ).symm ▸ Set.mem_image_of_mem _ hW, fun k => h0 (funext fun b => ?_)⟩
    obtain ⟨b, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := c) b
    exact congrFun k b
  obtain ⟨B, b0, hB⟩ := d
  obtain ⟨e, he⟩ := dual_iso_transposeInverse_of_generic_point G (tp.good g) (tp.good g') ⟨B, b0, fun k y y' => hB _ y y'⟩ a'
  refine ⟨e, fun k y => ?_⟩
  obtain ⟨k, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := c) k
  have := he k y
  rw [AutomorphicRepresentationsGL.Red.th_pi] at this ⊢
  have m : gm c (starGL k) = starGL (gm c k) := map_starGL _ _
  have t : (pull c ρ).π (starGL k) = ρ.π (starGL (gm c k)) := by rw [← m]; rfl
  rw [t] at this
  exact this
theorem whittaker_mem_of_iso {ρ ρ' : Rp (GLv (Fin n) x.v)} (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {ψ : AddChar x.K Circle} {W} (h : W ∈ AutomorphicRepresentationsGL.Wh ρ ψ) :
    W ∈ AutomorphicRepresentationsGL.Wh ρ' ψ := by
  obtain ⟨e, he⟩ := e
  obtain ⟨Λ, a, y, rfl⟩ := h
  refine ⟨Λ ∘ₗ e.symm.toLinearMap, fun u hu b => ?_, e y, funext fun g => ?_⟩
  · obtain ⟨b, rfl⟩ := e.surjective b
    simpa [← he] using a u hu b
  · simp [← he]
theorem whittaker_rightTranslate_mem₂ {ρ : Rp (GLv (Fin n) x.v)} {ψ : AddChar x.K Circle} {W} (h : W ∈ AutomorphicRepresentationsGL.Wh ρ ψ) (k : GLv (Fin n) x.v) :
    rt k W ∈ AutomorphicRepresentationsGL.Wh ρ ψ := by
  obtain ⟨Λ, a, y, rfl⟩ := h
  exact ⟨Λ, a, ρ.π k y, funext fun g => by simp [rt]⟩
theorem zero_mem_whittaker (ρ : Rp (GLv (Fin n) x.v)) (ψ : AddChar x.K Circle) : (0 : GLv (Fin n) x.v → ℂ) ∈ AutomorphicRepresentationsGL.Wh ρ ψ :=
  ⟨0, fun u _ y => by simp, 0, rfl⟩
theorem ev_val (W : x.G n → ℂ) (g : x.G n) : ev W g.val = W g := by
  have h : g.val.det ≠ 0 := g.det_ne_zero
  rw [ev, dif_pos h]
  exact congrArg W (Units.ext rfl)
theorem tilde_eq (W : x.G n → ℂ) : tilde W = AutomorphicRepresentationsGL.tilde W := by
  funext g
  have hu : IsUnit (g⁻¹).valᵀ := (isUnit_transpose _).2 g⁻¹.isUnit
  have e : (g⁻¹).valᵀ.submatrix Fin.rev id = (Jn n _ * AutomorphicRepresentationsGL.toGL (g⁻¹).valᵀ : x.G n).val := by
    rw [Units.val_mul, AutomorphicRepresentationsGL.Ld.tv hu]
    ext i j
    simp [Matrix.mul_apply, Jn_val]
  rw [tilde, e, ev_val]
  rfl
theorem exists_partialLongWeylTranslate_eq_rightTranslate (m : ℕ) (hm : m < n) : ∃ k : x.G n, ∀ W : x.G n → ℂ, partialLongWeylTranslate m W = rt k W := by
  let e : Fin n → Fin n := fun a => if h : a.val < m then a else ⟨n + m - 1 - a, by omega⟩
  have he : ∀ a, e (e a) = a := fun a => by
    by_cases h : a.val < m
    · simp [e, h]
    · have : ¬ n + m - 1 - a.val < m := by omega
      simp only [e, h, dite_false, this]
      exact Fin.ext (by simp; omega)
  let A : Matrix (Fin n) (Fin n) x.K := of fun a b =>
    if a.val < m then (if a = b then 1 else 0) else if a.val + b.val + 1 = n + m then 1 else 0
  have hA : ∀ a b, A a b = if b = e a then 1 else 0 := fun a b => by
    by_cases h : a.val < m
    · simp [A, e, h, eq_comm]
    · have e1 : A a b = if a.val + b.val + 1 = n + m then 1 else 0 := by simp [A, h]
      have e2 : e a = ⟨n + m - 1 - a, by omega⟩ := dif_neg h
      rw [e1, e2]
      exact if_congr (by rw [Fin.ext_iff]; simp only []; omega) rfl rfl
  have hAA : A * A = 1 := by
    ext a c
    rw [Matrix.mul_apply]
    simp only [hA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, he, Matrix.one_apply]
    simp [eq_comm]
  obtain ⟨k, hk⟩ : ∃ k : x.G n, k.val = A := ⟨⟨A, A, hAA, hAA⟩, rfl⟩
  refine ⟨k, fun W => funext fun g => ?_⟩
  have := ev_val W (g * k)
  rw [Units.val_mul, hk] at this
  exact this
theorem four (D : Ms x) n (φ : (Fin n → x.K) → ℂ) (lc : IsLocallyConstant φ) (cs : HasCompactSupport φ) :
    IsLocallyConstant (hat D φ) ∧ HasCompactSupport (hat D φ) ∧ Integrable φ (Measure.pi fun _ => D.dx) ∧
      ∀ b, hat D (hat D φ) b = φ (-b) := by
  obtain ⟨k, a, b⟩ := exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  have h : Cond (F := x.F) (v := x.v) D.ψ k := ⟨a, b⟩
  have hh : ∀ f : SchwartzBruhatSpace n x.v, hat D f.1 = (((AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n : ℝ) : ℂ) • Cond.W h f).1 := fun f => by
    rw [(jacquet_piatetskiShapiro_first_statement x D).2]
    rfl
  let Φ : SchwartzBruhatSpace n x.v := ⟨φ, lc, cs⟩
  have e1 := hh Φ
  have e0 : hat D φ = (((AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n : ℝ) : ℂ) • Cond.W h Φ).1 := e1
  have := D.haar
  have hs := (((AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n : ℝ) : ℂ) • Cond.W h Φ).2
  refine ⟨e0 ▸ hs.1, e0 ▸ hs.2, lc.continuous.integrable_of_hasCompactSupport cs, fun c => ?_⟩
  rw [e0, hh]
  have e2 := congrArg (fun T : Module.End ℂ (SchwartzBruhatSpace n x.v) => (T Φ).1 c) (Cond.WW h)
  simp only [Module.End.mul_apply] at e2
  have e3 : (((AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n : ℝ) : ℂ) • Cond.W h (((AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n : ℝ) : ℂ) • Cond.W h Φ)).1 c =
      ((AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n : ℝ) : ℂ) * (((AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n : ℝ) : ℂ) * (Cond.W h (Cond.W h Φ)).1 c) := by
    rw [map_smul]
    rfl
  have e4 : (Cond.W h (Cond.W h Φ)).1 c = ((qv x.v ^ ((n : ℤ) * k) : ℝ) : ℂ) * φ (-c) := by
    refine e2.trans ?_
    have e5 : c ᵥ* (dg fun _ : Fin n => (-1 : (AdelicSymplecticBasics.Fv x.F x.v)ˣ) : GL (Fin n) (AdelicSymplecticBasics.Fv x.F x.v)).val = -c := by
      funext i
      simp [dg, vecMul_diagonal]
    show _ * Φ.1 (c ᵥ* (dg fun _ : Fin n => (-1 : (AdelicSymplecticBasics.Fv x.F x.v)ˣ) : GL (Fin n) (AdelicSymplecticBasics.Fv x.F x.v)).val) = _
    rw [e5]
  have e6 : AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n * (AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n * qv x.v ^ ((n : ℤ) * k)) = 1 := by
    have e7 := LocalHarmonicAnalysis.RankinSelbergGammaFactors.selfDualVolume_sq_mul_zpow h
    have e8 : qv x.v ^ ((n : ℤ) * k) = (qv x.v ^ k) ^ n := by
      rw [mul_comm, _root_.zpow_mul, zpow_natCast]
    rw [e8, ← mul_assoc, ← mul_pow, ← mul_pow, ← pow_two, e7, one_pow]
  rw [e3, e4, ← mul_assoc, ← mul_assoc]
  have e9 : ((AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n : ℝ) : ℂ) * ((AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ n : ℝ) : ℂ) * ((qv x.v ^ ((n : ℤ) * k) : ℝ) : ℂ) = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, e6, Complex.ofReal_one]
  rw [e9, one_mul]
end GelfandKazhdanDual
open GelfandKazhdanDual in
theorem dualOf (I : GenericInducedData) : DualWhittakerAndFourierClosed := fun x => by
  refine ⟨fun n σ => ?_, four⟩
  obtain ⟨ρ', g', d⟩ := AutomorphicRepresentationsGL.Red.exists_dual (I.good x n σ)
  obtain ⟨σ', rfl⟩ := I.ex x n ρ' g'
  refine ⟨σ', (I.dual x n σ σ').2 d, fun ψ hc h1 W hW => ?_⟩
  rw [I.wh] at hW
  simp only [I.wh]
  have key : tilde W ∈ AutomorphicRepresentationsGL.Wh σ'.rp ψ⁻¹ := by
    rw [tilde_eq]
    by_cases h0 : W = 0
    · subst h0
      exact zero_mem_whittaker _ _
    · have e := AutomorphicRepresentationsGL.Ld.whittakerModel_transposeInverse (ψ := ψ) σ.rp
      exact whittaker_mem_of_iso (dual_iso_transposeInverse_of_generic (I.good x n σ) g' d hc h1 ⟨W, hW, h0⟩) (e ▸ Set.mem_image_of_mem _ hW)
  refine ⟨key, fun m hm => ?_⟩
  obtain ⟨k, hk⟩ := exists_partialLongWeylTranslate_eq_rightTranslate (x := x) m hm
  rw [hk]
  exact whittaker_rightTranslate_mem₂ key k
end LocalCorrespondence
end
