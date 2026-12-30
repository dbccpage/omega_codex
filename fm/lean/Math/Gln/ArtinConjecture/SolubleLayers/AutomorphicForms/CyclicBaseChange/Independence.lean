import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.FiniteFieldGeneratorConjugates
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ} (e : SimpleTraceFormula.LocalCyclicExtension u w d)

namespace Indep
variable {π : Rp (GLv (Fin n) u)} {χ : (Fv F u)ˣ →* ℂˣ}

open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.ZelevinskyClassification AutomorphicRepresentationsGL.Red AutomorphicRepresentationsGL.Lc SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac in
theorem sc_twist (h : AutomorphicRepresentationsGL.SC π) (sm : ∀ᶠ g : GLv (Fin n) u in 𝓝 1, χ g.det = 1) : AutomorphicRepresentationsGL.SC (AutomorphicRepresentationsGL.twC π (χ.comp GeneralLinearGroup.det)) := by
  refine ⟨h.1, ⟨LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => ?_, irr_tw h.2.1.2⟩, fun c hc y => Submodule.span_mono ?_ (h.2.2 c hc y)⟩
  · filter_upwards [LocalHarmonicAnalysis.Jac.smooth_iff.1 h.2.1.1 y, sm] with g a b
    show (χ g.det : ℂ) • π.π g y = y
    rw [b, Units.val_one, one_smul, a]
  · rintro _ ⟨a, ha, y, rfl⟩
    refine ⟨a, ha, y, ?_⟩
    show _ = ((χ (GeneralLinearGroup.det a) : ℂ) • π.π a) y - y
    rw [show GeneralLinearGroup.det a = 1 from Units.ext (mem_unipotentRadicalGL.1 ha).det]; simp

theorem hasChar_twist {g a} (h : DefiniteUnitaryGroup.HasChar π g a) (sm : ∀ᶠ g : GLv (Fin n) u in 𝓝 1, χ g.det = 1) :
    DefiniteUnitaryGroup.HasChar (AutomorphicRepresentationsGL.twC π (χ.comp GeneralLinearGroup.det)) g (χ g.det * a) :=
  h.tr (σ' := AutomorphicRepresentationsGL.twC π (χ.comp GeneralLinearGroup.det)) (.refl _) (.refl ℂ) (.refl π.Y) (fun _ _ => rfl)
    (sm.mono fun k h y => show (χ k.det : ℂ) • π.π k y = π.π k y by simp [h]) fun _ => rfl

theorem of_iso {π' : Rp (GLv (Fin n) u)} {a b : GLv (Fin n) u →* ℂˣ} (h : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.twC π a) (AutomorphicRepresentationsGL.twC π' b)) :
    ∃ f : π.Y ≃ₗ[ℂ] π'.Y, ∀ g y, f ((a g).1 • π.π g y) = (b g).1 • π'.π g (f y) := h

theorem chr_eq (h : AutomorphicRepresentationsGL.SC π) {g a} (k : DefiniteUnitaryGroup.HasChar π g a) : SimpleTraceFormula.chr π g = a := SimpleTraceFormula.SupercuspidalOrbitalVanishing.chr_eq LocalHarmonicAnalysis.GelfandKazhdan.small_GL h.2.1.1 k

theorem indep {I : Type} [Fintype I] {σ : I → Rp (GLv (Fin n) u)} (h : ∀ i, AutomorphicRepresentationsGL.SC (σ i)) (c : I → ℂ) (i₀ : I)
    (eq : ∀ g, SimpleTraceFormula.Ell g → (∀ π : Rp (GLv (Fin n) u), AutomorphicRepresentationsGL.SC π → DefiniteUnitaryGroup.HasChar π g (SimpleTraceFormula.chr π g)) → ∑ i, c i * SimpleTraceFormula.chr (σ i) g = 0) :
    ∃ s : Finset I, i₀ ∈ s ∧ (∀ i ∈ s, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i) (σ i₀)) ∧ ∑ i ∈ s, c i = 0 := by
  classical
  obtain ⟨D, _, _, _, _, _, d₁, d₂, d₃⟩ := NonSolubleDescent.exD F u n (h i₀).1
  have jl := BaseChangeAndInduction.Main.localJacquetLanglandsTransfer_holds F u n D (h i₀).1 d₁ d₂ d₃
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ell, ex, ind⟩ := SimpleTraceFormula.div F u n D (h i₀).1 d₁ d₂ d₃
  choose m r irr J _ uniq _ using fun i => jl _ (h i)
  choose a _ ha using id J
  let θ (i) (g : Dˣ) := (r i g).trace
  let q := Quotient.mk (Setoid.ker θ)
  have out (i) : θ (q i).out = θ i := Setoid.ker_apply_mk_out i
  have iso (i) (e : q i = q i₀) : AutomorphicRepresentationsGL.IsIsomorphicRep (σ i) (σ i₀) := uniq i _ (h i₀) ((congr_arg (SimpleTraceFormula.JLs · _) (Quotient.exact e)).mpr (J i₀))
  have z := congr_fun (ind (Quotient (Setoid.ker θ)) _ (r ·.out) (fun k => ∑ i with q i = k, c i * a i) (fun _ => irr _)
    (fun k k' e => Quotient.out_equiv_out.1 (funext e)) fun g' hg => by
      obtain ⟨g, mt⟩ := ex g' hg
      rw [← eq g (ell g g' mt).1 fun π h => let ⟨_, _, _, ⟨_, _, k⟩, _⟩ := jl π h; Classical.epsilon_spec ⟨_, k g g' mt⟩, ← Finset.sum_fiberwise _ q]
      refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul ..).trans (Finset.sum_congr rfl fun i hi => ?_)
      obtain rfl := (Finset.mem_filter.1 hi).2
      rw [chr_eq (h i) (ha i g g' mt), ← mul_assoc]; exact congr_arg _ (congr_fun (out i) g')) (q i₀)
  obtain ⟨g', hg, ne⟩ : ∃ g', SimpleTraceFormula.IsEllipticRegularDivision u n g' ∧ a i₀ * θ i₀ g' ≠ 0 := by
    by_contra! k
    have e : a i₀ = 0 := congr_fun (ind Unit _ (fun _ => r i₀) (fun _ => a i₀) (fun _ => irr _) (fun _ _ _ => rfl) fun g h => Finset.sum_eq_zero fun _ _ => k g h) ()
    simpa [e] using ‹∀ i, ‖a i‖ = 1› i₀
  obtain ⟨g, mt⟩ := ex g' hg
  refine ⟨Finset.univ.filter (q · = q i₀), by simp, fun i h => iso i (Finset.mem_filter.1 h).2, (mul_eq_zero_iff_right ne).1 (.trans ?_ (mul_eq_zero_of_left z (θ i₀ g')))⟩
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e := (Finset.mem_filter.1 hi).2
  rw [← chr_eq (h i₀) (ha i₀ g g' mt), chr_eq (h i₀) ((ha i g g' mt).iso (iso i e)), ← show θ i = θ i₀ from Quotient.exact e, mul_assoc]

end Indep

theorem twist_of_chr {π π' : Rp (GLv (Fin n) u)} (h : AutomorphicRepresentationsGL.SC π) (h' : AutomorphicRepresentationsGL.SC π') {η : (Fv F u)ˣ →* ℂˣ} (cont : Continuous η) (hd : 0 < d) (pow : η ^ d = 1) {c : ℂ}
    (eq : ∀ g, SimpleTraceFormula.Ell g → η g.det = 1 → SimpleTraceFormula.chr π' g = c * SimpleTraceFormula.chr π g) :
    ∃ (j : ℕ) (f : π.Y ≃ₗ[ℂ] π'.Y), ∀ g y, π'.π g (f y) = (η g.det : ℂ) ^ j • f (π.π g y) := by
  have pw (x) : η x ^ d = 1 := DFunLike.congr_fun pow x
  have := NeZero.of_pos hd
  have sm (j : ℕ) : ∀ᶠ g : GLv (Fin n) u in 𝓝 1, (η ^ j) g.det = 1 := by
    have c : Continuous fun g : GLv (Fin n) u => (⟨η g.det, pw _⟩ : rootsOfUnity d ℂ) := (cont.comp GeneralLinearGroup.continuous_det).subtype_mk _
    exact (((IsLocallyConstant.iff_continuous _).2 c).eventually_eq 1).mono fun g e => by simp [show η g.det = 1 by simpa using congr_arg Subtype.val e]
  have sc : ∀ b, AutomorphicRepresentationsGL.SC (cond b π' π) := Bool.rec h h'
  obtain ⟨s, mem, iso, sum⟩ := Indep.indep (fun i : Bool × Fin d => Indep.sc_twist (sc i.1) (sm i.2)) (cond ·.1 1 (-c)) (true, ⟨0, hd⟩) fun g ell has => by
    simp only [fun b j => Indep.chr_eq (Indep.sc_twist (sc b) (sm j)) (Indep.hasChar_twist (has _ (sc b)) (sm j))]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, cond_true, cond_false, ← Finset.mul_sum, ← Finset.sum_mul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    by_cases e : η g.det = 1
    · rw [eq g ell e]; ring
    · rw [Fin.sum_univ_eq_sum_range ((η g.det : ℂ) ^ ·), geom_sum_eq (mt Units.val_eq_one.1 e), ← Units.val_pow_eq_pow_val, pw]; simp
  obtain ⟨j, hj⟩ : ∃ j, (false, j) ∈ s := by_contra fun k => by
    rw [Finset.sum_eq_card_nsmul (b := 1) (by rintro ⟨_ | _, j⟩ m; exacts [(k ⟨j, m⟩).elim, rfl])] at sum
    exact Finset.ne_empty_of_mem mem (by simpa using sum)
  obtain ⟨f, hf⟩ := Indep.of_iso (π := π) (π' := π') (iso _ hj)
  exact ⟨j, f, fun g y => by simpa using (hf g y).symm⟩

end ArtinSoluble.X.CyclicBaseChange₂
