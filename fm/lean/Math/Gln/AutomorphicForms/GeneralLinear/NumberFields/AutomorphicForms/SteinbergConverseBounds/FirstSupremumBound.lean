import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.PartialEulerProduct
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

noncomputable section
namespace GeneralLinearForms.Steinberg
namespace SupA
open GeneralLinearForms.Arcs NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Topology Grand.Cusp
open MeasureTheory hiding integral
open RamanujanBound.Change hiding act
open Filter hiding ker
open Grand.Edge (Mat power)
open Grand.Jacquet (RealMat realMat cellTest)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}
open SecondSupremumBound
open ZetaIntegralContinuation (IsFormInClass)
variable {S : Finset (Place E)} {o : GA r E →* GA r E} {α : Place E → Fin r → ℂ} {a : ℕ → Place E → ℂ} {f : GA r E → ℂ} {φ : RealMat r r E → ℂ}

theorem both (hr : 1 ≤ r) (hn : 1 ≤ n) (ho : IsOff S o) (ha : Bdd a) (h0 : ∀ i, ∀ v ∈ S, a i v = 0) (hφ : Bump φ) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) : ∃ C > (0 : ℝ), ∀ (x : ℝ) α f g, IsFormInClass α S f → f ≠ 0 → IsUniformlyBoundedBy f 1 →
    ‖ops a φ (r + 1) 0 n (fun y => η (detPos y - x) * f (g * o y)) 1‖ ≤ C * Real.exp ((1 - r) / 2 * x) ∧
    ‖ops a φ (r + 1) 0 n (fun y => η (detPos y - x) * f (g * o (dual y⁻¹))) 1‖ ≤ C * Real.exp ((1 - r) / 2 * x) := by
  obtain ⟨C, hC⟩ := bound hr hn ha hφ hφ hη hs
  obtain ⟨C', hC'⟩ := bound hr hn ha hφ (bump_tr hφ) hη hs
  refine ⟨max 1 (max C C'), by positivity, fun x α f g hf f0 h1 => ?_⟩
  obtain ⟨-, β, -, -, hL⟩ := t_local r hr α f hf.1 f0
  choose γ hL using hL
  refine ⟨(hC x S α β γ f g _ hL hf h1 ⟨hf.continuous.comp (continuous_const.mul ho.cont), 1, fun _ => h1 _⟩
      fun s h => ops_off hr ho hL ha h0 hφ h g n f hf).trans ?_,
    (hC' x S α β γ f g _ hL hf h1 ⟨hf.continuous.comp (continuous_const.mul (ho.cont.comp (continuous_dual.comp continuous_inv))), 1, fun _ => h1 _⟩
      fun s h => ops_tr hr ho hL ha h0 hφ h hf n g).trans ?_⟩ <;> gcongr <;> simp

theorem dual_principal {N : ℕ} {κ : GA r E} (h : κ ∈ Spectrum.principal r N E) : dual κ ∈ Spectrum.principal r N E := by
  rw [Spectrum.mem_principal] at h ⊢
  refine ⟨by rw [compArch_dual, h.1, map_one], fun v => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · have := (h.2 v).2 j i
    rwa [comp_dual, Matrix.sub_apply, dual_apply, ← transpose_one, transpose_apply]
  · have := (h.2 v).1 j i
    rwa [comp_dual, Matrix.sub_apply, dual_inv_apply, ← transpose_one, transpose_apply]

theorem cl_dual (hf : IsFormInClass α S f) : ∃ α', IsFormInClass α' S fun g => conj (f (dual g)) := by
  obtain ⟨⟨-, N, hN, h⟩, hT⟩ := hf
  exact ⟨_, ⟨⟨S, hT.dual.conjugate⟩, N, hN, fun κ hκ g => by simp only [map_mul, h _ (dual_principal hκ)]⟩, hT.dual.conjugate⟩

theorem cl_of [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties E] (hr : 0 < r) (hf : InClass α f) (f0 : f ≠ 0) (hu : ∀ v ∉ S, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, f (g * RamanujanSelberg.finitePlaceEmbedding v x) = f g) :
    ∃ α', IsFormInClass α' S f := by
  have hc := LocalZetaIntegralTheory.cusp_of hf f0
  have this (v : Place E) : ∃ b, v ∉ S → HasSatake v f b := by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h => (h hv).elim⟩
    obtain ⟨b, -, h⟩ := GeneralLinearForms.Main.Top.archimedean_converse_aux_one E v ⟨r, hr, f, hc⟩
    have h := h f (LocalZetaIntegralTheory.cl_of hr hf hc hf f0) (hu v hv)
    induction b using Quotient.inductionOn with | h l => ?_
    obtain rfl : l.length = r := h.1
    exact ⟨l.get, fun _ => GeneralLinearForms.Main.SatakeParameterComparison.hasSatake (by rwa [Fin.univ_val_map, List.ofFn_get])⟩
  choose b hb using this
  obtain ⟨⟨T, hT⟩, h⟩ := hf
  exact ⟨b, ⟨⟨S, hT.1, hb⟩, h⟩, hT.1, hb⟩

end SupA
open SupA Arcs MeasureTheory Grand.Cusp
open scoped ComplexConjugate

theorem first_supremum_bound (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : St_supA k := by
  intro n hn m h D ε κ η hκ hη hs
  obtain ⟨Φ, hΦ, hops⟩ := hκ.ops
  have ho : SecondSupremumBound.IsOff D.S (off (m := m) D.S) := ⟨Base.cont_off _, Base.infiniteComponent_off _, Base.localComponent_off _⟩
  have hη' := Complex.conjCLE.contDiff.comp hη
  have hs' : HasCompactSupport (Complex.conjCLE ∘ η) := hs.comp_left (map_zero _)
  obtain ⟨B, hB⟩ := hη'.continuous.bounded_above_of_compact_support hs'
  obtain ⟨C, C0, hC⟩ := both (a := fun i v => conj (D.a i v)) (by omega) hn ho (fun i v => by rw [Complex.norm_conj, D.norm]; split_ifs <;> simp)
    (fun i v hv => by simpa [hv] using D.norm i v) hΦ hη' hs'
  refine ⟨C, C0, fun x _ α φ hφ hu h1 => ?_⟩
  by_cases f0 : φ = 0
  · subst f0
    constructor <;> intro g <;> simp only [opD, opS, cv, Pi.zero_apply, mul_zero, integral_zero, norm_zero] <;> positivity
  obtain ⟨α₁, c₁⟩ := cl_of (by omega) hφ f0 hu
  obtain ⟨α₂, c₂⟩ := cl_dual c₁
  have bc {u : RamanujanSelberg.G k m → ℂ} (c : Continuous u) (b : IsUniformlyBoundedBy u 1) : Bc fun y => (Complex.conjCLE ∘ η) (RamanujanBound.Change.detPos y - x) * u y :=
    ⟨(hη'.continuous.comp (RamanujanBound.Change.continuous_detPos.sub continuous_const)).mul c, B * 1, fun y => by
      rw [norm_mul]; exact mul_le_mul (hB _) (b _) (norm_nonneg _) ((norm_nonneg _).trans (hB 0))⟩
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have := (hC x _ _ g c₁ f0 h1).1
    rw [hops _ (bc (u := fun y => φ (g * off D.S y)) (c₁.continuous.comp (continuous_const.mul ho.cont)) fun _ => h1 _)] at this
    refine le_of_eq_of_le (congrArg norm (congrArg (integral _) (funext fun y => ?_))) this
    simp [near, Base.detPos_eq, mul_left_comm, mul_assoc]
  · have h2 : IsUniformlyBoundedBy (fun g => conj (φ (dual g))) 1 := fun g => by rw [Complex.norm_conj]; exact h1 _
    have := (hC x _ _ (dual g) c₂ (fun e => f0 (funext fun y => by simpa [dual_dual] using congrFun e (dual y))) h2).2
    rw [hops _ (bc (u := fun y => conj (φ (dual (dual g * off D.S (dual y⁻¹)))))
      (c₂.continuous.comp (continuous_const.mul (ho.cont.comp (continuous_dual.comp continuous_inv)))) fun _ => h2 _),
      ← Complex.norm_conj, Arcs.act, ← integral_conj] at this
    refine le_of_eq_of_le (congrArg norm (congrArg (integral _) (funext fun y => ?_))) this
    simp [near, Base.detPos_eq, mul_left_comm, mul_assoc, ho.dual, dual_dual]

end GeneralLinearForms.Steinberg
