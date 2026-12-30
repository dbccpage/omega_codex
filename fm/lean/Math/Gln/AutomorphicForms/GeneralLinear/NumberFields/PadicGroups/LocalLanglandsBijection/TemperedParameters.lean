import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.TemperedLimitModels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.ApproximatedRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.LimitModels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.FittingRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.CuspFormFamily
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.SpaceDeterminesParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Exponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {n m : ℕ} {ι : Type}
variable {R : Family} {par : Map v t} {π π' : Irr v n} {σ : Irr v m} {M : Model t L n} {A : Space L n} {B : Space L m}

variable (t L R) in
abbrev limitModels : ∀ n, Set (Model t L n) := derived (cuspModels t L R)

namespace Setting
variable (H : Setting t L R)
include H
theorem coherent₀ [Footing] : Coherent (cuspModels t L R) := (s_cusp H).1
theorem coherent₁ [Footing] : Coherent (limitModels t L R) := (s_limit L H.place _ H.coherent₀).2.1
theorem coherent₂ [Footing] : Coherent (derived (limitModels t L R)) := (s_limit L H.place _ H.coherent₁).2.1
theorem symmetric₀ [Footing] : Symmetric (cuspModels t L R) := (s_cusp H).2.1
theorem symmetric₁ [Footing] : Symmetric (limitModels t L R) := (s_limit L H.place _ H.coherent₀).2.2.1 H.symmetric₀
theorem symmetric₂ [Footing] : Symmetric (derived (limitModels t L R)) := (s_limit L H.place _ H.coherent₁).2.2.1 H.symmetric₁
theorem mem₁ [Footing] (h : M ∈ cuspModels t L R n) : M ∈ limitModels t L R n := (s_limit L H.place _ H.coherent₀).1 n h
theorem mem₂ [Footing] (h : M ∈ limitModels t L R n) : M ∈ derived (limitModels t L R) n := (s_limit L H.place _ H.coherent₁).1 n h
theorem fits [Footing] (h : π.Tempered) : ∃ M ∈ limitModels t L R n, π.Fits M.toSpace := Lim.exists_fits H h
theorem regular [Footing] (h : π.Tempered) (hA : π.Fits A) : A.Regular :=
  have ⟨_, a, b⟩ := H.fits h; Lim.fits_unique (Lim.regular H.coherent₁ a) b hA ▸ Lim.regular H.coherent₁ a
theorem generic [Footing] (h : π.Tempered) : ∃ Λ ≠ 0, π.Whittaker L Λ ∧ π.OneWhittaker L Λ := Lim.generic H h
theorem tempered_iso [Footing] (h : π.Tempered) (i : π.Iso π') : π'.Tempered :=
  have ⟨_, a, b⟩ := H.fits h; Lim.tempered (Lim.regular H.coherent₁ a) (Lim.fits_iso b i)
theorem global_model [Footing] {γ} (h : π.Global γ) : ∃ M ∈ cuspModels t L R n, π.Fits M.toSpace ∧ M.φ = fun g : CompletionLanglandsSubgroup t => R t γ g :=
  have ⟨M, a, b⟩ := (s_cusp H).2.2 n π γ h; ⟨M, ⟨π, γ, h, a, b⟩, a, b⟩
theorem global_tempered [Footing] {γ} (h : π.Global γ) : π.Tempered := have ⟨_, a, b, _⟩ := H.global_model h; Lim.tempered (Lim.regular H.coherent₀ a) b
theorem standard {μ ψ ϖ} (h : IsStandard μ ψ) (hϖ : Unif v ϖ) : μ = L.μ ∧ ψ = L.ψ ∧ ∀ n m (le : m ≤ n) D β ε, HasFactors μ ψ ϖ le D β ε ↔ HasFactors L.μ L.ψ L.ϖ le D β ε := by
  obtain rfl : ψ = L.ψ := AddChar.ext _ _ fun x => (h.1 x).trans (H.std.1 x).symm
  obtain ⟨δ, s⟩ := h.2
  have d : ‖δ.val‖ = ‖L.δ.val‖ := le_antisymm ((L.self.ker _).1 ((s.ker _).2 le_rfl)) ((s.ker _).1 ((L.self.ker _).2 le_rfl))
  obtain rfl : μ = L.μ := by
    have := s.haar
    have := L.self.haar
    have e := Measure.isAddLeftInvariant_eq_smul μ L.μ
    have b := s.ball 1
    rw [e, measureReal_nnreal_smul_apply, L.self.ball, d, mul_eq_right₀ (by simp), NNReal.coe_eq_one] at b
    rw [e, b, one_smul]
  have c m : Pairs.cell (m := m) L.μ ϖ = Pairs.cell L.μ L.ϖ := funext₂ fun A l => by
    simpa [Pairs.cell, twoRhoPairing, show dg (fun _ => 1) = (1 : GLv v m) from Units.ext diagonal_one] using (Pairs.cell_left L A _ l (fun i => Pairs.Cell.norm_pow ⟨_, _, _, ϖ, s, hϖ⟩ (l i)) 0).symm
  have r n m : IsRatio (m := m) L.μ ϖ n = IsRatio L.μ L.ϖ n := by unfold IsRatio Pairs.Converges Pairs.zeta; rw [c]
  refine ⟨rfl, rfl, fun n m le D β ε => ⟨fun ⟨a, b, c⟩ => ?_, fun ⟨a, b, c⟩ => ?_⟩⟩
  · rw [r] at a b c; exact ⟨a, b, c⟩
  · rw [← r] at a b c; exact ⟨a, b, c⟩
end Setting

theorem Irr.Global.iso {γ} (h : π.Global γ) (i : π.Iso π') : π'.Global γ := by
  obtain ⟨φ, hφ, j, c, e⟩ := h
  obtain ⟨f, hf⟩ := Lim.iso_iff_twist.1 i
  refine ⟨φ, hφ, j ∘ₗ f.symm, ⟨π'.irr, fun y x g => ?_, fun x hx => c.cl _ (f.symm.map_ne_zero_iff.2 hx)⟩, e⟩
  obtain ⟨x, rfl⟩ := f.surjective x
  simpa [hf] using c.comm y x g

namespace ByLimits
variable (hpar : ByLimits L R par) (H : Setting t L R)
include hpar
theorem model (h : π.Tempered) : ∃ M ∈ limitModels t L R n, π.Fits M.toSpace ∧ par π = M.φ := hpar n π h
theorem isChar (h : π.Tempered) : Automorphic.IsChar n (par π) := have ⟨M, _, _, e⟩ := hpar.model h; e ▸ M.char
theorem eff (h : π.Tempered) : Eff (par π) := ⟨n, hpar.isChar h⟩
theorem map_one (h : π.Tempered) : par π 1 = n := (hpar.isChar h).map_one
theorem ne_zero (h : π.Tempered) : par π ≠ 0 := fun e => π.pos.ne (Nat.cast_eq_zero.1 ((hpar.map_one h).symm.trans (congrFun e 1))).symm
theorem rank_eq (h : π.Tempered) (h' : σ.Tempered) (e : par π = par σ) : n = m := by exact_mod_cast (hpar.map_one h).symm.trans (e ▸ hpar.map_one h')
include H
theorem eq₂ [Footing] (hM : M ∈ derived (limitModels t L R) n) (h : π.Fits M.toSpace) : par π = M.φ := by
  have r := Lim.regular H.coherent₂ hM
  obtain ⟨M', a, b, e⟩ := hpar n π (Lim.tempered r h)
  exact e.trans (((s_same L H.place).2 _ n H.coherent₂ _ (H.mem₂ a) _ hM).2 (congrArg Space.W (Lim.fits_unique r h b)))
theorem eq₁ [Footing] (hM : M ∈ limitModels t L R n) (h : π.Fits M.toSpace) : par π = M.φ := hpar.eq₂ H (H.mem₂ hM) h
theorem eq₀ [Footing] (hM : M ∈ cuspModels t L R n) (h : π.Fits M.toSpace) : par π = M.φ := hpar.eq₁ H (H.mem₁ hM) h
theorem of_model [Footing] (hM : M ∈ derived (limitModels t L R) n) : ∃ π : Irr v n, π.Tempered ∧ π.Fits M.toSpace ∧ par π = M.φ :=
  have r := Lim.regular H.coherent₂ hM; have ⟨π, h⟩ := (s_regular L n _ r).1; ⟨π, Lim.tempered r h, h, hpar.eq₂ H hM h⟩
theorem fits_of_eq [Footing] (hM : M ∈ derived (limitModels t L R) n) (h : π.Tempered) (e : par π = M.φ) : π.Fits M.toSpace := by
  obtain ⟨M', a, b, e'⟩ := hpar.model h
  exact Lim.space_ext (((s_same L H.place).2 _ n H.coherent₂ _ (H.mem₂ a) _ hM).1 (e'.symm.trans e)) ▸ b
theorem iso [Footing] (h : π.Tempered) (i : π.Iso π') : par π = par π' := have ⟨_, a, b, e⟩ := hpar.model h; e.trans (hpar.eq₁ H a (Lim.fits_iso b i)).symm
theorem injective [Footing] (h : π.Tempered) (h' : π'.Tempered) : par π = par π' ↔ π.Iso π' :=
  ⟨fun e => have ⟨_, a, b, e'⟩ := hpar.model h'; Lim.iso_of_fits (hpar.fits_of_eq H (H.mem₂ a) h (e.trans e')) b, hpar.iso H h⟩
theorem global [Footing] {γ} (h : π.Global γ) : par π = fun g : CompletionLanglandsSubgroup t => R t γ g := have ⟨_, a, b, e⟩ := H.global_model h; (hpar.eq₀ H a b).trans e
theorem global_of_eq [Footing] (hM : M ∈ cuspModels t L R n) (h : π.Tempered) (e : par π = M.φ) : ∃ γ, π.Global γ :=
  have ⟨_, γ, a, b, _⟩ := hM; ⟨γ, a.iso (Lim.iso_of_fits b (hpar.fits_of_eq H (H.mem₂ (H.mem₁ hM)) h e))⟩
theorem twist [Footing] (h : π.Tempered) {y : ℝ} (tw : π.Twist π' (absPow (y * I))) : π'.Tempered ∧ par π' = nu (y * I) * par π := by
  obtain ⟨M, a, b, e⟩ := hpar.model h
  obtain ⟨M', a', e', c⟩ := (H.symmetric₁ n M a).2 y
  have := Lim.fits_twist b tw c
  exact ⟨Lim.tempered (Lim.regular H.coherent₁ a') this, by rw [hpar.eq₁ H a' this, e', e]⟩
theorem exists_twist [Footing] (h : π.Tempered) (y : ℝ) : ∃ π' : Irr v n, π.Twist π' (absPow (y * I)) ∧ π'.Tempered ∧ par π' = nu (y * I) * par π :=
  have ⟨π', tw⟩ := ((s_exponents L).twist n π (y * I)).1; ⟨π', tw, hpar.twist H h tw⟩
theorem conjugate [Footing] (h : π.Tempered) : ∃ M ∈ limitModels t L R n, ∃ M' ∈ limitModels t L R n, ∃ π' : Irr v n, π.Fits M.toSpace ∧ π'.Fits M'.toSpace ∧ π'.Tempered ∧
    par π' = star (par π) ∧ ↑M'.W = Lim.bar '' (M.W : Set (GLv v n → ℂ)) ∧ Pairs.whittakerModel π.ρ L.ψ⁻¹ = {w | star w ∈ M'.W} := by
  obtain ⟨M, a, b, e⟩ := hpar.model h
  obtain ⟨M', a', e', c⟩ := (H.symmetric₁ n M a).1
  obtain ⟨π', d, f, g⟩ := hpar.of_model H (H.mem₂ a')
  exact ⟨M, a, M', a', π', b, f, d, by rw [g, e', e], c, Lim.model_inv (Lim.regular H.coherent₁ a) b c⟩
theorem reached_twist [Footing] {φ} (h : Reached par φ) (y : ℝ) : Reached par (nu (y * I) * φ) :=
  have ⟨n, _, a, e⟩ := h; have ⟨π', _, b, c⟩ := hpar.exists_twist H a y; ⟨n, π', b, e ▸ c⟩
theorem reached_star [Footing] {φ} (h : Reached par φ) : Reached par (star φ) :=
  have ⟨n, _, a, e⟩ := h; have ⟨_, _, _, _, π', _, _, b, c, _⟩ := hpar.conjugate H a; ⟨n, π', b, e ▸ c⟩
theorem reached_model [Footing] (hM : M ∈ derived (limitModels t L R) n) : Reached par M.φ := have ⟨π, a, _, e⟩ := hpar.of_model H hM; ⟨n, π, a, e⟩
theorem equation [Footing] (le : m ≤ n) (h : π.Tempered) (h' : σ.Tempered) (hA : π.Fits A) (hB : σ.Fits B) : ∃ β w a, Roots v (par π * star (par σ)) β ∧ A.Equation B le β w a := by
  obtain ⟨M, a, b, e⟩ := hpar.model h
  obtain ⟨M', a', b', e'⟩ := hpar.model h'
  rw [e, e', Lim.fits_unique (Lim.regular H.coherent₁ a) b hA, Lim.fits_unique (Lim.regular H.coherent₁ a') b' hB]
  exact H.coherent₁ n m le M a M' a'
theorem roots [Footing] (le : m ≤ n) (h : π.Tempered) (h' : σ.Tempered) (hA : π.Fits A) (hB : σ.Fits B) {β w a} (e : A.Equation B le β w a) : Roots v (par π * star (par σ)) β := by
  obtain ⟨β', w', a', r, e'⟩ := hpar.equation H le h h' hA hB
  cases (s_same L H.place).1 n m le A B _ _ _ _ _ _ e e'
  exact r
theorem data_eq [Footing] (h : π.Tempered) (h' : σ.Tempered) : ∃ M ∈ limitModels t L R n, ∃ M' ∈ limitModels t L R m, π.Fits M.toSpace ∧ M.φ = par π ∧ M'.φ = star (par σ) ∧
    Pairs.whittakerModel σ.ρ L.ψ⁻¹ = {w | star w ∈ M'.W} ∧ rankinSelbergData (Pairs.whittakerModel π.ρ L.ψ) (Pairs.whittakerModel σ.ρ L.ψ⁻¹) = M.pairData M'.toSpace := by
  obtain ⟨M, a, b, e⟩ := hpar.model h
  obtain ⟨_, _, M', a', π', _, b', _, e', _, c⟩ := hpar.conjugate H h'
  exact ⟨M, a, M', a', b, e.symm, (hpar.eq₁ H a' b').symm.trans e', c, by rw [c, Lim.model_eq (Lim.regular H.coherent₁ a) b]; rfl⟩
theorem pairs [Footing] (le : m ≤ n) (π : Irr v n) (π' : Irr v m) (μ ψ ϖ) (hs : IsStandard μ ψ) (hϖ : Unif v ϖ) (h : π.Tempered) (h' : π'.Tempered) :
    ∃ (β : Multiset ℂ) (w : ℂ) (a : ℕ), Roots v (par π * par π') β ∧ ‖w‖ = 1 ∧
      HasFactors μ ψ ϖ le (rankinSelbergData (Pairs.whittakerModel π.ρ ψ) (Pairs.whittakerModel π'.ρ ψ⁻¹)) β fun s => w * ((q v ^ a : ℝ) : ℂ) ^ (1 / 2 - s) := by
  obtain ⟨M, a, M', a', -, e, e', -, d⟩ := hpar.data_eq H h h'
  obtain ⟨β, w, c, r, f⟩ := H.coherent₁ n m le M a M' a'
  obtain ⟨-, rfl, k⟩ := H.standard hs hϖ
  exact ⟨β, w, c, by rwa [e, e', star_star] at r, f.1, (k ..).2 (d ▸ f.2.2)⟩
theorem dense [Footing] (π : Irr v n) (h : π.Tempered) : ∀ U ∈ 𝓝 (par π), ∃ (π' : Irr v n) (γ : Sys K), π'.Global γ ∧ par π' ∈ U ∧ (degreeZero t).EqOn (par π') (par π) := by
  obtain ⟨M, ⟨ι, V, N, a, -, b, c⟩, -, e⟩ := hpar.model h
  intro U hU
  obtain ⟨i, d, f⟩ := ((b.eventually (e ▸ hU)).and c).exists
  obtain ⟨π', γ, g, k, -⟩ := id (a i)
  exact ⟨π', γ, g, by rw [hpar.eq₀ H (a i) k, e]; exact ⟨d, f⟩⟩
end ByLimits

theorem derived_pair {S : ∀ n, Set (Model t L n)} {M' : Model t L m} (h : M ∈ derived S n) (h' : M' ∈ derived S m) :
    ∃ (ι : Type) (U : Ultrafilter ι) (N : ι → Model t L n) (N' : ι → Model t L m), (∀ i, N i ∈ S n ∧ N' i ∈ S m) ∧ IsLimit U N M ∧ IsLimit U N' M' := Lim.derived_pair h h'

end GeneralLinearForms.LocalBijection
