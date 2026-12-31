import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.InducedFrobeniusLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.EulerProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory
open Automorphic (IsChar)
open scoped Classical ComplexConjugate
noncomputable section

namespace GeneralLinearForms.RankTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.B (LFunctionData Analytic)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

variable {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {K : Type} [Field K] [NumberField K] {Λ : Labels N K}
  {n m : ℕ} {φ ψ : C(Λ.group, ℂ)} {γ τ : Sys K}

theorem Pair.isChar (h : Pair Λ n φ γ) : IsChar n φ := let ⟨ρ, e, _⟩ := h; Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun g => (e g).symm⟩
theorem Pair.rep (h : Pair Λ n φ γ) : LanglandsGroupTheory.Represents Θ γ := let ⟨ρ, _, e⟩ := h; ⟨Z, N, Λ, n, ρ, e⟩
theorem Pair.unit (h : Pair Λ n φ γ) : ∀ᶠ v in cofinite, (γ v).card = n ∧ ∀ z ∈ γ v, ‖z‖ = 1 :=
  let ⟨_, _, e⟩ := h; (Λ.eventually_exists.and e).mono fun _ ⟨⟨u, hu⟩, h⟩ => h u hu ▸ ⟨uni_card _, s_uni _ _⟩
theorem Pair.pow (h : Pair Λ n φ γ) : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ∀ j : ℕ, φ (u ^ j) = ps j (γ v) :=
  let ⟨ρ, e, f⟩ := h; f.mono fun v h u hu j => by rw [← h u hu, FunctorialLifts₂.ps, uni_pow, ← map_pow, e]
theorem pair_of (c : IsChar n φ) (h : ∀ᶠ v in cofinite, 0 ∉ γ v ∧ ∀ u, Λ.IsFrob v u → ∀ j : ℕ+, φ (u ^ (j : ℕ)) = ps j (γ v)) : Pair Λ n φ γ :=
  let ⟨ρ, c, e⟩ := Automorphic.isChar_iff.1 c
  ⟨⟨ρ, c⟩, fun u => (e u).symm, h.mono fun v h u hu => B.roots_eq _ h.1 fun j => by rw [← h.2 u hu j, ← e, map_pow]; rfl⟩
theorem Pair.congr (h : Pair Λ n φ γ) (e : γ =ᶠ[cofinite] τ) : Pair Λ n φ τ :=
  let ⟨ρ, a, b⟩ := h; ⟨ρ, a, (b.and e).mono fun _ h u hu => (h.1 u hu).trans h.2⟩
theorem Pair.mul (h : Pair Λ n φ γ) (h' : Pair Λ m ψ τ) : Pair Λ (n * m) (φ * ψ) (tn γ τ) := by
  refine pair_of (h.isChar.mul h'.isChar) ?_
  filter_upwards [h.unit, h'.unit, h.pow, h'.pow] with v a b c d
  exact ⟨fun z => by simpa using NoTransfers.norm_eq_one_of_mem_ten a.2 b.2 0 z, fun u hu j => (congrArg₂ (· * ·) (c u hu j) (d u hu j)).trans (FunctorialLifts₂.powerSum_tensor₅ ..).symm⟩
theorem Pair.star (h : Pair Λ n φ γ) : Pair Λ n (star φ) (cj γ) := by
  refine pair_of h.isChar.star ?_
  filter_upwards [h.unit, h.pow] with v a c
  refine ⟨fun z => ?_, fun u hu j => by rw [cj, FunctorialLifts₂.ps_conj, ← c u hu]; rfl⟩
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 z
  simpa [(map_eq_zero _).1 e] using a.2 y hy
theorem pair_param (ρ : Param Λ.group n) (h : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = γ v) :
    Pair Λ n ⟨fun u => (ρ u).val.trace, (continuous_subtype_val.comp ρ.continuous).matrix_trace⟩ γ := ⟨ρ, fun _ => rfl, h⟩
variable (Λ) in
theorem exists_pair (hA : IsAbsolute N) (h : LanglandsGroupTheory.Represents Θ γ) (c : ∀ᶠ v in cofinite, (γ v).card = n) : ∃ φ, Pair Λ n φ γ := by
  obtain ⟨d, ρ, h⟩ := (h.absolute hA).2 Λ
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨_, a, b⟩ := ((pair_param ρ h).unit.and c).exists
  exact (a.1.symm.trans b) ▸ ⟨_, pair_param ρ h⟩
variable (Λ) in
theorem exists_chr (hE : Equipped L) (hA : IsAbsolute N) {e : Pl K → ℂ} (he : Chr e) : ∃ χ, Pair Λ 1 χ (ch e) := by
  obtain ⟨χ, hχ⟩ := (Descent.allFieldsUnramifiedCharacterRules_holds K).idele e he
  have h : LanglandsGroupTheory.Represents Θ fun v : Pl K => ({charAt v χ} : Multiset ℂ) := hE.character Θ ⟨χ, rfl⟩
  exact exists_pair Λ hA (h.congr (.of_forall fun v => by rw [hχ]; rfl)) (.of_forall fun _ => rfl)
theorem Pair.pos (h : Pair Λ m ψ τ) {S} (c : IsUnimodularCuspidalOff S τ) : 1 ≤ m := by
  obtain ⟨r, k⟩ := NoTransfers.rk_of c
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨v, a, b⟩ := (h.unit.and S.eventually_cofinite_notMem).exists
  exact (a.1.symm.trans (k.card v b).1) ▸ k.pos
theorem lr_ne (h : IsWeaklyAutomorphic γ) (v) : 0 ∉ lr γ v := by
  obtain ⟨Y, o, -, -, p⟩ := (s_lr K (Descent.unr K)).ex γ h v
  simpa using p 0

variable [Fintype (Z ⧸ Λ.group)] {X : Nat.Primes → Slices Z} {A : C(Z, ℂ) → LFunctionData}

theorem up_isChar (h : IsChar n φ) : IsChar (Module.finrank ℚ K * n) (up Λ φ) := Λ.index ▸ SteinbergRankThree.Full.isChar_induced Λ.isOpen h

theorem s_terms (hE : Equipped L) (an : Analytic (frob N) X A) : St_terms Λ X := by
  intro aut lrs n φ γ h
  have c := up_isChar h.isChar
  have r := h.rep
  obtain ⟨ρ, e, h⟩ := h
  obtain ⟨ψ, -, eψ, m⟩ := B.ind_frob Λ ρ h
  obtain rfl : ψ = up Λ φ := ContinuousMap.ext (congrFun (eψ.trans (congrArg Automorphic.ind (funext e).symm)))
  refine ⟨?_, fun S cu p j => ?_⟩
  · filter_upwards [an.const _ _ c, m] with p h1 h2 j
    rw [← h2, (X p).smul (ψ := 1) fun u hu => (h1 j u hu).trans (mul_one _).symm, an.one, mul_one]
  · obtain ⟨k, rk⟩ := NoTransfers.rk_of cu
    have w := aut L Θ hE _ ((Descent.s_pre L Θ hE).induce K γ r)
    rw [an.exact c w (m.mono fun p h j => (h j).trans (LocalRootsTwistInduction.localSum_induced_eq ..).symm), (lrs K S k γ rk).2 w, LocalRootsTwistInduction.localSum_induced_eq]

end GeneralLinearForms.RankTwo
