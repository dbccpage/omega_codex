import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.UnramifiedParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.CharacterRestriction

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms
open Automorphic (IsChar isChar_iff)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open Well

theorem UnramifiedCriterion.roots {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {v : Pl K} (o : IsOpen (CompletionLanglandsSubgroup t : Set (LG p))) (dg : Deg t v)
    {F : LG p → ℂ} {d : ℕ} {a β : Multiset ℂ} (hF : IsChar d fun g : CompletionLanglandsSubgroup t => F g) (hL : HasArtinLFactor t v F β) (h : Unr t v F a) : β = a ∧ β.card = d ∧ ∀ z ∈ β, ‖z‖ = 1 := by
  obtain ⟨ρ, -, e⟩ := isChar_iff.1 hF
  obtain ⟨_, ν, _, _, m⟩ := exists_mean o
  obtain ⟨g, hg, d₀⟩ := dg.2
  lift g to CompletionLanglandsSubgroup t using hg
  have q1 : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  choose! n hn using hL.1
  have fl : ∀ z ∈ β, ⌊-2 * Real.logb (q v) ‖z‖⌋₊ = n z := fun z hz => by
    rw [hn z hz, Real.logb_rpow (by positivity) q1.ne', show -2 * (-(n z : ℝ) / 2) = n z by ring, Nat.floor_natCast]
  have key : ∀ (j : ℕ+) c, (β.map (sp (q v) j c)).sum = FunctorialLifts₂.ps j a := fun j c => by
    have dj : WeilGroup.deg (⟨((g ^ (j : ℕ)).1.1, c), (g ^ (j : ℕ)).2⟩ : CompletionLanglandsSubgroup t).1.1 = _ := Good.deg_pow d₀ j
    rw [← m v F β hL _ j dj]
    simp only [fun τ => h _ (Subtype.prop _) j ((deg_ι _ τ).trans dj), integral_const, probReal_univ, one_smul]
  have const : ∀ c, (β.map fun z => spinChar (n z) c).sum = d := fun c => by
    have := Pos.back_sum (ρ g) 1 β (fun z => z / ‖z‖) (fun z => spinChar (n z) c) (fun z hz => by
      have : ‖z‖ ≠ 0 := by rw [hn z hz]; positivity
      simp [div_self this]) fun j => by
      rw [mul_one, ← map_pow, e, h _ (Subtype.prop _) j (Good.deg_pow d₀ j), ← key j c]
      exact congrArg _ (Multiset.map_congr rfl fun z hz => by rw [sp, fl z hz])
    apply ofReal_injective
    rw [← ofRealHom_eq_coe, map_multiset_sum, Multiset.map_map]
    simpa using this.symm
  have le : (d : ℝ) ≤ β.card := by
    rw [← const ⟨⟨0, 1, 0, 0⟩, mem_sphere_zero_iff_norm.2 (by rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']; simp)⟩]
    simpa using Multiset.sum_map_le_sum_map (s := β) _ (fun _ => (1 : ℝ)) fun z _ => by
      rw [spinChar_of_re_eq_zero rfl]
      split_ifs
      · exact (le_abs_self _).trans (abs_neg_one_pow _).le
      · exact zero_le_one
  have eq : (β.map n).sum + β.card = d := by
    have := const 1
    simp only [spinChar_at_one, Multiset.sum_map_add] at this
    apply Nat.cast_injective (R := ℝ)
    simpa [Nat.cast_multiset_sum] using this
  norm_cast at le
  have cd : β.card = d := by omega
  have one : ∀ z ∈ β, ‖z‖ = 1 := fun z hz => by
    simp [hn z hz, Multiset.sum_eq_zero_iff.1 (show (β.map n).sum = 0 by omega) _ (Multiset.mem_map_of_mem n hz)]
  refine ⟨Rules.ps_inj fun j => ?_, cd, one⟩
  obtain rfl | hj := j.eq_zero_or_pos
  · rw [← h 1 (CompletionLanglandsSubgroup t).one_mem 0 (by simp), show F 1 = d from hF.map_one]
    simp [FunctorialLifts₂.ps, cd]
  · exact (Good.sp_eq one _ _ 1).symm.trans (key ⟨j, hj⟩ 1)

theorem s_sph : St_sph := by
  intro M R N W G K _ _ γ wa
  obtain ⟨A, -, T, L⟩ := R K
  obtain ⟨Y, hY, full⟩ := A.full γ wa
  obtain ⟨φ, hφ⟩ := (M.aut K γ).1 wa
  refine ⟨Y, hY, fun p t v hv a => ⟨G K Y γ hY p t v a hv, fun h => ?_⟩⟩
  obtain ⟨dg, s⟩ := ((N K).2 p t).2 v hv
  simp only [W K φ γ hφ] at h
  obtain ⟨rfl, c, n⟩ := UnramifiedCriterion.roots ((L p).1.isOpen t).1 dg (isChar (L p).1 t (T.dim φ γ Y hφ hY).1) (s φ γ hφ) h
  exact (full v).2 c n

end GeneralLinearForms.Local
