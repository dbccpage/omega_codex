import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Sylvester
import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Contraction
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.HermitianCommutant
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] [StarRing (Fv F v)]
  {s : IndexInvolution ι} {J : Subgroup (GL ι (Fv F v))} {ν : ι → ℤ} {hν : ∀ a, ν (s.σ a) = -ν a} {τ τs : ι → (Fv F v)ˣ}
  {t : (PermutedInvolutionMatrix s (Fv F v))ˣ} {j₀ : ℕ}
theorem mul_m {κ : Type} [Fintype κ] [DecidableEq κ] {s' : IndexInvolution κ} (g g' : (PermutedInvolutionMatrix s' (Fv F v))ˣ) :
    (g * g').val.m = g.val.m * g'.val.m := rfl
theorem one_m {κ : Type} [Fintype κ] [DecidableEq κ] {s' : IndexInvolution κ} : (1 : (PermutedInvolutionMatrix s' (Fv F v))ˣ).val.m = 1 := rfl
theorem middleBlockUnit_mul (g g' : (PermutedInvolutionMatrix s (Fv F v))ˣ) (hg : Blk ν g.val.m) (hg' : Blk ν (g⁻¹).val.m) (hh : Blk ν g'.val.m)
    (hh' : Blk ν (g'⁻¹).val.m) (h1 : Blk ν (g * g').val.m) (h1' : Blk ν ((g * g')⁻¹).val.m) :
    middleBlockUnit hν (g * g') h1 h1' = middleBlockUnit hν g hg hg' * middleBlockUnit hν g' hh hh' :=
  Units.ext (by show res ν (g.val.m * g'.val.m) = res ν g.val.m * res ν g'.val.m; exact res_mul hg _)
theorem middleBlockUnit_inv (g : (PermutedInvolutionMatrix s (Fv F v))ˣ) (hg : Blk ν g.val.m) (hg' : Blk ν (g⁻¹).val.m) (h1 : Blk ν (g⁻¹⁻¹).val.m) :
    middleBlockUnit hν g⁻¹ hg' h1 = (middleBlockUnit hν g hg hg')⁻¹ := rfl
theorem Setup.exists_threeBlock_unit (S : Setup s J ν hν τ τs t j₀) {m₁ : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hm₁ : tg s m₁ ∈ J ⊓ weightLeviGL v ν)
    (d₀ : (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ) : ∃ d₁ : (PermutedInvolutionMatrix s (Fv F v))ˣ,
    d₁.val.m = pp3 ν ((star t * (twistedNorm₂ t * m₁)).val.m) (t.val.m * ext ν d₀.val.m) t.val.m ∧
    (d₁⁻¹).val.m = pp3 ν (((star t * (twistedNorm₂ t * m₁))⁻¹).val.m) (ext ν (d₀⁻¹).val.m * (t⁻¹).val.m) (t⁻¹).val.m := by
  have hb1 : Blk ν m₁.val.m := blk_of_lev (Subgroup.mem_inf.1 hm₁).2
  have hb1' : Blk ν (m₁⁻¹).val.m := blk_of_lev (inv_mem (Subgroup.mem_inf.1 hm₁).2)
  have hA : Blk ν (star t * (twistedNorm₂ t * m₁)).val.m := S.blk_st.mul (S.blk_s.mul hb1)
  have hA' : Blk ν ((star t * (twistedNorm₂ t * m₁))⁻¹).val.m := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, mul_m, mul_m]
    refine (hb1'.mul ?_).mul ?_
    · have : Blk ν ((twistedNorm₂ t)⁻¹).val.m := by
        have e : (twistedNorm₂ t)⁻¹ = star (twistedNorm₂ t) := (eq_inv_of_mul_eq_one_left S.s_unit).symm
        rw [e, stM_val]; exact S.blk_s.stM hν
      exact this
    · have e : ((star t)⁻¹).val.m = stM s (t⁻¹).val.m := by rw [← star_inv]; rfl
      rw [e]; exact S.blk_val_inv.stM hν
  have hB : Blk ν (t.val.m * ext ν d₀.val.m) := S.blk_t.mul (Blk.ext _)
  have e1 : pp3 ν ((star t * (twistedNorm₂ t * m₁)).val.m) (t.val.m * ext ν d₀.val.m) t.val.m *
      pp3 ν (((star t * (twistedNorm₂ t * m₁))⁻¹).val.m) (ext ν (d₀⁻¹).val.m * (t⁻¹).val.m) (t⁻¹).val.m = 1 := by
    rw [pp3_mul_pp3 hA hB S.blk_t, ← mul_m, mul_inv_cancel, one_m, ← mul_m, mul_inv_cancel, one_m,
      Matrix.mul_assoc, ← Matrix.mul_assoc (ext ν _), ← ext_mul, ← mul_m, mul_inv_cancel, one_m, ext_one,
      Matrix.one_mul, ← mul_m, mul_inv_cancel, one_m, pp3_self]
  have e2 : pp3 ν (((star t * (twistedNorm₂ t * m₁))⁻¹).val.m) (ext ν (d₀⁻¹).val.m * (t⁻¹).val.m) (t⁻¹).val.m *
      pp3 ν ((star t * (twistedNorm₂ t * m₁)).val.m) (t.val.m * ext ν d₀.val.m) t.val.m = 1 := by
    rw [pp3_mul_pp3 hA' ((Blk.ext _).mul S.blk_val_inv) S.blk_val_inv, ← mul_m, inv_mul_cancel, one_m, ← mul_m, inv_mul_cancel,
      one_m, Matrix.mul_assoc, ← Matrix.mul_assoc (t⁻¹).val.m, ← mul_m, inv_mul_cancel, one_m, Matrix.one_mul,
      ← ext_mul, ← mul_m, inv_mul_cancel, one_m, ext_one, pp3_self]
  exact ⟨⟨(pp3 ν ((star t * (twistedNorm₂ t * m₁)).val.m) (t.val.m * ext ν d₀.val.m) t.val.m : PermutedInvolutionMatrix s (Fv F v)),
    (pp3 ν (((star t * (twistedNorm₂ t * m₁))⁻¹).val.m) (ext ν (d₀⁻¹).val.m * (t⁻¹).val.m) (t⁻¹).val.m : PermutedInvolutionMatrix s (Fv F v)),
    e1, e2⟩, rfl, rfl⟩
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] [StarRing (Fv F v)]
  {s : IndexInvolution ι} {J : Subgroup (GL ι (Fv F v))} {ν : ι → ℤ} {hν : ∀ a, ν (s.σ a) = -ν a} {τ τs : ι → (Fv F v)ˣ}
  {t : (PermutedInvolutionMatrix s (Fv F v))ˣ} {j₀ : ℕ}
abbrev J0 (s : IndexInvolution ι) (hν : ∀ a, ν (s.σ a) = -ν a) (j₀ : ℕ) : Subgroup (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ :=
  NormCongruenceLevel (zeroWeightInvolution s hν) (fun _ _ => j₀) (unif v).val
theorem f0_eq {κ : Type} [Fintype κ] [DecidableEq κ] {s' : IndexInvolution κ} (K : Subgroup (PermutedInvolutionMatrix s' (Fv F v))ˣ) :
    (fun g => if g ∈ K ⊓ UnitarySubgroupOfUnits _ then (1 : ℂ) else 0) = fun g => if g ∈ DoubleCosetSet₃ (K ⊓ UnitarySubgroupOfUnits _) 1 then 1 else 0 :=
  funext fun g => by simp only [mem_doubleCoset_one_iff]
theorem d0_mem {κ : Type} [Fintype κ] [DecidableEq κ] {s' : IndexInvolution κ} {K : Subgroup (PermutedInvolutionMatrix s' (Fv F v))ˣ}
    {γ d : (PermutedInvolutionMatrix s' (Fv F v))ˣ} (H : MatchingRealisedBy K (fun g => if g ∈ K ⊓ UnitarySubgroupOfUnits _ then 1 else 0) (fun x => if x ∈ K then 1 else 0) γ d)
    (hγ : γ ∈ K) (hu : star γ * γ = 1) : d ∈ K := by
  obtain ⟨-, H⟩ := H
  obtain ⟨-, Hx⟩ := H 1 (star_one _) (by rw [mul_one]; exact hu)
  have hφ := Hx 1
  rw [f0_eq, Phi_ind, if_pos ⟨1, one_mem _, by simp, by
    rw [mem_doubleCoset_one_iff]; simpa using Subgroup.mem_inf.2 ⟨hγ, hu⟩⟩] at hφ
  simp only [star_one, one_mul, mul_one] at hφ
  by_contra hd; rw [if_neg hd] at hφ; exact zero_ne_one hφ
theorem star_mul_self_eq_one_of_mem_unitary {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h : tg s g ∈ UUg s) : star g * g = 1 := tg_mem_UUg_iff.1 h
theorem exists_threeBlock_form_of_conj_sylvester (S : Setup s J ν hν τ τs t j₀) {m₁ m₂ : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hm₁ : tg s m₁ ∈ J ⊓ weightLeviGL v ν)
    (hm₂ : tg s m₂ ∈ J ⊓ weightLeviGL v ν) {γ₀ d₀ : (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ} (hγ₀ : γ₀.val.m = res ν m₁.val.m)
    {K : Subgroup (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ} {f φ : (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ → ℂ} (hd₀ : MatchingRealisedBy K f φ γ₀ d₀)
    {d₁ : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hd₁ : d₁.val.m = pp3 ν ((star t * (twistedNorm₂ t * m₁)).val.m) (t.val.m * ext ν d₀.val.m) t.val.m)
    (W : (PermutedInvolutionMatrix s (Fv F v))ˣ) (eW : W⁻¹ * (twistedNorm₂ t * m₁) * W = twistedNorm₂ t * m₂) :
    Blk ν W.val.m ∧ Blk ν (W⁻¹).val.m ∧ ∃ γ' d' : (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ, γ'.val.m = res ν m₂.val.m ∧ MatchingRealisedBy K f φ γ' d' ∧
      (W⁻¹ * d₁ * W).val.m = pp3 ν ((star t * (twistedNorm₂ t * m₂)).val.m) (t.val.m * ext ν d'.val.m) t.val.m := by
  have hb1 : Blk ν m₁.val.m := blk_of_lev (Subgroup.mem_inf.1 hm₁).2
  have hBW' : Blk ν (W⁻¹).val.m := S.block_of_sylvester_intertwine hm₁ hm₂ (w := (W⁻¹).val.m) (by
    have : W⁻¹ * (twistedNorm₂ t * m₁) = (twistedNorm₂ t * m₂) * W⁻¹ := by rw [← eW]; group
    exact congrArg (fun g : (PermutedInvolutionMatrix s (Fv F v))ˣ => g.val.m) this)
  have hBW : Blk ν W.val.m := S.block_of_sylvester_intertwine hm₂ hm₁ (w := W.val.m) (by
    have : W * (twistedNorm₂ t * m₂) = (twistedNorm₂ t * m₁) * W := by rw [← eW]; group
    exact congrArg (fun g : (PermutedInvolutionMatrix s (Fv F v))ˣ => g.val.m) this)
  have em : W⁻¹ * m₁ * W = m₂ := by
    have hc : W⁻¹ * twistedNorm₂ t = twistedNorm₂ t * W⁻¹ := Units.ext (S.s_comm hBW').symm
    have : twistedNorm₂ t * (W⁻¹ * m₁ * W) = W⁻¹ * (twistedNorm₂ t * m₁) * W := by
      calc twistedNorm₂ t * (W⁻¹ * m₁ * W) = (twistedNorm₂ t * W⁻¹) * m₁ * W := by simp only [mul_assoc]
        _ = (W⁻¹ * twistedNorm₂ t) * m₁ * W := by rw [hc]
        _ = _ := by simp only [mul_assoc]
    rw [eW] at this; exact mul_left_cancel this
  refine ⟨hBW, hBW', _, _, ?_, matchingRealisedBy_conj hd₀ (middleBlockUnit hν W hBW hBW'), ?_⟩
  · show res ν (W⁻¹).val.m * γ₀.val.m * res ν W.val.m = _
    rw [hγ₀, ← res_mul hBW', ← res_mul (hBW'.mul hb1), ← em]; rfl
  have eA : (W⁻¹).val.m * (star t * (twistedNorm₂ t * m₁)).val.m * W.val.m = (star t * (twistedNorm₂ t * m₂)).val.m := by
    have : W⁻¹ * (star t * (twistedNorm₂ t * m₁)) * W = star t * (twistedNorm₂ t * m₂) := by
      calc W⁻¹ * (star t * (twistedNorm₂ t * m₁)) * W = (W⁻¹ * star t) * (twistedNorm₂ t * m₁) * W := by simp only [mul_assoc]
        _ = (star t * W⁻¹) * (twistedNorm₂ t * m₁) * W := by rw [(Units.ext (S.st_comm hBW') : star t * W⁻¹ = W⁻¹ * star t)]
        _ = star t * (W⁻¹ * (twistedNorm₂ t * m₁) * W) := by simp only [mul_assoc]
        _ = _ := by rw [eW]
    exact congrArg (fun g : (PermutedInvolutionMatrix s (Fv F v))ˣ => g.val.m) this
  have eC : (W⁻¹).val.m * t.val.m * W.val.m = t.val.m := by
    rw [← S.t_comm hBW', Matrix.mul_assoc, ← mul_m, inv_mul_cancel, one_m, Matrix.mul_one]
  show (W⁻¹).val.m * d₁.val.m * W.val.m = _
  rw [hd₁, mul_pp3 hBW', pp3_mul_right, eA, eC]
  refine eq_pp3_of_rows (fun a h b => pp3_apply_of_pos h b) (fun a ha b => ?_) (fun a h b => pp3_apply_of_neg h b)
  rw [pp3_apply_of_eq_zero ha]
  refine mid_eq ((hBW'.mul (S.blk_t.mul (Blk.ext _))).mul hBW) (S.blk_t.mul (Blk.ext _)) ?_ a b ha
  rw [← Matrix.mul_assoc (W⁻¹).val.m, ← S.t_comm hBW', Matrix.mul_assoc, Matrix.mul_assoc, res_mul S.blk_t,
    res_mul S.blk_t, res_ext, res_mul hBW', res_mul (Blk.ext _), res_ext, ← Matrix.mul_assoc (res ν (W⁻¹).val.m)]
  rfl
theorem exists_eq_mul_mem_comap_of_threeBlock (S : Setup s J ν hν τ τs t j₀) {m : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hm : tg s m ∈ J ⊓ weightLeviGL v ν) (hU : star m * m = 1)
    {γ₀ d₀ : (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ} (hγ₀ : γ₀.val.m = res ν m.val.m)
    (hd₀ : MatchingRealisedBy (J0 s hν j₀) (fun g => if g ∈ J0 s hν j₀ ⊓ UnitarySubgroupOfUnits _ then 1 else 0) (fun x => if x ∈ J0 s hν j₀ then 1 else 0)
      γ₀ d₀)
    {d : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hd : d.val.m = pp3 ν ((star t * (twistedNorm₂ t * m)).val.m) (t.val.m * ext ν d₀.val.m) t.val.m) :
    ∃ X ∈ J.comap (tg s).toMonoidHom, d = t * X := by
  have hb : Blk ν m.val.m := blk_of_lev (Subgroup.mem_inf.1 hm).2
  obtain ⟨Z, hZ, eZ⟩ := S.exists_middleBlock _ hm
  have hγJ : γ₀ ∈ J0 s hν j₀ := by
    have : γ₀ = Z := Units.ext (hγ₀.trans eZ.symm)
    rw [this]; exact hZ
  have hγU : star γ₀ * γ₀ = 1 := Units.ext (by
    show (star γ₀).val.m * γ₀.val.m = (1 : Matrix _ _ _)
    rw [stM_val, hγ₀, ← res_stM, ← res_mul (hb.stM hν), ← stM_val, ← mul_m, hU, one_m, res_one])
  obtain ⟨X₀, hX₀, eX₀⟩ := (S.mid _).1 (d0_mem hd₀ hγJ hγU)
  have hX₀l : X₀ ∈ J ⊓ weightLeviGL v ν := Subgroup.mem_inf.2 ⟨hX₀, mem_weightLeviGL.2 fun a b e => by rw [eX₀]; exact Blk.ext _ a b e⟩
  obtain ⟨X, hX, eX⟩ := S.patch (tg s m) X₀ 1 hm hX₀l (one_mem _)
  refine ⟨(tg s).symm X, hX, Units.ext ?_⟩
  show d.val.m = t.val.m * X.val
  rw [eX, eX₀, hd, mul_pp3 S.blk_t, ← mul_assoc, star_mul_nrmT S t, Units.val_one, Matrix.mul_one]
  rfl
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
def CoreFP : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] (ι : Type) [Fintype ι]
  [DecidableEq ι] (s : IndexInvolution ι) (J : Subgroup (GL ι (Fv F v))) (ν : ι → ℤ) (hν : ∀ a, ν (s.σ a) = -ν a)
  (τ τs : ι → (Fv F v)ˣ) (t : (PermutedInvolutionMatrix s (Fv F v))ˣ) (j₀ : ℕ), Setup s J ν hν τ τs t j₀ →
  ∀ (m m₀ : (PermutedInvolutionMatrix s (Fv F v))ˣ), tg s m ∈ J ⊓ weightLeviGL v ν → tg s m₀ ∈ J ⊓ weightLeviGL v ν →
  ∀ (γ₀ d₀ : (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ), γ₀.val.m = res ν m.val.m →
  MatchingRealisedBy (NormCongruenceLevel (zeroWeightInvolution s hν) (fun _ _ => j₀) (unif v).val)
    (fun g => if g ∈ NormCongruenceLevel (zeroWeightInvolution s hν) (fun _ _ => j₀) (unif v).val ⊓ UnitarySubgroupOfUnits _ then 1 else 0)
    (fun x => if x ∈ NormCongruenceLevel (zeroWeightInvolution s hν) (fun _ _ => j₀) (unif v).val then 1 else 0) γ₀ d₀ →
  ∀ d h : (PermutedInvolutionMatrix s (Fv F v))ˣ, d.val.m = pp3 ν ((star t * (twistedNorm₂ t * m)).val.m) (t.val.m * ext ν d₀.val.m) t.val.m →
  star h = h → Blk ν h.val.m → Blk ν (h⁻¹).val.m → star (twistedNorm₂ t * m) * h * (twistedNorm₂ t * m) = h → h * d = t * m₀ →
  ∃ j ∈ J.comap (tg s).toMonoidHom, h = star j * j ∧
    j * (twistedNorm₂ t * m) * j⁻¹ ∈ DoubleCosetSet₃ (J.comap (tg s).toMonoidHom ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ t)
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
open LocalDoubleCosetMatching SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
theorem core_equivalence_forward : LocalDoubleCosetMatching.CoreFP := by
  intro F _ _ v _ ι _ _ s J ν hν τ τs t j₀ S m m₀ hm hm₀ γ₀ d₀ hγ hMt d h hd hs hB hB' hu e
  have hM : Blk ν m.val.m := blk_of_lev (Subgroup.mem_inf.1 hm).2
  have hM0 : Blk ν m₀.val.m := blk_of_lev (Subgroup.mem_inf.1 hm₀).2
  have hHs : stM s h.val.m = h.val.m := by rw [← stM_val, hs]
  have hE : h.val.m * d.val.m = t.val.m * m₀.val.m := congrArg (fun u => (Units.val u).m) e
  rw [hd, mul_pp3 hB] at hE
  have hrow : ∀ a, ν a < 0 → ∀ b, h.val.m a b = m₀.val.m a b := by
    intro a ha b
    have k : (h.val.m * t.val.m) a b = (t.val.m * m₀.val.m) a b := by rw [← hE, pp3_apply_of_neg ha]
    rw [← S.t_comm hB, S.t_val, diagonal_mul, diagonal_mul] at k
    exact mul_left_cancel₀ (τ a).ne_zero k
  have hP : h.val.m = pp3 ν h.val.m h.val.m m₀.val.m :=
    eq_pp3_of_rows (fun _ _ _ => rfl) (fun _ _ _ => rfl) hrow
  have hP' : stM s (pp3 ν h.val.m h.val.m m₀.val.m) = pp3 ν (stM s m₀.val.m) (stM s h.val.m) (stM s h.val.m) :=
    stM_pp3 hν hB hB hM0
  have hFull : h.val.m = pp3 ν (stM s m₀.val.m) (ext ν (res ν h.val.m)) m₀.val.m := by
    refine eq_pp3_of_rows (fun a ha b => ?_) (fun a ha b => ?_) hrow
    · calc h.val.m a b = stM s (pp3 ν h.val.m h.val.m m₀.val.m) a b := by rw [← hP, hHs]
        _ = stM s m₀.val.m a b := by rw [hP', pp3_apply_of_pos ha]
    · exact mid_eq hB (Blk.ext _) (res_ext _).symm a b ha
  have hmid : res ν h.val.m * d₀.val.m = res ν m₀.val.m := by
    have e0 : res ν h.val.m * d₀.val.m = res ν (h.val.m * ext ν d₀.val.m) := by rw [res_mul hB, res_ext]
    rw [e0]
    refine Matrix.ext fun a b => ?_
    have k : (h.val.m * (t.val.m * ext ν d₀.val.m)) a.1 b.1 = (t.val.m * m₀.val.m) a.1 b.1 := by
      rw [← hE, pp3_apply_of_eq_zero a.2]
    rw [← Matrix.mul_assoc, ← S.t_comm hB, Matrix.mul_assoc, S.t_val, diagonal_mul, diagonal_mul] at k
    exact mul_left_cancel₀ (τ a.1).ne_zero k
  have hcS : ∀ X, Blk ν X → (twistedNorm₂ t).val.m * X = X * (twistedNorm₂ t).val.m := fun X h => S.s_comm h
  have hHG : stM s ((twistedNorm₂ t).val.m * m.val.m) * h.val.m * ((twistedNorm₂ t).val.m * m.val.m) = h.val.m :=
    congrArg (fun u => (Units.val u).m) hu
  have hsu : stM s (twistedNorm₂ t).val.m * (twistedNorm₂ t).val.m = 1 := congrArg (fun u => (Units.val u).m) S.s_unit
  have es : stM s (twistedNorm₂ t).val.m * h.val.m * (twistedNorm₂ t).val.m = h.val.m := by
    rw [Matrix.mul_assoc, ← hcS _ hB, ← Matrix.mul_assoc, hsu, Matrix.one_mul]
  have hum : stM s m.val.m * h.val.m * m.val.m = h.val.m := by
    calc stM s m.val.m * h.val.m * m.val.m
        = stM s m.val.m * (stM s (twistedNorm₂ t).val.m * h.val.m * (twistedNorm₂ t).val.m) * m.val.m := by rw [es]
      _ = stM s ((twistedNorm₂ t).val.m * m.val.m) * h.val.m * ((twistedNorm₂ t).val.m * m.val.m) := by
        rw [stM_mul]; simp only [Matrix.mul_assoc]
      _ = _ := hHG
  have hr : stM (zeroWeightInvolution s hν) (res ν h.val.m) = res ν h.val.m := by rw [← res_stM, hHs]
  have hs₀ : star (middleBlockUnit hν h hB hB') = middleBlockUnit hν h hB hB' := Units.ext hr
  have hu₀ : star γ₀ * middleBlockUnit hν h hB hB' * γ₀ = middleBlockUnit hν h hB hB' := by
    refine Units.ext ?_
    show stM (zeroWeightInvolution s hν) γ₀.val.m * res ν h.val.m * γ₀.val.m = res ν h.val.m
    rw [hγ, ← res_stM, ← res_mul (hM.stM hν), ← res_mul ((hM.stM hν).mul hB), hum]
  obtain ⟨Z, hZ, eZ⟩ := S.exists_middleBlock (tg s m₀) hm₀
  have hZd : middleBlockUnit hν h hB hB' * d₀ = Z := Units.ext (hmid.trans eZ.symm)
  obtain ⟨j₁, hj₁, ej₁⟩ : ∃ j₁ ∈ NormCongruenceLevel (zeroWeightInvolution s hν) (fun _ _ => j₀) (unif v).val,
      middleBlockUnit hν h hB hB' = star j₁ * j₁ := by
    obtain ⟨-, H⟩ := hMt
    obtain ⟨-, Hx⟩ := H _ hs₀ hu₀
    have hφ := Hx 1
    have e0 : (fun g => if g ∈ NormCongruenceLevel (zeroWeightInvolution s hν) (fun _ _ => j₀) (unif v).val ⊓ UnitarySubgroupOfUnits _ then (1 : ℂ) else 0) =
        fun g => if g ∈ DoubleCosetSet₃ (NormCongruenceLevel (zeroWeightInvolution s hν) (fun _ _ => j₀) (unif v).val ⊓ UnitarySubgroupOfUnits _) 1 then 1 else 0 :=
      funext fun g => by simp only [mem_doubleCoset_one_iff]
    rw [e0, Phi_ind] at hφ
    simp only [star_one, one_mul, mul_one, inv_one, hZd] at hφ
    rw [if_pos hZ] at hφ
    by_contra hn
    rw [if_neg (fun ⟨j, hj, ej, _⟩ => hn ⟨j, hj, ej⟩)] at hφ
    exact one_ne_zero hφ
  obtain ⟨X, hX, eX⟩ := (S.mid j₁).1 hj₁
  have hXl : X ∈ weightLeviGL v ν := mem_weightLeviGL.2 fun a b e => by
    rw [eX]; exact Blk.ext _ a b e
  have hsJ : tg s (star m₀) ∈ J ⊓ weightLeviGL v ν :=
    Subgroup.mem_inf.2 ⟨S.Js _ (Subgroup.mem_inf.1 hm₀).1, lev_of_blk (hM0.stM hν)⟩
  obtain ⟨Y, hY, eY⟩ := S.patch (tg s (star m₀)) X 1 hsJ (Subgroup.mem_inf.2 ⟨hX, hXl⟩) (one_mem _)
  rw [eX] at eY
  obtain ⟨j, ej⟩ : ∃ j : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s j = Y := ⟨(tg s).symm Y, (tg s).apply_symm_apply Y⟩
  have hjm : j.val.m = pp3 ν (stM s m₀.val.m) (ext ν j₁.val.m) 1 := by
    have : j.val.m = Y.val := by rw [← ej]; rfl
    rw [this, eY]; rfl
  have hjB : Blk ν j.val.m := by rw [hjm]; exact (hM0.stM hν).pp3 (Blk.ext _) Blk.one
  have hjJ : j ∈ J.comap (tg s).toMonoidHom := by
    show tg s j ∈ J
    rw [ej]; exact hY
  have hjj : h = star j * j := by
    refine Units.ext ?_
    show h.val.m = stM s j.val.m * j.val.m
    have e1 : stM (zeroWeightInvolution s hν) j₁.val.m * j₁.val.m = res ν h.val.m :=
      (congrArg (fun u => (Units.val u).m) ej₁).symm
    rw [hjm, stM_pp3 hν (hM0.stM hν) (Blk.ext _) Blk.one, stM_one, stM_stM, stM_ext (hν := hν),
      pp3_mul_pp3 Blk.one (Blk.ext _) hM0, Matrix.one_mul, Matrix.mul_one, ← ext_mul, e1]
    exact hFull
  refine ⟨j, hjJ, hjj, ?_⟩
  have hjs : j * twistedNorm₂ t = twistedNorm₂ t * j := Units.ext (S.s_comm hjB).symm
  have hmJ : m ∈ J.comap (tg s).toMonoidHom := (Subgroup.mem_inf.1 hm).1
  have hu1 : j * m * j⁻¹ ∈ J.comap (tg s).toMonoidHom := mul_mem (mul_mem hjJ hmJ) (inv_mem hjJ)
  have e1 : j * (twistedNorm₂ t * m) * j⁻¹ = twistedNorm₂ t * (j * m * j⁻¹) := by
    rw [← mul_assoc j, hjs]; simp only [mul_assoc]
  have hg : star (j * (twistedNorm₂ t * m) * j⁻¹) * (j * (twistedNorm₂ t * m) * j⁻¹) = 1 := by
    have key : star (twistedNorm₂ t * m) * (star j * j) * (twistedNorm₂ t * m) = star j * j := by rw [← hjj]; exact hu
    calc star (j * (twistedNorm₂ t * m) * j⁻¹) * (j * (twistedNorm₂ t * m) * j⁻¹)
        = star j⁻¹ * (star (twistedNorm₂ t * m) * (star j * j) * (twistedNorm₂ t * m)) * j⁻¹ := by
          generalize twistedNorm₂ t * m = g
          simp only [star_mul, mul_assoc]
      _ = star j⁻¹ * (star j * j) * j⁻¹ := by rw [key]
      _ = 1 := by rw [star_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel]
  have hu2 : star (j * m * j⁻¹) * (j * m * j⁻¹) = 1 := by
    rw [e1, star_mul] at hg
    calc star (j * m * j⁻¹) * (j * m * j⁻¹)
        = star (j * m * j⁻¹) * (star (twistedNorm₂ t) * twistedNorm₂ t) * (j * m * j⁻¹) := by rw [S.s_unit, mul_one]
      _ = _ := by rw [← hg]; simp only [mul_assoc]
  exact ⟨1, one_mem _, j * m * j⁻¹, Subgroup.mem_inf.2 ⟨hu1, hu2⟩, by rw [e1, one_mul]⟩
end UnitaryBaseChange
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
section ring
variable {R : Type} [Ring R] [StarRing R] {γ h δ : Rˣ}
theorem inv_conj (e : star γ * h * γ = h) (x : Rˣ) :
    star (x⁻¹ * γ * x) * (star x * h * x) * (x⁻¹ * γ * x) = star x * h * x := by
  calc _ = star x * (star γ * h * γ) * x := by simp only [star_mul, star_inv]; group
    _ = _ := by rw [e]
theorem nrm_conj (e : star δ * γ = δ) (x : Rˣ) : star (star x * δ * x) * (x⁻¹ * γ * x) = star x * δ * x := by
  calc _ = star x * (star δ * γ) * x := by simp only [star_mul, star_star]; group
    _ = _ := by rw [e]
theorem herm_conj (e : star h = h) (x : Rˣ) : star (star x * h * x) = star x * h * x := by
  simp only [star_mul, star_star, e, mul_assoc]
end ring
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] [StarRing (Fv F v)]
  {s : IndexInvolution ι} {J : Subgroup (GL ι (Fv F v))} {ν : ι → ℤ} {hν : ∀ a, ν (s.σ a) = -ν a} {τ τs : ι → (Fv F v)ˣ}
  {t : (PermutedInvolutionMatrix s (Fv F v))ˣ} {j₀ : ℕ}
theorem Setup.star_mem (S : Setup s J ν hν τ τs t j₀) {m : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hm : tg s m ∈ J ⊓ weightLeviGL v ν) :
    tg s (star m) ∈ J ⊓ weightLeviGL v ν :=
  Subgroup.mem_inf.2 ⟨S.Js _ (Subgroup.mem_inf.1 hm).1, star_lev hν (Subgroup.mem_inf.1 hm).2⟩
theorem blk_inv {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h : Blk ν g.val.m) : Blk ν (g⁻¹).val.m := blk_of_lev (inv_mem (lev_of_blk h))
theorem fwd (S : Setup s J ν hν τ τs t j₀) {δ g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hδ : δ ∈ DoubleCosetSet₃ (J.comap (tg s).toMonoidHom) t)
    (e : star δ * g = δ) : ∃ y ∈ J.comap (tg s).toMonoidHom, ∃ m₀ m₂ : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s m₀ ∈ J ⊓ weightLeviGL v ν ∧
      tg s m₂ ∈ J ⊓ weightLeviGL v ν ∧ star y * δ * y = t * m₀ ∧ y⁻¹ * g * y = twistedNorm₂ t * m₂ := by
  obtain ⟨y, hy, m₀, hm₀, e0⟩ := exists_twisted_conj_eq_mul_levi S hδ
  have hs : tg s (star m₀)⁻¹ ∈ J ⊓ weightLeviGL v ν := inv_mem (S.star_mem hm₀)
  refine ⟨y, hy, m₀, (star m₀)⁻¹ * m₀, hm₀, mul_mem hs hm₀, e0, ?_⟩
  have e1 := nrm_conj e y
  rw [e0, star_mul] at e1
  have hc : t * (star m₀)⁻¹ = (star m₀)⁻¹ * t := Units.ext (S.t_comm (blk_of_lev (Subgroup.mem_inf.1 hs).2))
  calc y⁻¹ * g * y = (star t)⁻¹ * (star m₀)⁻¹ * (star m₀ * star t * (y⁻¹ * g * y)) := by group
    _ = (star t)⁻¹ * ((star m₀)⁻¹ * t) * m₀ := by rw [e1]; simp only [mul_assoc]
    _ = _ := by rw [← hc]; simp only [twistedNorm₂, mul_assoc]
theorem blockDiagonal_and_invariant_of_invariant_form (S : Setup s J ν hν τ τs t j₀) {m h : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hm : tg s m ∈ J ⊓ weightLeviGL v ν)
    (e : star (twistedNorm₂ t * m) * h * (twistedNorm₂ t * m) = h) : Blk ν h.val.m ∧ star m * h * m = h := by
  have hs : tg s (star m)⁻¹ ∈ J ⊓ weightLeviGL v ν := inv_mem (S.star_mem hm)
  have es : star (twistedNorm₂ t) = (twistedNorm₂ t)⁻¹ := eq_inv_of_mul_eq_one_left S.s_unit
  rw [star_mul, es] at e
  have hb : Blk ν h.val.m := S.block_of_sylvester_intertwine hm hs (w := h.val.m) (by
    have : h * (twistedNorm₂ t * m) = (twistedNorm₂ t * (star m)⁻¹) * h := by
      calc _ = (twistedNorm₂ t * (star m)⁻¹) * (star m * (twistedNorm₂ t)⁻¹ * h * (twistedNorm₂ t * m)) := by group
        _ = _ := by rw [e]
    exact congrArg (fun g : (PermutedInvolutionMatrix s (Fv F v))ˣ => g.val.m) this)
  have hc : twistedNorm₂ t * h = h * twistedNorm₂ t := Units.ext (S.s_comm hb)
  refine ⟨hb, ?_⟩
  calc star m * h * m = star m * (twistedNorm₂ t)⁻¹ * (twistedNorm₂ t * h) * m := by group
    _ = star m * (twistedNorm₂ t)⁻¹ * h * (twistedNorm₂ t * m) := by rw [hc]; simp only [mul_assoc]
    _ = h := e
theorem matching_doubleCoset_indicators_norm_mul (hF : CoreFP) (S : Setup s J ν hν τ τs t j₀) (CU : Ctx (J ⊓ UUg s) ν τs)
    (T : T1 (zeroWeightInvolution s hν) (Fv F v) (unif v).val j₀) {m₁ : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hm₁ : tg s m₁ ∈ J ⊓ weightLeviGL v ν)
    (hsep : (twistedNorm₂ t * m₁).val.m.charpoly.Separable)
    (hh : ∃ h, star h = h ∧ star (twistedNorm₂ t * m₁) * h * (twistedNorm₂ t * m₁) = h) :
    ∃ d, MatchingRealisedBy (J.comap (tg s).toMonoidHom)
      (fun g => if g ∈ DoubleCosetSet₃ (J.comap (tg s).toMonoidHom ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ t) then 1 else 0)
      (fun x => if x ∈ DoubleCosetSet₃ (J.comap (tg s).toMonoidHom) t then 1 else 0) (twistedNorm₂ t * m₁) d := by
  have hb1 : Blk ν m₁.val.m := blk_of_lev (Subgroup.mem_inf.1 hm₁).2
  obtain ⟨h₁, hh₁, eh₁⟩ := hh
  obtain ⟨hbh, eh₁'⟩ := blockDiagonal_and_invariant_of_invariant_form S hm₁ eh₁
  obtain ⟨d₀, hd₀, -⟩ := T (middleBlockUnit hν m₁ hb1 (blk_inv hb1))
    (S.sep (tg s m₁) (Subgroup.mem_inf.1 hm₁).2 (by rw [← S.hs]; exact hsep))
    ⟨middleBlockUnit hν h₁ hbh (blk_inv hbh), Units.ext (by
      show stM (zeroWeightInvolution s hν) (res ν h₁.val.m) = res ν h₁.val.m
      rw [← res_stM, ← stM_val, hh₁]), Units.ext (by
      show stM (zeroWeightInvolution s hν) (res ν m₁.val.m) * res ν h₁.val.m * res ν m₁.val.m = res ν h₁.val.m
      rw [← res_stM, ← res_mul (hb1.stM hν), ← res_mul ((hb1.stM hν).mul hbh), ← stM_val, ← mul_m, ← mul_m, eh₁'])⟩
  obtain ⟨d₁, hd₁, -⟩ := S.exists_threeBlock_unit hm₁ d₀
  obtain ⟨hc, hp⟩ := UnitaryBaseChange.partOne F v ι s J ν hν τ τs t j₀ S m₁ hm₁ _ d₀ rfl hd₀.1 (fun h a b => (hd₀.2 h a b).1) d₁ hd₁
  have hp' : ∀ h, star h = h → star (twistedNorm₂ t * m₁) * h * (twistedNorm₂ t * m₁) = h → star (h * d₁) * (twistedNorm₂ t * m₁) = h * d₁ :=
    fun h a b => hp h a (blockDiagonal_and_invariant_of_invariant_form S hm₁ b).1 b
  refine ⟨d₁, matchingRealisedBy_indicator _ _ _ _ _ hc hp' fun h a b x => ⟨fun H => ?_, fun ⟨j, hj, ej, H⟩ => ?_⟩⟩
  · obtain ⟨y, hy, m₀, m₂, hm₀, hm₂, e0, e2⟩ := fwd S H (nrm_conj (hp' h a b) x)
    have eW : (x * y)⁻¹ * (twistedNorm₂ t * m₁) * (x * y) = twistedNorm₂ t * m₂ := by rw [← e2]; group
    obtain ⟨-, -, γ', d', hγ', hd', ed⟩ := exists_threeBlock_form_of_conj_sylvester S hm₁ hm₂ rfl hd₀ hd₁ (x * y) eW
    have ei := inv_conj b (x * y)
    rw [eW] at ei
    have hb2 := (blockDiagonal_and_invariant_of_invariant_form S hm₂ ei).1
    obtain ⟨j, hj, ej, hD⟩ := hF F v ι s J ν hν τ τs t j₀ S m₂ m₀ hm₂ hm₀ γ' d' hγ' hd' _ _ ed (herm_conj a _) hb2
      (blk_inv hb2) ei (by rw [← e0, star_mul]; group)
    refine ⟨j * y⁻¹, mul_mem hj (inv_mem hy), ?_, ?_⟩
    · calc star x * h * x = (star y)⁻¹ * (star (x * y) * h * (x * y)) * y⁻¹ := by rw [star_mul]; group
        _ = _ := by rw [ej, star_mul, star_inv]; group
    · rw [← e2] at hD; convert hD using 1; group
  · obtain ⟨u, hu, m', hm', e⟩ := exists_unitary_conj_eq_nrmT_mul_levi S CU H
    have hm'J : tg s m' ∈ J ⊓ weightLeviGL v ν :=
      Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hm').1).1, (Subgroup.mem_inf.1 hm').2⟩
    have eW : (x * j⁻¹ * u)⁻¹ * (twistedNorm₂ t * m₁) * (x * j⁻¹ * u) = twistedNorm₂ t * m' := by rw [← e]; group
    obtain ⟨-, -, γ', d', hγ', hd', ed⟩ := exists_threeBlock_form_of_conj_sylvester S hm₁ hm'J rfl hd₀ hd₁ _ eW
    obtain ⟨X, hX, eX⟩ := exists_eq_mul_mem_comap_of_threeBlock S hm'J (star_mul_self_eq_one_of_mem_unitary (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hm').1).2) hγ' hd' ed
    have huJ := (Subgroup.mem_inf.1 hu).1
    refine ⟨star j * u, mul_mem (S.Js _ hj) huJ, X * u⁻¹ * j, mul_mem (mul_mem hX (inv_mem huJ)) hj, ?_⟩
    calc star x * (h * d₁) * x = star x * h * x * (j⁻¹ * u * ((x * j⁻¹ * u)⁻¹ * d₁ * (x * j⁻¹ * u)) * u⁻¹ * j) := by group
      _ = _ := by rw [ej, eX]; group
theorem main_of (hF : CoreFP) : LocalMatchingReduction := by
  intro F _ _ v _ ι _ _ s J ν hν τ τs t j₀ S T T' γ hsep hh
  have CU : Ctx (J ⊓ UUg s) ν τs := UnitaryBaseChange.contraction_unitary F v ι s J ν τs S.hst hν S.Js (by rw [← S.hs]; exact S.s_unit) S.Cs
  by_cases P : ∃ Y m₁ : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s m₁ ∈ J ⊓ weightLeviGL v ν ∧ Y⁻¹ * γ * Y = twistedNorm₂ t * m₁
  · obtain ⟨Y, m₁, hm₁, e⟩ := P
    obtain ⟨h, a, b⟩ := hh
    obtain ⟨d, hd⟩ := matching_doubleCoset_indicators_norm_mul hF S CU T hm₁ (by
      rw [← e]
      have := Matrix.charpoly_units_conj (tg s Y⁻¹) γ.val.m
      rw [← this] at hsep
      rw [← Matrix.coe_units_inv, ← map_inv, inv_inv] at hsep
      exact hsep) ⟨_, herm_conj a Y, e ▸ inv_conj b Y⟩
    have := matchingRealisedBy_conj hd Y⁻¹
    rw [← e, show Y⁻¹⁻¹ * (Y⁻¹ * γ * Y) * Y⁻¹ = γ by group] at this
    exact ⟨_, this⟩
  · obtain ⟨d, hd, -⟩ := T' γ hsep hh
    refine ⟨d, matchingRealisedBy_indicator _ _ _ _ _ hd.1 (fun h a b => (hd.2 h a b).1) fun h a b x =>
      ⟨fun H => (P ?_).elim, fun ⟨j, _, _, H⟩ => (P ?_).elim⟩⟩
    · obtain ⟨y, -, -, m₂, -, hm₂, -, e2⟩ := fwd S H (nrm_conj (hd.2 h a b).1 x)
      exact ⟨x * y, m₂, hm₂, by rw [← e2]; group⟩
    · obtain ⟨u, -, m', hm', e⟩ := exists_unitary_conj_eq_nrmT_mul_levi S CU H
      exact ⟨x * j⁻¹ * u, m', Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hm').1).1,
        (Subgroup.mem_inf.1 hm').2⟩, by rw [← e]; group⟩
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
