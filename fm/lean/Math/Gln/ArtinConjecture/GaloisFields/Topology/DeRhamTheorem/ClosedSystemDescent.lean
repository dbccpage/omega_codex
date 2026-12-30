import Gln.ArtinConjecture.GaloisFields.Topology.DeRhamTheorem.InvariantSystemsOfForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.DeRhamInjectivity
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinGalois.DeRhamListComparison ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {k m : ℕ}

abbrev SequenceCochain (X : Setup K N) : Type := (ℕ → GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → X.δ → ℂ

def del (j : ℕ) (s : ℕ → GL (Fin N) K) : ℕ → GL (Fin N) K := fun i => if i < j then s i else s (i + 1)

def fr (k : ℕ) (s : ℕ → GL (Fin N) K) : Fin (k + 1) → GL (Fin N) K := fun i => s i.val

variable (X) in
def bk (k n : ℕ) (s : ℕ → GL (Fin N) K) : Fin (n + 1) → X.H := fun i => ptγ X (s (k + i.val))

def ex (t : Fin (k + 1) → GL (Fin N) K) : ℕ → GL (Fin N) K := fun i => t ⟨min i k, by omega⟩

def dlc (L : ℕ) (c : SequenceCochain X) : SequenceCochain X := fun s a => ∑ j ∈ Finset.range (L + 1), sg j • c (del j s) a

structure IsInvariantTruncatedCochain (L : ℕ) (c : SequenceCochain X) : Prop where
  loc : ∀ s s', (∀ i < L, s i = s' i) → c s = c s'
  eqv : ∀ g s a, c (fun i => g * s i) (iK K N g * a) = X.ρ false g *ᵥ c s a
  lev : ∀ u ∈ X.U, ∀ s a, c s (a * u) = c s a

def per (k n : ℕ) (F : Sys X k n) : SequenceCochain X := fun s a => ArtinGalois.StokesWedgeAlexanderWhitney.gI (F (fr k s) · a) (bk X k n s)

theorem convexHull_range_bk_subset_cone (k n : ℕ) (s : ℕ → GL (Fin N) K) : convexHull ℝ (Set.range (bk X k n s)) ⊆ X.cone :=
  ArtinGaloisProofs.WhitneyFormSplit.hull_cone fun _ => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _

theorem per_congr {n : ℕ} {F G : Sys X k n} (h : ∀ t, ∀ x ∈ X.cone, ∀ a, F t x a = G t x a) : per k n F = per k n G := by
  funext s a
  exact simplexFormIntegral_congr fun t ht => h _ _ (convexHull_range_bk_subset_cone k n s (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull ht)) a

theorem per_cc {n : ℕ} {F : Sys X k n} (h : IsSmoothInvariantSystem X F) : IsInvariantTruncatedCochain (k + n + 1) (per k n F) where
  loc s s' e := by
    have e1 : fr k s = fr k s' := funext fun i => e _ (by have := i.isLt; omega)
    have e2 : bk X k n s = bk X k n s' := funext fun i => congrArg (ptγ X) (e (k + i.val) (by have := i.isLt; omega))
    funext a; simp only [per, e1, e2]
  eqv g s a := by
    have e : bk X k n (fun i => g * s i) = fun i => ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X g (bk X k n s i) :=
      funext fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mul X g _
    show ArtinGalois.StokesWedgeAlexanderWhitney.gI (F (fun i => g * fr k s i) · (iK K N g * a)) (bk X k n (fun i => g * s i)) = _
    rw [e]
    exact simplexFormIntegral_equivariant (ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X g) (rhoL X g) (h.smooth _ a).continuousOn (fun x hx v => h.eqv g _ x hx a v)
      (convexHull_range_bk_subset_cone k n s)
  lev u hu s a := simplexFormIntegral_congr fun t ht => h.lev _ u hu _ (convexHull_range_bk_subset_cone k n s (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull ht)) a

theorem cc_lin {L : ℕ} {c b : SequenceCochain X} (hc : IsInvariantTruncatedCochain L c) (hb : IsInvariantTruncatedCochain L b) (r : ℝ) : IsInvariantTruncatedCochain L (fun s a => c s a - r • b s a) where
  loc s s' e := by simp only [hc.loc s s' e, hb.loc s s' e]
  eqv g s a := by simp only [hc.eqv g s a, hb.eqv g s a, mulVec_sub, mulVec_smul]
  lev u hu s a := by simp only [hc.lev u hu, hb.lev u hu]

theorem dlc_sub_smul (L : ℕ) (c b : SequenceCochain X) (r : ℝ) (s : ℕ → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) :
    dlc L (fun s a => c s a - r • b s a) s a = dlc L c s a - r • dlc L b s a := by
  simp only [dlc, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => smul_comm _ _ _)

theorem per_stokes {F : Sys X k m} (h : IsSmoothInvariantSystem X F) (s : ℕ → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) :
    dlc (k + m + 1) (per k m F) s a = per (k + 1) m (dl X F) s a + sg k • per k (m + 1) (dd X F) s a := by
  have hst := ArtinGalois.StokesWedgeAlexanderWhitney.stokesStraightSimplex_holds X.H (X.δ → ℂ) X.cone m (F (fr k s) · a) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)
    ((h.smooth _ a).of_le (by simp)) (bk X k (m + 1) s) (convexHull_range_bk_subset_cone k (m + 1) s)
  have hy0 : bk X k (m + 1) s ∘ (0 : Fin (m + 2)).succAbove = bk X (k + 1) m s := by
    funext i; simp [bk, Fin.succAbove_zero, show k + (i.val + 1) = k + 1 + i.val by omega]
  rw [Fin.sum_univ_succ, hy0] at hst
  have hG : per (k + 1) m (dl X F) s a =
      ∑ j : Fin (k + 2), sg j.val • ArtinGalois.StokesWedgeAlexanderWhitney.gI (F (fr (k + 1) s ∘ j.succAbove) · a) (bk X (k + 1) m s) :=
    simplexFormIntegral_sum_smul Finset.univ (fun j : Fin (k + 2) => sg j.val) (fun j x => F (fr (k + 1) s ∘ j.succAbove) x a)
      (fun j _ => (h.smooth _ a).continuousOn) (convexHull_range_bk_subset_cone (k + 1) m s)
  have hlast : fr (k + 1) s ∘ (Fin.last (k + 1)).succAbove = fr k s := by
    funext i; simp [fr, Fin.succAbove_last]
  rw [Fin.sum_univ_castSucc, hlast, Fin.val_last] at hG
  have h1 : ∀ j : Fin (k + 1), per k m F (del j.val s) a =
      ArtinGalois.StokesWedgeAlexanderWhitney.gI (F (fr (k + 1) s ∘ j.castSucc.succAbove) · a) (bk X (k + 1) m s) := fun j => by
    have e1 : fr k (del j.val s) = fr (k + 1) s ∘ j.castSucc.succAbove := by
      funext i
      by_cases hij : i.val < j.val
      · simp [fr, del, hij, Fin.succAbove_of_castSucc_lt j.castSucc i (by simpa using hij)]
      · simp [fr, del, hij, Fin.succAbove_of_le_castSucc j.castSucc i (by simpa using hij)]
    have e2 : bk X k m (del j.val s) = bk X (k + 1) m s := by
      funext i
      have : ¬ (k + i.val < j.val) := by have := j.isLt; omega
      simp [bk, del, this, show k + i.val + 1 = k + 1 + i.val by omega]
    show ArtinGalois.StokesWedgeAlexanderWhitney.gI (F (fr k (del j.val s)) · a) (bk X k m (del j.val s)) = _
    rw [e1, e2]
  have h2 : ∀ i : Fin (m + 1), per k m F (del (k + 1 + i.val) s) a =
      ArtinGalois.StokesWedgeAlexanderWhitney.gI (F (fr k s) · a) (bk X k (m + 1) s ∘ i.succ.succAbove) := fun i => by
    have e1 : fr k (del (k + 1 + i.val) s) = fr k s := by
      funext l
      simp [fr, del, show l.val < k + 1 + i.val by have := l.isLt; omega]
    have e2 : bk X k m (del (k + 1 + i.val) s) = bk X k (m + 1) s ∘ i.succ.succAbove := by
      funext l
      by_cases hl : l.val < i.val + 1
      · simp [bk, del, show k + l.val < k + 1 + i.val by omega,
          Fin.succAbove_of_castSucc_lt i.succ l (by simp [Fin.lt_def]; omega)]
      · simp [bk, del, show ¬ (k + l.val < k + 1 + i.val) by omega,
          Fin.succAbove_of_le_castSucc i.succ l (by simp [Fin.le_def]; omega), show k + (l.val + 1) = k + l.val + 1 by omega]
    show ArtinGalois.StokesWedgeAlexanderWhitney.gI (F (fr k (del (k + 1 + i.val) s)) · a) (bk X k m (del (k + 1 + i.val) s)) = _
    rw [e1, e2]
  have hd : per k (m + 1) (dd X F) s a = ArtinGalois.StokesWedgeAlexanderWhitney.gI (extDeriv (F (fr k s) · a)) (bk X k (m + 1) s) := rfl
  rw [hG, hd, ← hst, dlc, show k + m + 1 + 1 = (k + 1) + (m + 1) by omega, Finset.sum_range_add, Finset.sum_range,
    Finset.sum_range]
  simp only [h1, h2, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, smul_add, Finset.smul_sum, pow_zero, one_smul, smul_smul]
  have e3 : ∀ i : ℕ, sg k * (-1 : ℝ) ^ (i + 1) = sg (k + 1 + i) := fun i => by simp [sg, ← pow_add, add_assoc, add_comm 1 i]
  simp only [e3, succ_relation]
  module

def cst (c : SequenceCochain X) : Sys X k 0 := fun t _ a => c0 (c (ex t) a)

theorem cst_eq {L : ℕ} {c : SequenceCochain X} (hc : IsInvariantTruncatedCochain L c) : IsSmoothInvariantSystem X (cst (k := k) c) where
  smooth _ _ := contDiffOn_const
  eqv g t x hx a v := hc.eqv g (ex t) a
  lev t u hu x hx a := congrArg c0 (hc.lev u hu _ a)

theorem descent {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (hP : EquivariantPartitionOfUnity₂ X φ) :
    ∀ (m k : ℕ) (W : Sys X k (m + 1)) (β : SequenceCochain X), IsSmoothInvariantSystem X W → (∀ t, ∀ x ∈ X.cone, ∀ a, dd X W t x a = 0) →
      (∀ t, ∀ x ∈ X.cone, ∀ a, dl X W t x a = 0) → IsInvariantTruncatedCochain (k + m + 1) β →
      (∀ s a, per k (m + 1) W s a = dlc (k + m + 1) β s a) →
      ∃ η : Sys X k m, IsSmoothInvariantSystem X η ∧ (∀ t, ∀ x ∈ X.cone, ∀ a, dl X η t x a = 0) ∧
        ∀ t, ∀ x ∈ X.cone, ∀ a, dd X η t x a = W t x a := by
  intro m
  induction m with
  | zero =>
    intro k W β hW hcl hdl hβ hper
    obtain ⟨F, hF, hdF⟩ := rad_prim hW hcl
    have hb := cc_lin (per_cc hF) hβ (sg k)
    have hC := cst_eq (k := k) hb
    refine ⟨F - cst fun s a => per k 0 F s a - sg k • β s a, hF.sub hC, fun t x hx a => ?_, fun t x hx a => ?_⟩
    · have hG : per (k + 1) 0 (dl X F) (ex t) a = dlc (k + 0 + 1) (fun s a => per k 0 F s a - sg k • β s a) (ex t) a := by
        rw [dlc_sub_smul, per_stokes hF, per_congr (F := dd X F) (G := W) hdF, ← hper, add_sub_cancel_right]
      have hfr : fr (k + 1) (ex t) = t := by
        funext i
        simp only [fr, ex]
        exact congrArg t (Fin.ext (by have := i.isLt; simp; omega))
      have hconst : dl X F t x a Fin.elim0 = per (k + 1) 0 (dl X F) (ex t) a := by
        rw [per, simplexFormIntegral_degree_zero, hfr]
        exact const_of_closed (om := (dl X F t · a)) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (ArtinGaloisProofs.DeRhamCocycleStokes.cone_convex X) (hF.dl.smooth t a)
          (fun y hy => by
            show dd X (dl X F) t y a = 0
            rw [dd_dl_comm hF t hy a, ← hdl t y hy a]
            simp only [dl, hdF _ y hy a]) hx (ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _)
      rw [systemCoboundary_sub]
      ext1 v
      rw [Subsingleton.elim v Fin.elim0]
      simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      rw [hconst, hG, sub_eq_zero, dlc, Finset.sum_range]
      simp only [dl, cst, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = sg j.val • (per k 0 F (ex (t ∘ j.succAbove)) a - sg k • β (ex (t ∘ j.succAbove)) a)
      have e : ∀ i < k + 0 + 1, del j.val (ex t) i = ex (t ∘ j.succAbove) i := fun i hi => by
        simp only [del, ex, Function.comp]
        by_cases hij : i < j.val
        · rw [if_pos hij, Fin.succAbove_of_castSucc_lt j _ (by simp [Fin.lt_def]; omega)]
          exact congrArg t (Fin.ext (by simp; omega))
        · rw [if_neg hij, Fin.succAbove_of_le_castSucc j _ (by simp [Fin.le_def]; omega)]
          exact congrArg t (Fin.ext (by simp))
      rw [(per_cc hF).loc _ _ e, hβ.loc _ _ e]
    · rw [systemExtDeriv_sub hF hC t hx a, hdF t x hx a]
      simp only [dd, cst, d_const, sub_zero]
  | succ m ih =>
    intro k W β hW hcl hdl hβ hper
    obtain ⟨F, hF, hdF⟩ := rad_prim hW hcl
    have eL : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
    obtain ⟨E, hE, hdlE, hdE⟩ := ih (k + 1) (dl X F) (fun s a => per k (m + 1) F s a - sg k • β s a) hF.dl
      (fun t x hx a => by rw [dd_dl_comm hF t hx a, ← hdl t x hx a]; simp only [dl, hdF _ x hx a])
      (fun t x hx a => systemCoboundary_systemCoboundary F t x a) (eL ▸ cc_lin (per_cc hF) hβ (sg k))
      (fun s a => by
        rw [eL, dlc_sub_smul, per_stokes hF, per_congr (F := dd X F) (G := W) hdF, ← hper, add_sub_cancel_right])
    have hH := hom_eq hP hE
    refine ⟨F - dd X (hom φ E), hF.sub hH.dd, fun t x hx a => ?_, fun t x hx a => ?_⟩
    · have e : (fun y => dl X (hom φ E) t y a) =ᶠ[𝓝 x] (fun y => E t y a) := by
        filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy using systemCoboundary_homotopy_eq_self hP hdlE t hy a
      rw [systemCoboundary_sub]
      show dl X F t x a - dl X (dd X (hom φ E)) t x a = 0
      rw [← dd_dl_comm hH t hx a, show dd X (dl X (hom φ E)) t x a = dd X E t x a from e.extDeriv_eq, hdE t x hx a, sub_self]
    · rw [systemExtDeriv_sub hF hH.dd t hx a, systemExtDeriv_systemExtDeriv hH t hx a, sub_zero, hdF t x hx a]

end ArtinGaloisProofs.DeRhamInjectivity
