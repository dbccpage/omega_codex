import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FibrePart02

noncomputable section
open Classical Matrix
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem qn0_of_lib_k0 (l : BaseFacts) (hK0 : K0) : PointFollowsPoint := by
  rintro e K K' _ _ k y u j s t m hk ⟨hc, γ, hγ, rfl⟩ s' t' q ⟨y', p, hy', rfl⟩
  obtain ⟨hD, -, -, hF, -⟩ := hK0 e K
  have ku : ∀ i, k i ≠ u := fun i => hk.subset ⟨i, rfl⟩
  have cs : ∀ i, i = u ∨ ∃ i', k i' = i := fun i => (Classical.em _).imp id fun c => hk.superset c
  obtain ⟨D, hD, hW⟩ := hD 1 (fun i => if i = u ∨ i = k j then s' else 1)
    (fun i => if i = u then (s : ℤ) • t' + t - (s' : ℤ) • t else if i = k j then t' else 0)
    (fun a b => by simp)
  obtain ⟨φ, hφ⟩ := exists_rot_eq_sign_smul s'
  obtain ⟨T, Tu, Tk⟩ : ∃ T : (K' → V) → V → K → V, (∀ A w, T A w u = w) ∧
      ∀ A w i, T A w (k i) = A i :=
    ⟨fun A w => Function.extend k A fun _ => w,
      fun A w => Function.extend_apply' _ _ _ fun ⟨i, c⟩ => ku i c,
      fun A w i => k.injective.extend_apply _ _ _⟩
  have ok : ∀ A w, IsAdmissibleTuple (T A w) ↔ IsAdmissibleTuple A ∧ separatedFromOthers j s A w ∧ ¬ Lat 2 (w - ((s : ℤ) : ℝ) • A j) :=
    fun A w => by simpa only [Tu, Tk] using ok_iff_ok_comp_and_good_and_not_lat_two k u hk j s (T A w)
  obtain ⟨c, hcd⟩ : ∃ c : (K' → V) → V, c = fun A => ((s : ℤ) : ℝ) • A j + (2 : ℝ) • rv t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : unitInterval → K' → V, A = fun r => (p r).1.1.2 := ⟨_, rfl⟩
  have Ac : Continuous A := by rw [hA]; fun_prop
  have Ao : ∀ r, IsAdmissibleTuple (A r) := fun r => by rw [hA]; exact (p r).1.2
  have A0 : ∀ i, A 0 i = y.1.2 (k i) := fun i => by simp only [hA, p.source]; rfl
  have A1 : ∀ i, A 1 i = if i = j then ((s' : ℤ) : ℝ) • A 0 j + (2 : ℝ) • rv t' else A 0 i :=
    fun i => by
      simp only [A0]
      simp only [hA, p.target]
      split_ifs with n
      · rw [n, hy']; rfl
      · exact y'.2.2 i n
  have c0 : ((s : ℤ) : ℝ) • y.1.2 (k j) + (2 : ℝ) • rv t = c (A 0) := by simp only [hcd, A0]
  rw [c0] at hc hγ
  have T0 : ∀ w, T (A 0) w = Function.update y.1.2 u w := fun w => funext fun i => by
    rcases cs i with rfl | ⟨i, rfl⟩
    · simp [Tu]
    · rw [Tk, A0, Function.update_of_ne (ku i)]
  have lat : ∀ B h, Lat 2 (c B + h - ((s : ℤ) : ℝ) • B j) ↔ Lat 2 h := fun B h => by
    rw [← lattice_two_add_two_smul_iff h t, hcd]; exact iff_of_eq (congrArg _ (by beta_reduce; abel))
  obtain ⟨h0, hh⟩ : ∃ h0, y.1.2 u = c (A 0) + h0 := ⟨y.1.2 u - c (A 0), by abel⟩
  have Ty : T (A 0) (c (A 0) + h0) = y.1.2 := by rw [T0, ← hh, Function.update_eq_self]
  rw [hh, add_sub_cancel_left] at hc hγ
  have hn : h0 ≠ 0 := fun z => ((ok _ _).1 (Ty ▸ y.2)).2.2 (by
    rw [lat, z]; exact fun _ => ⟨0, by simp⟩)
  have hnilValid : ∀ (a : unitInterval) α β, a ≠ 0 →
      IsAdmissibleTuple (T (A 0) (c (A 0) + rot α ((a : ℝ) • rot β h0))) := fun a α β n => by
    have N : ‖zz Complex.I (rot α ((a : ℝ) • rot β h0))‖ = a * ‖zz Complex.I h0‖ := by
      rw [norm_periodCoord_rot, norm_zz_I_smul, norm_periodCoord_rot, abs_of_nonneg a.2.1]
    rw [T0]
    refine hc _ (fun z => ?_) ?_
    · rw [add_eq_left, ← norm_periodCoord_eq_zero_iff, N, mul_eq_zero, norm_periodCoord_eq_zero_iff] at z
      exact z.elim (fun z => n (Subtype.ext z)) hn
    · rw [add_sub_cancel_left, N]
      exact mul_le_of_le_one_left (norm_nonneg _) a.2.2
  have dk : ∀ (x : X K) h, x.1.2 = T (A 0) (c (A 0) + h) →
      (D x).1 = (x.1.1, T (A 1) (c (A 1) + rot φ h)) := fun x h hx => by
    refine Prod.ext (by simpa using (hD x).2.1.symm) (funext fun i => ?_)
    rw [(hD x).2.2, hx, hφ]
    have r1 : ∀ v, rm v 1 = v := fun v => by simp [rm]
    rw [r1]
    rcases cs i with rfl | ⟨i, rfl⟩
    · ext n
      simp [Tu, hcd, A1, rv]
      ring
    · ext n
      by_cases c : i = j <;> simp [Tk, A1, rv, ku, c]
  obtain ⟨w, hw⟩ : ∃ w : unitInterval × unitInterval × unitInterval → V, w = fun z =>
    c (A z.1) + rot (φ * z.1) ((z.2.1 : ℝ) • rot (2 * Real.pi * z.2.2) h0) := ⟨_, rfl⟩
  have wc : Continuous w := by
    rw [hw, hcd]
    have c1 : Continuous fun z : unitInterval × unitInterval × unitInterval =>
        rot (2 * Real.pi * z.2.2) h0 := continuous_rot₂ (by fun_prop) continuous_const
    have c2 : Continuous fun z : unitInterval × unitInterval × unitInterval => (z.2.1 : ℝ) := by
      fun_prop
    exact Continuous.add (by fun_prop) (continuous_rot₂ (by fun_prop) (c2.smul c1))
  obtain ⟨ρ, ρ0, ρ1, ρn, hρ⟩ := exists_radius_function _
    (isOpen_separatedFromOthers j s (fun z => A z.1) w (by fun_prop) wc) (fun r a θ h => by
      show separatedFromOthers j s (A r) (w (r, a, θ))
      by_cases n : a = 0
      · have : w (r, a, θ) = c (A r) := by
          ext i; fin_cases i <;> simp [hw, n, rot, vecHead, vecTail]
        rw [this, hcd]
        exact separatedFromOthers_signedTranslate j s t (Ao r)
      · rcases h with rfl | rfl | h
        · rw [hw]; exact ((ok _ _).1 (hnilValid a _ _ n)).2.1
        · have := (D ⟨(y.1.1, _), hnilValid a 0 (2 * Real.pi * θ) n⟩).2
          rw [dk _ _ rfl] at this
          simpa [hw, rot_zero_eq_self] using ((ok _ _).1 this).2.1
        · exact (n h).elim)
  have okF : ∀ r θ, IsAdmissibleTuple (T (A r) (w (r, ρ r, θ))) := fun r θ => (ok _ _).2 ⟨Ao r, hρ r θ, by
    rw [hw, lat, ← lat (A 0)]; exact ((ok _ _).1 (hnilValid _ _ _ (ρn r))).2.2⟩
  let F : unitInterval × unitInterval → X K := fun z => ⟨(y.1.1, _), okF z.2 z.1⟩
  have Fc : Continuous F := Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun i => by
    rcases cs i with rfl | ⟨i, rfl⟩
    · simp only [Tu]; fun_prop
    · simp only [Tk]; fun_prop)) _
  have F0 : ∀ θ, (F (θ, 0)).1.2 = T (A 0) (c (A 0) + rot (2 * Real.pi * θ) h0) := fun θ => by
    simp [F, hw, ρ0, rot_zero_eq_self]
  have Fγ : ∀ θ, γ θ = F (θ, 0) := fun θ => Subtype.ext (Prod.ext (hγ θ).1 (by
    rw [F0, T0, (hγ θ).2]; simp))
  have FD : ∀ θ, F (θ, 1) = D (F (θ, 0)) := fun θ => Subtype.ext (by
    rw [dk _ _ (F0 θ)]; simp [F, hw, ρ1])
  have Fy : F (0, 0) = y := Subtype.ext (Prod.ext rfl (by rw [F0, ← Ty]; simp [rot_zero_eq_self]))
  have F1 : ∀ r, F (0, r) = F (1, r) := fun r => Subtype.ext (by
    simp [F, hw, rot_zero_eq_self, rot_two_pi₂])
  have WD : ∀ x, e.Wm K (D x) = e.Wm K x := fun x => DFunLike.congr_fun hW x
  let b : Path y (D y) := ⟨⟨fun r => F (0, r), by fun_prop⟩, Fy, (FD 0).trans (congrArg D Fy)⟩
  refine ⟨e.w (cls b), ?_, ?_, ?_, ?_⟩
  · refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      ⟨(b.map (e.Wm K).continuous).cast rfl (WD y).symm, ?_⟩)
    rw [El.w, gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun _ => rfl
  · rw [Commute, SemiconjBy, El.w, El.w, curveClass₂, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, cls, cls, ← map_mul, ← map_mul]
    exact congrArg _ (PadicSections.GrothendieckTeichmullerTheory.T.discretePathClass_square_comm l.ta.homotopy_holds (fun z => e.Wm K (F z)) (by fun_prop) _ _ _ _
      (fun r => congrArg (e.Wm K) (F1 r)) (fun θ => congrArg (e.Wm K) (Fγ θ))
      (fun θ => by rw [FD, WD]; exact congrArg (e.Wm K) (Fγ θ)) fun _ => rfl)
  · simp only [El.w, gmap_cls_eq_cls_map]
    refine cls_congr _ _ fun r => (DFunLike.congr_fun (hF K' k) (F (0, r))).trans
      (congrArg (e.Wm K') (Subtype.ext (Prod.ext (p r).2.1.symm (funext fun i => ?_))))
    exact (Tk _ _ _).trans (by rw [hA]; rfl)
  · rw [El.w, e.auxiliaryActionDatum K y _ b _ _ _ u (hD y), e.auxiliaryActionDatum K y _ b _ _ _ (k j) (hD y)]
    simp only [true_or, or_true, if_true, if_neg (ku j)]
    exact affine_mul_signedTranslation_eq s s' t t'

end PadicSections.GrothendieckTeichmullerTheory.R
