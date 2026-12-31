import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CuspOrthogonality.CuspLifts

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ORC
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

open scoped Classical in
theorem sd_Ps_v {F : Type} [Group F] (i i' : F →* D) (H N : Subgroup D) [N.Normal] (z : D) (k : ℕ)
    (Dd : D → CuspCosetSpace N z → ZMod (p ^ k)) [Fintype (CuspCosetSpace N z)] (hc : IsCosetCocycle p N z k Dd)
    (hi : ∀ y o, Dd (i y) o = 0)
    (hi' : ∀ y o, Dd (i' y) o = basePointIndicator p N z k o - basePointIndicator p N z k (((i' y : D) : D ⧸ N)⁻¹ • o))
    (hNH : N ≤ H) (hz : z ∈ H) (a : F) (haH : i a ∉ H) (hvH : i a * i' a⁻¹ ∈ H) :
    sd_Ps p H N z k Dd (i a * i' a⁻¹) = -1 := by
  unfold sd_Ps
  have e1 : ∀ o, Dd (i a * i' a⁻¹) o = basePointIndicator p N z k (((i a : D) : D ⧸ N)⁻¹ • o) -
      basePointIndicator p N z k (((i a * i' a⁻¹ : D) : D ⧸ N)⁻¹ • o) := by
    intro o
    rw [hc, hi, zero_add, hi', smul_smul, QuotientGroup.mk_mul, mul_inv_rev]
  have e2 : ∀ o, (if sd_S H N z o then Dd (i a * i' a⁻¹) o else 0) =
      (if sd_S H N z o then basePointIndicator p N z k (((i a : D) : D ⧸ N)⁻¹ • o) else 0) -
      (if sd_S H N z o then basePointIndicator p N z k (((i a * i' a⁻¹ : D) : D ⧸ N)⁻¹ • o) else 0) := by
    intro o; rw [e1]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun o _ => e2 o), Finset.sum_sub_distrib, sd_Ps_del, sd_Ps_del,
    smul_cuspCosetPoint, smul_cuspCosetPoint, mul_one, mul_one,
    if_neg (fun h => haH ((sd_S_pt H N z hNH hz _).mp h)), if_pos ((sd_S_pt H N z hNH hz _).mpr hvH),
    zero_sub]

theorem sd_lvl_first [CompactSpace D] [T2Space D] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] {n G : ℕ} {x : Fin n → F}
    {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n}
    (hD : Dbl p x A B i i' r t c0) (c : Fin n) (hc0 : c0 = c) (H : Subgroup D) (a : F)
    (hxH : i (x c) ∈ H) (haH : i a ∉ H) (hvH : i a * i' a⁻¹ ∈ H) (y0 : F)
    (W : Subgroup D) (hWn : W.Normal) (hWo : IsOpen (W : Set D)) (hWH : W ≤ H) :
    sd_OrthAt p W (i y0) (i (x c)) := by
  classical
  intro g' a' b' hS yy yx hyy hyx l hl hdual
  haveI := hWn
  have hyyW : yy ∈ W := by
    obtain ⟨s, hs⟩ := hyy
    have h1 : yy ∈ Cyc yy := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers yy)
    rw [hs] at h1; exact h1.2
  obtain ⟨e, he⟩ := hD.1 W hWo hWn
  refine padicInt_eq_zero_of_forall_norm_le_zpow p e (fun k hek => ?_)
  haveI hNn : (deepSubgroup p W k).Normal := deepSubgroup_normal p W hWn k
  have hNo : IsOpen (deepSubgroup p W k : Set D) := deepSubgroup_open p W hWo hS k
  have hNW : deepSubgroup p W k ≤ W := deepSubgroup_le p W k
  haveI : Finite (D ⧸ deepSubgroup p W k) := Subgroup.quotient_finite_of_isOpen _ hNo
  haveI : Fintype (CuspCosetSpace (deepSubgroup p W k) (i (x c))) := Fintype.ofFinite _
  obtain ⟨Dd, hlc, hc, hi, hi'0, -⟩ := exists_cosetCocycle_double p hD (deepSubgroup p W k) hNo k c
  have hi' : ∀ y o, Dd (i' y) o = basePointIndicator p _ (i (x c)) k o -
      basePointIndicator p _ (i (x c)) k (((i' y : D) : D ⧸ deepSubgroup p W k)⁻¹ • o) := fun y o => by
    rw [hi'0]; simp only [if_pos hc0]
  have hNH : deepSubgroup p W k ≤ H := hNW.trans hWH
  have hw1 : (i a * i' a⁻¹) ^ W.index ∈ W := Subgroup.pow_index_mem W _
  have hs1 : sd_Ps p H _ _ k Dd ((i a * i' a⁻¹) ^ W.index) = (p : ZMod (p ^ k)) ^ e * (-1) := by
    rw [sd_Ps_pow p H _ _ k Dd hc hvH, sd_Ps_v p i i' H _ _ k Dd hc hi hi' hNH hxH a haH hvH, he]
    push_cast; ring
  obtain ⟨g, hg⟩ := exists_cocycleOrbitSum_not_dvd p H _ _ k Dd W hWn hWH e hek (-1) (Or.inr rfl) hs1
  obtain ⟨s, hs⟩ := hyx
  have hw1' : (s * g⁻¹) * (i a * i' a⁻¹) ^ W.index * (s * g⁻¹)⁻¹ ∈ W := hWn.conj_mem _ hw1 _
  have hmove := cocycleOrbitSum_move p W _ _ k Dd hWn hNW hc g s hw1
  obtain ⟨L, hL, hLla⟩ := cocycleOrbitSum_lift p W _ _ k Dd hWn hNW hc hlc hS s
  obtain ⟨lw, hlw, hlwd⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_surfaceForm_eq_eval p hS hw1'
  obtain ⟨l', hl'def⟩ : ∃ l' : D → ℤ_[p], l' = fun v => lw yx * l v - l yx * lw v := ⟨_, rfl⟩
  have hl' : IsHom p W l' := by
    subst hl'def
    exact ⟨(continuousOn_const.mul hl.1).sub (continuousOn_const.mul hlw.1),
      fun v hv v' hv' => by simp only [hl.2 v hv v' hv', hlw.2 v hv v' hv']; ring⟩
  have hl'x : l' yx = 0 := by subst hl'def; ring
  have hst := toZModPow_eq_zero_of_cuspCosetPoint_eq p W _ hWn hWo k le_rfl (i (x c)) s yx hs hl' hl'x
  have hrel := sum_form_cocycleOrbitSum_eq_zero p W _ _ k Dd hWn hNW hc hlc hS s hl' hst
  have hLa : ∀ j, PadicInt.toZModPow k (L (a' j)) = cocycleOrbitSum p W _ _ k Dd s (a' j) :=
    fun j => hLla _ (a' j).2
  have hLb : ∀ j, PadicInt.toZModPow k (L (b' j)) = cocycleOrbitSum p W _ _ k Dd s (b' j) :=
    fun j => hLla _ (b' j).2
  have hom0 : PadicInt.toZModPow k (om p a' b' l' L) = 0 := by
    unfold om
    rw [map_sum]
    simp only [map_sub, map_mul, hLa, hLb]
    exact hrel
  rw [hl'def, cusp_om_linear_left, hdual L hL, hlwd L hL] at hom0
  have hLyy : PadicInt.toZModPow k (L yy) = 0 := by
    rw [hLla yy hyyW]
    obtain ⟨s', hs'⟩ := hyy
    have hyc : yy ∈ Cyc (s' * i y0 * s'⁻¹) := by
      have h1 : yy ∈ Cyc yy := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers yy)
      rw [hs'] at h1; exact h1.1
    obtain ⟨f, hf⟩ := exists_eq_conj_image_of_mem_cyc i hD.2.2.1 s' y0 yy hyc
    rw [hf] at hyyW ⊢
    exact cocycleOrbitSum_conj p W _ _ k Dd hWn hNW hc s (hi f) hyyW
  have hab : PadicInt.toZModPow k (l yx * L ((s * g⁻¹) * (i a * i' a⁻¹) ^ W.index * (s * g⁻¹)⁻¹)) = 0 := by
    rw [map_sub, map_mul, hLyy, mul_zero, zero_sub, neg_eq_zero] at hom0
    exact hom0
  have hb' : ¬ ∃ y, PadicInt.toZModPow k (L ((s * g⁻¹) * (i a * i' a⁻¹) ^ W.index * (s * g⁻¹)⁻¹)) =
      (p : ZMod (p ^ k)) ^ (e + 1) * y := by
    rw [hLla _ hw1', hmove]; exact hg
  exact norm_le_zpow_of_toZModPow_mul_eq_zero p hab hb'

theorem sd_lvl_second [CompactSpace D] [T2Space D] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] {n G : ℕ} {x : Fin n → F}
    {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n}
    (hD : Dbl p x A B i i' r t c0) (c : Fin n) (hc0 : c0 = c) (H : Subgroup D) (a : F)
    (hxH : i (x c) ∈ H) (haH : i a ∉ H) (hvH : i a * i' a⁻¹ ∈ H) (y0 : F)
    (W : Subgroup D) (hWn : W.Normal) (hWo : IsOpen (W : Set D)) (hWH : W ≤ H) :
    sd_OrthAt p W (i (x c)) (i y0) := by
  intro g' a' b' hS yx yy hyx hyy l hl hdual
  have hyyW : yy ∈ W := by
    obtain ⟨s, hs⟩ := hyy
    have h1 : yy ∈ Cyc yy := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers yy)
    rw [hs] at h1; exact h1.2
  obtain ⟨ly, hly, hlyd⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_surfaceForm_eq_eval p hS hyyW
  have h1 := sd_lvl_first p hD c hc0 H a hxH haH hvH y0 W hWn hWo hWH g' a' b' hS yy yx hyy hyx
    ly hly hlyd
  rw [← hlyd l hl, cusp_om_antisymm, hdual ly hly, h1, neg_zero]

end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality
