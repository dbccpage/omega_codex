import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenbasesOnLeaves.EigenvectorsInSpan

namespace AbsoluteGrothendieck.UniformWeights.LC
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.OpenSubgroupModule.Kos2 AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
open AbsoluteGrothendieck.L0 (form shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
open AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.TransportRankOne.Res
variable {m : ℕ} (M : Dat p) {b : Fin (m + 1) → Fin M.h → ℂ_[p]} {w : Fin (m + 1) → ℤ}

theorem lc_tan (hb : IsMaximalLeafBasis p M b w) : M.Tan (RingHom.id _) (fun i a => form (b i) a) w := by
  refine ⟨fun _ => rfl, hb.1, fun i => ⟨fun h => hb.2.1.ne_zero i (funext fun l => ?_), fun a => ?_, fun l => ?_⟩⟩
  · rw [← k2_form_single (b i) l]
    exact congrFun h _
  · simp only [k2_form_single]
    rfl
  · simp only [k2_form_single]
    exact congrFun (M.sen _ _ (hb.2.2.1 i).2) l

theorem exists_isSemisimpleOnAllJets_of_cycleJets (hLB : ExistsSemisimpleCorrection p) (hb : IsMaximalLeafBasis p M b w) (hm : 2 ≤ m) {ζ : Fin M.h → ℂ_[p]}
    (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (hS : IsSemisimpleOnCycleJets (lfb p M b w ζ)) :
    ∃ u : Fin M.R → PS m ℂ_[p], ∑ r, u r * (lfb p M b w ζ).d r = 0 ∧ IsSemisimpleOnAllJets (md (lfb p M b w ζ) u) := by
  have hT := lc_tan M hb
  refine hLB m M.h M.R M.f _ ⟨torsionLeaf_sum_sen_mul_d_eq_euler M hT hζ, torsionLeaf_sum_relation_mul_d_eq_zero M hζ, fun k => ?_, torsionLeaf_exists_row_relation_eq_ite_d M hζ⟩ hS ?_
  · obtain ⟨μ, -, h⟩ := torsionLeaf_relation_eigenvector M hT hζ k
    exact ⟨μ, h⟩
  · by_cases h1 : ζ = 1
    · subst h1
      have e : shift p (1 : Fin M.h → ℂ_[p]) = id := funext shift_one_eq_self
      have e2 : lfb p M b w 1 = M.lf (RingHom.id _) (fun i a => form (b i) a) w := by
        unfold lfb
        rw [e]
        rfl
      rw [e2]
      refine Or.inr ⟨hm, k2_d_c0 M _ _ w hT, lc_X_mem _ (k2_d_c0 M _ _ w hT) ?_⟩
      simp only [k2_d_eq M _ _ w hT, k2_ex_lin]
      have hs : ∀ (t : Fin (m + 1) → ℂ_[p]) a, form (∑ k, t k • b k) a = ∑ k, t k * form (b k) a := fun t a => by
        simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      exact Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hb.2.1 g
        (funext fun l => by
          rw [← k2_form_single (∑ k, g k • b k) l]
          exact k2_lin_zero M (RingHom.id _) _ (fun r => (hs g (M.δ r)).trans (by simpa using congrFun hg r)) _)
    · obtain ⟨r, hr⟩ := k1_d_unit M hT hζ h1
      exact Or.inl ⟨r, isUnit_iff_constantCoeff.mpr hr.isUnit⟩

theorem lc_span_map {h : ℕ} (io : ℂ_[p] →+* CC) (s : Set (Fin h → ℂ_[p])) (W : Submodule CC (Fin h → CC))
    (hs : ∀ c ∈ s, (fun l => io (c l)) ∈ W) {c : Fin h → ℂ_[p]} (hc : c ∈ Submodule.span ℂ_[p] s) :
    (fun l => io (c l)) ∈ W := by
  induction hc using Submodule.span_induction with
  | mem c h => exact hs c h
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact W.zero_mem
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, map_add]
    exact W.add_mem hx hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact W.smul_mem (io a) hx

theorem lc_lam (hb : IsMaximalLeafBasis p M b w) (io : ℂ_[p] →+* CC) (y : Fin M.h → CC) (k : ℤ) (hk : k ≠ 0)
    (hy : ∀ l, ∑ j, io (M.N l j) * y j = (k : CC) * y l) :
    ∃ t : Fin (m + 1) → CC, (∀ i, w i ≠ k → t i = 0) ∧ ∀ l, y l = ∑ i, t i * io (b i l) := by
  classical
  have := charZero_leafField io
  obtain ⟨cb, wa, hcb, hw⟩ := M.ht
  let B : Module.End CC (Fin M.h → CC) := Matrix.toLin' (M.N.map io)
  have hB : ∀ (x : Fin M.h → CC) l, B x l = ∑ j, io (M.N l j) * x j := fun x l => rfl
  have hE : ∀ (c : Fin M.h → ℂ_[p]) (e : ℤ), WtF p M.act e c →
      B (fun l => io (c l)) = (e : CC) • fun l => io (c l) := fun c e hc => funext fun l => by
    have h1 := congrArg io (congrFun (M.sen _ _ hc) l)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, map_intCast] at h1
    exact h1
  let z : Fin (m + 1) ⊕ Fin M.h → Fin M.h → CC :=
    Sum.elim (fun i l => io (b i l)) fun j => if wa j = 0 then fun l => io (cb j l) else 0
  have hz : ∀ j, B (z j) = ((Sum.elim w (fun _ => 0) j : ℤ) : CC) • z j := by
    rintro (i | j)
    · exact hE _ _ (hb.2.2.1 i).2
    · simp only [z, Sum.elim_inr]
      split_ifs with h0
      · exact hE _ _ (h0 ▸ hw j)
      · simp
  have hc : ∀ c : Fin M.h → ℂ_[p], (fun l => io (c l)) ∈ Submodule.span CC (Set.range z) := fun c => by
    refine lc_span_map io (Set.range cb) _ ?_
      (hcb.span_eq_top_of_card_eq_finrank' (by simp) ▸ Submodule.mem_top)
    rintro _ ⟨j, rfl⟩
    by_cases h0 : wa j = 0
    · exact Submodule.subset_span ⟨Sum.inr j, by simp only [z, Sum.elim_inr, if_pos h0]⟩
    · refine lc_span_map io (Set.range b) _ ?_ (hb.2.2.2 _ _ h0 (hw j))
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hs : y ∈ Submodule.span CC (Set.range z) := by
    have e : y = ∑ j, y j • fun l => io ((Pi.single j 1 : Fin M.h → ℂ_[p]) l) := by
      funext l
      simp [Finset.sum_apply, Pi.single_apply, apply_ite io]
    rw [e]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (hc _)
  obtain ⟨t, h1, h2⟩ := lc_eig_span B z _ hz y k (funext hy) hs
  refine ⟨fun i => t (Sum.inl i), fun i hi => h1 _ hi, fun l => ?_⟩
  have h3 := congrFun h2 l
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := Finset.univ) (f := fun j => t (Sum.inr j) • z (Sum.inr j))
    (fun j _ => by rw [h1 (Sum.inr j) hk.symm, zero_smul]), add_zero, Finset.sum_apply] at h3
  exact h3

end
end AbsoluteGrothendieck.UniformWeights.LC
