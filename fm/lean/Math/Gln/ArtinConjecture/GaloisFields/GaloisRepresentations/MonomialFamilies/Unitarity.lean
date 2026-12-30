import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MonomialFamilies.FrobeniusEigenvalues
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.MonomialFamilySmallness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.EL
open LocalCorrespondence (lf WD)
variable {F : Type} [Field F] [NumberField F]

theorem ind_constituent (h : LocalCorrespondence.LLC) {K : Type} [Field K] [NumberField K] [Algebra F K] (c : Fam K) (θ : Fam F)
    (hind : Ind c θ) (hc : c.n = 1) (hu : ∀ w z, ‖((c.fin w).ρ z).det‖ = 1) (v : RamanujanSelberg.Pl F) {m : ℕ}
    (A : WD (lf v) m) (hA : A.Irr) (hh : hom (θ.fin v) A ≠ 0) : ∀ u, ‖(A.ρ u).det‖ = 1 := by
  haveI : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).fintype
  have hex : ∀ i : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, ∃ e : LocalCorrespondence.Ext (lf v) (lf i.1), e.Over := by
    rintro ⟨w, rfl⟩
    exact h.2.1.2.2 F K w
  choose e he using hex
  obtain ⟨-, j, hj, hr⟩ := hind.1 v _ (Equiv.refl _) e he
  rw [ArtinGaloisProofs.WeilDeligneDecomposition.hom_symm] at hh
  obtain ⟨M, hM, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Hom A (θ.fin v))
    (fun hb => hh (by rw [hom, hb, finrank_bot]))
  obtain ⟨i, hi⟩ : ∃ i, M * j i ≠ 0 := by
    by_contra hne
    push_neg at hne
    have htop : (⊤ : Submodule ℂ (Fin θ.n → ℂ)) ≤ LinearMap.ker M.mulVecLin := by
      rw [← hj]
      refine iSup_le fun i => iSup_le fun w => ?_
      rintro _ ⟨b, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← hM w, Matrix.mul_assoc, hne i, Matrix.mul_zero, Matrix.zero_mulVec]
    exact hM0 (Matrix.ext_of_mulVec_single fun k => by
      rw [Matrix.zero_mulVec]
      exact LinearMap.mem_ker.1 (htop Submodule.mem_top))
  obtain ⟨b, hb⟩ : ∃ b, (M * j i) *ᵥ b ≠ 0 := by
    by_contra hne
    push_neg at hne
    exact hi (Matrix.ext_of_mulVec_single fun k => by rw [hne, Matrix.zero_mulVec])
  obtain ⟨Φ, hΦ⟩ := (h.2.1.1 (lf v)).2.2
  obtain ⟨w', hw'⟩ := (h.2.1.1 (lf i.1)).2.2
  obtain ⟨w, hw, -⟩ := h.2.1.2.1 _ _ (e i) w'
  refine det_one_of_eig A hA Φ hΦ w
    (im_deg_ne h (e i) (over_deg_ne i.1 i.2 (e i) (he i)) hw (by rw [hw']; decide)) _ (hu i.1 w') _ hb ?_
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hM w, Matrix.mul_assoc, (hr i).2 w' w hw, ← Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec]
  exact (congrArg _ (one_det hc (c.fin i.1) w' b)).trans (Matrix.mulVec_smul _ _ _)

theorem ess_zero {x : LocalCorrespondence.LF} {n : ℕ} (U : WD x n) (hU : U.Irr) (hd : ∀ u, ‖(U.ρ u).det‖ = 1) : U.IsEssentiallyDiscreteParameter 0 := by
  refine ⟨⟨n, 0, U, hU, (Nat.one_mul n).symm, 1, ?_, fun w => by simp [LocalCorrespondence.LF.nrm]⟩, fun w => ?_⟩
  · refine eq_top_iff.2 (le_iSup_of_le 0 ?_)
    simp
  · rw [hd w, ArtinGaloisProofs.SmallParameterLocalFactorBounds.norm_nrm]
    simp

theorem small_fin {k l : ℕ} {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (hN : V.N = 0) (d : Fin k → ℕ) (T : ∀ i, WD x (d i))
    (d' : Fin l → ℕ) (T' : ∀ i, WD x (d' i)) (he : V.tr + ∑ j, (T' j).tr = ∑ i, (T i).tr)
    (hu : ∀ i m (A : WD x m), A.Irr → hom (T i) A ≠ 0 → ∀ u, ‖(A.ρ u).det‖ = 1) : SmallF V := by
  obtain ⟨p, dd, U, j, hU, hj⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.dec_ex V
  refine ⟨p, dd, U, fun _ => 0, fun i => ⟨ess_zero (U i) (hU i).1 ?_, by norm_num⟩, ?_, ?_⟩
  · have hpos : 0 < hom V (U i) := by
      rw [ArtinGaloisProofs.WeilDeligneDecomposition.hom_dec_left hj]
      refine lt_of_lt_of_le Nat.one_pos (le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
      rw [ArtinGaloisProofs.WeilDeligneDecomposition.hom_irr (hU i).1 (hU i).1, if_pos rfl]
    have h4 := (ArtinGaloisProofs.WeilDeligneDecomposition.main x).2.2.2.1 (l + 1) k (dd i) (Fin.cons n d') d
      (fun q => Fin.cases (motive := fun q => WD x ((Fin.cons n d' : Fin (l + 1) → ℕ) q)) V T' q) T (U i)
      (by rw [Fin.sum_univ_succ]; exact he)
    rw [Fin.sum_univ_succ] at h4
    change hom V (U i) + _ = _ at h4
    have hne : ∑ q, hom (T q) (U i) ≠ 0 := by rw [← h4]; omega
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hu q _ _ (hU i).1 hq
  all_goals
    refine ⟨hj.1, j, hj.2.1, fun i => ⟨by rw [hN, (hU i).2, Matrix.zero_mul, Matrix.mul_zero], fun w => ?_⟩⟩
    rw [hj.2.2 i w]
    simp [LocalCorrespondence.LF.nrm]

def Unit0R (P : RealParameter₄) : Prop := ∀ c ∈ P, c.2 = 0
def Unit0C (P : ComplexParameter₅) : Prop := ∀ c ∈ P, c.2.re = 0

theorem smallR_of {P : RealParameter₄} (h : Unit0R P) : SmallR P := by
  refine ⟨fun c hc => by rw [h c hc]; norm_num, (Multiset.map_congr rfl fun c hc => ?_).trans (Multiset.map_id P)⟩
  exact Prod.ext rfl (by simp [h c hc])

theorem smallC_of {P : ComplexParameter₅} (h : Unit0C P) : SmallC P := by
  refine ⟨fun c hc => by rw [h c hc]; norm_num, (Multiset.map_congr rfl fun c hc => ?_).trans (Multiset.map_id P)⟩
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [h c hc]

theorem ind_inf {K : Type} [Field K] [NumberField K] [Algebra F K] (c : Fam K) (θ : Fam F) (hind : Ind c θ)
    (hR : ∀ w hw, Unit0R (c.re w hw)) (hC : ∀ w hw, Unit0C (c.co w hw)) :
    (∀ v hv, Unit0R (θ.re v hv)) ∧ ∀ v hv, Unit0C (θ.co v hv) := by
  refine ⟨fun v hv p hp => ?_, fun v hv p hp => ?_⟩
  · rw [hind.2.1 v hv, Multiset.mem_sum] at hp
    obtain ⟨w, -, hw⟩ := hp
    split_ifs at hw with h
    · exact hR _ h p hw
    · obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 hw
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hp
      exact hC _ _ a ha
  · rw [hind.2.2 v hv, Multiset.mem_sum] at hp
    obtain ⟨w, -, hw⟩ := hp
    split_ifs at hw with h
    · unfold orient at hw
      split_ifs at hw
      · exact hC _ h p hw
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hw
        exact hC _ h a ha
    · simp at hw

theorem small_of {k l : ℕ} (V : Fam F) (θ : Fin k → Fam F) (θ' : Fin l → Fam F) (hN : ∀ v, (V.fin v).N = 0)
    (hs : SumEq (fun o : Option (Fin l) => o.elim V θ') θ)
    (hf : ∀ i v m (A : WD (lf v) m), A.Irr → hom ((θ i).fin v) A ≠ 0 → ∀ u, ‖(A.ρ u).det‖ = 1)
    (hi : ∀ i, (∀ v hv, Unit0R ((θ i).re v hv)) ∧ ∀ v hv, Unit0C ((θ i).co v hv)) : Small V := by
  refine ⟨fun v => small_fin (V.fin v) (hN v) _ (fun i => (θ i).fin v) _ (fun j => (θ' j).fin v) ?_ fun i => hf i v,
    fun w hw => smallR_of fun p hp => ?_, fun w hw => smallC_of fun p hp => ?_⟩
  · have := hs.1 v
    rw [Fintype.sum_option] at this
    exact this
  · have := hs.2.1 w hw
    rw [Fintype.sum_option] at this
    have hm : p ∈ ∑ i, (θ i).re w hw := by rw [← this]; exact Multiset.mem_add.2 (Or.inl hp)
    obtain ⟨i, -, hpi⟩ := Multiset.mem_sum.1 hm
    exact (hi i).1 w hw p hpi
  · have := hs.2.2 w hw
    rw [Fintype.sum_option] at this
    have hm : p ∈ ∑ i, (θ i).co w hw := by rw [← this]; exact Multiset.mem_add.2 (Or.inl hp)
    obtain ⟨i, -, hpi⟩ := Multiset.mem_sum.1 hm
    exact (hi i).2 w hw p hpi

theorem char_inf (hone : CompOne) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {χ : RamanujanSelberg.Form F}
    {c : Fam F} (hn : χ.n = 1) (hc : OfForm r χ c) :
    (∀ w hw, Unit0R (c.re w hw)) ∧ ∀ w hw, Unit0C (c.co w hw) := by
  obtain ⟨-, h2, h3⟩ := (hone a ε r hL) F χ c hn hc
  refine ⟨fun w hw p hp => ?_, fun w hw p hp => ?_⟩
  · obtain ⟨e, t, ht, -⟩ := h2 w hw
    rw [ht, Multiset.mem_singleton] at hp
    rw [hp]
  · obtain ⟨k, t, ht, -⟩ := h3 w hw
    rw [ht, Multiset.mem_singleton] at hp
    rw [hp]
    simp

end ArtinGaloisProofs.MonomialFamilySmallness
