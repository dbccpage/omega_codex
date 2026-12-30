import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.SelectedVectors
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ} {p : ℕ} [Fact p.Prime]

theorem weilDeligne_one_monodromy_eq_zero₂ (U : LocalCorrespondence.WD x 1) : U.N = 0 := by
  obtain ⟨m, hm⟩ := U.nil
  have e : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, M = Matrix.scalar (Fin 1) (M 0 0) := fun M => by
    ext a b; fin_cases a; fin_cases b; simp
  rw [e U.N, ← map_pow] at hm
  rw [e U.N, eq_zero_of_pow_eq_zero (show (U.N 0 0) ^ m = 0 by simpa using congrFun (congrFun hm 0) 0), map_zero]

theorem unr_iff (U : LocalCorrespondence.WD x 1) : U.Unr ↔ ∀ w, LocalCorrespondence.LF.deg w = 0 → U.ρ w 0 0 = 1 := by
  constructor
  · rintro ⟨-, h⟩ w hw
    have : (Pi.single 0 1 : Fin 1 → ℂ) ∈ U.inv := by rw [h]; exact Submodule.mem_top
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at this
    have := congrFun (this w hw) 0
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sub_eq_zero] using this
  · intro h
    refine ⟨weilDeligne_one_monodromy_eq_zero₂ U, ?_⟩
    refine eq_top_iff.2 fun y _ => ?_
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
    intro w hw
    funext a; fin_cases a
    simp [Matrix.mulVec, dotProduct, h w hw]

def C3 (σ : LocalCorrespondence.Irr x n) (ι : Ql p ≃+* ℂ) (a : LocalCorrespondence.ArtinMapFamily) (r : LocalCorrespondence.Rec) (i : ℕ) (χ : x.K →*₀ ℂ) (Φ : x.W) : Prop :=
  ∃ U : Fin n → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum U 0 (r x n σ) ∧
    ∀ k : Fin n, (k.val < i → (U k).Unr ∧ ‖ι.symm ((U k).ρ Φ 0 0) - 1‖ < 1) ∧
      (i ≤ k.val → (∀ w, LocalCorrespondence.LF.deg w = 0 → (U k).ρ w 0 0 = χ (a x w : x.K)) ∧ (U k).N = 0 ∧
        ‖ι.symm ((U k).ρ Φ 0 0) + 1‖ < 1)

variable {σ : LocalCorrespondence.Irr x n} {ι : Ql p ≃+* ℂ} {a : LocalCorrespondence.ArtinMapFamily} {r : LocalCorrespondence.Rec} {i : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {Φ : x.W}

theorem c3_of (hin : i ≤ n) (ha : LocalCorrespondence.IsArt a) (hΦ : (a x Φ : x.K) = ϖ) {A : Fin i → x.K →*₀ ℂ}
    {B : Fin (n - i) → x.K →*₀ ℂ} (hP : IsPair χ i A B) (hG : Good ι ϖ i A B) (hS : SuppAB a r σ i A B)
    (hN : (r x n σ).N = 0) : C3 σ ι a r i χ Φ := by
  obtain ⟨U, hU, e, eA, eB⟩ := hS
  let g : Fin i ⊕ Fin (n - i) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨fun k => U (e (g.symm k)), sum_reindex ((isSum_semisimplification_iff hN).1 hU) (g.symm.trans e), fun k => ?_⟩
  suffices H : ∀ (k : Fin n) (s : Fin i ⊕ Fin (n - i)), g s = k →
      (k.val < i → (U (e s)).Unr ∧ ‖ι.symm ((U (e s)).ρ Φ 0 0) - 1‖ < 1) ∧
      (i ≤ k.val → (∀ w, LocalCorrespondence.LF.deg w = 0 → (U (e s)).ρ w 0 0 = χ (a x w : x.K)) ∧ (U (e s)).N = 0 ∧
        ‖ι.symm ((U (e s)).ρ Φ 0 0) + 1‖ < 1) from H k (g.symm k) (g.apply_symm_apply k)
  rintro _ s rfl
  rcases s with k | k
  · have hk : (g (.inl k)).val = k.val := by simp [g]
    refine ⟨fun _ => ⟨(unr_iff _).2 fun w hw => ?_, ?_⟩, fun h => absurd (hk ▸ h) (not_le.2 k.isLt)⟩
    · rw [eA k w, hP.1 k _ ((deg_zero ha w).1 hw)]
    · rw [eA k Φ, hΦ]; exact hG.1 k
  · have hk : (g (.inr k)).val = i + k.val := by simp [g]
    refine ⟨fun h => absurd (hk ▸ h) (by omega), fun _ => ⟨fun w hw => ?_, weilDeligne_one_monodromy_eq_zero₂ _, ?_⟩⟩
    · rw [eB k w, hP.2 k _ ((deg_zero ha w).1 hw)]
    · rw [eB k Φ, hΦ]; exact hG.2 k

theorem of_c3 (hin : i ≤ n) (ha : LocalCorrespondence.IsArt a) (hΦ : (a x Φ : x.K) = ϖ) {c : ℕ} (hχ : IsChi c ϖ χ)
    (h : C3 σ ι a r i χ Φ) :
    ∃ A B, IsPair χ i A B ∧ Good ι ϖ i A B ∧ SuppAB a r σ i A B ∧ (r x n σ).N = 0 := by
  obtain ⟨U, hU, hk⟩ := h
  let g : Fin i ⊕ Fin (n - i) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have hl : ∀ k, (g (.inl k)).val < i := fun k => by simp [g]
  have hr : ∀ k, i ≤ (g (.inr k)).val := fun k => by simp [g]
  let A : Fin i → x.K →*₀ ℂ := fun k => unr (Units.mk0 ((U (g (.inl k))).ρ Φ 0 0) (cong_ne_zero ι ((hk _).1 (hl k)).2))
  let B : Fin (n - i) → x.K →*₀ ℂ :=
    fun k => ram χ (Units.mk0 ((U (g (.inr k))).ρ Φ 0 0) (cong_ne_zero' ι ((hk _).2 (hr k)).2.2))
  have hA : ∀ k, A k (ϖ : x.K) = (U (g (.inl k))).ρ Φ 0 0 := fun k => unr_unif _ hχ.1
  have hB : ∀ k, B k (ϖ : x.K) = (U (g (.inr k))).ρ Φ 0 0 := fun k => ram_unif _ hχ.1 hχ.2.1
  have hN := (sum_mat hU).1
  refine ⟨A, B, ⟨fun k u hu => unr_unit _ hu, fun k u hu => ram_unit χ _ hu⟩,
    ⟨fun k => by rw [hA]; exact ((hk _).1 (hl k)).2, fun k => by rw [hB]; exact ((hk _).2 (hr k)).2.2⟩,
    ⟨U, (isSum_semisimplification_iff hN).2 hU, g, fun k => isCharacterOf_of_inertia_of_frobenius ha hχ.1 hΦ _ _ (fun w hw => ?_) (hA k).symm,
      fun k => isCharacterOf_of_inertia_of_frobenius ha hχ.1 hΦ _ _ (fun w hw => ?_) (hB k).symm⟩, hN⟩
  · rw [(unr_iff _).1 ((hk _).1 (hl k)).1 w hw]; exact (unr_unit _ ((deg_zero ha w).1 hw)).symm
  · rw [((hk _).2 (hr k)).1 w hw]; exact (ram_unit χ _ ((deg_zero ha w).1 hw)).symm

theorem supp_roots (hΦ : (a x Φ : x.K) = ϖ) {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ}
    (hS : SuppAB a r σ i A B) : ((r x n σ).ρ Φ).charpoly.roots = uniformizerValueMultiset ϖ A + uniformizerValueMultiset ϖ B := by
  obtain ⟨U, hU, e, eA, eB⟩ := hS
  have h := (sum_mat hU).2 Φ
  rw [show (forgetMonodromy (r x n σ)).ρ = (r x n σ).ρ from rfl] at h
  rw [h, ← Multiset.map_univ_val_equiv e, Multiset.map_map, ← Finset.univ_disjSum_univ, Finset.val_disjSum,
    Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1 <;> refine Multiset.map_congr rfl fun k _ => ?_
  · simp only [Function.comp_apply]; rw [eA k Φ, hΦ]
  · simp only [Function.comp_apply]; rw [eB k Φ, hΦ]

theorem filter_good (hp : p ≠ 2) {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ} (hG : Good ι ϖ i A B) :
    (uniformizerValueMultiset ϖ A + uniformizerValueMultiset ϖ B).filter (fun z => ‖ι.symm z - 1‖ < 1) = uniformizerValueMultiset ϖ A := by
  rw [Multiset.filter_add, Multiset.filter_eq_self.2, Multiset.filter_eq_nil.2, add_zero]
  · intro z hz h
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz
    exact cong_apart hp h (hG.2 k) rfl
  · intro z hz
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hG.1 k

theorem jacquetGenEigenspace_eq_of_support (hp : p ≠ 2) (hΦ : (a x Φ : x.K) = ϖ) {A A' : Fin i → x.K →*₀ ℂ} {B B' : Fin (n - i) → x.K →*₀ ℂ}
    (hG : Good ι ϖ i A B) (hG' : Good ι ϖ i A' B') (hS : SuppAB a r σ i A B) (hS' : SuppAB a r σ i A' B') :
    JacquetGenEigenspace σ ϖ χ i A B = JacquetGenEigenspace σ ϖ χ i A' B' := by
  have h := (supp_roots hΦ hS).symm.trans (supp_roots hΦ hS')
  have hA : uniformizerValueMultiset ϖ A = uniformizerValueMultiset ϖ A' := by rw [← filter_good hp hG, h, filter_good hp hG']
  rw [hA] at h
  have hB : uniformizerValueMultiset ϖ B = uniformizerValueMultiset ϖ B' := add_left_cancel h
  have e1 : chP (n := n) ϖ i A = chP (n := n) ϖ i A' := funext fun j => by
    simp only [uniformizerValueMultiset] at hA; simp only [chP, hA]
  have e2 : chM ϖ i B = chM ϖ i B' := funext fun j => by
    simp only [uniformizerValueMultiset] at hB; simp only [chM, hB]
  simp only [JacquetGenEigenspace, e1, e2]

theorem good_apart (hp : p ≠ 2) (hq : ‖ι.symm (x.q : ℂ) - 1‖ < 1) {A : Fin i → x.K →*₀ ℂ}
    {B : Fin (n - i) → x.K →*₀ ℂ} (hG : Good ι ϖ i A B) : Apart ϖ i A B := by
  rw [map_natCast] at hq
  intro k l _
  refine ⟨fun e => cong_apart hp (hG.1 k) (hG.2 l) (congrArg ι.symm e), fun e => ?_, fun e => ?_⟩
  · have := cong_mul (p := p) x.q hq (s := -1) (by simp) (by simpa using hG.2 l)
    refine cong_apart hp (hG.1 k) (by simpa using this) ?_
    rw [e, map_mul, map_natCast]
  · have := cong_mul (p := p) x.q hq (s := 1) (by simp) (hG.1 k)
    refine cong_apart hp this (hG.2 l) ?_
    rw [← e, map_mul, map_natCast]

theorem line (hp : p ≠ 2) {ε : LocalCorrespondence.EpsilonFactorFunction} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (l4 : L4) (f41 : InvertiblePartIsoJacquet) (hg : σ.Generic)
    (hq : ‖ι.symm (x.q : ℂ) - 1‖ < 1) (hχ : IsChi 1 ϖ χ) (hΦ : (a x Φ : x.K) = ϖ) (hi : i = n - i + 1) (hin : i ≤ n) :
    (C3 σ ι a r i χ Φ → Module.finrank ℂ (Submodule.span ℂ (SelectedSpanningSet σ ι i ϖ χ)) = 1) ∧
      (¬ C3 σ ι a r i χ Φ → Submodule.span ℂ (SelectedSpanningSet σ ι i ϖ χ) = ⊥) := by
  obtain ⟨F1, F2, F3⟩ := f41 x n i 1 σ hg hin le_rfl ϖ χ hχ
  have ha : LocalCorrespondence.IsArt a := hL.1
  have hL4 := l4 a ε r hL x n i 1 σ hg hin le_rfl ϖ χ hχ
  have inj : ∀ v ∈ Submodule.span ℂ (SelectedSpanningSet σ ι i ϖ χ), (JacquetKernel σ i).mkQ v = 0 → v = 0 := fun v hv e =>
    F1 (Submodule.span_le.2 (show SelectedSpanningSet σ ι i ϖ χ ⊆ (InvertibleEigenSubmodule σ i 1 ϖ χ hχ.1 : Set σ.V) from fun w hw => hw.1) hv)
      (InvertibleEigenSubmodule σ i 1 ϖ χ hχ.1).zero_mem (by simpa using e)
  constructor
  · intro h3
    obtain ⟨A, B, hP, hG, hS, hN⟩ := of_c3 hin ha hΦ hχ h3
    have h1 := ((hL4 A B hP).2 (good_apart hp hq hG)).1 ⟨hS, hN⟩
    have hmap : (Submodule.span ℂ (SelectedSpanningSet σ ι i ϖ χ)).map (JacquetKernel σ i).mkQ = JacquetGenEigenspace σ ϖ χ i A B := by
      refine le_antisymm ?_ (jacquetGenEigenspace_le_map_span_selected hi hin hχ F1 F2 F3 hG)
      rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.2 fun v hv => ?_
      obtain ⟨A', B', hP', hG', hy⟩ := exists_pair_of_mem_selectedSpanningSet hi hin hχ F1 F2 F3 hv
      by_cases h0 : (Submodule.Quotient.mk v : Jac σ i) = 0
      · show _ ∈ JacquetGenEigenspace σ ϖ χ i A B
        rw [Submodule.mkQ_apply, h0]; exact Submodule.zero_mem _
      · have hne : JacquetGenEigenspace σ ϖ χ i A' B' ≠ ⊥ := fun e => h0 (by rw [e] at hy; simpa using hy)
        show (Submodule.Quotient.mk v : Jac σ i) ∈ JacquetGenEigenspace σ ϖ χ i A B
        rw [← jacquetGenEigenspace_eq_of_support hp hΦ hG' hG ((hL4 A' B' hP').1 hne) hS]
        exact hy
    rw [← h1, ← hmap, ← LinearMap.range_domRestrict]
    refine (LinearMap.finrank_range_of_inj fun u w e => Subtype.ext (sub_eq_zero.1 (inj _ (sub_mem u.2 w.2) ?_))).symm
    rw [map_sub, sub_eq_zero]; exact e
  · intro h3
    refine Submodule.span_eq_bot.2 fun v hv => ?_
    obtain ⟨A, B, hP, hG, hy⟩ := exists_pair_of_mem_selectedSpanningSet hi hin hχ F1 F2 F3 hv
    refine inj v (Submodule.subset_span hv) ?_
    rw [((hL4 A B hP).2 (good_apart hp hq hG)).2 fun h => h3 (c3_of hin ha hΦ hP hG h.1 h.2)] at hy
    simpa using hy
end ArtinGaloisProofs.f43
