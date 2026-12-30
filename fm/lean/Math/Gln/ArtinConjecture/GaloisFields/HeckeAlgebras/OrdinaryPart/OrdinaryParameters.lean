import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.EigenvectorPairs
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
open LocalCorrespondence (WD)
open DworkFamily.St (Ql)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {σ : LocalCorrespondence.Irr x (m + 1)} {p : ℕ} [Fact p.Prime]
  {ι : Ql p ≃+* ℂ} {s : Fin (m + 1) → ℝ}

def e0 : Fin m ⊕ Fin (m + 1 - m) ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr (by omega))

theorem e0_inl (k : Fin m) : (e0 (.inl k) : Fin (m + 1)).val = k.val := by simp [e0]
theorem e0_inr (k : Fin (m + 1 - m)) : (e0 (.inr k) : Fin (m + 1)).val = m := by
  simp [e0]; have := k.isLt; omega

def Good (a : LocalCorrespondence.ArtinMapFamily) (r : LocalCorrespondence.Rec) (σ : LocalCorrespondence.Irr x (m + 1)) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (ι : Ql p ≃+* ℂ) (t : ℝ)
    (A : Fin m → x.K →*₀ ℂ) (B : Fin (m + 1 - m) → x.K →*₀ ℂ) : Prop :=
  IsPair (n := m + 1) χ m A B ∧ SuppAB a r σ m A B ∧ (r x (m + 1) σ).N = 0 ∧ val ι (B b0 ϖ) = t

def Shape (a : LocalCorrespondence.ArtinMapFamily) (r : LocalCorrespondence.Rec) (σ : LocalCorrespondence.Irr x (m + 1)) (χ : x.K →*₀ ℂ) (ι : Ql p ≃+* ℂ) (Φ : x.W) (t : ℝ) : Prop :=
  ∃ U : Fin (m + 1) → WD x 1, WD.IsSum U 0 (r x (m + 1) σ) ∧ ∀ k : Fin (m + 1), (k.val < m → (U k).Unr) ∧
    (k.val = m → (∀ w, LocalCorrespondence.LF.deg w = 0 → (U k).ρ w 0 0 = χ (a x w : x.K)) ∧ (U k).N = 0 ∧ val ι ((U k).ρ Φ 0 0) = t)

theorem shape_good {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (hχ : IsChi c ϖ χ) {r : LocalCorrespondence.Rec} {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ)
    {t : ℝ} (h : Shape a r σ χ ι Φ t) : ∃ A B, Good a r σ ϖ χ ι t A B := by
  obtain ⟨U, hU, hk⟩ := h
  have hlt : ∀ k : Fin m, (e0 (.inl k) : Fin (m + 1)).val < m := fun k => (e0_inl k).trans_lt k.isLt
  have hN : (r x (m + 1) σ).N = 0 := sum_N_zero hU fun k => by
    rcases Nat.lt_or_ge k.val m with h | h
    · exact ((hk k).1 h).1
    · exact ((hk k).2 (by omega)).2.1
  have hne : ∀ k, (U k).ρ Φ 0 0 ≠ 0 := fun k h0 => by
    have := congrArg (fun M : LocalCorrespondence.Mat 1 => M 0 0) (show (U k).ρ Φ * (U k).ρ Φ⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    simp [Matrix.mul_apply, h0] at this
  refine ⟨fun k => unramifiedTwistCharacter₂ 1 (hne (e0 (.inl k))), fun k => unramifiedTwistCharacter₂ χ (hne (e0 (.inr k))), ⟨fun k u h => ?_, fun k u h => ?_⟩,
    ⟨U, sum_ss' hN hU, e0, fun k => ?_, fun k => ?_⟩, hN, ?_⟩
  · rw [chOf_apply_of_valuation_eq_one _ _ h, triv_of_one (fun e => by simp [e] at h)]
  · rw [chOf_apply_of_valuation_eq_one _ _ h]
  · refine chOf_of_values_frobenius_and_units ha hχ.1 hΦ (fun w hw => ?_) (chOf_apply_uniformizer _ _ hχ.1 (triv_of_one ϖ.ne_zero)).symm
    rw [chOf_apply_of_valuation_eq_one _ _ (v_of_deg ha hw), triv_of_one (Units.ne_zero _), (unr_iff.1 ((hk _).1 (hlt k))).2 w hw]
  · refine chOf_of_values_frobenius_and_units ha hχ.1 hΦ (fun w hw => ?_) (chOf_apply_uniformizer _ _ hχ.1 hχ.2.1).symm
    rw [chOf_apply_of_valuation_eq_one _ _ (v_of_deg ha hw)]; exact ((hk _).2 (e0_inr k)).1 w hw
  · rw [chOf_apply_uniformizer _ _ hχ.1 hχ.2.1]; exact ((hk _).2 (e0_inr b0)).2.2

theorem good_shape {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {r : LocalCorrespondence.Rec} {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ)
    {t : ℝ} {A : Fin m → x.K →*₀ ℂ} {B : Fin (m + 1 - m) → x.K →*₀ ℂ} (h : Good a r σ ϖ χ ι t A B) :
    Shape a r σ χ ι Φ t := by
  obtain ⟨⟨hA, hB⟩, ⟨U, hU, e, eA, eB⟩, hN, ht⟩ := h
  have hU' := sum_perm (isSum_of_isSum_semisimplification hN hU) (e0.symm.trans e)
  refine ⟨_, hU', fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · obtain ⟨i | i, rfl⟩ := e0.surjective k
    swap
    · rw [e0_inr] at hk; omega
    refine unr_iff.2 ⟨sum_N_zero' hU' hN _, fun w hw => ?_⟩
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [eA _ w, hA _ _ (v_of_deg ha hw)]
  · obtain rfl : k = e0 (.inr b0) := Fin.ext (hk.trans (e0_inr _).symm)
    refine ⟨fun w hw => ?_, sum_N_zero' hU' hN _, ?_⟩
    · simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [eB _ w, hB _ _ (v_of_deg ha hw)]
    · simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [eB _ Φ, hΦ, ht]

theorem eig_multiset {a : LocalCorrespondence.ArtinMapFamily} {U : Fin (m + 1) → WD x 1} {A : Fin m → x.K →*₀ ℂ} {B : Fin (m + 1 - m) → x.K →*₀ ℂ}
    (e : Fin m ⊕ Fin (m + 1 - m) ≃ Fin (m + 1)) (eA : ∀ k, IsCharacterOfWeilDeligneRep a (U (e (.inl k))) (A k))
    (eB : ∀ k, IsCharacterOfWeilDeligneRep a (U (e (.inr k))) (B k)) {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ) :
    (Finset.univ.val.map fun k => (U k).ρ Φ 0 0) = B b0 ϖ ::ₘ Finset.univ.val.map fun k => A k ϖ := by
  have hu : (Finset.univ : Finset (Fin (m + 1 - m))) = {b0} := Finset.ext fun k => by simp [b0_eq k]
  have h1 : (Finset.univ.val.map fun k => (U k).ρ Φ 0 0) =
      (Finset.univ : Finset (Fin m ⊕ Fin (m + 1 - m))).val.map fun k => (U (e k)).ρ Φ 0 0 := by
    conv_lhs => rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
    rfl
  rw [h1, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    hu, Finset.singleton_val, Multiset.map_singleton, Multiset.add_comm, Multiset.singleton_add]
  refine congrArg₂ Multiset.cons ?_ (Multiset.map_congr rfl fun k _ => ?_)
  · show (U (e (.inr b0))).ρ Φ 0 0 = _
    rw [eB _ Φ, hΦ]
  · show (U (e (.inl k))).ρ Φ 0 0 = _
    rw [eA _ Φ, hΦ]

variable (C : Ctx σ c ϖ χ ι s)
include C

theorem hF_int {A : Fin m → x.K →*₀ ℂ} {B : Fin (m + 1 - m) → x.K →*₀ ℂ} (h : JacquetGenEigenspace σ ϖ χ m A B ≠ ⊥)
    (h2 : val ι (B b0 ϖ) = PartialSum₂ s (m + 1) - PartialSum₂ s m) :
    (∀ k, val ι (A k ϖ) < PartialSum₂ s (m + 1) - PartialSum₂ s m) ∧ Apart ϖ m A B := by
  obtain ⟨h1, h3⟩ := good C h
  obtain ⟨h4, h5⟩ := h3 (by linarith)
  refine ⟨fun k => ?_, h5⟩
  have := h4 k
  have := C.hs ⟨m - 1, by omega⟩ ⟨m, by omega⟩ (by simp; have := C.hm; omega)
  have := partialSum_succ_eq_add (s := s) (le_refl m)
  linarith [C.hq]

theorem jacquetGenEigenspace_unique {a : LocalCorrespondence.ArtinMapFamily} {r : LocalCorrespondence.Rec} {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ)
    {A A' : Fin m → x.K →*₀ ℂ} {B B' : Fin (m + 1 - m) → x.K →*₀ ℂ}
    (h : Good a r σ ϖ χ ι (PartialSum₂ s (m + 1) - PartialSum₂ s m) A B) (h' : Good a r σ ϖ χ ι (PartialSum₂ s (m + 1) - PartialSum₂ s m) A' B')
    (n : JacquetGenEigenspace σ ϖ χ m A B ≠ ⊥) : JacquetGenEigenspace σ ϖ χ m A B = JacquetGenEigenspace σ ϖ χ m A' B' := by
  obtain ⟨U, hU, e, eA, eB⟩ := h.2.1
  obtain ⟨U', hU', e', eA', eB'⟩ := h'.2.1
  have hm := sum_eig hU hU' Φ
  rw [eig_multiset (ϖ := ϖ) e eA eB hΦ, eig_multiset (ϖ := ϖ) e' eA' eB' hΦ] at hm
  have hb : B b0 ϖ = B' b0 ϖ := by
    have : B' b0 ϖ ∈ B b0 ϖ ::ₘ Finset.univ.val.map fun k => A k ϖ := hm ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.1 this with h0 | h0
    · exact h0.symm
    · obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 h0
      have := (hF_int C n h.2.2.2).1 k
      rw [show A k ϖ = B' b0 ϖ from hk, h'.2.2.2] at this
      exact absurd this (lt_irrefl _)
  rw [hb, Multiset.cons_inj_right] at hm
  have e1 : ∀ j, chP (n := m + 1) ϖ m A j = chP (n := m + 1) ϖ m A' j := fun j => by rw [chP_eq, chP_eq, hm]
  have e2 : ∀ j, chM (n := m + 1) ϖ m B j = chM (n := m + 1) ϖ m B' j := fun j => by
    rw [chM, chM, funext fun k => show B k ϖ = B' k ϖ by rw [b0_eq k, hb]]
  simp only [JacquetGenEigenspace, e1, e2]

theorem selected_mem_of_eigenspaces_le {v : σ.V} (hv : v ∈ InvertiblePartSubmodule C.hχ σ) {cz : ℂ} (hcz : val ι cz = val ι (x.q : ℂ) * ((m : ℝ) / 2) + PartialSum₂ s m)
    (h : GEv (centralBlockOperator σ m ϖ) cz v) (X : Submodule ℂ (Jac σ m))
    (hX : ∀ A B, IsPair (n := m + 1) χ m A B → JacquetGenEigenspace σ ϖ χ m A B ≠ ⊥ →
      val ι ((Finset.univ.val.map fun k => A k ϖ).esymm m) = PartialSum₂ s m → JacquetGenEigenspace σ ϖ χ m A B ≤ X) :
    jacquetQuotientMap σ v ∈ X := by
  haveI := finiteDimensional_JE C.hχ C.hc C.hS
  have hy : jacquetQuotientMap σ v ∈ JacquetModuleEigenspace σ m χ := by
    rw [← SetLike.mem_coe, ← C.hS]; exact Set.mem_image_of_mem _ hv
  have hq : (x.q : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 q_pos.ne')
  have h' : GEv (⇑(HeckeJacquetOperator C.hχ le_rfl σ)) (cz / (x.q : ℂ) ^ m) (jacquetQuotientMap σ v) :=
    (genEigenvector_centralBlockOperator_iff C.hχ C.hc C.hI C.hF _ hv).1 (by rwa [mul_div_cancel₀ _ hq])
  have k1 : ∀ {j} (hj : j ≤ m), ∀ u ∈ JacquetModuleEigenspace σ m χ, HeckeJacquetOperator C.hχ hj σ u ∈ JacquetModuleEigenspace σ m χ :=
    fun hj u hu => HJ_mem_JE C.hχ C.hc C.hS C.hF hj hu
  have k2 : ∀ u ∈ JacquetModuleEigenspace σ m χ, LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m) u ∈ JacquetModuleEigenspace σ m χ :=
    fun u hu => PJ_mem_JE_of_central C.hχ C.hc lm_lev (fun h hh => lm_comm hh) hu
  let f : Fin (m + 1) → Module.End ℂ (JacquetModuleEigenspace σ m χ) := fun k =>
    if hk : k.val + 1 ≤ m then (HeckeJacquetOperator C.hχ hk σ).restrict (k1 hk) else (LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m)).restrict k2
  have hc' : ∀ i j, Commute (f i) (f j) := by
    intro i j
    refine LinearMap.ext fun u => Subtype.ext ?_
    simp only [f]
    split_ifs with hi hj hj
    · exact heckeJacquetOperator_comm C.hχ hj C.hm hi u.2
    · exact (PJ_lm_HJ_comm C.hχ C.hc hi u.1).symm
    · exact PJ_lm_HJ_comm C.hχ C.hc hj u.1
    · rfl
  have hm1 : m - 1 + 1 = m := by have := C.hm; omega
  let i0 : Fin (m + 1) := ⟨m - 1, by omega⟩
  have hf0 : ∀ u : JacquetModuleEigenspace σ m χ, (f i0 u : Jac σ m) = HeckeJacquetOperator C.hχ le_rfl σ u.1 := by
    intro u
    simp only [f, i0, dif_pos hm1.le, LinearMap.restrict_coe_apply]
    have : ∀ j (hj : j ≤ m), j = m → HeckeJacquetOperator C.hχ hj σ = HeckeJacquetOperator C.hχ le_rfl σ := by
      intro j hj e; subst e; rfl
    rw [this _ _ hm1]
  refine joint_le f hc' i0 (cz / (x.q : ℂ) ^ m) (X.comap (JacquetModuleEigenspace σ m χ).subtype) ?_ (x := ⟨jacquetQuotientMap σ v, hy⟩) ?_
  · intro e he y hye
    show (y : Jac σ m) ∈ X
    by_cases h0 : (y : Jac σ m) = 0
    · rw [h0]; exact zero_mem _
    have hα : ∀ j, 1 ≤ j → ∀ hj : j ≤ m, GEv (⇑(HeckeJacquetOperator C.hχ hj σ)) (e ⟨j - 1, by omega⟩) y.1 := by
      intro j h1 hj
      have := hye ⟨j - 1, by omega⟩
      simp only [f, show j - 1 + 1 = j by omega, dif_pos hj] at this
      exact (mem_maxGenEigenspace_restrict_iff (k1 hj) _ y.2).1 this
    have hβ : GEv (⇑(LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m))) (e (LastIndex₄ m)) y.1 := by
      have := hye (LastIndex₄ m)
      simp only [f, dif_neg (show ¬ ((LastIndex₄ m : Fin (m + 1)).val + 1 ≤ m) by simp)] at this
      exact (mem_maxGenEigenspace_restrict_iff k2 _ y.2).1 this
    obtain ⟨A, B, hP, hmem, hval⟩ := pair_of C (α := fun j => if hj : j - 1 < m + 1 then e ⟨j - 1, hj⟩ else 0) (β := e (LastIndex₄ m))
      y.2 h0 (fun j h1 hj => by rw [dif_pos (by omega)]; exact hα j h1 hj) hβ (by
        rw [dif_pos (by omega : m - 1 < m + 1), show e ⟨m - 1, _⟩ = e i0 from rfl, he, mul_div_cancel₀ _ hq, hcz])
    exact hX A B hP (fun hb => h0 (by rw [hb] at hmem; exact hmem)) hval hmem
  · rw [← genEigenvector_iff_mem_maxGenEigenspace]
    have := (genEigenvector_map_iff (JacquetModuleEigenspace σ m χ).subtype (f := ⇑(f i0)) (g := HeckeJacquetOperator C.hχ le_rfl σ) (E := ⊤)
      (Set.injOn_of_injective Subtype.val_injective) (fun _ _ => trivial) one_ne_zero
      (fun w _ => (hf0 w).trans (one_smul ℂ _).symm) (cz / (x.q : ℂ) ^ m) (v := ⟨jacquetQuotientMap σ v, hy⟩) Submodule.mem_top).2 h'
    rwa [one_mul] at this
end ArtinGaloisProofs.f42
