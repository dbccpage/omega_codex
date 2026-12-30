import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.Determinants
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.BrauerInduction.InducedHeckeCharacters
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.SmallnessUnderOperations
set_option backward.isDefEq.respectTransparency false

variable {x : LF}

theorem deg_hom (w w' : x.W) : deg (w * w') = deg w + deg w' := rfl

theorem deg_inv' (w : x.W) : deg w⁻¹ = -deg w := rfl

theorem deg_pow (w : x.W) (k : ℕ) : deg (w ^ k) = k * deg w := by
  induction k with
  | zero => simp [deg]
  | succ k ih => rw [pow_succ, deg_hom, ih]; push_cast; ring

theorem deg_one_ex (h : LocalCorrespondence.LLC) (x : LF) : ∃ T : x.W, deg T = 1 := by
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.BrauerInductionData.ex_deg h x 1
  exact ⟨w⁻¹, by rw [deg_inv', hw]; simp⟩

theorem deg_any (h : LocalCorrespondence.LLC) (x : LF) (d : ℤ) : ∃ w : x.W, deg w = d := by
  obtain ⟨T, hT⟩ := deg_one_ex h x
  rcases Int.eq_nat_or_neg d with ⟨k, rfl | rfl⟩
  · exact ⟨T ^ k, by rw [deg_pow, hT, mul_one]⟩
  · exact ⟨(T ^ k)⁻¹, by rw [deg_inv', deg_pow, hT, mul_one]⟩

theorem rho_deg {n : ℕ} {V : WD x n} (hV : V.Unr) {w w' : x.W} (h : deg w = deg w') : V.ρ w = V.ρ w' := by
  have h1 : V.ρ (w * w'⁻¹) = 1 := ArtinGaloisProofs.DegreeOneTowerBaseChange.rho_one hV.2 (by rw [deg_hom, deg_inv', h]; ring)
  calc V.ρ w = V.ρ (w * w'⁻¹ * w') := by rw [inv_mul_cancel_right]
    _ = _ := by rw [map_mul, h1, one_mul]

theorem tr_deg {n : ℕ} {V : WD x n} (hV : V.Unr) {w w' : x.W} (h : deg w = deg w') : V.tr w = V.tr w' := by
  unfold WD.tr; rw [rho_deg hV h]

theorem nrm_inj {y : LF} {f : ℕ} (hq : y.q = x.q ^ f) {w' : y.W} {w : x.W} (h : nrm 1 w = nrm 1 w') :
    deg w = f * deg w' := by
  simp only [nrm, mul_one, Complex.cpow_intCast] at h
  have h2 : ((x.q : ℝ) : ℂ) ^ deg w = ((x.q : ℝ) : ℂ) ^ ((f : ℤ) * deg w') := by
    rw [zpow_mul, zpow_natCast]
    rw [hq] at h
    push_cast at h ⊢
    exact h
  have hq1 := ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt x
  exact zpow_right_injective₀ (zero_lt_one.trans hq1) hq1.ne' (Complex.ofReal_injective (by push_cast at h2 ⊢; exact h2))

theorem deg_im {y : LF} (e : Ext x y) {f : ℕ} (hq : y.q = x.q ^ f) {w' : y.W} {w : x.W} (hi : e.Im w' w) :
    deg w = f * deg w' := nrm_inj hq (nrm_im e hi 1)

theorem im_ex (h : LocalCorrespondence.LLC) {y : LF} (e : Ext x y) {f : ℕ} (hf : 0 < f) (hd : e.deg = f) (hq : y.q = x.q ^ f) {w : x.W}
    (hw : (f : ℤ) ∣ deg w) : ∃ w' : y.W, e.Im w' w := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨M', ho⟩ := WeilDeligneDictionary.exists_model_extension x y e M
  obtain ⟨ho', hdeg, him⟩ := WeilDeligneDictionary.Fin1.ovFact x y e M M' 1 ho
  have hle : M'.pt.W ≤ M.pt.W := fun g hg => by
    obtain ⟨w0, hw0, -⟩ := h.2.1.2.1 _ _ e (M'.θ.symm ⟨g, hg⟩)
    have := (him _ w0).1 hw0
    simp only [one_mul, inv_one, mul_one, MulEquiv.apply_symm_apply] at this
    rw [this]; exact (M.θ w0).2
  have hWW : WeilDeligneTheory.WW M.pt.k M'.pt.P = M.pt.W := by
    have h2 : M'.pt.P = M.pt.P := by simpa using ho'.eq
    rw [h2]
  rw [hWW, hd] at hdeg
  let ψ : M.pt.W →* Multiplicative ℤ :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (deg (M.θ.symm g))) fun a b => by
      simp only [map_mul, deg_hom]; rfl
  let A : Subgroup M.pt.W := (AddSubgroup.zmultiples (f : ℤ)).toSubgroup.comap ψ
  have hA : ∀ g, g ∈ A ↔ (f : ℤ) ∣ deg (M.θ.symm g) := fun g => Int.mem_zmultiples_iff
  have hHA : M'.pt.W.subgroupOf M.pt.W ≤ A := fun g hg => by
    rw [hA]
    have hg' : (g : CharactersWithLocalConditions.G) ∈ M'.pt.W := hg
    refine ⟨deg (M'.θ.symm ⟨g, hg'⟩), deg_im e hq ((him _ _).2 ?_)⟩
    simp
  have hψ : Function.Surjective ψ := fun d => by
    obtain ⟨w0, hw0⟩ := deg_any h x (Multiplicative.toAdd d)
    exact ⟨M.θ w0, by simp [ψ, hw0]⟩
  have hAi : A.index = f := by
    rw [Subgroup.index_comap_of_surjective _ hψ, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]
  have h1 := Subgroup.relIndex_mul_index hHA
  rw [hAi, show (M'.pt.W.subgroupOf M.pt.W).index = f from hdeg.symm] at h1
  have h2 : (M'.pt.W.subgroupOf M.pt.W).relIndex A = 1 := Nat.eq_of_mul_eq_mul_right hf (by rw [h1, one_mul])
  have hmem : M.θ w ∈ A := by rw [hA, MulEquiv.symm_apply_apply]; exact hw
  have hin : ((M.θ w : M.pt.W) : CharactersWithLocalConditions.G) ∈ M'.pt.W := Subgroup.relIndex_eq_one.1 h2 hmem
  refine ⟨M'.θ.symm ⟨_, hin⟩, (him _ _).2 ?_⟩
  simp

theorem ind_trace (h : LocalCorrespondence.LLC) {ι : Type} [Fintype ι] {y : ι → LF} (e : ∀ i, Ext x (y i)) {m n : ℕ}
    {V : ∀ i, WD (y i) m} {U : WD x n} (hI : WD.IsInd e V U) (f : ι → ℕ) (hf : ∀ i, 0 < f i)
    (hd : ∀ i, (e i).deg = f i) (hq : ∀ i, (y i).q = x.q ^ f i) (hV : ∀ i, (V i).Unr) (c : ι → ℤ → ℂ)
    (hc : ∀ i w', (V i).tr w' = c i (deg w')) (w : x.W) :
    U.tr w = ∑ i, if (f i : ℤ) ∣ deg w then (f i : ℂ) * c i (deg w / f i) else 0 := by
  obtain ⟨hn, j, hj, hw⟩ := hI
  obtain ⟨T, hT⟩ := deg_one_ex h x
  choose R hR using fun i (d : ℤ) => deg_any h (y i) d
  have hVd : ∀ i (w' : (y i).W), (V i).ρ w' = (V i).ρ (R i (deg w')) := fun i w' => rho_deg (hV i) (hR i _).symm
  have key : ∀ i (u : x.W) (q : ℤ), deg u = f i * q → U.ρ u * j i = j i * (V i).ρ (R i q) := by
    intro i u q hu
    obtain ⟨u', hu'⟩ := im_ex h (e i) (hf i) (hd i) (hq i) (w := u) ⟨q, hu⟩
    have h1 := deg_im (e i) (hq i) hu'
    rw [hu] at h1
    have h2 : q = deg u' := mul_left_cancel₀ (by have := hf i; positivity) h1
    rw [(hw i).2 u' u hu', hVd i u', h2]
  let k' : ∀ i, ℤ → Fin (f i) := fun i d => ⟨(d % (f i : ℤ)).toNat, by
    have h1 : (0 : ℤ) < f i := by exact_mod_cast hf i
    have := Int.emod_nonneg d h1.ne'; have := Int.emod_lt_of_pos d h1; omega⟩
  let κ := Σ i, Fin (f i) × Fin m
  let B : Matrix (Fin n) κ ℂ := Matrix.of fun a p => (U.ρ (T ^ (p.2.1 : ℕ)) * j p.1) a p.2.2
  let D : x.W → Matrix κ κ ℂ := fun u => Matrix.of fun r p =>
    if hh : p.1 = r.1 then
      (if (r.2.1 : ℕ) = (k' p.1 (deg u + (p.2.1 : ℕ)) : ℕ) then
        (V r.1).ρ (R r.1 ((deg u + (p.2.1 : ℕ)) / (f r.1 : ℤ))) r.2.2 p.2.2 else 0)
    else 0
  have hcol : ∀ i (k : Fin (f i)) (u : x.W), U.ρ u * (U.ρ (T ^ (k : ℕ)) * j i) =
      U.ρ (T ^ (k' i (deg u + (k : ℕ)) : ℕ)) * j i * (V i).ρ (R i ((deg u + (k : ℕ)) / (f i : ℤ))) := by
    intro i k u
    set k1 : ℕ := (k' i (deg u + (k : ℕ)) : ℕ) with hk1
    have hq1 : deg ((T ^ k1)⁻¹ * u * T ^ (k : ℕ)) = f i * ((deg u + (k : ℕ)) / (f i : ℤ)) := by
      rw [deg_hom, deg_hom, deg_inv', deg_pow, deg_pow, hT, mul_one, mul_one]
      have h1 := Int.mul_ediv_add_emod (deg u + (k : ℕ)) (f i)
      have h2 := Int.emod_nonneg (deg u + (k : ℕ)) (show (f i : ℤ) ≠ 0 by have := hf i; omega)
      simp only [hk1, k']
      omega
    rw [Matrix.mul_assoc _ (j i), ← key i _ _ hq1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, ← map_mul]
    congr 2
    group
  have hBD : ∀ u, U.ρ u * B = B * D u := by
    intro u
    ext a ⟨i, k, b⟩
    have := congrFun (congrFun (hcol i k u) a) b
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mul_apply, B, Matrix.of_apply]
    rw [this, Fintype.sum_sigma, Fintype.sum_eq_single i, Fintype.sum_prod_type,
      Fintype.sum_eq_single (k' i (deg u + (k : ℕ)))]
    · simp [D]
    · intro q hq
      have hne : ((q : ℕ) ≠ (k' i (deg u + (k : ℕ)) : ℕ)) := fun hh => hq (Fin.ext hh)
      simp [D, hne]
    · intro q hq
      simp [D, Ne.symm hq]
  have e' : κ ≃ Fin n := Fintype.equivFinOfCardEq (by simp [κ, hn, hd])
  have hs : Function.Surjective (B.submatrix id e'.symm).mulVecLin := by
    have hR' : ∀ (b : κ → ℂ), B *ᵥ b ∈ LinearMap.range (B.submatrix id e'.symm).mulVecLin := by
      intro b
      refine ⟨fun c => b (e'.symm c), ?_⟩
      funext a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      exact Equiv.sum_comp e'.symm (fun p => B a p * b p)
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj, iSup_le_iff]
    intro i
    rw [iSup_le_iff]
    intro u
    rintro _ ⟨a, rfl⟩
    let i0 : κ → ℂ := fun p => if hh : p.1 = i then (if (p.2.1 : ℕ) = 0 then a p.2.2 else 0) else 0
    have h0 : B *ᵥ i0 = j i *ᵥ a := by
      funext r
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply]
      rw [Fintype.sum_sigma, Fintype.sum_eq_single i, Fintype.sum_prod_type,
        Fintype.sum_eq_single (⟨0, hf i⟩ : Fin (f i))]
      · simp [i0]
      · intro q hq
        have hne : (q : ℕ) ≠ 0 := fun hh => hq (Fin.ext hh)
        simp [i0, hne]
      · intro q hq
        simp [i0, hq]
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← h0, Matrix.mulVec_mulVec, hBD, ← Matrix.mulVec_mulVec]
    exact hR' _
  have h2 : U.ρ w * B.submatrix id e'.symm = B.submatrix id e'.symm * (D w).submatrix e'.symm e'.symm := by
    rw [show B.submatrix id e'.symm * (D w).submatrix e'.symm e'.symm = (B * D w).submatrix id e'.symm from
      Matrix.submatrix_mul_equiv _ _ _ _ _, ← hBD]
    rfl
  have hu : IsUnit (B.submatrix id e'.symm).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 hs)
  have h3 : (D w).submatrix e'.symm e'.symm = (B.submatrix id e'.symm)⁻¹ * U.ρ w * B.submatrix id e'.symm := by
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have h4 : (U.ρ w).trace = (D w).trace := by
    have : ((D w).submatrix e'.symm e'.symm).trace = (U.ρ w).trace := by
      rw [h3, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [← this]
    exact Equiv.sum_comp e'.symm (fun p => D w p p)
  show (U.ρ w).trace = _
  rw [h4, Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have hiff : ∀ k : Fin (f i), (k : ℕ) = (k' i (deg w + (k : ℕ)) : ℕ) ↔ (f i : ℤ) ∣ deg w := by
    intro k
    have hk : (k : ℕ) < f i := k.2
    have h0 : (f i : ℤ) ≠ 0 := by have := hf i; omega
    simp only [k']
    constructor
    · intro hh
      have h2 := Int.emod_nonneg (deg w + (k : ℕ)) h0
      have h1 := Int.mul_ediv_add_emod (deg w + (k : ℕ)) (f i)
      exact ⟨(deg w + (k : ℕ)) / (f i : ℤ), by omega⟩
    · rintro ⟨q, hq⟩
      rw [hq, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  split_ifs with hdvd
  · have hdiv : ∀ k : Fin (f i), (deg w + (k : ℕ)) / (f i : ℤ) = deg w / (f i : ℤ) := by
      intro k
      have hk : (k : ℕ) < f i := k.2
      rw [Int.add_ediv_of_dvd_left hdvd, Int.ediv_eq_zero_of_lt (a := ((k : ℕ) : ℤ)) (by omega) (by omega), add_zero]
    have hk2 : ∀ k : Fin (f i), ∑ b, (D w).diag ⟨i, k, b⟩ = c i (deg w / (f i : ℤ)) := by
      intro k
      have : ∀ b, (D w).diag ⟨i, k, b⟩ = (V i).ρ (R i (deg w / (f i : ℤ))) b b := by
        intro b
        simp only [D, Matrix.diag_apply, Matrix.of_apply, dif_pos]
        rw [if_pos ((hiff k).2 hdvd), hdiv k]
      simp only [this]
      have := hc i (R i (deg w / (f i : ℤ)))
      rw [hR] at this
      exact this
    rw [Finset.sum_congr rfl fun k _ => hk2 k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
    have := mt (hiff k).1 hdvd
    simp [D, this]

end ArtinGaloisProofs.SmallnessUnderOperations
