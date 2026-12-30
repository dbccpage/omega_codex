import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.SumUniqueness
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Filter ArtinGalois.EL ArtinGalois.Par
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.FunctionalEquationOperations

theorem im_grp {x y : LF} (e : Ext x y) : ∃ H : Subgroup x.W, H.FiniteIndex ∧ H.index = e.deg ∧
    (∀ w, w ∈ H ↔ ∃ w', e.Im w' w) ∧ ∀ w' w, e.Im w' w → e.Im w'⁻¹ w⁻¹ := by
  obtain ⟨M, M', hl, -, hd, -, hi⟩ := LocalCorrespondence.Fin0.exAll WeilDeligneDictionary.Fin1.ovFact x y e
  have fi : (M'.pt.W.subgroupOf M.pt.W).FiniteIndex := (WeilDeligneTheory.weil.sub _ _ hl).2.choose_spec.2.2.2.1
  refine ⟨(M'.pt.W.subgroupOf M.pt.W).comap M.θ.toMonoidHom, ?_, ?_, fun w => ?_, fun w' w h => ?_⟩
  · constructor
    rw [Subgroup.index_comap_of_surjective _ M.θ.surjective]
    exact fi.index_ne_zero
  · rw [Subgroup.index_comap_of_surjective _ M.θ.surjective, hd]; rfl
  · simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    refine ⟨fun h => ⟨M'.θ.symm ⟨_, h⟩, (hi _ _).2 ?_⟩, fun ⟨w', h⟩ => ?_⟩
    · simp
    · show (M.θ w : CharactersWithLocalConditions.G) ∈ M'.pt.W
      rw [(hi _ _).1 h]; exact (M'.θ w').2
  · rw [hi] at h ⊢; simp [h]

theorem mat_inv {x : LF} {n : ℕ} (V : WD x n) (w : x.W) : V.ρ w⁻¹ * V.ρ w = 1 ∧ V.ρ w * V.ρ w⁻¹ = 1 := by
  constructor <;> rw [← map_mul] <;> simp

theorem gl_mul {n : ℕ} (B : GL (Fin n) ℂ) :
    (B⁻¹).val * B.val = 1 ∧ B.val * (B⁻¹).val = 1 := ⟨Units.inv_mul _, Units.mul_inv _⟩

theorem ind_dual {x : LF} {n m : ℕ} {ι : Type} [Fintype ι] {y : ι → LF} {e : ∀ i, Ext x (y i)}
    {V V' : ∀ i, WD (y i) m} {U U' : WD x n} (h : WD.IsInd e V U) (hV : ∀ i, (V i).IsDual (V' i))
    (hU : U.IsDual U') : WD.IsInd e V' U' := by
  obtain ⟨hn, j, hj, hr⟩ := h
  choose H hH hidx hmem hinv using fun i => im_grp (e i)
  obtain ⟨B, hBN, hBρ⟩ := hU
  choose b hbN hbρ using hV
  have := hH
  let _ : ∀ i, Fintype (x.W ⧸ H i) := fun i => Fintype.ofFinite _
  obtain ⟨J, Jd⟩ : ∃ J : (Σ i, x.W ⧸ H i) → Matrix (Fin n) (Fin m) ℂ, ∀ c, J c = U.ρ c.2.out * j c.1 := ⟨_, fun c => rfl⟩
  have memH : ∀ i (w : x.W), ((w : x.W ⧸ H i).out)⁻¹ * w ∈ H i := fun i w =>
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have split : ∀ i (w : x.W), ∃ w', U.ρ w * j i = J ⟨i, (w : x.W ⧸ H i)⟩ * (V i).ρ w' := fun i w => by
    obtain ⟨w', hw⟩ := (hmem i _).1 (memH i w)
    refine ⟨w', ?_⟩
    rw [Jd]
    rw [Matrix.mul_assoc, ← (hr i).2 w' _ hw, ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel_left]
  have hn' : n = ∑ _c : (Σ i, x.W ⧸ H i), m := by
    rw [hn, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [← hidx i, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hJ : ⨆ c, LinearMap.range (J c).mulVecLin = ⊤ := by
    rw [eq_top_iff, ← hj]
    refine iSup₂_le fun i w => ?_
    obtain ⟨w', hw⟩ := split i w
    rw [hw, Matrix.mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans (le_iSup (fun c => LinearMap.range (J c).mulVecLin) _)
  obtain ⟨P, h1, h2, h3⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.proj_ex (d := fun _ : (Σ i, x.W ⧸ H i) => m) J hn' hJ
  have ext : ∀ {k : ℕ} {A A' : Matrix (Fin k) (Fin n) ℂ}, (∀ c, A * J c = A' * J c) → A = A' := fun {k A A'} hA => by
    rw [← Matrix.mul_one A, ← Matrix.mul_one A', ← h1, Matrix.mul_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [← Matrix.mul_assoc, hA c, Matrix.mul_assoc]
  choose t ht using fun i => (hmem i ((1 : x.W) : x.W ⧸ H i).out).1 (by
    have := memH i 1
    rwa [mul_one, inv_mem_iff] at this)
  obtain ⟨p, pd⟩ : ∃ p : ι → Matrix (Fin m) (Fin n) ℂ, ∀ i, p i = (V i).ρ (t i) * P ⟨i, ((1 : x.W) : x.W ⧸ H i)⟩ := ⟨_, fun i => rfl⟩
  have J1 : ∀ i, J ⟨i, ((1 : x.W) : x.W ⧸ H i)⟩ = j i * (V i).ρ (t i) := fun i => by rw [Jd]; exact (hr i).2 _ _ (ht i)
  have pj : ∀ i, p i * j i = 1 := fun i => by
    have e1 : j i = J ⟨i, ((1 : x.W) : x.W ⧸ H i)⟩ * (V i).ρ (t i)⁻¹ := by
      rw [J1, Matrix.mul_assoc, (mat_inv (V i) (t i)).2, Matrix.mul_one]
    rw [pd]
    rw [e1, Matrix.mul_assoc, ← Matrix.mul_assoc (P _), h2, Matrix.one_mul, (mat_inv (V i) (t i)).2]
  have pz : ∀ i k (w : x.W), ¬ (k = i ∧ w ∈ H k) → p i * (U.ρ w * j k) = 0 := fun i k w hw => by
    obtain ⟨w', e1⟩ := split k w
    rw [pd]
    rw [e1, Matrix.mul_assoc, ← Matrix.mul_assoc (P _), h3, Matrix.zero_mul, Matrix.mul_zero]
    intro e2
    injection e2 with e3 e4
    subst e3
    refine hw ⟨rfl, ?_⟩
    have := QuotientGroup.eq.1 (eq_of_heq e4)
    simpa using this
  have byJ : ∀ {i} {A : Matrix (Fin n) (Fin n) ℂ} {A' : Mat m}, (∀ c : Σ k, x.W ⧸ H k,
      ¬ (c.1 = i ∧ c.2.out ∈ H c.1) → p i * (A * J c) = 0) → p i * (A * j i) = A' → p i * A = A' * p i :=
    fun {i A A'} hz h0 => ext fun c => by
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      by_cases hc : c.1 = i ∧ c.2.out ∈ H c.1
      · obtain ⟨k, q⟩ := c
        obtain ⟨rfl, hq⟩ := hc
        obtain ⟨w', hw⟩ := (hmem k _).1 hq
        rw [Jd]
        dsimp only at *
        rw [(hr k).2 w' _ hw, ← Matrix.mul_assoc A, ← Matrix.mul_assoc (p k) (A * j k), h0, ← Matrix.mul_assoc (p k) (j k),
          pj, Matrix.one_mul]
      · rw [hz c hc, Jd, pz i c.1 c.2.out hc, Matrix.mul_zero]
  have pN : ∀ i, p i * U.N = (V i).N * p i := fun i => by
    refine byJ (fun c hc => ?_) (by rw [(hr i).1, ← Matrix.mul_assoc, pj, Matrix.one_mul])
    rw [Jd]
    have hq : (x.q : ℂ) ≠ 0 := LocalFieldBasicFacts.q_ne x
    have h0 : nrm 1 c.2.out ≠ 0 := ArtinGaloisProofs.e_e22.q_pow x _
    have e1 := congrArg (fun Z => p i * (Z * j c.1)) (U.rel c.2.out)
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, (hr c.1).1] at e1
    rw [← Matrix.mul_assoc (U.ρ c.2.out) (j c.1), ← Matrix.mul_assoc (p i), pz i c.1 _ hc, Matrix.zero_mul] at e1
    exact (smul_eq_zero.1 e1.symm).resolve_left h0
  have pρ : ∀ i w' w, (e i).Im w' w → p i * U.ρ w = (V i).ρ w' * p i := fun i w' w hw => by
    refine byJ (fun c hc => ?_) (by rw [(hr i).2 w' w hw, ← Matrix.mul_assoc, pj, Matrix.one_mul])
    rw [Jd]
    rw [← Matrix.mul_assoc (U.ρ w), ← map_mul]
    refine pz _ _ _ fun hh => hc ⟨hh.1, ?_⟩
    obtain ⟨k, q⟩ := c
    obtain ⟨rfl, hh⟩ := hh
    exact (Subgroup.mul_mem_cancel_left _ ((hmem k w).2 ⟨w', hw⟩)).1 hh
  have bρ : ∀ w, B.val * U'.ρ w = (U.ρ w⁻¹)ᵀ * B.val := fun w => by
    conv_rhs => rw [← hBρ w]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, (mat_inv U w).2, Matrix.transpose_one, Matrix.one_mul]
  refine ⟨hn, fun i => (B⁻¹).val * ((p i)ᵀ * (b i).val), ?_, fun i => ⟨?_, fun w' w hw => ?_⟩⟩
  · have one : ∑ c : (Σ i, x.W ⧸ H i), J c * (p c.1 * U.ρ (c.2.out)⁻¹) = 1 := by
      refine ext fun d => ?_
      rw [Matrix.sum_mul, Finset.sum_eq_single d (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ d) h), Matrix.one_mul]
      · rw [Jd]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U.ρ d.2.out⁻¹) (U.ρ d.2.out), (mat_inv U _).1, Matrix.one_mul,
          pj, Matrix.mul_one]
      · rw [Matrix.mul_assoc, Matrix.mul_assoc (p c.1), Jd d,
          ← Matrix.mul_assoc (U.ρ _) (U.ρ _), ← map_mul, pz, Matrix.mul_zero]
        rintro ⟨e1, e2⟩
        obtain ⟨k, q⟩ := c
        obtain ⟨k', q'⟩ := d
        obtain rfl : k' = k := e1
        refine hc ?_
        rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq.2 e2]
    refine eq_top_iff.2 fun v _ => ?_
    rw [show v = (B⁻¹).val *ᵥ ((1 : Mat n)ᵀ *ᵥ (B.val *ᵥ v)) by
      rw [Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_mulVec, (gl_mul B).1, Matrix.one_mulVec],
      ← one, Matrix.transpose_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    refine Submodule.mem_iSup_of_mem c.1 (Submodule.mem_iSup_of_mem c.2.out
      ⟨(b c.1)⁻¹.val *ᵥ ((J c)ᵀ *ᵥ (B.val *ᵥ v)), ?_⟩)
    rw [Matrix.mulVecLin_apply]
    simp only [Matrix.mulVec_mulVec]
    congr 1
    have e1 : U'.ρ c.2.out = (B⁻¹).val * ((U.ρ c.2.out⁻¹)ᵀ * B.val) := by
      rw [← bρ, ← Matrix.mul_assoc, (gl_mul B).1, Matrix.one_mul]
    rw [e1, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.val, (gl_mul B).2, Matrix.one_mul, ← Matrix.mul_assoc (b c.1).val, (gl_mul (b c.1)).2,
      Matrix.one_mul]
  · have e1 : B.val * U'.N = -(U.Nᵀ * B.val) := by rw [hBN, neg_neg]
    have e2 : (b i).val * (V' i).N = -((V i).Nᵀ * (b i).val) := by rw [hbN, neg_neg]
    have e3 : U'.N * (B⁻¹).val = -((B⁻¹).val * U.Nᵀ) := by
      calc U'.N * (B⁻¹).val = (B⁻¹).val * (B.val * U'.N) * (B⁻¹).val := by rw [← Matrix.mul_assoc, (gl_mul B).1, Matrix.one_mul]
        _ = _ := by rw [e1, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, (gl_mul B).2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, e3, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, e2,
      ← Matrix.mul_assoc U.Nᵀ, ← Matrix.transpose_mul, pN, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_neg]
  · have e1 : U'.ρ w * (B⁻¹).val = (B⁻¹).val * (U.ρ w⁻¹)ᵀ := by
      calc U'.ρ w * (B⁻¹).val = (B⁻¹).val * (B.val * U'.ρ w) * (B⁻¹).val := by rw [← Matrix.mul_assoc, (gl_mul B).1, Matrix.one_mul]
        _ = _ := by rw [bρ, Matrix.mul_assoc, Matrix.mul_assoc, (gl_mul B).2, Matrix.mul_one]
    have e2 : (b i).val * (V' i).ρ w' = ((V i).ρ w'⁻¹)ᵀ * (b i).val := by
      conv_rhs => rw [← hbρ i w']
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, (mat_inv (V i) w').2, Matrix.transpose_one, Matrix.one_mul]
    rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, e2, ← Matrix.mul_assoc (U.ρ w⁻¹)ᵀ,
      ← Matrix.transpose_mul, pρ i _ _ (hinv i w' w hw), Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

end ArtinGaloisProofs.FunctionalEquationOperations
end
