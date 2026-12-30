import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionBasis.Denominators
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels

theorem weightedOrthonormalBasis_of_noDefect (hND : PadicSections.G.LocalCurveModels.NoDefect₂) : PadicSections.G.LocalCurveModels.X.WeightedOrthonormalBasis := by
  intro l _ Ω κ F _ _ _ _ b M c Λ hc hΛ
  have hch := residueDatum_charP b
  have hFb : ∀ i, FiniteDimensional κ⟮M.red i M.t⟯ (M.Fb i) := fun i =>
    (PadicSections.G.HR.of_transc (M.rd i).1 (transcendental_reduction_coordinate₂ M i)).2
  set d : Fin M.n → ℕ := fun i => Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) with hd
  let β : ∀ i, Module.Basis (Fin (d i)) κ⟮M.red i M.t⟯ (M.Fb i) := fun i => Module.finBasis _ _
  have hf : ∀ p : (Σ i, Fin (d i)), ∃ f : F, (∀ j, algebraMap Ω F (c j) * f ∈ M.V j) ∧
      M.red p.1 (algebraMap Ω F (c p.1) * f) = β p.1 p.2 ∧
      ∀ j, j ≠ p.1 → M.red j (algebraMap Ω F (c j) * f) = 0 := fun p =>
    (exists_weighted_lift_of_residue M hch c hc (fun i => if h : i = p.1 then h ▸ β p.1 p.2 else 0) p.1).imp
      fun f hf => ⟨hf.1, by simpa using hf.2.1, hf.2.2⟩
  choose f hfV hf1 hf2 using hf
  have hli := linearIndependent_weighted_lifts M c d (fun i => β i) (fun i => (β i).linearIndependent) f hfV hf1 hf2
  have hcard : Fintype.card (Σ i, Fin (d i)) = Module.finrank Ω⟮M.t⟯ F := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hND l Ω κ F b M
  have hFin : FiniteDimensional Ω⟮M.t⟯ F := (PadicSections.G.HR.of_transc M.ff.1 M.ff.2.1).2
  have : Nonempty (Σ i, Fin (d i)) := by
    rw [← Fintype.card_pos_iff, hcard]; exact Module.finrank_pos
  set Bf := basisOfLinearIndependentOfCardEqFinrank hli hcard with hBf
  have hBfc : ∀ p, Bf p = f p := fun p => by rw [hBf, coe_basisOfLinearIndependentOfCardEqFinrank]
  haveI := hΛ
  set m := Module.finrank Ω Λ with hm
  set bl := Module.finBasis Ω Λ with hbl
  obtain ⟨Q, hQ, hA⟩ := LtL_den M
    (fun rp : Fin m × (Σ i, Fin (d i)) => ((Bf.repr (bl rp.1 : F)) rp.2 : F)) (fun _ => SetLike.coe_mem _)
  choose A hA using hA
  have hQt : aeval M.t (Q.map b.O.subtype) ≠ 0 := fun h => M.ff.2.1 ⟨_, fun h0 =>
    hQ (by rw [(Polynomial.map_eq_zero_iff b.O.subtype_injective).1 h0, Polynomial.map_zero]), h⟩
  set D := Finset.univ.sup (fun rp => (A rp).natDegree) + 1 with hD
  set Φ := (Matrix.of fun (q : (Σ i, Fin (d i)) × Fin D) (r : Fin m) =>
    (A (r, q.1)).coeff q.2).mulVecLin with hΦ
  set P : (Fin m → Ω) → (Σ i, Fin (d i)) → Polynomial Ω := fun a p => ∑ r, a r • A (r, p) with hP
  have F1 : ∀ a q, Φ a q = (P a q.1).coeff q.2 := by
    intro a q
    simp [hΦ, hP, Matrix.mulVec, dotProduct, Polynomial.finsetSum_coeff, mul_comm]
  have F2 : ∀ a p n, D ≤ n → (P a p).coeff n = 0 := by
    intro a p n hn
    simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_smul]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt, smul_zero]
    have := Finset.le_sup (f := fun rp => (A rp).natDegree) (Finset.mem_univ (r, p))
    omega
  set lam : (Fin m → Ω) → F := fun a => ∑ r, a r • (bl r : F) with hlam
  have F3 : ∀ a, aeval M.t (Q.map b.O.subtype) * lam a = ∑ p, aeval M.t (P a p) * f p := by
    intro a
    have hr : ∀ r, (bl r : F) = ∑ p, ((Bf.repr (bl r : F)) p : F) * f p := by
      intro r
      refine (Bf.sum_repr (bl r : F)).symm.trans ?_
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [hBfc]; rfl
    calc _ = ∑ r, ∑ p, algebraMap Ω F (a r) *
          (((Bf.repr (bl r : F)) p : F) * aeval M.t (Q.map b.O.subtype)) * f p := by
          simp only [hlam, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw (occs := .pos [1]) [hr r]
          rw [Algebra.smul_def, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          ring
      _ = ∑ r, ∑ p, algebraMap Ω F (a r) * aeval M.t (A (r, p)) * f p := by
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun p _ => ?_))
          rw [show ((Bf.repr (bl r : F)) p : F) * aeval M.t (Q.map b.O.subtype) = aeval M.t (A (r, p))
            from hA (r, p)]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          simp only [hP, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [map_smul, Algebra.smul_def]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hP0 : ∀ p, P a p = 0 := fun p => Polynomial.ext (fun n => by
      by_cases hn : n < D
      · have := congrFun ha (p, ⟨n, hn⟩); rw [F1] at this; simpa using this
      · rw [F2 a p n (not_lt.1 hn)]; simp)
    have hl0 : lam a = 0 := by
      have h := F3 a
      simp only [hP0, map_zero, zero_mul, Finset.sum_const_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hQt
    have h1 : (∑ r, a r • bl r : Λ) = 0 := Subtype.ext (by simpa [hlam] using hl0)
    funext r
    exact Fintype.linearIndependent_iff.1 bl.linearIndependent a h1 r
  have hrank : Module.finrank Ω (LinearMap.range Φ) = m := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  obtain ⟨u, huW, huI⟩ := exists_integral_basis_reduction_linearIndependent b m (LinearMap.range Φ) hrank
  choose a ha using fun s => LinearMap.mem_range.1 (huW s).1
  have hcoef : ∀ s p (n : Fin D), (P (a s) p).coeff n = u s (p, n) := by
    intro s p n; have := F1 (a s) (p, n); rw [ha] at this; exact this.symm
  have hlift : ∀ s p, ∃ U : Polynomial b.O, U.map b.O.subtype = P (a s) p := by
    intro s p
    have : P (a s) p ∈ Polynomial.lifts b.O.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro n
      by_cases hn : n < D
      · exact ⟨⟨_, (huW s).2 (p, ⟨n, hn⟩)⟩, (hcoef s p ⟨n, hn⟩).symm⟩
      · rw [F2 _ p n (not_lt.1 hn)]; exact ⟨0, rfl⟩
    exact (Polynomial.mem_lifts _).1 this
  choose U hU using hlift
  have hrx : ∀ s i, algebraMap Ω F (c i) * lam (a s) ∈ M.V i ∧
      M.red i (algebraMap Ω F (c i) * lam (a s)) * aeval (M.red i M.t) (Q.map b.r) =
        ∑ p, aeval (M.red i M.t) ((U s p).map b.r) * M.red i (algebraMap Ω F (c i) * f p) :=
    fun s i => red_combination_of_unit_denominator M i (fun p => algebraMap Ω F (c i) * f p) (fun p => hfV p i) (U s) Q hQ _
      (by rw [mul_left_comm, F3, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [hU]; ring)
  have hcol : ∀ s (i : Fin M.n), ∑ p, aeval (M.red i M.t) ((U s p).map b.r) *
      M.red i (algebraMap Ω F (c i) * f p) =
        ∑ k, aeval (M.red i M.t) ((U s ⟨i, k⟩).map b.r) * β i k := by
    intro s i
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hf1 ⟨i, k⟩]
    · intro j _ hj
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [hf2 ⟨j, k⟩ i (Ne.symm hj), mul_zero]
    · simp
  refine ⟨fun s => lam (a s), fun s => ⟨?_, fun i => ?_⟩, ?_⟩
  · exact Λ.sum_mem (fun r _ => Λ.smul_mem _ (bl r).2)
  · rw [Algebra.smul_def]; exact (hrx s i).1
  rw [Fintype.linearIndependent_iff]
  intro a' h0
  have key : ∀ q : (Σ i, Fin (d i)) × Fin D, ∑ s, a' s * ConstantReduction₂ b (u s q) = 0 := by
    rintro ⟨⟨i, k⟩, n⟩
    have hi' : ∑ s, algebraMap κ (M.Fb i) (a' s) * M.red i (algebraMap Ω F (c i) * lam (a s)) = 0 := by
      simpa [Finset.sum_apply, Algebra.smul_def] using congrFun h0 i
    have h4 : ∑ s, algebraMap κ (M.Fb i) (a' s) *
        ∑ k', aeval (M.red i M.t) ((U s ⟨i, k'⟩).map b.r) * β i k' = 0 := by
      calc _ = ∑ s, algebraMap κ (M.Fb i) (a' s) * (M.red i (algebraMap Ω F (c i) * lam (a s)) *
            aeval (M.red i M.t) (Q.map b.r)) := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [(hrx s i).2, hcol s i]
        _ = (∑ s, algebraMap κ (M.Fb i) (a' s) * M.red i (algebraMap Ω F (c i) * lam (a s))) *
            aeval (M.red i M.t) (Q.map b.r) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun s _ => ?_); ring
        _ = 0 := by rw [hi', zero_mul]
    set R : (k' : Fin (d i)) → Polynomial κ := fun k' => ∑ s, a' s • (U s ⟨i, k'⟩).map b.r with hR
    have hZ : ∀ k', aeval (M.red i M.t) (R k') ∈ κ⟮M.red i M.t⟯ := fun k' =>
      IntermediateField.algebra_adjoin_le_adjoin κ {M.red i M.t}
        (Polynomial.aeval_mem_adjoin_singleton κ (M.red i M.t))
    have h5 : ∑ k', (⟨aeval (M.red i M.t) (R k'), hZ k'⟩ : κ⟮M.red i M.t⟯) • β i k' = 0 := by
      rw [← h4]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k' _ => ?_)
      rw [IntermediateField.smul_def, smul_eq_mul]
      simp only [hR, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [map_smul, Algebra.smul_def]; ring
    have h6 := Fintype.linearIndependent_iff.1 (β i).linearIndependent _ h5 k
    have h7 : aeval (M.red i M.t) (R k) = 0 := congrArg Subtype.val h6
    have h8 : R k = 0 := by
      by_contra hne; exact transcendental_reduction_coordinate₂ M i ⟨_, hne, h7⟩
    have h9 := congrArg (fun P => Polynomial.coeff P n) h8
    simp only [hR, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_map,
      smul_eq_mul, Polynomial.coeff_zero] at h9
    rw [← h9]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    congr 1
    have hc2 : (((U s ⟨i, k⟩).coeff n : b.O) : Ω) = u s (⟨i, k⟩, n) := by
      have := congrArg (fun P => Polynomial.coeff P n) (hU s ⟨i, k⟩)
      simp only [Polynomial.coeff_map] at this
      rw [← hcoef s ⟨i, k⟩ n]; exact this
    rw [← hc2, constantReduction₂_mem b ((U s ⟨i, k⟩).coeff n).2]
  have := Fintype.linearIndependent_iff.1 huI a' (funext fun q => by
    simpa [Finset.sum_apply, smul_eq_mul] using key q)
  exact this

end PadicSections.G.LocalCurveModels.X
