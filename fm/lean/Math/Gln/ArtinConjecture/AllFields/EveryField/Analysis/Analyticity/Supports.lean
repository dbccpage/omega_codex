import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Analyticity.LocalDominance
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.CofactorAnalyticity
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open CritCl (IsUniformLimitOn norm_embedding₂ const_mem multiplierSubring NormalClosureCoefficientField)
set_option linter.unusedSectionVars false
variable {p N : ℕ} [P : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s o : Bool} {𝒱 : Weight N}
  {m : Emb p K → ℤ} {a : SquareMatrix₁₂ N K} {S S' : Finset (Emb p K)} {φ : AffinoidPoint K N → ℂ_[p]} {𝔰 : Emb p K} {x : GL (Fin N) K}

theorem adj_eq {R : Type} [CommRing R] {X Y : SquareMatrix₁₂ N R} (h : X * Y = 1) : X.adjugate = X.det • Y := by
  rw [← mul_one X.adjugate, ← h, ← mul_assoc, Matrix.adjugate_mul, smul_one_mul]

theorem isRig_id (big : ∀ σ ∈ cmType K s, (N + ∑ i, 𝒱.hw i : ℕ) ≤ m σ) : IsRig s 𝒱 m fun X => X := ⟨1, by rwa [one_mul], fun R _ B => ⟨B.adjugate, fun f X h => by
  rw [show B.adjugate.map f = (B.map f).adjugate from f.map_adjugate B, adj_eq (mul_eq_one_comm.1 h), smul_smul, pow_one, ← Matrix.det_mul, h]; simp⟩⟩
theorem isRig_cof (big : ∀ σ ∈ cmType K s, (N + ∑ i, 𝒱.hw i : ℕ) ≤ m σ) : IsRig s 𝒱 m cof := ⟨1, by rwa [one_mul], fun R _ B => ⟨B.transpose, fun f X h => by
  rw [cof, ← Matrix.adjugate_transpose, adj_eq h, pow_one]; rfl⟩⟩
theorem isRig_inv (big : ∀ σ ∈ cmType K s, (N + ∑ i, 𝒱.hw i : ℕ) ≤ m σ) : IsRig s 𝒱 m fun X => X⁻¹.transpose :=
  ⟨0, fun σ h => le_trans (Nat.cast_le.2 (by simp)) (big σ h), fun R _ B => ⟨B.transpose, fun f X h => by simp [Matrix.inv_eq_right_inv h, Matrix.transpose_map]⟩⟩

variable (K N o) in
def IntegralNearTriangularSet : Set (SquareMatrix₁₂ N K) := {x | (∀ i j, ‖x i j‖ ≤ 1) ∧ (∀ i j, j < i → ‖cond o (x i j) (x j i)‖ < 1) ∧ ∀ i, i.1 ≠ cond o (N - 1) 0 → ‖x i i‖ = 1}
variable (K N o) in
def OrientedIwahoriSet : Set (SquareMatrix₁₂ N K) := {x | ((∀ i j, ‖x i j‖ ≤ 1) ∧ ‖x.det‖ = 1) ∧ ∀ i j, j < i → ‖cond o (x i j) (x j i)‖ < 1}

theorem isClopen_pl_and_orientedIwahoriSet : IsClopen (IntegralNearTriangularSet N K o) ∧ IsClopen (OrientedIwahoriSet N K o) := by
  have a : IsClopen {x : SquareMatrix₁₂ N K | ∀ i j, ‖x i j‖ ≤ 1} := by simpa only [ball, Matrix.zero_apply, sub_zero] using clopen_ball (0 : SquareMatrix₁₂ N K) one_pos
  have b (i j) : IsClopen {x : SquareMatrix₁₂ N K | ‖x i j‖ < 1} := by
    simpa only [Set.preimage, mem_ball_zero_iff, id] using (IsUltrametricDist.isClopen_ball (0 : K) 1).preimage (continuous_id.matrix_elem i j)
  have b : IsClopen {x : SquareMatrix₁₂ N K | ∀ i j, j < i → ‖cond o (x i j) (x j i)‖ < 1} := clopen_all fun i => clopen_all fun j => clopen_all fun _ => by cases o; exacts [b j i, b i j]
  have c {f : SquareMatrix₁₂ N K → K} (h : Continuous f) : IsClopen {x | ‖f x‖ = 1} := by
    simpa only [Set.preimage, mem_sphere_zero_iff_norm] using (IsUltrametricDist.isClopen_sphere (0 : K) one_ne_zero).preimage h
  exact ⟨a.inter (b.inter (clopen_all fun i => clopen_all fun _ => c (continuous_id.matrix_elem i i))), (a.inter (c continuous_id.matrix_det)).inter b⟩

theorem ori_mem_iw_iff : idOrInverseTranspose o x ∈ iwahoriSubgroup₈ K N ↔ x.val ∈ OrientedIwahoriSet N K o := by
  cases o
  · rw [← inv_mem_iff, mem_iwahori_iff₆]
    exact and_congr (and_congr forall_comm (by rw [← Matrix.det_transpose x.val]; rfl)) .rfl
  · exact mem_iwahori_iff₆

theorem exists_mem_iwahori_val_eq (l : EntriesNormLe₁₄ 1 a) (t : ∀ i j, j < i → ‖a i j‖ < 1) (d : ∀ i, ‖a i i‖ = 1) : ∃ x ∈ iwahoriSubgroup₈ K N, x.val = a :=
  have e := norm_near (Loc.IwahoriGroup₂.det_near (A := a) ⟨l, t⟩) (by simp only [norm_prod, d, Finset.prod_const_one])
  ⟨.mkOfDetNeZero a (ne_of_norm e), mem_iwahori_iff₆.2 ⟨⟨l, e⟩, t⟩, rfl⟩

theorem exists_mem_iw_val_eq_lft (h : a ∈ IntegralNearTriangularSet N K false) : ∃ x ∈ iwahoriSubgroup₈ K N, x.val = lft a := exists_mem_iwahori_val_eq (EntriesNormLe₁₄.upd (EntriesNormLe₁₄.tr h.1) 0 0)
  (fun i j l => by rw [lft, Matrix.updateRow_ne ((Fin.zero_le j).trans_lt l).ne']; exact h.2.1 i j l) fun i => by
    rw [lft, Matrix.updateRow_apply]; split_ifs with k
    · simp [k]
    · exact h.2.2 i (by simpa)

theorem good_cof (h : a ∈ IntegralNearTriangularSet N K false) : Good (cof a) := by
  obtain ⟨x, m, e⟩ := exists_mem_iw_val_eq_lft h
  have o : ‖cof a 0 0‖ = 1 := by rw [← det_leftFactor_eq_cofactor, ← e]; exact (mem_iwahori_iff₆.1 m).1.2
  refine ⟨(EntriesNormLe₁₄.tr h.1).adj, o, fun i n => ?_⟩
  rw [cof_eq (ne_of_norm o).isUnit, ← e, ← Matrix.coe_units_inv, Matrix.mul_apply, Fintype.sum_eq_single 0 fun j k => by simp [diagOneScalar, rgt, k]]
  exact Loc.IwahoriGroup₂.mul_lt' ((good_of_mem_iwahori (inv_mem m)).lt i n) (by simpa [diagOneScalar, rgt] using o.le)

theorem exists_mem_iw_val_eq_rgt (h : a ∈ IntegralNearTriangularSet N K false) : ∃ x ∈ iwahoriSubgroup₈ K N, x.val = rgt a := exists_mem_iwahori_val_eq (EntriesNormLe₁₄.rgt h.1)
  (fun i j l => by simp [rgt, ((Fin.zero_le j).trans_lt l).ne', l.ne']) fun i => by
    rw [rgt, Matrix.updateRow_apply]; split_ifs with k
    · rw [k]; exact (good_cof h).eq
    · simp

theorem val_cof (x : GL (Fin N) K) : (dg N 0 x.det * idOrInverseTranspose false x).val = cof x.val := by
  rw [cof, ← Matrix.adjugate_transpose, adj_eq x.mul_inv]
  exact Matrix.ext fun i j => (Matrix.diagonal_mul _ _ i j).trans (congrArg (Units.val · * _) (if_neg i.1.not_lt_zero))

theorem cl_comp {D} (h : IsUniformLimitOn s 𝒱 S (·.w = 0) φ) (π : AffinoidPoint K N → AffinoidPoint K N) (μ : AffinoidPoint K N → ℂ_[p]) (z : ∀ ω, D ω → (π ω).w = 0) (l : ∀ ω, ‖μ ω‖ ≤ 1)
    (G : ∀ u m, (∀ σ ∉ S, m σ = 0) → IsUniformLimitOn s 𝒱 S' D fun ω => μ ω * gen s 𝒱 u m 0 (π ω).y) : IsUniformLimitOn s 𝒱 S' D fun ω => μ ω * φ (π ω) := CritCl.IsUniformLimitOn.lim fun ε e => by
  obtain ⟨g, m, k⟩ := h ε e
  refine ⟨_, CritCl.ind (P := fun g => IsUniformLimitOn s 𝒱 S' D fun ω => μ ω * g (π ω)) m
    (fun k u m h => (const_mem (inv_mem (pow_mem (natCast_mem (NormalClosureCoefficientField K) p) k)) _ (G u m h)).congr fun ω d => by simp only [z ω d]; ring) (CritCl.IsUniformLimitOn.zero.congr (by simp))
    (fun _ _ a b => (a.add b).congr (by simp [mul_add])) fun Q _ a => (const_mem (CritCl.algebraMap_normalClosureIntegers_mem (Q.coeff 0)) _ a).congr fun ω d => ?_,
    fun ω d => by simpa only [mul_sub] using WeightCharacter.mul_le (l ω) (k _ (z ω d))⟩
  simp only [z ω d, Polynomial.coeff_zero_eq_aeval_zero']; ring

variable [HasQuad K] (hp : 2 < p)
include hp

theorem extend (hS : S ⊆ cmType K !s) (h : IsUniformLimitOn s 𝒱 S (·.w = 0) φ) {r : ℝ} (hr : r ≤ 1) (l : ∀ ω, ω.w = 0 → ‖φ ω‖ ≤ r) :
    ∃ q : Crit K s 𝒱, (∀ ω, ‖q ω‖ ≤ r) ∧ ∀ ω : AffinoidPoint K N, ω.w = 0 → q ω = φ ω := by
  let π (ω : AffinoidPoint K N) : AffinoidPoint K N := ⟨0, ω.y, by simp, ω.mem⟩
  have o (ω : AffinoidPoint K N) := CritCl.norm_weightPow_le_one hp ω.le (ω.isPw_prod_entry_zero_zero !s)
  have b (ω) := WeightCharacter.mul_le (o ω) (l (π ω) rfl)
  have c := cl_comp (S' := cmType K !s) (D := fun _ => True) h π _ (fun _ _ => rfl) o fun u m z =>
    (CritCl.cl_gen u fun σ n => z σ fun k => n (hS k)).congr (by simp [gen, CritCl.pw0, π])
  obtain ⟨q, e⟩ := (Crit.exists_iff (s := s) (𝒱 := 𝒱)).2 ⟨fun ω => (b ω).trans hr, fun ε e => (c ε e).imp fun _ h => ⟨h.1, fun ω => h.2 ω trivial⟩⟩
  exact ⟨q, e ▸ b, fun ω z => by simp [e, z, CritCl.pw0, show π ω = ω from AffinoidPoint.ext z.symm rfl]⟩

theorem mem_of_small {f : Crit K s 𝒱} {e : ℕ} (l : ∀ ω : AffinoidPoint K N, ω.w = 0 → ‖f ω‖ ≤ (p : ℝ)⁻¹ ^ e) : ∃ g, f - p ^ e • g ∈ Crit.fil s 𝒱 S := by
  obtain ⟨q, b, h⟩ := extend hp le_rfl (Crit.mem_fil.1 (Crit.fil_top.ge (Submodule.mem_top (x := f)))) (pow_le_one₀ ppos.le CritCl.p1.le) l
  obtain ⟨g, k⟩ := Crit.pow_dvd_iff.2 b
  exact ⟨g, k ▸ Crit.mem_fil.2 (CritCl.IsUniformLimitOn.zero.congr fun ω z => by simp [h ω z] : IsUniformLimitOn s 𝒱 S (·.w = 0) ⇑(f - q))⟩

variable (hS : S ⊆ cmType K !s) {f : Crit K s 𝒱} (hf : f ∈ Crit.fil s 𝒱 (insert 𝔰 S))
include hS hf

theorem exists_levi {z : K} (hz : ‖z‖ ≤ del K) : ∃ q ∈ Crit.fil s 𝒱 S, ∀ ω : AffinoidPoint K N, ω.w = 0 → ∃ ω' : AffinoidPoint K N, ω'.w = 0 ∧ q ω = f ω' ∧
    ω'.y = fun σ => if σ = 𝔰 then lv 0 (ω.y 𝔰) else mats (diagOneScalar z) σ * ω.y σ := by
  let Y (ω : AffinoidPoint K N) : Mats K N := fun σ => if σ = 𝔰 then lv 0 (ω.y 𝔰) else mats (diagOneScalar z) σ * ω.y σ
  have G : Good (diagOneScalar z : SquareMatrix₁₂ N K) := ⟨fun i j => by rw [diagOneScalar, Matrix.diagonal_apply]; split_ifs; exacts [by simp, hz.trans del_lt.le, by simp], by simp [diagOneScalar], fun i h => by simp [diagOneScalar, h]⟩
  have I (ω) : ∃ r, InAffinoid r (Y ω) := (exists_inAffinoid ω).imp fun r h => by
    simpa only [one_mul] using (h.mul G).levi (𝔰 := 𝔰) (B := 1) (Y := ω.y 𝔰) (z := embIn ℂ_[p] 𝔰 z) (by rw [one_mul, mats, map_diagonalScalingMatrix])
      (fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp) (h.le 𝔰) (h.norm 𝔰) ((norm_embedding₂ _ _).trans_le hz)
  have c := cl_comp (S' := S) (D := (·.w = 0)) (Crit.mem_fil.1 hf) (fun ω => put ω (Y ω)) (fun _ => 1) (fun ω h => (update_w ω).trans h) (by simp) fun u m hm => by
    have h1 (σ) : ∃ A : 𝒱.d → ℂ_[p], (∀ v, A v ∈ NormalClosureCoefficientField K) ∧ ∀ ω, (𝒱.ρ (Y ω σ)).mulVec (𝒱.vec ·) (u σ) = A ⬝ᵥ (𝒱.ρ (ω.y σ)).mulVec (𝒱.vec ·) := by
      by_cases k : σ = 𝔰 <;> simp only [Y, k, if_true, if_false]
      · obtain ⟨A, h⟩ := exists_proj ℂ_[p] 𝒱 (u 𝔰)
        exact ⟨_, fun v => intCast_mem _ (A v), fun ω => h _ (CritCl.y_spec ω 𝔰).1.isUnit⟩
      · exact ⟨𝒱.ρ (mats (diagOneScalar z) σ) (u σ), CritCl.ρ_mem (NormalClosureCoefficientField K).toSubring (fun _ _ => CritCl.emb_mem _ _) _, fun ω => by rw [map_mul, ← Matrix.mulVec_mulVec]; rfl⟩
    have h2 (σ i) : (fun ω => Y ω σ i 0 / Y ω σ 0 0) ^ m σ i ∈ multiplierSubring s 𝒱 S (·.w = 0) := by
      by_cases k : σ = 𝔰
      · refine pow_mem (CritCl.multiplierSubring_congr (const_mem (CritCl.emb_mem σ (if i = 0 then 1 else 0))) fun ω _ => ?_) _
        split_ifs with j <;> simp [Y, k, j, lv, (CritCl.y_spec ω 𝔰).1]
      by_cases h : σ ∈ S
      · refine pow_mem (CritCl.multiplierSubring_congr (mul_mem (const_mem (CritCl.emb_mem σ (if i = 0 then 1 else z))) (CritCl.cc_mem h i)) fun ω _ => ?_) _
        simp [Y, k, mats, diagOneScalar, CritCl.cc, mul_div_assoc]
      · simp [hm σ (by simp [k, h])]
    choose A mA hA using h1
    refine ((multiplierSubring s 𝒱 S (·.w = 0)).prod_mem (t := .univ) (fun σ _ => Subring.prod_mem _ (t := .univ) fun i _ => h2 σ i) _ (CritCl.cl_row A mA)).congr fun ω (w : ω.w = 0) => ?_
    simp only [update_y ω (I ω), gen, w, CritCl.pw0, one_mul, hA, Finset.prod_apply, Pi.pow_apply, Finset.prod_mul_distrib]
    exact mul_comm _ _
  simp only [one_mul] at c
  obtain ⟨q, -, e⟩ := extend hp hS c le_rfl fun _ _ => crit_le _ _
  exact ⟨q, Crit.mem_fil.2 (c.congr fun ω h => (e ω h).symm), fun ω h => ⟨_, (update_w ω).trans h, e ω h, update_y ω (I ω)⟩⟩

theorem exists_bd (h : a ∈ IntegralNearTriangularSet N K false) (hz : ‖a.det‖ ≤ del K) : ∃ q ∈ Crit.fil s 𝒱 S, ∀ ω : AffinoidPoint K N, ω.w = 0 →
    q ω = (mats a 𝔰).det ^ tl 𝒱 * f (put ω fun σ => if σ = 𝔰 then bd (mats a σ) (ω.y σ) else cof (mats a σ) * ω.y σ) := by
  obtain ⟨l, ml, el⟩ := exists_mem_iw_val_eq_lft h
  obtain ⟨r, mr, er⟩ := exists_mem_iw_val_eq_rgt h
  have ml : l⁻¹ ∈ mon K N := iwahori_le_monoid ((iwahoriSubgroup₈ K N).inv_mem ml)
  have mr : r ∈ mon K N := iwahori_le_monoid mr
  obtain ⟨q, m, e⟩ := exists_levi hp hS (Crit.act_mem_fil hp ml hf) hz
  refine ⟨_, Submodule.smul_mem _ (.C (integralEmbedding 𝔰 a.det ^ tl 𝒱)) (Crit.act_mem_fil hp mr m), fun ω z => ?_⟩
  obtain ⟨ω', z', e, y⟩ := e (ω.mul r) (by simpa)
  rw [Crit.smul_apply, Polynomial.aeval_C, map_pow, CritCl.algebraMap_integralEmbedding _ (hz.trans del_lt.le), det_mats, Crit.act_apply hp mr, e, Crit.act_apply hp ml]
  suffices k : (fun σ => if σ = 𝔰 then bd (mats a σ) (ω.y σ) else cof (mats a σ) * ω.y σ) = (ω'.mul l⁻¹).y by
    rw [k, show put ω (ω'.mul l⁻¹).y = ω'.mul l⁻¹ from AffinoidPoint.ext (by simp [update_w, z, z']) (update_y _ (exists_inAffinoid _))]
  rw [AffinoidPoint.mul_y _ ml, y, AffinoidPoint.mul_y _ mr, Matrix.coe_units_inv, el, er]
  funext σ
  simp only [Pi.mul_apply]
  split_ifs with k
  · simp only [k, mats, bd, map_matrix_inv_of_isUnit_det _ (el ▸ Matrix.isUnits_det_units l : IsUnit (lft a).det), map_lft_eq_lft_map, map_rightFactor]
  · rw [← mats_cof, cof_eq (ne_of_norm (good_cof h).eq).isUnit]
    simp only [mats, Matrix.map_mul, mul_assoc]

end ArtinAllFields.EF.An.CofactorAnalyticity
