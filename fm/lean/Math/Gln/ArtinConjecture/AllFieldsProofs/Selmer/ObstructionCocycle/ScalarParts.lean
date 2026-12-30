import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.DefectObstruction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CorrectedLiftSolution
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

section trace_det
variable {R D : Type} [CommRing R] [CommRing D] {φ : R →+* D} {K : Ideal R} {t : R → D}

theorem prod_add_sub_mem {ι : Type} [DecidableEq ι] (s : Finset ι) (a b : ι → R) (hb : ∀ i, b i ∈ K) :
    ∏ i ∈ s, (a i + b i) - (∏ i ∈ s, a i + ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) ∈ K * K := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i s hi ih
    have he : ∑ k ∈ s, b k * ∏ j ∈ (insert i s).erase k, a j = a i * ∑ k ∈ s, b k * ∏ j ∈ s.erase k, a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      rw [Finset.erase_insert_of_ne hik, Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi, he]
    have h2 : b i * ∑ k ∈ s, b k * ∏ j ∈ s.erase k, a j ∈ K * K :=
      Ideal.mul_mem_mul (hb i) (K.sum_mem fun k _ => K.mul_mem_right _ (hb k))
    have := (K * K).add_mem ((K * K).mul_mem_left (a i + b i) ih) h2
    convert this using 1
    ring

theorem det_add_sub_mem {n : ℕ} (Y : Mat n R) {M : Mat n R} (hM : ∀ i k, M i k ∈ K) :
    (Y + M).det - Y.det - (M * Y.adjugate).trace ∈ K * K := by
  classical
  have htr : (M * Y.adjugate).trace = ∑ i, (Y.updateCol i fun k => M k i).det := by
    rw [Matrix.trace_mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [htr]
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (K * K).sum_mem fun σ _ => ?_
  rw [← Finset.mul_sum, ← mul_sub, ← mul_sub]
  refine (K * K).mul_mem_left _ ?_
  have h := prod_add_sub_mem Finset.univ (fun i => Y (σ i) i) (fun i => M (σ i) i) fun i => hM _ _
  have e : ∀ i, ∏ j, (Y.updateCol i fun k => M k i) (σ j) j = M (σ i) i * ∏ j ∈ Finset.univ.erase i, Y (σ j) j := fun i => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Matrix.updateCol_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)
  simp only [e, Matrix.add_apply]
  rw [← sub_sub] at h
  exact h

theorem t_sq (ht : Smo.Fn φ K t) (hK : ∀ a ∈ K, φ a = 0) {z : R} (hz : z ∈ K * K) : t z = 0 := by
  have : z ∈ K ∧ t z = 0 := by
    refine Submodule.mul_induction_on hz (fun a ha b hb => ⟨K.mul_mem_left _ hb, ?_⟩) fun a b ha hb => ⟨K.add_mem ha.1 hb.1, ?_⟩
    · rw [ht.mul a b hb, hK a ha, zero_mul]
    · rw [ht.add _ ha.1 _ hb.1, ha.2, hb.2, add_zero]
  exact this.2

theorem trace_inv_eq_zero {n : ℕ} (ht : Smo.Fn φ K t) (hK : ∀ a ∈ K, φ a = 0) (Y : Mat n R) {M : Mat n R}
    (hM : ∀ i k, M i k ∈ K) (hd : (Y + M).det = Y.det) : (M.map t * (Y.map φ)⁻¹).trace = 0 := by
  classical
  have h := det_add_sub_mem Y hM
  rw [hd, sub_self, zero_sub] at h
  have hs : t (M * Y.adjugate).trace = 0 := t_sq ht hK (by simpa using (K * K).neg_mem h)
  have ha : (Y.map φ).adjugate = Y.adjugate.map φ := (φ.map_adjugate Y).symm
  rw [Matrix.inv_def, Matrix.mul_smul, Matrix.trace_smul, ha, ← matrix_map_mul_of_left_mem ht _ hM]
  have : ((M * Y.adjugate).map t).trace = t (M * Y.adjugate).trace :=
    (t_sum ht Finset.univ _ fun i _ => mem_mul_left _ hM i i).symm
  rw [this, hs, smul_zero]

end trace_det

section
variable {E₁ : ImagQuad p} {F : Fld E₁}
theorem traces (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)]
    (𝔓 : Ideal (U c S)) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S) (hπ : Function.Surjective π)
    (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ 𝔓} (ht : Smo.Fn ((Ideal.Quotient.mk 𝔓).comp π) (RingHom.ker π) t)
    {x : F.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime F → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime F → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η)
    (χ : F.G → MvPowerSeries (Fin m) L) (hχm : ∀ g h, χ (g * h) = χ g * χ h)
    (hχw : ∀ (v : WildPrime F) (g : Dec v.1), χ ↑g = MvPowerSeries.C ((c v g).det)) (hdet : ∀ g, (x g).det = χ g) :
    (∀ g h, ((liftProductDefect x g h).map t * ((uSol c S).map (Ideal.Quotient.mk 𝔓)).x (g * h)⁻¹).trace = 0) ∧
    (∀ (v : WildPrime F) (g : Dec v.1), ((wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g).map t *
      (((uSol c S).map (Ideal.Quotient.mk 𝔓)).x ↑g * ((uSol c S).map (Ideal.Quotient.mk 𝔓)).j v)⁻¹).trace = 0) := by
  classical
  obtain ⟨hUm, -, hUf⟩ := uSol_alg L c hc S
  have hK : ∀ a ∈ RingHom.ker π, ((Ideal.Quotient.mk 𝔓).comp π) a = 0 := fun a ha => by
    rw [RingHom.comp_apply, RingHom.mem_ker.1 ha, map_zero]
  have mm : ∀ M : Mat n (MvPowerSeries (Fin m) L), M.map ((Ideal.Quotient.mk 𝔓).comp π) =
      (M.map π).map (Ideal.Quotient.mk 𝔓) := fun M => by rw [Matrix.map_map]; rfl
  refine ⟨fun g h => ?_, fun v g => ?_⟩
  · have hM : ∀ i k, liftProductDefect x g h i k ∈ RingHom.ker π := mem_of_map (by
      rw [← RingHom.mapMatrix_apply, liftProductDefect, map_sub, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, hx.x_map, hx.x_map, hx.x_map, ← hUm, sub_self])
    have := trace_inv_eq_zero ht hK (x (g * h)) hM (by
      rw [liftProductDefect, add_sub_cancel, Matrix.det_mul, hdet, hdet, hdet, hχm])
    rw [mm, hx.x_map] at this
    have hinv : ((uSol c S).x (g * h)).map (Ideal.Quotient.mk 𝔓) * ((uSol c S).x (g * h)⁻¹).map (Ideal.Quotient.mk 𝔓) = 1 := by
      rw [← Matrix.map_mul, ← hUm, mul_inv_cancel, ← hx.x_map 1, hx.one, Matrix.map_one π (map_zero π) (map_one π),
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.inv_eq_right_inv hinv] at this
    exact this
  · have hcC : ((c v g).map (MvPowerSeries.C (σ := Fin m) (R := L))).map π = (c v g).map (algebraMap L (U c S)) := by
      ext i k; simp only [Matrix.map_apply, hπC]
    have hW : wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g =
        x ↑g * jj v - jj v * ((c v g).map (MvPowerSeries.C (σ := Fin m) (R := L))) := by
      simp only [wildFrameDefect, dif_pos g.2, cmpMap]
    have hM : ∀ i k, wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g i k ∈ RingHom.ker π :=
      mem_of_map (by
        rw [hW, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
          RingHom.mapMatrix_apply, hx.x_map, hx.j_map, hcC, hUf v g]
        exact sub_self _)
    have hN : ∀ i k, (-wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g) i k ∈ RingHom.ker π :=
      fun i k => (RingHom.ker π).neg_mem (hM i k)
    have := trace_inv_eq_zero ht hK (x ↑g * jj v) hN (by
      rw [hW, ← sub_eq_add_neg, sub_sub_cancel, Matrix.det_mul, Matrix.det_mul, hdet, hχw, mul_comm]
      congr 1
      exact (RingHom.map_det _ _).symm)
    have hneg : (-wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g).map t =
        -(wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g).map t := by
      ext i k
      have := t_sub ht (RingHom.ker π).zero_mem (hM i k)
      rw [t_zero ht, zero_sub, zero_sub] at this
      exact this
    rw [hneg, neg_mul, Matrix.trace_neg, neg_eq_zero, mm, Matrix.map_mul, hx.x_map, hx.j_map, Matrix.map_mul] at this
    exact this
end

end ArtinAllFieldsProofs.CorrectedLiftSolution
