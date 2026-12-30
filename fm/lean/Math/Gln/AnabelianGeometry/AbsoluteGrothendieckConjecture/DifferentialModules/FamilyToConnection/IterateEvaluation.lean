import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyToConnection.QuotientStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyToConnection.ConnectionInFrame

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] {μ0 : ℝ}
  {m k r : ℕ} {S : Con p CC μ0 m k r}

omit [CompleteSpace CC] in
theorem mK_zero_mul_ik_q_pow (M : Matrix (Fin k) (Fin k) (PS m CC)) (i j : Fin k) :
    S.mK 0 M i j * ik (S.q ^ S.N) = ik (M i j) := by
  have h := mK_mul_ik_kill_q_pow S 0 M i j
  rwa [kill_dead_zero, kill_dead_zero] at h

omit [CompleteSpace CC] in
theorem In_zero_mK_column (j : Fin k) : S.In 0 fun l => S.mK 0 S.e l j := by
  funext i
  have hq : (ik (S.q ^ S.N) : LeafSeriesFractionField m CC) ≠ 0 := by
    have h := kill_dead_q_pow_ne_zero S 0
    rw [kill_dead_zero] at h
    exact ik_ne_zero h
  have h1 : (S.e * S.e) i j = S.q ^ S.N * S.e i j := by rw [S.e_idem, Matrix.smul_apply, smul_eq_mul]
  have h2 := congrArg (ik : PS m CC → LeafSeriesFractionField m CC) h1
  rw [Matrix.mul_apply, map_sum, map_mul, ← mK_zero_mul_ik_q_pow S.e i j] at h2
  refine mul_right_cancel₀ hq (mul_left_cancel₀ hq ?_)
  rw [← h2]
  change _ * ((∑ l, S.mK 0 S.e i l * S.mK 0 S.e l j) * _) = _
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, ← mK_zero_mul_ik_q_pow S.e i l, ← mK_zero_mul_ik_q_pow S.e l j]
  ring

variable (W : Tw0 S) (z : Ix m)

theorem Cv_dead_rad_of_mem_Dg {f : PS m CC} (hf : f ∈ S.Dg) : Cv (dead z.a) (S.rad z.n z.a) f :=
  Cv_of_isRestricted _ (isRestricted_rad_of_mem_Dg S z.n z.a hf)

theorem mK_zero_mem_L {M : Matrix (Fin k) (Fin k) (PS m CC)} (hM : ∀ i j, M i j ∈ S.Dg) (i j : Fin k) :
    S.mK 0 M i j ∈ (W.pl z).L :=
  (W.pl z).mem_L_of_mul_ik_eq (Cv_dead_rad_of_mem_Dg z (hM i j)) (Cv_dead_rad_of_mem_Dg z (pow_mem S.q_mem S.N)) (kill_dead_q_pow_ne_zero S z.a) (mK_zero_mul_ik_q_pow M i j)

theorem mK_mem_L {M : Matrix (Fin k) (Fin k) (PS m CC)} (hM : ∀ i j, M i j ∈ S.Dg) (i j : Fin k) :
    S.mK z.a M i j ∈ (W.pl z).L := Q_L_at_gaussPoint _ (mK_mem_Q S z.n z.a hM i j)

theorem map_ev_mK_eq_mat {M : Matrix (Fin k) (Fin k) (PS m CC)} (hM : ∀ i j, M i j ∈ S.Dg) :
    (S.mK z.a M).map (W.pl z).ev = W.mat z M := by
  ext i j
  have hf := Cv_dead_rad_of_mem_Dg z (hM i j)
  have hq := Cv_dead_rad_of_mem_Dg z (pow_mem S.q_mem S.N)
  change (W.pl z).ev (S.mK z.a M i j) = (W.pl z).ev (S.mK 0 M i j)
  rw [(W.pl z).gaussPoint_ev_eq_div hf hq (kill_dead_q_pow_ne_zero S z.a) (mK_zero_mul_ik_q_pow M i j),
    (W.pl z).gaussPoint_ev_eq_div (Cv_kill₂ hf) (Cv_kill₂ hq) (by rw [kill_kill]; exact kill_dead_q_pow_ne_zero S z.a)
      (mK_mul_ik_kill_q_pow S z.a M i j), (W.pl z).gaussPoint_ev_ik_kill hf, (W.pl z).gaussPoint_ev_ik_kill hq]

theorem ev_na_eq_D_add_mulVec (a : Fin m → ℕ∞) (hA : ∀ i j, S.mK a S.A i j ∈ (W.pl z).L)
    (hm : (S.mK a S.A).map (W.pl z).ev = W.mat z S.A) {w : Fin k → LeafSeriesFractionField m CC} (hw : ∀ i, w i ∈ (W.pl z).L) :
    (∀ i, S.na a w i ∈ (W.pl z).L) ∧ (fun i => (W.pl z).ev (S.na a w i)) =
      (fun i => (W.fd z).D ((W.pl z).ev (w i))) + (W.mat z S.A).mulVec fun i => (W.pl z).ev (w i) := by
  have h1 : ∀ i, (S.mK a S.A).mulVec w i ∈ (W.pl z).L := fun i =>
    show ∑ j, S.mK a S.A i j * w j ∈ (W.pl z).L from sum_mem fun j _ => mul_mem (hA i j) (hw j)
  refine ⟨fun i => add_mem (W.D_ev z _ (hw i)).1 (h1 i), ?_⟩
  rw [← hm, ← (W.pl z).gaussPoint_ev_mulVec _ _ hA hw]
  funext i
  rw [Pi.add_apply, (W.D_ev z _ (hw i)).2]
  exact (W.pl z).ev_add _ (W.D_ev z _ (hw i)).1 _ (h1 i)

theorem pointMatrix_idempotent_mul_connection_eq (hC : S.Conn) : W.mat z S.e * ((W.mat z S.e).map (W.fd z).D + W.mat z S.A * W.mat z S.e) =
    (W.mat z S.e).map (W.fd z).D + W.mat z S.A * W.mat z S.e := by
  ext i j
  obtain ⟨h1, h2⟩ := ev_na_eq_D_add_mulVec W z 0 (mK_zero_mem_L W z S.A_mem) rfl (w := fun l => S.mK 0 S.e l j)
    (fun l => mK_zero_mem_L W z S.e_mem l j)
  have h3 := (W.pl z).gaussPoint_ev_mulVec _ _ (mK_zero_mem_L W z S.e_mem) h1
  have h4 : (S.mK 0 S.e).mulVec _ = _ := hC.1 _ (In_zero_mK_column j)
  rw [h4, h2] at h3
  exact (congrFun h3 i).symm

variable {b : Matrix (Fin k) (Fin r) (W.fd z).Ψ} {c : Matrix (Fin r) (Fin k) (W.fd z).Ψ}

theorem ev_na_iterate_eq_mulVec (hC : S.Conn) (hF : W.Frame z b c) {w : Fin k → LeafSeriesFractionField m CC} (hw : ∀ i, w i ∈ (W.pl z).L)
    {u : Fin r → (W.fd z).Ψ} (hu : (fun i => (W.pl z).ev (w i)) = b.mulVec u) (t : ℕ) :
    (∀ i, (S.na z.a)^[t] w i ∈ (W.pl z).L) ∧
      (fun i => (W.pl z).ev ((S.na z.a)^[t] w i)) = b.mulVec (((W.pt z b c).na ^ t) u) := by
  have hX := pointMatrix_idempotent_mul_connection_eq W z hC
  rw [← hF.2] at hX
  have hk := connection_in_frame_key (W.fd z) b c _ hF.1 hX
  induction t with
  | zero => exact ⟨hw, hu⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    obtain ⟨h1, h2⟩ := ev_na_eq_D_add_mulVec W z z.a (mK_mem_L W z S.A_mem) (map_ev_mK_eq_mat W z S.A_mem) ih.1
    refine ⟨h1, ?_⟩
    rw [h2, ih.2]
    refine Eq.trans ?_ (D_add_mulVec_eq_mulVec_na_frame (W.fd z) b c _ hk _)
    congr 1
    funext i
    rw [congrFun ih.2 i]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
