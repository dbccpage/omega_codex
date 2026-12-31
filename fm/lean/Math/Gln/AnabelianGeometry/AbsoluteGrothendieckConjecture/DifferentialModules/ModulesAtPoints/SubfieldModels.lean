import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ModulesAtPoints.Identities
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.PrincipalIdealDomain

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ} {S : Con p CC μ0 m k r}

theorem exists_tateMatrix_map_eq_pointMatrix (W : Tw2 S) (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) {M : Matrix (Fin k) (Fin k) (PS m CC)}
    (hM : ∀ i j, M i j ∈ S.Dg) : ∃ MT : Matrix (Fin k) (Fin k) (T1 (W.fd (z.top i)).Ψ),
      ∀ z' h, MT.map (W.φ z i hi z' h) = W.toTw0.mat z' M := by
  choose t ht using fun a b => W.φ_lift z i hi (M a b) (Cv_dead_of_mem_Dg S z (hM a b))
  obtain ⟨tq, hq⟩ := W.φ_q z i hi
  refine ⟨Matrix.of fun a b => t a b * tq ^ S.N, fun z' h => ?_⟩
  ext a b
  rw [pointMatrix_apply W.toTw0 z' hM, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, ht,
    eq_inv_of_mul_eq_one_left (hq z' h), inv_pow, div_eq_mul_inv]

theorem exists_edge_matrix_gauge [CharZero CC] (W : Tw2 S) (hC : S.Conn) (b : ∀ z, Matrix (Fin k) (Fin r) (W.fd z).Ψ)
    (c : ∀ z, Matrix (Fin r) (Fin k) (W.fd z).Ψ) (hf : ∀ z, W.toTw0.Frame z (b z) (c z))
    (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) : ∃ AT : Matrix (Fin r) (Fin r) (T1 (W.fd (z.top i)).Ψ),
      ∀ z' h, ∃ B, (W.toTw0.pt z' (b z') (c z')).Gauge B (AT.map (W.φ z i hi z' h)) := by
  obtain ⟨eT, he⟩ := exists_tateMatrix_map_eq_pointMatrix W z i hi S.e_mem
  obtain ⟨MT, hM⟩ := exists_tateMatrix_map_eq_pointMatrix W z i hi S.A_mem
  haveI : IsDomain (T1 (W.fd (z.top i)).Ψ) := (tateAlgebraOneVarPrincipalIdealDomain_thm _).1
  haveI : IsPrincipalIdealRing (T1 (W.fd (z.top i)).Ψ) := (tateAlgebraOneVarPrincipalIdealDomain_thm _).2
  haveI : CharZero (W.fd z).Ψ := charZero_of_injective_algebraMap (algebraMap CC _).injective
  have hinj : Function.Injective (W.φ z i hi z (adj_refl i z)) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have h := W.φ_norm z i hi t
    rw [ht, norm_zero] at h
    exact Subtype.ext ((polyradiusGaussNorm_eq_zero_iff (fun _ => one_pos) t.2).1 h.symm)
  obtain ⟨b0, c0, h1, h2⟩ := exists_frame_of_map_idempotent (r := r) _ hinj eT (by rw [he]; exact pointMatrix_idempotent_mul_self _ z)
    (by rw [he]; exact trace_pointMatrix_idempotent _ z)
  refine ⟨c0 * (b0.map (W.DT z i hi) + MT * b0), fun z' h => ?_⟩
  exact exists_gauge_map_frame_connection (W.toTw0.pt z' (b z') (c z')) (b z') (c z') _ _ rfl (hf z').1 (hf z').2 (pointMatrix_idempotent_mul_connection _ z' hC)
    (W.φ z i hi z' h) _ (W.φ_D z i hi z' h) b0 c0 MT h1 (by rw [h2]; exact he z' h) (hM z' h)

theorem exists_subfieldMatrix_map_eq_pointMatrix (W : Tw1 S) (z : Ix m) {M : Matrix (Fin k) (Fin k) (PS m CC)}
    (hM : ∀ i j, M i j ∈ S.Dg) : ∃ MP : Matrix (Fin k) (Fin k) (W.Φ z).Ψ, MP.map (W.j z) = W.toTw0.mat z M := by
  have h : ∀ a b, W.toTw0.mat z M a b ∈ Set.range (W.j z) := fun a b => by
    rw [W.j_range]
    refine subset_closure ⟨_, hM a b, _, S.Dg.pow_mem S.q_mem S.N, ?_⟩
    rw [pointMatrix_apply W.toTw0 z hM, map_pow, (W.pl z).gaussPoint_ev_pow ((W.pl z).ik_mem_L_of_Cv (Cv_dead_of_mem_Dg S z S.q_mem))]
  choose t ht using h
  exact ⟨Matrix.of t, by ext a b; exact ht a b⟩

theorem exists_subfield_model_gauge_and_sym [CharZero CC] (W : Tw1 S) (hC : S.Conn) (z : Ix m) (b : Matrix (Fin k) (Fin r) (W.fd z).Ψ)
    (c : Matrix (Fin r) (Fin k) (W.fd z).Ψ) (hf : W.toTw0.Frame z b c) :
    ∃ AP : Matrix (Fin r) (Fin r) (W.Φ z).Ψ, (∃ B, (W.toTw0.pt z b c).Gauge B (AP.map (W.j z))) ∧
      ∀ σ, ∃ s : Sym ((W.Φ z).wi AP) (S.ac σ) (S.v σ), s.τ = W.τΦ z σ := by
  obtain ⟨e0, he⟩ := exists_subfieldMatrix_map_eq_pointMatrix W z S.e_mem
  obtain ⟨M0, hM⟩ := exists_subfieldMatrix_map_eq_pointMatrix W z S.A_mem
  haveI : CharZero (W.fd z).Ψ := charZero_of_injective_algebraMap (algebraMap CC _).injective
  have hinj := (W.j z).injective
  obtain ⟨b0, c0, h1, h2⟩ := exists_frame_of_map_idempotent (r := r) _ hinj e0 (by rw [he]; exact pointMatrix_idempotent_mul_self _ z)
    (by rw [he]; exact trace_pointMatrix_idempotent _ z)
  refine ⟨c0 * (b0.map (W.Φ z).D + M0 * b0), ?_, fun σ => ?_⟩
  · exact exists_gauge_map_frame_connection (W.toTw0.pt z b c) b c _ _ rfl hf.1 hf.2 (pointMatrix_idempotent_mul_connection _ z hC)
      (W.j z) _ (W.j_D z) b0 c0 M0 h1 (by rw [h2]; exact he) hM
  obtain ⟨J0, hJ⟩ := exists_subfieldMatrix_map_eq_pointMatrix W z fun i j => (S.J_mem σ i j).1
  have g1 : c0.map (W.j z) * b0.map (W.j z) = 1 := by rw [← Matrix.map_mul, h1, matrix_map_ringHom_one]
  have g2 : b0.map (W.j z) * c0.map (W.j z) = W.toTw0.mat z S.e := by rw [← Matrix.map_mul, h2, he]
  obtain ⟨k1, k2⟩ := sym_mat _ _ _ _ _ _ _ _ g1 g2 (pointMatrix_idempotent_mul_connection _ z hC) (Js_mat_of_conn W.toTw0 z hC σ)
  have mD : ∀ {u w : ℕ} (X : Matrix (Fin u) (Fin w) (W.Φ z).Ψ),
      (X.map (W.Φ z).D).map (W.j z) = (X.map (W.j z)).map (W.fd z).D := fun X => by
    ext u w
    exact W.j_D z _
  have mt : ∀ {u w : ℕ} (X : Matrix (Fin u) (Fin w) (W.Φ z).Ψ),
      (X.map (W.τΦ z σ)).map (W.j z) = (X.map (W.j z)).map (W.τ z σ) := fun X => by
    ext u w
    exact W.j_τ z σ _
  have ms : ∀ (X : Matrix (Fin r) (Fin r) (W.Φ z).Ψ), (algebraMap CC (W.Φ z).Ψ (S.v σ) • X).map (W.j z) =
      algebraMap CC (W.fd z).Ψ (S.v σ) • X.map (W.j z) := fun X => by
    ext u w
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, W.j_algebraMap]
  have eJ : (c0 * (J0 * b0.map (W.τΦ z σ))).map (W.j z) =
      c0.map (W.j z) * (W.toTw0.mat z (S.J σ) * (b0.map (W.j z)).map (W.τ z σ)) := by
    rw [Matrix.map_mul, Matrix.map_mul, hJ, mt]
  have eA : (c0 * (b0.map (W.Φ z).D + M0 * b0)).map (W.j z) = c0.map (W.j z) *
      ((b0.map (W.j z)).map (W.fd z).D + W.toTw0.mat z S.A * b0.map (W.j z)) := by
    rw [Matrix.map_mul, matrix_map_ringHom_add, Matrix.map_mul, hM, mD]
  rw [← eJ] at k1
  rw [← eJ, ← eA, ← mt, ← mD, ← Matrix.map_mul, ← Matrix.map_mul, ← matrix_map_ringHom_add, ← ms] at k2
  refine ⟨symmetryOfMatrixIdentity ((W.Φ z).wi _) _ _ (W.τΦ z σ) (fun f => ?_) (fun x => hinj ?_) (fun f => hinj ?_)
    (c0 * (J0 * b0.map (W.τΦ z σ))) ?_ (Matrix.map_injective hinj k2), rfl⟩
  · rw [← W.j_norm, W.j_τ, W.τ_norm, W.j_norm]
  · rw [W.j_τ, W.j_algebraMap, W.tau_algebraMap, W.j_algebraMap]
  · rw [W.j_τ, map_mul, W.j_algebraMap]
    change W.τ z σ (W.j z ((W.Φ z).D f)) = _ * W.j z ((W.Φ z).D _)
    rw [W.j_D, W.j_D, W.τ_D, W.j_τ, Algebra.smul_def]
  · rw [isUnit_iff_ne_zero] at k1 ⊢
    intro h
    apply k1
    have h3 := (W.j z).map_det (c0 * (J0 * b0.map (W.τΦ z σ)))
    rw [h, map_zero] at h3
    exact h3.symm

theorem exists_sym_of_frame (W : Tw0 S) (hC : S.Conn) (z : Ix m) (b : Matrix (Fin k) (Fin r) (W.fd z).Ψ)
    (c : Matrix (Fin r) (Fin k) (W.fd z).Ψ) (hf : W.Frame z b c) (σ : S.G) :
    ∃ s : Sym (W.pt z b c) (S.ac σ) (S.v σ), s.τ = W.τ z σ := by
  have hJ := Js_mat_of_conn W z hC σ
  obtain ⟨k1, k2⟩ := sym_mat _ _ _ _ _ _ _ _ hf.1 hf.2 (pointMatrix_idempotent_mul_connection _ z hC) hJ
  exact ⟨symmetryOfMatrixIdentity (W.pt z b c) _ _ (W.τ z σ) (W.τ_norm z σ) (W.tau_algebraMap z σ) hJ.tD _ k1 k2, rfl⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
