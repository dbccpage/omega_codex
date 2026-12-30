import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.InertiaEigenvectors
noncomputable section
namespace ArtinSoluble.L.Blk.Frame
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem l_dvd (hp : p ≠ 2) (F F' : Frame K) [F.IsStd] (σ : Emb p K) : F.l σ ∣ F'.l σ := by
  classical
  have e (F : Frame K) : F.ell ℂ_[p] σ = F.l σ := by
    have : cp p ℂ_[p] = .id _ := RingHom.ext fun c =>
      UniformSpace.Completion.induction_on c (isClosed_eq (isHom_scalarMap p _).cont continuous_id) fun a => cp_coe_eq_algebraMap a
    simp only [ell, this, Per.map_id]
  obtain ⟨B⟩ := Sen.nonempty_fibre ℂ_[p] F σ hp
  have W := B.isWt hp (emb ℂ_[p] σ)⁻¹
  have d : B.fib.d (Sen.onI (emb ℂ_[p] σ)⁻¹) (B.μ (Per.res _ (F'.ell ℂ_[p] σ))) = 0 := funext fun g => by
    have : Sen.onI (emb ℂ_[p] σ)⁻¹ g * Sen.onI (emb ℂ_[p] σ) g = 1 := Units.inv_mul _
    rw [Sen.Fib.d_apply, B.ρ, Sen.annulusAction_res_ell, map_smul, smul_smul, this, one_smul, sub_self]; rfl
  have w1 : wt (emb ℂ_[p] σ) σ = 1 := by rw [Sen.wt_emb, if_pos rfl]
  have k := (B.ker _).1 (W.inj _ d (by simpa only [wt_inv, w1, neg_one_mul, neg_eq_zero] using (W.h0 _).1 ⟨_, d, rfl⟩))
  rw [← e, ← e]
  refine (F.splits ℂ_[p] hp σ).dvd fun n hn => ?_
  obtain ⟨w, rfl⟩ := (Div.mem_radiiOfType (F.gal_pt σ)).1 hn
  have k := map_dvd (Ann.mor (J' := .pure (deg (F.pt σ * w.1))) w⁻¹.1 (by simp [Sen.circ])) k
  have u := (((recip w⁻¹).isUnit.map σ).map (algebraMap _ ℂ_[p])).map (algebraMap _ (Ann p ℂ_[p] (.pure (deg (F.pt σ * w.1)))))
  rw [Ann.mor_res, Ann.mor_res, smul_ell, smul_ell, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, u.mul_left_dvd, u.dvd_mul_left] at k
  exact k

instance (priority := low) isStd (F : Frame K) : F.IsStd :=
  ⟨fun hp => (exists_isStd K hp).elim fun F₀ _ => (F₀.isStd_of_dvd hp F (l_dvd hp F₀ F)).out hp⟩

theorem l_unique (hp : p ≠ 2) (F : Frame K) (σ : Emb p K) (F' : Frame K) : ∃ c : ℂ_[p], c ≠ 0 ∧ F'.l σ = c • F.l σ :=
  F.l_of_dvd hp σ F' (l_dvd hp F F' σ)

end ArtinSoluble.L.Blk.Frame
