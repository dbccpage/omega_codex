import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConvergentSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ModulesAtPoints.SemilinearSymmetries

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {m k r : ℕ}

theorem sp_apply_eq_kill_dead (a : Fin m → ℕ∞) (f : PS m CC) : sp a f = kill (dead a) f := by
  classical
  ext I
  rw [kill_coeff]
  change (if _ then _ else _) = _
  refine if_congr ⟨fun h j ⟨i, hj, hi⟩ => hj ▸ h i hi, fun h i hi => h _ ⟨i, rfl, hi⟩⟩ rfl rfl

theorem specialization_zero_eq_self (f : PS m CC) : sp 0 f = f := by
  classical
  ext I
  change (if _ then _ else _) = _
  rw [if_pos]
  intro i hi
  simp at hi

theorem sp_top_kill_dead (a : Fin m → ℕ∞) (f : PS m CC) : sp ⊤ (kill (dead a) f) = sp ⊤ f := by
  classical
  ext I
  change (if _ then _ else _) = (if _ then _ else _)
  split_ifs with h
  · rw [kill_coeff, if_pos]
    rintro j ⟨i, rfl, -⟩
    exact h i rfl
  · rfl

theorem radius_pos_and_lt_one₂ (S : Con p CC μ0 m k r) (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    0 < S.rad n a i ∧ S.rad n a i < 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨S.ρ_pos _ _, S.ρ_lt _ _⟩
  · exact ⟨S.ρ_pos _ _, S.ρ_lt _ _⟩

theorem Cv_dead_of_mem_Dg (S : Con p CC μ0 m k r) (z : Ix m) {f : PS m CC} (hf : f ∈ S.Dg) :
    Cv (dead z.a) (S.rad z.n z.a) f := Cv_of_isRestricted _ (S.Subring_converges f hf _ (radius_pos_and_lt_one₂ S _ _))

variable [IsUltrametricDist CC]

theorem kill_dead_q_ne_zero_at_index (S : Con p CC μ0 m k r) (z : Ix m) : kill (dead z.a) S.q ≠ 0 := by
  intro h
  have h1 := S.q_dom z.n z.a z.ok
  have h2 : sp ⊤ S.q = 0 := by rw [← sp_top_kill_dead z.a, h, sp_apply_eq_kill_dead, map_zero]
  have h3 : S.nm z.n z.a (0 : PS m CC) = 0 := by simp [Grp.nm, polyradiusGaussNorm]
  rw [h2, h3] at h1
  exact absurd h1 (not_lt.2 (polyradiusGaussNorm_nonneg _ _))

theorem connection_denom_ne_zero (S : Con p CC μ0 m k r) : (ik S.q : LeafSeriesFractionField m CC) ≠ 0 := by
  intro h
  have h1 : S.q = 0 := (IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC)) (h.trans (map_zero _).symm)
  exact kill_dead_q_ne_zero_at_index S ⟨0, ⊤, fun _ => Or.inl rfl⟩ (by rw [h1, map_zero])

theorem fractionMatrix_zero_eq_inv_pow_smul (S : Con p CC μ0 m k r) (M : Matrix (Fin k) (Fin k) (PS m CC)) :
    S.mK 0 M = ((ik S.q : LeafSeriesFractionField m CC) ^ S.N)⁻¹ • M.map ik := by
  ext i j
  simp only [Con.mK, Matrix.map_apply, specialization_zero_eq_self, Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_inv_mul]

section Pl
variable {Ψ : Type} [NormedField Ψ] [NormedAlgebra CC Ψ] {T : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ}
  (x : FaceGaussPointField (CC := CC) Ψ T ρ)

def entriesMemLocalRing {a b : ℕ} (M : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)) : Prop := ∀ i j, M i j ∈ x.L

theorem entriesMemLocalRing_mul {a b c : ℕ} {M : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)} {N : Matrix (Fin b) (Fin c) (LeafSeriesFractionField m CC)}
    (hM : entriesMemLocalRing x M) (hN : entriesMemLocalRing x N) : entriesMemLocalRing x (M * N) := x.matrix_mul_apply_mem_L M N hM hN
theorem entriesMemLocalRing_add {a b : ℕ} {M N : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)}
    (hM : entriesMemLocalRing x M) (hN : entriesMemLocalRing x N) : entriesMemLocalRing x (M + N) := fun i j => x.L.add_mem (hM i j) (hN i j)
theorem matrix_map_ev_mul {a b c : ℕ} {M : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)} {N : Matrix (Fin b) (Fin c) (LeafSeriesFractionField m CC)}
    (hM : entriesMemLocalRing x M) (hN : entriesMemLocalRing x N) : (M * N).map x.ev = M.map x.ev * N.map x.ev := x.gaussPoint_map_ev_matrix_mul M N hM hN
theorem matrix_map_ev_add {a b : ℕ} {M N : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)}
    (hM : entriesMemLocalRing x M) (hN : entriesMemLocalRing x N) : (M + N).map x.ev = M.map x.ev + N.map x.ev := by
  ext i j
  exact x.ev_add _ (hM i j) _ (hN i j)
theorem matrix_map_ev_smul {a b : ℕ} {M : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)} {s : LeafSeriesFractionField m CC} (hs : s ∈ x.L)
    (hM : entriesMemLocalRing x M) : (s • M).map x.ev = x.ev s • M.map x.ev := by
  ext i j
  exact x.ev_mul _ hs _ (hM i j)
end Pl

variable [CompleteSpace CC] {S : Con p CC μ0 m k r} (W : Tw0 S) (z : Ix m)

theorem ev_denom_ne_zero : (W.pl z).ev (ik S.q) ≠ 0 :=
  fun h => kill_dead_q_ne_zero_at_index S z (((W.pl z).gaussPoint_ev_ik_eq_zero_iff (Cv_dead_of_mem_Dg S z S.q_mem)).1 h)

theorem div_denom_pow_mem_and_ev_eq (a : Fin m → ℕ∞) (ha : ∀ f : PS m CC, kill (dead z.a) (sp a f) = kill (dead z.a) f)
    {f : PS m CC} (hf : f ∈ S.Dg) : (ik (sp a f) / ik (sp a S.q) ^ S.N : LeafSeriesFractionField m CC) ∈ (W.pl z).L ∧
      (W.pl z).ev (ik (sp a f) / ik (sp a S.q) ^ S.N) = (W.pl z).ev (ik f) / (W.pl z).ev (ik S.q) ^ S.N := by
  have c : ∀ g ∈ S.Dg, Cv (dead z.a) (S.rad z.n z.a) (sp a g) := fun g hg => by
    have := Cv_dead_of_mem_Dg S z hg
    unfold Cv at *
    rwa [ha]
  have e : ∀ g ∈ S.Dg, (W.pl z).ev (ik (sp a g)) = (W.pl z).ev (ik g) := fun g hg => by
    rw [← (W.pl z).gaussPoint_ev_ik_kill (c g hg), ha, (W.pl z).gaussPoint_ev_ik_kill (Cv_dead_of_mem_Dg S z hg)]
  have mq := (W.pl z).ik_mem_L_of_Cv (c _ S.q_mem)
  have mQ := (W.pl z).L.pow_mem mq S.N
  have eQ : (W.pl z).ev (ik (sp a S.q) ^ S.N) = (W.pl z).ev (ik S.q) ^ S.N := by
    rw [(W.pl z).gaussPoint_ev_pow mq, e _ S.q_mem]
  have nQ : (W.pl z).ev (ik (sp a S.q) ^ S.N) ≠ 0 := by
    rw [eQ]
    exact pow_ne_zero _ (ev_denom_ne_zero W z)
  have mf := (W.pl z).ik_mem_L_of_Cv (c _ hf)
  have mI := (W.pl z).inv_mem_L_of_ev_ne_zero mQ nQ
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨(W.pl z).L.mul_mem mf mI, by rw [(W.pl z).ev_mul _ mf _ mI, (W.pl z).gaussPoint_ev_inv mQ nQ, eQ, e _ hf]⟩

theorem entriesMemLocalRing_fractionMatrix_zero {M : Matrix (Fin k) (Fin k) (PS m CC)} (hM : ∀ i j, M i j ∈ S.Dg) : entriesMemLocalRing (W.pl z) (S.mK 0 M) :=
  fun i j => (div_denom_pow_mem_and_ev_eq W z 0 (fun f => by rw [specialization_zero_eq_self]) (hM i j)).1

theorem pointMatrix_apply {M : Matrix (Fin k) (Fin k) (PS m CC)} (hM : ∀ i j, M i j ∈ S.Dg) (i j : Fin k) :
    W.mat z M i j = (W.pl z).ev (ik (M i j)) / (W.pl z).ev (ik S.q) ^ S.N :=
  (div_denom_pow_mem_and_ev_eq W z 0 (fun f => by rw [specialization_zero_eq_self]) (hM i j)).2

theorem entriesMemLocalRing_and_map_ev_eq_pointMatrix {M : Matrix (Fin k) (Fin k) (PS m CC)} (hM : ∀ i j, M i j ∈ S.Dg) :
    entriesMemLocalRing (W.pl z) (S.mK z.a M) ∧ (S.mK z.a M).map (W.pl z).ev = W.mat z M := by
  have ha : ∀ f : PS m CC, kill (dead z.a) (sp z.a f) = kill (dead z.a) f := fun f => by
    rw [sp_apply_eq_kill_dead, kill_kill]
  refine ⟨fun i j => (div_denom_pow_mem_and_ev_eq W z _ ha (hM i j)).1, ?_⟩
  ext i j
  rw [pointMatrix_apply W z hM]
  exact (div_denom_pow_mem_and_ev_eq W z _ ha (hM i j)).2

theorem In_D {a b : ℕ} {M : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)} (hM : entriesMemLocalRing (W.pl z) M) :
    entriesMemLocalRing (W.pl z) (M.map S.D) := fun i j => (W.D_ev z _ (hM i j)).1
theorem matrix_map_derivation_map_ev {a b : ℕ} {M : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)} (hM : entriesMemLocalRing (W.pl z) M) :
    (M.map S.D).map (W.pl z).ev = (M.map (W.pl z).ev).map (W.fd z).D := by
  ext i j
  exact (W.D_ev z _ (hM i j)).2.symm
theorem entriesMemLocalRing_map_action (σ : S.G) {a b : ℕ} {M : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)} (hM : entriesMemLocalRing (W.pl z) M) :
    entriesMemLocalRing (W.pl z) (M.map (S.τK σ)) := fun i j => (W.τ_ev z σ _ (hM i j)).1
theorem matrix_map_action_map_ev (σ : S.G) {a b : ℕ} {M : Matrix (Fin a) (Fin b) (LeafSeriesFractionField m CC)} (hM : entriesMemLocalRing (W.pl z) M) :
    (M.map (S.τK σ)).map (W.pl z).ev = (M.map (W.pl z).ev).map (W.τ z σ) := by
  ext i j
  exact (W.τ_ev z σ _ (hM i j)).2.symm

end
end AbsoluteGrothendieck.DifferentialModuleFamily
