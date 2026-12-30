import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology
open AbsoluteGrothendieck.L0 (BaseChangeStatement Conv Eig EigBasis EmbeddingStatement Eqv EtaBoundByIndex FunAuxiliaryStatement GaussField₂ Hol IsHolomorphicOverRadius EtaEmbeddingNaturality EtaExistsUnique IndependenceStatement IsEig KK
  RestrictionToSigmaRingHom SplittingProperty Split ThetaConnection Tors beta chi dZ dd eps es expSeries_add₅ expSeries_zero₅ form onS onZ shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0 IsSublatticeBasisIso)
open AbsoluteGrothendieck.W72.Eta (gaussField_map_mem_subfield et_ev_and et_fix et_form_add et_form_le et_form_sub et_idx gaussField_constant_mem_subfield et_level norm_padicInt_embedding_eq et_θ_mem et_θ_norm)
section
variable (p : ℕ) [Fact p.Prime]
def etaAtNearClass : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M), ∃ c C : ℝ, 0 < c ∧
    ∀ (z' : Pt M') (s : Step z z') (μ : ℝ), 0 < μ → (∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) →
    ∀ x' κ, z'.RepresentsMarkedClass₂ x' → z.RepresentsMarkedClass₂ κ → ‖x' - s.φ κ‖ ≤ μ →
      (∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta κ i j)‖ ≤ c * μ) ∧
      (∀ i l, l ∉ Set.range s.ι → ‖s.πC (fun i' => z'.eta x' i' l) i‖ ≤ c * μ) ∧ ∀ i' l, ‖z'.eta x' i' l‖ ≤ C

def etaAtNearClassOfHypotheses : Prop := EtaExistsUnique p → EtaEmbeddingNaturality p → EtaBoundByIndex p → ClassesOfPoint p → etaAtNearClass p
end

section
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {g : ℕ} (G : GaussField₂ p g)
end

section
variable {X : Ctx p} {M : Mod X} (z : Pt M)
theorem beta_add (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp [Pt.β, et_form_add, mul_add, Finset.sum_add_distrib]
theorem beta_sub (a b : M.B) : z.β (a - b) = z.β a - z.β b := by
  simp [Pt.β, et_form_sub, mul_sub, Finset.sum_sub_distrib]
theorem beta_zero₂ : z.β 0 = 0 := by simpa using beta_sub z 0 0
theorem beta_neg (a : M.B) : z.β (-a) = -z.β a := by simpa [beta_zero₂] using beta_sub z 0 a
theorem decomposition_fixes_beta (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a :=
  σ.2.2 _ (Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (et_θ_mem z.G j) (gaussField_constant_mem_subfield z.G _))
theorem eqv_beta_refl (x : z.G.CC) : Eqv z.β x x := ⟨0, by simp [beta_zero₂]⟩
theorem eqv_beta_symm {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by simp [beta_neg]⟩
theorem eqv_beta_trans {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) : Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [beta_add, add_assoc]⟩
theorem eqv_beta_map (σ : z.G.De) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β (σ.1 x) (σ.1 y) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [map_add, decomposition_fixes_beta]⟩
def pointClassStabilizer₂ (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  one_mem' := eqv_beta_refl z x
  mul_mem' := fun {σ τ} hσ hτ => eqv_beta_trans z hσ (eqv_beta_map z σ hτ)
  inv_mem' := fun {σ} hσ => by
    have h := eqv_beta_symm z (eqv_beta_map z σ⁻¹ hσ)
    have e : (σ⁻¹ : z.G.De).1 (σ.1 x) = x := σ.1.symm_apply_apply x
    rwa [e] at h
theorem beta_P_eq_sub_of_mem_classStabilizer {x : z.G.CC} {σ : z.G.De} (h : σ ∈ pointClassStabilizer₂ z x) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩
theorem P_mul_of_mem_classStabilizer (hi : Function.Injective z.β) {x : z.G.CC} {σ τ : z.G.De} (h : σ ∈ pointClassStabilizer₂ z x)
    (h' : τ ∈ pointClassStabilizer₂ z x) : z.P x (σ * τ) = z.P x σ + z.P x τ := by
  apply hi
  rw [beta_add, beta_P_eq_sub_of_mem_classStabilizer z (mul_mem h h'), beta_P_eq_sub_of_mem_classStabilizer z h, ← decomposition_fixes_beta z σ (z.P x τ), beta_P_eq_sub_of_mem_classStabilizer z h', map_sub]
  show σ.1 (τ.1 x) - x = _
  ring
theorem beta_injective_of_norm_lower_bound {c : ℝ} (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖z.β a‖) : Function.Injective z.β := by
  intro a b hab
  have := h (a - b)
  rw [beta_sub, hab, sub_self, norm_zero] at this
  have h2 : ‖a - b‖ ≤ 0 := by
    by_contra hh
    exact absurd this (not_le.mpr (mul_pos hc (not_le.mp hh)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
theorem exists_map_fibres_in_classStabilizer_cosets (hC : ClassesOfPoint p) {x : z.G.CC} (hx : z.RepresentsMarkedClass₂ x) :
    ∃ f : z.G.De → Fin M.R, ∀ a b, f a = f b → a⁻¹ * b ∈ pointClassStabilizer₂ z x := by
  obtain ⟨-, -, -, ⟨XX, hX⟩, hs, -, hK, -⟩ := hC X M z
  have hcard : Fintype.card XX ≤ Fintype.card (Fin M.R) := by
    rw [Fintype.card_coe, Fintype.card_fin, ← hs XX hX, Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun y hy => hX.1 y hy).trans (Nat.le_succ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have h1 : ∀ σ : z.G.De, ∃ x0 ∈ XX, Eqv z.β x0 (σ.1 x) := fun σ =>
    hX.2.2 _ (by unfold Pt.RepresentsMarkedClass₂; rw [(hK x).2.2.2.2 σ]; exact hx)
  choose f hf hf' using h1
  refine ⟨fun σ => e ⟨f σ, hf σ⟩, fun a b hab => ?_⟩
  have h2 : f a = f b := congrArg Subtype.val (e.injective hab)
  have h3 := eqv_beta_map z a⁻¹ (eqv_beta_trans z (eqv_beta_symm z (hf' a)) (h2 ▸ hf' b))
  have e1 : (a⁻¹ : z.G.De).1 (a.1 x) = x := a.1.symm_apply_apply x
  rw [e1] at h3
  exact h3
end
end
end

section
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'}

theorem norm_beta_sub_phi_beta_le (s : Step z z') {μ : ℝ} (hμ : 0 ≤ μ) (hc : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ)
    (a : M'.B) : ‖z'.β a - s.φ (z.β (s.π a))‖ ≤ μ := by
  classical
  have h1 : s.φ (z.β (s.π a)) = ∑ l ∈ Finset.univ.map s.ι, z'.G.θ l * z'.G.io (form (z'.c l) a) := by
    rw [Finset.sum_map, Pt.β, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, s.hc]
  rw [h1, Pt.β, ← Finset.sum_add_sum_compl (Finset.univ.map s.ι), add_sub_cancel_left]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun l hl => ?_
  rw [norm_mul, et_θ_norm, one_mul, z'.G.io_norm]
  exact et_form_le _ _ hμ (hc l (by simpa using hl))

theorem exists_algebraic_fixer_le_classStabilizer (hC : ClassesOfPoint p) {x : z.G.CC} (hx : z.RepresentsMarkedClass₂ x) :
    ∃ x0, isAlgebraicOverSubfield z.G.FF x0 ∧ ∀ σ : z.G.De, σ.1 x0 = x0 → σ ∈ pointClassStabilizer₂ z x := by
  obtain ⟨-, -, -, -, L, x0, F, hL, -, h, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  exact ⟨x0, ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩, fun σ hσ => (h σ).mp (et_fix z.G hL σ hσ)⟩

theorem et_ev2 (hC : ClassesOfPoint p) {x : z.G.CC} (hx : z.RepresentsMarkedClass₂ x) : z.G.HoldsOnOpenGaussSubgroup (· ∈ pointClassStabilizer₂ z x) := by
  obtain ⟨x0, h1, h2⟩ := exists_algebraic_fixer_le_classStabilizer hC hx
  exact ⟨{x0}, fun s hs => Finset.mem_singleton.mp hs ▸ h1, fun σ hσ => h2 σ (hσ _ (Finset.mem_singleton_self _))⟩

theorem norm_eta_le_prime_rpow (hC : ClassesOfPoint p) (hF : EtaBoundByIndex p) {x : z.G.CC} (hx : z.RepresentsMarkedClass₂ x) (i : Fin M.h)
    (l : Fin (M.d + 1)) : ‖z.eta x i l‖ ≤ (p : ℝ) ^ (9 * (M.R : ℝ)) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc, hc'⟩ := (hC X M z).2.1
  obtain ⟨f, hf⟩ := exists_map_fibres_in_classStabilizer_cosets z hC hx
  have hi : (pointClassStabilizer₂ z x).index ≤ M.R := by simpa using et_idx _ f hf
  have := hF.2 _ _ z.G (pointClassStabilizer₂ z x) (z.P x) 0 (et_ev2 hC hx) ((hC X M z).2.2.2.2.2.2.2.2 x hx).1
    (fun σ hσ τ hτ => P_mul_of_mem_classStabilizer z (beta_injective_of_norm_lower_bound z hc hc') hσ hτ) (fun σ _ i => by simp) i l
  refine this.trans (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
  have : ((pointClassStabilizer₂ z x).index : ℝ) ≤ M.R := by exact_mod_cast hi
  simp only [Nat.cast_zero, sub_zero]
  linarith

theorem etaAtNearClassOfHypotheses_holds (p : ℕ) [Fact p.Prime] : etaAtNearClassOfHypotheses p := by
  classical
  intro hH hN hF hC X M M' z
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc, hc'⟩ := (hC X M z).2.1
  refine ⟨(p : ℝ) ^ (9 * ((M'.R * M.R : ℕ) : ℝ)) * p / c, (p : ℝ) ^ (9 * (M'.R : ℝ)), by positivity, ?_⟩
  intro z' s μ hμ hl x' κ hx' hκ hd
  obtain ⟨c1, hc1, hc1'⟩ := (hC X M' z').2.1
  obtain ⟨⟨π0, hπ0⟩, hN2⟩ := hN _ _ M.h z.G z'.G 1 (fun l k => if l = s.ι k then 1 else 0) s.φ s.φ_norm
    (fun a => (s.mapCompEmbedding a).trans (congrArg z'.G.io (one_smul (padicAbsGaloisGroup p) a).symm)) (fun k => by simp [s.φ_θ, apply_ite z'.G.io])
  have hG : z.G.IsContinuousHomOnOpenSubgroup (z.P κ) := ((hC X M z).2.2.2.2.2.2.2.2 κ hκ).1
  have hG' : z'.G.IsContinuousHomOnOpenSubgroup (z'.P x') := ((hC X M' z').2.2.2.2.2.2.2.2 x' hx').1
  obtain ⟨hP0, hP0'⟩ := hN2 π0 hπ0 _ hG
  have hmul : ∀ a b, π0 (a * b) = π0 a * π0 b := fun a b => Subtype.ext (RingEquiv.ext fun y =>
    s.φ.injective (by
      show _ = s.φ ((π0 a).1 ((π0 b).1 y))
      rw [hπ0, hπ0, hπ0]; rfl))
  let π1 : z'.G.De →* z.G.De := MonoidHom.mk' π0 hmul
  let W : Subgroup z'.G.De := pointClassStabilizer₂ z' x' ⊓ (pointClassStabilizer₂ z κ).comap π1
  have hW : W.index ≤ M'.R * M.R := by
    obtain ⟨f, hf⟩ := exists_map_fibres_in_classStabilizer_cosets z hC hκ
    obtain ⟨f', hf'⟩ := exists_map_fibres_in_classStabilizer_cosets z' hC hx'
    have := et_idx W (fun τ => (f' τ, f (π1 τ))) fun a b hab =>
      ⟨hf' a b (congrArg Prod.fst hab), by
        show π1 (a⁻¹ * b) ∈ pointClassStabilizer₂ z κ
        rw [map_mul, map_inv]; exact hf _ _ (congrArg Prod.snd hab)⟩
    simpa using this
  have hEv : z'.G.HoldsOnOpenGaussSubgroup (· ∈ W) := by
    refine et_ev_and z'.G (et_ev2 hC hx') ?_
    obtain ⟨x0, ⟨q, hq0, hq1, hq2⟩, h2⟩ := exists_algebraic_fixer_le_classStabilizer hC hκ
    refine ⟨{s.φ x0}, fun y hy => Finset.mem_singleton.mp hy ▸ ⟨q.map s.φ, Polynomial.map_ne_zero hq0,
      fun n => ?_, ?_⟩, fun τ hτ => h2 _ (s.φ.injective ?_)⟩
    · rw [Polynomial.coeff_map]
      exact gaussField_map_mem_subfield z.G z'.G s.φ s.φ_norm s.mapCompEmbedding (fun j => s.φ_θ j ▸ et_θ_mem z'.G _) (hq1 n)
    · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hq2, map_zero]
    · exact (hπ0 τ x0).trans (hτ _ (Finset.mem_singleton_self _))
  obtain ⟨hA, hA'⟩ := ((hH _ _ z'.G).2.1 _ hG').2.2.2.1 _ s.π
  obtain ⟨hB, hB'⟩ := ((hH _ _ z'.G).2.1 _ hP0).2.2.2.1 _ (-LinearMap.id)
  obtain ⟨hQ, hQ'⟩ := ((hH _ _ z'.G).2.1 _ hA).2.2.1 _ hB
  obtain ⟨k, hk, hk'⟩ := et_level (p := p) (div_pos hμ hc)
  have hb := hF.2 _ _ z'.G W _ k hEv hQ (fun σ hσ τ hτ => by
      simp only [Pi.add_apply, LinearMap.neg_apply, LinearMap.id_apply]
      rw [P_mul_of_mem_classStabilizer z' (beta_injective_of_norm_lower_bound z' hc1 hc1') hσ.1 hτ.1, hmul, P_mul_of_mem_classStabilizer z (beta_injective_of_norm_lower_bound z hc hc') (σ := π0 σ) (τ := π0 τ) hσ.2 hτ.2, map_add]
      abel)
    (fun τ hτ i => by
      refine hk _ ((norm_le_pi_norm _ i).trans ?_)
      rw [le_div_iff₀ hc, mul_comm]
      refine (hc' _).trans ?_
      simp only [Pi.add_apply, LinearMap.neg_apply, LinearMap.id_apply]
      have e1 : z.β (z.P κ (π0 τ)) = (π0 τ).1 κ - κ := beta_P_eq_sub_of_mem_classStabilizer z hτ.2
      rw [← s.φ_norm, ← sub_eq_add_neg, beta_sub, e1, map_sub, map_sub, hπ0]
      have e2 := norm_beta_sub_phi_beta_le s hμ.le hl (z'.P x' τ)
      rw [beta_P_eq_sub_of_mem_classStabilizer z' hτ.1] at e2
      have e3 : ‖τ.1 (x' - s.φ κ)‖ ≤ μ := (τ.2.1 _).trans_le hd
      have e4 : s.φ (z.β (s.π (z'.P x' τ))) - (τ.1 (s.φ κ) - s.φ κ) =
          -(τ.1 x' - x' - s.φ (z.β (s.π (z'.P x' τ)))) + (τ.1 (x' - s.φ κ) + -(x' - s.φ κ)) := by
        rw [map_sub]; ring
      rw [e4]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) ?_)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e3 (by rwa [norm_neg])))
  have hchi : chi p (1 : padicAbsGaloisGroup p) = 1 := by simp [chi]
  have key : ∀ i l, ‖s.πC (fun i' => z'.eta x' i' l) i -
      ∑ k, s.φ (z.eta κ i k) * z'.G.io (if l = s.ι k then 1 else 0)‖ ≤
      (p : ℝ) ^ (9 * ((M'.R * M.R : ℕ) : ℝ)) * p / c * μ := by
    intro i l
    have h1 := hb i l
    have h2 := hP0' i l
    rw [hchi, map_one, one_mul] at h2
    have h3 : z'.G.hy (fun σ => (-LinearMap.id : M.B →ₗ[ℤ_[p]] M.B) (z.P κ (π0 σ))) i l =
        - z'.G.hy (fun τ => z.P κ (π0 τ)) i l := by
      rw [hB' i l]
      simp [Pi.single_apply, apply_ite z'.G.zp]
    rw [hQ', Pi.add_apply, Pi.add_apply, hA', h3, h2, ← sub_eq_add_neg] at h1
    refine h1.trans ?_
    have h4 : (W.index : ℝ) ≤ ((M'.R * M.R : ℕ) : ℝ) := by exact_mod_cast hW
    calc (p : ℝ) ^ (9 * ((W.index : ℝ) - 1) - k) ≤ (p : ℝ) ^ (9 * ((M'.R * M.R : ℕ) : ℝ) + -(k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)
      _ ≤ (p : ℝ) ^ (9 * ((M'.R * M.R : ℕ) : ℝ)) * (p * (μ / c)) := by
          rw [Real.rpow_add (by positivity)]
          exact mul_le_mul_of_nonneg_left hk' (by positivity)
      _ = _ := by ring
  refine ⟨fun i j => ?_, fun i l hl' => ?_, fun i l => norm_eta_le_prime_rpow hC hF hx' i l⟩
  · simpa [apply_ite z'.G.io] using key i (s.ι j)
  · have h0 : ∀ k, l ≠ s.ι k := fun k h => hl' ⟨k, h.symm⟩
    simpa [h0] using key i l
end
end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
