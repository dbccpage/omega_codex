import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TwoSidedEigenvector

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Kronecker Topology

theorem commute_kronecker_adjugate_of_commutator_scalar {K E : Type} [Field K] [Group E] {r : ℕ} (hr : 2 ≤ r) (ρ : E →* Matrix (Fin r) (Fin r) K) (a b : E) (c : K) (h : ρ (a * b * a⁻¹ * b⁻¹) = c • 1) :
    Commute (ρ a ⊗ₖ (ρ a).adjugateᵀ) (ρ b ⊗ₖ (ρ b).adjugateᵀ) := by
  have d : ∀ x, (ρ x).det * (ρ x⁻¹).det = 1 := fun x => by rw [← Matrix.det_mul, ← map_mul]; simp
  have e : c ^ r = 1 := by
    have := congrArg Matrix.det h
    simp only [map_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at this
    rw [← this]
    linear_combination ((ρ b).det * (ρ b⁻¹).det) * d a + d b
  have f : ρ a * ρ b = (c • 1) * (ρ b * ρ a) := by rw [← h, ← map_mul, ← map_mul, ← map_mul]; congr 1; group
  have g : (c • (1 : Matrix (Fin r) (Fin r) K)) ⊗ₖ (c • (1 : Matrix (Fin r) (Fin r) K)).adjugateᵀ = 1 := by
    rw [Matrix.adjugate_smul, Matrix.adjugate_one, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul, Fintype.card_fin, ← pow_succ', Nat.sub_add_cancel (by omega), e, one_smul]
  rw [Commute, SemiconjBy, ← mul_kronecker_adjugate_transpose, f, mul_kronecker_adjugate_transpose, g, one_mul, mul_kronecker_adjugate_transpose]

section
variable {E : Type} [Group E] [TopologicalSpace E]
theorem isClosed_of_sb {N : Subgroup E} (h : IsClosedSubnormal N) : IsClosed (N : Set E) := by
  obtain ⟨s, c, rfl, -, h⟩ := h
  exact (h 0).1

theorem sb_of_closed_normal_le {M N : Subgroup E} (h : IsClosedSubnormal N) (cl : IsClosed (M : Set E)) (le : M ≤ N) (n : ∀ g ∈ N, ∀ x ∈ M, g * x * g⁻¹ ∈ M) : IsClosedSubnormal M := by
  obtain ⟨s, c, rfl, t, h⟩ := h
  refine ⟨s + 1, fun i => Nat.casesOn i M c, rfl, t, fun i => ?_⟩
  cases i with
  | zero => exact ⟨cl, le, n⟩
  | succ i => exact h i

theorem sb_inf₂ {M N : Subgroup E} (h : IsClosedSubnormal M) (h' : IsClosedSubnormal N) : IsClosedSubnormal (M ⊓ N) := by
  obtain ⟨s, c, rfl, t, h⟩ := h
  obtain ⟨s', c', rfl, t', h'⟩ := h'
  refine ⟨s + s', fun i => c i ⊓ c' i, rfl, ?_, fun i => ⟨(h i).1.inter (h' i).1, inf_le_inf (h i).2.1 (h' i).2.1,
    fun g hg n hn => ⟨(h i).2.2 g hg.1 n hn.1, (h' i).2.2 g hg.2 n hn.2⟩⟩⟩
  have a := monotone_nat_of_le_succ (fun i => (h i).2.1) (Nat.le_add_right s s')
  have b := monotone_nat_of_le_succ (fun i => (h' i).2.1) (Nat.le_add_left s' s)
  exact top_le_iff.1 (le_inf (t ▸ a) (t' ▸ b))

theorem sb_comap {N : Subgroup E} (h : IsClosedSubnormal N) (f : E →* E) (hf : Continuous f) : IsClosedSubnormal (N.comap f) := by
  obtain ⟨s, c, rfl, t, h⟩ := h
  refine ⟨s, fun i => (c i).comap f, rfl, by simp [t], fun i => ⟨(h i).1.preimage hf, Subgroup.comap_mono (h i).2.1, fun g hg n hn => ?_⟩⟩
  simpa using (h i).2.2 _ hg _ hn

variable (pb : NormalSubgroupsOfBigGroup) {p : ℕ} [Fact p.Prime] {r : ℕ} [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] {ρ : E →* Matrix (Fin r) (Fin r) ℂ_[p]}
  (hr : 2 ≤ r) (hc : Continuous ρ) (ht : ∀ g, Tendsto (fun k => ρ g ^ p ^ k) atTop (𝓝 1))
include pb hr hc ht
theorem key_hasMaximalConjugationSpan_of_commutator {C M A B : Subgroup E} (cC : IsClosed (C : Set E)) (cM : IsClosed (M : Set E)) (le : M ≤ C) (n : ∀ g ∈ C, ∀ x ∈ M, g * x * g⁻¹ ∈ M)
    (aC : A ≤ C) (hA : HasMaximalConjugationSpan (ρ '' A)) (hB : HasMaximalConjugationSpan (ρ '' B)) (c : ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ * b⁻¹ ∈ M) : HasMaximalConjugationSpan (ρ '' M) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 cC.isCompact
  rcases pb p r C (ρ.comp C.subtype) hr (hc.comp continuous_subtype_val) (fun g => ht g) (hasMaximalConjugationSpan_mono hA (by rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨a, aC ha⟩, rfl⟩))
    (M.subgroupOf C) ⟨fun x hx g => n g g.2 x hx⟩ (cM.preimage continuous_subtype_val) with h | h
  · exact hasMaximalConjugationSpan_mono (h ⊤) (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha.1, rfl⟩)
  · refine (not_commute_kronecker_adjugate_of_bg hr hA hB ?_).elim
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨t, e⟩ := h ⟨_, le (c a ha b hb)⟩ (c a ha b hb)
    exact commute_kronecker_adjugate_of_commutator_scalar hr ρ a b t e

theorem bg_image_inf {M N : Subgroup E} (h : IsClosedSubnormal M) (h' : IsClosedSubnormal N) (b : HasMaximalConjugationSpan (ρ '' M)) (b' : HasMaximalConjugationSpan (ρ '' N)) : HasMaximalConjugationSpan (ρ '' (M ⊓ N : Subgroup E)) := by
  obtain ⟨s, c, rfl, t, h⟩ := h
  obtain ⟨s', c', rfl, t', h'⟩ := h'
  have m := monotone_nat_of_le_succ (fun i => (h i).2.1)
  have m' := monotone_nat_of_le_succ (fun i => (h' i).2.1)
  have key : ∀ n i j, s + s' ≤ i + j + n → HasMaximalConjugationSpan (ρ '' (c i ⊓ c' j : Subgroup E)) := by
    intro n
    induction n with
    | zero =>
      intro i j e
      rcases le_total s i with l | l
      · exact hasMaximalConjugationSpan_mono b' (Set.image_mono fun x hx => ⟨m l (t ▸ Subgroup.mem_top x), m' (Nat.zero_le j) hx⟩)
      · exact hasMaximalConjugationSpan_mono b (Set.image_mono fun x hx => ⟨m (Nat.zero_le i) hx, m' (show s' ≤ j by omega) (t' ▸ Subgroup.mem_top x)⟩)
    | succ n ih =>
      intro i j e
      refine key_hasMaximalConjugationSpan_of_commutator pb hr hc ht (C := c (i + 1) ⊓ c' (j + 1)) ((h _).1.inter (h' _).1) ((h _).1.inter (h' _).1) (inf_le_inf (h i).2.1 (h' j).2.1)
        (fun g hg n hn => ⟨(h i).2.2 g hg.1 n hn.1, (h' j).2.2 g hg.2 n hn.2⟩) (inf_le_inf le_rfl (h' j).2.1) (ih (i + 1) j (by omega)) (ih i (j + 1) (by omega))
        fun a ha b hb => ⟨mul_mem ((h i).2.2 a ha.1 b hb.1) ((c i).inv_mem hb.1), ?_⟩
      have := mul_mem ha.2 ((h' j).2.2 b hb.2 _ ((c' j).inv_mem ha.2))
      simp only [mul_assoc] at this ⊢
      exact this
  exact key (s + s') 0 0 (by omega)
end

theorem pl_of (pb : NormalSubgroupsOfBigGroup) : IntertwinersOfPerfectCore := by
  intro p _ r E _ _ _ _ _ ρ hr hc ht a ρ' N T hc' hN bN hT
  let Y : Submodule ℂ_[p] (Matrix (Fin a) (Fin r) ℂ_[p]) :=
    { carrier := {B | ∃ H : Subgroup E, IsClosedSubnormal H ∧ HasMaximalConjugationSpan (ρ '' H) ∧ ∀ h ∈ H, ρ' h * B = B * ρ h}
      add_mem' := by
        rintro B B' ⟨H, s, b, e⟩ ⟨H', s', b', e'⟩
        exact ⟨H ⊓ H', sb_inf₂ s s', bg_image_inf pb hr hc ht s s' b b', fun h hh => by rw [Matrix.mul_add, Matrix.add_mul, e h hh.1, e' h hh.2]⟩
      zero_mem' := ⟨N, hN, bN, by simp⟩
      smul_mem' := by
        rintro t B ⟨H, s, b, e⟩
        exact ⟨H, s, b, fun h hh => by rw [Matrix.mul_smul, Matrix.smul_mul, e h hh]⟩ }
  let τ : E →* Module.End ℂ_[p] (Matrix (Fin a) (Fin r) ℂ_[p]) :=
    { toFun := fun g => ⟨⟨fun B => ρ' g * B * ρ g⁻¹, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
      map_one' := by ext1; simp
      map_mul' := fun _ _ => by ext1; simp [Matrix.mul_assoc] }
  have τa : ∀ g B, τ g B = ρ' g * B * ρ g⁻¹ := fun _ _ => rfl
  have τm : ∀ g h B, τ (g * h) B = τ g (τ h B) := fun _ _ _ => by rw [map_mul]; rfl
  have τi : ∀ g B B', τ g B = B' ↔ ρ' g * B = B' * ρ g := fun g B B' =>
    ⟨fun e => by rw [← e, τa, Matrix.mul_assoc _ (ρ _), ← map_mul]; simp, fun e => by rw [τa, e, Matrix.mul_assoc, ← map_mul]; simp⟩
  have τc : ∀ g B, τ g (τ g⁻¹ B) = B := fun g B => by rw [← τm]; simp
  refine ⟨Y, ⊤, ?_, ?_⟩
  · let M : Subgroup E :=
      { carrier := {g | g ∈ N ∧ τ g T = T}
        mul_mem' := fun h h' => ⟨mul_mem h.1 h'.1, by rw [τm, h'.2, h.2]⟩
        one_mem' := ⟨one_mem _, by simp⟩
        inv_mem' := fun {g} h => ⟨inv_mem h.1, by have := τc g⁻¹ T; rwa [inv_inv, h.2] at this⟩ }
    have hT' : ∀ n ∈ N, ∃ c : ℂ_[p], τ n T = c • T := fun n hn => (hT n hn).imp fun c e => (τi _ _ _).2 e
    have cM : IsClosed (M : Set E) := (isClosed_of_sb hN).inter (isClosed_eq ((hc'.matrix_mul continuous_const).matrix_mul (hc.comp continuous_inv)) continuous_const)
    have nM : ∀ g ∈ N, ∀ x ∈ M, g * x * g⁻¹ ∈ M := fun g hg x hx => ⟨mul_mem (mul_mem hg hx.1) (inv_mem hg), by
      obtain ⟨c, e⟩ := hT' _ (inv_mem hg)
      rw [τm, τm, e, map_smul, hx.2, ← e, τc]⟩
    refine ⟨M, sb_of_closed_normal_le hN cM (fun _ h => h.1) nM, key_hasMaximalConjugationSpan_of_commutator pb hr hc ht (isClosed_of_sb hN) cM (fun _ h => h.1) nM le_rfl bN bN fun x hx y hy =>
      ⟨mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy), ?_⟩, fun h hh => (τi _ _ _).1 hh.2⟩
    obtain ⟨c, e⟩ := hT' _ (inv_mem hx)
    obtain ⟨d, f⟩ := hT' _ (inv_mem hy)
    rw [τm, τm, τm, f, map_smul, e, smul_comm, ← f, map_smul, τc, ← e, τc]
  · rintro B ⟨H, s, b, e⟩
    refine ⟨eq_zero_or_injective_of_intertwines hr b B ?_, fun g _ => ⟨H.comap (MulAut.conj g⁻¹).toMonoidHom, sb_comap s _ ?_, hasMaximalConjugationSpan_of_mul_mul b (ρ g⁻¹) (ρ g) ?_, fun h hh => ?_⟩, fun σ hσ => ⟨H, s, b, fun h hh => ?_⟩⟩
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨_, e h hh⟩
    · exact (continuous_const.mul continuous_id).mul continuous_const
    · rintro _ ⟨h, hh, rfl⟩
      refine ⟨_, ⟨g * h * g⁻¹, by simpa [mul_assoc] using hh, rfl⟩, ?_⟩
      rw [← map_mul, ← map_mul]; congr 1; group
    · have := (τi _ _ _).2 (e _ hh)
      rw [← τa, ← τi]
      conv_rhs => rw [← this]
      rw [← τm, ← τm]; congr 2; simp [mul_assoc]
    · have := congrArg (Matrix.map · (MulSemiringAction.toRingHom _ ℂ_[p] σ)) (e h hh)
      simp only [Matrix.map_mul] at this
      rw [← (hσ h).1, ← (hσ h).2]
      exact this
end ProPGrothendieck.HyperbolicCurves
