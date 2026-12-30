import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.ExponentialSumRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.PartialDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Twists

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)

theorem ax_b0 (a : Fin B.h → ℤ_[p]) : B.β 0 a = ∑ k, G.θ k * G.io (form (B.c k) a) := rfl
theorem leaf_form_succ (i : Fin m) (a : Fin B.h → ℤ_[p]) : B.β i.succ a = G.io (form (B.b i) a) := rfl

theorem leaf_form_eq_sum (i : Fin (m + 1)) (a : Fin B.h → ℤ_[p]) :
    B.β i a = ∑ l, G.io (GaussFieldAbelConverse.zc p (a l)) * B.β i (Pi.single l 1) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [ax_b0, form_pi_single_one₂]
    simp only [form, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  · simp only [leaf_form_succ, form_pi_single_one₂]
    simp only [form, map_sum, map_mul]

theorem linearIndependent_leaf_forms : LinearIndependent G.CC B.β := by
  classical
  refine linearIndependent_of_single_values ?_
  have hl := Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := G.CC)).2 B.ind)
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have h0 := hl (Sum.elim (fun k => x 0 * G.θ k) fun i => x i.succ) (by
    funext l
    have h1 := congrFun hx l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
      ax_b0, leaf_form_succ, form_pi_single_one₂, Pi.zero_apply] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, Pi.zero_apply]
    rw [← h1, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => B.c k ≠ 0) (by simp)
      fun k => x 0 * G.θ k * algebraMap ℂ_[p] G.CC (B.c k l), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · exact mul_assoc _ _ _
    · simp [not_not.1 hk])
  obtain ⟨k, hk⟩ := Function.ne_iff.1 B.c_ne
  refine Fin.cases ?_ fun i => h0 (Sum.inr i)
  exact (mul_eq_zero.1 (h0 (Sum.inl ⟨k, hk⟩))).resolve_right (leafTheta_ne_zero G k)

theorem ax_Lin : Lin G.io B.β := ⟨G.io_norm, fun i => ⟨(linearIndependent_leaf_forms B).ne_zero i, leaf_form_eq_sum B i⟩⟩

theorem ax_add : ∀ i a b, B.β i (a + b) = B.β i a + B.β i b := beta_add_of_lin G.io (leaf_form_eq_sum B)

theorem leafCharacter_add (a b : Fin B.h → ℤ_[p]) : br B.β (a + b) = br B.β a * br B.β b := (bracket_mul_bracket (ax_add B) a b).symm
theorem leafCharacter_zero : br B.β 0 = 1 := bracket_zero_eq_one (additiveForm_apply_zero (ax_add B))

theorem ax_beta_nsmul (i : Fin (m + 1)) (n : ℕ) (a : Fin B.h → ℤ_[p]) :
    B.β i ((n : ℤ_[p]) • a) = n * B.β i a := by
  rw [leaf_form_eq_sum B i a, leaf_form_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, mul_assoc]

theorem leafCharacter_nsmul (n : ℕ) (a : Fin B.h → ℤ_[p]) : br B.β ((n : ℤ_[p]) • a) = br B.β a ^ n := by
  rw [br, br, ← expSeries_nsmul]
  congr 1
  funext i
  rw [ax_beta_nsmul, Pi.smul_apply, nsmul_eq_mul]

def primePowerScalingHom (p k : ℕ) {CC : Type} [NontriviallyNormedField CC] {m : ℕ} : PS m CC →+* PS m CC :=
  seriesTwistRingHom (RingHom.id CC) fun _ => (p : CC) ^ k

theorem ax_sc (k : ℕ) (f : PS m G.CC) : sc p k f = primePowerScalingHom p k f := rfl
theorem ax_S_C (k : ℕ) (c : G.CC) : primePowerScalingHom p k (C c : PS m G.CC) = C c := seriesTwist_C _ _ c
theorem primePowerScalingHom_leafCharacter (k : ℕ) (a : Fin B.h → ℤ_[p]) : primePowerScalingHom p k (br B.β a) = br B.β ((p : ℤ_[p]) ^ k • a) := by
  rw [← Nat.cast_pow, br, br]
  refine (twist_expSeries _ _ _).trans ?_
  congr 1
  funext i
  rw [ax_beta_nsmul, Nat.cast_pow, RingHom.id_apply]

theorem mem_primePowerMultiples_iff {h k : ℕ} {a : Fin h → ℤ_[p]} : a ∈ pA p h k ↔ ∃ t, a = (p : ℤ_[p]) ^ k • t := by
  constructor
  · intro ha
    choose t ht using ha
    exact ⟨t, funext ht⟩
  · rintro ⟨t, rfl⟩ l
    exact ⟨t l, rfl⟩

def axA (p : ℕ) [Fact p.Prime] (h k : ℕ) : AddSubgroup (Fin h → ℤ_[p]) where
  carrier := pA p h k
  add_mem' ha hb l := dvd_add (ha l) (hb l)
  zero_mem' _ := dvd_zero _
  neg_mem' ha l := (dvd_neg).2 (ha l)

theorem ax_S_surj (F : Set G.CC) (k : ℕ) {f : PS m G.CC} (hf : f ∈ GroupRingImage₂ B.β F (pA p B.h k)) :
    ∃ f' ∈ GroupRingImage₂ B.β F Set.univ, primePowerScalingHom p k f' = f := by
  have : GroupRingImage₂ B.β F (pA p B.h k) ≤ (GroupRingImage₂ B.β F Set.univ).map (primePowerScalingHom p k) := by
    rw [GroupRingImage₂, Subring.closure_le]
    rintro x (⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨C c, Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩), ax_S_C k c⟩
    · obtain ⟨t, rfl⟩ := mem_primePowerMultiples_iff.1 ha
      exact ⟨br B.β t, Subring.subset_closure (Or.inr ⟨t, trivial, rfl⟩), primePowerScalingHom_leafCharacter B k t⟩
  exact this hf

theorem groupRing_mono {F F' : Set G.CC} {A A' : Set (Fin B.h → ℤ_[p])} (hF : F ⊆ F') (hA : A ⊆ A') :
    GroupRingImage₂ B.β F A ≤ GroupRingImage₂ B.β F' A' :=
  Subring.closure_mono (Set.union_subset_union (Set.image_mono hF) (Set.image_mono hA))

theorem ax_C_mem {F : Set G.CC} {A : Set (Fin B.h → ℤ_[p])} {c : G.CC} (hc : c ∈ F) : C c ∈ GroupRingImage₂ B.β F A :=
  Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩)
theorem leafCharacter_mem_groupRing {F : Set G.CC} {A : Set (Fin B.h → ℤ_[p])} {a : Fin B.h → ℤ_[p]} (ha : a ∈ A) :
    br B.β a ∈ GroupRingImage₂ B.β F A := Subring.subset_closure (Or.inr ⟨a, ha, rfl⟩)

variable (Y : Gal G B.H0)

def axT (σ : Y.Γ) : PS m G.CC →+* PS m G.CC :=
  seriesTwistRingHom (MulSemiringAction.toRingHom Y.Γ G.CC σ) fun i => Y.ch σ (B.wt i)

theorem ax_act (σ : Y.Γ) (f : PS m G.CC) : Y.act B.wt σ f = axT B Y σ f := rfl
theorem ax_T_C (σ : Y.Γ) (c : G.CC) : axT B Y σ (C c) = C (σ • c) := seriesTwist_C _ _ c

theorem ax_twist (σ : Y.Γ) (i : Fin (m + 1)) (a : Fin B.h → ℤ_[p]) :
    B.β i (B.ac Y σ a) = Y.ch σ (B.wt i) * σ • B.β i a := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [ax_b0, ax_b0, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LatticeWithFormBasis.ac, B.c_wt, smul_mul', Y.θ_fix, Y.galoisEmbeddingEquivariant, map_mul]
    simp only [Gal.ch, LatticeWithFormBasis.wt, Fin.cons_zero, zpow_one]
    ring
  · rw [leaf_form_succ, leaf_form_succ, LatticeWithFormBasis.ac, B.b_wt, Y.galoisEmbeddingEquivariant, map_mul, map_zpow₀]
    rfl

theorem galois_leafCharacter (σ : Y.Γ) (a : Fin B.h → ℤ_[p]) : axT B Y σ (br B.β a) = br B.β (B.ac Y σ a) := by
  rw [br, br]
  refine (twist_expSeries _ _ _).trans ?_
  congr 1
  funext i
  exact (ax_twist B Y σ i a).symm

theorem norm_character_eq_one (σ : Y.Γ) (w : ℤ) : ‖Y.ch σ w‖ = 1 := by
  rw [Gal.ch, norm_zpow, G.io_norm, chi, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, PadicInt.norm_units, one_zpow]

theorem ax_ac_one {σ : Y.Γ} (hσ : Y.res σ = 1) (a : Fin B.h → ℤ_[p]) : B.ac Y σ a = a := by
  have : (⟨Y.res σ, Y.res_mem σ⟩ : B.H0) = 1 := Subtype.ext hσ
  rw [LatticeWithFormBasis.ac, this, map_one]
  rfl

theorem ax_ac_sub (σ : Y.Γ) (a b : Fin B.h → ℤ_[p]) : B.ac Y σ (a - b) = B.ac Y σ a - B.ac Y σ b := map_sub _ a b

theorem act_mem_primePowerMultiples_iff (σ : Y.Γ) {k : ℕ} {a : Fin B.h → ℤ_[p]} : B.ac Y σ a ∈ pA p B.h k ↔ a ∈ pA p B.h k := by
  simp only [mem_primePowerMultiples_iff, LatticeWithFormBasis.ac]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(B.ρ ⟨Y.res σ, Y.res_mem σ⟩).symm t, ?_⟩
    rw [← map_smul, ← ht, LinearEquiv.symm_apply_apply]
  · rintro ⟨t, rfl⟩
    exact ⟨_, map_smul _ _ _⟩

theorem galois_primePowerScalingHom_comm (σ : Y.Γ) (k : ℕ) (f : PS m G.CC) : axT B Y σ (primePowerScalingHom p k f) = primePowerScalingHom p k (axT B Y σ f) := by
  ext I
  simp only [axT, primePowerScalingHom, seriesTwistRingHom_apply, coeff_seriesTwist, map_mul, map_prod, map_pow, map_natCast, RingHom.id_apply]
  ring

def axF (H : Subgroup Y.Γ) : Subfield G.CC where
  carrier := Y.RestrictionKernelFixedSet H
  mul_mem' ha hb τ h1 h2 := by rw [smul_mul', ha τ h1 h2, hb τ h1 h2]
  one_mem' τ _ _ := smul_one τ
  add_mem' ha hb τ h1 h2 := by rw [smul_add, ha τ h1 h2, hb τ h1 h2]
  zero_mem' τ _ _ := smul_zero τ
  neg_mem' ha τ h1 h2 := by rw [smul_neg, ha τ h1 h2]
  inv_mem' a ha τ h1 h2 := by rw [smul_inv'', ha τ h1 h2]

theorem ax_F_smul {H : Subgroup Y.Γ} {σ : Y.Γ} (hσ : σ ∈ H) {c : G.CC} (hc : c ∈ Y.RestrictionKernelFixedSet H) : σ • c ∈ Y.RestrictionKernelFixedSet H := by
  intro τ h1 h2
  have := hc (σ⁻¹ * τ * σ) (H.mul_mem (H.mul_mem (H.inv_mem hσ) h1) hσ) (by simp [h2])
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
  exact this

theorem ax_T_mem {H : Subgroup Y.Γ} {σ : Y.Γ} (hσ : σ ∈ H) {k : ℕ} {f : PS m G.CC}
    (hf : f ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h k)) : axT B Y σ f ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h k) := by
  have : GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h k) ≤ (GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h k)).comap (axT B Y σ) := by
    rw [GroupRingImage₂, Subring.closure_le]
    rintro x (⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Subring.mem_comap.2 ((ax_T_C B Y σ c).symm ▸ ax_C_mem B (ax_F_smul B Y hσ hc))
    · exact Subring.mem_comap.2 ((galois_leafCharacter B Y σ a).symm ▸ leafCharacter_mem_groupRing B ((act_mem_primePowerMultiples_iff B Y σ).2 ha))
  exact this hf

theorem ax_T_fix {H : Subgroup Y.Γ} {σ : Y.Γ} (hσ : σ ∈ H) (h1 : Y.res σ = 1) {f : PS m G.CC}
    (hf : f ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) : axT B Y σ f = f := by
  have : GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ ≤ (axT B Y σ).eqLocus (RingHom.id _) := by
    rw [GroupRingImage₂, Subring.closure_le]
    rintro x (⟨c, hc, rfl⟩ | ⟨a, -, rfl⟩)
    · exact (ax_T_C B Y σ c).trans (congrArg C (hc σ hσ h1))
    · exact (galois_leafCharacter B Y σ a).trans (congrArg (br B.β) (ax_ac_one B Y h1 a))
  exact this hf

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
