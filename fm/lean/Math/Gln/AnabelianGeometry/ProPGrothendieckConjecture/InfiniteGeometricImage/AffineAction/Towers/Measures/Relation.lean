import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Measures.IteratedRelation

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical

section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k r : ℕ} (Γ : FloorPairingModule p O V s k) {h : Γ.M} {g : Γ.M → Γ.M → ℕ → O → ℤ_[p]}

theorem twisted_vector_action_eq (L : Γ.IsPowerCoboundary h) (y : O) (a : Γ.M) : h + (Γ.D ^ k) (Γ.st y a) = Γ.ρ y (h + (Γ.D ^ k) a) := by
  unfold FloorPairingModule.st
  rw [map_add, D_pow_apply_rho, L y, map_add]
  abel

theorem congr_right_of_D_pow_sub_eq_zero (F : Γ.IsGreenFunction h g) (a : Γ.M) {b b' : Γ.M} (hb : (Γ.D ^ k) (b - b') = 0) (i : ℕ) (x : O) : g a b i x = g a b' i x := by
  have e := ((F.2.2 a b).2.1 i x).2.2 b'
  rw [map_add, map_add, LinearMap.add_apply] at e
  have e1 : Γ.I i (Γ.ρ x h) (b - b') = 0 := by
    have e0 := (Γ.iv.1 i x h (Γ.ρ x⁻¹ (b - b'))).1
    rw [← Module.End.mul_apply (Γ.ρ x), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e0
    rw [e0]
    exact F.2.1 i _ (by rw [D_pow_apply_rho, hb, map_zero])
  have e2 : Γ.I i (Γ.ρ x ((Γ.D ^ k) a)) (b - b') = 0 := by
    rw [← D_pow_apply_rho]
    exact g2_perp Γ i k _ _ hb
  rw [e1, e2, add_zero] at e
  exact sub_eq_zero.1 e

theorem congr_left_of_D_pow_sub_eq_zero (F : Γ.IsGreenFunction h g) {a a' : Γ.M} (b : Γ.M) (ha : (Γ.D ^ k) (a - a') = 0) (i : ℕ) (x : O) : g a b i x = g a' b i x := by
  rw [((F.2.2 a b).2.1 i x).1, ((F.2.2 a' b).2.1 i x).1, congr_right_of_D_pow_sub_eq_zero Γ F b ha]

theorem g2_gr (F : Γ.IsGreenFunction h g) (a b : Γ.M) (y : O) (i : ℕ) (x : O) : g a (Γ.st y b) i x = g a b i (y⁻¹ * x) :=
  ((F.2.2 a b).2.1 i x).2.1 y

theorem g2_gl (F : Γ.IsGreenFunction h g) (a b : Γ.M) (y : O) (i : ℕ) (x : O) : g (Γ.st y a) b i x = g a b i (x * y) := by
  rw [((F.2.2 (Γ.st y a) b).2.1 i x).1, g2_gr Γ F, ((F.2.2 a b).2.1 i (x * y)).1, mul_inv_rev]

theorem g2_Sh (F : Γ.IsGreenFunction h g) : ∀ (n : ℕ) (a a' : Γ.M), iteratedRelation Γ n a a' →
    (Γ.S ^ n) (h + (Γ.D ^ k) a) = Γ.q ^ ((k + 1) * n) • (h + (Γ.D ^ k) a') := by
  intro n
  induction n with
  | zero =>
    intro a a' h0
    have h1 : (Γ.D ^ k) (a - a') = 0 := h0
    rw [map_sub, sub_eq_zero] at h1
    rw [h1, pow_zero, mul_zero, pow_zero, one_smul, Module.End.one_apply]
  | succ n ih =>
    rintro a a'' ⟨b, hb, sb⟩
    rw [pow_succ', Module.End.mul_apply, ih a b hb, Units.smul_def, map_smul, ((F.2.2 b b).2.2 a'' sb).1,
      ← Units.smul_def, smul_smul, ← pow_add, Nat.mul_succ]

theorem pow_smul_eq_of_iteratedRelation (F : Γ.IsGreenFunction h g) : ∀ (n : ℕ) (a a' b b' : Γ.M), iteratedRelation Γ n a a' → iteratedRelation Γ n b b' → ∀ i x,
    Γ.μ ^ n • g a b i x = Γ.q ^ ((k + 2) * n) • g a' b' i ((s ^ n) x) := by
  intro n
  induction n with
  | zero =>
    intro a a' b b' ha hb i x
    rw [pow_zero, mul_zero, pow_zero, pow_zero, one_smul, one_smul, MulAut.one_apply, congr_left_of_D_pow_sub_eq_zero Γ F b ha, congr_right_of_D_pow_sub_eq_zero Γ F a' hb]
  | succ n ih =>
    rintro a a' b b' ⟨a1, ha, sa⟩ ⟨b1, hb, sb⟩ i x
    rw [pow_succ', mul_smul, ih a a1 b b1 ha hb, smul_comm, ((F.2.2 a1 b1).2.2 a' sa).2 b' sb i _, smul_smul,
      ← pow_add, Nat.mul_succ, pow_succ' s, MulAut.mul_apply]

theorem g2_fin [MeasureValuedCocycles.Pf O] (hPT : TwistedFixedMeasuresPointMass) (hCh : IsOpenNormalChain p V) (hNp : NoFixedPointOfPowerLift (p := p) V s) (L : Γ.IsPowerCoboundary h) (F : Γ.IsGreenFunction h g) {n : ℕ} (hn : n ≠ 0)
    (hμ : (Γ.μ / Γ.q ^ (k + 2)) ^ n = 1) (t : Fin (r + 1) → Γ.M) (z : Fin (r + 1) → O)
    (hz : ∀ a, iteratedRelation Γ n (t a) (Γ.st (z a) (t a)))
    (hW : ∀ a b w, w⁻¹ * ((z b)⁻¹ * (s ^ n) w * z a) ∈ ⨅ i, V i → w ∈ ⨅ i, V i) (a : Fin (r + 1)) :
    Γ.IsTopWeight (h + (Γ.D ^ k) (t a)) ∧ ∀ b i x, g (t a) (t b) i x = if x ∈ V i then g (t a) (t b) 0 1 else 0 := by
  refine ⟨⟨n, hn, Submodule.subset_span ⟨z a, ?_⟩⟩, fun b i x => ?_⟩
  · rw [g2_Sh Γ F n _ _ (hz a), twisted_vector_action_eq Γ L]
  · have hq : Γ.μ ^ n = Γ.q ^ ((k + 2) * n) := by
      rw [div_pow, div_eq_one, ← pow_mul] at hμ
      exact hμ
    have hfix : ∀ i x, g (t a) (t b) i ((z b)⁻¹ * (s ^ n) x * z a) = g (t a) (t b) i x := by
      intro i x
      have e := pow_smul_eq_of_iteratedRelation Γ F n _ _ _ _ (hz a) (hz b) i x
      rw [hq, g2_gl Γ F, g2_gr Γ F, ← mul_assoc] at e
      exact (smul_left_cancel _ e).symm
    rcases hPT p O V (s ^ n) hCh _ _ _ (iteratedRelation_of_noFixedPoint hNp hn) (F.2.2 (t a) (t b)).1 hfix with h0 | ⟨w, hw, hv⟩
    · rw [h0]; simp
    · have hw' := hW a b w hw
      have hwi : w⁻¹ ∈ V i := (V i).inv_mem ((Subgroup.mem_iInf.1 hw') i)
      rw [hv i x, Subgroup.mul_mem_cancel_left _ hwi]
end

theorem g2_of (hPT : TwistedFixedMeasuresPointMass) : G2 := by
  intro p _ O _ _ _ V s hCh k r Γ h t L g hNp H F
  obtain ⟨n, hn, hμ, hz⟩ := exists_pow_eq_one_and_iterated_relation Γ t H
  choose z hz using hz
  have hnorm : (⨅ i, V i).Normal := Subgroup.normal_iInf_normal fun i => (hCh.2.2.2.1 i).1
  have hN : ∀ x y, ((QuotientGroup.mk' (⨅ i, V i)).comp (s ^ n).toMonoidHom) x
      = QuotientGroup.mk' (⨅ i, V i) y * QuotientGroup.mk' (⨅ i, V i) x * (QuotientGroup.mk' (⨅ i, V i) y)⁻¹
      → QuotientGroup.mk' (⨅ i, V i) x = 1 := by
    intro x y e
    have e' : (y * x * y⁻¹)⁻¹ * (s ^ n) x ∈ ⨅ i, V i := by
      rw [← QuotientGroup.eq]
      rw [← map_inv, ← map_mul, ← map_mul] at e
      exact e.symm
    exact (QuotientGroup.eq_one_iff x).2 (hNp.2 n x y hn e')
  obtain ⟨y, hy⟩ := g2_pick _ _ hN z
  have hz' : ∀ a, iteratedRelation Γ n (Γ.st (y a) (t a)) (Γ.st ((s ^ n) (y a) * z a * (y a)⁻¹) (Γ.st (y a) (t a))) := by
    intro a
    have e := iteratedRelation_affine_action Γ (y a) n _ _ (hz a)
    rw [← g2_st_mul] at e ⊢
    rwa [inv_mul_cancel_right]
  have hW : ∀ a b w, w⁻¹ * (((s ^ n) (y b) * z b * (y b)⁻¹)⁻¹ * (s ^ n) w * ((s ^ n) (y a) * z a * (y a)⁻¹)) ∈ ⨅ i, V i → w ∈ ⨅ i, V i := by
    intro a b w hw
    refine (QuotientGroup.eq_one_iff w).1 (hy a b w ?_)
    have e : QuotientGroup.mk' (⨅ i, V i) w = QuotientGroup.mk' (⨅ i, V i) (((s ^ n) (y b) * z b * (y b)⁻¹)⁻¹ * (s ^ n) w * ((s ^ n) (y a) * z a * (y a)⁻¹)) :=
      QuotientGroup.eq.2 hw
    rw [e]
    simp only [map_mul, map_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    group
  exact ⟨y, Matrix.of fun a b => g (Γ.st (y a) (t a)) (Γ.st (y b) (t b)) 0 1, fun a =>
    g2_fin Γ hPT hCh hNp L F hn hμ (fun a => Γ.st (y a) (t a)) _ hz' hW a⟩
end ProPGrothendieck.SO.A.B
