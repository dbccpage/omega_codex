import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.GluingDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private theorem span_res_eq_zero {E : PField p} (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p))
    (hκ : ∀ a, κ a = 0 ↔ ¬ IsUnit a) (f : B →+* PowerSeries (AlgebraicClosure (ZMod p))) (hf : ∀ a, f (e a) = PowerSeries.map κ a)
    (b : B) : PowerSeries.coeff 0 (f b) = 0 ↔ b ∈ IsLocalRing.maximalIdeal B := by
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MulEquiv.isUnit_map e, PowerSeries.isUnit_iff_constantCoeff, hf,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hκ]

private theorem span_aIdeal {E : PField p} (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p))
    (hκ : ∀ a, κ a = 0 ↔ ¬ IsUnit a) (f : B →+* PowerSeries (AlgebraicClosure (ZMod p))) (hf : ∀ a, f (e a) = PowerSeries.map κ a)
    {b : B} (hb : b ∈ aIdeal B e) : b ∈ Ideal.span {e PowerSeries.X} ∧ f b = 0 := by
  have h : aIdeal B e ≤ Ideal.span {e PowerSeries.X} ⊓ RingHom.ker f := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    show f _ = 0
    rw [map_mul, ← AlgEquiv.commutes e, hf]
    simp [(hκ a).2 ha]
  exact ⟨(h hb).1, RingHom.mem_ker.1 (h hb).2⟩

theorem span_of_near (E : PField p) [FiniteDimensional ℚ_[p] E] (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p)) (hκ : ∀ a, κ a = 0 ↔ ¬ IsUnit a)
    (f : B →+* PowerSeries (AlgebraicClosure (ZMod p))) (hf : ∀ a, f (e a) = PowerSeries.map κ a) (hN : ¬ p ∣ n + 1)
    (ν : ℕ) (D : Setting p) (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (y : Arc p n)
    (hspan : ∀ m, (p : IntegerSubring₂ E) ^ ν • m ∈ Submodule.span (IntegerSubring₂ E) (r '' D.Γ)) (hap : Apart D r y) (P₀ : Sol D.K n B)
    (hX : ∀ g, MatrixCongruent (Ideal.span {e PowerSeries.X}) (P₀.x g) (rB B r g))
    (hfy : ∀ g, (P₀.x g).map f = (y g).map (PowerSeries.map (algebraMap _ _))) (Q : Sol D.K n B)
    (hQ : SolCong (aIdeal B e) Q P₀) (m : Mat n B) :
    e PowerSeries.X • m ∈ Submodule.span B (Q.x '' {g | (g : 𝔾 p) ∈ D.Γ}) ∧
      (p : B) ^ ν • m ∈ Submodule.span B (Q.x '' {g | (g : 𝔾 p) ∈ D.Γ}) := by
  classical
  set X : B := e PowerSeries.X with hXd
  set W : Submodule B (Mat n B) := Submodule.span B (Q.x '' {g | (g : 𝔾 p) ∈ D.Γ}) with hW
  set mB := IsLocalRing.maximalIdeal B
  have hfX : f X = PowerSeries.X := by rw [hXd, hf, PowerSeries.map_X]
  have hG : ∀ g ∈ D.Γ, ∃ h : D.K.G, (h : 𝔾 p) = g ∧ Q.x h ∈ W ∧
      (∀ i k, Q.x h i k - rB B r g i k ∈ Ideal.span {X}) ∧
      (Q.x h).map f = (y g).map (PowerSeries.map (algebraMap _ _)) := by
    intro g hg
    have hK : g ∈ D.K.K := D.mem_K g hg.1 (by
      have h1 : eps p g = 1 := hg.2
      simp [h1])
    refine ⟨⟨g, hK⟩, rfl, Submodule.subset_span ⟨_, hg, rfl⟩, fun i k => ?_, ?_⟩
    · have h1 := (span_aIdeal B e κ hκ f hf (hQ.x ⟨g, hK⟩ i k)).1
      have h2 := hX ⟨g, hK⟩ i k
      simpa using Ideal.add_mem _ h1 h2
    · refine Eq.trans ?_ (hfy ⟨g, hK⟩)
      ext1 i k
      have h1 := (span_aIdeal B e κ hκ f hf (hQ.x ⟨g, hK⟩ i k)).2
      rw [map_sub, sub_eq_zero] at h1
      simpa using h1
  let N : Submodule B (Mat n B) := W.comap (LinearMap.lsmul B (Mat n B) X)
  let cast' : ZMod p → AlgebraicClosure (ZMod p) := algebraMap _ _
  let Red : Mat n B → Mat n (ZMod p) → Prop := fun a M => ∀ i k, PowerSeries.coeff 0 (f (a i k)) = cast' (M i k)
  have hz : ∀ g ∈ D.Γ, r g = 1 → ∃ z, 1 + X • z ∈ W ∧ Red z ((y g).map (PowerSeries.coeff 1)) := by
    intro g hg hr
    obtain ⟨h, -, hW', hc, hy⟩ := hG g hg
    choose z hz using fun i k => Ideal.mem_span_singleton'.1 (hc i k)
    have e1 : Q.x h = 1 + X • Matrix.of z := by
      ext i k
      have h1 : rB B r g = 1 := by simp [rB, hr]
      have h2 := hz i k
      rw [h1] at h2
      simp [Matrix.add_apply, mul_comm X, h2]
    refine ⟨Matrix.of z, e1 ▸ hW', fun i k => ?_⟩
    have h2 := congrArg (PowerSeries.coeff 1) (congrFun (congrFun hy i) k)
    rw [e1] at h2
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hfX,
      PowerSeries.coeff_map] at h2
    rw [PowerSeries.coeff_succ_X_mul, Matrix.one_apply, apply_ite f, map_one, map_zero, apply_ite (PowerSeries.coeff 1)] at h2
    simpa [cast'] using h2
  obtain ⟨g₁, hg₁, hr₁, hy₁⟩ := hap 0 (Matrix.trace_zero _ _)
  obtain ⟨z₁, hz₁, hzR⟩ := hz g₁ hg₁ hr₁
  rw [hy₁] at hzR
  have htr : ∀ M : Mat n (ZMod p), M.trace = 0 → ∃ a ∈ N, Red a M := by
    intro M hM
    obtain ⟨g, hg, hr, hy⟩ := hap M hM
    obtain ⟨z, hz', hR⟩ := hz g hg hr
    rw [hy] at hR
    refine ⟨z - z₁, ?_, fun i k => ?_⟩
    · show X • (z - z₁) ∈ W
      have := W.sub_mem hz' hz₁
      rwa [add_sub_add_left_eq_sub, ← smul_sub] at this
    · simp only [Matrix.sub_apply, map_sub, hR i k, hzR i k, Matrix.zero_apply, cast', map_zero, sub_zero]
  have h1 : ∀ c : ZMod p, ∃ a ∈ N, Red a (c • 1) := by
    intro c
    refine ⟨(c.val : B) • (1 + X • z₁), N.smul_mem _ (W.smul_mem X hz₁), fun i k => ?_⟩
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add, map_natCast, hfX,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_X, zero_mul, add_zero, cast',
      Matrix.one_apply, apply_ite f, map_one, map_zero, apply_ite PowerSeries.constantCoeff]
    rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), ZMod.natCast_zmod_val]
    split_ifs <;> simp
  have hall : ∀ M : Mat n (ZMod p), ∃ a ∈ N, Red a M := by
    intro M
    have hN0 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := fun h => hN ((ZMod.natCast_eq_zero_iff _ _).1 h)
    set c := M.trace / ((n + 1 : ℕ) : ZMod p)
    obtain ⟨a, ha, hR⟩ := htr (M - c • 1) (by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ hN0, sub_self])
    obtain ⟨b, hb, hS⟩ := h1 c
    refine ⟨a + b, N.add_mem ha hb, fun i k => ?_⟩
    simp only [Matrix.add_apply, map_add, hR i k, hS i k, cast']
    rw [← map_add, Matrix.sub_apply, sub_add_cancel]
  have htop : (⊤ : Submodule B (Mat n B)) ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := mB) Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
    intro a _
    rw [Matrix.matrix_eq_sum_single a]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
    obtain ⟨b, hb, hR⟩ := hall (Matrix.single i k 1)
    have e2 : Matrix.single i k (a i k) = a i k • b + ∑ i', ∑ k', ((Matrix.single i k (1 : B) - b) i' k') • a i k • Matrix.single i' k' (1 : B) := by
      ext s t
      simp [Matrix.sum_apply, Matrix.single_apply, Finset.sum_ite_eq', ite_and]
      split_ifs <;> ring
    rw [e2]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (N.smul_mem _ hb))
      (Submodule.sum_mem _ fun i' _ => Submodule.sum_mem _ fun k' _ => Submodule.mem_sup_right ?_)
    refine Submodule.smul_mem_smul ((span_res_eq_zero B e κ hκ f hf _).1 ?_) Submodule.mem_top
    rw [Matrix.sub_apply, map_sub, map_sub, hR i' k', Matrix.single_apply, Matrix.single_apply, apply_ite f,
      map_one, map_zero, apply_ite (PowerSeries.coeff 0)]
    simp [cast', apply_ite (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
  have hXW : ∀ a : Mat n B, X • a ∈ W := fun a => htop (Submodule.mem_top (x := a))
  have hr : ∀ a ∈ Submodule.span (IntegerSubring₂ E) (r '' D.Γ), a.map (algebraMap (IntegerSubring₂ E) B) ∈ W := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g, hg, rfl⟩ := ha
      obtain ⟨h, -, hW', hc, -⟩ := hG g hg
      choose z hz using fun i k => Ideal.mem_span_singleton'.1 (hc i k)
      have e1 : (r g).map (algebraMap (IntegerSubring₂ E) B) = Q.x h - X • Matrix.of z := by
        ext i k
        simp [mul_comm X, hz i k, rB]
      rw [e1]
      exact W.sub_mem hW' (hXW _)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [Matrix.map_add _ (fun u v => map_add _ u v)]
      exact W.add_mem ha hb
    | smul c a _ ha =>
      have e1 : (c • a).map (algebraMap (IntegerSubring₂ E) B) = algebraMap (IntegerSubring₂ E) B c • a.map (algebraMap (IntegerSubring₂ E) B) := by
        ext i k; simp
      rw [e1]
      exact W.smul_mem _ ha
  refine ⟨hXW m, ?_⟩
  rw [Matrix.matrix_eq_sum_single m, Finset.smul_sum]
  refine W.sum_mem fun i _ => ?_
  rw [Finset.smul_sum]
  refine W.sum_mem fun k _ => ?_
  have e3 : (p : B) ^ ν • Matrix.single i k (m i k) =
      m i k • ((p : IntegerSubring₂ E) ^ ν • Matrix.single i k (1 : IntegerSubring₂ E)).map (algebraMap (IntegerSubring₂ E) B) := by
    ext s t
    simp [Matrix.single_apply, mul_comm]
  rw [e3]
  exact W.smul_mem _ (hr _ (hspan _))

end ArtinAllFieldsProofs.NewtonLifting
