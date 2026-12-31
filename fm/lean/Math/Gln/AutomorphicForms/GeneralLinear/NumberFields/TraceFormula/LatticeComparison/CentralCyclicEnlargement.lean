import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement

open Polynomial Matrix Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg

section
variable {k : Type} [Field k] {n : ℕ}
lemma exists_line {p : k[X]} (hp : Irreducible p) {M : Matrix (Fin n) (Fin n) k} (hM : M.charpoly = p) :
    ∃ T : AdjoinRoot p ≃ₗ[k] (Fin n → k), ∀ f a, T (AdjoinRoot.mk p f * a) = aeval M f *ᵥ T a := by
  have := Fact.mk hp
  have hn : p.natDegree = n := by rw [← hM]; simp
  have : NeZero n := ⟨hn ▸ hp.natDegree_pos.ne'⟩
  let φ : AdjoinRoot p →ₐ[k] Matrix (Fin n) (Fin n) k := Ideal.Quotient.liftₐ _ (aeval M) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, ← hM, aeval_self_charpoly, zero_mul]
  let T : AdjoinRoot p →ₗ[k] (Fin n → k) := { toFun a := φ a *ᵥ 1, map_add' := by simp [add_mulVec], map_smul' := by simp [smul_mulVec] }
  have hT : ∀ b a, T (b * a) = φ b *ᵥ T a := fun b a => by simp [T]
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by_contra fun h => by
    have := hT a⁻¹ a
    rw [inv_mul_cancel₀ h, ha] at this
    simp [T] at this
  have := (AdjoinRoot.powerBasis hp.ne_zero).finite
  refine ⟨T.linearEquivOfInjective inj ?_, fun f a => hT _ a⟩
  rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank]; simp [hn]

lemma isConj_of_charpoly {γ γ₁ : GL (Fin n) k} (h : Irreducible γ.val.charpoly) (e : γ₁.val.charpoly = γ.val.charpoly) : IsConj γ γ₁ := by
  obtain ⟨T, hT⟩ := exists_line h rfl
  obtain ⟨T₁, hT₁⟩ := exists_line h e
  let c : GL (Fin n) k := ⟨LinearMap.toMatrix' (T.symm.trans T₁).toLinearMap, LinearMap.toMatrix' (T.symm.trans T₁).symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]⟩
  have hc : ∀ a, c.val *ᵥ T a = T₁ a := fun a => by simp [c, ← toLin'_apply]
  refine isConj_iff.2 ⟨c, mul_inv_eq_of_eq_mul (Units.ext (ext_of_mulVec_single fun i => ?_))⟩
  obtain ⟨a, ha⟩ := T.surjective (Pi.single i 1)
  have h1 := hT X a
  have h2 := hT₁ X a
  rw [aeval_X] at h1 h2
  rw [← ha, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← h1, hc, hc, h2]

lemma exists_aeval_of_commute {M c : Matrix (Fin n) (Fin n) k} (h : Irreducible M.charpoly) (hc : Commute c M) : ∃ f : k[X], c = aeval M f := by
  obtain ⟨T, hT⟩ := exists_line h rfl
  have s : ∀ w, ∃ f, w = aeval M f *ᵥ T 1 := fun w => by
    obtain ⟨a, rfl⟩ := T.surjective w
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
    exact ⟨f, by rw [← hT, mul_one]⟩
  have cm : ∀ g : k[X], Commute c (aeval M g) := fun g => by
    induction g using Polynomial.induction_on with
    | C a => rw [aeval_C]; exact (Algebra.commutes a c).symm
    | add _ _ h1 h2 => simpa using h1.add_right h2
    | monomial m a h1 => rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact h1.mul_right hc
  obtain ⟨f, hf⟩ := s (c *ᵥ T 1)
  refine ⟨f, ext_of_mulVec_single fun i => ?_⟩
  obtain ⟨g, hg⟩ := s (Pi.single i 1)
  rw [hg, mulVec_mulVec, (cm g).eq, ← mulVec_mulVec, hf, mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, mul_comm]

lemma isUnit_aeval {M : Matrix (Fin n) (Fin n) k} (h : Irreducible M.charpoly) {f : k[X]} (hf : aeval M f ≠ 0) : IsUnit (aeval M f) := by
  obtain ⟨a, b, e⟩ := h.coprime_iff_not_dvd.2 (show ¬M.charpoly ∣ f by rintro ⟨g, rfl⟩; simp [aeval_self_charpoly] at hf)
  have := congrArg (aeval M) e
  rw [map_add, map_mul, map_mul, aeval_self_charpoly, mul_zero, zero_add, map_one] at this
  exact IsUnit.of_mul_eq_one_right _ this
end

variable {G G' Γ Δ : Type} [Group G] [Group G'] [Group Γ] [Group Δ]
structure Line (ρ : Γ →* G) (ρ' : Δ →* G') (j : Γ × Multiplicative ℤ →* G) (j' : Δ × Multiplicative ℤ →* G') (ν : G →* G') (G₁ : Subgroup G)
    (U : Set G') (z : ℝ → G) (l : G' → ℝ) : Prop where
  hj : ∀ γ a, j (γ, a) = ρ γ * z a.toAdd
  hj' : ∀ δ a, j' (δ, a) = ρ' δ * ν (z a.toAdd)
  add : ∀ s t, z (s + t) = z s * z t
  cen : ∀ t g, Commute (z t) g
  cen' : ∀ t g, Commute (ν (z t)) g
  mem : ∀ t, z t ∈ G₁
  stab : ∀ t u, u * ν (z t) ∈ U ↔ u ∈ U
  mul : ∀ x y, l (x * y) = l x + l y
  lz : ∀ t, l (ν (z t)) = t
  l0 : ∀ γ, l (ν (ρ γ)) = 0
  l0' : ∀ δ, l (ρ' δ) = 0

variable {ρ : Γ →* G} {ρ' : Δ →* G'} {j : Γ × Multiplicative ℤ →* G} {j' : Δ × Multiplicative ℤ →* G'} {ν : G →* G'} {G₁ : Subgroup G}
  {U : Set G'} {z : ℝ → G} {l : G' → ℝ} (h : Line ρ ρ' j j' ν G₁ U z l)
include h

lemma Line.conj_iff {u w : G'} (hu : l u = 0) (hw : l w = 0) (x : G') (a b : Multiplicative ℤ) :
    x⁻¹ * (u * ν (z a.toAdd)) * x = w * ν (z b.toAdd) ↔ x⁻¹ * u * x = w ∧ a = b := by
  rw [← mul_assoc, mul_assoc _ _ x, (h.cen' _ x).eq, ← mul_assoc]
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have := congrArg l e
  have k := h.mul x⁻¹ x
  have k1 := h.mul 1 1
  simp only [h.mul, h.lz, hu, hw, inv_mul_cancel, mul_one] at this k k1
  obtain rfl : a = b := Multiplicative.toAdd.injective (Int.cast_injective (α := ℝ) (by linarith))
  exact ⟨mul_right_cancel e, rfl⟩

lemma Line.isConj_iff {u w : G'} (hu : l u = 0) (hw : l w = 0) (a b : Multiplicative ℤ) :
    IsConj (u * ν (z a.toAdd)) (w * ν (z b.toAdd)) ↔ IsConj u w ∧ a = b := by
  simp only [_root_.isConj_iff, ← exists_and_right]
  exact exists_congr fun x => by simpa using h.conj_iff hu hw x⁻¹ a b

lemma Line.eq_one {u : G'} (hu : l u = 0) {a : Multiplicative ℤ} (e : u * ν (z a.toAdd) = 1) : u = 1 ∧ a = 1 := by
  have k := h.hj' 1 1
  rw [Prod.mk_one_one, map_one] at k
  simpa using (h.conj_iff hu (h.l0' 1) 1 a 1).1 (by rw [← k, e]; simp)

lemma Line.ell (γ : Γ) (a : Multiplicative ℤ) : Ell j ν G₁ U (γ, a) ↔ Ell ρ ν G₁ U γ := by
  simp only [Ell, h.hj, map_mul, h.stab]
  refine and_congr_right fun _ => exists_congr fun x => ?_
  rw [← mul_assoc, mul_assoc _ _ x, (h.cen _ x).eq, ← mul_assoc, G₁.mul_mem_cancel_right (h.mem _)]

omit h in
lemma isConj_prod {γ γ₁ : Γ} (a : Multiplicative ℤ) (e : IsConj γ γ₁) : IsConj (γ, a) (γ₁, a) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 e
  exact isConj_iff.2 ⟨(c, 1), by simp⟩

lemma Line.match (M : Match ρ ρ' ν G₁ U) : Match j j' ν G₁ U := by
  refine ⟨M.conjugation₂, M.rigid, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Prod.forall, Prod.exists, h.ell, h.hj, h.hj', map_mul, h.stab, h.isConj_iff, h.conj_iff, h.l0, h.l0']
  · exact fun γ a e => Prod.ext (M.inj γ (h.eq_one (h.l0 γ) e).1) (h.eq_one (h.l0 γ) e).2
  · exact fun γ a e => (M.fwd γ e).imp fun δ k => ⟨a, k, rfl⟩
  · exact fun δ a e => (M.bwd δ e).imp fun γ k => ⟨a, k.1, k.2, rfl⟩
  · rintro γ a γ₁ _ e e₁ ⟨k, rfl⟩; exact isConj_prod a (M.one _ _ e e₁ k)
  · rintro δ a δ₁ _ e ⟨k, rfl⟩; exact isConj_prod a (M.one' _ _ e k)
  · rintro γ a δ _ x e ⟨k, rfl⟩
    exact ⟨fun c b hc => ((M.centraliserMatch γ δ x e k).1 c (congrArg Prod.fst hc.eq)).imp fun d k => ⟨b, k, rfl⟩,
      fun d b hd => ((M.centraliserMatch γ δ x e k).2 d (congrArg Prod.fst hd.eq)).imp fun c k => ⟨b, k, rfl⟩⟩

lemma Line.inj (hi : ∀ δ, ρ' δ = 1 → δ = 1) : Function.Injective j' := (injective_iff_map_eq_one j').2 fun ⟨δ, a⟩ e => by
  rw [h.hj'] at e
  exact Prod.ext (hi δ (h.eq_one (h.l0' δ) e).1) (h.eq_one (h.l0' δ) e).2

variable [TopologicalSpace G'] [IsTopologicalGroup G']
lemma Line.disc (hl : Continuous l) (hd : Disc ρ') : Disc j' := fun K hK => by
  have f : {a : Multiplicative ℤ | (a.toAdd : ℝ) ∈ l '' K}.Finite :=
    (Int.isClosedEmbedding_coe_real.isCompact_preimage (hK.image hl)).finite_of_discrete
  refine (f.biUnion fun a _ => (hd _ (hK.image (continuous_mul_const (ν (z a.toAdd))⁻¹))).prod (Set.finite_singleton a)).subset ?_
  rintro ⟨δ, a⟩ e
  exact Set.mem_biUnion (x := a) ⟨_, e, by simp [h.hj', h.mul, h.l0', h.lz]⟩ ⟨⟨_, e, by simp [h.hj']⟩, rfl⟩

lemma Line.cocompact (hz : Continuous fun t => ν (z t)) {K : Set G'} (hK : IsCompact K) (hc : ∀ x, ∃ δ t, ρ' δ * ν (z t) * x ∈ K) :
    ∃ K, IsCompact K ∧ ∀ x, ∃ δ, j' δ * x ∈ K := by
  refine ⟨_, ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).image (f := fun p => ν (z p.1) * p.2)
    ((hz.comp continuous_fst).mul continuous_snd), fun x => ?_⟩
  obtain ⟨δ, t, e⟩ := hc x
  refine ⟨(δ, .ofAdd ⌈t⌉), (⌈t⌉ - t, _), ⟨⟨sub_nonneg.2 (Int.le_ceil t), by linarith [Int.ceil_lt_add_one t]⟩, e⟩, ?_⟩
  simp only [h.hj', ← mul_assoc, (h.cen' _ (ρ' δ)).eq]
  rw [mul_assoc (ρ' δ), ← map_mul, ← h.add]; simp

end GeneralLinearForms.JacquetLanglandsSteinberg
