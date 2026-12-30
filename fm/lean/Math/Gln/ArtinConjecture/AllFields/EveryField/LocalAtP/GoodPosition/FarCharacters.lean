import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryBasis
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
namespace LinearDevissage
variable {δ χ : Kˣ →ₜ* Cˣ} {m m' : Emb p K → ℤ}

theorem ofType_iff : OfType δ m ↔ ∀ u : Kˣ, ‖(u : K)‖ = 1 → δ u = Sen.xz C m u := by simp only [OfType, Units.ext_iff, Sen.xz_apply]
theorem ofType_mul (a : OfType δ m) (b : OfType χ m') : OfType (δ * χ) fun σ => m σ + m' σ := by
  rw [ofType_iff] at *; rw [Sen.xz_add]; exact fun u h => congrArg₂ (· * ·) (a u h) (b u h)
theorem ofType_inv (a : OfType δ m) : OfType δ⁻¹ (-m ·) := by
  rw [ofType_iff] at *; rw [Sen.xz_neg]; exact fun u h => congrArg (·⁻¹) (a u h)

theorem mono_le {r : ℝ} (r1 : r < 1) {u : Kˣ} (h : ‖(u : K) - 1‖ ≤ r) : ‖mono m u - 1‖ ≤ r := by
  refine Finset.prod_induction _ (fun x : PadicAlgCl p => ‖x - 1‖ ≤ r) (fun _ _ => ArtinSoluble.L.Pow.mul_sub_one_le r1.le)
    (by simpa using (norm_nonneg _).trans h) fun σ _ => ?_
  have k := ArtinSoluble.L.Pow.pow_sub_one_le r1.le (x := σ u) (by rwa [← map_one σ, ← map_sub, LocalCharacterWeights.norm_emb])
  obtain ⟨j, e | e⟩ := (m σ).eq_nat_or_neg
  · rw [e, zpow_natCast]; exact k j
  · rw [e, zpow_neg, zpow_natCast, ArtinSoluble.L.Pow.inv_sub_one ((k j).trans_lt r1)]; exact k j

theorem strict {c} (h : Near c χ) (s : IsScale (tOf χ)) : Strict c χ := by
  obtain ⟨M, hM⟩ := h.bdd.exists_norm_le
  have ne := pow_ne_zero c h.unit.ne_zero
  have k (x : C) (b : ∀ j : ℕ, ‖(x / tOf χ ^ c) ^ j‖ ≤ M) : ‖x‖ ≤ ‖tOf χ‖ ^ c := by
    rw [← norm_pow, ← div_le_one (norm_pos_iff.2 ne), ← norm_div]
    by_contra! l
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt M l
    exact (b j).not_gt (by rwa [norm_pow])
  refine ⟨s, k _ fun j => hM _ (Submonoid.pow_mem _ (Submonoid.subset_closure ?_) _),
    fun d a b => k _ fun j => hM _ (Submonoid.pow_mem _ (Submonoid.subset_closure ?_) _)⟩
  exacts [.inl (mul_div_cancel₀ _ ne), .inr ⟨d, a, b, mul_div_cancel₀ _ ne⟩]

variable (K C) in
theorem exists_near (c : ℕ) : ∃ c', ∀ (χ δ : Kˣ →ₜ* Cˣ) k m, Near c' χ → Level k χ → OfType δ m → Near c (δ * χ) ∧ Level k (δ * χ) := by
  obtain ⟨v, v1, hv⟩ := (StrictBoundaryNorm.isCompact_prin_of_finiteDimensional (K := K)).exists_isMaxOn ⟨1, one_mem _⟩ (f := fun u : Kˣ => ‖(u : K) - 1‖)
    (Units.continuous_val.sub continuous_const).norm.continuousOn
  change ‖(v : K) - 1‖ < 1 at v1
  have := Sen.char0 p C
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (NeZero.ne (p : C))) v1
  refine ⟨(c + 1) * N + c, fun χ δ k m n l ty => ?_⟩
  have s := strict n l.1
  have T1 := l.1.lt.le
  have lt (u) (h : u ∈ StrictBoundaryNorm.principalUnits₄ K) (j) (le : j ≤ c + 1) : ‖(δ u : C) - 1‖ < ‖tOf χ‖ ^ j := by
    rw [ty u (ArtinSoluble.L.Pow.norm_of_sub_one h), ← map_one (algebraMap (PadicAlgCl p) C), ← map_sub, norm_algebraMap']
    refine (mono_le v1 (hv h)).trans_lt (lt_of_pow_lt_pow_left₀ N (by positivity) (hN.trans_le ?_))
    rw [← pow_mul]; exact (s.mono (by nlinarith)).prime
  obtain ⟨sc, e⟩ := StrictBoundaryNorm.scale_of_close (y := tOf (δ * χ)) l.1 (by
    rw [show tOf (δ * χ) - tOf χ = (δ (StrictBoundaryNorm.gen K) - 1) * χ (StrictBoundaryNorm.gen K) by rw [StrictBoundaryNorm.tOf_eq, StrictBoundaryNorm.tOf_eq, BlockBundleRank.mul_val]; ring,
      norm_mul, ArtinSoluble.L.Pow.norm_of_sub_one (x := (χ (StrictBoundaryNorm.gen K) : C)) l.1.lt]
    simpa using lt _ StrictBoundaryNorm.gen_lt 1 (by omega))
  replace s : Strict c χ := s.mono (by omega)
  refine ⟨Strict.near ⟨sc, e ▸ s.prime, fun d a b => ?_⟩, sc, e ▸ l.2⟩
  rw [e, BlockBundleRank.mul_val]
  exact ArtinSoluble.L.Pow.mul_sub_one_le (pow_le_one₀ (norm_nonneg _) T1) (lt d a c (by omega)).le (s.ker d a b)

variable [HasQuad K]

variable (K) in
theorem exists_far (hp : p ≠ 2) : ∃ c, ∀ (χ : Kˣ →ₜ* Cˣ) k, Near c χ → Level (2 * k) χ → IsFar χ := by
  obtain ⟨F⟩ := nonempty_frame K hp
  obtain ⟨B⟩ := nonempty_bd₀ hp F
  refine (exists_near K C B.c).imp fun c h χ k n l δ m ty => ?_
  obtain ⟨n, l⟩ := h χ δ _ m n l ty
  obtain ⟨b, hb⟩ := B.basis n
  refine (B.span_far n l).imp_right fun e t => ?_
  rw [← e, ← hb, Set.image_eq_range]
  exact (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans (by simp)

theorem not_ofType (f : IsFar χ) (h : OfType δ m) (k : OfType (δ * χ) m') : False := by
  have c := (f _ _ (ofType_mul (ofType_inv k) h)).1
  rw [show (δ * χ)⁻¹ * δ * χ = 1 from (mul_assoc (δ * χ)⁻¹ δ χ).trans (inv_mul_cancel (δ * χ))] at c
  have e (a : C) : cob (ofChar (1 : Kˣ →ₜ* Cˣ)) (fun _ => algebraMap C (Per p C) a) = 0 := by ext; simp [cob_apply, tw_apply]
  exact one_ne_zero (Per.isClosedEmbedding_algebraMap.injective (congrFun (BlockSummands.cob_inj c ((e 1).trans (e 0).symm)) ()))

end LinearDevissage
end ArtinAllFields.EF.LocalAtP
