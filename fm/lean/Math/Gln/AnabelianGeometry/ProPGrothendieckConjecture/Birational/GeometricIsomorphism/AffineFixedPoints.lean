import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ConjugateValuations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.Reflection

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
section
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (d : Algebra.trdeg k Ω = 1) {t x : Ω} (n : Transcendental k t)
include d n
theorem mem_adjoin_simple_iff_fixed : x ∈ k⟮t⟯ ↔ ∀ h : Ω ≃ₐ[k] Ω, h t = t → h x = x := by
  refine ⟨fun m h e => adjoin_simple_le_iff.2 (show t ∈ fixedField (MulAction.stabilizer (Ω ≃ₐ[k] Ω) t) from fun g => g.2) m ⟨h, e⟩, fun o => ?_⟩
  have := MarkedLine.isAlgebraic_over_simple_adjoin d n
  have := hs_gal k⟮t⟯
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k⟮t⟯) x).2 fun g => o (g.restrictScalars k) (g.commutes (AdjoinSimple.gen k t))
  exact y.2
theorem adjoin_simple_eq_iff_stabilizer_eq (m : Transcendental k x) : k⟮x⟯ = k⟮t⟯ ↔ ∀ h : Ω ≃ₐ[k] Ω, h x = x ↔ h t = t := by
  rw [le_antisymm_iff, adjoin_simple_le_iff, adjoin_simple_le_iff, mem_adjoin_simple_iff_fixed d n, mem_adjoin_simple_iff_fixed d m]
  exact ⟨fun o h => ⟨o.2 h, o.1 h⟩, fun o => ⟨fun h => (o h).2, fun h => (o h).1⟩⟩
theorem adjoin_simple_apply_eq_of_stabilizer_eq {φ : Ω ≃ₐ[k] Ω} (o : ∀ h : Ω ≃ₐ[k] Ω, h (φ t) = φ t ↔ h t = t) : k⟮φ t⟯ = k⟮t⟯ :=
  (adjoin_simple_eq_iff_stabilizer_eq d n fun a => n (by simpa using a.algHom φ.symm.toAlgHom)).2 o
omit [CharZero k] in
theorem exists_algEquiv_affine {a : k} (o : a ≠ 0) (b : k) : ∃ φ : Ω ≃ₐ[k] Ω, φ t = algebraMap k Ω a * t + algebraMap k Ω b :=
  HyperbolicCurves.exists_algEquiv_map_transcendental_eq d n fun c => n (by simpa [o] using (isAlgebraic_algebraMap a⁻¹).mul (c.sub (isAlgebraic_algebraMap b)))
end
theorem generatorStabilizerMatching_of_normalForm (mj : LineAutomorphismNormalForm) : GeneratorStabilizerMatching := by
  intro k Ω k' Ω' _ _ _ _ _ _ _ _ _ _ _ _ A d d' t t' n n' e
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap k' Ω').injective
  have g : ∀ s : Ω', (∀ φ, φ t = t ↔ A φ s = s) → (∀ φ ψ, φ t = ψ t ↔ A φ s = A ψ s) ∧ ∀ φ, (∀ h : Ω ≃ₐ[k] Ω, h (φ t) = φ t ↔ h t = t) ↔ ∀ h : Ω' ≃ₐ[k'] Ω', h (A φ s) = A φ s ↔ h s = s := fun s e => by
    have a : ∀ φ ψ, φ t = ψ t ↔ A φ s = A ψ s := fun φ ψ => by simpa [AlgEquiv.symm_apply_eq] using e (ψ⁻¹ * φ)
    refine ⟨a, fun φ => ?_⟩
    rw [A.surjective.forall]
    exact forall_congr' fun h => iff_congr (by simpa using a (h * φ) φ) (e h)
  choose T hT using exists_algEquiv_affine d n one_ne_zero
  simp only [map_one, one_mul] at hT
  have h1 : T 1 t = t + 1 := by simp [hT]
  obtain ⟨s, s1, s2⟩ := (mj k' Ω' t' (A (T 1)) n' (adjoin_simple_apply_eq_of_stabilizer_eq d' n' (((g t' e).2 _).1 (by simp [hT])))).1
  have ns : Transcendental k' s := fun a => n' (mem_algebraicClosure_iff.1 (adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 a) (s1.ge (mem_adjoin_simple_self k' t'))))
  replace e : ∀ φ, φ t = t ↔ A φ s = s := fun φ => (e φ).trans ((adjoin_simple_eq_iff_stabilizer_eq d' n' ns).1 s1 _).symm
  obtain ⟨g1, g2⟩ := g s e
  have c : ∀ φ, (∀ h : Ω' ≃ₐ[k'] Ω', h (A φ s) = A φ s ↔ h s = s) → A (T 1) (A φ s) = A φ (A (T 1) s) → ∃ b, φ t = t + algebraMap k Ω b := fun φ a b =>
    (mj k Ω t φ n (adjoin_simple_apply_eq_of_stabilizer_eq d n ((g2 φ).2 a))).2 _ h1 (by simpa [h1] using (g1 (T 1 * φ) (φ * T 1)).2 (by simpa using b))
  replace s2 := s2.resolve_right fun ⟨c0, s2⟩ => by
    obtain ⟨ι, i⟩ := exists_algEquiv_affine d' ns (neg_ne_zero.2 one_ne_zero) 0
    obtain ⟨ι, rfl⟩ := A.surjective ι
    replace i : A ι s = -s := by simpa using i
    obtain ⟨b, o⟩ := c ι (by simp [i]) (by simp [i, s2, Algebra.smul_def])
    have := (e (ι * ι)).2 (by simp [i])
    rw [AlgEquiv.mul_apply, o, map_add, o, ι.commutes, add_assoc, add_eq_left, add_self_eq_zero] at this
    rw [this, add_zero, e, i, neg_eq_self] at o
    exact ns (o ▸ isAlgebraic_zero)
  have c' := fun φ a => (mj k' Ω' s φ ns (adjoin_simple_apply_eq_of_stabilizer_eq d' ns a)).2 _ s2
  choose τ hτ using fun b => c' (A (T b)) ((g2 _).1 (by simp [hT])) (by simpa [s2] using (g1 (T 1 * T b) (T b * T 1)).1 (by simp [hT, add_right_comm]))
  have w : ∀ φ b, φ t = t + algebraMap k Ω b → A φ s = s + algebraMap k' Ω' (τ b) := fun φ b o => hτ b ▸ (g1 ..).1 (o.trans (hT b).symm)
  have j := (algebraMap k' Ω').injective
  have ad : ∀ a b, τ (a + b) = τ a + τ b := fun a b => j (by
    have := w (T a * T b) (a + b) (by simp [hT, add_assoc])
    simp only [map_mul, AlgEquiv.mul_apply, hτ, map_add, AlgEquiv.commutes] at this ⊢
    linear_combination -this)
  have z : ∀ b, τ b = 0 ↔ b = 0 := fun b => by simpa [hT, hτ] using (e (T b)).symm
  have mu : ∀ a b, τ (a * b) = τ a * τ b := fun a b => by
    obtain rfl | o := eq_or_ne a 0
    · simp [(z 0).2 rfl]
    obtain ⟨μ, m⟩ := exists_algEquiv_affine d n o 0
    rw [map_zero, add_zero] at m
    have q : ∀ b, A (T b) (A μ s) = A μ s + algebraMap k' Ω' (τ (a * b)) := fun b => by
      simpa [hτ] using (g1 (T b * μ) (μ * T (a * b))).1 (by simp [hT, m, mul_add])
    have o' := mt (z a).1 o
    obtain ⟨D, u⟩ := exists_algEquiv_affine d' ns (inv_ne_zero o') 0
    obtain ⟨y, v⟩ := c' (A μ * D) (by simpa [u, o'] using (g2 μ).1 (by simp [m, o])) (by simp [u, q, mul_add, o'])
    have v : A μ s = algebraMap k' Ω' (τ a) * (s + algebraMap k' Ω' y) := by simp [← v, u, o']
    have := q b
    simp only [v, map_mul, map_add, AlgEquiv.commutes, hτ] at this
    exact j (by rw [map_mul]; linear_combination -this)
  let f : k →+* k' := ⟨⟨⟨τ, j (by simpa [s2] using (hτ 1).symm)⟩, mu⟩, (z 0).2 rfl, ad⟩
  refine ⟨.ofBijective f ⟨f.injective, fun b => ?_⟩, s, s1.le (mem_adjoin_simple_self k' s), w⟩
  obtain ⟨φ, i⟩ := exists_algEquiv_affine d' ns one_ne_zero b
  obtain ⟨φ, rfl⟩ := A.surjective φ
  rw [map_one, one_mul] at i
  obtain ⟨a, o⟩ := c φ (by simp [i]) (by simp [i, s2, add_right_comm])
  exact ⟨a, j (add_left_cancel ((w φ a o).symm.trans i))⟩
end ProPGrothendieck.Birational₂
