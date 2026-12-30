import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.KummerExponents

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ε : ℕ → K) (r : ℕ → K)

theorem rootChainKummerExponent_cast (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (hεs : ∀ k, ε (k + 1) ^ p = ε k)
    (hr : ∀ k, r (k + 1) ^ p = r k) (h0 : r 0 ≠ 0) (φ : K →+* K) (hφ : φ (r 0) = r 0) (k : ℕ) :
    ((rootChainKummerExponent (p := p) ε r φ (k + 1)).cast : ZMod (p ^ k)) = rootChainKummerExponent (p := p) ε r φ k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  symm
  refine rootChainKummerExponent_eq ε r hε hr h0 φ hφ k ?_
  have h1 := rootChainKummerExponent_spec ε r hε hr h0 φ hφ (k + 1)
  rw [← hr k, map_pow, h1, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, hεs, hr]
  congr 1
  refine primitiveRoot_pow_eq_of_zmod_eq ε hε k ?_
  rw [ZMod.natCast_zmod_val]
  exact (ZMod.cast_eq_val _).symm

theorem rootChainKummerExponent_comp (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (hr : ∀ k, r (k + 1) ^ p = r k) (h0 : r 0 ≠ 0)
    (φ ψ : K →+* K) (hφ : φ (r 0) = r 0) (hψ : ψ (r 0) = r 0) (k : ℕ) (hφε : φ (ε k) = ε k) :
    rootChainKummerExponent (p := p) ε r (φ.comp ψ) k = rootChainKummerExponent (p := p) ε r φ k + rootChainKummerExponent (p := p) ε r ψ k := by
  refine rootChainKummerExponent_eq ε r hε hr h0 (φ.comp ψ) (by simp [hφ, hψ]) k ?_
  rw [RingHom.comp_apply, rootChainKummerExponent_spec ε r hε hr h0 ψ hψ k, map_mul, map_pow, hφε,
    rootChainKummerExponent_spec ε r hε hr h0 φ hφ k, primitiveRoot_pow_val_add₃ ε hε]
  ring

theorem rootChainKummerExponent_fix (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (hr : ∀ k, r (k + 1) ^ p = r k) (h0 : r 0 ≠ 0)
    (φ : K →+* K) (k : ℕ) (h : φ (r k) = r k) : rootChainKummerExponent (p := p) ε r φ k = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hφ : φ (r 0) = r 0 := by rw [← root_chain_pow_pow_eq_zeroth (p := p) r hr k, map_pow, h]
  refine rootChainKummerExponent_eq ε r hε hr h0 φ hφ k ?_
  rw [h, ZMod.val_zero, pow_zero, one_mul]

theorem rootChainKummerExponent_conj (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (hr : ∀ k, r (k + 1) ^ p = r k) (h0 : r 0 ≠ 0)
    (ψ : K ≃+* K) (w : K →+* K) (hψ : ψ (r 0) = r 0) (hw : w (r 0) = r 0) (k : ℕ) (c : ZMod (p ^ k))
    (hψε : ψ (ε k) = ε k ^ c.val) (hwε : w (ε k) = ε k) :
    rootChainKummerExponent (p := p) ε r (((ψ : K →+* K).comp w).comp (ψ.symm : K →+* K)) k = c * rootChainKummerExponent (p := p) ε r w k := by
  have h1 : ψ.symm (r 0) = r 0 := by rw [← hψ, RingEquiv.symm_apply_apply, hψ]
  obtain ⟨i, hi⟩ := exists_zmod_eq_primitiveRoot_pow_mul_root_chain ε r hε hr h0 k (y := ψ.symm (r k)) (by rw [← map_pow, root_chain_pow_pow_eq_zeroth r hr, h1])
  refine rootChainKummerExponent_eq ε r hε hr h0 _ (by simp [h1, hw, hψ]) k ?_
  have h2 : ψ (ε k ^ i.val) = ε k ^ (c * i).val := by rw [map_pow, hψε, primitiveRoot_pow_val_mul ε hε]
  have h3 : ψ (ψ.symm (r k)) = r k := RingEquiv.apply_symm_apply _ _
  rw [hi, map_mul, h2] at h3
  simp only [RingHom.comp_apply, RingHom.coe_coe]
  rw [hi, map_mul, map_pow, hwε, rootChainKummerExponent_spec ε r hε hr h0 w hw k, map_mul, map_mul, map_pow, map_pow, hψε,
    ← primitiveRoot_pow_val_mul ε hε k c i, ← primitiveRoot_pow_val_mul ε hε k c (rootChainKummerExponent (p := p) ε r w k)]
  have h4 : ψ (r k) = ε k ^ (-(c * i)).val * r k := by
    have hne : ε k ^ (c * i).val ≠ 0 := pow_ne_zero _ ((hε k).ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    have e5 : ε k ^ (-(c * i)).val * ε k ^ (c * i).val = 1 := by
      rw [← primitiveRoot_pow_val_add₃ ε hε, neg_add_cancel, ZMod.val_zero, pow_zero]
    calc ψ (r k) = ε k ^ (-(c * i)).val * ε k ^ (c * i).val * ψ (r k) := by rw [e5, one_mul]
      _ = ε k ^ (-(c * i)).val * r k := by rw [mul_assoc, h3]
  rw [h4]
  have e6 : ε k ^ (c * i).val * ε k ^ (-(c * i)).val = 1 := by
    rw [← primitiveRoot_pow_val_add₃ ε hε, add_neg_cancel, ZMod.val_zero, pow_zero]
  calc ε k ^ (c * i).val * (ε k ^ (c * rootChainKummerExponent (p := p) ε r w k).val * (ε k ^ (-(c * i)).val * r k))
      = (ε k ^ (c * i).val * ε k ^ (-(c * i)).val) * (ε k ^ (c * rootChainKummerExponent (p := p) ε r w k).val * r k) := by ring
    _ = _ := by rw [e6, one_mul]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
