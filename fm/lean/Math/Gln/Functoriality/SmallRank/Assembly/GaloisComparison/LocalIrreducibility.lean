import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.IrreducibilityStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FrobeniusReciprocity

open scoped Matrix

namespace GaloisComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData SymmetricPowerDeduction.Loc

theorem link11 : TransferIrreducibilityReduction := by
  intro W lf af L K n lam v₀ hp hv hs τ hτ
  obtain ⟨a, b, c, ⟨_, 𝒲, _, D, d⟩, e⟩ := L K n lam v₀ hp hv hs τ hτ
  refine ⟨a, b, c, ?_, e⟩
  obtain ⟨θ, h1, -, -, -, hirr, -⟩ := LiftingRingComputation.lemma11 _ _ 𝒲 ℂ _ D hp ⟨n, rfl⟩ two_ne_zero
  obtain ⟨U, u1, u2, u3⟩ := d θ h1
  have top : ∀ b, U b = ⊤ := fun b => (hirr.eq_bot_or_eq_top (U b)).resolve_left (u1 b)
  have sub : Subsingleton (Fin (sup (W.par τ (.inl v₀))).card) := ⟨fun x y => by
    by_contra hne
    have := u2.pairwiseDisjoint hne
    simp only [Function.onFun, top] at this
    refine u1 x (Subrepresentation.toSubmodule_injective ?_)
    rw [top]
    exact disjoint_self.1 this⟩
  have c1 : (sup (W.par τ (.inl v₀))).card ≤ 1 := Fin.subsingleton_iff_le_one.1 sub
  have l := lf.laws K (.inl v₀)
  have hd := af.par_dim τ (.inl v₀)
  have he := (af.exp τ (.inl v₀)).2
  unfold IsSupercuspidalAt₃
  generalize W.par τ (.inl v₀) = φ at c1 hd he
  induction φ using Multiset.induction_on with
  | empty => simp [parameterDim, a] at hd
  | cons p φ =>
    simp only [sup, Multiset.cons_bind, Multiset.card_add, Multiset.card_map,
      Multiset.card_range] at c1
    have := l.len_pos p.1
    obtain rfl : φ = 0 := by
      induction φ using Multiset.induction_on with
      | empty => rfl
      | cons p' φ =>
        simp only [Multiset.cons_bind, Multiset.card_add, Multiset.card_map,
          Multiset.card_range] at c1
        have := l.len_pos p'.1
        omega
    have : p.2 = 0 := by
      have : (p.1, -p.2) = p := by simpa using he
      have := congrArg Prod.snd this
      linarith
    exact ⟨p.1, by rw [← this]; rfl, by omega⟩

theorem polarCheck : PolarCheck := by
  rintro _ ι K r ρ E₀ ⟨k, rfl⟩ ⟨A, B, h1, h2, e⟩ ⟨J, -, hJ, o⟩ hρ s hs -
  have hk : (2 * k + 1) / 2 = k := by omega
  rw [hk] at e
  have u : IsUnit J.det := hJ.isUnit
  let Y := B * J⁻¹ * Bᵀ
  have hY : Y * (Aᵀ * J * A) = 1 := by
    calc _ = B * (J⁻¹ * ((A * B)ᵀ * J)) * A := by simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by simp [h1, h2, Matrix.nonsing_inv_mul J u]
  let Yu : GL (Fin (2 * k + 1)) ι.k := ⟨Y, _, hY, mul_eq_one_comm.1 hY⟩
  refine ⟨AutomorphyLiftingStatement.gen ρ s * Yu, fun g hg => ?_⟩
  have hg' : g ∈ GG K := AutomorphyLiftingStatement.Gal_sup_le_left hg
  have a : AutomorphyLiftingStatement.eps ι.l g ^ k • (AutomorphyLiftingStatement.gen ρ g).val = B * r.ρ ⟨g, hg'⟩ * A := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have b : r.ρ ⟨g, hg'⟩ * J⁻¹ * (r.ρ ⟨g, hg'⟩)ᵀ = J⁻¹ := by
    have : J⁻¹ * (r.ρ ⟨g, hg'⟩)ᵀ * J * r.ρ ⟨g, hg'⟩ = 1 := by
      rw [Matrix.mul_assoc J⁻¹, Matrix.mul_assoc J⁻¹, o, Matrix.nonsing_inv_mul _ u]
    have := congrArg (· * J⁻¹) (mul_eq_one_comm.1 this)
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv J u] using this
  have c : (AutomorphyLiftingStatement.eps ι.l g ^ k • (AutomorphyLiftingStatement.gen ρ g).val) * Y * (AutomorphyLiftingStatement.eps ι.l g ^ k • (AutomorphyLiftingStatement.gen ρ g).val)ᵀ
      = Y := by
    rw [a]
    calc _ = B * (r.ρ ⟨g, hg'⟩ * (A * B) * J⁻¹ * ((A * B)ᵀ * (r.ρ ⟨g, hg'⟩)ᵀ)) * Bᵀ := by
          simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Y := by rw [h1]; simp only [Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul, b, Y]
  have d : AutomorphyLiftingStatement.gen ρ (s * g * s⁻¹) * (AutomorphyLiftingStatement.gen ρ s * Yu) = AutomorphyLiftingStatement.gen ρ s * AutomorphyLiftingStatement.gen ρ g * Yu := by
    rw [hρ.gen _ (mul_mem hs hg') _ (inv_mem hs), hρ.gen _ hs _ hg', hρ.gen.inv hs]; group
  rw [← Units.val_mul, d, Units.val_mul, Units.val_mul, Units.val_mul]
  change _ • (_ * Y * _) = _ * Y
  conv_rhs => rw [← c]
  simp [Matrix.mul_assoc, smul_smul, two_mul, pow_add]

end GaloisComparison
