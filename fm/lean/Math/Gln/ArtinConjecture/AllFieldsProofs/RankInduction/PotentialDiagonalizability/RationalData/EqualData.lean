import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.DeRhamRealisation
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ratEq (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {E' : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (lam : SgK B.𝒦 E → Fin n → ℕ) {δ δ' : Dat (liftLam lam) (inc h)}
    (h1 : δ'.A0 = δ.A0) (h2 : δ'.γ = δ.γ) {H H' : Subgroup (Γ p)} {ρ ρ' : Γ p → GL (Fin n) (OE E')}
    (g1 : GalOnK B.𝒦 ϖ δ H ρ) (g2 : GalOnK B.𝒦 ϖ δ' H' ρ') (o1 : IsFiniteSubextensionGroup B.M H) (o2 : IsFiniteSubextensionGroup B.M H') :
    ConnectsWithin B.M (toL ρ) (toL ρ') := by
  have hA : Coef p (OE E') := (PadicHodge.nat.fin E' inferInstance).1
  obtain ⟨c, c', k, e1, e2⟩ :=
    (PadicHodge.l5 PadicHodge.coord PadicHodge.max PadicHodge.drs PadicHodge.fs PadicHodge.nat PadicHodge.deRham_component_decomposition (OE E') E n (liftLam lam) (inc h) δ hA).uq δ' h1 h2
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e3 : (((p : Qp p) ^ k)⁻¹ • c.map (OE E').val) * (((p : Qp p) ^ k)⁻¹ • c'.map (OE E').val) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, e1, smul_smul]
    ext i j
    by_cases hij : i = j <;> simp [hij, two_mul, pow_add, Matrix.one_apply]
    field_simp
  let X : GL (Fin n) (Qp p) := ⟨_, _, e3, mul_eq_one_comm.1 e3⟩
  have ho : IsOpen ((H ⊓ H' : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact g1.op.inter g2.op
  have gm : GalOnK B.𝒦 ϖ δ (H ⊓ H') ρ :=
    ⟨ho, inf_le_left.trans g1.le, fun a ha b hb => g1.hom a ha.1 b hb.1, fun g hg => g1.one g hg.1,
      fun k => (g1.cont k).imp fun _ hU => ⟨hU.1, fun g a b => hU.2 g a b.1⟩,
      fun g hg => g1.inv g hg.1, fun g hg => g1.fixγ g hg.1⟩
  have hϖ : ‖(ϖ : Qp p)‖ < 1 := hE.unif.2.2.1
  have res : ∀ {H₀ : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin n) (OE E')} {δ₀ : Dat (liftLam lam) (inc h)},
      GalOnK B.𝒦 ϖ δ₀ H₀ ρ₀ → ∀ g ∈ H₀, ∀ i j : Fin n,
        ‖((toL ρ₀ g : Matrix (Fin n) (Fin n) (Qp p)) - 1) i j‖ < 1 := by
    intro H₀ ρ₀ δ₀ hg g hgH i j
    obtain ⟨b, hb⟩ := hg.one g hgH i j
    have hv : ((toL ρ₀ g : Matrix (Fin n) (Fin n) (Qp p)) - 1) i j =
        ((((ρ₀ g).val - 1) i j : OE E') : Qp p) := by
      by_cases e : i = j <;> simp [e, toL]
    rw [hv, hb]
    change ‖(ϖ : Qp p) * (b : Qp p)‖ < 1
    rw [norm_mul]
    calc ‖(ϖ : Qp p)‖ * ‖(b : Qp p)‖ ≤ ‖(ϖ : Qp p)‖ * 1 :=
          mul_le_mul_of_nonneg_left b.2.2 (norm_nonneg _)
      _ < 1 := by simpa using hϖ
  refine .single (.inl ⟨H ⊓ H', X, ⟨ho, le_inf o1.2 o2.2⟩, (hasHodgeTate_of_realisation B ϖ hE h lam δ _ ρ gm).1,
    fun g hg => res g1 g hg.1, fun g hg => res g2 g hg.2, fun g hg => ?_⟩)
  have e4 : (ρ' g).val * c = c * (ρ g).val := by
    refine δ.galois_matrix_unique₂ (PadicHodge.coord _ hA) (PadicHodge.max _ hA) g ?_
    have e5 := congrArg (·.map (mσ _ g).B) e2
    simp only [map_smul_one, Matrix.map_mul, map_pow, map_natCast, Matrix.map_map] at e5
    have e6 : ((mσ (OE E') g).B ∘ ((rB p _).comp (aR p (OE E')))) = (rB p _).comp (aR p (OE E')) := by
      funext y; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, g1.inv g hg.1, ← e2, ← e6,
      ← e5, e6, Matrix.mul_smul, g2.inv g hg.2]
  rw [eq_mul_inv_iff_mul_eq]
  ext1
  change (ρ' g).val.map (OE E').val * (_ • c.map _) = (_ • c.map _) * (ρ g).val.map (OE E').val
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, e4]
end ArtinAllFieldsProofs.PotentialDiagonalisability
