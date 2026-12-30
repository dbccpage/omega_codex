import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.Relation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open ArtinAllFields.Ch CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta

variable {p q r : ℕ} [Fact p.Prime] [NeZero q] {K : Type} [Field K] [NumberField K] {X : Side p K} {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  {S : Set (Pl K)} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}

omit [Fact p.Prime] [NeZero q] [Algebra ℤ_[p] R] in
theorem chi_unit {χ : (Af K)ˣ →* Rˣ} (cl : IsClassFn S χ) (ba : IsBasis S u 0 τ ψ) (b : Fin (r + 1)) : χ (part S (princ (u b))) = 1 := by
  have h1 := cl.unram (part S (princ (u b))) (princ (u b)) (ba.unit b)
  rw [part_mul_compl] at h1
  have h2 := cl.princ 1 (u b)
  rw [one_mul, map_one] at h2
  rw [← h1]; exact h2

theorem exists_k {δl χ : (Af K)ˣ →* Rˣ} [IsSt p R] (lev : IsLev p S) (nil : IsNilpotent (p : R)) (sm : IsLocallyConstant (⇑δl ∘ ⇑(part S)))
    (ba : IsBasis S u 0 τ ψ) (cl : IsClassFn S χ) (ord : ∃ e, δl ^ p ^ e = 1 ∧ χ ^ p ^ e = 1) (root : δl (part S (princ (u 0))) = 1)
    {𝔟 : Ideal R} (hp : (p : R) ∈ 𝔟) (hb : ∀ a, (δl (part S a) : R) - χ (part S a) ∈ 𝔟) :
    ∃ k : Finset (Fin r) → (X.one S (δl * χ⁻¹)).Ch →ₗ[R] R, IsKosFam k (fun a => (δl (part S (princ (u a.succ))) : R) - 1) ∧
      ∀ cap : Fin r → Module.End (R ⧸ 𝔟) (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch, (∀ a, RankOneChains.IsCap X S 1 (τ a.succ) 1 (cap a)) →
        ∀ J, ∃ (c : ℤˣ) (h : (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔟)ˣ)).Ch →ₗ[R ⧸ 𝔟] R ⧸ 𝔟), ∀ x,
          Ideal.Quotient.mk 𝔟 (k J x) = c • mass (R ⧸ 𝔟) X S (((J.sort (· ≤ ·)).map cap).prod (RankOneChains.chg X S (δl * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1 x)) +
            h (d (RankOneChains.chg X S (δl * χ⁻¹) (Ideal.Quotient.mk 𝔟) 1 x)) := by
  have : IsLocalRing R := (inferInstance : IsSt p R).isLocal
  obtain ⟨e, he1, he2⟩ := ord
  have ok : IsChar p S fun _ : Fin 1 => δl * χ⁻¹ := ⟨lev, nil, fun _ => sm.mul (cl.smooth.comp_continuous (Lc.continuous_part S)).inv⟩
  have root' : (δl * χ⁻¹) (part S (princ (u 0))) = 1 := by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, root, chi_unit cl ba 0, inv_one, mul_one]
  have ord' : ∃ e, (δl * χ⁻¹) ^ p ^ e = 1 := ⟨e, by rw [mul_pow, inv_pow, he1, he2, inv_one, mul_one]⟩
  have ch : ((p : R ⧸ 𝔟)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔟)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  have one : ∀ a, Ideal.Quotient.mk 𝔟 ((δl * χ⁻¹) (part S a) : R) = 1 := fun a => by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, map_mul, Ideal.Quotient.eq.2 (hb a), ← map_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, map_one]
  obtain ⟨k, k0, kd, k3⟩ := exists_kos (X := X) (R' := R ⧸ 𝔟) ba ok ord' root' (Ideal.Quotient.mk 𝔟) Ideal.Quotient.mk_surjective ch one
  refine ⟨k, ⟨k0, fun J x => ?_⟩, k3⟩
  rw [kd]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, chi_unit cl ba, inv_one, mul_one]
end ArtinAllFieldsProofs.StageKoszulMapReduction
