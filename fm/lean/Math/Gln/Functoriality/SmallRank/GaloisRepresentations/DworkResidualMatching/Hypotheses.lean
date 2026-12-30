import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily
open PolarisedDeformation
structure BigMonodromyGoursat {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) : Prop where
  rat : ∃ Y : GL (Fin n) (kl p), ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix p ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))
  sl : ∃ Y : GL (Fin n) (kl p), (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix p ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))) ∧
    ∀ A : GL (Fin n) (kl p), C.Fix p A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)
  goursat_joint_surjective : ∀ g₁ g₂, Geo g₁ → Geo g₂ → ∃ h, Geo h ∧ C.inn (Fp.rhob h).val = C.inn (Fp.rhob g₁).val ∧
    C.inn (Fl.rhob h).val = C.inn (Fl.rhob g₂).val
  irreducible_mod_p : ∀ M : Matrix (Fin n) (Fin n) (kl p), (∀ g, Geo g → M * (Fp.rhob g).val = (Fp.rhob g).val * M) →
    ∃ a : kl p, M = a • 1
  irreducible_mod_l : ∀ M : Matrix (Fin n) (Fin n) (kl l), (∀ g, Geo g → M * (Fl.rhob g).val = (Fl.rhob g).val * M) →
    ∃ a : kl l, M = a • 1
  residual_irreducible_at_p : ∀ V : Submodule (kl p) (Fin n → kl p), (∀ g, Geo g → ∀ v ∈ V, (Fp.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
  residual_irreducible_at_ell : ∀ V : Submodule (kl l) (Fin n → kl l), (∀ g, Geo g → ∀ v ∈ V, (Fl.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
def FermatFibreLocalMatch {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp) (L : Fld)
    (D : Set (Ideal Zb)) (c : Qb) (ρb : Rep n (kl p)) : Prop :=
  ∀ P ∈ D, ∃ (Y : GL (Fin n) (kl p)) (μ : G → (kl p)ˣ), (∀ g ∈ Ine P ⊓ Gal L, μ g = 1) ∧
    ∀ g ∈ loc L P, (red (Fp.R c 0) g).val = Y.val * ((μ g : kl p) • (ρb g).val) * Y⁻¹.val
structure ResidualRepHypotheses (N n p : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)) : Prop where
  hom : IsHom (Gal L) ρb
  sm : Sm (Gal L) ρb
  fix : ∃ (ρ₀ : Rep n (kl p)) (χ : G → (kl p)ˣ), IsHom (Gal L) ρ₀ ∧ (∀ g ∈ Gal L, C.Fix p (ρ₀ g).val) ∧
    ∀ g ∈ Gal L, (ρb g).val = (χ g : kl p) • (ρ₀ g).val
  irr : Irr (Gal L) ρb
  pol : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ Jm : GL (Fin n) (kl p), ∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
    ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (s * g * s⁻¹)).val = Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val
def ResidualMatchingPoint : Prop := ∀ (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld)
  (D : Set (Ideal Zb)) (c : Qb) (ρb : Rep n (kl p)),
  Par N n u → p ≠ l → ¬ p ∣ N → ¬ l ∣ N → p ≡ 1 [MOD N] → l ≡ 1 [MOD N] → ¬ p ≡ 1 [MOD n] → p ≠ 2 →
  BigMonodromyGoursat Fp Fl → Fd L → K0 N n u ≤ L → (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 → IsSplitPlaceSetAwayFromEll p L D → (∀ P ∈ D, (l : Zb) ∉ P) → ResidualRepHypotheses N n p L ρb → (∀ P ∈ D, Irr (loc L P) ρb) →
  (∀ P ∈ D, ∃ e : ℕ, Nat.Coprime e n ∧ ∀ g ∈ Ine P ⊓ Gal L, ρb g ^ e = 1) → FermatFibreLocalMatch Fp L D c ρb →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1) →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L D p l c Fp.R Fl.R ρb Lp τ η η'
def ImageBigOrPrimeToP : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (ι : Ql p ≃+* ℂ) (R : Rep n (Ol p)) (P : Ideal Zb) (e : ℕ),
  n.Prime → n ≠ 2 → n < p → FiniteDimensional ℚ K → IsRep (Gal K) R → TyG ι K P R e → ImageBigOrPrimeToEll K (red R)

def GoursatOfBigMonodromy : Prop := ∀ (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
  (Fl : Fam N n u l jl Jl), Par N n u → ¬ p ≡ 1 [MOD n] →
  (∃ (Xp : GL (Fin n) (kl p)) (Xl : GL (Fin n) (kl l)),
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries p (c • (Xp * Fp.rhob g * Xp⁻¹))) ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl l)ˣ, M.HasFrobeniusFixedEntries l (c • (Xl * Fl.rhob g * Xl⁻¹))) ∧
    (∀ h : GL (Fin n) (kl l), M.HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ g, Geo g ∧ Fl.rhob g = Xl⁻¹ * h * Xl) ∧
    ∀ h : GL (Fin n) (kl p), M.HasFrobeniusFixedEntries p h → ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧
      ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1) → BigMonodromyGoursat Fp Fl
def LocalRepsDifferByTwist : Prop := ∀ (p n : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (ρ₁ ρ₂ : Rep n (kl p)),
  FiniteDimensional ℚ k → P.IsMaximal → (p : Zb) ∉ P → IsHom (loc k P) ρ₁ → IsHom (loc k P) ρ₂ →
  Sm (loc k P) ρ₁ → Sm (loc k P) ρ₂ → Irr (loc k P) ρ₁ → Iso (Ine P ⊓ Gal k) ρ₁ ρ₂ →
  ∃ (μ : G → (kl p)ˣ) (Y : GL (Fin n) (kl p)), IsHom (loc k P) μ ∧ (∀ g ∈ Ine P ⊓ Gal k, μ g = 1) ∧
    ∀ g ∈ loc k P, (ρ₂ g).val = Y.val * ((μ g : kl p) • (ρ₁ g).val) * Y⁻¹.val
end DworkFamily
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DworkFamily.C.InnerActionGeometricSubgroup
variable {n : ℕ} {K : Type} [Field K]

lemma val_smul (c : Kˣ) (A : GL (Fin n) K) : (c • A).val = (c : K) • A.val := rfl

lemma innerAut_eq_of_eq_units_smul (A B : GL (Fin n) K) (c : Kˣ) (h : A.val = (c : K) • B.val) :
    DworkFamily.C.inn A.val = DworkFamily.C.inn B.val := by
  have hA : A = c • B := Units.ext h
  have hinv : A⁻¹ = c⁻¹ • B⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    rw [Units.val_mul, val_smul, h, Units.val_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Units.mul_inv, one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  funext Z
  unfold DworkFamily.C.inn
  rw [← Matrix.coe_units_inv, ← Matrix.coe_units_inv, hinv, val_smul, h, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul]

lemma conj_smul (X R A : GL (Fin n) K) (c : Kˣ) (h : X * R * X⁻¹ = c • A) :
    R.val = (c : K) • (X⁻¹ * A * X).val := by
  have e : R = X⁻¹ * (X * R * X⁻¹) * X := by group
  have e2 := congrArg Units.val e
  rw [h] at e2
  rw [e2, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, val_smul, Matrix.mul_smul,
    Matrix.smul_mul]

lemma transv_rat (q : ℕ) (hq : q ≠ 0) (i j : Fin n) (hij : i ≠ j) (a b : Fin n) :
    (1 + Matrix.single i j 1 : Matrix (Fin n) (Fin n) K) a b ^ q =
      (1 + Matrix.single i j 1 : Matrix (Fin n) (Fin n) K) a b := by
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    simp [Matrix.one_apply_ne hij]
  · have h0 : Matrix.single i j (1 : K) a b = 0 := by
      rw [Matrix.single_apply_of_ne]
      intro h'
      exact h ⟨h'.1.symm, h'.2.symm⟩
    rw [Matrix.add_apply, h0, add_zero]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [Matrix.one_apply_ne hab, hq]

lemma scal_of (q : ℕ) (hq : q ≠ 0) (X : GL (Fin n) K) (Z : Matrix (Fin n) (Fin n) K)
    (H : ∀ h : GL (Fin n) K, DworkFamily.M.HasFrobeniusFixedEntries q h → h.val.det = 1 → ∃ (c : Kˣ) (B : GL (Fin n) K),
      X * B * X⁻¹ = c • h ∧ Z * B.val = B.val * Z) : ∃ a : K, Z = a • 1 := by
  have hXX : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hXX' : X.val * (X⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨W, hW⟩ : ∃ W, W = X.val * Z * (X⁻¹).val := ⟨_, rfl⟩
  have hcomm : Pairwise fun i j => Commute (Matrix.single i j (1 : K)) W := by
    intro i j hij
    have hdet : ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1).det = 1 :=
      Matrix.det_transvection_of_ne i j hij 1
    obtain ⟨c, B, hB, hZ⟩ := H (Matrix.GeneralLinearGroup.mkOfDetNeZero
      ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) (by rw [hdet]; exact one_ne_zero))
      (fun a b => transv_rat q hq i j hij a b) hdet
    have hv : X.val * B.val * (X⁻¹).val =
        (c : K) • ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) := congrArg Units.val hB
    have h1 : (X.val * B.val * (X⁻¹).val) * W = W * (X.val * B.val * (X⁻¹).val) := by
      rw [hW]
      calc X.val * B.val * (X⁻¹).val * (X.val * Z * (X⁻¹).val)
          = X.val * B.val * ((X⁻¹).val * X.val) * Z * (X⁻¹).val := by simp only [mul_assoc]
        _ = X.val * (Z * B.val) * (X⁻¹).val := by rw [hXX, hZ]; simp only [mul_assoc, mul_one]
        _ = X.val * Z * ((X⁻¹).val * X.val) * B.val * (X⁻¹).val := by
            rw [hXX]; simp only [mul_assoc, mul_one]
        _ = X.val * Z * (X⁻¹).val * (X.val * B.val * (X⁻¹).val) := by simp only [mul_assoc]
    rw [hv, Matrix.smul_mul, Matrix.mul_smul] at h1
    have h2 := smul_right_injective (Matrix (Fin n) (Fin n) K) c.ne_zero h1
    rw [add_mul, mul_add, one_mul, mul_one] at h2
    exact add_left_cancel h2
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_single hcomm
  refine ⟨a, ?_⟩
  have e : Z = (X⁻¹).val * W * X.val := by
    rw [hW]
    calc Z = ((X⁻¹).val * X.val) * Z * ((X⁻¹).val * X.val) := by rw [hXX, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hs : W = a • 1 := by
    rw [← ha]; ext x y; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [e, hs, Matrix.mul_smul, Matrix.smul_mul, mul_one, hXX]

lemma irr_of (hn : 2 ≤ n) (q : ℕ) (hq : q ≠ 0) (X : GL (Fin n) K) (V : Submodule K (Fin n → K))
    (H : ∀ h : GL (Fin n) K, DworkFamily.M.HasFrobeniusFixedEntries q h → h.val.det = 1 → ∃ (c : Kˣ) (B : GL (Fin n) K),
      X * B * X⁻¹ = c • h ∧ ∀ v ∈ V, B.val *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have hXX : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin n → K), ∀ w, w ∈ W ↔ (X⁻¹).val *ᵥ w ∈ V :=
    ⟨V.comap (Matrix.mulVecLin (X⁻¹).val), fun w => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]⟩
  have hE : ∀ i j, i ≠ j → ∀ w ∈ W, (Pi.single i (w j) : Fin n → K) ∈ W := by
    intro i j hij w hw
    have hdet : ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1).det = 1 :=
      Matrix.det_transvection_of_ne i j hij 1
    obtain ⟨c, B, hB, hV⟩ := H (Matrix.GeneralLinearGroup.mkOfDetNeZero
      ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) (by rw [hdet]; exact one_ne_zero))
      (fun a b => transv_rat q hq i j hij a b) hdet
    have hv : X.val * B.val * (X⁻¹).val =
        (c : K) • ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) := congrArg Units.val hB
    have h1 := hV _ ((hW w).1 hw)
    have hc : (c : K) ≠ 0 := c.ne_zero
    have e : ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) *ᵥ w =
        (c : K)⁻¹ • (X.val *ᵥ (B.val *ᵥ ((X⁻¹).val *ᵥ w))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hv, Matrix.smul_mulVec, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    have e2 : (X⁻¹).val *ᵥ (((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) *ᵥ w) =
        (c : K)⁻¹ • (B.val *ᵥ ((X⁻¹).val *ᵥ w)) := by
      rw [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec]
    have h2 : ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) *ᵥ w ∈ W := by
      rw [hW, e2]
      exact V.smul_mem _ h1
    have h3 : (Pi.single i (w j) : Fin n → K) =
        ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) *ᵥ w - w := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
      ext a
      by_cases ha : a = i
      · subst ha
        simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
      · simp [Matrix.mulVec, dotProduct, ha, Ne.symm ha]
    rw [h3]
    exact W.sub_mem h2 hw
  by_cases hW0 : W = ⊥
  · left
    rw [eq_bot_iff]
    intro v hv
    have h1 : X.val *ᵥ v ∈ W := by
      rw [hW, Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec]
      exact hv
    rw [hW0, Submodule.mem_bot] at h1
    have h2 : (X⁻¹).val *ᵥ (X.val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec]
    rw [Submodule.mem_bot, ← h2, h1, Matrix.mulVec_zero]
  · right
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
    have hj' : w j ≠ 0 := hj
    have sm : ∀ (k : Fin n) (a : K), (Pi.single k a : Fin n → K) = a • (Pi.single k 1 : Fin n → K) := by
      intro k a
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have hs : ∀ i, i ≠ j → (Pi.single i 1 : Fin n → K) ∈ W := by
      intro i hij
      have h1 := W.smul_mem (w j)⁻¹ (hE i j hij w hw)
      rwa [sm i (w j), smul_smul, inv_mul_cancel₀ hj', one_smul] at h1
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, i ≠ j := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne j
    have hall : ∀ k, (Pi.single k 1 : Fin n → K) ∈ W := by
      intro k
      by_cases hk : k = j
      · subst hk
        have h1 := hE k i₀ hi₀.symm _ (hs i₀ hi₀)
        rwa [Pi.single_eq_same] at h1
      · exact hs k hk
    have hT : ∀ x, x ∈ W := by
      intro x
      rw [← Finset.univ_sum_single x]
      refine W.sum_mem fun k _ => ?_
      rw [sm]
      exact W.smul_mem _ (hall k)
    rw [eq_top_iff]
    intro v _
    have h1 := (hW (X.val *ᵥ v)).1 (hT _)
    rwa [Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec] at h1

end DworkFamily.C.InnerActionGeometricSubgroup

namespace DworkFamily
open DworkFamily.C.InnerActionGeometricSubgroup

lemma C.InnerActionGeometricSubgroup.geo_inG0 {N n u : ℕ} (hP : Par N n u) (g : GK) (hg : Geo g) : ScalesParameterByRootOfUnity N n u g := by
  refine ⟨1, 1, 1, hg.1, ⟨0, hP.np.pos, by simp⟩, ?_, one_pow _, ?_⟩
  · intro z _
    have : (1 : ZMod N).val = 1 := ZMod.val_one'' (by have := hP.three; omega)
    rw [this, pow_one]
    rfl
  · rw [hg.2]
    simp [kc]

lemma C.InnerActionGeometricSubgroup.geo_mul {g h : GK} (hg : Geo g) (hh : Geo h) : Geo (g * h) := by
  refine ⟨fun x => ?_, ?_⟩
  · show g (h (kc x)) = _
    rw [hh.1 x]
    exact hg.1 _
  · show g (h tt) = tt
    rw [hh.2, hg.2]

lemma C.InnerActionGeometricSubgroup.geo_inv {g : GK} (hg : Geo g) : Geo g⁻¹ := by
  refine ⟨fun x => ?_, ?_⟩
  · have e : g (kc x) = kc x := hg.1 x
    show g.symm (kc x) = _
    rw [RingEquiv.symm_apply_eq, show ((1 : G) x) = x from rfl, e]
  · show g.symm tt = tt
    rw [RingEquiv.symm_apply_eq, hg.2]

theorem goursat_of_big_monodromy : DworkFamily.GoursatOfBigMonodromy := by
  intro N n u p l _ _ jp jl Jp Jl Fp Fl hP _ hBig
  obtain ⟨Xp, Xl, h1, -, h3, h4⟩ := hBig
  have hfix : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix p ((μ : kl p) • ((Xp⁻¹)⁻¹.val * (Fp.rhob g).val * (Xp⁻¹).val)) := by
    intro g hg
    obtain ⟨c, hc⟩ := h1 g hg
    refine ⟨c, ?_⟩
    rw [inv_inv]
    exact fun i j => hc i j
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  refine ⟨⟨Xp⁻¹, hfix⟩, ⟨Xp⁻¹, hfix, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA _
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h4 A (fun i j => hA i j)
    refine ⟨g, hg, ?_⟩
    have := innerAut_eq_of_eq_units_smul (Fp.rhob g) (Xp⁻¹ * A * (Xp⁻¹)⁻¹) c (by
      rw [inv_inv]; exact conj_smul Xp _ A c hc)
    exact this
  · intro g₁ g₂ hg₁ hg₂
    have hw : Geo (g₁ * g₂⁻¹) := C.InnerActionGeometricSubgroup.geo_mul hg₁ (C.InnerActionGeometricSubgroup.geo_inv hg₂)
    have i₂ := C.InnerActionGeometricSubgroup.geo_inG0 hP g₂ hg₂
    have iw := C.InnerActionGeometricSubgroup.geo_inG0 hP _ hw
    obtain ⟨c, hc⟩ := h1 _ iw
    obtain ⟨g', hg', ⟨c₂, hc₂⟩, c', hc'⟩ := h4 _ hc
    have i' := C.InnerActionGeometricSubgroup.geo_inG0 hP g' hg'
    refine ⟨g' * g₂, C.InnerActionGeometricSubgroup.geo_mul hg' hg₂, ?_, ?_⟩
    · have e1 : Fp.rhob g₁ = Fp.rhob (g₁ * g₂⁻¹) * Fp.rhob g₂ := by
        rw [← Fp.mul _ _ iw i₂, inv_mul_cancel_right]
      have e2 := conj_smul Xp _ _ c₂ hc₂
      have e3 : (Xp⁻¹ * (c • (Xp * Fp.rhob (g₁ * g₂⁻¹) * Xp⁻¹)) * Xp).val =
          (c : kl p) • (Fp.rhob (g₁ * g₂⁻¹)).val := by
        rw [Units.val_mul, Units.val_mul, val_smul, Units.val_mul, Units.val_mul, Matrix.mul_smul,
          Matrix.smul_mul]
        congr 1
        have hx : (Xp⁻¹).val * Xp.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc (Xp⁻¹).val * (Xp.val * (Fp.rhob (g₁ * g₂⁻¹)).val * (Xp⁻¹).val) * Xp.val
            = ((Xp⁻¹).val * Xp.val) * (Fp.rhob (g₁ * g₂⁻¹)).val * ((Xp⁻¹).val * Xp.val) := by
              simp only [mul_assoc]
          _ = _ := by rw [hx, one_mul, mul_one]
      apply innerAut_eq_of_eq_units_smul _ _ (c₂ * c)
      rw [Fp.mul _ _ i' i₂, e1, Units.val_mul, Units.val_mul, e2, e3, smul_smul, Matrix.smul_mul,
        Units.val_mul]
    · apply innerAut_eq_of_eq_units_smul _ _ c'
      rw [Fl.mul _ _ (C.InnerActionGeometricSubgroup.geo_inG0 hP g' hg') (C.InnerActionGeometricSubgroup.geo_inG0 hP g₂ hg₂), hc', Units.val_mul,
        val_smul, Units.val_one, Matrix.smul_mul, one_mul]
  · intro Z hZ
    refine C.InnerActionGeometricSubgroup.scal_of p hp0 Xp Z fun h hr _ => ?_
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h4 h hr
    exact ⟨c, Fp.rhob g, hc, hZ g hg⟩
  · intro Z hZ
    refine C.InnerActionGeometricSubgroup.scal_of l hl0 Xl Z fun h hr hd => ?_
    obtain ⟨g, hg, hh⟩ := h3 h hr hd
    refine ⟨1, Fl.rhob g, ?_, hZ g hg⟩
    rw [hh, one_smul]
    group
  · intro V hV
    refine irr_of hP.np.two_le p hp0 Xp V fun h hr _ => ?_
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h4 h hr
    exact ⟨c, Fp.rhob g, hc, hV g hg⟩
  · intro V hV
    refine irr_of hP.np.two_le l hl0 Xl V fun h hr hd => ?_
    obtain ⟨g, hg, hh⟩ := h3 h hr hd
    refine ⟨1, Fl.rhob g, ?_, hV g hg⟩
    rw [hh, one_smul]
    group

end DworkFamily

end
end
section

namespace DworkFamily
theorem im0 : DworkFamily.ImageBigOrPrimeToP := by
  intro p n _ K ι R P e hn n2 np fd hr hTy
  rcases PolarisedDeformation.ha2.bigImage_or_monomial fd hr hn n2 hTy with B | ⟨Y, hY⟩
  · exact .inl (PolarisedDeformation.ha2.big_down hr hn n2 hTy B)
  · exact .inr (PolarisedDeformation.ha.finite_prime_to_ell_image_of_monomial fd hr np hY)
end DworkFamily
end
