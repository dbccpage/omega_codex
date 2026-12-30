import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F

def PSq {n : ℕ} {K : Type} [Field K] (q : ℕ) (M : GL (Fin n) K) : Prop :=
  ∃ μ : Kˣ, C.Fix q ((μ : K) • M.val) ∧ ∃ x : K, x ^ q = x ∧ x ^ n = ((μ : K) • M.val).det

def FamSq {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp) (q : ℕ)
    (L : Fld) : Prop :=
  ∃ Y : GL (Fin n) (kl p), (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix q ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))) ∧
    (∀ A : GL (Fin n) (kl p), C.Fix q A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)) ∧
    ∀ g σ, Over g σ → σ ∈ Gal L → ScalesParameterByRootOfUnity N n u g → ∃ k, Geo k ∧ PSq q (Y⁻¹ * Fp.rhob g * (Fp.rhob k)⁻¹ * Y)

def ResidualRealisationCongruent : Prop := ∀ (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (ρb : Rep n (kl p)) (Y : Fld),
  Par N n u → ¬ p ∣ N → ¬ l ∣ N → l ≡ 1 [MOD N] → p ≠ 2 → n < p →
  (∃ f', f' ∣ f ∧ 0 < f' ∧ BigMonodromyGoursatFq Fp Fl (p ^ f') ∧ ResidualRepHypothesesFq N n p (p ^ f') L ρb ∧
    (∀ g ∈ Gal L, PSq (p ^ f') (ρb g)) ∧ FamSq Fp (p ^ f') L) → Fd L → K0 N n u ≤ L →
  (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1) →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → L ≤ Y →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y
end DworkFamily.Q
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F

def GoursatStructureCongruent : Prop := ∀ (N n u p f' l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
  (Fl : Fam N n u l jl Jl), Par N n u → 0 < f' →
  (∃ (Xp : GL (Fin n) (kl p)) (Xl : GL (Fin n) (kl l)),
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl l)ˣ, M.HasFrobeniusFixedEntries l (c • (Xl * Fl.rhob g * Xl⁻¹))) ∧
    (∀ h : GL (Fin n) (kl l), M.HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ g, Geo g ∧ Fl.rhob g = Xl⁻¹ * h * Xl) ∧
    (∀ h : GL (Fin n) (kl p), M.HasFrobeniusFixedEntries (p ^ f') h →
      (∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = h.val.det) →
      ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧ ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1) ∧
    ∀ g, Geo g → ∀ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹)) →
      ∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = (c • (Xp * Fp.rhob g * Xp⁻¹)).val.det) →
  BigMonodromyGoursatFq Fp Fl (p ^ f')

open DworkFamily.C.InnerActionGeometricSubgroup DworkFamily.F.RationalDeterminant in
theorem goursat_structure_congruent : GoursatStructureCongruent := by
  intro N n u p f' l _ _ jp jl Jp Jl Fp Fl hP hf hBig
  obtain ⟨Xp, Xl, h1, -, h3, h4, hG⟩ := hBig
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq0 : p ^ f' ≠ 0 := pow_ne_zero _ hp0
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have h41 : ∀ h : GL (Fin n) (kl p), M.HasFrobeniusFixedEntries (p ^ f') h → h.val.det = 1 →
      ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧
        ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1 :=
    fun h hr hd => h4 h hr ⟨1, by simp, by simp [hd]⟩
  have hfix : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f') ((μ : kl p) • ((Xp⁻¹)⁻¹.val * (Fp.rhob g).val * (Xp⁻¹).val)) := by
    intro g hg
    obtain ⟨c, hc⟩ := h1 g hg
    refine ⟨c, ?_⟩
    rw [inv_inv]
    exact fun i j => hc i j
  refine ⟨⟨Xp⁻¹, hfix⟩, ⟨Xp⁻¹, hfix, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA hd
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h41 A (fun i j => hA i j) hd
    refine ⟨g, hg, ?_⟩
    have := innerAut_eq_of_eq_units_smul (Fp.rhob g) (Xp⁻¹ * A * (Xp⁻¹)⁻¹) c (by
      rw [inv_inv]; exact conj_smul Xp _ A c hc)
    exact this
  · intro g₁ g₂ hg₁ hg₂
    have hw : Geo (g₁ * g₂⁻¹) := C.InnerActionGeometricSubgroup.geo_mul hg₁ (C.InnerActionGeometricSubgroup.geo_inv hg₂)
    have i₂ := C.InnerActionGeometricSubgroup.geo_inG0 hP g₂ hg₂
    have iw := C.InnerActionGeometricSubgroup.geo_inG0 hP _ hw
    obtain ⟨c, hc⟩ := h1 _ iw
    obtain ⟨g', hg', ⟨c₂, hc₂⟩, c', hc'⟩ := h4 _ hc (hG _ hw c hc)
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
    refine C.InnerActionGeometricSubgroup.scal_of (p ^ f') hq0 Xp Z fun h hr hd => ?_
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h41 h hr hd
    exact ⟨c, Fp.rhob g, hc, hZ g hg⟩
  · intro Z hZ
    refine C.InnerActionGeometricSubgroup.scal_of l hl0 Xl Z fun h hr hd => ?_
    obtain ⟨g, hg, hh⟩ := h3 h hr hd
    refine ⟨1, Fl.rhob g, ?_, hZ g hg⟩
    rw [hh, one_smul]
    group
  · intro V hV
    refine irr_of hP.np.two_le (p ^ f') hq0 Xp V fun h hr hd => ?_
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h41 h hr hd
    exact ⟨c, Fp.rhob g, hc, hV g hg⟩
  · intro V hV
    refine irr_of hP.np.two_le l hl0 Xl V fun h hr hd => ?_
    obtain ⟨g, hg, hh⟩ := h3 h hr hd
    refine ⟨1, Fl.rhob g, ?_, hV g hg⟩
    rw [hh, one_smul]
    group
end DworkFamily.Q

end
end
