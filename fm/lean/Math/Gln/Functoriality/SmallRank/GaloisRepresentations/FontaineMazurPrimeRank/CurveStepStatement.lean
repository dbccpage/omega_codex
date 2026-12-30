import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.LiftingStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.DescentStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

def HasBigProjectiveRationalImage {n : ℕ} (p : ℕ) [Fact p.Prime] (K : Fld) (ρb : Rep n (kl p)) : Prop :=
  ∃ Y : GL (Fin n) (kl p), (∀ g ∈ Gal K, ∃ μ : (kl p)ˣ, C.Fix p (μ • (Y⁻¹ * ρb g * Y)).val) ∧
    ∀ A : GL (Fin n) (kl p), C.Fix p A.val → A.val.det = 1 →
      ∃ g ∈ Gal K ⊓ Gal (cyc p), ∃ μ : (kl p)ˣ, (ρb g).val = μ • (Y * A * Y⁻¹).val

def FontaineMazurBigImage : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)), C < p → ¬ p ≡ 1 [MOD n] →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) → HasBigProjectiveRationalImage p F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.W0 π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r

def DisjointOfFrobeniusCosets : Prop := ∀ (L Lp Y : Fld), FiniteDimensional ℚ Y → GalOver ⊥ Y → L ≤ Y →
  (∀ g ∈ Gal L, ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ Dec P ⊓ Gal (kp L) ≤ Gal L ∧
    loc (kp L) P ≤ Gal Lp ∧ IsFrob L P φ ∧ φ⁻¹ * g ∈ Gal Y) → LinearlyDisjointFromGalois L (Lp ⊔ L) Y

def BigImageDisjointExtension : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) (R : Rep n (Ol l)), Fd K → IsRep (Gal K) R → Big K (red R) →
  ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver ⊥ X ∧ K ≤ X ∧ ∀ X' K', X ≤ X' → K ≤ K' → LinearlyDisjointFromGalois K K' X' →
    Big K' (red R)

def IrreducibleOfResiduallyIrreducible : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) (R : Rep n (Ol l)), IsRep (Gal K) R → Big K (red R) →
  Irr (Gal K) (gen R)

def AdequateOfCoprimeOrder : Prop := ∀ (l n : ℕ) [Fact l.Prime] (H : Subgroup (GL (Fin n) (kl l))), Finite H → ¬ l ∣ Nat.card H →
  n + 1 < l → (∀ V : Submodule (kl l) (Fin n → kl l), (∀ h ∈ H, ∀ v ∈ V, (h : GL (Fin n) (kl l)).val *ᵥ v ∈ V) →
    V = ⊥ ∨ V = ⊤) → Adequate (H : Set (GL (Fin n) (kl l)))

def ResidualMatchBigImage : Prop := ∀ (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (ρb : Rep n (kl p)) (Y : Fld),
  Par N n u → p ≠ l → ¬ p ∣ N → ¬ l ∣ N → p ≡ 1 [MOD N] → l ≡ 1 [MOD N] → ¬ p ≡ 1 [MOD n] → p ≠ 2 →
  BigMonodromyGoursat Fp Fl → Fd L → K0 N n u ≤ L → (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 → ResidualRepHypotheses N n p L ρb → HasBigProjectiveRationalImage p L ρb →
  (∃ g ∈ Gal L, ¬ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1) →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → L ≤ Y →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y
structure BigMonodromyGoursatFq {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (q : ℕ) : Prop where
  rat : ∃ Y : GL (Fin n) (kl p), ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix q ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))
  sl : ∃ Y : GL (Fin n) (kl p), (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix q ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))) ∧
    ∀ A : GL (Fin n) (kl p), C.Fix q A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)
  goursat_joint_surjective : ∀ g₁ g₂, Geo g₁ → Geo g₂ → ∃ h, Geo h ∧ C.inn (Fp.rhob h).val = C.inn (Fp.rhob g₁).val ∧
    C.inn (Fl.rhob h).val = C.inn (Fl.rhob g₂).val
  irreducible_mod_p : ∀ M : Matrix (Fin n) (Fin n) (kl p), (∀ g, Geo g → M * (Fp.rhob g).val = (Fp.rhob g).val * M) →
    ∃ a : kl p, M = a • 1
  irreducible_mod_l : ∀ M : Matrix (Fin n) (Fin n) (kl l), (∀ g, Geo g → M * (Fl.rhob g).val = (Fl.rhob g).val * M) →
    ∃ a : kl l, M = a • 1
  residual_irreducible_at_p : ∀ V : Submodule (kl p) (Fin n → kl p), (∀ g, Geo g → ∀ v ∈ V, (Fp.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
  residual_irreducible_at_ell : ∀ V : Submodule (kl l) (Fin n → kl l), (∀ g, Geo g → ∀ v ∈ V, (Fl.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤

def ResidualMatchFq : Prop := ∀ (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (ρb : Rep n (kl p)) (Y : Fld),
  Par N n u → p ≠ l → ¬ p ∣ N → ¬ l ∣ N → p ^ f ≡ 1 [MOD N] → l ≡ 1 [MOD N] → ¬ p ^ f ≡ 1 [MOD n] → p ≠ 2 →
  (∃ f', f' ∣ f ∧ 0 < f' ∧ BigMonodromyGoursatFq Fp Fl (p ^ f')) → Fd L → K0 N n u ≤ L →
  (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 → ResidualRepHypotheses N n p L ρb → HasBigProjectiveRationalImage p L ρb →
  (∃ g ∈ Gal L, g ∉ Gal (cyc N)) → n < p →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1) →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → L ≤ Y →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y
def GoursatOfBigMonodromyFq : Prop := ∀ (N n u p f' l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
  (Fl : Fam N n u l jl Jl), Par N n u → 0 < f' → ¬ p ^ f' ≡ 1 [MOD n] →
  (∃ (Xp : GL (Fin n) (kl p)) (Xl : GL (Fin n) (kl l)),
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl l)ˣ, M.HasFrobeniusFixedEntries l (c • (Xl * Fl.rhob g * Xl⁻¹))) ∧
    (∀ h : GL (Fin n) (kl l), M.HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ g, Geo g ∧ Fl.rhob g = Xl⁻¹ * h * Xl) ∧
    ∀ h : GL (Fin n) (kl p), M.HasFrobeniusFixedEntries (p ^ f') h →
      (∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = h.val.det) →
      ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧ ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1) →
  BigMonodromyGoursatFq Fp Fl (p ^ f')
def AuxiliaryPrimeChoice₂ : Prop := ∀ n p B : ℕ, n.Prime → n ≠ 2 → p.Prime → p ≠ n → ¬ p ≡ 1 [MOD n] → ∃ e : ℕ, e.Prime ∧ B < e ∧
  e ≡ 1 [MOD n] ∧ e ≠ p ∧ Nat.Coprime (orderOf (p : ZMod e)) (2 * n * (n - 1))
end DworkFamily.F
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DworkFamily.F

theorem irreducible_of_residually_irreducible : DworkFamily.F.IrreducibleOfResiduallyIrreducible := fun l n _ K R _ hB =>
  TensorProductLifting.irr_gen fun V hV => hB.1 V fun h hh v hv => hV h hh.1 v hv

end DworkFamily.F

end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DworkFamily.F.RationalDeterminant
variable {n : ℕ} {K : Type} [Field K]

lemma nth_root (q : ℕ) (hq0 : 0 < q) (hn : n.Prime) (hq : ¬ q ≡ 1 [MOD n]) (d : K) (hd0 : d ≠ 0)
    (hd : d ^ q = d) : ∃ a : K, a ^ q = a ∧ a ^ n = d := by
  have hdvd : ¬ n ∣ q - 1 := fun h => hq ((Nat.modEq_iff_dvd' hq0).2 h).symm
  have hcop : Nat.Coprime n (q - 1) := (Nat.Prime.coprime_iff_not_dvd hn).2 hdvd
  have hb := Nat.gcd_eq_gcd_ab n (q - 1)
  rw [hcop.gcd_eq_one] at hb
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ, (1 : ℤ) = n * x + ((q - 1 : ℕ) : ℤ) * y := ⟨_, _, by exact_mod_cast hb⟩
  have h1 : d ^ (q - 1) = 1 := by
    have : d ^ (q - 1) * d = 1 * d := by rw [← pow_succ, Nat.sub_add_cancel hq0, hd, one_mul]
    exact mul_right_cancel₀ hd0 this
  refine ⟨d ^ x, ?_, ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hd]
  · have e : d ^ (1 : ℤ) = (d ^ x) ^ n * (d ^ (q - 1)) ^ y := by
      rw [hxy, zpow_add₀ hd0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      congr 1
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (d ^ x), ← zpow_mul, mul_comm]
    rw [h1, one_zpow, mul_one, zpow_one] at e
    exact e.symm

lemma det_rat (p f : ℕ) [Fact p.Prime] [CharP K p] (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, A i j ^ (p ^ f) = A i j) : A.det ^ (p ^ f) = A.det := by
  have : ExpChar K p := ExpChar.prime Fact.out
  have e := RingHom.map_det (iterateFrobenius K p f) A
  rw [iterateFrobenius_def] at e
  rw [e]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, iterateFrobenius_def, h i j]

end DworkFamily.F.RationalDeterminant

namespace DworkFamily.F
open PolarisedDeformation DworkFamily DworkFamily.C.InnerActionGeometricSubgroup DworkFamily.F.RationalDeterminant

theorem goursat_of_big_monodromy_Fq : DworkFamily.F.GoursatOfBigMonodromyFq := by
  intro N n u p f' l _ _ jp jl Jp Jl Fp Fl hP hf hnq hBig
  obtain ⟨Xp, Xl, h1, -, h3, h4₀⟩ := hBig
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq0 : p ^ f' ≠ 0 := pow_ne_zero _ hp0
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have h4 : ∀ h : GL (Fin n) (kl p), M.HasFrobeniusFixedEntries (p ^ f') h →
      ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧
        ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1 := by
    intro h hr
    refine h4₀ h hr (nth_root _ (Nat.pos_of_ne_zero hq0) hP.np hnq _ ?_
      (det_rat p f' h.val fun i j => hr i j))
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
  have hfix : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f') ((μ : kl p) • ((Xp⁻¹)⁻¹.val * (Fp.rhob g).val * (Xp⁻¹).val)) := by
    intro g hg
    obtain ⟨c, hc⟩ := h1 g hg
    refine ⟨c, ?_⟩
    rw [inv_inv]
    exact fun i j => hc i j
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
    refine C.InnerActionGeometricSubgroup.scal_of (p ^ f') hq0 Xp Z fun h hr _ => ?_
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h4 h hr
    exact ⟨c, Fp.rhob g, hc, hZ g hg⟩
  · intro Z hZ
    refine C.InnerActionGeometricSubgroup.scal_of l hl0 Xl Z fun h hr hd => ?_
    obtain ⟨g, hg, hh⟩ := h3 h hr hd
    refine ⟨1, Fl.rhob g, ?_, hZ g hg⟩
    rw [hh, one_smul]
    group
  · intro V hV
    refine irr_of hP.np.two_le (p ^ f') hq0 Xp V fun h hr _ => ?_
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h4 h hr
    exact ⟨c, Fp.rhob g, hc, hV g hg⟩
  · intro V hV
    refine irr_of hP.np.two_le l hl0 Xl V fun h hr hd => ?_
    obtain ⟨g, hg, hh⟩ := h3 h hr hd
    refine ⟨1, Fl.rhob g, ?_, hV g hg⟩
    rw [hh, one_smul]
    group

end DworkFamily.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.Fr
open PolarisedDeformation DworkFamily DworkFamily.F

def ResidualMatchNonCyclotomic : Prop := ∀ (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (ρb : Rep n (kl p)) (Y : Fld),
  Par N n u → p ≠ l → ¬ p ∣ N → ¬ l ∣ N → p ^ f ≡ 1 [MOD N] → l ≡ 1 [MOD N] → ¬ p ^ f ≡ 1 [MOD n] → p ≠ 2 → n < p →
  (∃ f', f' ∣ f ∧ 0 < f' ∧ BigMonodromyGoursatFq Fp Fl (p ^ f')) → Fd L → K0 N n u ≤ L →
  (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 → ResidualRepHypotheses N n p L ρb → HasBigProjectiveRationalImage p L ρb →
  (∃ g ∈ Gal L, g ∉ Gal (cyc N)) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1) →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → L ≤ Y →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y
end DworkFamily.F.Fr
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation

noncomputable section
namespace DworkFamily.F

theorem disjointOfFrobeniusCosets_holds : DisjointOfFrobeniusCosets := by
  intro L Lp Y hY _ hLY h g hg
  have : FiniteDimensional ℚ Y := hY
  have : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hLY).toLinearMap
      (IntermediateField.inclusion hLY).injective
  have : NumberField L := ⟨⟩
  obtain ⟨P, φ, hP, -, hloc, hF, hφ⟩ := h g hg
  have := hP
  have hk : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
  exact ⟨φ, mem_Gal_sup.2 ⟨hloc ⟨frob_Dec hF, hk hF.1⟩, hF.1⟩, hφ⟩

end DworkFamily.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

theorem bigl : DworkFamily.F.BigImageDisjointExtension := by
  intro l n _ K R hK hR hB
  obtain ⟨X, fX, gX, hKX, -, -, h⟩ := PolarisedDeformation.H.imUp l n K R hK hR
  refine ⟨X, fX, gX, hKX, fun X' K' hX hKK hd => ?_⟩
  obtain ⟨e, -, hi⟩ := h X' K' hX hKK hd
  obtain ⟨b1, b2, b3⟩ := hB
  exact ⟨hi b1, e ▸ b2, fun h2 z hz => hKK (b3 h2 z hz)⟩

end DworkFamily.F

end
end
