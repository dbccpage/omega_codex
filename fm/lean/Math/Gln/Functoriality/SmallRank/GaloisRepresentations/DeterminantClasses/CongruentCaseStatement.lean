import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.NoncongruentCaseStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F

def ModulusChoiceCongruent : Prop := ∀ n p a B : ℕ, n.Prime → n ≠ 2 → p.Prime → p ≠ n → p ≠ 2 → 0 < a → p ^ a ≡ 1 [MOD n] →
  ∃ e e3 u : ℕ, e.Prime ∧ e3.Prime ∧ B < e ∧ B < e3 ∧ e ≠ e3 ∧ e ≠ p ∧ e3 ≠ p ∧ Par (e * e3) n u ∧
    orderOf (u : ZMod e) = n ∧ ¬ n ∣ e * e3 ∧
    (∀ i j : ℕ, (p : ZMod e) ^ i * (u : ZMod e) ^ j ≠ -1) ∧
    (∀ i j : ℕ, (p : ZMod e) ^ i = (u : ZMod e) ^ j → (p : ZMod e) ^ i = 1) ∧
    (∀ i j : ℕ, (p : ZMod (e * e3)) ^ i = (u : ZMod (e * e3)) ^ j → (p : ZMod (e * e3)) ^ i = 1) ∧
    n * a ∣ orderOf (p : ZMod (e * e3))

def RationalRepDetClassTrivial : Prop := ∀ (N n p a f : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)), n.Prime → 0 < a → a ∣ f →
  n ∣ f / a → ResidualRepHypothesesFq N n p (p ^ a) L ρb → ∀ g ∈ Gal L, PSq (p ^ f) (ρb g)

def FamilyDetClassTrivial : Prop := ∀ (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld),
  Par N n u → ¬ p ∣ N → ¬ n ∣ N → 0 < f → p ^ f ≡ 1 [MOD N] → n < p → BigMonodromyGoursatFq Fp Fl (p ^ f) →
  FiniteDimensional ℚ L → K0 N n u ≤ L → PolarisedDeformation.CM (PolarisedDeformation.kp L) L →
  (∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) → FamSq Fp (p ^ f) L

structure ResHc (N n u p f a l : ℕ) [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (ρb : Rep n (kl p)) (Y : Fld) : Prop where
  par : Par N n u
  pl : p ≠ l
  pN : ¬ p ∣ N
  lN : ¬ l ∣ N
  pf : p ^ f ≡ 1 [MOD N]
  l1 : l ≡ 1 [MOD N]
  p2 : p ≠ 2
  np : n < p
  a0 : 0 < a
  af : a ∣ f
  rank_dvd_div : n ∣ f / a
  fd : Fd L
  k0 : K0 N n u ≤ L
  om : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)
  const_mem_plusField : c ∈ kp L
  c0 : c ≠ 0
  rho : ResidualRepHypothesesFq N n p (p ^ a) L ρb
  atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1
  fY : FiniteDimensional ℚ Y
  gY : GalOver ⊥ Y
  lY : L ≤ Y

def FontaineMazurCongruentCase : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (a : ℕ), C < p → 0 < a →
  p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.W0 π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r

def InitialDataCongruent : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (a : ℕ) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), n.Prime → n ≠ 2 → p ≠ 2 → p ≠ n → n < p → C < p →
  0 < a → p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) →
  ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ →
    ∃ (L : Fld) (_ : NumberField L) (e e3 f u l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ)
      (hpar : Par (e * e3) n u) (hp : ¬ p ∣ e * e3) (hl : ¬ l ∣ e * e3) (c : Qb) (X : GL (Fin n) (Ol p))
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld),
      FieldTower₃ Q.k L ∧ C < l ∧ Cl (e * e3) < l ∧ p ^ (f * n ^ 2) < l ∧ 0 < f ∧ f = orderOf (p : ZMod (e * e3)) ∧
      e.Prime ∧ e3.Prime ∧ PolarisedDeformation.PrimeOrderBound n < e ∧ orderOf (u : ZMod e) = n ∧ ¬ n ∣ e * e3 ∧
      (∀ i j : ℕ, (p : ZMod e) ^ i * (u : ZMod e) ^ j ≠ -1) ∧
      (∀ i j : ℕ, (p : ZMod e) ^ i = (u : ZMod e) ^ j → (p : ZMod e) ^ i = 1) ∧
      (∀ i j : ℕ, (p : ZMod (e * e3)) ^ i = (u : ZMod (e * e3)) ^ j → (p : ZMod (e * e3)) ^ i = 1) ∧
      PolarisedDeformation.CM (PolarisedDeformation.kp L) L ∧
      ResHc (e * e3) n u p f a l (Fm p (jOf ιp φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) L c
        (red (TensorProductLifting.tw (cj X r) ψp)) Y ∧
      PrimeSwitchHypotheses (e * e3) n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) (Cl (e * e3)) L c (cj X r)
        ψp ψl D₀ e ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r
end DworkFamily.Q
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F

def GeometricDetClassTrivial : Prop := ∀ (N n u p f' : ℕ) [Fact p.Prime] (jp : Qb →+* Ql p) (Jp : Jac p jp) (Fp : Fam N n u p jp Jp)
  (Xp : GL (Fin n) (kl p)), Par N n u → ¬ p ∣ N → ¬ n ∣ N → n < p → 0 < f' → p ^ f' ≡ 1 [MOD N] →
  (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) →
  ∀ g, Geo g → ∀ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹)) →
    ∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = (c • (Xp * Fp.rhob g * Xp⁻¹)).val.det

def FontaineMazurCongruentReduction : Prop := DworkFamilyAndJacobiCharsExist → BigMonodromyGoursatFormFq → GoursatStructureCongruent → GeometricDetClassTrivial → ResidualRealisationCongruent → SWc → GaloisAutomorphicDescent → DescTC → BiquadraticCMDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → ResidueCardCongruentOne →
  RationalRepDetClassTrivial → FamilyDetClassTrivial → InitialDataCongruent → FontaineMazurCongruentCase

def ResidualTraceFiniteField : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) (r : Rep n (Ol p)), FiniteDimensional ℚ F →
  IsRep (Gal F) r → ∃ a : ℕ, 0 < a ∧ ∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace

def FontaineMazurOfTwoCases : Prop := FontaineMazurIncongruentCase → FontaineMazurCongruentCase → ResidualTraceFiniteField → DworkFamily.FontaineMazurPrimeRank₂
end DworkFamily.Q
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
namespace FrobeniusFixedDeterminant
open PolarisedDeformation DworkFamily DworkFamily.F

theorem pow_fix {K : Type*} [Monoid K] (A m : ℕ) (x : K) (h : x ^ A = x) : x ^ (A ^ m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, h]

theorem det_fix {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} (a : ℕ)
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, M i j ^ (p ^ a) = M i j) : M.det ^ (p ^ a) = M.det := by
  have : ExpChar K p := ExpChar.prime Fact.out
  have e : (iterateFrobenius K p a).mapMatrix M = M := by
    ext i j
    simp [iterateFrobenius_def, h i j]
  have hd := RingHom.map_det (iterateFrobenius K p a) M
  rw [e, iterateFrobenius_def] at hd
  exact hd
end FrobeniusFixedDeterminant

open PolarisedDeformation DworkFamily DworkFamily.F in
theorem rational_rep_detClass_trivial : RationalRepDetClassTrivial := by
  intro N n p a f _ L ρb hn ha haf hnf hR g hg
  have hc : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  obtain ⟨ρ₀, χ, -, hfix, heq⟩ := hR.fix
  have hμ : (((χ g)⁻¹ : (kl p)ˣ) : kl p) • (ρb g).val = (ρ₀ g).val := by
    rw [heq g hg, smul_smul, Units.inv_mul, one_smul]
  obtain ⟨m, rfl⟩ := haf
  have hF : ∀ x : kl p, x ^ (p ^ a) = x → x ^ (p ^ (a * m)) = x := fun x hx => by
    rw [pow_mul]
    exact FrobeniusFixedDeterminant.pow_fix _ _ x hx
  have hdet : (ρ₀ g).val.det ^ (p ^ a) = (ρ₀ g).val.det :=
    FrobeniusFixedDeterminant.det_fix p a _ (hfix g hg)
  have h0 : (ρ₀ g).val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (ρ₀ g).isUnit).ne_zero
  obtain ⟨y, hy, hyn⟩ := subfield_unit_isNthPower n p a (a * m) _ hn ha (Dvd.intro _ rfl) h0 hdet (Or.inl hnf)
  refine ⟨(χ g)⁻¹, ?_, y, hy, ?_⟩
  · rw [hμ]
    exact fun i j => hF _ (hfix g hg i j)
  · rw [hμ, hyn]
end DworkFamily.Q

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F

theorem fontaineMazur_of_two_cases : FontaineMazurOfTwoCases := by
  intro h1 h2 hfin n hn hn2
  obtain ⟨C1, hC1⟩ := h1 n hn hn2
  obtain ⟨C2, hC2⟩ := h2 n hn hn2
  refine ⟨max C1 C2, ?_⟩
  intro p _ F _ _ ι r hC hrep polarization_condition hun hin hcr norms_le_uniformBound
  obtain ⟨a, ha, htr⟩ := hfin n p F r (inferInstance) hrep
  by_cases hm : p ^ a ≡ 1 [MOD n]
  · exact hC2 p F ι r a (lt_of_le_of_lt (le_max_right _ _) hC) ha hm htr hrep polarization_condition hun hin hcr norms_le_uniformBound
  · exact hC1 p F ι r a (lt_of_le_of_lt (le_max_left _ _) hC) ha hm htr hrep polarization_condition hun hin hcr norms_le_uniformBound
end DworkFamily.Q

end
end
