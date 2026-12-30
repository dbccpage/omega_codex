import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingSteps
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.AuxiliaryField
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.OrdinaryShape
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open TotallyRealModularity (pl IsEllipticCurveGaloisRep)
noncomputable section
namespace ModularityOverCMFields.EigenvaluePowerCongruence
open ModularityOverCMFields.Z

theorem many_mono {p p' : ∀ (_ l : ℕ) [Fact l.Prime], Prop} (h : ∀ (n l : ℕ) [Fact l.Prime], p n l → p' n l)
    (m : Many p) : Many p' := by
  obtain ⟨N, b₀, B, fN, gN, H⟩ := m
  refine ⟨N, b₀, B, fN, gN, fun n hn hb c => ?_⟩
  obtain ⟨b, hb'⟩ := H n hn hb c
  exact ⟨b, fun l _ h1 h2 h3 => h n l (hb' l h1 h2 h3)⟩

theorem ex_off (gm : TotallyRealModularity.GoodModelsExist) {K : Fld} [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ T : Finset ℕ, ∀ P' : Ideal Zb, P'.IsMaximal → Off T P' → IsGoodAtConjugatePlaces W P' := by
  obtain ⟨B, hB⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_good gm W
  exact ⟨B, fun P' hP hO g hg => ⟨LiftingChainCMField.isMaximal_galois_smul₂ g hP, hB _ _ fun p hp pp => TotallyRealModularity.ModularityQuadraticParameters.nat_smul hg (hO p hp pp)⟩⟩

theorem not_dvd {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {l : ℕ} (lp : l.Prime)
    (hl : (l : Zb) ∉ P) : ¬ l ∣ GaloisComparison.qq K P := by
  intro hd
  have := hP.isPrime
  have m1 : (P.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have : Finite (𝓞 K ⧸ P.under (𝓞 K)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot K P)
  let := Ideal.Quotient.field (P.under (𝓞 K))
  have : Fintype (𝓞 K ⧸ P.under (𝓞 K)) := Fintype.ofFinite _
  obtain ⟨p, n, pp, hn, e⟩ := (isPrimePow_nat_iff _).1 (Fintype.isPrimePow_card_of_field (α := 𝓞 K ⧸ P.under (𝓞 K)))
  have e2 : GaloisComparison.qq K P = p ^ n := by rw [e, ← Nat.card_eq_fintype_card]; rfl
  rw [e2] at hd
  have : l = p := (Nat.prime_dvd_prime_iff_eq lp pp).1 (lp.dvd_of_dvd_pow hd)
  subst this
  have h3 := TotallyRealModularity.FrobeniusRootsBaseChange.residueCard_mem (K := K) hP
  rw [e2] at h3
  push_cast at h3
  exact hl (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h3)

theorem root_pow {k : Type} [Field k] {A : Matrix (Fin 2) (Fin 2) k} {x y c : k} (n : ℕ)
    (h : A.charpoly = (X - C x) * (X - C y)) (hc : (A ^ n).charpoly.IsRoot c) : c = x ^ n ∨ c = y ^ n := by
  have d1 : A.charpoly ∣ (X ^ n - C (x ^ n)) * (X ^ n - C (y ^ n)) := by
    rw [h, C_pow, C_pow]
    exact mul_dvd_mul (sub_dvd_pow_sub_pow _ _ _) (sub_dvd_pow_sub_pow _ _ _)
  obtain ⟨r, hr⟩ := d1
  have e0 : aeval A ((X ^ n - C (x ^ n)) * (X ^ n - C (y ^ n)) : k[X]) = 0 := by
    rw [hr, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hc
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hc
  have hv' : (A ^ n) *ᵥ v = c • v := by
    have := hv
    rw [Matrix.sub_mulVec, sub_eq_zero] at this
    rw [← this]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have e1 : (A ^ n - (x ^ n) • (1 : Matrix (Fin 2) (Fin 2) k)) * (A ^ n - (y ^ n) • (1 : Matrix (Fin 2) (Fin 2) k)) = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one, _root_.smul_pow] using e0
  have e2 := congrArg (· *ᵥ v) e1
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv',
    Matrix.mulVec_sub, Matrix.mulVec_smul] at e2
  have e3 : ((c - x ^ n) * (c - y ^ n)) • v = 0 := by
    linear_combination (norm := module) e2
  rcases (smul_eq_zero.1 e3).resolve_right v0 |> mul_eq_zero.1 with e | e
  · exact Or.inl (sub_eq_zero.1 e)
  · exact Or.inr (sub_eq_zero.1 e)

theorem frob_deg {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {g φ : G} {d : ℕ} (dg : ActsAsFrobeniusPow₂ K P g d)
    (h : IsFrob K P φ) : ∃ i ∈ Ine P ⊓ Gal K, g = φ ^ d * i := by
  have := hP
  have hD : φ ^ d ∈ Dec P := pow_mem (frob_Dec h) d
  refine ⟨(φ ^ d)⁻¹ * g, Subgroup.mem_inf.2 ⟨?_, (Gal K).mul_mem ((Gal K).inv_mem ((Gal K).pow_mem h.1 d)) dg.1⟩, by group⟩
  intro x
  change ((φ ^ d)⁻¹ * g) • x - x ∈ P
  rw [← smul_mem_iff_of_Dec hD, smul_sub, smul_smul, mul_inv_cancel_left]
  have a1 := dg.2 x
  have a2 := TotallyRealModularity.P.H.frob_pow (frob_Dec h) h d x
  have := P.sub_mem a1 a2
  convert this using 1
  simp [EllipticTateModule.normOfPlaceUnder, GaloisComparison.qq]

theorem red_pow {l : ℕ} [Fact l.Prime] {K : Fld} {P : Ideal Zb} {R : Rep 2 (Ol l)} (hR : IsHom (Gal K) R)
    (un : Unram K P R) {g φ : G} {d : ℕ} (hg : g ∈ Gal K) (hφ : φ ∈ Gal K) (hi : ∃ i ∈ Ine P ⊓ Gal K, g = φ ^ d * i) (f : ℕ) :
    (red R (g ^ f)⁻¹).val = (red R φ⁻¹).val ^ (d * f) := by
  obtain ⟨i, hi, e⟩ := hi
  let ψ : Gal K →* GL (Fin 2) (Ol l) := MonoidHom.mk' (fun h => R h) fun a b => hR a a.2 b b.2
  have hi1 : ψ ⟨i, hi.2⟩ = 1 := un i hi
  have eg : (⟨g, hg⟩ : Gal K) = ⟨φ, hφ⟩ ^ d * ⟨i, hi.2⟩ := Subtype.ext (by simpa using e)
  have e1 : R (g ^ f)⁻¹ = (R φ⁻¹) ^ (d * f) := by
    have a1 : R (g ^ f)⁻¹ = ψ ((⟨g, hg⟩ : Gal K) ^ f)⁻¹ := rfl
    have a2 : R φ⁻¹ = ψ (⟨φ, hφ⟩ : Gal K)⁻¹ := rfl
    rw [a1, a2, eg, map_inv, map_pow, map_mul, hi1, mul_one, map_pow, map_inv, inv_pow, pow_mul]
  have : red R (g ^ f)⁻¹ = (red R φ⁻¹) ^ (d * f) := by
    simp only [red, e1, map_pow]
  rw [this, Units.val_pow_eq_pow_val]

theorem res_root {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal)
    {W : WeierstrassCurve K} {R : Rep 2 (Ol l)} (er : IsEllipticCurveGaloisRep W R) (lP : (l : Zb) ∉ P) (good : TotallyRealModularity.Good W (pl K P hP))
    {g : G} {d : ℕ} (dg : ActsAsFrobeniusPow₂ K P g d) (f : ℕ) {α β : Ol l} (hs : α + β = (TotallyRealModularity.a W (pl K P hP) : ℤ))
    (hp : α * β = GaloisComparison.qq K P) {c : kl l} (hc : (red R (g ^ f)⁻¹).val.charpoly.IsRoot c) :
    c = residue (Ol l) α ^ (d * f) ∨ c = residue (Ol l) β ^ (d * f) := by
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨un, cp⟩ := er.2 P hP lP good
  rw [red_pow er.1.1 un dg.1 hφ.1 (frob_deg hP dg hφ) f] at hc
  refine root_pow _ ?_ hc
  have e1 : (red R φ⁻¹).val = (R φ⁻¹).val.map (residue (Ol l)) := rfl
  rw [e1, Matrix.charpoly_map, cp φ hφ, TotallyRealModularity.HeckePolynomialOfCurve]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have a1 : (residue (Ol l)) ((Int.castRingHom (Ol l)) (TotallyRealModularity.a W (pl K P hP))) = residue (Ol l) α + residue (Ol l) β := by
    rw [← map_add, hs]; rfl
  have a2 : (residue (Ol l)) ((Int.castRingHom (Ol l)) (GaloisComparison.qq K P : ℤ)) = residue (Ol l) α * residue (Ol l) β := by
    rw [← map_mul, hp]; simp
  rw [a1, a2, C_add, C_mul]
  ring

end ModularityOverCMFields.EigenvaluePowerCongruence
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (Lrg)
open TotallyRealModularity (pl IsEllipticCurveGaloisRep)
noncomputable section
namespace ModularityOverCMFields.EigenvaluePowerCongruence
open ModularityOverCMFields.Z

theorem sq_pow (q d f : ℕ) : √(((q ^ d) ^ f : ℕ) : ℝ) = (√(q : ℝ)) ^ (d * f) := by
  have h0 : (0 : ℝ) ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have e : (((q ^ d) ^ f : ℕ) : ℝ) = ((√(q : ℝ)) ^ (d * f)) ^ 2 := by
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm (d * f) 2, pow_mul (√(q : ℝ)) 2, Real.sq_sqrt (Nat.cast_nonneg q)]
  rw [e, Real.sqrt_sq (pow_nonneg h0 _)]

theorem eig_pow {K F : Fld} [NumberField K] [NumberField F] {π : Cusp K (Fin 2)} {π' : Cusp F (Fin 2)} {P : Ideal Zb}
    {hP : P.IsMaximal} {g : G} {a : ℂ} (f : ℕ) (h : ∀ x ∈ WeilDeligneTheory.WW F P, tr π' P hP x = tr π P hP x)
    (hφ : g ^ f ∈ WeilDeligneTheory.WW F P) (hE : Eig π P hP g a) : Eig π' P hP (g ^ f) (a ^ f) := by
  refine ⟨pow_ne_zero _ hE.1, fun m => ?_⟩
  rw [h _ (zpow_mem hφ m), ← zpow_natCast g, ← zpow_mul, hE.2, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, inv_pow]

end ModularityOverCMFields.EigenvaluePowerCongruence
namespace ModularityOverCMFields.Z

theorem congruence_reduction : CongruenceReduction := by
  rintro ⟨C, hC⟩ gm hI hA hB hF hBc K _ _ W _ big π w0 mt P hP good g d a dg d0 eg
  obtain ⟨-, N₀, fN, gN, kl⟩ := hA K π w0.2.2
  obtain ⟨T, hT⟩ := EigenvaluePowerCongruence.ex_off gm W
  refine EigenvaluePowerCongruence.many_mono ?_ (hF K W big (max C 5) P g d N₀ T hP dg d0 fN gN hT)
  intro n l _ hyp
  beta_reduce at hyp ⊢
  obtain ⟨lP, f0, F, U, R, KF, cm, er, bs, lrg, lv, tg, PU, TU, iU, fr, qF⟩ := hyp
  obtain ⟨_, _⟩ := cm
  have lp : l.Prime := Fact.out
  have irr : Irr (Gal F) (red R) := LiftingChainCMField.irreducible_reduction_of_isLiftingTarget hI (lt_of_le_of_lt (le_max_right _ _) lrg.1) tg
  have lrg' : Lrg C l F := ⟨lt_of_le_of_lt (le_max_left _ _) lrg.1, lrg.2⟩
  refine ⟨EigenvaluePowerCongruence.not_dvd hP lp lP, f0, ?_⟩
  generalize od K P d n l = f at f0 fr qF ⊢
  have main : ∀ ι : Ql l ≃+* ℂ, (‖a‖ = 1 ∨ (a ^ 2) ^ f = (GaloisComparison.qq K P ^ d) ^ f ∨ (a⁻¹ ^ 2) ^ f = (GaloisComparison.qq K P ^ d) ^ f) ∧
      ∃ c₀ : Ol l, (ι (c₀ : Ql l) = ((√(GaloisComparison.qq K P) : ℝ) ^ d * a) ^ f ∨
        ι (c₀ : Ql l) = ((√(GaloisComparison.qq K P) : ℝ) ^ d * a⁻¹) ^ f) ∧
      ∀ α β : Ol l, α + β = (TotallyRealModularity.a W (pl K P hP) : ℤ) → α * β = GaloisComparison.qq K P →
        ‖(c₀ : Ql l) - (α : Ql l) ^ (d * f)‖ < 1 ∨ ‖(c₀ : Ql l) - (β : Ql l) ^ (d * f)‖ < 1 := by
    intro ι
    obtain ⟨π', B, lev, cg, bc⟩ := hBc l K F ι W π R U N₀ KF w0 mt kl er irr
      (fun P' m nU => hT P' m (by_contra fun o => nU (TU P' m o))) (fun P' h => ⟨lv.max P' h, iU P' h⟩) lv.fin
    have frW : g ^ f ∈ WeilDeligneTheory.WW F P := Subgroup.subset_closure fr
    have inW := ((hA F π' lev.1.2.2).1 P hP).2.2.2
    have unr : ∀ τ ∈ Ine P ⊓ Gal F, tr π' P hP τ = 2 := fun τ hτ => by
      rw [(bc P hP τ (inW hτ)).2]
      exact kl P hP τ (Subgroup.mem_inf.2 ⟨hτ.1, Gal_anti KF hτ.2⟩) (iU P PU hτ)
    obtain ⟨-, lc⟩ := hB F π' lev.1 P hP unr
    obtain ⟨ue, dich⟩ := lc (g ^ f) (a ^ f) fr
      (EigenvaluePowerCongruence.eig_pow f (fun x hx => (bc P hP x hx).2) frW eg)
    have sq : (((√(GaloisComparison.qq F P) : ℝ)) : ℂ) = ((√(GaloisComparison.qq K P) : ℝ) : ℂ) ^ (d * f) := by
      rw [qF, EigenvaluePowerCongruence.sq_pow]; push_cast; rfl
    have tail : ∀ c₀ : Ol l, (∀ φ, IsFrob F P φ → (red R φ⁻¹).val.charpoly.IsRoot (residue (Ol l) c₀)) →
        ∀ α β : Ol l, α + β = (TotallyRealModularity.a W (pl K P hP) : ℤ) → α * β = GaloisComparison.qq K P →
        ‖(c₀ : Ql l) - (α : Ql l) ^ (d * f)‖ < 1 ∨ ‖(c₀ : Ql l) - (β : Ql l) ^ (d * f)‖ < 1 := fun c₀ rt α β hs hp => by
      rcases EigenvaluePowerCongruence.res_root hP er lP good dg f hs hp (rt _ fr) with e | e
      · left; rw [← map_pow] at e; simpa using (TameTaylorWilesSystems.ReducedTraces.res_eq_iff c₀ (α ^ (d * f))).1 e
      · right; rw [← map_pow] at e; simpa using (TameTaylorWilesSystems.ReducedTraces.res_eq_iff c₀ (β ^ (d * f))).1 e
    refine ⟨?_, ?_⟩
    · rcases dich with ⟨h, -⟩ | h | h
      · left
        rw [norm_pow] at h
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) f0.ne').1 h
      · right; left
        rw [qF] at h; push_cast at h ⊢; rw [← h]; ring
      · right; right
        rw [qF] at h; push_cast at h ⊢; rw [← h]; simp only [inv_pow]; ring
    · rcases ue with u | u
      · obtain ⟨c₀, e, rt⟩ := hC l F ι B U π' R bs lrg' lv tg lev cg P PU hP _ u
        refine ⟨c₀, Or.inl (e.trans ?_), tail c₀ rt⟩
        rw [sq, mul_pow, ← pow_mul]
      · obtain ⟨c₀, e, rt⟩ := hC l F ι B U π' R bs lrg' lv tg lev cg P PU hP _ u
        refine ⟨c₀, Or.inr (e.trans ?_), tail c₀ rt⟩
        rw [sq, mul_pow, ← pow_mul, inv_pow]
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  exact ⟨(main ι).1, fun ι' => (main ι').2⟩

end ModularityOverCMFields.Z
end
end
