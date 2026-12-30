import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleFieldChebotarev
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ SplC IsComplexConjugation₄ tf Tate du md)
open AutomorphicTensorProduct (Isob CF cf WBC IsWeakAutomorphicInduction twI satI)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.SolubleFieldChebotarev
variable {l : ℕ} [Fact l.Prime]

theorem prod_satakeParameters_ellipticCurve {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (v : Pl F) : (sE W v).prod = 1 := by
  set f : ℂ[X] := X ^ 2 - C ((a W v : ℂ) / (√(q v) : ℝ)) * X + 1 with hf
  have hd : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hm : f.Monic := by rw [hf]; monicity!
  have := (IsAlgClosed.splits f).coeff_zero_eq_prod_roots_of_monic hm
  rw [hd] at this
  simpa [hf, sE] using this.symm

theorem form (mf : ModularityTotallyRealSubfields) (gm : GoodModelsExist) {k : Fld} [NumberField k] [IsTotallyReal k] {A : WeierstrassCurve Qb}
    (hA : IsEllipticCurveOver k A) : ∃ π : Cusp k (Fin 2), W2 π ∧ ∀ P hP, (∃ a, GoodAt k A P a) → Sph π P ∧
      ∀ e (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ), Tate k A e ρ → (l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι k P (du ρ) (hp2 π P hP) := by
  let W : WeierstrassCurve k := ⟨⟨_, hA.a₁⟩, ⟨_, hA.a₂⟩, ⟨_, hA.a₃⟩, ⟨_, hA.a₄⟩, ⟨_, hA.a₆⟩⟩
  have eW : W.map (algebraMap k Qb) = A := rfl
  have hΔ : W.Δ ≠ 0 := fun h => hA.ne (by rw [← eW, WeierstrassCurve.map_Δ, h, map_zero])
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  obtain ⟨π, hW, hM⟩ := mf k W
  refine ⟨π, ⟨hW, cc k 2 π two_pos hW.1 (((gm k W).2).mono fun v hv => ?_)⟩, fun P hP ⟨a₀, g₀⟩ => ?_⟩
  · rw [(hM v hv).2, prod_satakeParameters_ellipticCurve]
  have b := EllipticTateModule.br k (algebraMap k Qb) k W (pl k P hP) P (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩) hΔ hP
    (fun x z e => by
      have : z = algebraMap (𝓞 k) Zb x := Subtype.ext e
      rw [this]; rfl)
  rw [eW] at b
  have gd := b.2.2.2 a₀ g₀
  obtain ⟨s, e⟩ := hM _ gd
  refine ⟨⟨hP, s⟩, fun e' ρ ι hT hl => ?_⟩
  obtain ⟨u, t⟩ := EllipticTateModule.L.tateModuleGoodReduction₂ l k A e' ρ P _ hA hT hP (b.2.2.1 gd) hl
  have d := EllipticTateModule.du' l (Gal k) ρ
  refine ⟨fun g hg => (d.1 g).2.2.1 (u g hg), fun φ hφ => ?_⟩
  have h2 : hp2 π P hP = hs (GaloisComparison.qq k P) (sE W (pl k P hP)) := by rw [← e]; rfl
  rw [h2, ModularityQuadraticParameters.hs_sE_eq_map_HE, d.2.1 (((EllipticTateModule.L.existenceProperty k A hA).2.2.2.2 l).2 e' ρ hT).1 φ hφ.1 _ (EllipticTateModule.normOfPlaceUnder k P) (t φ hφ).1
    (by rw [(t φ hφ).2.1]; simp)]
  simp [HeckePolynomialOfCurve, EllipticTateModule.normOfPlaceUnder, GaloisComparison.qq]

theorem up {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {π₀ : Cusp k (Fin 2)} {π : Cusp K (Fin 2)}
    (w : WBC h {cf π₀ two_pos} {cf π two_pos}) (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} (hR : IsRep (Gal k) R) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π₀ P hP) → ∀ φ, IsFrob K P φ →
      (gen R φ⁻¹).val.charpoly.map ι.toRingHom = hp2 π P hP := by
  obtain ⟨B, hB⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := K) (Filter.eventually_cofinite.1 w)
  refine ⟨B, fun P hP o f φ hφ => ?_⟩
  have e : satI {cf π two_pos} (pt K P hP).v = (satI {cf π₀ two_pos} (AutomorphicTensorProduct.und h (pt K P hP).v)).map
    (· ^ AutomorphicTensorProduct.fd h (pt K P hP).v) := not_not.1 (hB P hP o)
  rw [PolarisedDeformation.ka.under_place_point] at e
  have e' : AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) = (AutomorphicTensorProduct.sat (π₀.loc (pt k P hP).v)).map (· ^ AutomorphicTensorProduct.fd h (pt K P hP).v) := by
    simpa [satI] using e
  have hq := PolarisedDeformation.b6b.residueCard_eq_pow_fd h hP
  have f' : UnramifiedWithFrobeniusCharpoly ι k P R (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat (π₀.loc (pt k P hP).v)).map fun α => ((√(GaloisComparison.qq k P) : ℝ) : ℂ) * α)) := by
    rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]; exact f
  rw [PolarisedDeformation.b6b.charpoly_frobenius_extension_eq_pow h (PolarisedDeformation.hu.hom_gen hR.1) f' hq hφ, hp2, e', hq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol]
  simp only [Multiset.map_map, Function.comp_def, mul_pow]
  congr 3
  funext α
  congr 3
  rw [← Complex.ofReal_pow, Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]

theorem charpoly_dual_map_residue {ρ : Rep 2 ℤ_[l]} {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} {H : Subgroup G} (hi : Iso H (md ρ) r)
    (hd : DualRed H R r) {g : G} (hg : g ∈ H) :
    (du ρ g).val.charpoly.map (residue (Ol l)) = (red R g).val.charpoly := by
  obtain ⟨Y, hY⟩ := hi
  obtain ⟨i, X, hX⟩ := hd
  have e : (residue (Ol l)).comp (EllipticTateModule.zO l) = i.comp PadicInt.toZMod := by
    rw [Subsingleton.elim i (EllipticTateModule.InertiaUnipotent.io l)]
    exact RingHom.ext EllipticTateModule.InertiaUnipotent.res
  have a1 : (du ρ g).val = ((ρ g)⁻¹.valᵀ).map (EllipticTateModule.zO l) := rfl
  have a2 : (md ρ g)⁻¹.val = (ρ g)⁻¹.val.map PadicInt.toZMod := rfl
  have a3 : (r g)⁻¹.val = Y.val * (md ρ g)⁻¹.val * Y⁻¹.val := by rw [hY g hg]; simp [mul_assoc]
  rw [hX g hg, Matrix.coe_units_inv X, Matrix.charpoly_units_conj, a1, Matrix.charpoly_map, Matrix.charpoly_map, Matrix.charpoly_transpose,
    Matrix.charpoly_transpose, a3, Matrix.coe_units_inv Y, Matrix.charpoly_units_conj, a2, Matrix.charpoly_map, Polynomial.map_map,
    Polynomial.map_map, e]
end TotallyRealModularity.SolubleFieldChebotarev
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ SplC IsComplexConjugation₄ tf Tate du md)
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.PotentialModularityFields₂
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity
namespace SolubleFieldChebotarev
variable {l : ℕ} [Fact l.Prime]

theorem definedOver_of_le₃ {k K : Fld} {A : WeierstrassCurve Qb} (h : IsEllipticCurveOver k A) (le : k ≤ K) (f : FiniteDimensional ℚ K) : IsEllipticCurveOver K A :=
  ⟨f, le h.a₁, le h.a₂, le h.a₃, le h.a₄, le h.a₆, h.ne⟩

structure CurveAuxiliaryPlacesData (F E k X : Fld) (B₀ : Finset ℕ) (r : Rep 2 (ZMod l)) (A : WeierstrassCurve Qb) (S : Set (Ideal Zb)) : Prop where
  sol : SolStep F E
  gal : GalOver F k
  tr : TR k
  unr : UnramIn l k
  ovr : IsEllipticCurveOver k A
  iso : ∃ e ρ, Tate k A e ρ ∧ Iso (Gal k) (md ρ) r
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k A P a
  inv : ∀ P ∈ S, ∀ g ∈ Gal F, g • P ∈ S
  fin : ∃ B : Finset ℕ, ∀ P ∈ S, ¬ Off B P
  aux : ∀ P ∈ S, P.IsMaximal ∧ (l : Zb) ∉ P ∧ Dec P ≤ Gal k ∧ Off B₀ P ∧ Unram F P r ∧ ∃ a, GoodAt k A P a
  ch : ∀ g ∈ Gal E, ActsOnTorsionAsOneOrComplexConj (tf F E₁ l) r g → ∃ P ∈ S, ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal X
  cc : ∀ c, IsComplexConjugation₄ c → c ∈ Gal E

theorem stage (ch : ChebotarevDegreeOne₂) (se : CMCurveTorsionFieldSoluble) {N F X : Fld} (fN : FiniteDimensional ℚ N) (uN : UnramIn l N)
    (cA : ∀ (F : Fld) (r : Rep 2 (ZMod l)) (S : Finset (Ideal Zb)), TR F → UnramIn l F → IsOpenKernelHom (Gal F) r →
      (∀ g ∈ Gal F, (r g).val.det = eb l g) →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal N ∧ Peu F P r) →
      (∀ P ∈ S, P.IsMaximal ∧ (l : Zb) ∉ P ∧ (2 : Zb) ∉ P ∧ TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r) →
      ∃ (F' : Fld) (A : WeierstrassCurve Qb), GalOver F F' ∧ TR F' ∧ IsEllipticCurveOver F' A ∧ TorIso F' (Gal F') A r ∧
        (∀ P ∈ S, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∃ a, GoodAt F' A (g • P) a) ∧
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal F' ∧ ∃ a, GoodAt F' A P a)
    {r : Rep 2 (ZMod l)} (B₀ : Finset ℕ) (l2 : l ≠ 2) (tF : TR F) (uF : UnramIn l F) (res : IsBigResidualCyclotomicDet F r) (pp : IsPotentiallyPeuRamifiee F r)
    (fX : FiniteDimensional ℚ X) : ∃ E k A S, CurveAuxiliaryPlacesData F E k X B₀ r A S := by
  obtain ⟨N', fN', uN', pp⟩ := pp
  obtain ⟨E, sE, tE, uE, lE⟩ := exists_soluble_totallyReal_unramified_absorbing tF uF (fd_sup fN fN') (unram_sup uN uN')
  have gE : GalOver F E := WeilDeligneTheory.SolStep.galOver sE
  have sT := (se l F l2 tF).1
  obtain ⟨hr, Nr, fNr, kr⟩ := res.fz
  obtain ⟨Y, fY, le, nY, -⟩ := exists_normal' (fd_sup (fd_sup fX tE.1) (fd_sup sT.2.1 fNr))
  have EY : E ≤ Y := (le_sup_right.trans le_sup_left).trans le
  have kY : ∀ g ∈ Gal Y, r g = 1 := fun g hg =>
    kr g ⟨Gal_anti (gE.1.trans EY) hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨T, aT, cT⟩ := exT ch (insert l (insert 2 B₀)) hr gE.1 EY ((le_sup_left.trans le_sup_right).trans le) fY kY
  obtain ⟨S, s1, s2⟩ := reps gE tE.1 T
  have ax : ∀ P, (∃ Q ∈ T, Same F Q P) → IsChebotarevAuxiliaryPlace F E (tf F E₁ l) Y (insert l (insert 2 B₀)) r P := by
    rintro _ ⟨Q, hQ, x, hx, rfl⟩
    exact (aT Q hQ).smul tF hr gE (WeilDeligneTheory.SolStep.galOver sT) (nY.over (gE.1.trans EY)) hx
  have zE : IsOpenKernelHom (Gal E) r := ⟨fun a ha b hb => hr a (Gal_anti gE.1 ha) b (Gal_anti gE.1 hb), Y, fY, fun g hg => kY g hg.2⟩
  have dE : ∀ g ∈ Gal E, (r g).val.det = eb l g := fun g hg => res.det g (Gal_anti gE.1 hg)
  have fF := tF.1
  have fE := tE.1
  obtain ⟨F', A, gF', tF', oA, iA, hS, hl⟩ := cA E r S tE uE zE dE
    (fun P hP h => ⟨(lE P hP h).trans Gal_sup_le_left, pp P hP h E gE.1 fE (uE P hP h) ((lE P hP h).trans Gal_sup_le_right)⟩)
    fun P hP => by
      obtain ⟨m, o, d, i, φ, f, c, hc, a, b⟩ := ax P (s1 P hP)
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
      have o3 : (2 : Zb) ∉ P := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).1
      have f' : IsFrob E P φ := EllipticTateModule.TeichmullerQuadraticTwisting.frob_up gE.1 (inf_le_left.trans d) f
      have cE : c ∈ Gal E := hc.elim (fun e => e ▸ one_mem _) (PolarisedDeformation.hf.tr_conj tE)
      exact ⟨m, o1, o3, (se l E l2 tE).2 r P φ c zE dE m o1 o3 (fun g hg => kY g (i hg.1)) f' hc
        (mem_Gal_sup.2 ⟨mul_mem (inv_mem cE) f'.1, (mem_Gal_sup.1 a).2⟩) b⟩
  obtain ⟨k, gk, lk, tk, uk, dk⟩ := core (l := l) (gE.1.trans gF'.1) tF'
  have inv : ∀ P, (∃ Q ∈ T, Same F Q P) → ∀ g ∈ Gal F, ∃ Q ∈ T, Same F Q (g • P) :=
    fun P ⟨Q, a, b⟩ g hg => ⟨Q, a, b.trans ⟨g, hg, rfl⟩⟩
  have key : ∀ P, (∃ Q ∈ T, Same F Q P) → Dec P ≤ Gal F' ∧ ∃ a, GoodAt F' A P a := fun P hP => by
    obtain ⟨Q, hQ, x, hx, e⟩ := id hP
    obtain ⟨P', h', g, hg, e'⟩ := s2 Q hQ x hx
    have := hS P' h' g hg
    rw [← e', ← e] at this
    exact ⟨fun y hy => this.1 ⟨hy, (ax P hP).dec hy⟩, this.2⟩
  have gu : ∀ P : Ideal Zb, P.IsMaximal → (∃ a, GoodAt F' A P a) → ∃ a, GoodAt k A P a := fun P m ⟨a, h⟩ =>
    (((EllipticTateModule.L.goodReductionBasics₂ F' A oA).2 P a m h).2.2.2 k lk tk.1).1
  obtain ⟨e, ρ, hT⟩ := ((EllipticTateModule.L.existenceProperty F' A oA).2.2.2.2 l).1
  obtain ⟨Z, hZ⟩ := iA e ρ hT
  choose p hp hp' using fun Q : T => by have := (aT Q Q.2).max; exact exists_prime_under Q.1
  refine ⟨E, k, A, {P | ∃ Q ∈ T, Same F Q P}, sE, gk, tk,
    uk fun P m h g hg => (hl P m h).1 ⟨Ine_le_Dec P hg, uE P m h hg⟩, definedOver_of_le₃ oA lk tk.1,
    ⟨e, ρ, ⟨hT.1, fun g hg => hT.2 g (Gal_anti lk hg)⟩, Z, fun g hg => hZ g (Gal_anti lk hg)⟩,
    fun P m h => gu P m (hl P m h).2, inv,
    ⟨Finset.univ.image p, fun P ⟨Q, a, b⟩ o => o (p ⟨Q, a⟩) (by simp) (hp _) (b.nat (hp' ⟨Q, a⟩))⟩, fun P hP => ?_,
    fun g a b => ?_, fun c => PolarisedDeformation.hf.tr_conj tE⟩
  · have a := ax P hP
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out a.off
    exact ⟨a.max, o1, dk P fun x hx => (key _ (inv P hP x hx)).1, (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).2,
      fun g hg => kY g (a.ine hg.1), gu P a.max (key P hP).2⟩
  · obtain ⟨P, hP, φ, d, m⟩ := cT g a b
    exact ⟨P, ⟨P, hP, Same.refl _ _⟩, φ, d, Gal_anti ((le_sup_left.trans le_sup_left).trans le) m⟩

theorem not_both {P : Ideal Zb} (m : P.IsMaximal) {B : Finset ℕ} (hl : l ∉ B) (o : ¬ Off B P) : (l : Zb) ∉ P := fun h =>
  o fun p hp pp h' => by
    have c : IsCoprime (p : Zb) l := Nat.Coprime.cast
      ((Nat.coprime_primes pp Fact.out).2 fun e => hl (e ▸ hp))
    obtain ⟨a, b, e⟩ := c
    exact m.ne_top ((Ideal.eq_top_iff_one P).2 (e ▸ add_mem (P.mul_mem_left a h') (P.mul_mem_left b h)))
end SolubleFieldChebotarev
open SolubleFieldChebotarev

theorem residualPotModularityImplication_holds : ResidualPotModularityImplication := by
  rintro ⟨C, hC⟩ mf iw kp tw sb se ch gm
  refine ⟨max C 5, fun l _ F N₀ X ι r B₀ tF hl uF res pp lB fN₀ fX gX => ?_⟩
  have lp : l.Prime := Fact.out
  have l5 : 5 ≤ l := (le_max_right _ _).trans hl.le
  obtain ⟨N, fN, uN, cA⟩ := hC l ((le_max_left _ _).trans_lt hl)
  obtain ⟨E, k, A, S, s⟩ := stage ch se fN uN cA B₀ (by omega) tF uF res pp fX
  have : NumberField k := { to_finiteDimensional := s.tr.1 }
  have := s.tr.2
  obtain ⟨π₀, w₀, h₀⟩ := form (l := l) mf gm s.ovr
  obtain ⟨N₁, fN₁, bc⟩ := iw k π₀ w₀
  obtain ⟨hr, Nr, fNr, kr⟩ := res.fz
  obtain ⟨B₁, hB₁⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  obtain ⟨B₂, hB₂⟩ := (EllipticTateModule.L.goodReductionBasics₂ k A s.ovr).1
  obtain ⟨B₃, hB₃⟩ := s.fin
  let ok : Ideal Zb → Prop := fun P => Off B₀ P ∧ Unram F P r ∧ ∃ a, GoodAt k A P a
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∉ P ∧ ¬ ∀ x ∈ Gal F, ok (x • P)}
  have fU : ∀ P ∈ U, ¬ Off (B₀ ∪ (B₁ ∪ B₂)) P := fun P hP o => hP.2.2 fun x _ => by
    obtain ⟨o0, o1⟩ := ModularityQuadraticParameters.off_union ((off_smul x).2 o)
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o1
    have m := max_smul hP.1 x
    exact ⟨o0, fun g hg => kr g ⟨hg.2, hB₁ _ m o1 hg.1⟩, hB₂ _ m o2⟩
  have iU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U := fun P hP g hg =>
    ⟨max_smul hP.1 g, fun h => hP.2.1 ((nat_smul_mem _ _).1 h), fun h => hP.2.2 fun x hx => by
      simpa [← mul_smul] using h (x * g⁻¹) (mul_mem hx (inv_mem hg))⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → ok P := fun P m h h' => by
    simpa using not_not.1 (fun c => h ⟨m, h', c⟩) 1 (one_mem _)
  obtain ⟨K, E₀, gK, kK, bs, uK, sp, dS, lU⟩ := tw l F k ((N₀ ⊔ N₁) ⊔ (cyc (l ^ 2) ⊔ Nr)) S U (B₃ ∪ (B₀ ∪ (B₁ ∪ B₂))) lp
    (by omega) s.tr s.gal s.unr (fd_sup (fd_sup fN₀ fN₁) (fd_sup (fd_cyc (pow_pos lp.pos 2)) fNr))
    (Set.disjoint_left.2 fun P a b => b.2.2 fun x hx => (s.aux _ (s.inv P a x hx)).2.2.2)
    (fun P hP => hP.elim (fun h => ⟨(s.aux P h).1, (s.aux P h).2.1, fun o => hB₃ P h (ModularityQuadraticParameters.off_union o).1⟩)
      fun h => ⟨h.1, h.2.1, fun o => fU P h (ModularityQuadraticParameters.off_union o).2⟩) s.inv iU fun P h => (s.aux P h).2.2.1
  have nK : NumberField K := { to_finiteDimensional := bs.1.1 }
  have := bs.1.2
  obtain ⟨π, w, wb, hπ⟩ := bc K kK
  have iq : ImaginaryQuadratic E₀ := by
    obtain ⟨d, δ, a, b, c⟩ := bs.2.1
    exact ⟨d, δ, by omega, b, c⟩
  have lN : ∀ P ∈ U, ∀ M : Fld, M ≤ (N₀ ⊔ N₁) ⊔ (cyc (l ^ 2) ⊔ Nr) → loc K P ≤ Gal M := fun P h M le =>
    ((lU P h).trans inf_le_left).trans (Gal_anti le)
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup bs.1.1 iq.fd
  have gL : GalOver F (K ⊔ E₀) := ⟨gK.1.trans le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨gK.2 g hg h (mem_Gal_sup.1 hh).1, by simpa using iq.conj g⁻¹ (mem_Gal_sup.1 hh).2⟩⟩
  have uL : UnramIn l (K ⊔ E₀) := unram_sup uK fun P a b => (Ine_le_Dec P).trans (sp P a b)
  have cl : ∀ g ∈ Gal E, ActsOnTorsionAsOneOrComplexConj (tf F E₁ l) r g → ∃ h ∈ Gal (K ⊔ E₀), h⁻¹ * g ∈ Gal X := fun g a b => by
    obtain ⟨P, hP, φ, d, m⟩ := s.ch g a b
    exact ⟨φ, dS P hP d, m⟩
  have r1 : r 1 = 1 := kr 1 (one_mem _)
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := sb l F E (tf F E₁ l) (K ⊔ E₀) X r l5 tF s.sol (se l F (by omega) tF).1 fL fX gL gX res
    (kp l F _ r l5 fL gL uL res).1 (fun g hg e => cl g hg.1 ⟨1, .inl rfl, by simpa using hg.2, e.trans r1.symm⟩)
    fun c hc => cl c (s.cc c hc) ⟨c, .inr hc, by simpa using one_mem _, rfl⟩
  refine ⟨K, E₀, nK, U, π, ⟨gK, bs, uK, sp, ⟨fun P h => h.1, fun P h => h.2.1, ⟨_, fU⟩,
    fun P h g hg => iU P h g (Gal_anti gK.1 hg), fun P h => (lU P h).trans inf_le_right,
    fun P h => lN P h _ (le_sup_left.trans le_sup_right)⟩, ⟨w, fun P m h => (hπ P m).1 (h₀ P m ?_).1,
    fun P h => (hπ P h.1).2 ((inf_le_inf_right _ (Ine_le_Dec P)).trans (lN P h _ (le_sup_right.trans le_sup_left)))⟩,
    fun R hR => ?_, fun P h g hg => kr g ⟨Gal_anti gK.1 hg.2, lN P h _ (le_sup_right.trans le_sup_right) hg⟩,
    fun P m h h' g hg => (out P m h h').2.1 g ⟨hg.1, Gal_anti gK.1 hg.2⟩⟩,
    fun P m o => ⟨m, not_both m lB o, fun h => o (by simpa using (h 1 (one_mem _)).1)⟩,
    fun P h => lN P h _ (le_sup_left.trans le_sup_left), B, b1, b2, bs.2.2.2 ▸ PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield b2 b3, b4, b5⟩
  · by_cases h' : (l : Zb) ∈ P
    · exact s.ell P m h'
    · exact (out P m h h').2.2
  · obtain ⟨e, ρ, hT, Z, hZ⟩ := s.iso
    obtain ⟨B₄, hB₄⟩ := up kK wb ι (((EllipticTateModule.L.existenceProperty k A s.ovr).2.2.2.2 l).2 e ρ hT).2.1
    refine ⟨insert l (B₂ ∪ B₄), fun P m o => ?_⟩
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o
    obtain ⟨o2, o3⟩ := ModularityQuadraticParameters.off_union o2
    obtain ⟨a, b⟩ := h₀ P m (hB₂ P m o2)
    refine ⟨(hπ P m).1 a, fun φ hφ => ⟨(du ρ φ⁻¹).val.charpoly, ?_,
      charpoly_dual_map_residue ⟨Z, fun g hg => hZ g (Gal_anti kK hg)⟩ hR (inv_mem hφ.1)⟩⟩
    rw [← hB₄ P m o3 (b e ρ ι hT o1) φ hφ, ← Matrix.charpoly_map]
    rfl
end TotallyRealModularity
end
end
