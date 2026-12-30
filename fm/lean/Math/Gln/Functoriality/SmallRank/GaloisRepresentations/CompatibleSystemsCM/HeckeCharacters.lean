import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.AbelianCase
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.LFunctions.Hecke.FunctionalEquation
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DerivedPatching.CompatibleSystemDichotomy
open AutomorphicRepresentationsGL (Hecke)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
open EllipticTateModule (normOfPlaceUnder)
open ModularityOverCMFields.AlgebraicHeckeCharacter
variable {k M N : Fld} [NumberField k] {a : Ideal Zb → M} {B : Finset ℕ} {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ}

def w0 : WeierstrassCurve Qb := ⟨0, 0, 0, 0, 0⟩

theorem no_good (P : Ideal Zb) (b : ℤ) : ¬ EllipticTateModule.GoodAt k w0 P b := by
  rintro ⟨O, C, W', -, -, g, -⟩
  have h := g.int.Δ
  rw [WeierstrassCurve.variableChange_Δ] at h
  simp [w0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] at h

theorem algebraic_character_of_frobenius_root_character (h : K.IsAlgebraicFrobeniusRootCharacter k M a B Φ μ) : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k w0 Φ μ :=
  ⟨h.opn, h.principalValue, fun P _ b _ _ g => absurd g (no_good P b)⟩

theorem ex_off (S : Finset ℕ) : ∃ P : Ideal Zb, P.IsMaximal ∧ Off S P := by
  obtain ⟨p, hp0, hp1⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  obtain ⟨P, hP, hpP⟩ := EllipticTateModule.CMCurveGaloisSide.ex_P hp1
  refine ⟨P, hP, fun q hq hq' hqP => ?_⟩
  have ne : q ≠ p := fun e => by
    have : q ≤ S.sup id := Finset.le_sup (f := id) hq
    omega
  obtain ⟨u, v, e⟩ : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq' hp1).2 ne)
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e2 := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e2
  rw [← e2]
  exact P.add_mem (P.mul_mem_left _ hqP) (P.mul_mem_left _ hpP)

theorem ext_gen {F L C : Type} [Field F] [Field L] [Field C] [IsAlgClosed C] [Algebra F L]
    [Algebra.IsAlgebraic F L] (s : F →+* C) : ∃ σ : L →+* C, ∀ x, σ (algebraMap F L x) = s x := by
  let _ := s.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[F] C).toRingHom, fun x => AlgHom.commutes _ x⟩

theorem ext_emb (s : M →+* ℂ) : ∃ σ : Qb →+* ℂ, ∀ x : M, σ (x : Qb) = s x := by
  have : Algebra.IsAlgebraic M Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) M
  exact ext_gen s

theorem under_eq_place_asIdeal₂ (P : Ideal Zb) (hP : P.IsMaximal) : P.under (𝓞 k) = (PolarisedDeformation.pt k P hP).v.asIdeal :=
  (PolarisedDeformation.pt k P hP).ov

theorem good' (σ : Qb →+* ℂ) (h : K.IsAlgebraicFrobeniusRootCharacter k M a B Φ μ) {P : Ideal Zb} (hP : P.IsMaximal) (hO : Off B P) :
    (etaA σ (algebraic_character_of_frobenius_root_character h)).Unr (PolarisedDeformation.pt k P hP).v ∧ (heckeCharacterOfAlgebraicMulAbsInv σ (algebraic_character_of_frobenius_root_character h)).Unr (PolarisedDeformation.pt k P hP).v ∧
    ((etaA σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂ) * (heckeCharacterOfAlgebraicMulAbsInv σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) = normOfPlaceUnder k P ∧
    ((etaA σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂ) + (heckeCharacterOfAlgebraicMulAbsInv σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) =
      σ (a P : Qb) := by
  have G := h.good P (PolarisedDeformation.pt k P hP).v hP (PolarisedDeformation.pt k P hP).ov hO
  refine ⟨fun u hu => Units.ext ?_, fun u hu => Units.ext ?_, ?_⟩
  · rw [loc_firstHeckeCharacter, (G u).1 (valued_eq_one_of_norm_eq_one _ hu)]; simp
  · rw [loc_heckeCharacterOfAlgebraicMulAbsInv, (G u).1 (valued_eq_one_of_norm_eq_one _ hu), hu]; simp
  · have q := (G (SymplecticTransfer.unif _)).2 (valued_unif_eq_exp_neg_one _)
    have qv : (SymplecticTransfer.qv (PolarisedDeformation.pt k P hP).v : ℝ) = (normOfPlaceUnder k P : ℝ) := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP P hP
    have hQ : ((‖(SymplecticTransfer.unif (PolarisedDeformation.pt k P hP).v).val‖ : ℝ) : ℂ)⁻¹ = (normOfPlaceUnder k P : ℂ) := by
      rw [SymplecticTransfer.norm_unif, Complex.ofReal_inv, inv_inv, qv]; push_cast; rfl
    rw [loc_firstHeckeCharacter, loc_heckeCharacterOfAlgebraicMulAbsInv, hQ]
    have e := congrArg σ q
    simp only [map_add, map_sub, map_mul, map_pow, map_inv₀, map_natCast, map_zero] at e
    generalize σ (μ (WeilDeligneTheory.R.atF (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _)) : Qb) = x at e ⊢
    have i : x * x⁻¹ = 1 := mul_inv_cancel₀ fun z => by
      simp [z] at e; have := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.q_pos k P hP; omega
    constructor
    · linear_combination (normOfPlaceUnder k P : ℂ) * i
    · linear_combination x * e + (σ (a P : Qb) - x⁻¹) * i

theorem pure_wt' [IsCMField k] {N : Fld} {B' : Finset ℕ} {b : ℕ} (D : K.Dat k M N a B b) (σ : Qb →+* ℂ) (s : M →+* ℂ)
    (hs : ∀ x : M, σ (x : Qb) = s x) (h : K.IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ) (τ : k →+* ℂ) :
    wt σ Φ τ + wt σ Φ (AutomorphicRepresentationsGL.conjugation₂ τ) = 1 := by
  obtain ⟨P, hP, hO⟩ := ex_off (B ∪ B')
  have o1 : Off B P := fun p m => hO p (Finset.mem_union_left _ m)
  have o2 : Off B' P := fun p m => hO p (Finset.mem_union_right _ m)
  obtain ⟨-, -, m, t⟩ := good' σ h hP o2
  rw [hs] at t
  have n := D.pure P hP o1 s ((etaA σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂ) (by
    rw [← t, ← m]; ring)
  refine EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.add_conj_eq_one_of_norm_sq_eq (alg_A σ (algebraic_character_of_frobenius_root_character h)) hP ?_ τ
  have q0 : (0 : ℝ) ≤ normOfPlaceUnder k P := by positivity
  exact (congrArg (· ^ 2) n).trans (Real.sq_sqrt q0)

theorem exists_cuspForm_of_unitary_rank_one (π : AutomorphicRepresentationsGL.Cusp k (Fin 1)) (hu : π.Unitary) : ∃ φ : RamanujanSelberg.G k 1 → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ (π.inf τ)) ∧ ∀ v, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := by
  obtain ⟨f, e, hs, hi⟩ := RamanujanSelberg.up k (⟨⟨1, π⟩, one_pos, hu⟩ : AutomorphicRepresentationsGL.UC k)
  obtain ⟨n, p, φ, c⟩ := f
  obtain rfl : n = 1 := e
  exact ⟨φ, c, hi, hs⟩

theorem normalized_roots_mul_eq_one_and_add_eq {q : ℕ} (hq : 0 < q) {A B t : ℂ} (m : A * B = q) (s : A + B = t) :
    ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * A) * ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * B) = 1 ∧
    ((√(q : ℝ) : ℝ) : ℂ) * ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * A + (((√(q : ℝ))⁻¹ : ℝ) : ℂ) * B) = t := by
  have s0 : (√(q : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hq)).ne'
  have s1 : ((√(q : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s0
  have s2 : ((√(q : ℝ) : ℝ) : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  push_cast
  constructor
  · rw [mul_mul_mul_comm, m, ← s2]
    field_simp
  · rw [← mul_add, ← s]
    field_simp

theorem q_eq (P : Ideal Zb) (hP : P.IsMaximal) : RamanujanSelberg.q (PolarisedDeformation.pt k P hP).v = normOfPlaceUnder k P := by
  rw [RamanujanSelberg.q, ← (PolarisedDeformation.pt k P hP).ov]
  rfl

end DerivedPatching.CompatibleSystemDichotomy
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open EllipticTateModule (normOfPlaceUnder)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DerivedPatching.AlgebraicCharacterHecke
open ModularityOverCMFields.AlgebraicHeckeCharacter
variable {K M : Fld} [NumberField K] {a : Ideal Zb → M} {B : Finset ℕ} {Φ : Finset (K →+* Qb)} {μ : IdeleGroup₄ K →* Qbˣ}
  {l : ℕ} [Fact l.Prime]

theorem complex_character_algebraic_weight (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter K DerivedPatching.CompatibleSystemDichotomy.w0 Φ μ) : LocalCoefficients.Alg (etaA σ h) (wt σ Φ) := by
  intro x hx hp
  show (ideleCharacterTimesInfinityType σ Φ μ x)⁻¹ = _
  obtain ⟨U, hU, h1⟩ := h.opn
  have m : μ x = 1 := h1 x (ClassFieldsTheory.B.C0_le hU ⟨hx, hp⟩)
  have e1 : ideleCharacterTimesInfinityType σ Φ μ x = ∏ τ ∈ tS σ Φ, WeilDeligneTheory.R.archimedeanComponentAt τ x := by simp [ideleCharacterTimesInfinityType, m]
  rw [e1, ← Finset.prod_inv_distrib]
  symm
  calc ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ x ^ (-wt σ Φ τ) = ∏ τ, (if τ ∈ tS σ Φ then (WeilDeligneTheory.R.archimedeanComponentAt τ x)⁻¹ else 1) :=
        Finset.prod_congr rfl fun τ _ => by unfold wt; split_ifs <;> simp
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem loc_val (σ : Qb →+* ℂ) (h : DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter K M a B Φ μ) {P : Ideal Zb} (hP : P.IsMaximal)
    {v : HeightOneSpectrum (𝓞 K)} (hv : P.under (𝓞 K) = v.asIdeal) (off : Off B P) {c x : (v.adicCompletion K)ˣ}
    (hc : Valued.v (c : v.adicCompletion K) = WithZero.exp (1 : ℤ))
    (hx : Valued.v (x : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    (((etaA σ (DerivedPatching.CompatibleSystemDichotomy.algebraic_character_of_frobenius_root_character h)).loc v c : ℂˣ) : ℂ) = σ (μ (WeilDeligneTheory.R.atF v x)) := by
  have u1 : Valued.v ((c * x : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_mul, map_mul, hc, hx, ← WithZero.exp_add]
    simp
  have g1 := ((h.good P v hP hv off) (c * x)).1 u1
  rw [map_mul, map_mul, mul_eq_one_iff_eq_inv] at g1
  rw [loc_firstHeckeCharacter, g1]
  simp

theorem ex_th (h : DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter K M a B Φ μ) (ι : Ql l ≃+* ℂ) (σ : Qb →+* ℂ) : ∃ θ : G → Ql l, AutomorphicRepresentationsGL.IsChr (Gal K) θ ∧
    ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : HeightOneSpectrum (𝓞 K)), P.under (𝓞 K) = v.asIdeal → Off B P →
      (l : Zb) ∉ P → ∀ φ, IsFrob K P φ → ∀ x : (v.adicCompletion K)ˣ, Valued.v (x : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
      ι (θ φ) = σ (μ (WeilDeligneTheory.R.atF v x)) := by
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ _ (complex_character_algebraic_weight σ (DerivedPatching.CompatibleSystemDichotomy.algebraic_character_of_frobenius_root_character h)) ι
  refine ⟨fun g => ((ν g : Ol l) : Ql l), hν.rc.1, fun P hP v hv off hl φ hφ x hx => ?_⟩
  obtain rfl : v = (AutomorphicRepresentationsGL.ptk K P hP).v := HeightOneSpectrum.ext (hv.symm.trans (AutomorphicRepresentationsGL.ptk K P hP).ov)
  have Rc := WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil
  let w₀ : (AutomorphicRepresentationsGL.ptk K P hP).W := ⟨φ, WeilDeligneTheory.mem_weilGroup_of_isFrob hφ⟩
  have e := hν.rc.2 P hP hl w₀
  have n0 := (Rc.val _ w₀).trans (congrArg _ (WeilDeligneTheory.deg_frob hφ))
  exact e.trans (loc_val σ h hP hv off n0 hx)
end DerivedPatching.AlgebraicCharacterHecke
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open EllipticTateModule (normOfPlaceUnder IsQuadraticExtensionFld)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DerivedPatching.AlgebraicCharacterHecke
variable {k K : Fld} [NumberField k] [NumberField K] {l : ℕ} [Fact l.Prime]

theorem sq_mem (q : IsQuadraticExtensionFld k K) {g : G} (hg : g ∈ Gal k) : g * g ∈ Gal K := by
  by_cases h : g ∈ Gal K
  · exact mul_mem h h
  · exact q.two g hg g hg h h

theorem odd_not (q : IsQuadraticExtensionFld k K) {g : G} (hg : g ∈ Gal k) (hn : g ∉ Gal K) (m : ℕ) : g ^ (2 * m + 1) ∉ Gal K := by
  rw [pow_succ, pow_mul, sq]
  exact fun h => hn (by simpa using mul_mem (inv_mem (pow_mem (sq_mem q hg) m)) h)

theorem sq_frob (q : IsQuadraticExtensionFld k K) {P : Ideal Zb} (hP : P.IsMaximal) (hI : Ine P ≤ Gal K) {φ : G} (hφ : IsFrob k P φ)
    (hn : φ ∉ Gal K) : IsFrob K P (φ * φ) ∧ normOfPlaceUnder K P = normOfPlaceUnder k P ^ 2 := by
  have := hP
  have W := WeilDeligneTheory.weil
  obtain ⟨a, f, f0, b, c, -, -⟩ := W.sub (AutomorphicRepresentationsGL.ptk k P hP) (AutomorphicRepresentationsGL.ptk K P hP) ⟨q.le, rfl⟩
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob K P
  have m1 : ψ ∈ WeilDeligneTheory.WW K P := WeilDeligneTheory.mem_weilGroup_of_isFrob hψ
  have m2 : ψ ∈ WeilDeligneTheory.WW k P := (a.le m1).1
  have d1 : WeilDeligneTheory.deg k P ψ = f := by
    have t : WeilDeligneTheory.deg k P ψ = f * WeilDeligneTheory.deg K P ψ := c ψ m1
    rw [t, WeilDeligneTheory.deg_frob hψ, mul_one]
  have e1 := WeilDeligneTheory.frob_dec hφ m2
  rw [d1] at e1
  have e2 : φ ^ f ∈ Gal K := by
    have := mul_mem hψ.1 (inv_mem (hI (WeilDeligneTheory.mem_inertia_of_mem_localInertiaGroup e1)))
    simpa using this
  have m3 : φ * φ ∈ WeilDeligneTheory.WW K P := a.ge ⟨mul_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ) (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), sq_mem q hφ.1⟩
  have d0 : WeilDeligneTheory.deg k P (φ * φ) = 2 := by
    have := WeilDeligneTheory.deg_mul (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ) (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
    rw [WeilDeligneTheory.deg_frob hφ] at this; simpa using this
  have d2 : (2 : ℤ) = f * WeilDeligneTheory.deg K P (φ * φ) := d0.symm.trans (c _ m3)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' f
  · have : m = 1 ∧ WeilDeligneTheory.deg K P (φ * φ) = 1 := by
      have t : (m : ℤ) * WeilDeligneTheory.deg K P (φ * φ) = 1 := by push_cast at d2; linarith
      have m0 : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
      have m1 : (m : ℤ) = 1 := (Int.eq_one_or_neg_one_of_mul_eq_one t).resolve_right (by omega)
      rw [m1, one_mul] at t
      exact ⟨by exact_mod_cast m1, t⟩
    obtain ⟨rfl, h2⟩ := this
    exact ⟨(WeilDeligneTheory.deg_eq_one m3).1 h2, b⟩
  · exact absurd (by exact_mod_cast e2) (odd_not q hφ.1 hn m)

variable {M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {Φ : Finset (K →+* Qb)} {μ : IdeleGroup₄ K →* Qbˣ}

theorem inert (h : DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter K M (DerivedPatching.K.aK k K M a) B Φ μ) (q : IsQuadraticExtensionFld k K) {P : Ideal Zb} (hP : P.IsMaximal) (off : Off B P)
    (hI : Ine P ≤ Gal K) {φ : G} (hφ : IsFrob k P φ) (hn : φ ∉ Gal K) {v : HeightOneSpectrum (𝓞 K)}
    (hv : P.under (𝓞 K) = v.asIdeal) {x : (v.adicCompletion K)ˣ}
    (hx : Valued.v (x : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    (μ (WeilDeligneTheory.R.atF v x) : Qb)⁻¹ = -(normOfPlaceUnder k P : Qb) := by
  have g := ((h.good P v hP hv off) x).2 hx
  have e : DerivedPatching.K.aK k K M a P = -2 * (normOfPlaceUnder k P : M) := if_neg fun c => hn (c (WeilDeligneTheory.frob_loc hφ))
  rw [e, (sq_frob q hP hI hφ hn).2] at g
  push_cast at g
  have c2 : ((2 : M) : Qb) = 2 := map_ofNat (algebraMap M Qb) 2
  rw [c2] at g
  have t : ((μ (WeilDeligneTheory.R.atF v x) : Qb)⁻¹ + normOfPlaceUnder k P) ^ 2 = 0 := by linear_combination g
  exact eq_neg_of_add_eq_zero_left (pow_eq_zero_iff (two_ne_zero)|>.1 t)

theorem eps_inv (g : G) : eps l g⁻¹ = (eps l g)⁻¹ := by
  have e := LocalLiftingRing.B.eps_mul (l := l) g g⁻¹
  rw [mul_inv_cancel] at e
  have o : eps l 1 = 1 := by
    have t : (1 : G).toRingEquiv = 1 := rfl
    simp [AutomorphyLiftingStatement.eps, t]
  rw [o] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem sq_val (h : DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter K M (DerivedPatching.K.aK k K M a) B Φ μ) (q : IsQuadraticExtensionFld k K) (ι : Ql l ≃+* ℂ) (σ : Qb →+* ℂ) {θ : G → Ql l}
    (ch : AutomorphicRepresentationsGL.IsChr (Gal K) θ) (fr : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : HeightOneSpectrum (𝓞 K)),
      P.under (𝓞 K) = v.asIdeal → Off B P → (l : Zb) ∉ P → ∀ φ, IsFrob K P φ → ∀ x : (v.adicCompletion K)ˣ,
      Valued.v (x : v.adicCompletion K) = WithZero.exp (-1 : ℤ) → ι (θ φ) = σ (μ (WeilDeligneTheory.R.atF v x)))
    {s : G} (hs : s ∈ Gal k) (hn : s ∉ Gal K) : θ (s⁻¹ * s⁻¹) = -eps l s := by
  let D : G → Ql l := fun g => if g ∈ Gal K then 0 else 1
  have hD : Continuous D := Continuous.if (fun a ha => by
    rw [show frontier {x | x ∈ Gal K} = ∅ from IsClopen.frontier_eq
      ⟨(Gal K).isClosed_of_isOpen (isOpen_Gal K), isOpen_Gal K⟩] at ha
    exact ha.elim) continuous_const continuous_const
  have c1 : ContinuousOn (fun g : G => D g * θ (g⁻¹ * g⁻¹)) (Gal k) := hD.continuousOn.mul
    (ch.2.2.comp (by fun_prop) fun g hg => sq_mem q (inv_mem hg))
  have c2 : ContinuousOn (fun g : G => D g * -eps l g) (Gal k) :=
    hD.continuousOn.mul LocalLiftingRing.B.eps_cont.neg.continuousOn
  obtain ⟨B₀, hB₀⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram K inferInstance
  have e := AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (inferInstance : FiniteDimensional ℚ k) c1 c2
    ⟨B ∪ B₀ ∪ {l}, fun P hP off φ hφ => ?_⟩ hs
  · simpa [D, hn] using e
  have o : Off B P := fun p m => off p (by simp [m])
  have hI := hB₀ P hP fun p m => off p (by simp [m])
  have hl : (l : Zb) ∉ P := off l (by simp) Fact.out
  by_cases m : φ ∈ Gal K
  · simp [D, inv_mem m]
  have m' : φ⁻¹ ∉ Gal K := fun c => m (by simpa using inv_mem c)
  simp only [D, if_neg m', one_mul, inv_inv]
  have hv := (AutomorphicRepresentationsGL.ptk K P hP).ov
  have e1 := fr P hP _ hv o hl _ (sq_frob q hP hI hφ m).1 (SymplecticTransfer.unif _) (ModularityOverCMFields.AlgebraicHeckeCharacter.valued_unif_eq_exp_neg_one _)
  have e2 := inert h q hP o hI hφ m hv (ModularityOverCMFields.AlgebraicHeckeCharacter.valued_unif_eq_exp_neg_one _)
  have e3 : eps l φ = (normOfPlaceUnder k P : Ql l) := LocalLiftingRing.B.eps_frob hP hl hφ
  apply ι.injective
  rw [e1, eps_inv, e3, map_neg, map_inv₀, map_natCast, ← inv_inv (μ _ : Qb), e2, inv_neg]
  simp

theorem eps_ne0 (g : G) : eps l g ≠ 0 := fun e => by
  have t := LocalLiftingRing.B.eps_mul (l := l) g g⁻¹
  rw [mul_inv_cancel, e, zero_mul] at t
  have o : eps l 1 = 1 := by
    have t : (1 : G).toRingEquiv = 1 := rfl
    simp [AutomorphyLiftingStatement.eps, t]
  exact one_ne_zero (o.symm.trans t)

theorem conj_mem_Gal_of_Qd (q : IsQuadraticExtensionFld k K) {s g : G} (hs : s ∈ Gal k) (hn : s ∉ Gal K) (hg : g ∈ Gal K) : s * g * s⁻¹ ∈ Gal K := by
  by_contra c
  have h1 : s * g ∉ Gal K := fun x => hn (by simpa using mul_mem x (inv_mem hg))
  have h2 : s⁻¹ ∉ Gal K := fun x => hn (by simpa using inv_mem x)
  exact c (q.two _ (mul_mem hs (Gal_anti q.le hg)) _ (inv_mem hs) h1 h2)

theorem nrm (q : IsQuadraticExtensionFld k K) {θ : G → Ql l} (ch : AutomorphicRepresentationsGL.IsChr (Gal K) θ)
    (sq : ∀ s ∈ Gal k, s ∉ Gal K → θ (s⁻¹ * s⁻¹) = -eps l s) {s g : G} (hs : s ∈ Gal k) (hn : s ∉ Gal K)
    (hg : g ∈ Gal K) : θ g * θ (s * g * s⁻¹) = eps l g⁻¹ := by
  have a1 := sq s⁻¹ (inv_mem hs) fun x => hn (by simpa using inv_mem x)
  have hgs : g * s ∉ Gal K := fun x => hn (by simpa using mul_mem (inv_mem hg) x)
  have a2 := sq (g * s)⁻¹ (inv_mem (mul_mem (Gal_anti q.le hg) hs)) fun x => hgs (by simpa using inv_mem x)
  have m := conj_mem_Gal_of_Qd q hs hn hg
  have e : g * s * (g * s) = g * (s * g * s⁻¹) * (s * s) := by group
  rw [inv_inv] at a1 a2
  rw [e, ch.1 _ (mul_mem hg m) _ (sq_mem q hs), ch.1 _ hg _ m, a1, eps_inv, eps_inv, LocalLiftingRing.B.eps_mul] at a2
  have n1 := eps_ne0 (l := l) s
  have n2 := eps_ne0 (l := l) g
  rw [eps_inv]
  field_simp at a2 ⊢
  linear_combination -a2

theorem cl2 (q : IsQuadraticExtensionFld k K) (h : DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter K M (DerivedPatching.K.aK k K M a) B Φ μ) : ∃ B₂ : Finset ℕ, ∀ (P : Ideal Zb) (s : G)
    (v v' : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) (x' : (v'.adicCompletion K)ˣ), P.IsMaximal → Off B₂ P →
    s ∈ Gal k → s ∉ Gal K → P.under (𝓞 K) = v.asIdeal → (s • P).under (𝓞 K) = v'.asIdeal →
    Valued.v (x : v.adicCompletion K) = WithZero.exp (-1 : ℤ) → Valued.v (x' : v'.adicCompletion K) = WithZero.exp (-1 : ℤ) →
    (μ (WeilDeligneTheory.R.atF v x) : Qb) * μ (WeilDeligneTheory.R.atF v' x') * normOfPlaceUnder K P = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ : Nonempty (Ql 2 ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota 2
  let σ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨θ, ch, fr⟩ := ex_th (l := 2) h ι σ
  refine ⟨B ∪ {2}, fun P s v v' x x' hP off hs hn hv hv' hx hx' => ?_⟩
  have o : Off B P := fun p m => off p (by simp [m])
  have o' : Off (B ∪ {2}) (s • P) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul off
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have t : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s K K := fun g => ⟨conj_mem_Gal_of_Qd q hs hn, fun c => by
    simpa [mul_assoc] using conj_mem_Gal_of_Qd q (inv_mem hs) (fun c => hn (by simpa using inv_mem c)) c⟩
  have f' : IsFrob K (s • P) (s * φ * s⁻¹) := t.frob.2 (by simpa [mul_assoc] using hφ)
  have e1 := fr P hP v hv o (off 2 (by simp) Nat.prime_two) φ hφ x hx
  have e2 := fr (s • P) (WeilDeligneTheory.smul_max hP s) v' hv' (fun p m => o' p (by simp [m])) (o' 2 (by simp) Nat.prime_two) _ f' x' hx'
  have e3 := nrm q ch (fun s hs hn => sq_val h q ι σ ch fr hs hn) hs hn hφ.1
  have e4 : eps 2 φ = (normOfPlaceUnder K P : Ql 2) := LocalLiftingRing.B.eps_frob hP (off 2 (by simp) Nat.prime_two) hφ
  have q0 : (normOfPlaceUnder K P : ℂ) ≠ 0 := by
    have := WeilDeligneTheory.one_lt_residueCard₁₃ K P
    exact_mod_cast (show normOfPlaceUnder K P ≠ 0 from by have : 1 < normOfPlaceUnder K P := this; omega)
  apply σ.injective
  rw [map_mul, map_mul, ← e1, ← e2, ← map_mul, e3, eps_inv, e4, map_inv₀, map_natCast, map_natCast, map_one]
  exact inv_mul_cancel₀ q0

end DerivedPatching.AlgebraicCharacterHecke
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R ClassFieldsTheory.R IsDedekindDomain NumberField Filter WithZero
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DerivedPatching.AlgebraicCharacterHecke
variable {K : Type} [Field K] [NumberField K]

def cq (w : HeightOneSpectrum (𝓞 K)) : ℚˣ := Units.mk0 (Ideal.absNorm w.asIdeal : ℚ) (by
  exact Nat.cast_ne_zero.2 fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e))

theorem principal_idele_value_eq_absNorm {x : 𝓞 K} {u : Kˣ} (e : (u : K) = x) : (pr cq (principalIdele₄ K u) : ℚ) = Ideal.absNorm (Ideal.span {x}) := by
  have x0 : x ≠ 0 := fun h => u.ne_zero (by rw [e, h]; rfl)
  have hI : Ideal.span {x} ≠ 0 := by simpa using x0
  let f : Ideal (𝓞 K) →* ℚ := (Nat.castRingHom _).toMonoidHom.comp Ideal.absNorm.toMonoidHom
  change _ = f _
  rw [← Ideal.finprod_heightOneSpectrum_factorization hI, f.map_finprod (Ideal.hasFiniteMulSupport hI), orderPowProd_apply]
  refine ((Units.coeHom _).map_finprod (hasFiniteMulSupport_pow_order (cq (K := K)) (principalIdele₄ K u))).trans (finprod_congr fun v => ?_)
  have h1 : od (evI v (principalIdele₄ K u)) = ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors : ℕ) := by
    rw [completion_ord_eq_iff, ideleComponent_principalIdele₂]
    refine (val_alg v u).trans ?_
    rw [e, show v.valuation K (x : K) = v.intValuation x from v.valuation_of_algebraMap x, v.intValuation_if_neg x0]
  rw [h1, zpow_natCast, HeightOneSpectrum.maxPowDividing, map_pow, map_pow]
  rfl

theorem ex_u {μ : IdeleGroup₄ K →* Qbˣ} (hU : ∃ U : Subgroup (IdeleGroup₄ K), IsOpen (U : Set (IdeleGroup₄ K)) ∧ ∀ u ∈ U, μ u = 1) (y : IdeleGroup₄ K) :
    ∃ (H : ℕ) (u : Kˣ), 0 < H ∧ μ (principalIdele₄ K u) = μ y ^ H ∧ pr cq (principalIdele₄ K u) = pr cq y ^ H ∧
      ∀ w, od (evI w (principalIdele₄ K u)) = H * od (evI w y) := by
  obtain ⟨U, hU, h1⟩ := hU
  let W : Subgroup (IdeleGroup₄ K) := U ⊓ IdelesUnitOutside₂ ∅
  have oW : IsOpen (W : Set (IdeleGroup₄ K)) := hU.inter (isOpen_idelesUnitOutside ∅)
  let Z : Subgroup (IdeleGroup₄ K) := W ⊔ (principalIdele₄ K).range
  have oZ : IsOpen (Z : Set (IdeleGroup₄ K)) := Subgroup.isOpen_mono le_sup_left oW
  have fi := ClassFieldsTheory.B.fin_idx oZ le_sup_right
  obtain ⟨a, ha, b, ⟨u, rfl⟩, e⟩ := Subgroup.mem_sup.1 (Subgroup.pow_index_mem Z y)
  refine ⟨Z.index, u, Nat.pos_of_ne_zero fi.index_ne_zero, ?_, ?_, fun w => ?_⟩
  · have := congrArg μ e
    rwa [map_mul, h1 a ha.1, one_mul, map_pow] at this
  · have := congrArg (pr cq) e
    rwa [map_mul, show pr cq a = 1 from unitIdeles_le_ker_orderPowProd cq ha.2, one_mul, map_pow] at this
  · have := congrArg (fun t => od (evI w t)) e
    have a0 : od (evI w a) = 0 := mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 ha.2 w (Set.notMem_empty _))
    simp only [map_mul, map_pow, completion_ord_mul, a0, zero_add] at this
    rw [this, ← zpow_natCast, completion_ord_zpow]

theorem order_uniformizer_idele_nonneg_and_eq_zero (v : HeightOneSpectrum (𝓞 K)) {x : (v.adicCompletion K)ˣ}
    (hx : Valued.v (x : v.adicCompletion K) = exp (-1 : ℤ)) (w : HeightOneSpectrum (𝓞 K)) :
    0 ≤ od (evI w (atF v x)) ∧ (w ≠ v → od (evI w (atF v x)) = 0) := by
  by_cases e : w = v
  · subst e
    rw [(localIdele_spec w x).self, show od x = 1 from completion_ord_eq_iff.2 hx]
    simp
  · rw [(localIdele_spec v x).ne e, show od (1 : (w.adicCompletion K)ˣ) = 0 from (CompletionUnits w).one_mem]
    simp

theorem ex_z {μ : IdeleGroup₄ K →* Qbˣ} (hU : ∃ U : Subgroup (IdeleGroup₄ K), IsOpen (U : Set (IdeleGroup₄ K)) ∧ ∀ u ∈ U, μ u = 1)
    {v v' : HeightOneSpectrum (𝓞 K)} {x : (v.adicCompletion K)ˣ} {x' : (v'.adicCompletion K)ˣ}
    (hx : Valued.v (x : v.adicCompletion K) = exp (-1 : ℤ)) (hx' : Valued.v (x' : v'.adicCompletion K) = exp (-1 : ℤ)) :
    ∃ (H : ℕ) (u : Kˣ) (z : 𝓞 K), 0 < H ∧ (u : K) = z ∧ μ (principalIdele₄ K u) = (μ (atF v x) * μ (atF v' x')) ^ H ∧
      Ideal.absNorm (Ideal.span {z}) = (Ideal.absNorm v.asIdeal * Ideal.absNorm v'.asIdeal) ^ H ∧
      ∀ w : HeightOneSpectrum (𝓞 K), z ∈ w.asIdeal → w = v ∨ w = v' := by
  obtain ⟨H, u, h0, e1, e2, e3⟩ := ex_u hU (atF v x * atF v' x')
  have V : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K (u : K) = exp (-od (evI w (principalIdele₄ K u))) := fun w => by
    have := completion_ord_eq_iff.1 (rfl : od (evI w (principalIdele₄ K u)) = _)
    rw [ideleComponent_principalIdele₂] at this
    exact (val_alg w u).symm.trans this
  have E : ∀ w, od (evI w (principalIdele₄ K u)) = H * (od (evI w (atF v x)) + od (evI w (atF v' x'))) := fun w => by
    rw [e3, map_mul, completion_ord_mul]
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (u : K) fun w => by
    rw [V, E, ← exp_zero]
    refine exp_le_exp.2 (neg_nonpos.2 (mul_nonneg (by positivity) (add_nonneg (order_uniformizer_idele_nonneg_and_eq_zero v hx w).1 (order_uniformizer_idele_nonneg_and_eq_zero v' hx' w).1)))
  refine ⟨H, u, z, h0, hz.symm, by rw [e1, map_mul], ?_, fun w hw => ?_⟩
  · have a1 : atF v x = atI v x := WeilDeligneTheory.R.eq_of_isLocalIdeleAtFinitePlace (localIdele_spec v x) (isLocalIdeleAtFinitePlace_localIdele v x)
    have a2 : atF v' x' = atI v' x' := WeilDeligneTheory.R.eq_of_isLocalIdeleAtFinitePlace (localIdele_spec v' x') (isLocalIdeleAtFinitePlace_localIdele v' x')
    have t := principal_idele_value_eq_absNorm (x := z) (u := u) hz.symm
    rw [e2, map_mul, a1, a2, orderPowProd_localIdele, orderPowProd_localIdele, show od x = 1 from completion_ord_eq_iff.2 hx, show od x' = 1 from completion_ord_eq_iff.2 hx'] at t
    have : ((Ideal.absNorm (Ideal.span {z}) : ℕ) : ℚ) = ((Ideal.absNorm v.asIdeal * Ideal.absNorm v'.asIdeal) ^ H : ℕ) := by
      rw [← t]
      simp [cq]
    exact_mod_cast this
  · by_contra c
    have c : w ≠ v ∧ w ≠ v' := ⟨fun e => c (Or.inl e), fun e => c (Or.inr e)⟩
    have l1 : w.valuation K (u : K) < 1 := hz ▸ (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) w z).2 hw
    rw [V, E, (order_uniformizer_idele_nonneg_and_eq_zero v hx w).2 c.1, (order_uniformizer_idele_nonneg_and_eq_zero v' hx' w).2 c.2] at l1
    simp at l1

theorem fin_arith {R T : Type} [CommRing R] [IsDomain R] (I : Ideal R) [I.IsPrime] [Fintype T] (Φ : Finset T) (A : T → R)
    {τ τ' : T} (ne : τ ≠ τ') (hA : ∀ t, t ≠ τ → t ≠ τ' → A t ∉ I) {Q Q' n : R} {H : ℕ} (hH : 0 < H) (hQ : Q ∈ I) (hQ' : Q' ∈ I)
    (Q0 : Q ≠ 0) (E : ∏ t ∈ Φ, A t = Q ^ H) (N : ∏ t, A t = n) (hn : n = (Q * Q') ^ H ∨ n = -(Q * Q') ^ H) :
    τ ∈ Φ ↔ τ' ∉ Φ := by
  have pr_not : ∀ S : Finset T, τ ∉ S → τ' ∉ S → ∏ t ∈ S, A t ∉ I := fun S h1 h2 h => by
    obtain ⟨t, m, e⟩ := (Ideal.IsPrime.prod_mem_iff (p := I)).1 h
    exact hA t (fun c => h1 (c ▸ m)) (fun c => h2 (c ▸ m)) e
  have pw : ∀ {X : R}, X ∈ I → X ^ H ∈ I := fun h => Ideal.pow_mem_of_mem _ h _ hH
  constructor
  · intro h1 h2
    have m1 : τ' ∈ Φ.erase τ := Finset.mem_erase.2 ⟨ne.symm, h2⟩
    have m2 : τ' ∈ (Finset.univ : Finset T).erase τ := Finset.mem_erase.2 ⟨ne.symm, Finset.mem_univ _⟩
    have e1 := E
    have e2 := N
    rw [← Finset.mul_prod_erase Φ A h1, ← Finset.mul_prod_erase _ A m1] at e1
    rw [← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ τ), ← Finset.mul_prod_erase _ A m2] at e2
    set rS := ∏ t ∈ (Φ.erase τ).erase τ', A t
    set rU := ∏ t ∈ ((Finset.univ : Finset T).erase τ).erase τ', A t
    have nS : rS ∉ I := pr_not _ (fun c => (Finset.mem_erase.1 (Finset.mem_erase.1 c).2).1 rfl) (fun c => (Finset.mem_erase.1 c).1 rfl)
    have nU : rU ∉ I := pr_not _ (fun c => (Finset.mem_erase.1 (Finset.mem_erase.1 c).2).1 rfl) (fun c => (Finset.mem_erase.1 c).1 rfl)
    have t : Q ^ H * rU = n * rS := by rw [← e1, ← e2]; ring
    have Qh : Q ^ H ≠ 0 := pow_ne_zero _ Q0
    rcases hn with rfl | rfl
    · have : rU = Q' ^ H * rS := mul_left_cancel₀ Qh (by rw [t, mul_pow]; ring)
      exact nU (this ▸ I.mul_mem_right _ (pw hQ'))
    · have : rU = -Q' ^ H * rS := mul_left_cancel₀ Qh (by rw [t, mul_pow]; ring)
      exact nU (this ▸ I.mul_mem_right _ (by simpa using pw hQ'))
  · intro h2
    by_contra h1
    exact pr_not Φ h1 h2 (E ▸ pw hQ)

end DerivedPatching.AlgebraicCharacterHecke
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DerivedPatching.QuadraticInductionSatake
open AutomorphicRepresentationsGL (Hecke CycExt)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
open EllipticTateModule (normOfPlaceUnder IsQuadraticExtensionFld)
open PolarisedDeformation (pt)
open EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
open ModularityOverCMFields.AlgebraicHeckeCharacter
open BaseChangeAndInduction (lch)
variable {k K : Fld} [NumberField k] [NumberField K] {s : G} {σ₀ : K ≃+* K} {ξ : Hecke k}
  {Φ : Finset (K →+* Qb)} {μ : IdeleGroup₄ K →* Qbˣ} {W : WeierstrassCurve Qb}

theorem isTotallyComplex_of_Qd [IsCMField k] (hQ : IsQuadraticExtensionFld k K) : IsTotallyComplex K := by
  have := IsCMField.to_isTotallyComplex (K := k)
  let _ : Algebra k K := (IntermediateField.inclusion hQ.le).toRingHom.toAlgebra
  exact isTotallyComplex_of_algebra k K

theorem inf_one' [IsTotallyComplex K]
    (h : ∃ U : Subgroup (IdeleGroup₄ K), IsOpen (U : Set (IdeleGroup₄ K)) ∧ ∀ u ∈ U, μ u = 1) (x : IdeleGroup₄ K) (hx : x.2 = 1) :
    μ x = 1 := by
  obtain ⟨U, hU, h1⟩ := h
  have hc : Continuous (gC (k := K)) := (continuous_const.prodMk continuous_id).prodMk continuous_const
  let H : Subgroup ({w : InfinitePlace K // w.IsComplex} → ℂˣ) := U.comap gC
  have ho : IsOpen (H : Set ({w : InfinitePlace K // w.IsComplex} → ℂˣ)) := hU.preimage hc
  have e : (H : Set ({w : InfinitePlace K // w.IsComplex} → ℂˣ)) = Set.univ :=
    IsClopen.eq_univ ⟨Subgroup.isClosed_of_isOpen H ho, ho⟩ ⟨1, H.one_mem⟩
  have r : x.1.1 = 1 := funext fun w => absurd w.2
    (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))
  have xe : x = gC x.1.2 := Prod.ext (Prod.ext r rfl) hx
  rw [xe]
  have m : x.1.2 ∈ (H : Set ({w : InfinitePlace K // w.IsComplex} → ℂˣ)) := by rw [e]; trivial
  exact h1 _ m

theorem alg_A' [IsTotallyComplex K] (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter K W Φ μ) : LocalCoefficients.Alg (etaA σ h) (wt σ Φ) := by
  intro x hx _
  show (ideleCharacterTimesInfinityType σ Φ μ x)⁻¹ = _
  have m : μ x = 1 := inf_one' h.opn x hx
  have e1 : ideleCharacterTimesInfinityType σ Φ μ x = ∏ τ ∈ tS σ Φ, WeilDeligneTheory.R.archimedeanComponentAt τ x := by simp [ideleCharacterTimesInfinityType, m]
  rw [e1, ← Finset.prod_inv_distrib]
  symm
  calc ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ x ^ (-wt σ Φ τ) = ∏ τ, (if τ ∈ tS σ Φ then (WeilDeligneTheory.R.archimedeanComponentAt τ x)⁻¹ else 1) :=
        Finset.prod_congr rfl fun τ _ => by unfold wt; split_ifs <;> simp
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem lift_emb (σ : Qb →+* ℂ) (τ : K →+* ℂ) : ∃ φ : K →+* Qb, σ.comp φ = τ := by
  have i : Function.Injective fun φ : K →+* Qb => σ.comp φ := fun a b e =>
    RingHom.ext fun x => σ.injective (RingHom.congr_fun e x)
  exact ((Fintype.bijective_iff_injective_and_card _).2
    ⟨i, by rw [NumberField.Embeddings.card K Qb, NumberField.Embeddings.card K ℂ]⟩).2 τ

theorem comp_mem_transported_type_iff (σ : Qb →+* ℂ) (φ : K →+* Qb) : σ.comp φ ∈ tS σ Φ ↔ φ ∈ Φ := by
  refine ⟨fun m => ?_, fun m => Finset.mem_image_of_mem _ m⟩
  obtain ⟨ψ, h, e⟩ := Finset.mem_image.1 m
  rwa [← show ψ = φ from RingHom.ext fun x => σ.injective (RingHom.congr_fun e x)]

theorem off_of_ev {p : AutomorphicTensorProduct.Pl k → Prop} (h : ∀ᶠ v in Filter.cofinite, p v) :
    ∃ B : Finset ℕ, ∀ P hP, DworkFamily.St.Off B P → p (pt k P hP).v := by
  have hp : ∀ v : HeightOneSpectrum (𝓞 k), ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have := hP
    obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
    exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP⟩
  choose c c1 c2 using hp
  refine ⟨(Filter.eventually_cofinite.1 h).toFinset.image c, fun P hP o => ?_⟩
  by_contra n
  refine o _ (Finset.mem_image_of_mem c ((Set.Finite.mem_toFinset _).2 n)) (c1 _) ?_
  have := c2 (pt k P hP).v
  rw [← (pt k P hP).ov] at this
  exact (CharactersWithLocalConditions.nat_mem_under k P _).1 this

theorem unr_ev (ξ : Hecke k) : ∀ᶠ v in Filter.cofinite, ξ.Unr v :=
  (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ξ.cusp).mono fun _ h => (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc ξ _)).1 h

theorem off_smul {B : Finset ℕ} {P : Ideal Zb} (g : G) (o : DworkFamily.St.Off B P) : DworkFamily.St.Off B (g • P) := fun p m hp c => by
  have e' : g⁻¹ • (p : Zb) = (p : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, e'] at c
  exact o p m hp c

theorem residue_degree_dichotomy (hQ : IsQuadraticExtensionFld k K) (C : CycExt k K 2 s σ₀ ξ) {P : Ideal Zb} (hP : P.IsMaximal) (hu : ξ.Unr (pt k P hP).v) :
    (normOfPlaceUnder K P = normOfPlaceUnder k P ∧ loc k P ≤ Gal K ∧ AutomorphicTensorProduct.SplitIn C.le (pt k P hP).v ∧ ∃ (g : G) (Q : Ideal Zb) (hq : Q.IsMaximal),
      Q = g • P ∧ normOfPlaceUnder K Q = normOfPlaceUnder k P ∧ g ∈ Gal k ∧ g ∉ Gal K ∧ (pt K P hP).v ≠ (pt K Q hq).v ∧
      BaseChangeAndInduction.ov C.le (pt k P hP).v = {(pt K P hP).v, (pt K Q hq).v}) ∨
    (normOfPlaceUnder K P = normOfPlaceUnder k P ^ 2 ∧ ¬ loc k P ≤ Gal K ∧ BaseChangeAndInduction.ov C.le (pt k P hP).v = {(pt K P hP).v} ∧
      (lch ξ (pt k P hP).v (SymplecticTransfer.unif _) : ℂ) = -1) := by
  have le := C.le
  rcases _root_.TotallyRealFunctoriality.sgn C hu (TotallyRealModularity.EulerPolynomialCoefficients.placeBelow_placeOfPrime C.le P hP) with ⟨f1, hsp, -⟩ | ⟨f2, ho, vs⟩
  · left
    have qe : normOfPlaceUnder K P = normOfPlaceUnder k P := by rw [qP_eq_qP_pow_fd C.le P hP, f1, pow_one]
    have h1 : AutomorphicTensorProduct.und C.le (pt K P hP).v = (pt k P hP).v := TotallyRealModularity.EulerPolynomialCoefficients.placeBelow_placeOfPrime C.le P hP
    have pl := AutomorphicTensorProduct.places k K 2 s σ₀ ξ C Nat.prime_two (pt k P hP).v
    have card : (BaseChangeAndInduction.ov C.le (pt k P hP).v).card = 2 := by
      have e1 : {w | AutomorphicTensorProduct.und C.le w = (pt k P hP).v} = ↑(BaseChangeAndInduction.ov C.le (pt k P hP).v) := by
        ext w; exact (pl.1 w).symm
      have e2 : {w | AutomorphicTensorProduct.und C.le w = (pt k P hP).v}.ncard = k.relfinrank K := hsp
      rw [e1, Set.ncard_coe_finset, AutomorphicTensorProduct.relfinrank_cyc C Nat.prime_two] at e2
      exact e2
    obtain ⟨a₁, b₁, hab, ho⟩ := Finset.card_eq_two.1 card
    have m₁ : (pt K P hP).v ∈ BaseChangeAndInduction.ov C.le (pt k P hP).v := (pl.1 _).2 h1
    obtain ⟨w₂, hne, ho'⟩ : ∃ w₂, (pt K P hP).v ≠ w₂ ∧ BaseChangeAndInduction.ov C.le (pt k P hP).v = {(pt K P hP).v, w₂} := by
      rw [ho] at m₁
      rcases Finset.mem_insert.1 m₁ with e' | e'
      · exact ⟨b₁, e' ▸ hab, by rw [ho, e']⟩
      · have e'' := Finset.mem_singleton.1 e'
        exact ⟨a₁, e'' ▸ hab.symm, by rw [ho, e'', Finset.pair_comm]⟩
    have hw₂ : AutomorphicTensorProduct.und C.le w₂ = (pt k P hP).v := (pl.1 w₂).1 (by rw [ho']; simp)
    obtain ⟨Q, hq, rfl⟩ : ∃ Q hQ, (pt K Q hQ).v = w₂ := ⟨_, _, LocalLanglandsCorrespondence.pg.place_point_of_placePoint w₂⟩
    have vv : (pt k Q hq).v = (pt k P hP).v := (TotallyRealModularity.EulerPolynomialCoefficients.placeBelow_placeOfPrime C.le Q hq).symm.trans hw₂
    obtain ⟨gK, gQ⟩ := WeilDeligneTheory.weil.mv (pt k P hP) (pt k Q hq) le_rfl ((pt k Q hq).ov.trans (congrArg _ vv))
    obtain ⟨g, hgd⟩ : ∃ g, g = WeilDeligneTheory.mv (pt k P hP) (pt k Q hq) := ⟨_, rfl⟩
    rw [← hgd] at gK gQ
    change Q = g • P at gQ
    have sep : ∀ x : G, x ∈ Gal K → Q ≠ x • P := fun x c e => hne (HeightOneSpectrum.ext (by
      have e3 : Q.under (𝓞 K) = P.under (𝓞 K) := by rw [e]; exact under_smul c P
      exact (pt K P hP).ov.symm.trans (e3.symm.trans (pt K Q hq).ov)))
    have qQ : normOfPlaceUnder K Q = normOfPlaceUnder k P := by
      have := BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree C.le (pt K Q hq).v
      rw [hw₂, ((pl.2.2.2.2.2.1 _ hw₂).2.2.2 hsp).1, pow_one, qv_pt_eq_qP, qv_pt_eq_qP] at this
      exact_mod_cast this
    refine ⟨qe, fun x hx => ?_, hsp, g, Q, hq, gQ, qQ, gK, fun c => sep g c gQ, hne, ho'⟩
    by_contra c
    have gL : g ∉ Gal K := fun c => sep g c gQ
    refine sep _ (hQ.two g gK x hx.2 gL c) ?_
    rw [mul_smul, show x • P = P from hx.1, gQ]
  · right
    have q2 : normOfPlaceUnder K P = normOfPlaceUnder k P ^ 2 := by rw [qP_eq_qP_pow_fd C.le P hP, f2]
    obtain ⟨φ, hφ⟩ := ex_frob (M := k) P hP
    exact ⟨q2, fun c => (isFrob_mul_self_of_inert hQ hP hφ q2).1 (c (WeilDeligneTheory.frob_loc hφ)), ho, vs⟩

end DerivedPatching.QuadraticInductionSatake
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DerivedPatching.QuadraticInductionSatake
open AutomorphicRepresentationsGL (Hecke CycExt)
open EllipticTateModule (normOfPlaceUnder IsQuadraticExtensionFld)
open PolarisedDeformation (pt)
open EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
open DerivedPatching.CompatibleSystemDichotomy
variable {k K : Fld} [NumberField k] [NumberField K] {s : G} {σ₀ : K ≃+* K} {ξ : Hecke k}

theorem sat_split (C : CycExt k K 2 s σ₀ ξ) {χ : Hecke K} (uχ : (EllipticTateModule.UnitaryHeckeCharacterCM.hf χ).cusp.Unitary) {A : AutomorphicTensorProduct.Isob k} (uA : AutomorphicTensorProduct.Unit A)
    (ex : BaseChangeAndInduction.ExactInductionAtSplit C.le {AutomorphicTensorProduct.cf (EllipticTateModule.UnitaryHeckeCharacterCM.hf χ).cusp one_pos} A) {P Q : Ideal Zb} {hP : P.IsMaximal} {hq : Q.IsMaximal}
    (hsp : AutomorphicTensorProduct.SplitIn C.le (pt k P hP).v) (hne : (pt K P hP).v ≠ (pt K Q hq).v)
    (ho : BaseChangeAndInduction.ov C.le (pt k P hP).v = {(pt K P hP).v, (pt K Q hq).v}) (qe : normOfPlaceUnder K P = normOfPlaceUnder k P) (qQ : normOfPlaceUnder K Q = normOfPlaceUnder k P)
    (u₁ : χ.Unr (pt K P hP).v) (u₂ : χ.Unr (pt K Q hq).v) {t : ℂ}
    (m : (χ.loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂ) * χ.loc (pt K Q hq).v (SymplecticTransfer.unif _) = normOfPlaceUnder k P)
    (su : (χ.loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂ) + χ.loc (pt K Q hq).v (SymplecticTransfer.unif _) = t) :
    AutomorphicTensorProduct.SphI A (pt k P hP).v ∧ ∃ α β : ℂ, AutomorphicTensorProduct.satI A (pt k P hP).v = {α, β} ∧ α * β = 1 ∧
      (√(normOfPlaceUnder k P) : ℝ) * (α + β) = t := by
  obtain ⟨z₁, b₁, e₁, y₁⟩ := unr_z uχ (hf_unr u₁)
  obtain ⟨z₂, b₂, e₂, y₂⟩ := unr_z uχ (hf_unr u₂)
  obtain ⟨sph, sat⟩ := split_sat C uA ex hsp hne ho b₁ b₂ e₁ e₂
  have q1 : (SymplecticTransfer.qv (pt K P hP).v : ℝ) = SymplecticTransfer.qv (pt k P hP).v := by rw [qv_pt_eq_qP, qv_pt_eq_qP, qe]
  have q2 : (SymplecticTransfer.qv (pt K Q hq).v : ℝ) = SymplecticTransfer.qv (pt k P hP).v := by rw [qv_pt_eq_qP, qv_pt_eq_qP, qQ]
  have A1 : ((SymplecticTransfer.qv (pt k P hP).v : ℝ) : ℂ) ^ (-z₁) =
      (((√(normOfPlaceUnder k P : ℝ))⁻¹ : ℝ) : ℂ) * χ.loc (pt K P hP).v (SymplecticTransfer.unif _) := by
    rw [← q1, y₁, hf_unif, qv_pt_eq_qP, qe]
  have A2 : ((SymplecticTransfer.qv (pt k P hP).v : ℝ) : ℂ) ^ (-z₂) =
      (((√(normOfPlaceUnder k P : ℝ))⁻¹ : ℝ) : ℂ) * χ.loc (pt K Q hq).v (SymplecticTransfer.unif _) := by
    rw [← q2, y₂, hf_unif, qv_pt_eq_qP, qQ]
  have V := normalized_roots_mul_eq_one_and_add_eq (q_pos k P hP) m su
  refine ⟨sph, _, _, sat, ?_, ?_⟩
  · rw [A1, A2]; exact V.1
  · rw [A1, A2]; exact V.2

theorem sat_inert (C : CycExt k K 2 s σ₀ ξ) {χ : Hecke K} (uχ : (EllipticTateModule.UnitaryHeckeCharacterCM.hf χ).cusp.Unitary) {A : AutomorphicTensorProduct.Isob k} (uA : AutomorphicTensorProduct.Unit A)
    (wai : AutomorphicTensorProduct.IsWeakAutomorphicInduction C.le {AutomorphicTensorProduct.cf (EllipticTateModule.UnitaryHeckeCharacterCM.hf χ).cusp one_pos} A) {P : Ideal Zb} {hP : P.IsMaximal}
    (ho : BaseChangeAndInduction.ov C.le (pt k P hP).v = {(pt K P hP).v}) (hu : ξ.Unr (pt k P hP).v)
    (hs : (BaseChangeAndInduction.lch ξ (pt k P hP).v (SymplecticTransfer.unif _) : ℂ) = -1) (q2 : normOfPlaceUnder K P = normOfPlaceUnder k P ^ 2) (u : χ.Unr (pt K P hP).v)
    (val : (χ.loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂ) = -(normOfPlaceUnder k P : ℂ)) :
    AutomorphicTensorProduct.SphI A (pt k P hP).v ∧ ∃ α β : ℂ, AutomorphicTensorProduct.satI A (pt k P hP).v = {α, β} ∧ α * β = 1 ∧
      (√(normOfPlaceUnder k P) : ℝ) * (α + β) = 0 := by
  obtain ⟨z, b, e₁, y⟩ := unr_z uχ (hf_unr u)
  obtain ⟨sph, sat⟩ := inert_sat C uχ uA wai ho hu hs b e₁
  have qpos := q_pos k P hP
  have v1 : ((SymplecticTransfer.qv (pt K P hP).v : ℝ) : ℂ) ^ (-z) = -1 := by
    rw [y, hf_unif, val, qv_pt_eq_qP, q2]
    have : √(((normOfPlaceUnder k P ^ 2 : ℕ) : ℝ)) = normOfPlaceUnder k P := by
      push_cast; exact Real.sqrt_sq (by positivity)
    rw [this]
    have hq' : ((normOfPlaceUnder k P : ℕ) : ℂ) ≠ 0 := by exact_mod_cast qpos.ne'
    push_cast
    field_simp
  have qq : (SymplecticTransfer.qv (pt K P hP).v : ℝ) = (SymplecticTransfer.qv (pt k P hP).v : ℝ) ^ 2 := by
    rw [qv_pt_eq_qP, qv_pt_eq_qP, q2]; push_cast; rfl
  rw [qq, BaseChangeAndInduction.SplitPlaceTransport.cpow_fd (SymplecticTransfer.residueCard_pos₃ _)] at v1
  refine ⟨sph, _, _, sat, ?_, ?_⟩
  · linear_combination -v1
  · simp

theorem dbl {x y q : ℂ} (h1 : x + y = -2 * q) (h2 : x * y = q ^ 2) : x = -q := by
  have : (x + q) ^ 2 = 0 := by linear_combination x * h1 - h2
  linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 this

end DerivedPatching.QuadraticInductionSatake

open DerivedPatching.QuadraticInductionSatake DerivedPatching.CompatibleSystemDichotomy ModularityOverCMFields.AlgebraicHeckeCharacter EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius in
open EllipticTateModule (normOfPlaceUnder) in
open PolarisedDeformation (pt) in
theorem DerivedPatching.K.induced_from_quadratic (h : DerivedPatching.K.CharacterMulConjugateEqNorm) : DerivedPatching.K.SystemAutomorphicInduction := by
  intro k K M N _ _ _ a B B' B₁ b Φ μ D hQ hv hA s
  obtain ⟨r1, B₂, r2⟩ := h k K M a B₁ Φ μ hQ hA
  obtain ⟨σ, hσ⟩ := ext_emb s
  have tc := isTotallyComplex_of_Qd hQ
  obtain ⟨s₀, σ₀, ξ, C⟩ := ex_cyc hQ
  obtain ⟨Bu, hBu⟩ := off_of_ev (unr_ev ξ)
  have oo : ∀ {P}, Off (B ∪ B' ∪ B₁ ∪ B₂ ∪ Bu) P → Off B P ∧ Off B' P ∧ Off B₁ P ∧ Off B₂ P ∧ Off Bu P := fun o =>
    ⟨fun p m => o p (by simp [m]), fun p m => o p (by simp [m]), fun p m => o p (by simp [m]),
      fun p m => o p (by simp [m]), fun p m => o p (by simp [m])⟩
  have inV : ∀ P (hP : P.IsMaximal), Off B₁ P → normOfPlaceUnder K P = normOfPlaceUnder k P ^ 2 → ¬ loc k P ≤ Gal K →
      ((etaA σ (algebraic_character_of_frobenius_root_character hA)).loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂ) = -(normOfPlaceUnder k P : ℂ) := fun P hP o q2 nl => by
    obtain ⟨-, -, m, t⟩ := good' σ hA hP o
    rw [hσ, DerivedPatching.K.aK, if_neg nl] at t
    refine dbl (t.trans (by rw [map_mul, map_neg, map_ofNat, map_natCast])) (m.trans (by rw [q2]; push_cast; rfl))
  have pr : ∀ τ, wt σ Φ τ + wt σ Φ (AutomorphicRepresentationsGL.conjugation₂ τ) = 1 := by
    obtain ⟨P, hP, hO⟩ := ex_off (B ∪ B' ∪ B₁ ∪ B₂ ∪ Bu)
    obtain ⟨o1, -, o3, -, o5⟩ := oo hO
    refine EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.add_conj_eq_one_of_norm_sq_eq (alg_A' σ (algebraic_character_of_frobenius_root_character hA)) hP ?_
    rcases residue_degree_dichotomy hQ C hP (hBu P hP o5) with ⟨qe, hl, -⟩ | ⟨q2, nl, -, -⟩
    · obtain ⟨-, -, m, t⟩ := good' σ hA hP o3
      rw [hσ, DerivedPatching.K.aK, if_pos hl] at t
      have n := D.pure P hP o1 s ((etaA σ (algebraic_character_of_frobenius_root_character hA)).loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂ) (by
        rw [← t, ← qe, ← m]; ring)
      show _ = (normOfPlaceUnder K P : ℝ)
      rw [qe]
      exact (congrArg (· ^ 2) n).trans (Real.sq_sqrt (by positivity))
    · show _ = (normOfPlaceUnder K P : ℝ)
      have e := inV P hP o3 q2 nl
      rw [show ((etaA σ (algebraic_character_of_frobenius_root_character hA)).loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) : ℂ) = -(normOfPlaceUnder k P : ℂ) from e, q2]
      simp
  have al := alg_A' σ (algebraic_character_of_frobenius_root_character hA)
  have bin : ∀ τ, wt σ Φ τ = 0 ∨ wt σ Φ τ = 1 := fun τ => by
    unfold wt; split_ifs <;> simp
  have sw : ∀ τ τ' : K →+* ℂ, (∀ x : K, (x : Qb) ∈ k → τ x = τ' x) → τ ≠ τ' → wt σ Φ τ' = 1 - wt σ Φ τ := by
    intro τ τ' e n
    obtain ⟨φ, rfl⟩ := lift_emb σ τ
    obtain ⟨φ', rfl⟩ := lift_emb σ τ'
    have c := r1 φ φ' (fun x hx => σ.injective (e x hx)) fun c => n (by rw [c])
    unfold wt
    simp only [comp_mem_transported_type_iff]
    by_cases h1 : φ ∈ Φ <;> by_cases h2 : φ' ∈ Φ <;> simp [h1, h2] at c ⊢
  have uχ : (EllipticTateModule.UnitaryHeckeCharacterCM.hf (etaA σ (algebraic_character_of_frobenius_root_character hA))).cusp.Unitary := AutomorphicRepresentationsGL.Hecke.unitary_of _ (TotallyRealModularity.Ch.hf_norm al pr)
  obtain ⟨A, uA, wai, ex⟩ := BaseChangeAndInduction.automorphicInduction_holds k K s₀ σ₀ ξ C tc (AutomorphicTensorProduct.cf (EllipticTateModule.UnitaryHeckeCharacterCM.hf (etaA σ (algebraic_character_of_frobenius_root_character hA))).cusp one_pos) rfl uχ
  have rk := ((BaseChangeAndInduction.Main.wOps k K C.le A A {AutomorphicTensorProduct.cf (EllipticTateModule.UnitaryHeckeCharacterCM.hf (etaA σ (algebraic_character_of_frobenius_root_character hA))).cusp one_pos}
    {AutomorphicTensorProduct.cf (EllipticTateModule.UnitaryHeckeCharacterCM.hf (etaA σ (algebraic_character_of_frobenius_root_character hA))).cusp one_pos}).1 wai).2.1
  rw [AutomorphicTensorProduct.relfinrank_cyc C Nat.prime_two] at rk
  refine ⟨A, uA, rk.trans (by simp [AutomorphicTensorProduct.rank]), EllipticTateModule.UnitaryHeckeCharacterCM.inducedSumInfinitesimalChar_holds.1 k K s₀ σ₀ ξ C tc _ _ A al bin sw uA wai,
    B ∪ B' ∪ B₁ ∪ B₂ ∪ Bu, fun P hP hO => ?_⟩
  obtain ⟨o1, o2, o3, o4, o5⟩ := oo hO
  rcases residue_degree_dichotomy hQ C hP (hBu P hP o5) with ⟨qe, hl, hsp, g, Q, hq, rfl, qQ, gK, gL, hne, ho⟩ | ⟨q2, nl, ho, hs⟩
  · have e := r2 P g (pt K P hP).v (pt K _ hq).v (SymplecticTransfer.unif _) (SymplecticTransfer.unif _) hP o4 gK gL (pt K P hP).ov (pt K _ hq).ov
      (valued_unif_eq_exp_neg_one _) (valued_unif_eq_exp_neg_one _)
    obtain ⟨u₁, -, m, t⟩ := good' σ hA hP o3
    obtain ⟨u₂, -⟩ := good' σ hA hq (off_smul g o3)
    rw [hσ, DerivedPatching.K.aK, if_pos hl] at t
    have e' := congrArg σ e
    simp only [map_mul, map_natCast, map_one] at e'
    have mm : ((etaA σ (algebraic_character_of_frobenius_root_character hA)).loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂ) * (etaA σ (algebraic_character_of_frobenius_root_character hA)).loc (pt K _ hq).v (SymplecticTransfer.unif _) =
        normOfPlaceUnder k P := by
      rw [loc_firstHeckeCharacter, loc_firstHeckeCharacter, ← qe]
      generalize σ (μ (WeilDeligneTheory.R.atF (pt K P hP).v (SymplecticTransfer.unif _)) : Qb) = x at e'
      generalize σ (μ (WeilDeligneTheory.R.atF (pt K _ hq).v (SymplecticTransfer.unif _)) : Qb) = y at e'
      have x0 : x ≠ 0 := fun c => by simp [c] at e'
      have y0 : y ≠ 0 := fun c => by simp [c] at e'
      field_simp
      linear_combination -e'
    have a0 : ((etaA σ (algebraic_character_of_frobenius_root_character hA)).loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂ) ≠ 0 := Units.ne_zero _
    have eq := mul_left_cancel₀ a0 (mm.trans (by rw [← qe, ← m]))
    exact sat_split C uχ uA ex hsp hne ho qe qQ u₁ u₂ mm (by rw [eq]; exact t)
  · obtain ⟨u, -⟩ := good' σ hA hP o3
    obtain ⟨sp, x, y, e1, e2, e3⟩ := sat_inert C uχ uA wai ho (hBu P hP o5) hs q2 u (inV P hP o3 q2 nl)
    refine ⟨sp, x, y, e1, e2, ?_⟩
    show _ = s (a P)
    rw [e3, hv P hP o2 nl]
    simp
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open EllipticTateModule (normOfPlaceUnder IsQuadraticExtensionFld SplC)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DerivedPatching.AlgebraicCharacterHecke
variable {k K : Fld} [NumberField k] [NumberField K]

theorem nrm_prod (z : 𝓞 K) : ∏ t : K →+* Qb, t (z : K) = ((Algebra.norm ℤ z : ℤ) : Qb) := by
  have e := Algebra.norm_eq_prod_embeddings ℚ Qb (z : K)
  rw [← Algebra.coe_norm_int] at e
  simp only [eq_ratCast, Rat.cast_intCast] at e
  rw [e]
  exact Fintype.prod_equiv (RingHom.equivRatAlgHom K Qb) _ _ fun t => rfl

theorem ex_gam (P Q : Ideal Zb) (hP : P.IsMaximal) (hQ : Q.IsMaximal) (h : Q.under (𝓞 K) = P.under (𝓞 K)) :
    ∃ γ ∈ Gal K, Q = γ • P := by
  have W := WeilDeligneTheory.weil
  exact ⟨_, (W.mv (AutomorphicRepresentationsGL.ptk K P hP) (AutomorphicRepresentationsGL.ptk K Q hQ) le_rfl (h.trans (AutomorphicRepresentationsGL.ptk K P hP).ov)).1,
    (W.mv (AutomorphicRepresentationsGL.ptk K P hP) (AutomorphicRepresentationsGL.ptk K Q hQ) le_rfl (h.trans (AutomorphicRepresentationsGL.ptk K P hP).ov)).2⟩

theorem fix_K {P : Ideal Zb} (hd : Dec P ≤ Gal K) {b γ c : G} (hγ : γ ∈ Gal K)
    (e : c • P = γ • b⁻¹ • P) {x : Qb} (hx : x ∈ K) (hc : c⁻¹ x ∈ K) : b x = c⁻¹ x := by
  have hu : c⁻¹ * γ * b⁻¹ ∈ Gal K := hd (by
    show (c⁻¹ * γ * b⁻¹) • P = P
    rw [mul_smul, mul_smul, ← e, inv_smul_smul])
  have e1 : b = (c⁻¹ * γ * b⁻¹)⁻¹ * c⁻¹ * γ := by group
  have e2 := mem_Gal.1 (inv_mem hu) _ hc
  conv_lhs => rw [e1]
  simp only [AlgEquiv.mul_apply, mem_Gal.1 hγ x hx]
  exact e2

theorem restricts_to_id_or_inv_of_smul_mem (q : IsQuadraticExtensionFld k K) {P : Ideal Zb} (hP : P.IsMaximal) (hd : Dec P ≤ Gal K) {s b : G} (hs : s ∈ Gal k) (hn : s ∉ Gal K)
    {z : 𝓞 K} (hz : ∀ w : HeightOneSpectrum (𝓞 K), z ∈ w.asIdeal → w.asIdeal = P.under (𝓞 K) ∨ w.asIdeal = (s • P).under (𝓞 K))
    (hb : b • (algebraMap (𝓞 K) Zb z) ∈ P) : (∀ x ∈ K, b x = x) ∨ ∀ x ∈ K, b x = s⁻¹ x := by
  have hQ : (b⁻¹ • P).IsMaximal := WeilDeligneTheory.smul_max hP _
  have m : z ∈ (AutomorphicRepresentationsGL.ptk K _ hQ).v.asIdeal := by
    rw [← (AutomorphicRepresentationsGL.ptk K _ hQ).ov]
    exact Ideal.mem_inv_pointwise_smul_iff.2 hb
  rcases hz _ m with e | e
  · obtain ⟨γ, hγ, f⟩ := ex_gam (K := K) (b⁻¹ • P) P hQ hP ((AutomorphicRepresentationsGL.ptk K _ hQ).ov.trans e).symm
    exact .inl fun x hx => by
      simpa using fix_K (c := 1) hd hγ (by simpa using f) hx (by simpa using hx)
  · obtain ⟨γ, hγ, f⟩ := ex_gam (K := K) (b⁻¹ • P) (s • P) hQ (WeilDeligneTheory.smul_max hP _) ((AutomorphicRepresentationsGL.ptk K _ hQ).ov.trans e).symm
    refine .inr fun x hx => fix_K hd hγ f hx ?_
    exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.mem (k := K) (k' := K) (s := s⁻¹) (fun g => ⟨fun c => conj_mem_Gal_of_Qd q (inv_mem hs) (fun c => hn (by simpa using inv_mem c)) c,
      fun c => by simpa [mul_assoc] using conj_mem_Gal_of_Qd q hs hn c⟩) hx

variable {Φ : Finset (K →+* Qb)} {μ : IdeleGroup₄ K →* Qbˣ}

theorem off_big {p : ℕ} (pp : p.Prime) {S : Finset ℕ} (hS : S.sup id < p) {P : Ideal Zb} (hP : P.IsMaximal)
    (hpP : (p : Zb) ∈ P) : Off S P := fun r hr hr' hrP => by
  have ne : r ≠ p := fun e => by
    have : r ≤ S.sup id := Finset.le_sup (f := id) hr
    omega
  obtain ⟨u, v, e⟩ : IsCoprime (r : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hr' pp).2 ne)
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e2 := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e2
  rw [← e2]
  exact P.add_mem (P.mul_mem_left _ hrP) (P.mul_mem_left _ hpP)

theorem cl1 (q : IsQuadraticExtensionFld k K) (hU : ∃ U : Subgroup (IdeleGroup₄ K), IsOpen (U : Set (IdeleGroup₄ K)) ∧ ∀ u ∈ U, μ u = 1)
    (hp : ∀ x : Kˣ, (μ (principalIdele₄ K x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) {B₂ : Finset ℕ}
    (C2 : ∀ (P : Ideal Zb) (s : G) (v v' : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ)
      (x' : (v'.adicCompletion K)ˣ), P.IsMaximal → Off B₂ P → s ∈ Gal k → s ∉ Gal K → P.under (𝓞 K) = v.asIdeal →
      (s • P).under (𝓞 K) = v'.asIdeal → Valued.v (x : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
      Valued.v (x' : v'.adicCompletion K) = WithZero.exp (-1 : ℤ) → (μ (WeilDeligneTheory.R.atF v x) : Qb) * μ (WeilDeligneTheory.R.atF v' x') * normOfPlaceUnder K P = 1)
    {τ τ' : K →+* Qb} (ag : ∀ x : K, (x : Qb) ∈ k → τ x = τ' x) (ne : τ ≠ τ') : τ ∈ Φ ↔ τ' ∉ Φ := by
  obtain ⟨g, hg⟩ := ModularityOverCMFields.UnitProductCongruence.ext_gal τ
  obtain ⟨g', hg'⟩ := ModularityOverCMFields.UnitProductCongruence.ext_gal τ'
  choose e he using fun t : K →+* Qb => ModularityOverCMFields.UnitProductCongruence.ext_gal t
  have hs : g⁻¹ * g' ∈ Gal k := mem_Gal.2 fun x hx => by
    have a3 := ag ⟨x, q.le hx⟩ hx
    have a4 : g' x = g x := (hg' ⟨x, q.le hx⟩).trans (a3.symm.trans (hg ⟨x, q.le hx⟩).symm)
    simp [AlgEquiv.mul_apply, a4]
  have hn : g⁻¹ * g' ∉ Gal K := fun c => ne (RingHom.ext fun x => by
    have := mem_Gal.1 c x x.2
    rw [AlgEquiv.mul_apply] at this
    rw [← hg x, ← hg' x]
    have t := congrArg g this
    rw [← AlgEquiv.mul_apply, mul_inv_cancel] at t
    exact t.symm)
  obtain ⟨s, hse⟩ : ∃ s, s = g⁻¹ * g' := ⟨_, rfl⟩
  rw [← hse] at hs hn
  obtain ⟨c, hc⟩ := (EllipticTateModule.sel EllipticTateModule.L.cheb).1 K ∅ q.fd
  obtain ⟨p, pp, bp, sp, -⟩ := hc (B₂.sup id)
  obtain ⟨P, hP, hpP⟩ := EllipticTateModule.CMCurveGaloisSide.ex_P pp
  have off : Off B₂ P := off_big pp bp hP hpP
  have hd : Dec P ≤ Gal K := sp P hP hpP
  have hs' := WeilDeligneTheory.smul_max hP s
  have ov := (AutomorphicRepresentationsGL.ptk K P hP).ov
  have ov' := (AutomorphicRepresentationsGL.ptk K _ hs').ov
  have hx := ModularityOverCMFields.AlgebraicHeckeCharacter.valued_unif_eq_exp_neg_one (AutomorphicRepresentationsGL.ptk K P hP).v
  have hx' := ModularityOverCMFields.AlgebraicHeckeCharacter.valued_unif_eq_exp_neg_one (AutomorphicRepresentationsGL.ptk K _ hs').v
  have c2 := C2 P s _ _ _ _ hP off hs hn ov ov' hx hx'
  obtain ⟨H, u, z, h0, hz, e1, e2, e3⟩ := ex_z hU hx hx'
  have E0 : ∏ t ∈ Φ, t (z : K) = (normOfPlaceUnder K P : Qb) ^ H := by
    have a := hp u
    rw [e1, hz, Finset.prod_inv_distrib] at a
    push_cast at a
    have b := congrArg (· ^ H) c2
    simp only [mul_pow, one_pow] at a b
    rw [a] at b
    exact (inv_mul_eq_one₀ (fun h0 => by simp [h0] at b)).1 b
  let zz : Zb := algebraMap (𝓞 K) Zb z
  let A : (K →+* Qb) → Zb := fun t => (g⁻¹ * e t) • zz
  have cA : ∀ t, algebraMap Zb Qb (A t) = g⁻¹ (t (z : K)) := fun t => by
    rw [← he t]
    rfl
  have E' : ∏ t ∈ Φ, A t = (normOfPlaceUnder K P : Zb) ^ H := by
    apply RingOfIntegers.coe_injective
    show algebraMap Zb Qb _ = algebraMap Zb Qb _
    simp only [map_prod, map_pow, map_natCast, cA]
    rw [← map_prod, E0, map_pow, map_natCast]
  have N' : ∏ t, A t = ((Algebra.norm ℤ z : ℤ) : Zb) := by
    apply RingOfIntegers.coe_injective
    show algebraMap Zb Qb _ = algebraMap Zb Qb _
    simp only [map_prod, map_intCast, cA]
    rw [← map_prod, nrm_prod, map_intCast]
  have hz' : ∀ w : HeightOneSpectrum (𝓞 K), z ∈ w.asIdeal → w.asIdeal = P.under (𝓞 K) ∨ w.asIdeal = (s • P).under (𝓞 K) :=
    fun w m => by
      rcases e3 w m with rfl | rfl
      · exact .inl ov.symm
      · exact .inr ov'.symm
  have back : ∀ (t : K →+* Qb) (y : Qb) (x : K), (g⁻¹ * e t) x = y → t x = g y := fun t y x f => by
    rw [AlgEquiv.mul_apply] at f
    have t2 := congrArg g f
    rw [← AlgEquiv.mul_apply, mul_inv_cancel] at t2
    rw [← he t x]
    exact t2
  have hA : ∀ t, t ≠ τ → t ≠ τ' → A t ∉ P := fun t h1 h2 hm => by
    rcases restricts_to_id_or_inv_of_smul_mem q hP hd hs hn hz' hm with f | f
    · exact h1 (RingHom.ext fun x => (back t _ x (f x x.2)).trans (hg x))
    · refine h2 (RingHom.ext fun x => (back t _ x (f x x.2)).trans ?_)
      have t3 : s⁻¹ (x : Qb) = s x := by
        have t4 : (s⁻¹ : G) ((s * s) (x : Qb)) = (s⁻¹ : G) x := by rw [mem_Gal.1 (sq_mem q hs) x x.2]
        rw [← AlgEquiv.mul_apply, inv_mul_cancel_left] at t4
        exact t4.symm
      rw [t3, ← AlgEquiv.mul_apply, hse, mul_inv_cancel_left]
      exact hg' x
  have qa : normOfPlaceUnder K P = Ideal.absNorm (AutomorphicRepresentationsGL.ptk K P hP).v.asIdeal := ClassFieldsTheory.R.residueCard_eq_absNorm₄ ov
  have hQ : (normOfPlaceUnder K P : Zb) ∈ P := by
    have m : ((Ideal.absNorm (P.under (𝓞 K)) : ℕ) : 𝓞 K) ∈ P.under (𝓞 K) := Ideal.absNorm_mem _
    have m' : algebraMap (𝓞 K) Zb _ ∈ P := m
    rw [map_natCast] at m'
    exact m'
  have hQ' : ((Ideal.absNorm (AutomorphicRepresentationsGL.ptk K _ hs').v.asIdeal : ℕ) : Zb) ∈ P := by
    have m := Ideal.absNorm_mem (AutomorphicRepresentationsGL.ptk K _ hs').v.asIdeal
    rw [← ov'] at m
    have m' : algebraMap (𝓞 K) Zb _ ∈ s • P := m
    rw [map_natCast, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at m'
    rwa [show s⁻¹ • ((Ideal.absNorm _ : ℕ) : Zb) = _ from map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) _] at m'
  have := hP.isPrime
  have Q0 : (normOfPlaceUnder K P : Zb) ≠ 0 := fun h0 => by
    have : normOfPlaceUnder K P = 0 := by exact_mod_cast h0
    have o := (AutomorphicRepresentationsGL.ptk K P hP).v.ne_bot
    exact o (Ideal.absNorm_eq_zero_iff.1 (qa ▸ this))
  have hn' : ((Algebra.norm ℤ z : ℤ) : Zb) = ((normOfPlaceUnder K P : Zb) * (Ideal.absNorm (AutomorphicRepresentationsGL.ptk K _ hs').v.asIdeal : ℕ)) ^ H ∨
      ((Algebra.norm ℤ z : ℤ) : Zb) = -((normOfPlaceUnder K P : Zb) * (Ideal.absNorm (AutomorphicRepresentationsGL.ptk K _ hs').v.asIdeal : ℕ)) ^ H := by
    have a := Ideal.absNorm_span_singleton z
    rw [e2] at a
    have a' := (congrArg (fun r => (r * Ideal.absNorm (AutomorphicRepresentationsGL.ptk K _ hs').v.asIdeal) ^ H) qa).trans a
    generalize Algebra.norm ℤ z = n at a'
    rcases Int.natAbs_eq n with h | h
    · left; rw [h, ← a']; simp only [Int.cast_natCast, Nat.cast_pow, Nat.cast_mul, Int.cast_pow, Int.cast_mul]
    · right; rw [h, ← a']; simp only [Int.cast_natCast, Nat.cast_pow, Nat.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_mul]
  exact fin_arith P Φ A ne hA h0 hQ hQ' Q0 E' N' hn'

end DerivedPatching.AlgebraicCharacterHecke
end
end
section
namespace DerivedPatching.K

theorem character_relation_quadratic : CharacterMulConjugateEqNorm := fun k K M _ _ a B Φ μ q h => by
  obtain ⟨B₂, C2⟩ := AlgebraicCharacterHecke.cl2 q h
  exact ⟨fun τ τ' ag ne => AlgebraicCharacterHecke.cl1 q h.opn h.principalValue C2 ag ne, B₂, fun P s v v' x x' hP off hs hn hv hv' hx hx' =>
    C2 P s v v' x x' hP off hs hn hv hv' hx hx'⟩

end DerivedPatching.K
end
