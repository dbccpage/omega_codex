import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicSubgroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F.RationalPolarisationFq
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.B DworkFamily.C.ProjectiveNormaliserDeterminant

def PolarisationRationalOverFq (N n p q : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)) : Prop :=
  ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ Jm : GL (Fin n) (kl p), IsProjRational q Jm ∧ ∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
    ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (s * g * s⁻¹)).val = Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val

section
variable {n : ℕ} {K : Type} [Field K] (p f : ℕ) [Fact p.Prime] [CharP K p]

def EntrywisePowFrobeniusGL (n : ℕ) (K : Type) [Field K] [CharP K p] : GL (Fin n) K →* GL (Fin n) K :=
  Units.map ((iterateFrobenius K p f).mapMatrix : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) K).toMonoidHom

theorem entrywisePowFrobeniusGL_apply (g : GL (Fin n) K) (i j : Fin n) : (EntrywisePowFrobeniusGL p f n K g).val i j = g.val i j ^ (p ^ f) := by
  simp [EntrywisePowFrobeniusGL, iterateFrobenius_def]

theorem fix_iff_entrywisePowFrobeniusGL_eq (g : GL (Fin n) K) : C.Fix (p ^ f) g.val ↔ EntrywisePowFrobeniusGL p f n K g = g := by
  constructor
  · intro h
    exact Units.ext (Matrix.ext fun i j => by rw [entrywisePowFrobeniusGL_apply, h])
  · intro h i j
    rw [← entrywisePowFrobeniusGL_apply, h]

theorem entrywisePowFrobeniusGL_scalar (hf : 0 < f) (a : Kˣ) : EntrywisePowFrobeniusGL p f n K (sc n K a) = sc n K (a ^ (p ^ f)) := by
  apply Units.ext
  ext i j
  rw [entrywisePowFrobeniusGL_apply, sc_val, sc_val]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, hf.ne', (Fact.out : p.Prime).ne_zero]

theorem exists_root_frobenius_pow_eq [IsAlgClosed K] (hf : 0 < f) (a : Kˣ) : ∃ μ : Kˣ, μ ^ (p ^ f) * a = μ := by
  have hp : 2 ≤ p ^ f := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((a⁻¹ : Kˣ) : K) (n := p ^ f - 1) (by omega)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact (a⁻¹).ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, ?_⟩
  have h1 : (Units.mk0 z hz0) ^ (p ^ f - 1) = a⁻¹ := Units.ext (by simpa using hz)
  have h2 : (Units.mk0 z hz0) ^ (p ^ f) = (Units.mk0 z hz0) ^ (p ^ f - 1) * Units.mk0 z hz0 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h2, h1]
  simp [mul_comm]

theorem general_linear_frobenius_pow_setting [IsAlgClosed K] (hf : 0 < f) (hn : 0 < n) :
    Env (sc n K) (InverseTransposeHom₅ n K) (EntrywisePowFrobeniusGL p f n K) Matrix.GeneralLinearGroup.det (p ^ f) n where
  hs := sc_central
  inj := fun a b h => by
    have h1 : (sc n K a).val ⟨0, hn⟩ ⟨0, hn⟩ = (sc n K b).val ⟨0, hn⟩ ⟨0, hn⟩ := by rw [h]
    rw [sc_val, sc_val] at h1
    exact Units.ext (by simpa using h1)
  hT := fun a => Units.ext (by
    rw [TH_val, ← map_inv, sc_val, Matrix.transpose_smul, Matrix.transpose_one])
  TT := C.InnerOuterScalars.T_T
  hΦ := entrywisePowFrobeniusGL_scalar p f hf
  ΦT := fun g => Units.ext (Matrix.ext fun i j => by
    rw [entrywisePowFrobeniusGL_apply, TH_val, TH_val, ← map_inv, Matrix.transpose_apply, Matrix.transpose_apply, entrywisePowFrobeniusGL_apply])
  hd := det_sc
  root := exists_root_frobenius_pow_eq p f hf
end

theorem exists_conj_rational_polarisation_Fq (hOM : CyclotomicCharacterPowerExists) (N n p f : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)) (hn : n.Prime) (hn2 : n ≠ 2)
    (hf : 0 < f) (hpn : ¬ p ^ f ≡ 1 [MOD n]) (cm : CM (kp L) L) (ok : ResidualRepHypothesesFq N n p (p ^ f) L ρb) :
    ∃ Z : GL (Fin n) (kl p), ResidualRepHypothesesFq N n p (p ^ f) L (fun g => Z * ρb g * Z⁻¹) ∧
      PolarisationRationalOverFq N n p (p ^ f) L (fun g => Z * ρb g * Z⁻¹) := by
  have hp : p.Prime := Fact.out
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have E := general_linear_frobenius_pow_setting (n := n) (K := kl p) p f hf hn.pos
  have hq1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
  obtain ⟨om, hb, hom⟩ := hOM p N
  have hu : ∀ g (b : ZMod p), ActsOnRootsOfUnityByPow p g b → ((b.val : ℕ) : kl p) ^ (N - 2) = ((om g)⁻¹ : (kl p)ˣ) := fun g b h =>
    (Units.inv_eq_of_mul_eq_one_right (hom g b h)).symm
  have hup1 : ∀ g, (om g)⁻¹ ^ p = (om g)⁻¹ := fun g => by
    obtain ⟨b, h⟩ := hb g
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← hu g b h, ← pow_mul, mul_comm, pow_mul]
    congr 1
    exact map_natCast (frobenius (kl p) p) _
  have hup : ∀ g, (om g)⁻¹ ^ (p ^ f) = (om g)⁻¹ := fun g => by
    have : ∀ k : ℕ, (om g)⁻¹ ^ (p ^ k) = (om g)⁻¹ := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, hup1]
    exact this f
  have conv : ∀ (ρ : Rep n (kl p)) (s : G) (J : GL (Fin n) (kl p)),
      (∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b → ((b.val : ℕ) : kl p) ^ (N - 2) • (ρ (s * g * s⁻¹)).val =
        J.val * ((ρ g)⁻¹.val)ᵀ * J⁻¹.val) ↔
      ∀ g ∈ Gal L, sc n _ (om g)⁻¹ * ρ (s * g * s⁻¹) = J * InverseTransposeHom₅ n _ (ρ g) * J⁻¹ := fun ρ s J => by
    constructor
    · intro h g hg
      obtain ⟨b, h'⟩ := hb g
      rw [← pol_iff, ← hu g b h']
      exact h g hg b h'
    · intro h g hg b h'
      rw [hu g b h', pol_iff]
      exact h g hg
  have le : Gal L ≤ Gal (PolarisedDeformation.kp L) := IntermediateField.fixingSubgroup_antitone cm.le
  have hcop : Nat.Coprime n (2 * (p ^ f - 1)) := by
    refine Nat.Coprime.mul_right ((Nat.coprime_primes hn Nat.prime_two).2 hn2) ?_
    rw [hn.coprime_iff_not_dvd]
    exact fun h => hpn ((Nat.modEq_iff_dvd' hq1).2 h).symm
  obtain ⟨ρ₀, χ, h0, hfix, hχ⟩ := ok.fix
  have hχ' : ∀ g ∈ Gal L, ρb g = sc n _ (χ g) * ρ₀ g := fun g hg =>
    Units.ext (by rw [sc_mul_val]; exact hχ g hg)
  obtain ⟨Z, ν, a, hZ, ha, h1⟩ := main E hq1 hn.pos hcop le cm.two ρb
    (fun g => χ g ^ (p ^ f) * (χ g)⁻¹) (fun g => (om g)⁻¹) ok.hom
    (fun g hg => by
      rw [hχ' g hg, map_mul, E.hΦ, (fix_iff_entrywisePowFrobeniusGL_eq p f _).1 (hfix g hg), ← mul_assoc, ← map_mul,
        inv_mul_cancel_right])
    (fun g _ => hup g)
    (fun c hc hc' => by
      obtain ⟨J, hJ⟩ := ok.pol c hc hc'
      exact ⟨J, (conv ρb c J).1 hJ⟩)
  have irr : Irr (Gal L) (fun g => Z * ρb g * Z⁻¹) := irr_sc ν ok.irr hZ
  have pol : ∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ J : GL (Fin n) (kl p), ∀ g ∈ Gal L,
      sc n _ (om g)⁻¹ * (Z * ρb (s * g * s⁻¹) * Z⁻¹) = J * InverseTransposeHom₅ n _ (Z * ρb g * Z⁻¹) * J⁻¹ := by
    intro c hc hc'
    obtain ⟨J, hJ⟩ := ok.pol c hc hc'
    refine ⟨Z * J * (InverseTransposeHom₅ n _ Z)⁻¹, fun g hg => ?_⟩
    have := (conv ρb c J).1 hJ g hg
    rw [mul_assoc Z, ← cs E, ← mul_assoc (sc n _ _), this]
    simp only [map_mul, map_inv]
    group
  refine ⟨Z, ⟨fun g hg h hh => ?_, ?_, ⟨ρ₀, fun g => ν g * χ g, h0, hfix, fun g hg => ?_⟩, irr,
    fun c hc hc' => ?_⟩, fun c hc hc' => ?_⟩
  · show Z * ρb (g * h) * Z⁻¹ = Z * ρb g * Z⁻¹ * (Z * ρb h * Z⁻¹)
    rw [ok.hom g hg h hh]; group
  · obtain ⟨M, hM, hs⟩ := ok.sm
    exact ⟨M, hM, fun g hg hg' => by
      show Z * ρb g * Z⁻¹ = 1
      rw [hs g hg hg', mul_one, mul_inv_cancel]⟩
  · show (Z * ρb g * Z⁻¹).val = _
    rw [hZ g hg, hχ' g hg, ← mul_assoc, ← map_mul, sc_mul_val]
  · obtain ⟨J, hJ⟩ := pol c hc hc'
    exact ⟨J, (conv (fun g => Z * ρb g * Z⁻¹) c J).2 hJ⟩
  · obtain ⟨J, hJ⟩ := pol c hc hc'
    refine ⟨J, ?_, (conv (fun g => Z * ρb g * Z⁻¹) c J).2 hJ⟩
    obtain ⟨μ, hμ⟩ := fin E (· ∈ Gal L) (fun g => Z * ρb g * Z⁻¹) (fun g => Z * ρb (c * g * c⁻¹) * Z⁻¹)
      (fun g => (om g)⁻¹) a (fun g => a (c * g * c⁻¹)) J (fun g _ => hup g) ha
      (fun g hg => ha _ (nrm le cm.two hc hc' hg)) hJ (h1 c hc hc') (fun V hV => by
        obtain ⟨e, he⟩ := schur hn.pos irr V.val fun g hg => congrArg Units.val (hV g hg)
        exact exists_sc_of_val hn.pos V e he)
    exact ⟨μ, by rw [← sc_mul_val]; exact (fix_iff_entrywisePowFrobeniusGL_eq p f _).2 hμ⟩

theorem exists_target_rep_rational_Fq (prx : PolarisedRepConstruction) (N n p q : ℕ) [Fact p.Prime] (L : Fld) (S : Sg (kp L)) (ρb : Rep n (kl p))
    (om : G →* (kl p)ˣ) (cm : CM (kp L) L) (ho : IsCyclotomicCharacterPower p N om) (ok : ResidualRepHypothesesFq N n p q L ρb) (rj : PolarisationRationalOverFq N n p q L ρb) :
    ∃ B : PolarisedRepWithAdjoint S L n (kl p), IsTargetRep B ρb om ∧ (∀ h, S.σ h ∈ Gal L → IsProjRational q (B.ρ h)) ∧
      ∀ h, S.σ h ∉ Gal L → IsProjRational q (B.J h) := by
  have hJ : ∀ h : FunctionFieldGaloisGroup (kp L), ∃ Jm : GL (Fin n) (kl p), S.σ h ∉ Gal L → IsProjRational q Jm ∧
      ∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
        ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (S.σ h * g * (S.σ h)⁻¹)).val =
          Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val := fun h => by
    by_cases hh : S.σ h ∈ Gal L
    · exact ⟨1, fun e => (e hh).elim⟩
    · obtain ⟨Jm, h1, h2⟩ := rj _ (S.mem h) hh
      exact ⟨Jm, fun _ => ⟨h1, h2⟩⟩
  choose Jf hJf using hJ
  obtain ⟨pl⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  have sur : ∀ τ ∈ Gal L, ∃ h, S.σ h = τ := fun τ hτ => by
    obtain ⟨h, -, e⟩ := S.lift 0 pl τ (IntermediateField.fixingSubgroup_antitone cm.le hτ) (map_zero _)
    exact ⟨h, e⟩
  obtain ⟨A, hA1, hA2, hA3⟩ := prx L S n (kl p) (fun h => ρb (S.σ h)) (fun h => om (S.σ h)) Jf cm
    (fun a b ha hb => by
      simp only [map_mul]; exact ok.hom _ ha _ hb)
    (fun a b _ _ => by simp only [map_mul])
    (fun s g _ => by
      simp only [map_mul, map_inv]
      rw [mul_comm (om (S.σ s)), mul_assoc, mul_inv_cancel, mul_one])
    (fun s g hs hg => by
      obtain ⟨b, hb⟩ := ho.1 (S.σ g)
      have e1 := ho.2 _ b hb
      have e2 := (hJf s hs).2 _ hg b hb
      simp only [map_mul, map_inv]
      rw [← e2, smul_smul, e1, one_smul])
    (fun M hM => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, by ext i; exact i.elim0⟩
      · refine ok.irr.schur hn M fun g hg => ?_
        obtain ⟨h, rfl⟩ := sur g hg
        exact hM h hg)
  refine ⟨A, ⟨fun h _ => by rw [hA1], fun h _ => by rw [hA2], ok.hom, ok.sm⟩, fun h hh => ?_,
    fun h hh => ?_⟩
  · obtain ⟨ρ₀, χ, -, hf, he⟩ := ok.fix
    refine ⟨(χ (S.σ h))⁻¹, ?_⟩
    rw [hA1]
    show C.Fix q (((χ (S.σ h))⁻¹ : (kl p)ˣ).val • (ρb (S.σ h)).val)
    rw [he _ hh, smul_smul, Units.inv_mul, one_smul]
    exact hf _ hh
  · rw [hA3]
    exact (hJf h hh).1
end DworkFamily.F.RationalPolarisationFq
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F.RationalPolarisationFq
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.A

lemma exists_place_valuationRing_eq_of_eq {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (b : Qb) (hb : b = a) : ∃ p' : MoretBaillyTheory.PlaceOverPoint₂ b, p'.O = p.O := by
  subst hb
  exact ⟨p, rfl⟩

theorem moret_bailly_adjoint_action_general (hI : PlaceImageStatement) (hF : OpenSubgroupFiniteIndex₂) (F : Fld) (S : Sg F) (Q : Type) [Group Q] (Ad B : FunctionFieldGaloisGroup F →* Q) (K : Subgroup (FunctionFieldGaloisGroup F))
    (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Ss Sa : Finset (Ideal Zb)) (d : F[X]) (k₀ : Ideal Zb → FunctionFieldGaloisGroup F) (t0 : F)
    (pa : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb t0)) (hTR : TR F) (hmax : ∀ P ∈ Ss ∪ Sa, P.IsMaximal)
    (hsame : ∀ P ∈ Ss ∪ Sa, ∀ P' ∈ Ss ∪ Sa, Same F P P' → P = P') (hdis : ∀ P ∈ Ss, P ∉ Sa)
    (hd : d.eval 0 ≠ 0) (hda : d.eval t0 ≠ 0) (hN : K.Normal) (hO : IsOpenGaloisSubgroup K)
    (hin : ∀ h, MemPlaceDecompositionGroup p0 h → S.σ h = 1 → h ∈ K) (hina : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h = 1 → h ∈ K)
    (hK : ∀ h ∈ K, Ad h = 1 ∧ B h = 1) (hB : ∀ k, S.σ k = 1 → B k = 1)
    (hk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * B h)
    (hk0 : ∀ P ∈ Ss, S.σ (k₀ P) = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc F P → Ad g * Ad (k₀ P) = Ad (k₀ P) * B g)
    (hka : ∀ P ∈ Sa, ∀ g, MemPlaceDecompositionGroup pa g → S.σ g ∈ loc F P → Ad g = B g)
    (hc : ∀ s, EllipticTateModule.IsComplexConjugation₄ s → ∃ k, S.σ k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g = s → Ad g * Ad k = Ad k * B g) :
    ∃ (M : Fld) (a : Qb) (pb : MoretBaillyTheory.PlaceOverPoint₂ a), GalOver F M ∧ TR M ∧ a ∈ M ∧ aeval a d ≠ 0 ∧
      (∀ g, MemPlaceDecompositionGroup pb g → S.σ g ∈ Gal M → Ad g = B g) ∧
      (∀ P ∈ Ss, ∀ s ∈ Gal F, loc F (s • P) ≤ Gal M ∧ (∀ O, EllipticTateModule.IsValuationRingOf O P → O.valuation (s a) < 1) ∧
        ∃ w, S.σ w = s ∧ Ad w * Ad (k₀ P) = B w ∧ ∀ g g₂, MemPlaceDecompositionGroup pb g → MemPlaceDecompositionGroup p0 g₂ → S.σ g₂ ∈ loc F P →
          S.σ g = s * S.σ g₂ * s⁻¹ → g⁻¹ * (w * g₂ * w⁻¹) ∈ K) ∧
      ∀ P ∈ Sa, ∀ s ∈ Gal F, loc F (s • P) ≤ Gal M := by
  have := hF F K hO
  have : Finite (FunctionFieldGaloisGroup F ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (XX S Ad) := fin S Ad K fun h hh => (hK h hh).1
  let ψ : FunctionFieldGaloisGroup F ⧸ K →* Equiv.Perm (XX S Ad) := QuotientGroup.lift K (ac S Ad B hk) (fun h hh => by
    show ac S Ad B hk h = 1
    ext x
    rw [ac_val, (hK h hh).1, (hK h hh).2]
    simp)
  let _ : MulAction (FunctionFieldGaloisGroup F ⧸ K) (XX S Ad) := MulAction.compHom (XX S Ad) ψ
  let φ : FunctionFieldGaloisGroup F →* FunctionFieldGaloisGroup F ⧸ K := QuotientGroup.mk' K
  have hφ : ∀ (h : FunctionFieldGaloisGroup F) (x : XX S Ad), (φ h • x).1 = Ad h * x.1 * (B h)⁻¹ := fun _ _ => rfl
  have hφ1 : ∀ h, φ h = 1 ↔ h ∈ K := fun h => QuotientGroup.eq_one_iff h
  let τ : Ideal Zb → F := fun P => if P ∈ Sa then t0 else 0
  have hτa : ∀ P ∈ Sa, τ P = t0 := fun P h => if_pos h
  have hτs : ∀ P ∈ Ss, τ P = 0 := fun P h => if_neg (hdis P h)
  have pick : ∀ P, ∃ pp : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb (τ P)), (P ∈ Sa → pp.O = pa.O) ∧ (P ∉ Sa → pp.O = p0.O) := by
    intro P
    by_cases h : P ∈ Sa
    · obtain ⟨pp, e⟩ := exists_place_valuationRing_eq_of_eq pa (algebraMap F Qb (τ P)) (by rw [hτa P h])
      exact ⟨pp, fun _ => e, fun h' => (h' h).elim⟩
    · obtain ⟨pp, e⟩ := exists_place_valuationRing_eq_of_eq p0 (algebraMap F Qb (τ P)) (by
        have : τ P = 0 := if_neg h
        rw [this, map_zero])
      exact ⟨pp, fun h' => (h h').elim, fun _ => e⟩
  choose p₀ hp₀ using pick
  have hsts : ∀ P ∈ Ss, ∀ g : FunctionFieldGaloisGroup F, MemPlaceDecompositionGroup (p₀ P) g ↔ MemPlaceDecompositionGroup p0 g := fun P h g => by
    unfold MemPlaceDecompositionGroup
    rw [(hp₀ P).2 (hdis P h)]
  have hsta : ∀ P ∈ Sa, ∀ g : FunctionFieldGaloisGroup F, MemPlaceDecompositionGroup (p₀ P) g ↔ MemPlaceDecompositionGroup pa g := fun P h g => by
    unfold MemPlaceDecompositionGroup
    rw [(hp₀ P).1 h]
  have ref : ∀ (t : F) (pp : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap F Qb t)) (H : Set G) (k : FunctionFieldGaloisGroup F) (h1 : S.σ k = 1), d.eval t ≠ 0 →
      (∀ h, MemPlaceDecompositionGroup pp h → S.σ h = 1 → h ∈ K) → (∀ g, MemPlaceDecompositionGroup pp g → S.σ g ∈ H → Ad g * Ad k = Ad k * B g) →
      MoretBaillyTheory.ReferencePoint φ d H t pp (⟨Ad k, k, h1, rfl⟩ : XX S Ad) := fun t pp H k h1 hne hu h2 =>
    { unr := fun h hh => by
        obtain ⟨a1, a2⟩ := decOn_id S _ _ hh
        exact (hφ1 h).2 (hu h a1 a2)
      fix := fun σ hσ g hg => by
        obtain ⟨a1, a2⟩ := (decOn_iff S _ _ _).1 hg
        apply Subtype.ext
        rw [hφ]
        show Ad g * Ad k * _ = Ad k
        rw [h2 g a1 (a2 ▸ hσ)]
        simp
      ne := hne }
  let x₀ : Ideal Zb → XX S Ad := fun P =>
    if h : P ∈ Ss then ⟨Ad (k₀ P), k₀ P, (hk0 P h).1, rfl⟩ else ⟨Ad 1, 1, map_one _, rfl⟩
  have hx₀ : ∀ P (h : P ∈ Ss), x₀ P = ⟨Ad (k₀ P), k₀ P, (hk0 P h).1, rfl⟩ := fun P h => dif_pos h
  have hx₁ : ∀ P, P ∈ Sa → x₀ P = ⟨Ad 1, 1, map_one _, rfl⟩ := fun P h =>
    dif_neg fun h' => hdis P h' h
  obtain ⟨N, a, p, x, hG, hT, ha, hda', hfix, hP⟩ := MoretBaillyTheory.moretBaillyTotallyReal_holds F hTR (Ss ∪ Sa) hmax hsame (FunctionFieldGaloisGroup F ⧸ K) (XX S Ad) φ d
    (by
      obtain ⟨T, hT⟩ := hO
      exact ⟨T, fun g hg => (hφ1 g).2 (hT g hg)⟩)
    (by
      rintro ⟨_, k₁, a1, rfl⟩ ⟨_, k₂, a2, rfl⟩
      have e : S.σ (k₂ * k₁⁻¹) = 1 := by simp [a1, a2]
      refine ⟨k₂ * k₁⁻¹, (S.geo _).2 e, Subtype.ext ?_⟩
      rw [hφ, hB _ e]
      simp)
    τ (fun _ => 1) p₀ x₀
    (fun P h => ⟨one_ne_zero, by
      rcases Finset.mem_union.1 h with h | h
      · rw [hx₀ P h]
        exact ref _ _ _ (k₀ P) (hk0 P h).1 (by rw [hτs P h]; exact hd)
          (fun g g1 g2 => hin g ((hsts P h g).1 g1) g2)
          (fun g g1 g2 => (hk0 P h).2 g ((hsts P h g).1 g1) g2)
      · rw [hx₁ P h]
        exact ref _ _ _ 1 (map_one _) (by rw [hτa P h]; exact hda)
          (fun g g1 g2 => hina g ((hsta P h g).1 g1) g2)
          (fun g g1 g2 => by
            rw [map_one, mul_one, one_mul]
            exact hka P h g ((hsta P h g).1 g1) g2)⟩)
    (fun c hc' => by
      obtain ⟨k, a1, a2⟩ := hc c hc'
      obtain ⟨pp, e⟩ := exists_place_valuationRing_eq_of_eq p0 (algebraMap F Qb 0) (map_zero _)
      have st : ∀ g : FunctionFieldGaloisGroup F, MemPlaceDecompositionGroup pp g ↔ MemPlaceDecompositionGroup p0 g := fun g => by unfold MemPlaceDecompositionGroup; rw [e]
      exact ⟨0, pp, _, ref 0 pp {c} k a1 hd (fun g g1 g2 => hin g ((st g).1 g1) g2)
        (fun g g1 g2 => a2 g ((st g).1 g1) g2)⟩)
  obtain ⟨x, k, hk1, rfl⟩ := x
  have hki : S.σ k⁻¹ = 1 := by simp [hk1]
  obtain ⟨pb, hpb⟩ : ∃ pb : MoretBaillyTheory.PlaceOverPoint₂ a, ∀ z, (k⁻¹).1 z ∈ pb.O ↔ z ∈ p.O := by
    have h := img S hI k⁻¹ a p
    rw [hki] at h
    exact h
  refine ⟨N, a, pb, hG, hT, ha, hda', fun g g1 g2 => ?_, fun P hPs s hs => ?_,
    fun P hPs s hs => ((hP P (Finset.mem_union_right _ hPs)).1 s hs).1⟩
  · have h1 := fontaineMazurStatement_conj pb p k⁻¹⁻¹ g (mv_inv p pb k⁻¹ hpb) g1
    rw [inv_inv] at h1
    have h2 : S.σ (k * g * k⁻¹) ∈ Gal N := by simpa [hk1] using g2
    have h3 := congrArg Subtype.val (hfix _ (decOn_N S p _ N h1 h2))
    rw [hφ] at h3
    simp only [map_mul, map_inv, hB k hk1, one_mul, inv_one, mul_one, inv_mul_cancel_right] at h3
    rw [mul_assoc, mul_eq_left, mul_inv_eq_one] at h3
    exact h3
  · obtain ⟨hP1, hP2⟩ := hP P (Finset.mem_union_left _ hPs)
    refine ⟨(hP1 s hs).1, fun O hO' => by simpa [hτs P hPs] using (hP1 s hs).2 O hO', ?_⟩
    obtain ⟨t, -, ht⟩ := S.lift 0 p0 s hs (map_zero s)
    obtain ⟨p', hp'⟩ := img S hI t⁻¹ a pb
    obtain ⟨δ, d1, d2, d3⟩ := hP2 (t⁻¹ * k⁻¹) _ p' fun z => by
      rw [← hpb, ← hp']
      rfl
    have d1' := (S.geo δ).1 d1
    refine ⟨t * δ, by simp [ht, d1'], ?_, fun g g₂ g1 g2 g3 g4 => ?_⟩
    · have h3 := congrArg Subtype.val d2
      rw [hφ, hφ, hx₀ P hPs] at h3
      simp only [map_mul, map_inv, hB k hk1, hB δ d1', inv_one, mul_one, inv_mul_cancel_right, inv_inv] at h3 ⊢
      rw [mul_assoc, h3]
      simp
    · have h1 := fontaineMazurStatement_conj pb p' t⁻¹ g hp' g1
      have h2 : S.σ (t⁻¹ * g * t⁻¹⁻¹) = S.σ g₂ := by
        simp only [map_mul, map_inv, ht, g4]
        group
      have h3 := d3 _ g3 _ g₂ ((decOn_iff S _ _ _).2 ⟨h1, h2⟩) ((decOn_iff S _ _ _).2 ⟨(hsts P hPs g₂).2 g2, rfl⟩)
      rw [← hφ1]
      simp only [map_mul, map_inv] at h3 ⊢
      have h4 : φ g = φ t * (φ δ * φ g₂ * (φ δ)⁻¹) * (φ t)⁻¹ := by
        rw [← h3]
        group
      rw [h4]
      group
end DworkFamily.F.RationalPolarisationFq
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F.RationalPolarisationFq
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.A

section
variable {L : Fld} (S : Sg (kp L)) {Q : Type} [Group Q] (Ad B : FunctionFieldGaloisGroup (kp L) →* Q)

lemma st_pow {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {F : Fld} {x : FunctionFieldGaloisGroup F} (h : MemPlaceDecompositionGroup pl x) (j : ℕ) : MemPlaceDecompositionGroup pl (x ^ j) := by
  induction j with
  | zero => exact fun z => Iff.rfl
  | succ j ih => rw [pow_succ]; exact J.MemPlaceDecompositionGroup₂.mul ih h

theorem exists_auxiliary_place_frobenius_coset (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (cm : CM (kp L) L) {a : Qb} (pa : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ∈ kp L) (Y W : Fld)
    (fW : FiniteDimensional ℚ W) (fL : FiniteDimensional ℚ L) (hLW : L ≤ W) (hYW : Y ≤ W) (hLY : L ≤ Y)
    (hW : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Gal W → Ad h = 1 ∧ B h = 1)
    (hs : ∀ g ∈ Gal L, ∃ g', MemPlaceDecompositionGroup pa g' ∧ Ad g' = B g' ∧ (S.σ g')⁻¹ * g ∈ Gal Y) (Bd : Finset ℕ)
    (g : G) (hg : g ∈ Gal L) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off Bd P ∧ Dec P ≤ Gal L ∧ (∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Dec P → Ad h = B h) ∧
      ∃ φ, IsFrob L P φ ∧ φ⁻¹ * g ∈ Gal Y := by
  obtain ⟨g', s1, s2, s3⟩ := hs g hg
  have hYL : Gal Y ≤ Gal L := Gal_anti hLY
  have hWY : Gal W ≤ Gal Y := Gal_anti hYW
  have hg₀ : S.σ g' ∈ Gal L := by
    have : S.σ g' = g * ((S.σ g')⁻¹ * g)⁻¹ := by group
    rw [this]
    exact (Gal L).mul_mem hg ((Gal L).inv_mem (hYL s3))
  have : NumberField L := ⟨⟩
  obtain ⟨P, hP, hOff, hD, hI, φ, hF, hφ⟩ := cheb L W hLW fW _ hg₀ Bd
  have : P.IsMaximal := hP
  refine ⟨P, hP, hOff, hD, fun h st hm => ?_, φ, hF, ?_⟩
  · obtain ⟨j, i, hi, n0, hn0, e⟩ := CharactersWithLocalConditions.cyc W hLW hF (hD hm) hm
    have hφa : φ a = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Gal_anti cm.le hF.1) a ha
    obtain ⟨gφ, u1, u2⟩ := S.lift a pa φ (Gal_anti cm.le hF.1) hφa
    have e1 : (Ad (gφ⁻¹ * g') = 1 ∧ B (gφ⁻¹ * g') = 1) := hW _ (J.MemPlaceDecompositionGroup₂.mul (J.MemPlaceDecompositionGroup₂.inv u1) s1) (by
      rw [map_mul, map_inv, u2]; exact hφ)
    have e2 : (Ad ((gφ ^ j)⁻¹ * h) = 1 ∧ B ((gφ ^ j)⁻¹ * h) = 1) :=
      hW _ (J.MemPlaceDecompositionGroup₂.mul (J.MemPlaceDecompositionGroup₂.inv (st_pow u1 j)) st) (by
        rw [map_mul, map_inv, map_pow, u2, e]
        have : (φ ^ j)⁻¹ * (φ ^ j * i * n0) = i * n0 := by group
        rw [this]
        exact (Gal W).mul_mem (hI hi.1) hn0)
    have a1 : Ad gφ = Ad g' := by
      have := e1.1
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    have b1 : B gφ = B g' := by
      have := e1.2
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    have a2 : Ad (gφ ^ j) = Ad h := by
      have := e2.1
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    have b2 : B (gφ ^ j) = B h := by
      have := e2.2
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    rw [← a2, ← b2, map_pow, map_pow, a1, b1, s2]
  · have : φ⁻¹ * g = (φ⁻¹ * S.σ g') * ((S.σ g')⁻¹ * g) := by group
    rw [this]
    exact (Gal Y).mul_mem (hWY hφ) s3

theorem exists_auxiliary_places_all_cosets (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (cm : CM (kp L) L) {a : Qb} (pa : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ∈ kp L) (Y W : Fld)
    (fW : FiniteDimensional ℚ W) (fY : FiniteDimensional ℚ Y) (fL : FiniteDimensional ℚ L) (hLW : L ≤ W)
    (hYW : Y ≤ W) (hLY : L ≤ Y) (hW : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Gal W → Ad h = 1 ∧ B h = 1)
    (hs : ∀ g ∈ Gal L, ∃ g', MemPlaceDecompositionGroup pa g' ∧ Ad g' = B g' ∧ (S.σ g')⁻¹ * g ∈ Gal Y) (Bd : Finset ℕ) :
    ∃ T : Finset (Ideal Zb), (∀ P ∈ T, P.IsMaximal ∧ Off Bd P ∧ Dec P ≤ Gal L ∧
      ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Dec P → Ad h = B h) ∧
      ∀ g ∈ Gal L, ∃ P ∈ T, ∃ φ, IsFrob L P φ ∧ φ⁻¹ * g ∈ Gal Y := by
  let res : G → (Y →ₐ[ℚ] Qb) := fun g => (g : Qb →ₐ[ℚ] Qb).comp Y.val
  have pick : ∀ f : Y →ₐ[ℚ] Qb, ∃ P : Ideal Zb, (∃ g ∈ Gal L, res g = f) →
      P.IsMaximal ∧ Off Bd P ∧ Dec P ≤ Gal L ∧ (∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Dec P → Ad h = B h) ∧
      ∃ g ∈ Gal L, res g = f ∧ ∃ φ, IsFrob L P φ ∧ φ⁻¹ * g ∈ Gal Y := by
    intro f
    by_cases c : ∃ g ∈ Gal L, res g = f
    · obtain ⟨g, hg, e⟩ := c
      obtain ⟨P, h1, h2, h3, h4, h5⟩ := exists_auxiliary_place_frobenius_coset S Ad B cheb cm pa ha Y W fW fL hLW hYW hLY hW hs Bd g hg
      exact ⟨P, fun _ => ⟨h1, h2, h3, h4, g, hg, e, h5⟩⟩
    · exact ⟨⊥, fun h => absurd h c⟩
  choose Pf hPf using pick
  have : Fintype (Y →ₐ[ℚ] Qb) := Fintype.ofFinite _
  refine ⟨(Finset.univ.filter fun f => ∃ g ∈ Gal L, res g = f).image Pf, ?_, fun g hg => ?_⟩
  · intro P hP
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨a1, a2, a3, a4, -⟩ := hPf f (Finset.mem_filter.1 hf).2
    exact ⟨a1, a2, a3, a4⟩
  · obtain ⟨-, -, -, -, g', -, e, φ, hF, hφ⟩ := hPf (res g) ⟨g, hg, rfl⟩
    refine ⟨Pf (res g), Finset.mem_image.2 ⟨res g, Finset.mem_filter.2 ⟨Finset.mem_univ _, g, hg, rfl⟩, rfl⟩, φ, hF, ?_⟩
    have h1 : g'⁻¹ * g ∈ Gal Y := by
      refine IntermediateField.mem_fixingSubgroup_iff _ _ |>.2 fun x hx => ?_
      have := DFunLike.congr_fun e ⟨x, hx⟩
      have h2 : g' x = g x := this
      show g'⁻¹ (g x) = x
      rw [← h2]
      exact g'.symm_apply_apply x
    have : φ⁻¹ * g = (φ⁻¹ * g') * (g'⁻¹ * g) := by group
    rw [this]
    exact (Gal Y).mul_mem hφ h1

lemma isOpen_subgroup_acting_through_gal (Y : Fld) (fY : FiniteDimensional ℚ Y) : ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), (∀ z ∈ T, h.1 z = z) →
    S.σ h ∈ Gal Y := by
  obtain ⟨s, hs⟩ := (Module.finite_def (R := ℚ) (M := Y)).1 fY
  refine ⟨s.image fun y : Y => kc (y : Qb), fun h hh => ?_⟩
  have e : ∀ y ∈ (s : Set Y), S.σ h (y : Qb) = y := fun y hy => by
    have h1 := hh (kc (y : Qb)) (Finset.mem_image.2 ⟨y, Finset.mem_coe.1 hy, rfl⟩)
    rw [S.act] at h1
    exact MoretBaillyTheory.SimpleRootsOfFibre.cH_injective _ _ h1
  have e2 : ((S.σ h : Qb →ₐ[ℚ] Qb).toLinearMap ∘ₗ Y.val.toLinearMap) = Y.val.toLinearMap :=
    LinearMap.ext_on hs fun y hy => e y hy
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  exact LinearMap.congr_fun e2 ⟨x, hx⟩

theorem exists_reference_point_hilbert_irreducibility (hi1 : HilbertIrreducibilityGaloisForm₂) (hF : OpenSubgroupFiniteIndex₂) (cm : CM (kp L) L) (K : Subgroup (FunctionFieldGaloisGroup (kp L))) (hN : K.Normal) (hO : IsOpenGaloisSubgroup K)
    (Y : Fld) (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y)
    (hK : ∀ h ∈ K, Ad h = 1 ∧ B h = 1) (hB : ∀ k, S.σ k = 1 → B k = 1)
    (hk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * B h) (d : (kp L)[X]) (hd : d ≠ 0) :
    ∃ (t0 : kp L) (pa : MoretBaillyTheory.PlaceOverPoint₂ (algebraMap (kp L) Qb t0)), d.eval t0 ≠ 0 ∧ (∀ h, MemPlaceDecompositionGroup pa h → S.σ h = 1 → h ∈ K) ∧
      ∀ g ∈ Gal L, ∃ g', MemPlaceDecompositionGroup pa g' ∧ Ad g' = B g' ∧ (S.σ g')⁻¹ * g ∈ Gal Y := by
  have : FiniteDimensional ℚ (kp L) := cm.tr.1
  have : NumberField (kp L) := ⟨⟩
  have : Algebra.IsAlgebraic (kp L) Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) (kp L)
  have : IsAlgClosure (kp L) Qb := ⟨inferInstance, inferInstance⟩
  let K' : Subgroup (FunctionFieldGaloisGroup (kp L)) := K ⊓ (Gal Y).comap S.σ
  have hN' : K'.Normal := ⟨fun n hn g => ⟨hN.conj_mem _ hn.1 g, by
    show S.σ (g * n * g⁻¹) ∈ Gal Y
    rw [map_mul, map_mul, map_inv]
    exact gY.2 _ (AutomorphicTensorProduct.mem_Gal_bot _) _ hn.2⟩⟩
  have hO' : IsOpenGaloisSubgroup K' := by
    obtain ⟨T, hT⟩ := hO
    obtain ⟨T', hT'⟩ := isOpen_subgroup_acting_through_gal S Y fY
    exact ⟨T ∪ T', fun h hh => ⟨hT h fun z hz => hh z (Finset.mem_union_left _ hz),
      hT' h fun z hz => hh z (Finset.mem_union_right _ hz)⟩⟩
  have := hF _ K' hO'
  have : Finite (FunctionFieldGaloisGroup (kp L) ⧸ K') := Subgroup.finite_quotient_of_finiteIndex
  let φ : FunctionFieldGaloisGroup (kp L) →* FunctionFieldGaloisGroup (kp L) ⧸ K' := QuotientGroup.mk' K'
  have hφ1 : ∀ h, φ h = 1 ↔ h ∈ K' := fun h => QuotientGroup.eq_one_iff h
  obtain ⟨t0, pa, h1, h2, h3⟩ := hi1 (kp L) Qb _ φ (by
    obtain ⟨T, hT⟩ := hO'
    exact ⟨T, fun g hg => (hφ1 g).2 (hT g hg)⟩) d hd
  refine ⟨t0, pa, h1, fun h a1 a2 => ((hφ1 h).1 (h2 h ⟨a1, fun c _ => ?_⟩)).1, fun g hg => ?_⟩
  · have := S.act h c
    rw [a2] at this
    exact this
  · have hgk : g ∈ Gal (kp L) := Gal_anti cm.le hg
    obtain ⟨h, -, e⟩ := S.lift _ pa g hgk ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hgk _ t0.2)
    obtain ⟨k, k1, k2⟩ := hk h
    obtain ⟨g', g1, g2⟩ := h3 (φ (k⁻¹ * h)) ⟨_, rfl⟩
    have hκ : g'⁻¹ * (k⁻¹ * h) ∈ K' := QuotientGroup.eq.1 g2
    obtain ⟨c1, c2⟩ := hK _ hκ.1
    have c3 : S.σ (g'⁻¹ * (k⁻¹ * h)) ∈ Gal Y := hκ.2
    rw [map_mul, map_inv, inv_mul_eq_one] at c1 c2
    refine ⟨g', g1, ?_, ?_⟩
    · rw [c1, c2, map_mul, map_mul, map_inv, map_inv, k2, hB k k1]
      simp
    · simpa [k1, e] using c3
end
end DworkFamily.F.RationalPolarisationFq
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.RationalPolarisationFq
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr

lemma ad_one {L : Fld} {S : Sg (kp L)} {n : ℕ} {K : Type} [Field K] (A : PolarisedRepWithAdjoint S L n K) (h : FunctionFieldGaloisGroup (kp L))
    (hm : S.σ h ∈ Gal L) (e : A.ρ h = 1) : A.Ad h = 1 := by
  refine Equiv.ext fun M => ?_
  rw [A.adi h hm, e]
  simp [C.inn]

lemma nat_smul_mem {P : Ideal Zb} {s : G} {l : ℕ} (h : (l : Zb) ∈ s • P) : (l : Zb) ∈ P := by
  have h1 := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 h
  have e : s⁻¹ • (l : Zb) = (l : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) l
  rwa [e] at h1

lemma five (A B C D E : Fld) (fa : FiniteDimensional ℚ A) (fb : FiniteDimensional ℚ B) (fc : FiniteDimensional ℚ C)
    (fd : FiniteDimensional ℚ D) (fe : FiniteDimensional ℚ E) :
    ∃ W : Fld, FiniteDimensional ℚ W ∧ A ≤ W ∧ B ≤ W ∧ C ≤ W ∧ D ≤ W ∧ E ≤ W := by
  have : FiniteDimensional ℚ (A ⊔ B ⊔ C ⊔ D ⊔ E : Fld) := by
    have : FiniteDimensional ℚ (A ⊔ B : Fld) := IntermediateField.finiteDimensional_sup _ _
    have : FiniteDimensional ℚ (A ⊔ B ⊔ C : Fld) := IntermediateField.finiteDimensional_sup _ _
    have : FiniteDimensional ℚ (A ⊔ B ⊔ C ⊔ D : Fld) := IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  exact ⟨_, this, le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)),
    le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)),
    le_sup_right.trans (le_sup_left.trans le_sup_left), le_sup_right.trans le_sup_left, le_sup_right⟩

open DworkFamily.R.Z in
theorem res2g (hi1 : HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (N n u p f f' l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
    (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld)
    (c : Qb) (ρb : Rep n (kl p)) (Y : Fld) (hJ : PolarisationRationalOverFq N n p (p ^ f') L ρb) (par : Par N n u)
    (hl1 : l ≡ 1 [MOD N]) (hpn : ¬ p ^ f ≡ 1 [MOD n]) (hp2 : p ≠ 2) (fd' : f' ∣ f) (f0 : 0 < f')
    (auxiliary_condition : BigMonodromyGoursatFq Fp Fl (p ^ f')) (fd : Fd L) (hK0 : K0 N n u ≤ L)
    (hout : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) (hc : c ∈ kp L) (hc0 : c ≠ 0)
    (rok : ResidualRepHypothesesFq N n p (p ^ f') L ρb) (hnp : n < p)
    (hL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
      (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1)
    (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (hLY : L ≤ Y) :
    ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
      ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have cm : CM (kp L) L := fd.1
  have hN : 0 < N := by have := par.three; omega
  have hn : 0 < n := par.np.pos
  have hq1 : ¬ p ^ f' ≡ 1 [MOD n] := fun h => hpn (by
    obtain ⟨k, rfl⟩ := fd'
    rw [pow_mul]
    simpa using h.pow k)
  obtain ⟨S⟩ := sig (kp L)
  obtain ⟨Θ⟩ := gm img N n u L c S par hK0 hc hc0
  obtain ⟨op, hop⟩ := om p N
  obtain ⟨ol, hol⟩ := om l N
  obtain ⟨Yg, hY⟩ := goursat_transport_Fq Fp Fl L c S Θ par f0 hnp hq1 auxiliary_condition
  obtain ⟨Ap, tp, hAp⟩ := tf0 prx spc N n u p jp Jp Fp L c S Θ Yg op par cm hK0 hout hc hc0 hop
    (polarisation_matrix_of_rank_lt C.brauerNesbittIrreducibleCase_holds par Fp hnp auxiliary_condition.residual_irreducible_at_p) auxiliary_condition.irreducible_mod_p
  obtain ⟨Al, tl, hAl⟩ := tf0 prx spc N n u l jl Jl Fl L c S Θ 1 ol par cm hK0 hout hc hc0 hol
    (polarisation_matrix_form C.brauerNesbittIrreducibleCase_holds N n u l jl Jl Fl par hl1 auxiliary_condition.residual_irreducible_at_ell) auxiliary_condition.irreducible_mod_l
  have gr := hY Ap Al hAp hAl
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨Bp, gp, rq, jq⟩ := exists_target_rep_rational_Fq prx N n p (p ^ f') L S ρb op cm hop rok hJ
  obtain ⟨Bl, X, gl, hX, hBl⟩ := targetRepModL_holds N n l L S c Fl.R ol Al p0 hN hc0 cm tl
  obtain ⟨k1, k2⟩ := exists_geometric_intertwiner_Fq Ap Bp Al Bl p0 gr rq jq hBl
  obtain ⟨K, Kn, Ko, Ki, Kp⟩ := kx N n p l L S c Fp.R Fl.R op ol Ap Bp Al Bl ρb _ p0 hN hc0 cm tp tl gp gl
  have hD0 : IsSplitPlaceSetAwayFromEll p L ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨Ss, s1, s2, s3⟩ := exists_place_representatives_division p l L ∅ Fact.out cm.tr.1 hD0
  have hSl : ∀ P ∈ Ss, (l : Zb) ∈ P := fun P h => (s1 P h).2.resolve_left (by simp)
  let Ad := Ap.Ad.prod Al.Ad
  let Bd := Bp.Ad.prod Bl.Ad
  have hKq : ∀ h ∈ K, Ad h = 1 ∧ Bd h = 1 := fun h hh => by
    obtain ⟨-, -, -, a1, a2, a3, a4⟩ := Kp h hh
    simp [Ad, Bd, Prod.ext_iff, a1, a2, a3, a4]
  have hBg : ∀ k, S.σ k = 1 → Bd k = 1 := fun k hk => by
    simp [Bd, Prod.ext_iff, adjoint_eq_one_of_isTargetRep gp k hk, adjoint_eq_one_of_isTargetRep gl k hk]
  have hkk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * Bd h := fun h => by
    obtain ⟨k, e1, e2, e3⟩ := k1 h
    exact ⟨k, e1, Prod.ext e2 e3⟩
  let d : (kp L)[X] := Polynomial.X ^ N - Polynomial.C ⟨c, hc⟩
  have hd0 : d ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN _
  obtain ⟨t0, pa, hdt, hina, hsur⟩ := exists_reference_point_hilbert_irreducibility S Ad Bd hi1 fi cm K Kn Ko Y fY gY hKq hBg hkk d hd0
  have ht0 : ((t0 : Qb)) ∈ kp L := t0.2
  have hta : (algebraMap (kp L) Qb t0) ^ N ≠ c := fun e => hdt (by
    have e' : t0 ^ N = ⟨c, hc⟩ := Subtype.ext (by simpa using e)
    simp [d, e'])
  obtain ⟨-, sp, Xp, hXp⟩ := tp.spc _ pa L hta cm.fd le_rfl (cm.le ht0)
  obtain ⟨-, sl, Xl, hXl⟩ := tl.spc _ pa L hta cm.fd le_rfl (cm.le ht0)
  obtain ⟨N1, f1, e1⟩ := rok.sm
  obtain ⟨N2, f2, e2⟩ := gl.sm
  obtain ⟨N3, f3, e3⟩ := sp
  obtain ⟨N4, f4, e4⟩ := sl
  obtain ⟨W, fW, hYW, w1, w2, w3, w4⟩ := five Y N1 N2 N3 N4 fY f1 f2 f3 f4
  have hLW : L ≤ W := hLY.trans hYW
  have hW : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Gal W → Ad h = 1 ∧ Bd h = 1 := fun h hs hm => by
    have hgL : S.σ h ∈ Gal L := Gal_anti hLW hm
    have a1 : ρb (S.σ h) = 1 := e1 _ hgL (Gal_anti w1 hm)
    have a2 := e2 _ hgL (Gal_anti w2 hm)
    have a3 := e3 _ hgL (Gal_anti w3 hm)
    have a4 := e4 _ hgL (Gal_anti w4 hm)
    have b1 : Ap.Ad h = 1 := ad_one Ap h hgL (by rw [hXp h hs hgL, a3, mul_one, mul_inv_cancel])
    have b2 : Al.Ad h = 1 := ad_one Al h hgL (by rw [hXl h hs hgL, a4, mul_one, mul_inv_cancel])
    have b3 : Bp.Ad h = 1 := ad_one Bp h hgL (by rw [gp.hρ h hgL, a1])
    have b4 : Bl.Ad h = 1 := ad_one Bl h hgL (by rw [gl.hρ h hgL]; exact a2)
    exact ⟨Prod.ext b1 b2, Prod.ext b3 b4⟩
  obtain ⟨T, t1, t2⟩ := exists_auxiliary_places_all_cosets S Ad Bd cheb cm pa ht0 Y W fW fY cm.fd hLW hYW hLY hW hsur {l}
  obtain ⟨Sa, sub, sa2, s4⟩ := exists_place_representatives₂ (kp L) T
  have hoff : ∀ P ∈ Sa, (l : Zb) ∉ P := fun P h => (t1 P (sub h)).2.1 l (by simp) Fact.out
  have hmx : ∀ P ∈ Ss ∪ Sa, P.IsMaximal := fun P h => by
    rcases Finset.mem_union.1 h with h | h
    · exact (s1 P h).1
    · exact (t1 P (sub h)).1
  have hsm : ∀ P ∈ Ss ∪ Sa, ∀ P' ∈ Ss ∪ Sa, Same (kp L) P P' → P = P' := fun P h P' h' e => by
    rcases Finset.mem_union.1 h with a | a <;> rcases Finset.mem_union.1 h' with b | b
    · exact s2 P a P' b e
    · obtain ⟨g, -, e⟩ := e
      refine absurd (nat_smul_mem (s := g⁻¹) ?_) (hoff P' b)
      rw [e, inv_smul_smul]
      exact hSl P a
    · obtain ⟨g, -, e⟩ := e
      exact absurd (nat_smul_mem (s := g) (e ▸ hSl P' b)) (hoff P a)
    · exact sa2 P a P' b e
  have hdis : ∀ P ∈ Ss, P ∉ Sa := fun P h h' => hoff P h' (hSl P h)
  have spl : ∀ P ∈ Ss, loc (kp L) P ≤ Gal L := fun P hP => (hL P (s1 P hP).1 (hSl P hP)).2.1
  have ref : ∀ P : Ideal Zb, ∃ k, P ∈ Ss → S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc (kp L) P →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
    intro P
    by_cases hP : P ∈ Ss
    · have : HasReferencePointFq (p ^ f') Ap Bp p0 (loc (kp L) P) := by
        have := hL P (s1 P hP).1 (hSl P hP)
        obtain ⟨Z, hZ, e⟩ := DworkFamily.R.rfl N n p L S c Fp.R op Ap Bp ρb p0 P hN hc0 cm tp gp this.2.1 this.2.2
        exact ⟨Z, fix_pow' hZ, e⟩
      obtain ⟨k, hk⟩ := k2 _ this
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hP⟩
  choose k₀ hk₀ using ref
  have hodd : Odd n := par.np.odd_of_ne_two par.n2
  obtain ⟨M, a, pb, gal, tr, ha, hd, hfix, hS, hSa⟩ := moret_bailly_adjoint_action_general img fi (kp L) S _ Ad Bd K p0 Ss Sa d k₀ t0 pa cm.tr hmx hsm
    hdis
    (by
      rw [eval_sub, eval_pow, eval_X, eval_C, zero_pow hN.ne', zero_sub, neg_ne_zero]
      exact fun h => hc0 (congrArg Subtype.val h)) hdt Kn Ko Ki hina hKq hBg hkk
    (fun P hP => ⟨(hk₀ P hP).1, fun g h1 h2 => Prod.ext ((hk₀ P hP).2.2 g h1 h2).1 ((hk₀ P hP).2.2 g h1 h2).2⟩)
    (fun P hP g h1 h2 => (t1 P (sub hP)).2.2.2 g h1 h2.1)
    (fun s hs => by
      obtain ⟨k, e1, -, e3⟩ := k2 {s} (reference_point_complex_conj_Fq Ap Bp p0 s hN hc0 f0 hodd hp2 cm tp gp gr.projFixedOutsideTransported jq hs)
      exact ⟨k, e1, fun g h1 h2 => Prod.ext (e3 g h1 h2).1 (e3 g h1 h2).2⟩)
  have hac : a ^ N ≠ c := by
    intro h; apply hd
    simp only [d]
    rw [map_sub, map_pow, aeval_X, aeval_C, h]
    exact sub_self c
  obtain ⟨η, cdp, isop, hη⟩ := out N n p L M S c a Fp.R op Ap Bp ρb pb hn cm gal.1 tr ha hac tp gp
    (fun g h1 h2 => congrArg Prod.fst (hfix g h1 h2))
  obtain ⟨η', cdl, isol, hη'⟩ := out N n l L M S c a Fl.R ol Al Bl _ pb hn cm gal.1 tr ha hac tl gl
    (fun g h1 h2 => congrArg Prod.snd (hfix g h1 h2))
  have s5 : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ P ∈ Ss, ∃ s ∈ Gal (kp L), P' = s • P :=
    fun P' hP' h => s3 P' hP' (Or.inr h)
  have splM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp L) P ≤ Gal M := by
    intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact (hS P hP s hs).1
  have setup : ∀ P ∈ Ss, ∀ s ∈ Gal (kp L), ∀ τ ∈ Dec (s • P), τ ∈ Gal (M ⊔ L) → ∃ w g g₂, S.σ w = s ∧
      Al.Ad w = Bl.Ad w ∧ MemPlaceDecompositionGroup pb g ∧ S.σ g = τ ∧ MemPlaceDecompositionGroup p0 g₂ ∧ S.σ g₂ = s⁻¹ * τ * s ∧ S.σ g₂ ∈ loc L P ∧
      S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ ∧ g⁻¹ * (w * g₂ * w⁻¹) ∈ K := by
    intro P hP s hs τ h1 h2
    obtain ⟨-, -, w, w1, w2, w3⟩ := hS P hP s hs
    have hτ : τ ∈ Gal (kp L) := gal_le cm.le (gal_sup h2).2
    obtain ⟨g, g1, g2⟩ := S.lift a pb τ hτ ((gal_sup h2).1 ⟨a, ha⟩)
    have hm : s⁻¹ * τ * s ∈ loc (kp L) P := ⟨dec_conj h1, (Gal (kp L)).mul_mem ((Gal (kp L)).mul_mem (inv_mem hs) hτ) hs⟩
    obtain ⟨g₂, e1, e2⟩ := S.lift 0 p0 _ hm.2 (map_zero _)
    have e3 : S.σ g = s * S.σ g₂ * s⁻¹ := by rw [g2, e2]; group
    refine ⟨w, g, g₂, w1, ?_, g1, g2, e1, e2, ?_, by rw [w1, e3], w3 g g₂ g1 e1 (e2 ▸ hm) e3⟩
    · have := congrArg Prod.snd w2
      simpa [Ad, Bd, (hk₀ P hP).2.1] using this
    · rw [e2]; exact ⟨hm.1, spl P hP hm⟩
  refine ⟨M, a, η, η', ⟨tr, gal, ha, by simp, fun P h h' => splM P h h', ?_, iso_tw _ _ _ X _ isol, isop, cdl, cdp,
    ?_, by simp⟩, ?_⟩
  · intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact good N P s a c hN (s1 P hP).1 (hS P hP s⁻¹ (inv_mem hs)).2.1 (hL _ hP' h).1
  · intro P' hP' h τ hτ
    have h' := h.resolve_left (by simp)
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h'
    obtain ⟨w, g, g₂, w1, w2, g1, g2, e1, -, e3, e4, e5⟩ := setup P hP s hs τ hτ.1 hτ.2
    obtain ⟨w0, v1, v2⟩ := S.lift 0 p0 s hs (map_zero _)
    have := hη' g g1 (g2 ▸ hτ.2)
    rw [← g2]
    exact trl_holds n l L S Al (fun τ => X * red (Fl.R c 0) τ * X⁻¹) p0 K w w0 g g₂ _ hn cm hX (fun h hh => ⟨(Kp h hh).1, (Kp h hh).2.2.1⟩) v1
      (v2.trans w1.symm) (w2.trans (hBl w w0 v1 (v2.trans w1.symm))) e1 e3.2 e4 e5 this
  · refine disjointOfFrobeniusCosets_holds L M Y fY gY hLY fun g hg => ?_
    obtain ⟨P, hP, φ, hF, hφ⟩ := t2 g hg
    obtain ⟨P', hP', s, hs, e⟩ := s4 P hP
    obtain ⟨m1, -, m3, -⟩ := t1 P hP
    exact ⟨P, φ, m1, inf_le_left.trans m3, e ▸ hSa P' hP' s hs, hF, hφ⟩
end DworkFamily.F.RationalPolarisationFq
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily DworkFamily.R Fr RationalPolarisationFq

theorem residualMatchAnyImage_of_hilbert_chebotarev (hi1 : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) : ResidualMatchAnyImage := by
  intro N n u p f l _ _ jp jl Jp Jl Fp Fl L c ρb Y hPar hpN hlN hl1 hpn hp2 hnp ⟨f', fd', f0, auxiliary_condition, hRho⟩ hFd hK0 hA
    hc hc0 hPl fY gY hLY
  have hq1 : ¬ p ^ f' ≡ 1 [MOD n] := fun h => hpn (by
    obtain ⟨k, rfl⟩ := fd'
    rw [pow_mul]
    simpa using h.pow k)
  obtain ⟨Z, hOk, hJ⟩ := exists_conj_rational_polarisation_Fq om N n p f' L ρb hPar.np hPar.n2 f0 hq1 hFd.1 hRho
  obtain ⟨Lp, τ, η, η', O, hd⟩ := res2g hi1 cheb N n u p f f' l jp jl Jp Jl Fp Fl L c (fun g => Z * ρb g * Z⁻¹) Y hJ
    hPar hl1 hpn hp2 fd' f0 auxiliary_condition hFd hK0 hA hc hc0 hOk hnp
    (fun Q hQ hl => by
      obtain ⟨h1, h2, h3⟩ := hPl Q hQ hl
      refine ⟨h1, h2, fun g hg => ?_⟩
      obtain ⟨⟨a, ha⟩, hb⟩ := h3 g hg
      exact ⟨⟨a, P.sc_conj Z _ a ha⟩, hb⟩) fY gY hLY
  refine ⟨Lp, τ, η, η', { O with isoP := ?_ }, hd⟩
  obtain ⟨X, hX⟩ := O.isoP
  refine ⟨X * Z, fun h hh => ?_⟩
  rw [hX h hh, P.tw_conj]
  group
end DworkFamily.F

end
end
