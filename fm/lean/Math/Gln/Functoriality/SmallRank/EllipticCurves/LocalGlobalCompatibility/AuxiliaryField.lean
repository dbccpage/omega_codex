import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SolubleExtension
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticTwist
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
variable {l : ℕ} [Fact l.Prime]
theorem cc_of {K : Fld} [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (π : AutomorphicRepresentationsGL.Cusp K (Fin 2))
    (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) : π.IsCC (AutomorphicRepresentationsGL.Hecke.one K) :=
  CentralCharacterSatake.cc0 π ((gm K W).2.mono fun v g => by
    rw [(hM v g).2]
    obtain ⟨α, β, -, h2, h3⟩ := exists_roots_eq_pair ((a W v : ℂ) / (√(q v) : ℝ))
    have e : sE W v = {α, β} := h3
    rw [e]; simpa using h2)
theorem frob_cyc {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : IsFrob k P g) {f : ℕ}
    (hf : ((GaloisComparison.qq k P : ℕ) : ZMod (l ^ 2)) ^ f = 1) : g ^ f ∈ Gal (cyc (l ^ 2)) := by
  have := hP
  have l2 : ((l ^ 2 : ℕ) : Zb) ∉ P := fun m => hl (by
    have := hP.isPrime.mem_of_pow_mem 2 (by simpa using m)
    exact this)
  refine mem_Gal_cyc.2 fun z hz => ?_
  have gz : ∀ n : ℕ, (g ^ n) z = z ^ (GaloisComparison.qq k P ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, WeilDeligneTheory.frob_root l2 hz hg, map_pow, ih, ← pow_mul, ← pow_succ]
  rw [gz]
  have c : (GaloisComparison.qq k P ^ f) ≡ 1 [MOD l ^ 2] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast; exact hf
  have := pow_eq_pow_mod (M := Qb) (GaloisComparison.qq k P ^ f) hz
  rw [this, show GaloisComparison.qq k P ^ f % l ^ 2 = 1 % l ^ 2 from c, ← pow_eq_pow_mod _ hz, pow_one]
theorem unip {z : GL (Fin 2) (ZMod l)} (h10 : z.val 1 0 = 0) (h00 : z.val 0 0 = 1) (h11 : z.val 1 1 = 1) (n : ℕ) :
    (z ^ n).val 1 0 = 0 ∧ (z ^ n).val 0 0 = 1 ∧ (z ^ n).val 1 1 = 1 ∧ (z ^ n).val 0 1 = n * z.val 0 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b, c, d⟩ := ih
    rw [pow_succ, Units.val_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, h10, h00, h11]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩
theorem unip_l {z : GL (Fin 2) (ZMod l)} (h10 : z.val 1 0 = 0) (h00 : z.val 0 0 = 1) (h11 : z.val 1 1 = 1) : z ^ l = 1 := by
  obtain ⟨a, b, c, d⟩ := unip h10 h00 h11 l
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c, d]
theorem pow_mem_gal_torsionField (hX : T.TateModuleExistence) {F : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} (o : IsEllipticCurveOver F W) (t : Tate F W e ρ)
    (Y : GL (Fin 2) ℤ_[l]) {h : G} (hh : h ∈ Gal F) (t1 : (Y * ρ h * Y⁻¹).val 1 0 = 0)
    (t2 : (Y * ρ h * Y⁻¹).val 0 0 = ez l h) (t3 : (Y * ρ h * Y⁻¹).val 1 1 = 1) (hc : h ∈ Gal (cyc l)) :
    h ^ l ∈ Gal (tf F W l) := by
  obtain ⟨hom, -, h3, -⟩ := ((hX F W o).2.2.2.2 l).2 e ρ t
  let U : GL (Fin 2) ℤ_[l] →* GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l))
  have pw : ∀ n : ℕ, ρ (h ^ n) = ρ h ^ n ∧ h ^ n ∈ Gal F := fun n => by
    induction n with
    | zero =>
      have := hom 1 (one_mem _) 1 (one_mem _)
      simpa [one_mem] using this
    | succ n ih => rw [pow_succ, hom _ ih.2 _ hh, ih.1, pow_succ]; exact ⟨rfl, mul_mem ih.2 hh⟩
  have hz : U (Y * ρ h * Y⁻¹) ^ l = 1 := by
    have e1 : (U (Y * ρ h * Y⁻¹)).val 1 0 = 0 := by
      show PadicInt.toZMod ((Y * ρ h * Y⁻¹).val 1 0) = 0
      rw [t1, map_zero]
    have e2 : (U (Y * ρ h * Y⁻¹)).val 0 0 = 1 := by
      show PadicInt.toZMod ((Y * ρ h * Y⁻¹).val 0 0) = 1
      rw [t2]
      have := BigImagePersistence.mem_cyc.1 hc
      have h' : um l (ez l h) = 1 := (BigImagePersistence.um_ez_eq_modCyclotomicCharacter h).trans this
      exact congrArg Units.val h'
    have e3 : (U (Y * ρ h * Y⁻¹)).val 1 1 = 1 := by
      show PadicInt.toZMod ((Y * ρ h * Y⁻¹).val 1 1) = 1
      rw [t3, map_one]
    exact unip_l e1 e2 e3
  have m1 : md ρ (h ^ l) = 1 := by
    have : md ρ (h ^ l) = U (ρ (h ^ l)) := rfl
    rw [this, (pw l).1, map_pow]
    rw [map_mul, map_mul, map_inv, conj_pow] at hz
    exact conj_eq_one_iff.1 hz
  have := (h3 1 (h ^ l) (pw l).2).2 (fun i j => by
    have z : PadicInt.toZMod ((ρ (h ^ l)).val i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j) = 0 := by
      have m2 := congrArg (fun u : GL (Fin 2) (ZMod l) => u.val i j) m1
      have m3 : PadicInt.toZMod ((ρ (h ^ l)).val i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) i j := m2
      rw [map_sub, m3]
      fin_cases i <;> fin_cases j <;> simp
    have m4 : (ρ (h ^ l)).val i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j ∈ RingHom.ker (PadicInt.toZMod (p := l)) := z
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at m4
    simpa using m4)
  simpa using this
theorem cyclotomicCharacter_frobenius_ne_one {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ)
    (q1 : 1 < GaloisComparison.qq k P) (ql : GaloisComparison.qq k P ^ 2 < l) : ez l φ ≠ 1 ∧ ez l (φ * φ) ≠ 1 := by
  have := hP
  have lp : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have zp := ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity l
  set z := ClassFieldsTheory.R.ze l
  have z1 : z ^ l = 1 := zp.pow_eq_one
  have fz : φ z = z ^ GaloisComparison.qq k P := WeilDeligneTheory.frob_root hl z1 hφ
  have cy : ∀ g : G, ez l g = 1 → g z = z := fun g h => by
    have m : g ∈ Gal (cyc l) := BigImagePersistence.mem_cyc.2 ((BigImagePersistence.um_ez_eq_modCyclotomicCharacter g).symm.trans (by rw [h]; simp))
    exact mem_Gal_cyc.1 m z z1
  have ne : ∀ n : ℕ, 1 < n → n < l + 1 → z ^ n ≠ z := fun n a b e => by
    have z0 : z ≠ 0 := zp.ne_zero (NeZero.ne l)
    have e1 : z ^ (n - 1) = 1 := by
      have : z ^ (n - 1) * z = 1 * z := by rw [← pow_succ, Nat.sub_add_cancel a.le, e, one_mul]
      exact mul_right_cancel₀ z0 this
    have := Nat.le_of_dvd (by omega) (zp.dvd_of_pow_eq_one _ e1)
    omega
  refine ⟨fun h => ne _ q1 (by nlinarith) (fz ▸ cy _ h), fun h => ne (GaloisComparison.qq k P ^ 2) (by nlinarith) (by omega) ?_⟩
  have := cy _ h
  rw [AlgEquiv.mul_apply, fz, map_pow, fz, ← pow_mul] at this
  rwa [sq]
theorem definedOver_of_le₂ {k F : Fld} {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver k W) (hk : k ≤ F) (fd : FiniteDimensional ℚ F) : IsEllipticCurveOver F W :=
  ⟨fd, hk h.a₁, hk h.a₂, hk h.a₃, hk h.a₄, hk h.a₆, h.ne⟩
theorem tate_up {k F : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} (h : Tate k W e ρ) (hk : k ≤ F) : Tate F W e ρ :=
  ⟨h.1, fun g hg => h.2 g (Gal_anti hk hg)⟩
theorem not_mem_of {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {n : ℕ} (hn : GaloisComparison.qq K P < n)
    (np : n.Prime) : (n : Zb) ∉ P := fun m => by
  let x : WeilDeligneTheory.Pt := WeilDeligneTheory.ptP K inferInstance P hP
  have q1 : 1 < GaloisComparison.qq K P := (LocalCoefficients.wlf.weil.phi x).2.2.1
  have q2 : GaloisComparison.qq K P = Ideal.absNorm (P.under (𝓞 K)) := (LocalCoefficients.wlf.weil.phi x).2.2.2
  have m1 : ((GaloisComparison.qq K P : ℕ) : 𝓞 K) ∈ P.under (𝓞 K) := by
    rw [q2]; exact Ideal.absNorm_mem _
  have m2 : ((GaloisComparison.qq K P : ℕ) : Zb) ∈ P := by
    have := Ideal.mem_comap.1 m1
    simpa using this
  have cp : Nat.Coprime n (GaloisComparison.qq K P) := (Nat.Prime.coprime_iff_not_dvd np).2 (Nat.not_dvd_of_pos_of_lt (by omega) hn)
  have bz := Nat.gcd_eq_gcd_ab n (GaloisComparison.qq K P)
  rw [cp.gcd_eq_one] at bz
  have e : (1 : Zb) = (n : Zb) * ((Nat.gcdA n (GaloisComparison.qq K P) : ℤ) : Zb) + ((GaloisComparison.qq K P : ℕ) : Zb) * ((Nat.gcdB n (GaloisComparison.qq K P) : ℤ) : Zb) := by
    have := congrArg (Int.cast : ℤ → Zb) bz
    push_cast at this
    exact this
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_right _ m) (P.mul_mem_right _ m2)))
theorem not_dih_of_inertia_nontrivial (hCh : Chebotarev) (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hI : T.AbelianInertiaImages) {k : Fld} {W : WeierstrassCurve Qb}
    (o : IsEllipticCurveOver k W) {P : Ideal Zb} (hP : P.IsMaximal)
    (spl : ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), (l : Zb) ∉ P → Tate k W e ρ → ∃ Y : GL (Fin 2) ℤ_[l],
      ∀ g ∈ loc k P, (Y * ρ g * Y⁻¹).val 1 0 = 0 ∧ (Y * ρ g * Y⁻¹).val 0 0 = ez l g ∧ (Y * ρ g * Y⁻¹).val 1 1 = 1)
    (ram : ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), (l : Zb) ∉ P → Tate k W e ρ → ∀ K : Fld, k ≤ K →
      FiniteDimensional ℚ K → ∃ g ∈ Ine P ⊓ Gal K, ρ g ≠ 1) {K : Fld} (h : k ≤ K) (fK : FiniteDimensional ℚ K) :
    ¬ EllipticTateModule.IsDihedralCurve K W := by
  have : NumberField K := { to_finiteDimensional := fK }
  let x : WeilDeligneTheory.Pt := WeilDeligneTheory.ptP K fK P hP
  have q1 : 1 < GaloisComparison.qq K P := (LocalCoefficients.wlf.weil.phi x).2.2.1
  obtain ⟨l, hl1, lp⟩ := Nat.exists_infinite_primes (GaloisComparison.qq K P ^ 2 + 1)
  have : Fact l.Prime := ⟨lp⟩
  have lP : (l : Zb) ∉ P := not_mem_of hP (by nlinarith) lp
  obtain ⟨e, ρ, t⟩ := ((hX k W o).2.2.2.2 l).1
  obtain ⟨Y, hY⟩ := spl l e ρ lP t
  obtain ⟨φ, hφ⟩ := exists_frob x
  have hφ' : IsFrob K P φ := hφ
  have m : φ ∈ loc K P := ⟨(LocalCoefficients.wlf.weil.le x).2 (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ) |>.1, hφ'.1⟩
  obtain ⟨c1, c2⟩ := cyclotomicCharacter_frobenius_ne_one hP lP hφ' q1 (by omega)
  exact not_dihedralInducedData hCh hX hT hI (definedOver_of_le₂ o h fK) (tate_up t h) hP lP Y (fun g hg => hY g ⟨hg.1, Gal_anti h hg.2⟩)
    (fun K' h' f' => ram l e ρ lP t K' (h.trans h') f') m c2 c1
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg)
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
variable {l : ℕ} [Fact l.Prime] {K E₀ : Fld}
theorem not_mem_K (tr : TR K) {d : ℕ} (d0 : 0 < d) {δ : Qb} (hδ : δ ^ 2 = -(d : Qb)) : δ ∉ K := fun m => by
  have := tr.1
  have := CharactersWithLocalConditions.nf K
  obtain ⟨j⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := exists_conj j
  have hc' : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨j, hc⟩
  have cK := SolubleExtensionBadPlaces.conj_K tr hc'
  have e := PolarisedDeformation.mh1.conj_neg d0 hδ hc'
  rw [mem_Gal.1 cK δ m] at e
  have z : δ = 0 := self_eq_neg.1 e
  rw [z] at hδ
  have : (d : Qb) = 0 := by simpa using hδ.symm
  exact d0.ne' (by exact_mod_cast this)
theorem relfinrank_sup_imaginaryQuadratic_eq_two (tr : TR K) {d : ℕ} (d0 : 0 < d) {δ : Qb} (hδ : δ ^ 2 = -(d : Qb))
    (hE : E₀ = IntermediateField.adjoin ℚ {δ}) : K.relfinrank (K ⊔ E₀) = 2 := by
  have hle : K ≤ K ⊔ E₀ := le_sup_left
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle]
  have e : IntermediateField.extendScalars hle = IntermediateField.adjoin K {δ} := by
    have a1 : ∀ y ∈ K, y ∈ (IntermediateField.adjoin K {δ}).restrictScalars ℚ := fun y hy =>
      (IntermediateField.adjoin K {δ}).algebraMap_mem (⟨y, hy⟩ : K)
    have a2 : δ ∈ (IntermediateField.adjoin K {δ}).restrictScalars ℚ := IntermediateField.mem_adjoin_simple_self K δ
    have le : K ⊔ E₀ ≤ (IntermediateField.adjoin K {δ}).restrictScalars ℚ :=
      sup_le a1 (hE ▸ IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 a2))
    have a3 : δ ∈ K ⊔ E₀ := le_sup_right (a := K) (b := E₀) (hE ▸ IntermediateField.mem_adjoin_simple_self ℚ δ)
    exact le_antisymm (fun x hx => le ((IntermediateField.mem_extendScalars hle).1 hx))
      (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 ((IntermediateField.mem_extendScalars hle).2 a3)))
  rw [e]
  have int : IsIntegral K δ := Algebra.IsIntegral.isIntegral δ
  rw [IntermediateField.adjoin.finrank int]
  set p : K[X] := X ^ 2 + C ((d : ℕ) : K) with hp
  have p0 : aeval δ p = 0 := by
    simp [hp, hδ]
  have dv := minpoly.dvd K δ p0
  have pd : p.natDegree = 2 := by rw [hp, natDegree_add_C, natDegree_X_pow]
  have pn : p ≠ 0 := fun z => by rw [z] at pd; simp at pd
  have u := natDegree_le_of_dvd dv pn
  have v := minpoly.natDegree_pos int
  have w : (minpoly K δ).natDegree ≠ 1 := fun h => by
    obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h
    exact not_mem_K tr d0 hδ (hy ▸ y.2)
  omega
variable [NumberField K]
theorem exists_frobenius_hecke_compatible {Wk : WeierstrassCurve K} [Wk.IsElliptic] {πK : Cusp K (Fin 2)}
    (hM : ∀ v, Good Wk v → (πK.loc v).Sph ∧ RamanujanSelberg.satR πK v = sE Wk v) {R : Rep 2 (Ol l)} (hE : IsEllipticCurveGaloisRep Wk R)
    (ι : Ql l ≃+* ℂ) {U : Set (Ideal Zb)} :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → P ∉ U → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 πK P hP) := by
  obtain ⟨B, hB⟩ := ModularityQuadraticParameters.off_good gm Wk
  refine ⟨insert l B, fun P hP o _ => ?_⟩
  obtain ⟨h1, h2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert (Fact.out) o
  have g := hB P hP h2
  have e : hp2 πK P hP = hs (GaloisComparison.qq K P) (sE Wk (pl K P hP)) := by
    rw [← (hM _ g).2]; rfl
  rw [e]
  exact ModularityQuadraticParameters.frob_eq ι Wk hE hP h1 g
theorem inert {Wk : WeierstrassCurve K} [Wk.IsElliptic] {πK : Cusp K (Fin 2)}
    (hM : ∀ v, Good Wk v → (πK.loc v).Sph ∧ RamanujanSelberg.satR πK v = sE Wk v) (hBr : T.MinimalModelComparison) (hB : T.GoodReductionBasics)
    (o : IsEllipticCurveOver K (Wk.map (algebraMap K Qb))) (nd : ¬ EllipticTateModule.IsDihedralCurve K (Wk.map (algebraMap K Qb))) (r2 : K.relfinrank (K ⊔ E₀) = 2)
    (B₀ : Finset ℕ) : ∃ P hP, Off B₀ P ∧ ¬ loc K P ≤ Gal E₀ ∧ Sph πK P ∧ (hp2 πK P hP).coeff 1 ≠ 0 := by
  obtain ⟨B, hB'⟩ := ModularityQuadraticParameters.off_good gm Wk
  by_contra c
  push_neg at c
  refine nd ⟨K ⊔ E₀, le_sup_left, r2, B ∪ B₀, fun P hP o' hn => ?_⟩
  obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o'
  have g := hB' P hP o1
  have n2 : ¬ loc K P ≤ Gal E₀ := fun h => hn fun x hx => mem_Gal_sup.2 ⟨hx.2, h hx⟩
  have s : Sph πK P := ⟨hP, (hM _ g).1⟩
  have ga := (good_iff_goodAt_place hBr Wk Wk.isUnit_Δ.ne_zero hP (pl K P hP) rfl).2.2.1 g
  have e : hp2 πK P hP = (HeckePolynomialOfCurve Wk P hP).map (Int.castRingHom ℂ) := by
    rw [← ModularityQuadraticParameters.hs_sE_eq_map_HE]
    rw [← (hM _ g).2]; rfl
  have z := c P hP o2 n2 s
  rw [e] at z
  have a0 : a Wk (pl K P hP) = 0 := by
    simpa [HeckePolynomialOfCurve, coeff_X, coeff_C] using z
  rwa [a0] at ga
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
variable {l : ℕ} [Fact l.Prime]
theorem tr_of_conj {K : Fld} (fK : FiniteDimensional ℚ K) (h : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal K) : TR K := by
  have := CharactersWithLocalConditions.nf K
  refine ⟨fK, ⟨fun w => ?_⟩⟩
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := exists_ext K w.embedding
  obtain ⟨c, hc⟩ := exists_conj φ
  ext x
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hφ, ← hc, mem_Gal.1 (h c ⟨φ, hc⟩) x x.2]
theorem tr_sup {k : Fld} (hk : TR k) {d : ℕ} {δ : Qb} (d0 : 0 < d) (hδ : δ ^ 2 = (d : Qb)) :
    TR (k ⊔ IntermediateField.adjoin ℚ {δ}) := by
  have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have := hk.1
  refine tr_of_conj (IntermediateField.finiteDimensional_sup k _) fun c hc => mem_Gal_sup.2 ⟨SolubleExtensionBadPlaces.conj_K hk hc, ?_⟩
  rw [mem_Gal_adjoin]
  obtain ⟨φ, hφ⟩ := hc
  have e : (φ δ) ^ 2 = (d : ℂ) := by rw [← map_pow, hδ]; simp
  have r : (starRingEnd ℂ) (φ δ) = φ δ := by
    have im : (φ δ).im = 0 := by
      have a1 := congrArg Complex.im e
      have a2 := congrArg Complex.re e
      simp only [sq, Complex.mul_im, Complex.mul_re, Complex.natCast_im, Complex.natCast_re] at a1 a2
      have a3 : (φ δ).re * (φ δ).im = 0 := by linarith
      have dp : (0 : ℝ) < d := by exact_mod_cast d0
      rcases mul_eq_zero.1 a3 with a | a
      · rw [a] at a2; nlinarith [mul_self_nonneg (φ δ).im]
      · exact a
    exact Complex.conj_eq_iff_im.2 im
  exact φ.injective ((hφ δ).trans r)
theorem exists_char {P : Ideal Zb} (hP : P.IsMaximal) {n : ℕ} (n0 : n ≠ 0) (h : (n : Zb) ∈ P) :
    ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl n0
  | one => exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h)) hP.ne_top
  | prime p hp => exact ⟨p, hp, h⟩
  | mul a b ia ib =>
    rw [Nat.cast_mul] at h
    rcases hP.isPrime.mem_or_mem h with h | h
    · exact ia (left_ne_zero_of_mul n0) h
    · exact ib (right_ne_zero_of_mul n0) h
theorem deg_pow {x : WeilDeligneTheory.Pt} {g : G} (hg : IsFrob x.k x.P g) (n : ℕ) : g ^ n ∈ x.W ∧ WeilDeligneTheory.deg x.k x.P (g ^ n) = n := by
  have W := LocalCoefficients.wlf.weil
  have gW : g ∈ x.W := WeilDeligneTheory.mem_weilGroup_of_isFrob hg
  have d1 := ((W.ker x g gW).2).2 hg
  induction n with
  | zero => exact ⟨one_mem _, by simpa using ((W.ker x 1 (one_mem _)).1).2 (one_mem _)⟩
  | succ n ih =>
    rw [pow_succ]
    refine ⟨mul_mem ih.1 gW, ?_⟩
    rw [W.mul x _ ih.1 _ gW, ih.2, d1]; push_cast; rfl
theorem odd_out {F K : Fld} (h : F ≤ K) (fF : FiniteDimensional ℚ F) (fK : FiniteDimensional ℚ K) {P : Ideal Zb}
    (hP : P.IsMaximal) {g : G} (hg : IsFrob F P g) {m : ℕ} (hm : Odd m) (gm : g ^ m ∈ loc K P) :
    ∃ (f : ℕ) (φ : G), Odd f ∧ IsFrob K P φ ∧ (g ^ f)⁻¹ * φ ∈ WeilDeligneTheory.LocalInertiaGroup F P := by
  have W := LocalCoefficients.wlf.weil
  let x : WeilDeligneTheory.Pt := WeilDeligneTheory.ptP F fF P hP
  let y : WeilDeligneTheory.Pt := WeilDeligneTheory.ptP K fK P hP
  have le : x.IsLocalExtension y := ⟨h, rfl⟩
  obtain ⟨eW, f, f0, -, dg, -, -⟩ := W.sub x y le
  obtain ⟨φ, hφ⟩ := exists_frob y
  have hg' : IsFrob x.k x.P g := hg
  have gW : g ^ m ∈ y.W := by rw [eW]; exact ⟨(deg_pow hg' m).1, gm.2⟩
  have e1 := dg _ gW
  rw [(deg_pow hg' m).2] at e1
  have fm : f ∣ m := by
    have : (f : ℤ) ∣ (m : ℤ) := ⟨_, e1⟩
    exact_mod_cast this
  have fo : Odd f := Odd.of_dvd_nat hm fm
  have φW : φ ∈ y.W := WeilDeligneTheory.mem_weilGroup_of_isFrob hφ
  have d1 : WeilDeligneTheory.deg y.k y.P φ = 1 := ((W.ker y φ φW).2).2 hφ
  have e2 := dg φ φW
  rw [d1, mul_one] at e2
  have φx : φ ∈ x.W := by rw [eW] at φW; exact φW.1
  have gf := deg_pow hg' f
  refine ⟨f, φ, fo, hφ, ?_⟩
  have m1 : (g ^ f)⁻¹ * φ ∈ x.W := mul_mem (inv_mem gf.1) φx
  refine ((W.ker x _ m1).1).1 ?_
  rw [W.mul x _ (inv_mem gf.1) _ φx, e2]
  have e3 := W.mul x _ gf.1 _ (inv_mem gf.1)
  rw [mul_inv_cancel, ((W.ker x 1 (one_mem _)).1).2 (one_mem _), gf.2] at e3
  omega
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicTensorProduct (und fd)
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
structure Hy : Prop where
  mf : ModularityTotallyRealSubfields
  C : TotallyRealAndCMFunctoriality.FunctorialityTheorems
  S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
  sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne
  ru : RamanujanSelberg.UnramifiedParameterRestriction₂
  pu : RamanujanSelberg.UnramifiedParameterSatakeMatch
  fa : TotallyRealFieldWithFrobeniusPower
  mz : TateModuleNonIntegralJ
  st : SteinbergIwahoriEigenvector
  bg : MoretBaillyTheory.T.BigImageChebotarev
  od : OddOrderPrimesChebotarev
  tx : T.TateModuleExistence
  tg : T.TateModuleGoodReduction
  br : T.MinimalModelComparison
  a21 : WeilDeligneTheory.SolvableExtPrescribedCompletions
  bf : T.FullImagePersists
  du : T.DualReductionDictionary
  gd : T.GoodReductionBasics
  se : T.SplitPrimesBoundedPPart
  ine : T.AbelianInertiaImages
  ch : Chebotarev
theorem residueCard_mem {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) : ((GaloisComparison.qq K P : ℕ) : Zb) ∈ P := by
  let x : WeilDeligneTheory.Pt := WeilDeligneTheory.ptP K inferInstance P hP
  have q2 : GaloisComparison.qq K P = Ideal.absNorm (P.under (𝓞 K)) := (LocalCoefficients.wlf.weil.phi x).2.2.2
  have m1 : ((GaloisComparison.qq K P : ℕ) : 𝓞 K) ∈ P.under (𝓞 K) := by
    rw [q2]; exact Ideal.absNorm_mem _
  have := Ideal.mem_comap.1 m1
  simpa using this
abbrev CurveOverAlgClosure {k : Fld} (W : WeierstrassCurve k) : WeierstrassCurve Qb := W.map (algebraMap k Qb)
abbrev Spl (k : Fld) (V : WeierstrassCurve Qb) (P : Ideal Zb) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), (l : Zb) ∉ P → Tate k V e ρ → ∃ Y : GL (Fin 2) ℤ_[l],
    ∀ g ∈ loc k P, (Y * ρ g * Y⁻¹).val 1 0 = 0 ∧ (Y * ρ g * Y⁻¹).val 0 0 = ez l g ∧ (Y * ρ g * Y⁻¹).val 1 1 = 1
abbrev Ram (k : Fld) (V : WeierstrassCurve Qb) (P : Ideal Zb) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), (l : Zb) ∉ P → Tate k V e ρ → ∀ K : Fld, k ≤ K →
    FiniteDimensional ℚ K → ∃ g ∈ Ine P ⊓ Gal K, ρ g ≠ 1
theorem stage0 (H : Hy) {k : Fld} [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
    (π : Cusp k (Fin 2)) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : IsFrob k P g) {N : Fld}
    (fN : FiniteDimensional ℚ N) :
    ∃ (k₁ E₀ N' : Fld) (d : ℕ) (δ : Qb), k ≤ k₁ ∧ TR k₁ ∧ IsFrob k₁ P g ∧ (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k₁ ∧ x ^ 2 = m) ∧
      FiniteDimensional ℚ N' ∧ (Gal N').Normal ∧ Gal N' ≤ Gal N ∧ k₁ ≤ N' ∧ d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧
      E₀ = IntermediateField.adjoin ℚ {δ} ∧ Dec P ≤ Gal E₀ ∧
      ∀ (F : Fld), k ≤ F → FiniteDimensional ℚ F → ∀ (P' : Ideal Zb) (hP' : P'.IsMaximal), P' ∈ ExceptionalPlaceSet F E₀ (CurveOverAlgClosure W) →
        ∀ a ∈ AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k (pl k P' hP')) π, ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k (pl k P' hP')).P, g ∈ Gal N' →
          a.1.1.1 g = a.1.1.1 1 := by
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have oW : IsEllipticCurveOver k (CurveOverAlgClosure W) := (good_iff_goodAt_place H.br W hΔ hP (pl k P hP) rfl).1
  have trk : TR k := ⟨inferInstance, inferInstance⟩
  have := hP
  have q1 : 1 < GaloisComparison.qq k P := WeilDeligneTheory.one_lt_residueCard₁₃ k P
  obtain ⟨p, pp, pP⟩ := exists_char hP (by omega) (residueCard_mem (K := k) hP)
  have fb : FiniteDimensional ℚ (⊥ : Fld) := inferInstance
  obtain ⟨d₁, δ₁, d1p, -, -, e1, s1, -, -⟩ := H.se.2 ⊥ {p} 0 1 fb
  obtain ⟨d, δ, dp, -, d8, e2, s2, -, ur⟩ := H.se.2 ⊥ {p} 0 (-1) fb
  have e1' : δ₁ ^ 2 = (d₁ : Qb) := by simpa using e1
  have e2' : δ ^ 2 = -(d : Qb) := by simpa using e2
  have d7 : d % 8 = 7 := by
    have : (-(d : ℤ)) % 8 = 1 := by simpa using d8
    omega
  set Q₁ : Fld := IntermediateField.adjoin ℚ {δ₁} with hQ
  have DQ : Dec P ≤ Gal Q₁ := s1 p (Finset.mem_singleton_self _) pp P hP pP
  have DE : Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := s2 p (Finset.mem_singleton_self _) pp P hP pP
  have tk₁ : TR (k ⊔ Q₁) := tr_sup trk d1p.pos e1'
  have fk₁ := tk₁.1
  have nk₁ := CharactersWithLocalConditions.nf (k ⊔ Q₁)
  have gD : g ∈ Dec P := ((LocalCoefficients.wlf.weil.le (WeilDeligneTheory.ptP k inferInstance P hP)).2 (WeilDeligneTheory.mem_weilGroup_of_isFrob hg)).1
  have gk₁ : g ∈ Gal (k ⊔ Q₁) := mem_Gal_sup.2 ⟨hg.1, DQ gD⟩
  have qe : GaloisComparison.qq (k ⊔ Q₁) P = GaloisComparison.qq k P :=
    ((gSpl k (k ⊔ Q₁) (le_sup_left) W P hP 0 fun x hx => mem_Gal_sup.2 ⟨hx.2, DQ hx.1⟩).1).symm
  have fr₁ : IsFrob (k ⊔ Q₁) P g := ⟨gk₁, fun x => by
    have := hg.2 x
    rwa [show Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = GaloisComparison.qq k P from rfl, ← qe] at this⟩
  obtain ⟨⟨B₁, hB₁⟩, hG⟩ := H.gd k (CurveOverAlgClosure W) oW
  let B₂ : Finset ℕ := (B₁ ∪ {d}).filter Nat.Prime
  obtain ⟨S, hS⟩ := exists_places k B₂ (by simp [B₂])
  choose Nc f n c using fun v : S => kill (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k v.1) π)
  obtain ⟨N₀, a1, -, a3⟩ := WeilDeligneTheory.exists_big Nc f
  have fS : FiniteDimensional ℚ (N₀ ⊔ N ⊔ (k ⊔ Q₁) : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨N', b1, b2', b3'⟩ := exists_normal (N₀ ⊔ N ⊔ (k ⊔ Q₁))
  have b2 : (Gal N').Normal := ⟨fun a ha g => b3' g a ha⟩
  have b3 : Gal N' ≤ Gal N₀ := Gal_anti (le_sup_left.trans (le_sup_left.trans b2'))
  have b4 : Gal N' ≤ Gal N := Gal_anti (le_sup_right.trans (le_sup_left.trans b2'))
  have b5 : k ⊔ Q₁ ≤ N' := le_sup_right.trans b2'
  refine ⟨k ⊔ Q₁, IntermediateField.adjoin ℚ {δ}, N', d, δ, le_sup_left, tk₁, fr₁,
    ⟨d₁, δ₁, d1p.not_isSquare, le_sup_right (a := k) (b := Q₁) (IntermediateField.mem_adjoin_simple_self ℚ δ₁), e1'⟩,
    b1, b2, b4, b5, d7, e2', rfl, DE, fun F kF fF P' hP' hU a ha g' hg' hgN => ?_⟩
  have : NumberField F := { to_finiteDimensional := fF }
  have inS : pl k P' hP' ∈ S := by
    by_contra nS
    have off : Off B₂ P' := fun p hp pr m => nS ((hS _).2 ⟨p, hp, (nat_mem_under k P' p).2 m⟩)
    have o1 : Off B₁ P' := fun p hp pr => off p (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hp, pr⟩) pr
    have dn : (d : Zb) ∉ P' := off d (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), dp⟩) dp
    obtain ⟨a, ga⟩ := hB₁ P' hP' o1
    have gF : ∃ a', GoodAt F (CurveOverAlgClosure W) P' a' := ((hG P' a hP' ga).2.2.2 F kF fF).1
    exact (mem_exceptionalPlaceSet_iff.1 hU).2 ⟨gF, fun x hx => ur P' hP' dn hx.1⟩
  exact c ⟨_, inS⟩ a ha g' hg' (a3 ⟨_, inS⟩ (b3 hgN))
theorem stage1 (H : Hy) {F E₀ : Fld} [NumberField F] {V : WeierstrassCurve Qb} (oF : IsEllipticCurveOver F V) (tF : TR F)
    (nd : ¬ EllipticTateModule.IsDihedralCurve F V) {P : Ideal Zb} (hP : P.IsMaximal) {d : ℕ} {δ : Qb} (h7 : d % 8 = 7) (hδ : δ ^ 2 = -(d : Qb))
    (hE : E₀ = IntermediateField.adjoin ℚ {δ}) (C : ℕ) :
    ∃ (l : ℕ) (_ : Fact l.Prime), C < l ∧ 2 < l ∧ SplC l (F ⊔ E₀) ∧ (∀ P' ∈ ExceptionalPlaceSet F E₀ V, (l : Zb) ∉ P') ∧
      Odd (orderOf ((GaloisComparison.qq F P : ℕ) : ZMod (l ^ 2))) ∧ ∀ e (ρ : Rep 2 ℤ_[l]), Tate F V e ρ → Full F ρ := by
  have := hP
  have q1 : 1 < GaloisComparison.qq F P := WeilDeligneTheory.one_lt_residueCard₁₃ F P
  have d0 : 0 < d := by omega
  have im : ImaginaryQuadratic E₀ := ⟨d, δ, d0, hδ, hE⟩
  have fE := im.fd
  have ft : FiniteDimensional ℚ (tf F V 5) := ((H.tx F V oF).2.2.2.1 5 (by norm_num)).1
  have fM : FiniteDimensional ℚ (tf F V 5 ⊔ F ⊔ E₀ : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨N₃, n1, n2, n3⟩ := exists_normal (tf F V 5 ⊔ F ⊔ E₀)
  have gal3 : GalOver ⊥ N₃ := ⟨bot_le, fun g _ h hh => n3 g h hh⟩
  obtain ⟨N₄, σ, le34, f4, g4, σm, key⟩ := H.od (GaloisComparison.qq F P) N₃ q1 n1 gal3
  obtain ⟨l, fl, lb, splN, -, ⟨P₁, φ₁, mx, lp, frob, cos⟩, goodl, full⟩ := H.bg F N₃ N₄ V (C + 2 * GaloisComparison.qq F P + 2) σ tF oF nd
    (le_sup_left.trans (le_sup_left.trans n2)) gal3 le34 g4 f4 σm
  refine ⟨l, fl, by omega, by omega, SolubleExtensionBadPlaces.spl_mono (sup_le (le_sup_right.trans (le_sup_left.trans n2))
    (le_sup_right.trans n2)) splN, fun P' h m => ?_, ?_, full⟩
  · have hP' := (mem_exceptionalPlaceSet_iff.1 h).1
    obtain ⟨a, ga, -⟩ := goodl P' hP' m
    exact (mem_exceptionalPlaceSet_iff.1 h).2 ⟨⟨a, ga⟩, fun x hx => Gal_anti (le_sup_right.trans n2) (splN P' hP' m (Ine_le_Dec P' hx.1))⟩
  · exact key l P₁ φ₁ fl.out (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) mx lp frob cos
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
variable {l : ℕ} [Fact l.Prime]
theorem not_neg_one (l2 : 2 < l) {c₀ : Ol l} {ι : Ql l ≃+* ℂ} (h : ι (c₀ : Ql l) = -1) : ¬ ‖(c₀ : Ql l) - 1‖ < 1 := by
  have e : (c₀ : Ql l) = -1 := ι.injective (by rw [h, map_neg, map_one])
  rw [e]
  have e2 : (-1 - 1 : Ql l) = algebraMap ℚ_[l] (Ql l) (((-2 : ℤ) : ℤ_[l]) : ℚ_[l]) := by
    rw [PadicInt.coe_intCast, map_intCast]; norm_num
  rw [e2, norm_algebraMap', PadicInt.padic_norm_e_of_padicInt]
  intro c
  have := (PadicInt.norm_int_lt_one_iff_dvd (-2 : ℤ)).1 c
  have h2 : (l : ℤ) ∣ 2 := by simpa using this
  have := Int.le_of_dvd (by norm_num) h2
  omega
theorem inertia_inf_gal_le_of_under_eq {K F N' : Fld} (FK : F ≤ K) (nN : (Gal N').Normal) {P Q : Ideal Zb} [P.IsPrime] [Q.IsPrime]
    (hQ : Q.under (𝓞 F) = P.under (𝓞 F)) [NumberField F] (iF : Ine P ⊓ Gal F ≤ Gal N') : Ine Q ⊓ Gal K ≤ Gal N' := by
  rintro x ⟨xi, xK⟩
  obtain ⟨u, hu, rfl⟩ := trans_primes F P Q hQ.symm
  have a := mem_Ine_smul.1 xi
  have b : u⁻¹ * x * u ∈ Gal F := mul_mem (mul_mem (inv_mem hu) (Gal_anti FK xK)) hu
  have c := nN.conj_mem _ (iF ⟨a, b⟩) u
  simpa [mul_assoc] using c
theorem exists_galois_auxiliary_fields (H : Hy) {F E₀ N' : Fld} {V : WeierstrassCurve Qb} (oF : IsEllipticCurveOver F V) (im : ImaginaryQuadratic E₀) (fN : FiniteDimensional ℚ N')
    (nN : (Gal N').Normal) (l : ℕ) [Fact l.Prime] : ∃ Y X : Fld, FiniteDimensional ℚ Y ∧ GalOver F Y ∧ FiniteDimensional ℚ X ∧
      GalOver F X ∧ Gal Y ≤ Gal (tf F V l) ∧ Gal X ≤ Gal Y ∧ Gal X ≤ Gal N' ∧ Gal Y ≤ Gal (cyc (l ^ 2)) ∧ Gal Y ≤ Gal E₀ ∧
      ∀ g, g ∈ Gal (tf F V l) → g ∈ Gal (cyc (l ^ 2)) → g ∈ Gal E₀ → g ∈ Gal Y := by
  have t₁ := (H.tx F V oF).2.2.2.1 l (NeZero.ne _)
  have lp : 0 < l ^ 2 := pow_pos (Fact.out : l.Prime).pos 2
  have fE := im.fd
  have fc := fd_cyc lp
  have ft := t₁.1
  have fs : FiniteDimensional ℚ (tf F V l ⊔ cyc (l ^ 2) : Fld) := IntermediateField.finiteDimensional_sup _ _
  have fY : FiniteDimensional ℚ (tf F V l ⊔ cyc (l ^ 2) ⊔ E₀ : Fld) := IntermediateField.finiteDimensional_sup _ _
  have gY : GalOver F (tf F V l ⊔ cyc (l ^ 2) ⊔ E₀) := SolubleExtensionBadPlaces.galOver_sup_of_normal (SolubleExtensionBadPlaces.galOver_sup_of_normal t₁.2.1
    fun g => (PolarisedDeformation.mm1.galOver_cyc _).2 g (Gal_bot g)) fun g h hh => by simpa using im.conj g⁻¹ hh
  refine ⟨_, (tf F V l ⊔ cyc (l ^ 2) ⊔ E₀) ⊔ N', fY, gY, IntermediateField.finiteDimensional_sup _ _,
    SolubleExtensionBadPlaces.galOver_sup_of_normal gY fun g h hh => nN.conj_mem _ hh g, Gal_anti (le_sup_left.trans le_sup_left), Gal_anti le_sup_left,
    Gal_anti le_sup_right, Gal_anti (le_sup_right.trans le_sup_left), Gal_anti le_sup_right, fun g a b c =>
    mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨a, b⟩, c⟩⟩
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg)
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
variable {l : ℕ} [Fact l.Prime]
theorem st_K (H : Hy) {C₀ : ℕ}
    (hC₀ : ∀ (l : ℕ) [Fact l.Prime] (K E₀ : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (U : Set (Ideal Zb))
      (π : Cusp K (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleBasePair K E₀ → Lrg C₀ l (K ⊔ E₀) → IsAuxiliaryLevelSet l K E₀ U → Lev U π → IsRep (Gal K) R →
      Big (K ⊔ E₀) (red R) → (∀ P ∈ U, ∀ g ∈ loc K P, red R g = 1) →
      (∃ B : Finset ℕ, ∀ P hP, Off B P → P ∉ U → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)) →
      (∃ P hP, P ∉ U ∧ (l : Zb) ∉ P ∧ ¬ loc K P ≤ Gal E₀ ∧ Sph π P ∧ (hp2 π P hP).coeff 1 ≠ 0) →
      ∀ P ∈ U, ∀ hP : P.IsMaximal, (Sph π P → Unram K P R) ∧ ∀ (c : ℂ) ϖ y, TameTaylorWilesSystems.Unif ϖ → y ≠ 0 →
        y ∈ TameTaylorWilesSystems.Iso (π.loc (PolarisedDeformation.pt K P hP).v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (PolarisedDeformation.pt K P hP).v 2) 1 →
        TameTaylorWilesSystems.hkR (π.loc (PolarisedDeformation.pt K P hP).v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (PolarisedDeformation.pt K P hP).v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ (PolarisedDeformation.pt K P hP).v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y = c • y →
        ∃ c₀ : Ol l, ι (c₀ : Ql l) = c ∧ ‖(c₀ : Ql l) - 1‖ < 1)
    {K E₀ : Fld} [NumberField K] {U : Set (Ideal Zb)} (Wk : WeierstrassCurve K) [Wk.IsElliptic] (πK : Cusp K (Fin 2))
    (hK : QuaternionJacquetLanglands.IsWeightTwo πK) (hMK : ∀ v, Good Wk v → (πK.loc v).Sph ∧ RamanujanSelberg.satR πK v = sE Wk v) {V : WeierstrassCurve Qb}
    (hV : Wk.map (algebraMap K Qb) = V) {e} {ρ : Rep 2 ℤ_[l]}
    (oK : IsEllipticCurveOver K V) (tK : Tate K V e ρ) (bs : IsAdmissibleBasePair K E₀) (hl : C₀ < l)
    (splK : SplC l (K ⊔ E₀)) (lv : IsAuxiliaryLevelSet l K E₀ U) (gd : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph πK P)
    (iw : ∀ P ∈ U, HasIwahoriFixedVector πK P) (big : Big (K ⊔ E₀) (red (du ρ))) (trv : ∀ P ∈ U, ∀ g ∈ loc K P, md ρ g = 1)
    (nd : ¬ EllipticTateModule.IsDihedralCurve K V) (r2 : K.relfinrank (K ⊔ E₀) = 2) (B₃ : Finset ℕ) (hB₃ : ∀ P ∈ U, ¬ Off B₃ P) :
    ∀ P ∈ U, ∀ hP : P.IsMaximal, (Sph πK P → Unram K P (du ρ)) ∧ ∀ (c : ℂ) ϖ y, TameTaylorWilesSystems.Unif ϖ → y ≠ 0 →
      y ∈ TameTaylorWilesSystems.Iso (πK.loc (pl K P hP)).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (pl K P hP) 2) 1 →
      TameTaylorWilesSystems.hkR (πK.loc (pl K P hP)).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (pl K P hP) 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ (pl K P hP) 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y = c • y →
      2 < l → c ≠ -1 := by
  subst hV
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have hE : IsEllipticCurveGaloisRep Wk (du ρ) := DihedralAuxiliaryChoice.er H.tx H.br H.tg H.du Wk oK tK
  have rep : IsRep (Gal K) (du ρ) := (((H.tx K _ oK).2.2.2.2 l).2 e ρ tK).2.1
  obtain ⟨P₀, hP₀, off, nl, s, co⟩ := inert hMK H.br H.gd oK nd r2 (insert l B₃)
  obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert (Fact.out) off
  have key := hC₀ l K E₀ ι U πK (du ρ) bs ⟨hl, splK⟩ lv ⟨⟨hK, cc_of Wk πK hMK⟩, gd, iw⟩ rep big
    (fun P h g hg => ((H.du l (Gal K) ρ).1 g).2.1.1 (trv P h g hg)) (exists_frobenius_hecke_compatible hMK hE ι)
    ⟨P₀, hP₀, fun h => hB₃ P₀ h o2, o1, nl, s, co⟩
  intro P hU hP
  refine ⟨(key P hU hP).1, fun c ϖ y a b d f l2 z => ?_⟩
  obtain ⟨c₀, e1, e2⟩ := (key P hU hP).2 c ϖ y a b d f
  exact not_neg_one l2 (e1.trans z) e2
theorem auxOut_of_ramified (H : Hy) {k : Fld} [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
    (π : Cusp k (Fin 2)) (hw : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) {P : Ideal Zb}
    (hP : P.IsMaximal) (hs : Spl k (CurveOverAlgClosure W) P) (hr : Ram k (CurveOverAlgClosure W) P) {g : G} {N : Fld} (hg : IsFrob k P g)
    (fN : FiniteDimensional ℚ N) (nN : (Gal N).Normal) : AuxOut k π P hP g N := by
  obtain ⟨C₀, hC₀⟩ := H.st
  obtain ⟨C₁, hC₁⟩ := H.bf
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have oW : IsEllipticCurveOver k (CurveOverAlgClosure W) := (good_iff_goodAt_place H.br W hΔ hP (pl k P hP) rfl).1
  obtain ⟨k₁, E₀, N', d, δ, kk₁, tk₁, fr₁, real, f', n', NN, k₁N, h7, hδ, hE, DE, kill'⟩ := stage0 H W π hP hg fN
  have := tk₁.1
  have := CharactersWithLocalConditions.nf k₁
  have : IsTotallyReal k₁ := tk₁.2
  obtain ⟨F, k₁F, fF, tF, frF, -, iF⟩ := H.fa k₁ P g N' 1 hP fr₁.1 (fun x => by rw [pow_one]; exact fr₁.2 x) f'
    ⟨k₁N, fun a _ h hh => n'.conj_mem _ hh a⟩ one_pos
  have : NumberField F := { to_finiteDimensional := fF }
  have tF' : TR F := ⟨fF, tF⟩
  have kF : k ≤ F := kk₁.trans k₁F
  have oF : IsEllipticCurveOver F (CurveOverAlgClosure W) := definedOver_of_le₂ oW kF fF
  have nd := not_dih_of_inertia_nontrivial H.ch H.tx H.tg H.ine oW hP hs hr kF fF
  have d0 : 0 < d := by omega
  have im : ImaginaryQuadratic E₀ := ⟨d, δ, d0, hδ, hE⟩
  have real' : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ F ∧ x ^ 2 = m := by
    obtain ⟨m, x, a, b, c⟩ := real
    exact ⟨m, x, a, k₁F b, c⟩
  obtain ⟨l, fl, lC, l2, splF, hlU, odd, full⟩ := stage1 H oF tF' nd hP h7 hδ hE (C₀ + C₁)
  have PU : P ∈ ExceptionalPlaceSet F E₀ (CurveOverAlgClosure W) := by
    refine mem_exceptionalPlaceSet_iff.2 ⟨hP, fun c => ?_⟩
    obtain ⟨a, ga⟩ := c.1
    obtain ⟨l', hl', lp'⟩ := Nat.exists_infinite_primes (GaloisComparison.qq F P + 1)
    have : Fact l'.Prime := ⟨lp'⟩
    have lP' : (l' : Zb) ∉ P := not_mem_of (K := F) hP (by omega) lp'
    obtain ⟨e', ρ', t'⟩ := ((H.tx k _ oW).2.2.2.2 l').1
    obtain ⟨i, hi, ne⟩ := hr l' e' ρ' lP' t' F kF fF
    exact ne ((H.tg l' F _ e' ρ' P a oF (tate_up t' kF) hP ga lP').1 i hi)
  have lP := hlU P PU
  obtain ⟨Yf, Xf, fY, gY, fX, gX, Yt, XY, XN, YC, YE, MapsIntoDomain⟩ := exists_galois_auxiliary_fields H oF im f' n' l
  obtain ⟨e, ρ, t⟩ := ((H.tx k _ oW).2.2.2.2 l).1
  have tFt := tate_up t kF
  obtain ⟨Y, hY⟩ := hs l e ρ lP t
  have gD : g ∈ Dec P := ((LocalCoefficients.wlf.weil.le (WeilDeligneTheory.ptP k inferInstance P hP)).2 (WeilDeligneTheory.mem_weilGroup_of_isFrob hg)).1
  have c2 := frob_cyc hP lP frF (pow_orderOf_eq_one _)
  set f₀ := orderOf ((GaloisComparison.qq F P : ℕ) : ZMod (l ^ 2)) with hf₀
  have hloc : g ^ f₀ ∈ loc k P := pow_mem (show g ∈ loc k P from ⟨gD, hg.1⟩) f₀
  have hc : g ^ f₀ ∈ Gal (cyc l) := mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 c2 z (by rw [sq, pow_mul, hz, one_pow])
  obtain ⟨t1, t2, t3⟩ := hY _ hloc
  have m1 := pow_mem_gal_torsionField H.tx oF tFt Y (pow_mem frF.1 f₀) t1 t2 t3 hc
  have gY' : g ^ (f₀ * l) ∈ Gal Yf := by
    rw [pow_mul]
    exact MapsIntoDomain _ m1 (pow_mem c2 l) (pow_mem (pow_mem (DE gD) f₀) l)
  obtain ⟨K, FK, fK, tK, bsK, splK, lv, locX, locY⟩ := field_K H.a21 H.gd tF' oF h7 hδ hE real' fX gX fY gY
    (XY.trans YE) YE (XY.trans YC) YC splF hlU (pl F P hP)
  have : NumberField K := { to_finiteDimensional := fK }
  have : IsTotallyReal K := tK.2
  have kK : k ≤ K := kF.trans FK
  have lK : loc K P = loc Yf P := locY P hP PU rfl
  have oddm : Odd (f₀ * l) := odd.mul (fl.out.odd_of_ne_two (by omega))
  obtain ⟨f, φ, fo, frφ, mII⟩ := odd_out FK fF fK hP frF oddm (by
    rw [lK]; exact ⟨pow_mem gD _, gY'⟩)
  obtain ⟨πK, hK, hMK, res⟩ := bc H.mf H.C H.sm H.br H.tx H.tg H.pu H.ru kK W π hw hM
  have hWk : (W.map (AutomorphicRepresentationsGL.incl kK)).map (algebraMap K Qb) = CurveOverAlgClosure W := map_incl kK W
  have oK : IsEllipticCurveOver K (CurveOverAlgClosure W) := definedOver_of_le₂ oW kK fK
  have tK' : Tate K (CurveOverAlgClosure W) e ρ := tate_up t kK
  have fL : FiniteDimensional ℚ (K ⊔ E₀ : Fld) := by
    have := im.fd
    exact IntermediateField.finiteDimensional_sup _ _
  have big := (hC₁ l F (K ⊔ E₀) (CurveOverAlgClosure W) e ρ (by omega) oF tFt (full e ρ tFt) (FK.trans le_sup_left) fL splK).2.1
  have r2 := relfinrank_sup_imaginaryQuadratic_eq_two (E₀ := E₀) tK d0 hδ hE
  obtain ⟨B₃, hB₃⟩ : ∃ B : Finset ℕ, ∀ P ∈ ExceptionalPlaceSet F E₀ (CurveOverAlgClosure W), ¬ Off B P := SolubleExtensionBadPlaces.exists_finset_badOrRamifiedPlaces H.gd oF oF d0 hδ hE
  have ndK := not_dih_of_inertia_nontrivial H.ch H.tx H.tg H.ine oW hP hs hr kK fK
  have gd : ∀ P' : Ideal Zb, P'.IsMaximal → P' ∉ ExceptionalPlaceSet F E₀ (CurveOverAlgClosure W) → PolarisedDeformation.Sph πK P' := fun P' hP' hn => by
    have hg' : (∃ a, GoodAt F (CurveOverAlgClosure W) P' a) ∧ Ine P' ⊓ Gal F ≤ Gal E₀ := by
      by_contra c
      exact hn (mem_exceptionalPlaceSet_iff.2 ⟨hP', c⟩)
    obtain ⟨a, ga⟩ := hg'.1
    obtain ⟨a', ga'⟩ := (((H.gd F _ oF).2 P' a hP' ga).2.2.2 K FK fK).1
    have good : Good (W.map (AutomorphicRepresentationsGL.incl kK)) (pl K P' hP') :=
      (good_iff_goodAt_place H.br (W.map (AutomorphicRepresentationsGL.incl kK)) (WeierstrassCurve.isUnit_Δ _).ne_zero hP' (pl K P' hP') rfl).2.2.2 a' (hWk.symm ▸ ga')
    exact ⟨hP', (hMK _ good).1⟩
  have locU : ∀ P' ∈ ExceptionalPlaceSet F E₀ (CurveOverAlgClosure W), Ine P' ⊓ Gal K ≤ Gal N' ∧ loc K P' ≤ Gal (tf F (CurveOverAlgClosure W) l) := fun P' h => by
    have hP' := (mem_exceptionalPlaceSet_iff.1 h).1
    have := hP'
    by_cases c : pl F P' hP' = pl F P hP
    · refine ⟨inertia_inf_gal_le_of_under_eq FK n' (congrArg HeightOneSpectrum.asIdeal c) iF, ?_⟩
      rw [locY P' hP' h c]
      exact inf_le_right.trans Yt
    · rw [locX P' hP' h c]
      refine ⟨fun x hx => ?_, inf_le_right.trans (XY.trans Yt)⟩
      have : x ∈ loc K P' := ⟨Ine_le_Dec P' hx.1, hx.2⟩
      rw [locX P' hP' h c] at this
      exact XN this.2
  have iw : ∀ P' ∈ ExceptionalPlaceSet F E₀ (CurveOverAlgClosure W), PolarisedDeformation.HasIwahoriFixedVector πK P' := fun P' h => by
    have hP' := (mem_exceptionalPlaceSet_iff.1 h).1
    have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ kK (pl k P' hP') (pl K P' hP') := (AutomorphicRepresentationsGL.CM.over_iff kK _ _ rfl).2 rfl
    have ov := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
    have := hP'
    have := (WeilDeligneTheory.ptV K (pl K P' hP')).max
    obtain ⟨u, hu, eu⟩ := trans_primes K P' (WeilDeligneTheory.ptV K (pl K P' hP')).P (WeilDeligneTheory.ptV K (pl K P' hP')).ov.symm
    have hy : (WeilDeligneTheory.ptV K (pl K P' hP')).P ∈ ExceptionalPlaceSet F E₀ (CurveOverAlgClosure W) := eu ▸ lv.inv P' h u hu
    exact ⟨hP', fixes_iwahori_of_inertia_trivial H.S ov π πK (res _ _ o) n' (kill' F kF fF P' hP' h) (locU _ hy).1⟩
  have trv : ∀ P' ∈ ExceptionalPlaceSet F E₀ (CurveOverAlgClosure W), ∀ x ∈ loc K P', md ρ x = 1 := fun P' h x hx =>
    SolubleExtensionBadPlaces.md_eq_one_of_mem_gal_torsionField H.tx oF tFt ((locU P' h).2 hx)
  have st := st_K H hC₀ (W.map (AutomorphicRepresentationsGL.incl kK)) πK hK hMK hWk oK tK' bsK (by omega) splK lv gd iw big trv ndK r2 B₃ hB₃ P PU hP
  refine ⟨K, inferInstance, kK, πK, f, φ, cc_of _ πK hMK, res, fo, frφ, ⟨mII.1, Gal_anti kF mII.2⟩, NN (iF mII),
    fun x hx => NN (iF ⟨hx.1, Gal_anti FK hx.2⟩), fun s => ?_, fun c ϖ y a b d' f' => st.2 c ϖ y a b d' f' l2⟩
  obtain ⟨i, hi, ne⟩ := hr l e ρ lP t K kK fK
  exact ne (((H.du l (Gal K) ρ).1 i).2.2.2 (st.1 ⟨hP, s⟩ i hi))
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
theorem exists_T (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) {k : Fld} [NumberField k] (tk : TR k) {P : Ideal Zb} (hP : P.IsMaximal) {δ : G → ℤˣ}
    (hδ : ∀ g ∈ loc k P, ∀ h ∈ loc k P, δ (g * h) = δ g * δ h) {N₀ : Fld} (f₀ : FiniteDimensional ℚ N₀)
    (k₀ : ∀ g ∈ loc k P ⊓ Gal N₀, δ g = 1) :
    ∃ (T : Fld) (y : Qb), k ≤ T ∧ TR T ∧ loc T P = loc k P ∧ y ≠ 0 ∧ y ^ 2 ∈ T ∧
      (∀ g ∈ loc k P, g y = ((δ g : ℤ) : Qb) * y) ∧ ∀ g ∈ Gal T, g y = y ∨ g y = -y := by
  have one : δ 1 = 1 := by
    have := hδ 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have inv : ∀ g ∈ loc k P, δ g⁻¹ = δ g := fun g hg => by
    have := hδ g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel, one] at this
    rw [eq_inv_of_mul_eq_one_right this.symm, Int.units_inv_eq_self]
  by_cases all : ∀ g ∈ loc k P, δ g = 1
  · refine ⟨k, 1, le_rfl, tk, rfl, one_ne_zero, by simp, fun g hg => by simp [all g hg], fun g _ => by simp⟩
  push Not at all
  obtain ⟨s₀, hs₀, ns⟩ := all
  have sm : δ s₀ = -1 := (Int.units_eq_one_or _).resolve_left ns
  let Hs : Subgroup G :=
    { carrier := {g | g ∈ loc k P ∧ δ g = 1}
      one_mem' := ⟨one_mem _, one⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hδ a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv a ha.1, ha.2]⟩ }
  have fS : FiniteDimensional ℚ (k ⊔ N₀ : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨N, n1, n2, n3⟩ := exists_normal (k ⊔ N₀)
  have nN : (Gal N).Normal := ⟨fun a ha g => n3 g a ha⟩
  have Nk : Gal N ≤ Gal k := Gal_anti (le_sup_left.trans n2)
  have NH : ∀ g ∈ Gal N, g ∈ loc k P → g ∈ Hs := fun g hg hl => ⟨hl, k₀ g ⟨hl, Gal_anti (le_sup_right.trans n2) hg⟩⟩
  have J1 : Hs ⊔ Gal N ≤ Gal k := sup_le (fun g hg => hg.1.2) Nk
  obtain ⟨M₁, nM, kM, eM⟩ := ClassFieldsTheory.G.exists_sub n1 (Hs ⊔ Gal N) J1 le_sup_right
  have lM : loc M₁ P = Hs := by
    ext x
    constructor
    · rintro ⟨xD, xM⟩
      rw [eM] at xM
      have xs : x ∈ ((Hs ⊔ Gal N : Subgroup G) : Set G) := xM
      rw [Subgroup.mul_normal] at xs
      obtain ⟨h, hh, n, hn, rfl⟩ := Set.mem_mul.1 xs
      have hl : n ∈ loc k P := ⟨by simpa using (Dec P).mul_mem ((Dec P).inv_mem hh.1.1) xD, Nk hn⟩
      exact mul_mem hh (NH n hn hl)
    · intro hx
      exact ⟨hx.1.1, by rw [eM]; exact (le_sup_left : Hs ≤ Hs ⊔ Gal N) hx⟩
  have nM1 : ∀ g ∈ loc k P, ∀ h ∈ loc M₁ P, g * h * g⁻¹ ∈ loc M₁ P := fun g hg h hh => by
    rw [lM] at hh ⊢
    refine ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), ?_⟩
    rw [hδ _ (mul_mem hg hh.1) _ (inv_mem hg), hδ _ hg _ hh.1, hh.2, inv g hg, mul_one]
    rcases Int.units_eq_one_or (δ g) with h | h <;> rw [h] <;> rfl
  obtain ⟨E, sE, -, lE, rE⟩ := h21 k k inferInstance ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
    {pl k P hP} Finset.univ (fun _ => P) (fun _ => M₁) (fun _ => True) (fun v hv => by
      rw [Finset.mem_singleton.1 hv]
      exact ⟨hP, rfl, kM, nM.to_finiteDimensional, nM1⟩)
  have lEM : loc E P = Hs := (lE _ (Finset.mem_singleton_self _)).trans lM
  have fE : FiniteDimensional ℚ E := sE.2.1
  have gE : GalOver k E := WeilDeligneTheory.SolStep.galOver sE
  have cE : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal E := fun c ⟨j, hc⟩ =>
    (rE (InfinitePlace.mk (j.comp (algebraMap k Qb))) (Finset.mem_univ _) (tk.2.isReal _) c ⟨j, rfl, hc⟩).2 trivial
  let Ht : Subgroup G :=
    { carrier := {x | ∃ d ∈ loc k P, x * d ∈ Gal E}
      one_mem' := ⟨1, one_mem _, by simp⟩
      mul_mem' := fun {a b} ⟨d, hd, ha⟩ ⟨d', hd', hb⟩ => ⟨d' * d, mul_mem hd' hd, by
        have := mul_mem ha (gE.2 d⁻¹ (inv_mem hd.2) _ hb)
        simpa [mul_assoc] using this⟩
      inv_mem' := fun {a} ⟨d, hd, ha⟩ => ⟨d⁻¹, inv_mem hd, by
        have := gE.2 d hd.2 _ (inv_mem ha)
        simpa [mul_assoc] using this⟩ }
  have Hk : Ht ≤ Gal k := fun x ⟨d, hd, hx⟩ => by
    simpa using mul_mem (Gal_anti sE.1 hx) (inv_mem hd.2)
  have EH : Gal E ≤ Ht := fun x hx => ⟨1, one_mem _, by simpa using hx⟩
  obtain ⟨T, nT, kT, eT⟩ := ClassFieldsTheory.G.exists_sub fE Ht Hk EH
  have TE : T ≤ E := ClassFieldsTheory.R.le_of_Gal (by rw [eT]; exact EH)
  have DT : loc k P ≤ Gal T := fun d hd => by
    rw [eT]; exact ⟨d⁻¹, inv_mem hd, by simp⟩
  have lT : loc T P = loc k P := le_antisymm (fun x hx => ⟨hx.1, Gal_anti kT hx.2⟩) fun x hx => ⟨hx.1, DT hx⟩
  have tT : TR T := tr_of_conj nT.to_finiteDimensional fun c hc => Gal_anti TE (cE c hc)
  have s0E : s₀ ∉ Gal E := fun m => by
    have : s₀ ∈ loc E P := ⟨hs₀.1, m⟩
    rw [lEM] at this
    exact ns this.2
  obtain ⟨e₀, he₀, ne₀⟩ : ∃ e₀ ∈ E, s₀ e₀ ≠ e₀ := by
    by_contra c
    push Not at c
    exact s0E (mem_Gal.2 fun x hx => c x hx)
  have sE₀ : s₀ e₀ ∈ E := mem_of_fixed fun h hh => by
    have c := gE.2 s₀⁻¹ (inv_mem hs₀.2) _ hh
    have e1 : (s₀⁻¹ * h * s₀⁻¹⁻¹) e₀ = e₀ := mem_Gal.1 c _ he₀
    have e2 := congrArg s₀ e1
    simpa [AlgEquiv.mul_apply] using e2
  set y : Qb := e₀ - s₀ e₀ with hy
  have y0 : y ≠ 0 := sub_ne_zero.2 (Ne.symm ne₀)
  have yE : y ∈ E := E.sub_mem he₀ sE₀
  have s2 : s₀ * s₀ ∈ Gal E := by
    have m : s₀ * s₀ ∈ loc E P := by
      rw [lEM]; exact ⟨mul_mem hs₀ hs₀, by rw [hδ _ hs₀ _ hs₀, sm]; rfl⟩
    exact m.2
  have sy : s₀ y = -y := by
    have e1 : s₀ (s₀ e₀) = e₀ := mem_Gal.1 s2 _ he₀
    rw [hy, map_sub, e1]; ring
  have hD : ∀ g ∈ loc k P, g y = ((δ g : ℤ) : Qb) * y := fun g hg => by
    rcases Int.units_eq_one_or (δ g) with h | h
    · have m : g ∈ loc E P := by rw [lEM]; exact ⟨hg, h⟩
      rw [mem_Gal.1 m.2 _ yE, h]; simp
    · have m : g * s₀⁻¹ ∈ loc E P := by
        rw [lEM]; exact ⟨mul_mem hg (inv_mem hs₀), by rw [hδ _ hg _ (inv_mem hs₀), inv _ hs₀, h, sm]; rfl⟩
      have e1 : g y = (g * s₀⁻¹) (s₀ y) := by simp [AlgEquiv.mul_apply]
      rw [e1, sy, map_neg, mem_Gal.1 m.2 _ yE, h]; simp
  have hT : ∀ g ∈ Gal T, g y = y ∨ g y = -y := fun g hg => by
    rw [eT] at hg
    obtain ⟨d, hd, hgd⟩ := hg
    have e1 : g y = (g * d) (d⁻¹ y) := by simp [AlgEquiv.mul_apply]
    have e2 := hD d⁻¹ (inv_mem hd)
    rcases Int.units_eq_one_or (δ d⁻¹) with h | h
    · left
      rw [h] at e2
      rw [e1, e2]; simpa using mem_Gal.1 hgd _ yE
    · right
      rw [h] at e2
      rw [e1, e2]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, map_neg, mem_Gal.1 hgd _ yE]
  refine ⟨T, y, kT, tT, lT, y0, mem_of_fixed fun g hg => ?_, hD, hT⟩
  rw [map_pow]
  rcases hT g hg with h | h <;> rw [h]
  ring
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial WeierstrassCurve
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
variable {l : ℕ} [Fact l.Prime] {A A' : Type} [AddCommGroup A] [AddCommGroup A']
theorem bas_map (E : A ≃+ A') {e : ℕ → Fin 2 → A} (h : Bas l e) : Bas l fun n i => E (e n i) where
  zero i := by rw [h.zero, map_zero]
  succ n i := by rw [← map_nsmul, h.succ]
  span n P hP := by
    obtain ⟨c, hc⟩ := h.span n (E.symm P) (by rw [← map_nsmul, hP, map_zero])
    refine ⟨c, ?_⟩
    have := congrArg E hc
    simpa [map_sum, map_zsmul] using this
  free n c hc := h.free n c (by
    apply E.injective
    simpa [map_sum, map_zsmul] using hc)
theorem bas_kill {e : ℕ → Fin 2 → A} (h : Bas l e) (n : ℕ) (i : Fin 2) : l ^ n • e n i = 0 := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih => rw [pow_succ, mul_smul, h.succ, ih]
theorem val_neg (n : ℕ) (a : ZMod (l ^ n)) {x : A} (hx : l ^ n • x = 0) : (-a).val • x = -(a.val • x) := by
  have lp : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have c : (((-a).val + a.val : ℕ) : ZMod (l ^ n)) = 0 := by simp
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 c
  have : ((-a).val + a.val) • x = 0 := by rw [hm, mul_comm, mul_smul, hx, smul_zero]
  rw [add_smul] at this
  exact eq_neg_of_add_eq_zero_left this
theorem tateMatrix_of_semiconj (E : A' ≃+ A) {e : ℕ → Fin 2 → A} {f : A → A} {f' : A' → A'} {M : Matrix (Fin 2) (Fin 2) ℤ_[l]}
    (hm : Mx l e f M) (s : ∀ Q, f (E Q) = E (f' Q)) (n : ℕ) (j : Fin 2) :
    f' (E.symm (e n j)) = ∑ i, (PadicInt.toZModPow n (M i j)).val • E.symm (e n i) := by
  apply E.injective
  rw [← s, E.apply_symm_apply, hm n j, map_sum]
  simp [map_nsmul]
theorem tateMatrix_neg_of_antiSemiconj (E : A' ≃+ A) {e : ℕ → Fin 2 → A} (h : Bas l e) {f : A → A} {f' : A' → A'}
    {M : Matrix (Fin 2) (Fin 2) ℤ_[l]} (hm : Mx l e f M) (s : ∀ Q, f (E Q) = -E (f' Q)) (n : ℕ) (j : Fin 2) :
    f' (E.symm (e n j)) = ∑ i, (PadicInt.toZModPow n ((-M) i j)).val • E.symm (e n i) := by
  apply E.injective
  have e1 : E (f' (E.symm (e n j))) = -f (E (E.symm (e n j))) := by rw [s]; simp
  rw [e1, E.apply_symm_apply, hm n j, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.neg_apply, map_neg, map_nsmul, E.apply_symm_apply, val_neg n _ (bas_kill h n i)]
def twr (y : Qb) (ρ : Rep 2 ℤ_[l]) : Rep 2 ℤ_[l] := fun g => if g y = y then ρ g else -ρ g
def shortW (a b : Qb) : WeierstrassCurve Qb := ⟨0, 0, 0, a, b⟩
def twC (y : Qb) (y0 : y ≠ 0) : VariableChange Qb := ⟨Units.mk0 y⁻¹ (inv_ne_zero y0), 0, 0, 0⟩
theorem tw_eq (a b y : Qb) (y0 : y ≠ 0) : twC y y0 • shortW a b = shortW (a * y ^ 4) (b * y ^ 6) := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [twC, shortW, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring
theorem some_eq {W : WeierstrassCurve Qb} {x x' y y' : Qb} {h : W.toAffine.Nonsingular x y} {h' : W.toAffine.Nonsingular x' y'}
    (e : x = x') (e' : y = y') : (Affine.Point.some x y h : Pt W) = .some x' y' h' := by
  subst e e'; rfl
theorem act_tw (hPM : T.PointMapAdditive) {K : Fld} (a b y : Qb) (y0 : y ≠ 0) (oS : IsEllipticCurveOver K (shortW a b))
    (oT : IsEllipticCurveOver K (shortW (a * y ^ 4) (b * y ^ 6))) :
    ∃ e₁ : Pt (shortW (a * y ^ 4) (b * y ^ 6)) ≃+ Pt (shortW a b), ∀ g ∈ Gal K, ∀ Q,
      (g y = y → act (shortW a b) g (e₁ Q) = e₁ (act _ g Q)) ∧ (g y = -y → act (shortW a b) g (e₁ Q) = -e₁ (act _ g Q)) := by
  obtain ⟨e, he, -⟩ := (hPM Qb Qb (shortW a b)).2 (twC y y0) _ (tw_eq a b y y0).symm
  refine ⟨e, fun g hg Q => ?_⟩
  cases Q with
  | zero =>
    have z1 : act (shortW (a * y ^ 4) (b * y ^ 6)) g .zero = 0 := rfl
    have z2 : (Affine.Point.zero : Pt (shortW (a * y ^ 4) (b * y ^ 6))) = 0 := rfl
    have z3 : act (shortW a b) g 0 = 0 := rfl
    rw [z1, z2, map_zero, z3]
    simp
  | some x z h =>
    obtain ⟨h1, e1⟩ := he x z h
    obtain ⟨h2, e2⟩ := CMCurveGaloisSide.act_some₂ oT hg x z h
    obtain ⟨h3, e3⟩ := he (g x) (g z) h2
    obtain ⟨h4, e4⟩ := CMCurveGaloisSide.act_some₂ oS hg _ _ h1
    rw [e1, e2, e3, e4]
    simp only [twC, Units.val_mk0, map_add, map_mul, map_pow, map_inv₀, map_zero, mul_zero, add_zero, zero_mul]
    refine ⟨fun c => some_eq (by rw [c]) (by rw [c]), fun c => ?_⟩
    rw [Affine.Point.neg_some]
    refine some_eq (by rw [c, inv_neg]; ring) ?_
    simp only [c, inv_neg, Affine.negY, shortW]
    ring
theorem tate_tw (hPM : T.PointMapAdditive) {K : Fld} {V : WeierstrassCurve Qb} {C₀ : VariableChange Qb} {a b y : Qb} (y0 : y ≠ 0)
    (oV : IsEllipticCurveOver K V) (oS : IsEllipticCurveOver K (shortW a b)) (oT : IsEllipticCurveOver K (shortW (a * y ^ 4) (b * y ^ 6))) (hC : C₀ • V = shortW a b)
    (fix : ∀ g ∈ Gal K, C₀.map (g : Qb →+* Qb) = C₀) (hT : ∀ g ∈ Gal K, g y = y ∨ g y = -y) {e} {ρ : Rep 2 ℤ_[l]}
    (t : Tate K V e ρ) : ∃ e', Tate K (shortW (a * y ^ 4) (b * y ^ 6)) e' (twr y ρ) := by
  obtain ⟨e₀, -, h₀⟩ := (hPM Qb Qb V).2 C₀ _ hC.symm
  obtain ⟨e₁, h₁⟩ := act_tw hPM a b y y0 oS oT
  let E := e₁.trans e₀
  have c₀ : ∀ g ∈ Gal K, ∀ Q, e₀ (act (shortW a b) g Q) = act V g (e₀ Q) := fun g hg Q =>
    h₀ (g : Qb →+* Qb) (CMCurveGaloisSide.map_W oV hg) (fix g hg) Q
  refine ⟨fun n i => E.symm (e n i), bas_map E.symm t.1, fun g hg => ?_⟩
  by_cases c : g y = y
  · have : twr y ρ g = ρ g := if_pos c
    rw [this]
    exact tateMatrix_of_semiconj E (t.2 g hg) fun Q => by
      show act V g (e₀ (e₁ Q)) = e₀ (e₁ _)
      rw [← c₀ g hg, (h₁ g hg Q).1 c]
  · have : twr y ρ g = -ρ g := if_neg c
    have c' : g y = -y := (hT g hg).resolve_left c
    rw [this, Units.val_neg]
    exact tateMatrix_neg_of_antiSemiconj E t.1 (t.2 g hg) fun Q => by
      show act V g (e₀ (e₁ Q)) = -e₀ (e₁ _)
      rw [← c₀ g hg, (h₁ g hg Q).2 c', map_neg]
theorem cyclotomicCharacter_mul (a b : G) : ez l (a * b) = ez l a * ez l b :=
  map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv
theorem cyclotomicCharacter_conj₂ (s h : G) : ez l (s⁻¹ * h * s) = ez l h := by
  rw [cyclotomicCharacter_mul, cyclotomicCharacter_mul, mul_comm (ez l s⁻¹), mul_assoc, ← cyclotomicCharacter_mul, inv_mul_cancel,
    show ez l (1 : G) = 1 from map_one (cyclotomicCharacter Qb l), mul_one]
theorem spl_conj (hX : T.TateModuleExistence) {K : Fld} {V : WeierstrassCurve Qb} (o : IsEllipticCurveOver K V) {P : Ideal Zb} (h : Spl K V P) {t : G}
    (ht : t ∈ Gal K) : Spl K V (t • P) := by
  intro l _ e ρ lP tt
  have lP' : (l : Zb) ∉ P := fun m => lP ((show Same K P (t • P) from ⟨t, ht, rfl⟩).nat m)
  obtain ⟨Y, hY⟩ := h l e ρ lP' tt
  obtain ⟨hom, -⟩ := ((hX K V o).2.2.2.2 l).2 e ρ tt
  refine ⟨Y * ρ t⁻¹, fun g hg => ?_⟩
  have m : t⁻¹ * g * t ∈ loc K P := ⟨mem_Dec_smul.1 hg.1, (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem ht) hg.2) ht⟩
  have e1 : Y * ρ t⁻¹ * ρ g * (Y * ρ t⁻¹)⁻¹ = Y * ρ (t⁻¹ * g * t) * Y⁻¹ := by
    rw [hom _ (mul_mem (inv_mem ht) hg.2) _ ht, hom _ (inv_mem ht) _ hg.2, BigImagePersistence.hom_inv hom ht]
    group
  rw [e1]
  obtain ⟨a, b, c⟩ := hY _ m
  exact ⟨a, by rw [b, cyclotomicCharacter_conj₂], c⟩
theorem ram_conj (hX : T.TateModuleExistence) {K : Fld} {V : WeierstrassCurve Qb} (o : IsEllipticCurveOver K V) {P : Ideal Zb} (h : Ram K V P) {t : G}
    (ht : t ∈ Gal K) : Ram K V (t • P) := by
  intro l _ e ρ lP tt L KL fL
  have lP' : (l : Zb) ∉ P := fun m => lP ((show Same K P (t • P) from ⟨t, ht, rfl⟩).nat m)
  obtain ⟨hom, -⟩ := ((hX K V o).2.2.2.2 l).2 e ρ tt
  obtain ⟨N, n1, n2, n3⟩ := exists_normal L
  obtain ⟨i, ⟨i1, i2⟩, ne⟩ := h l e ρ lP' tt N (KL.trans n2) n1
  refine ⟨t * i * t⁻¹, ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using i1), Gal_anti n2 (n3 t i i2)⟩, fun z => ne ?_⟩
  have iK : i ∈ Gal K := Gal_anti (KL.trans n2) i2
  rw [hom _ (mul_mem ht iK) _ (inv_mem ht), hom _ ht _ iK, BigImagePersistence.hom_inv hom ht] at z
  exact conj_eq_one_iff.1 z
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial WeilDeligneTheory
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open AutomorphicRepresentationsGL (Cusp UC)
open SymmetricPowerDeduction.Loc
def chi {T : Fld} {y : Qb} (y0 : y ≠ 0) (hT : ∀ g ∈ CharactersWithLocalConditions.Gal T, g y = y ∨ g y = -y) : CharactersWithLocalConditions.Gal T →* WeilDeligneTheory.Mat 1 ℂ where
  toFun g := if (g : G) y = y then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    have ne : -y ≠ y := fun e => y0 (self_eq_neg.1 e.symm)
    have c : ∀ (a b : G), (a * b) y = a (b y) := fun a b => rfl
    have neg : ∀ (a : G), a y = y ∨ a y = -y → a (-y) = -(a y) := fun a _ => map_neg a y
    rcases hT g g.2 with a | a <;> rcases hT h h.2 with b | b <;>
      simp only [Subgroup.coe_mul, c, b, a, map_neg, neg_neg, ne, if_true, if_false, mul_one, one_mul, mul_neg, neg_mul,
        ↓reduceIte]
theorem chi_cont {T : Fld} {y : Qb} (y0 : y ≠ 0) (hT : ∀ g ∈ CharactersWithLocalConditions.Gal T, g y = y ∨ g y = -y) : Continuous (chi y0 hT) := by
  have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have o : IsOpen ((CharactersWithLocalConditions.Gal (IntermediateField.adjoin ℚ {y}) : Subgroup G) : Set G) := isOpen_Gal _
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_)
  refine ⟨{x : CharactersWithLocalConditions.Gal T | ((g⁻¹ * x : CharactersWithLocalConditions.Gal T) : G) ∈ CharactersWithLocalConditions.Gal (IntermediateField.adjoin ℚ {y})},
    o.preimage (by fun_prop), by simp [one_mem], fun x hx => ?_⟩
  have e : ((g⁻¹ * x : CharactersWithLocalConditions.Gal T) : G) y = y := mem_Gal_adjoin.1 hx
  have : chi y0 hT (g⁻¹ * x) = 1 := if_pos e
  have e2 := congrArg (chi y0 hT g * ·) this
  simpa [← map_mul] using e2
theorem shape1 {x : Pt} {φ : Par x} (h : parameterDim φ = 1) : ∃ (a : BoundedIrreducibleWeilCharacter x.k x.P) (t : ℝ), φ = {((a, 0), t)} ∧ a.1 1 = 1 := by
  obtain ⟨b, hb⟩ : ∃ b, b ∈ φ := by
    by_contra c
    have : φ = 0 := Multiset.eq_zero_of_forall_notMem fun a ha => c ⟨a, ha⟩
    rw [this] at h
    simp [parameterDim] at h
  obtain ⟨φ', rfl⟩ := Multiset.exists_cons_of_mem hb
  have e : (locOf x).dim b.1 + (φ'.map fun c => (locOf x).dim c.1).sum = 1 := by
    have h' : ((b ::ₘ φ').map fun c => (locOf x).dim c.1).sum = 1 := h
    rwa [Multiset.map_cons, Multiset.sum_cons] at h'
  have p := dim_pos b.1
  have e0 : φ' = 0 := by
    by_contra c
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero c
    have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem (fun c => (locOf x).dim c.1) hu)
    have p' := dim_pos u.1
    omega
  subst e0
  obtain ⟨⟨a, j⟩, t⟩ := b
  obtain ⟨n, n0, bb⟩ := a.isB (b := False)
  have d : n * (j + 1) = 1 := by
    have e' : (locOf x).dim (a, j) = 1 := by simpa using e
    have : ⌊(a.1 1).re⌋₊ * (j + 1) = 1 := e'
    rw [val_one bb] at this
    simpa using this
  have n1 : n = 1 := by nlinarith
  have j0 : j = 0 := by subst n1; omega
  subst j0
  exact ⟨a, t, rfl, by rw [val_one bb, n1]; simp⟩
theorem eta_ex (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {T : Fld} [NumberField T] [IsTotallyReal T] {y : Qb} (y0 : y ≠ 0)
    (hT : ∀ g ∈ CharactersWithLocalConditions.Gal T, g y = y ∨ g y = -y) : ∃ η : UC T, ∀ w : Pl T, ∃ a : BoundedIrreducibleWeilCharacter T (ptV T w).P,
      (TotallyRealAndCMFunctoriality.cuspidalLocalParameters η).fin w = {((a, 0), 0)} ∧ a.1 1 = 1 ∧ ∀ g ∈ WW T (ptV T w).P, a.1 g = if g y = y then 1 else -1 := by
  obtain ⟨η, n1, fin, -⟩ := C.c5 T 1 (chi y0 hT) (chi_cont y0 hT)
    ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩
    (fun v c _ => ⟨(chi y0 hT c) 0 0, by ext i j; fin_cases i; fin_cases j; simp⟩)
  refine ⟨η, fun w => ?_⟩
  obtain ⟨V, VN, Vρ, e⟩ := fin w
  have dim : parameterDim ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters η).fin w) = 1 := ((LocalCoefficients.Det.parOps S _ (ptV T w) η.1.2).2.2.2.2.1).trans n1
  obtain ⟨a, t, e1, a1⟩ := shape1 dim
  have t0 : t = 0 := (C.c3a T η (by omega)).1 w ((a, 0), t) (by rw [e1]; exact Multiset.mem_singleton_self _)
  subst t0
  refine ⟨a, e1, a1, fun g hg => ?_⟩
  have c : chP (ptV T w) ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters η).fin w) = ch V.ρ := (congrArg (chP (ptV T w)) e).trans (LocalCoefficients.wlf.par.chP (ptV T w) 1 V)
  rw [e1] at c
  have c2 := congrFun c g
  rw [chP_singleton_eq_mul_seg, ch, subgroupExtendByZero_of_mem₂ _ hg] at c2
  have gT : g ∈ CharactersWithLocalConditions.Gal T := ((LocalCoefficients.wlf.weil.le (ptV T w)).2 hg).2
  rw [Vρ ⟨g, hg⟩ ⟨g, gT⟩ rfl] at c2
  have s1 : seg (ptV T w) 0 ((0 : ℝ) : ℂ) g = 1 := by
    simp [seg, nrm]
  rw [Pi.mul_apply, s1, mul_one] at c2
  rw [c2]
  show (chi y0 hT ⟨g, gT⟩).trace = _
  by_cases h : g y = y
  · simp [chi, h]
  · simp [chi, h]
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial WeilDeligneTheory
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open AutomorphicRepresentationsGL (Cusp UC)
open AutomorphicTensorProduct (cf satI SphI und fd)
open SymmetricPowerDeduction.Loc
theorem off_ae {T : Fld} [NumberField T] (B : Finset ℕ) : ∀ᶠ w in cofinite, Off B (ptV T w).P := by
  obtain ⟨S, hS⟩ := exists_places T (B.filter Nat.Prime) (by simp)
  refine (S.finite_toSet.subset fun w hw => ?_)
  by_contra c
  refine hw fun p hp pr m => c ?_
  have m' : (p : 𝓞 T) ∈ w.asIdeal := by
    have ov : (ptV T w).P.under (𝓞 T) = w.asIdeal := (ptV T w).ov
    rw [← ov]
    exact (nat_mem_under T _ p).2 m
  exact (hS w).2 ⟨p, Finset.mem_filter.2 ⟨hp, pr⟩, m'⟩
theorem place_ptV {T : Fld} [NumberField T] (w : Pl T) : pl T (ptV T w).P (ptV T w).max = w :=
  HeightOneSpectrum.ext (ptV T w).ov
theorem sE_twist_eq_map_mul {T : Fld} [NumberField T] (Wt W' : WeierstrassCurve T) [Wt.IsElliptic] [W'.IsElliptic] {w : Pl T}
    (g1 : Good Wt w) {c : ℤ} (hc : c = 1 ∨ c = -1) (h : GoodM W' w (c * a Wt w)) :
    sE Wt w = (sE W' w).map ((c : ℂ) * ·) := by
  have e := ((gm T W').1 w).2 _ h
  obtain ⟨α, β, h1, h2, h3⟩ := exists_roots_eq_pair ((a W' w : ℂ) / (√(q w) : ℝ))
  have s1 : sE W' w = {α, β} := h3
  have c2 : (c : ℂ) * c = 1 := by rcases hc with rfl | rfl <;> simp
  have e2 : ((a Wt w : ℤ) : ℂ) = c * (a W' w : ℂ) := by
    rw [← e]; push_cast
    linear_combination (-(a Wt w : ℂ)) * c2
  have s2 : sE Wt w = {(c : ℂ) * α, (c : ℂ) * β} := roots_eq_pair (by
    rw [e2, mul_div_assoc, ← h1]; ring) (by
    linear_combination (α * β) * c2 + h2)
  rw [s1, s2]
  simp
theorem sat_single (x : Pt) (a : BoundedIrreducibleWeilCharacter x.k x.P) : sat ({((a, 0), 0)} : Par x) = {a.1 (Phi x.k x.P)} := by
  refine (Multiset.map_singleton _ _).trans ?_
  show ({a.1 (Phi x.k x.P) * ((x.q : ℝ) : ℂ) ^ (-((0 : ℝ) : ℂ))} : Multiset ℂ) = _
  simp
set_option maxHeartbeats 1000000 in
theorem tw_par (H : Hy) {T : Fld} [NumberField T] [IsTotallyReal T] (Wt W' : WeierstrassCurve T) [Wt.IsElliptic]
    [W'.IsElliptic] (πt πs : Cusp T (Fin 2)) (ht : QuaternionJacquetLanglands.IsWeightTwo πt) (hs : QuaternionJacquetLanglands.IsWeightTwo πs)
    (Mt : ∀ v, Good Wt v → (πt.loc v).Sph ∧ RamanujanSelberg.satR πt v = sE Wt v)
    (M' : ∀ v, Good W' v → (πs.loc v).Sph ∧ RamanujanSelberg.satR πs v = sE W' v) {y : Qb} (y0 : y ≠ 0)
    (hT : ∀ g ∈ CharactersWithLocalConditions.Gal T, g y = y ∨ g y = -y)
    (rel : ∃ S : Finset ℕ, ∀ P hP, Off S P → ∀ φ, IsFrob T P φ → ∀ b, GoodM Wt (pl T P hP) b →
      GoodM W' (pl T P hP) (if φ y = y then b else -b)) :
    ∃ η : UC T, (∀ w : Pl T, ∃ a : BoundedIrreducibleWeilCharacter T (ptV T w).P, (TotallyRealAndCMFunctoriality.cuspidalLocalParameters η).fin w = {((a, 0), 0)} ∧ a.1 1 = 1 ∧
      ∀ g ∈ WW T (ptV T w).P, a.1 g = if g y = y then 1 else -1) ∧
      ∀ w : Pl T, AutomorphicRepresentationsGL.Cusp.par (ptV T w) πt = tenP (AutomorphicRepresentationsGL.Cusp.par (ptV T w) πs) ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters η).fin w) := by
  obtain ⟨η, hη⟩ := eta_ex H.C H.S y0 hT
  refine ⟨η, hη, ?_⟩
  let u₁ : UC T := ⟨⟨2, πs⟩, two_pos, hs.1⟩
  let uT : UC T := ⟨⟨2, πt⟩, two_pos, ht.1⟩
  obtain ⟨S, -, -, hS⟩ := H.C.c2 T u₁ η
  have Tm := H.C.c3a T u₁ (by show 2 ≤ 5; omega)
  obtain ⟨uS, fin, -⟩ := hS (Or.inl (Eventually.of_forall Tm.1))
  obtain ⟨B, hB⟩ := rel
  have e1 : toI S = {cf πt two_pos} := H.sm T _ _ (unitary_toI₃ S)
    (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact ht.1) (by
      filter_upwards [(gm T Wt).2, (gm T W').2, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae η.1.2, off_ae B] with w g1 g2 g3 g4
      have Lw := LocalCoefficients.wlf.laws (ptV T w)
      have s1 : RamanujanSelberg.sph u₁ w := (M' w g2).1
      have u1 : Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters u₁).fin w) := (H.pu T u₁ w).1.1 s1
      have u2 : Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters η).fin w) := (H.pu T η w).1.1 g3
      have fw := fin w
      have uu : Unr ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin w) := fw ▸ Lw.unramified_tensorParameter u1 u2
      have ss := (RamanujanSelberg.parS H.pu T S).1 w uu
      obtain ⟨-, e⟩ := spherical_and_satake_toI₂ uS ss
      have q0 : (locOf (ptV T w)).q ≠ 0 := by
        have := (LocalCoefficients.wlf.weil.phi (ptV T w)).2.2.1
        show ((ptV T w).q : ℝ) ≠ 0
        exact_mod_cast (by omega : (ptV T w).q ≠ 0)
      rw [e, fw, Lw.satakeClass_tensorParameter q0 u1 u2, (H.pu T u₁ w).2 s1]
      obtain ⟨a', ea, a1, aw⟩ := hη w
      have h₀ : sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters η).fin w) = {a'.1 (Phi T (ptV T w).P)} :=
        (congrArg (sat (l := locOf (ptV T w))) ea).trans (sat_single (ptV T w) a')
      rw [h₀]
      have hφ : IsFrob T (ptV T w).P (Phi T (ptV T w).P)⁻¹ := by
        rw [Phi, inv_inv]; exact Classical.epsilon_spec (exists_frob (ptV T w))
      have PW : Phi T (ptV T w).P ∈ WW T (ptV T w).P := (LocalCoefficients.wlf.weil.phi (ptV T w)).1
      set Ph := Phi T (ptV T w).P with hPh
      have iff : Ph⁻¹ y = y ↔ Ph y = y := by
        constructor
        · intro h
          have := congrArg Ph h
          simpa [AlgEquiv.aut_inv] using this.symm
        · intro h
          have := congrArg (Ph⁻¹ : G) h
          simpa [AlgEquiv.aut_inv] using this.symm
      have hb := hB _ (ptV T w).max g4 _ hφ
      rw [place_ptV] at hb
      obtain ⟨b, gb⟩ := (((gm T Wt).1 w).1).1 g1
      have eb := ((gm T Wt).1 w).2 b gb
      subst eb
      have h2 := hb _ gb
      by_cases c : Ph y = y
      · rw [if_pos (iff.2 c)] at h2
        have := sE_twist_eq_map_mul Wt W' g1 (c := 1) (Or.inl rfl) (by simpa using h2)
        rw [aw _ PW, if_pos c, satI_singleton_cf₂]
        show _ = RamanujanSelberg.satR πt w
        rw [(Mt w g1).2, this, show RamanujanSelberg.sat u₁ w = sE W' w from (M' w g2).2]
        simp [Multiset.bind_singleton, mul_comm]
        exact (Multiset.bind_singleton _ _).trans (Multiset.map_id' _)
      · rw [if_neg (fun z => c (iff.1 z))] at h2
        have := sE_twist_eq_map_mul Wt W' g1 (c := -1) (Or.inr rfl) (by simpa using h2)
        rw [aw _ PW, if_neg c, satI_singleton_cf₂]
        show _ = RamanujanSelberg.satR πt w
        rw [(Mt w g1).2, this, show RamanujanSelberg.sat u₁ w = sE W' w from (M' w g2).2]
        simp [Multiset.bind_singleton, mul_comm])
  have c1 : Multiset.card S = 1 := by
    have := congrArg Multiset.card e1
    simpa [toI] using this
  obtain ⟨p, rfl⟩ := Multiset.card_eq_one.1 c1
  have e2 : TotallyRealFunctoriality.ofUnitaryCusp p.1 = cf πt two_pos := by simpa [toI] using e1
  have e3 : p.1 = uT := by
    have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, πt⟩ : Σ n : ℕ, Cusp T (Fin n)) := congrArg Subtype.val e2
    exact Subtype.ext e0
  have e4 : p.2 = 0 := uS p (Multiset.mem_singleton_self _)
  obtain ⟨p1, p2⟩ := p
  obtain rfl : p1 = uT := e3
  obtain rfl : p2 = 0 := e4
  intro w
  have := fin w
  simpa [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, SymmetricPowerDeduction.Loc.shift] using this
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial WeierstrassCurve
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
theorem spl_ram (H : Hy) (hPM : T.PointMapAdditive) {k Tf : Fld} {V : WeierstrassCurve Qb} {a b y : Qb} {C₀ : VariableChange Qb}
    (oV : IsEllipticCurveOver k V) (kT : k ≤ Tf) (fT : FiniteDimensional ℚ Tf) (y0 : y ≠ 0) (oS : IsEllipticCurveOver Tf (shortW a b))
    (oT : IsEllipticCurveOver Tf (shortW (a * y ^ 4) (b * y ^ 6))) (hC : C₀ • V = shortW a b)
    (fix : ∀ g ∈ Gal Tf, C₀.map (g : Qb →+* Qb) = C₀) (hT : ∀ g ∈ Gal Tf, g y = y ∨ g y = -y) {P : Ideal Zb}
    (lT : loc Tf P = loc k P) {δ : G → ℤˣ} (hD : ∀ g ∈ loc k P, g y = ((δ g : ℤ) : Qb) * y)
    (hm : ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), (l : Zb) ∉ P → Tate k V e ρ →
      (∃ X : GL (Fin 2) ℤ_[l], ∀ g ∈ loc k P, (X * ρ g * X⁻¹).val 1 0 = 0 ∧
        (X * ρ g * X⁻¹).val 0 0 = (δ g : ℤ_[l]) * (EllipticTateModule.ez l g : ℤ_[l]) ∧ (X * ρ g * X⁻¹).val 1 1 = (δ g : ℤ_[l])) ∧
      ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → ∃ g ∈ Ine P ⊓ Gal K, ρ g ≠ 1) :
    Spl Tf (shortW (a * y ^ 4) (b * y ^ 6)) P ∧ Ram Tf (shortW (a * y ^ 4) (b * y ^ 6)) P := by
  have oVT : IsEllipticCurveOver Tf V := definedOver_of_le₂ oV kT fT
  have key : ∀ (l : ℕ) [Fact l.Prime] e' (ρ' : Rep 2 ℤ_[l]), Tate Tf (shortW (a * y ^ 4) (b * y ^ 6)) e' ρ' →
      ∃ (e : ℕ → Fin 2 → Pt V) (ρ : Rep 2 ℤ_[l]) (Z : GL (Fin 2) ℤ_[l]), Tate k V e ρ ∧ ∀ h ∈ Gal Tf, ρ' h = Z * twr y ρ h * Z⁻¹ := by
    intro l _ e' ρ' t'
    obtain ⟨e, ρ, t⟩ := ((H.tx k V oV).2.2.2.2 l).1
    obtain ⟨e₂, t₂⟩ := tate_tw hPM y0 oVT oS oT hC fix hT (tate_up t kT)
    obtain ⟨Z, hZ⟩ := (((H.tx Tf _ oT).2.2.2.2 l).2 e₂ _ t₂).2.2.2 e' ρ' t'
    exact ⟨e, ρ, Z, t, hZ⟩
  constructor
  · intro l _ e' ρ' lP t'
    obtain ⟨e, ρ, Z, t, hZ⟩ := key l e' ρ' t'
    obtain ⟨⟨X, hX⟩, -⟩ := hm l e ρ lP t
    refine ⟨X * Z⁻¹, fun g hg => ?_⟩
    have gk : g ∈ loc k P := lT ▸ hg
    have gT : g ∈ Gal Tf := hg.2
    have e1 : X * Z⁻¹ * ρ' g * (X * Z⁻¹)⁻¹ = X * twr y ρ g * X⁻¹ := by
      rw [hZ g gT]; group
    rw [e1]
    obtain ⟨x1, x2, x3⟩ := hX g gk
    have dg := hD g gk
    rcases Int.units_eq_one_or (δ g) with h | h
    · have c : g y = y := by rw [dg, h]; simp
      have : twr y ρ g = ρ g := if_pos c
      rw [this]
      rw [h] at x2 x3
      exact ⟨x1, by rw [x2]; simp, by rw [x3]; simp⟩
    · have c : g y ≠ y := by
        rw [dg, h]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        exact fun z => y0 (self_eq_neg.1 z.symm)
      have : twr y ρ g = -ρ g := if_neg c
      rw [this]
      rw [h] at x2 x3
      have e2 : X * -ρ g * X⁻¹ = -(X * ρ g * X⁻¹) := by simp
      rw [e2, Units.val_neg]
      exact ⟨by rw [Matrix.neg_apply, x1, neg_zero], by rw [Matrix.neg_apply, x2]; simp,
        by rw [Matrix.neg_apply, x3]; simp⟩
  · intro l _ e' ρ' lP t' K TK fK
    obtain ⟨e, ρ, Z, t, hZ⟩ := key l e' ρ' t'
    have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    have fS : FiniteDimensional ℚ (K ⊔ IntermediateField.adjoin ℚ {y} : Fld) := IntermediateField.finiteDimensional_sup _ _
    obtain ⟨i, ⟨i1, i2⟩, ne⟩ := (hm l e ρ lP t).2 (K ⊔ IntermediateField.adjoin ℚ {y}) ((kT.trans TK).trans le_sup_left) fS
    obtain ⟨i3, i4⟩ := mem_Gal_sup.1 i2
    refine ⟨i, ⟨i1, i3⟩, fun z => ne ?_⟩
    have c : i y = y := mem_Gal_adjoin.1 i4
    have e2 : twr y ρ i = ρ i := if_pos c
    have := hZ i (Gal_anti TK i3)
    rw [z, e2] at this
    exact conj_eq_one_iff.1 this.symm
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
theorem trivialCharacter_mul (y : Pt) (a : BoundedIrreducibleWeilCharacter y.k y.P) : (trivialIrreducibleWeilCharacter y.k y.P).1 * a.1 = a.1 := funext fun g => by
  obtain ⟨n, n0, ρ, -, -, e⟩ := a.isB (b := False)
  have t1 : (trivialIrreducibleWeilCharacter y.k y.P).1 g = subgroupExtendByZero₃ (fun _ : WW y.k y.P => (1 : ℂ)) g := rfl
  by_cases h : g ∈ WW y.k y.P
  · rw [Pi.mul_apply, t1, subgroupExtendByZero_of_mem₂ _ h, one_mul]
  · have a0 : a.1 g = 0 := by rw [e]; exact subgroupExtendByZero_of_not_mem _ h
    rw [Pi.mul_apply, a0, mul_zero]
theorem tensor_special_character (y : Pt) (a : BoundedIrreducibleWeilCharacter y.k y.P) :
    tenP ({((trivialIrreducibleWeilCharacter y.k y.P, 1), 0)} : Par y) {((a, 0), 0)} = (boundedConstituents y.k y.P a.1).map fun c => ((c, 1), 0) := by
  refine (Multiset.singleton_bind _ _).trans ((Multiset.singleton_bind _ _).trans ?_)
  show Multiset.map _ ((boundedConstituents y.k y.P ((trivialIrreducibleWeilCharacter y.k y.P).1 * a.1)).bind _) = _
  rw [trivialCharacter_mul]
  simp only [add_zero, Nat.sub_zero]
  simp
  exact (congrArg (Multiset.map _) (Multiset.bind_singleton _ (fun c => (c, 1)))).trans (Multiset.map_map _ _ _)
theorem dec_one {k : Fld} {P : Ideal Zb} (a : BoundedIrreducibleWeilCharacter k P) {n : ℕ} {θ : G → ℂ} (hB : IsSmoothCharacterBounded True k P n θ) (h : boundedConstituents k P θ = {a}) :
    a.1 = θ := by
  have := hB.sum_boundedConstituents
  rw [h] at this
  simpa using this
theorem dec_ne {k : Fld} {P : Ideal Zb} {n : ℕ} {θ : G → ℂ} (hB : IsSmoothCharacterBounded True k P n θ) (h1 : θ 1 = 1) : boundedConstituents k P θ ≠ 0 := fun z => by
  have := hB.sum_boundedConstituents
  rw [z] at this
  have e := congrFun this 1
  simp [h1] at e
theorem desc (S : SupercuspidalCorrespondenceExists) {x y : Pt} {s : G} (ov : Ov x y s) (π : Cusp x.k (Fin 2)) (hT : ∀ a ∈ Cusp.par x π, a.2 = 0)
    (πt : Cusp y.k (Fin 2)) (r : Cusp.par y πt = resP x y s (Cusp.par x π)) (a : BoundedIrreducibleWeilCharacter y.k y.P) (a1 : a.1 1 = 1)
    (hten : Cusp.par y πt = tenP ({((trivialIrreducibleWeilCharacter y.k y.P, 1), 0)} : Par y) {((a, 0), 0)}) :
    ∃ ax : BoundedIrreducibleWeilCharacter x.k x.P, Cusp.par x π = {((ax, 1), 0)} ∧ ax.1 1 = 1 ∧ ∀ h ∈ y.W, a.1 h = ax.1 (s⁻¹ * h * s) := by
  have W := LocalCoefficients.wlf.weil
  rw [tensor_special_character] at hten
  obtain ⟨n, n0, b⟩ := a.isB (b := True)
  have M0 := dec_ne b a1
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero M0
  have mem : (((c, 1), 0) : IrrF y × ℝ) ∈ Cusp.par y πt := by
    rw [hten]; exact Multiset.mem_map_of_mem (fun c => (((c, 1), 0) : IrrF y × ℝ)) hc
  have sh := shape ((LocalCoefficients.Det.parOps S 2 y πt).2.2.2.2.1) mem (by simp)
  obtain ⟨c₁, m1, m2⟩ := Multiset.map_eq_singleton.1 (hten.symm.trans sh.1)
  have e3 : c₁ = c := congrArg (fun p : IrrF y × ℝ => p.1.1) m2
  subst e3
  have va : c₁.1 = a.1 := dec_one c₁ b m1
  rw [r] at mem
  obtain ⟨⟨⟨ax, j⟩, t⟩, hb, c', hc', e1⟩ := res_mem mem
  have e2 : j = 1 := (congrArg (fun p : IrrF y × ℝ => p.1.2) e1).symm
  subst e2
  have t0 : t = 0 := hT _ hb
  subst t0
  have e4 : c₁ = c' := congrArg (fun p : IrrF y × ℝ => p.1.1) e1
  subst e4
  obtain ⟨φ1, -, ax1⟩ := shape ((LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.1) hb (by simp)
  refine ⟨ax, φ1, ax1, fun h hh => ?_⟩
  rw [φ1] at r
  have r2 : Cusp.par y πt = (boundedConstituents y.k y.P (restrictConjCharacter y.W s ax.1)).map fun c => ((c, 1), 0) :=
    r.trans ((Multiset.singleton_bind _ _).trans (Multiset.map_map _ _ _))
  obtain ⟨c₂, m3, m4⟩ := Multiset.map_eq_singleton.1 (r2.symm.trans sh.1)
  have e5 : c₂ = c₁ := congrArg (fun p : IrrF y × ℝ => p.1.1) m4
  subst e5
  obtain ⟨n', n0', b'⟩ := ax.isB (b := True)
  have vb : c₂.1 = restrictConjCharacter y.W s ax.1 := dec_one c₂ (ov.res W b') m3
  rw [← va, vb, restrictConjCharacter_of_mem hh]
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial WeierstrassCurve
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
theorem short_ex {k : Fld} (W : WeierstrassCurve k) : ∃ (C : VariableChange k) (A B : k), C • W = ⟨0, 0, 0, A, B⟩ := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  have : Invertible (3 : k) := invertibleOfNonzero three_ne_zero
  obtain ⟨C, hC⟩ := W.exists_variableChange_isShortNF
  refine ⟨C, (C • W).a₄, (C • W).a₆, ?_⟩
  exact WeierstrassCurve.ext hC.a₁ hC.a₂ hC.a₃ rfl rfl
theorem twist_data {k Tf : Fld} [NumberField k] [NumberField Tf] (kT : k ≤ Tf) (W : WeierstrassCurve k) [W.IsElliptic]
    {y : Qb} (y0 : y ≠ 0) (y2 : y ^ 2 ∈ Tf) :
    ∃ (W' : WeierstrassCurve Tf) (_ : W'.IsElliptic) (a b : Qb) (C₀ : VariableChange Qb),
      W'.map (algebraMap Tf Qb) = shortW (a * y ^ 4) (b * y ^ 6) ∧ C₀ • CurveOverAlgClosure W = shortW a b ∧
      (∀ g ∈ Gal Tf, C₀.map (g : Qb →+* Qb) = C₀) ∧ IsEllipticCurveOver Tf (shortW a b) ∧ IsEllipticCurveOver Tf (shortW (a * y ^ 4) (b * y ^ 6)) ∧
      ∃ S : Finset ℕ, ∀ P hP, Off S P → ∀ φ, IsFrob Tf P φ → ∀ b, GoodM (W.map (AutomorphicRepresentationsGL.incl kT)) (pl Tf P hP) b →
        GoodM W' (pl Tf P hP) (if φ y = y then b else -b) := by
  obtain ⟨C, A, B, hC⟩ := short_ex W
  let i : k →+* Tf := AutomorphicRepresentationsGL.incl kT
  let dT : Tf := ⟨y ^ 2, y2⟩
  have iq : ∀ z : k, ((i z : Tf) : Qb) = (z : Qb) := fun _ => rfl
  let W' : WeierstrassCurve Tf := TotallyRealModularity.tw (i A) (i B) dT
  let a : Qb := (A : Qb)
  let b : Qb := (B : Qb)
  have m4 : algebraMap Tf Qb (i A * dT ^ 2) = a * y ^ 4 := by
    rw [map_mul, map_pow]
    show (A : Qb) * (y ^ 2) ^ 2 = _
    ring
  have m6 : algebraMap Tf Qb (i B * dT ^ 3) = b * y ^ 6 := by
    rw [map_mul, map_pow]
    show (B : Qb) * (y ^ 2) ^ 3 = _
    ring
  have hW' : W'.map (algebraMap Tf Qb) = shortW (a * y ^ 4) (b * y ^ 6) :=
    WeierstrassCurve.ext (map_zero _) (map_zero _) (map_zero _) m4 m6
  have hC₀ : C.map (algebraMap k Qb) • CurveOverAlgClosure W = shortW a b := by
    rw [map_variableChange, hC]
    exact WeierstrassCurve.ext (map_zero _) (map_zero _) (map_zero _) rfl rfl
  have hq : (CurveOverAlgClosure W).Δ ≠ 0 := by
    rw [CurveOverAlgClosure, map_Δ]
    exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero
  have hd1 : (shortW a b).Δ ≠ 0 := by
    rw [← hC₀, variableChange_Δ]
    exact mul_ne_zero (by simp) hq
  have hd2 : (shortW (a * y ^ 4) (b * y ^ 6)).Δ ≠ 0 := by
    rw [← tw_eq a b y y0, variableChange_Δ]
    exact mul_ne_zero (by simp [twC]; exact y0) hd1
  have hd3 : W'.Δ ≠ 0 := fun z => hd2 (by rw [← hW', map_Δ, z, map_zero])
  have el : W'.IsElliptic := ⟨isUnit_iff_ne_zero.2 hd3⟩
  have oS : IsEllipticCurveOver Tf (shortW a b) :=
    ⟨inferInstance, Tf.zero_mem, Tf.zero_mem, Tf.zero_mem, kT A.2, kT B.2, hd1⟩
  have oT : IsEllipticCurveOver Tf (shortW (a * y ^ 4) (b * y ^ 6)) :=
    ⟨inferInstance, Tf.zero_mem, Tf.zero_mem, Tf.zero_mem,
      Tf.mul_mem (kT A.2) (by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring]; exact pow_mem y2 2),
      Tf.mul_mem (kT B.2) (by rw [show y ^ 6 = (y ^ 2) ^ 3 by ring]; exact pow_mem y2 3), hd2⟩
  have fx : ∀ g ∈ Gal Tf, (C.map (algebraMap k Qb)).map (g : Qb →+* Qb) = C.map (algebraMap k Qb) := fun g hg => by
    have gk := Gal_anti kT hg
    have f : ∀ z : k, g (algebraMap k Qb z) = algebraMap k Qb z := fun z => mem_Gal.1 gk _ z.2
    ext <;> simp [VariableChange.map] <;> exact f _
  have t2 := tw2 Tf
  have e1 : (C.map i) • (W.map i) = TotallyRealModularity.tw (i A) (i B) 1 := by
    rw [map_variableChange, hC]
    refine WeierstrassCurve.ext (map_zero _) (map_zero _) (map_zero _) ?_ ?_ <;> simp [TotallyRealModularity.tw]
  have dT0 : dT ≠ 0 := fun z => by
    have : ((dT : Tf) : Qb) = 0 := by rw [z]; rfl
    exact pow_ne_zero 2 y0 this
  have hΔ1 : (TotallyRealModularity.tw (i A) (i B) (1 : Tf)).Δ ≠ 0 := by
    rw [← e1, variableChange_Δ, map_Δ]
    exact mul_ne_zero (by simp) ((_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero)
  obtain ⟨S, hS⟩ := t2.2 (i A) (i B) dT y dT0 hΔ1 rfl
  refine ⟨W', el, a, b, _, hW', hC₀, fx, oS, oT, S, fun P hP o φ hφ c gc => hS P hP o φ hφ c ?_⟩
  rw [← e1]
  exact (t2.1 _ _ _ _).2 gc
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule
open WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp UC resP)
open SymmetricPowerDeduction.Loc
theorem char_fin {x y : Pt} {s t : G} (ov : Ov x y s) (ax : BoundedIrreducibleWeilCharacter x.k x.P) (ax1 : ax.1 1 = 1) {N : Fld}
    (fN : FiniteDimensional ℚ N) (nN : (Gal N).Normal) (kA : ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → ax.1 g = ax.1 1)
    (ht : t ∈ Gal y.k) (e : y.P = t • x.P) (a' : BoundedIrreducibleWeilCharacter y.k y.P) (axh : ∀ h ∈ y.W, a'.1 h = ax.1 (s⁻¹ * h * s)) {z : Qb}
    (aw : ∀ g ∈ y.W, a'.1 g = if g z = z then 1 else -1) (hTy : ∀ g ∈ Gal y.k, g z = z ∨ g z = -z) (z0 : z ≠ 0) {g : G}
    (hg : g ∈ x.W) (gT : g ∈ Gal y.k) {c : ℤˣ} (hc : g z = ((c : ℤ) : Qb) * z) : ax.1 g = ((c : ℤ) : ℂ) := by
  have W := LocalCoefficients.wlf.weil
  let z' : Pt := ⟨y.k, y.fd, y.v, x.P, x.max, (Same.under ⟨t, ht, e⟩).trans y.ov⟩
  have gz : g ∈ z'.W := by
    rw [(W.sub x z' ⟨ov.le, rfl⟩).1]; exact ⟨hg, gT⟩
  have cj := W.conj z' t (t * g * t⁻¹) ht
  rw [show t⁻¹ * (t * g * t⁻¹) * t = g by group] at cj
  have hy : t * g * t⁻¹ ∈ y.W := by
    show _ ∈ WW y.k y.P
    rw [e]; exact cj.1.2 gz
  have hd : s⁻¹ * t ∈ x.D := ⟨mem_Dec.2 (by rw [mul_smul, ← e, ov.eq, inv_smul_smul]),
    (Gal x.k).mul_mem ((Gal x.k).inv_mem ov.mem) (Gal_anti ov.le ht)⟩
  have v2 := character_conj_decomposition ax ax1 fN nN kA hd hg
  rw [show s⁻¹ * t * g * (s⁻¹ * t)⁻¹ = s⁻¹ * (t * g * t⁻¹) * s by group, ← axh _ hy, aw _ hy] at v2
  have hz : (t * g * t⁻¹) z = ((c : ℤ) : Qb) * z := by
    have ex : (t * g * t⁻¹) z = t (g (t⁻¹ z)) := rfl
    rcases hTy t ht with h | h
    · have i : t⁻¹ z = z := by
        conv_lhs => rw [← h]
        simp
      rw [ex, i, hc, map_mul, h, map_intCast]
    · have i : t⁻¹ z = -z := by
        have : t⁻¹ (t z) = z := by simp
        rw [h, map_neg] at this
        exact neg_eq_iff_eq_neg.1 this
      rw [ex, i, map_neg, hc, map_neg, map_mul, h, map_intCast]
      ring
  rw [hz] at v2
  rcases Int.units_eq_one_or c with h | h
  · subst h
    simp at v2 ⊢
    exact v2.symm
  · subst h
    have ne : ¬ (-z = z) := fun w => z0 (self_eq_neg.1 w.symm)
    simp [ne] at v2 ⊢
    exact v2.symm
theorem par_form (H : Hy) (hPM : T.PointMapAdditive) {k : Fld} [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
    (π : Cusp k (Fin 2)) (hw : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) (v : Pl k)
    {δ : G → ℤˣ} (hh : ∀ g ∈ loc k (ptV k v).P, ∀ h ∈ loc k (ptV k v).P, δ (g * h) = δ g * δ h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc k (ptV k v).P ⊓ Gal N, δ g = 1)
    (hm : ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), (l : Zb) ∉ (ptV k v).P → Tate k (CurveOverAlgClosure W) e ρ →
      (∃ X : GL (Fin 2) ℤ_[l], ∀ g ∈ loc k (ptV k v).P, (X * ρ g * X⁻¹).val 1 0 = 0 ∧
        (X * ρ g * X⁻¹).val 0 0 = (δ g : ℤ_[l]) * (EllipticTateModule.ez l g : ℤ_[l]) ∧ (X * ρ g * X⁻¹).val 1 1 = (δ g : ℤ_[l])) ∧
      ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → ∃ g ∈ Ine (ptV k v).P ⊓ Gal K, ρ g ≠ 1) :
    ∃ ax : BoundedIrreducibleWeilCharacter k (ptV k v).P, Cusp.par (ptV k v) π = {((ax, 1), 0)} ∧ ax.1 1 = 1 ∧
      ∀ g ∈ WW k (ptV k v).P, ax.1 g = ((δ g : ℤ) : ℂ) := by
  have hP := (ptV k v).max
  obtain ⟨N₀, f₀, k₀⟩ := hN
  have tk : TR k := ⟨inferInstance, inferInstance⟩
  obtain ⟨Tf, y, kT, tT, lT, y0, y2, hD, hTy⟩ := exists_T H.a21 tk hP hh f₀ k₀
  have fT := tT.1
  have : NumberField Tf := { to_finiteDimensional := fT }
  have : IsTotallyReal Tf := tT.2
  obtain ⟨W', el, a, b, C₀, hW', hC₀, fix, oS, oT, rel⟩ := twist_data kT W y0 y2
  have oW : IsEllipticCurveOver k (CurveOverAlgClosure W) := (good_iff_goodAt_place H.br W W.isUnit_Δ.ne_zero hP (pl k _ hP) rfl).1
  obtain ⟨sp, rm⟩ := spl_ram H hPM oW kT fT y0 oS oT hC₀ fix hTy lT hD hm
  rw [← hW'] at sp rm
  have oT' : IsEllipticCurveOver Tf (CurveOverAlgClosure W') := by rw [CurveOverAlgClosure, hW']; exact oT
  obtain ⟨πt, ht, Mt, res⟩ := bc H.mf H.C H.sm H.br H.tx H.tg H.pu H.ru kT W π hw hM
  obtain ⟨πs, hs, Ms⟩ := H.mf Tf W'
  obtain ⟨η, hη, hten⟩ := tw_par H (W.map (AutomorphicRepresentationsGL.incl kT)) W' πt πs ht hs Mt Ms y0 hTy rel
  obtain ⟨o, ov, t, ht', e⟩ := place v kT
  have sp₁ : Spl Tf (CurveOverAlgClosure W') (ptV Tf (pl Tf (ptV k v).P (ptV k v).max)).P := e ▸ spl_conj H.tx oT' sp ht'
  have rm₁ : Ram Tf (CurveOverAlgClosure W') (ptV Tf (pl Tf (ptV k v).P (ptV k v).max)).P := e ▸ ram_conj H.tx oT' rm ht'
  have par1 := split_par H.S H.C πs hs (cc_of W' πs Ms) (pl Tf (ptV k v).P (ptV k v).max)
    fun g N hg fN nN => auxOut_of_ramified H W' πs hs Ms _ sp₁ rm₁ hg fN nN
  obtain ⟨a', ea, a1, aw⟩ := hη (pl Tf (ptV k v).P (ptV k v).max)
  have hte : Cusp.par (ptV Tf (pl Tf (ptV k v).P (ptV k v).max)) πt =
      tenP ({((trivialIrreducibleWeilCharacter _ _, 1), 0)} : Par (ptV Tf (pl Tf (ptV k v).P (ptV k v).max))) {((a', 0), 0)} := by
    have := hten (pl Tf (ptV k v).P (ptV k v).max)
    rw [par1] at this
    rw [this]
    exact congrArg _ ea
  let u : UC k := ⟨⟨2, π⟩, two_pos, hw.1⟩
  have Tm := (H.C.c3a k u (by show 2 ≤ 5; omega)).1 v
  obtain ⟨ax, φ1, ax1, axh⟩ := desc H.S ov π Tm πt (res _ _ o) a' a1 hte
  obtain ⟨N, fN, nN, kN⟩ := kill (Cusp.par (ptV k v) π)
  have kA : ∀ g ∈ LocalInertiaGroup k (ptV k v).P, g ∈ Gal N → ax.1 g = ax.1 1 := fun g h1 h2 =>
    kN ((ax, 1), 0) (by rw [φ1]; exact Multiset.mem_singleton_self _) g h1 h2
  refine ⟨ax, φ1, ax1, fun g hg => ?_⟩
  have gD : g ∈ loc k (ptV k v).P := (LocalCoefficients.wlf.weil.le (ptV k v)).2 hg
  have gT : g ∈ Gal Tf := (lT ▸ gD : g ∈ loc Tf (ptV k v).P).2
  exact char_fin ov ax ax1 fN nN kA ht' e a' axh aw hTy y0 hg gT (hD g gD)
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity
open EllipticTateModule FrobeniusRootsBaseChange
open WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp UC)
open SymmetricPowerDeduction.Loc
theorem FrobeniusRootsBaseChange.linv {x : Pt} {φ : Par x} {ax : BoundedIrreducibleWeilCharacter x.k x.P} (h : φ = {((ax, 1), 0)}) (s : ℂ) :
    ParameterLFactorInv φ s = if IsUnramifiedIrreducible ax then 1 - ax.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + 1 / 2)) else 1 := by
  subst h
  refine (congrArg Multiset.prod (Multiset.map_singleton _ _)).trans ((Multiset.prod_singleton _).trans ?_)
  show (if IsUnramifiedIrreducible ax then 1 - ax.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + ((0 : ℝ) : ℂ) + ((1 : ℕ) : ℂ) / 2)) else 1) = _
  simp
theorem FrobeniusRootsBaseChange.tr_spl {k : Fld} [NumberField k] (W : WeierstrassCurve k) {u v : Pl k} (e : u = v) {c : Prop}
    (h : (minEq W u).HasSplitMultiplicativeReduction (u.adicCompletionIntegers k) ↔ c) :
    (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers k) ↔ c := by
  subst e; exact h
theorem FrobeniusRootsBaseChange.tr_mul {k : Fld} [NumberField k] (W : WeierstrassCurve k) {u v : Pl k} (e : u = v) {c : Prop}
    (h : (minEq W u).HasMultiplicativeReduction (u.adicCompletionIntegers k) ↔ c) :
    (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) ↔ c := by
  subst e; exact h
theorem FrobeniusRootsBaseChange.fin_calc {x : Pt} (ax : BoundedIrreducibleWeilCharacter x.k x.P) {δ : G → ℤˣ} (hh : ∀ g ∈ loc x.k x.P, ∀ h ∈ loc x.k x.P, δ (g * h) = δ g * δ h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc x.k x.P ⊓ Gal N, δ g = 1) (axδ : ∀ g ∈ x.W, ax.1 g = ((δ g : ℤ) : ℂ))
    {S M : Prop} (hsp : S ↔ ∀ g ∈ loc x.k x.P, δ g = 1) (hmu : M ↔ ∀ g ∈ Ine x.P ⊓ Gal x.k, δ g = 1) (Q : ℂ) :
    (if IsUnramifiedIrreducible ax then 1 - ax.1 (Phi x.k x.P) * Q else 1) = if S then 1 - Q else if M then 1 + Q else 1 := by
  have W' := LocalCoefficients.wlf.weil
  have val : ∀ g ∈ x.W, ax.1 g = 1 ↔ δ g = 1 := fun g hg => by
    rw [axδ g hg]
    rcases Int.units_eq_one_or (δ g) with h | h <;> rw [h] <;> simp
    norm_num
  have ur : IsUnramifiedIrreducible ax ↔ ∀ g ∈ Ine x.P ⊓ Gal x.k, δ g = 1 :=
    ⟨fun h g hg => (val g ((W'.le x).1 hg)).1 (h g hg), fun h g hg => (val g ((W'.le x).1 hg)).2 (h g hg)⟩
  have PW : Phi x.k x.P ∈ x.W := (W'.phi x).1
  have one : δ 1 = 1 := by
    have := hh 1 (one_mem _) 1 (one_mem _)
    simpa using this
  by_cases c1 : S
  · have a1 := hsp.1 c1
    have u1 : IsUnramifiedIrreducible ax := ur.2 fun g hg => a1 g ⟨Ine_le_Dec _ hg.1, hg.2⟩
    rw [if_pos u1, if_pos c1, (val _ PW).2 (a1 _ ((W'.le x).2 PW)), one_mul]
  · rw [if_neg c1]
    by_cases c2 : M
    · have a2 := hmu.1 c2
      have u2 : IsUnramifiedIrreducible ax := ur.2 a2
      rw [if_pos u2, if_pos c2]
      have ne : δ (Phi x.k x.P) ≠ 1 := fun z => c1 (hsp.2 (by
        have all : ∀ w ∈ x.W, δ w = 1 := fun w hw => by
          have inD : ∀ u ∈ x.W, u ∈ loc x.k x.P := fun u hu => (W'.le x).2 hu
          induction hw using Subgroup.closure_induction with
          | mem φ hφ =>
            have φW : φ ∈ x.W := mem_weilGroup_of_isFrob hφ
            have m := mul_mem PW φW
            have d0 : deg x.k x.P (Phi x.k x.P * φ) = 0 := by
              rw [W'.mul x _ PW _ φW, (W'.phi x).2.1, ((W'.ker x φ φW).2).2 hφ]; rfl
            have i := a2 _ (((W'.ker x _ m).1).1 d0)
            rw [hh _ (inD _ PW) _ (inD _ φW), z, one_mul] at i
            exact i
          | one => exact one
          | mul a b ha hb ia ib => rw [hh _ (inD _ ha) _ (inD _ hb), ia, ib, one_mul]
          | inv a ha ia =>
            have := hh _ (inD _ ha) _ (inv_mem (inD _ ha))
            rwa [mul_inv_cancel, one, ia, one_mul, eq_comm] at this
        obtain ⟨N, fN, kN⟩ := hN
        intro g hg
        obtain ⟨w, hw, hd⟩ := W'.dense x N fN g hg
        have m : w⁻¹ * g ∈ loc x.k x.P := mul_mem (inv_mem ((W'.le x).2 hw)) hg
        have := hh w ((W'.le x).2 hw) _ m
        rw [mul_inv_cancel_left, all w hw, kN _ ⟨m, hd⟩, one_mul] at this
        exact this))
      have e1 : ax.1 (Phi x.k x.P) = -1 := by
        rw [axδ _ PW, (Int.units_eq_one_or _).resolve_left ne]; simp
      rw [e1]; ring
    · rw [if_neg c2, if_neg fun z => c2 (hmu.2 (ur.1 z))]
theorem FrobeniusRootsBaseChange.localFactorNonIntegralJ_of_inputs (H : Hy) (hPM : T.PointMapAdditive) : LocalFactorNonIntegralJ := by
  intro k _ _ W _ π hw hM v hj s
  have ev : pl k (ptV k v).P (ptV k v).max = v := place_ptV v
  obtain ⟨δ, hh, hN, hsp, hmu, hmain⟩ := H.mz k W (ptV k v).P (ptV k v).max (by rwa [ev])
  have hsp' := FrobeniusRootsBaseChange.tr_spl W ev hsp
  have hmu' := FrobeniusRootsBaseChange.tr_mul W ev hmu
  obtain ⟨ax, φ1, ax1, axδ⟩ := par_form H hPM W π hw hM v hh hN hmain
  have e1 := FrobeniusRootsBaseChange.linv (x := ptV k v) φ1 s
  have e2 := FrobeniusRootsBaseChange.fin_calc (x := ptV k v) ax hh hN axδ hsp' hmu' (((ptV k v).q : ℂ) ^ (-(s + 1 / 2)))
  have qe : (ptV k v).q = q v := (LocalCoefficients.wlf.weil.phi (ptV k v)).2.2.2
  rw [qe] at e1 e2
  exact e1.trans e2
end TotallyRealModularity
end
end
