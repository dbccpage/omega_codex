import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.PotentialModularity
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.WeilGroupMonotonicity
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.CongruentSumCuspidal
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicTensorProduct (cf satI und fd)
open TotallyRealModularity (pl sE SphericalWithParameterAt IsEllipticCurveGaloisRep HeckePolynomialOfCurve sI hs)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.BaseChangeFrobenius
variable {l : ℕ} [Fact l.Prime]

theorem hom_one {K : Fld} {R : Rep 2 (Ol l)} (hR : IsHom (Gal K) R) : R 1 = 1 := by
  have := hR 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact mul_left_cancel (a := R 1) (by rw [mul_one]; exact this.symm)

theorem hom_inv_pow {K : Fld} {R : Rep 2 (Ol l)} (hR : IsHom (Gal K) R) {ψ : G} (hψ : ψ ∈ Gal K) (f : ℕ) :
    R (ψ⁻¹ ^ f) = R ψ⁻¹ ^ f := by
  induction f with
  | zero => simpa using hom_one hR
  | succ n ih => rw [pow_succ, hR _ (pow_mem (inv_mem hψ) n) _ (inv_mem hψ), ih, pow_succ]

theorem poly (a q : ℤ) (f : ℕ) {A B : ℂ} (h1 : A + B = a) (h2 : A * B = q) :
    (X ^ 2 - C ((TotallyRealModularity.FrobeniusRootsBaseChange.lu a q f : ℤ) : ℂ) * X + C ((q : ℂ) ^ f) : ℂ[X]) = (X - C (A ^ f)) * (X - C (B ^ f)) := by
  rw [← TotallyRealModularity.FrobeniusRootsBaseChange.pow_add_pow_eq_lucas h1 h2 f, ← h2, mul_pow]
  simp only [map_add, map_mul]
  ring

theorem frob_pow_eq {K F : Fld} [NumberField K] [NumberField F] (hKF : K ≤ F) {R : Rep 2 (Ol l)}
    (hR : IsHom (Gal K) R) {P : Ideal Zb} [P.IsMaximal] (un : Unram K P R) {φ ψ : G} {f : ℕ}
    (hψ : IsFrob K P ψ) (hφ : IsFrob F P φ) (qf : GaloisComparison.qq F P = GaloisComparison.qq K P ^ f) : R φ⁻¹ = R ψ⁻¹ ^ f := by
  have dg : WeilDeligneTheory.IsDeg K P φ f := TotallyRealModularity.FrobeniusRootsBaseChange.isDeg_of (Gal_anti hKF hφ.1) fun x => by rw [← qf]; exact hφ.2 x
  have ii := (WeilDeligneTheory.isDeg_iff hψ).1 dg
  rw [zpow_natCast] at ii
  have e0 : φ⁻¹ = ((ψ ^ f)⁻¹ * φ)⁻¹ * ψ⁻¹ ^ f := by group
  rw [e0, hR _ (inv_mem ii.2) _ (pow_mem (inv_mem hψ.1) f), un _ (inv_mem ii), one_mul, hom_inv_pow hR hψ.1]
end ModularityOverCMFields.BaseChangeFrobenius

namespace ModularityOverCMFields.BaseChangeFrobenius
variable {l : ℕ} [Fact l.Prime]
theorem frobenius_satake_baseChange {K F : Fld} [NumberField K] [NumberField F] (hKF : K ≤ F) (ι : Ql l ≃+* ℂ)
    (W : WeierstrassCurve K) (π : Cusp K (Fin 2)) (A : AutomorphicTensorProduct.Isob F) (R : Rep 2 (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hG : TotallyRealModularity.Good W (pl K P hP)) (hM : SphericalWithParameterAt K (sE W) π P hP) (hER : IsEllipticCurveGaloisRep W R)
    (hw : satI A (PolarisedDeformation.pt F P hP).v =
      (satI {cf π two_pos} (und hKF (PolarisedDeformation.pt F P hP).v)).map (· ^ fd hKF (PolarisedDeformation.pt F P hP).v)) :
    PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι F P R (hs (GaloisComparison.qq F P) (sI A P hP)) := by
  have := hP
  set w := (PolarisedDeformation.pt F P hP).v with hw'
  set f := fd hKF w with hf
  have ou : P.under (𝓞 K) = (und hKF w).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under (PolarisedDeformation.pt F P hP).ov
  have hu : (PolarisedDeformation.pt K P hP).v = und hKF w :=
    IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt K P hP).ov.symm.trans ou)
  have qF : GaloisComparison.qq F P = Ideal.absNorm w.asIdeal := TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ ⟨hP, (PolarisedDeformation.pt F P hP).ov⟩
  have qK : GaloisComparison.qq K P = Ideal.absNorm (und hKF w).asIdeal := TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ ⟨hP, ou⟩
  have qf : GaloisComparison.qq F P = GaloisComparison.qq K P ^ f := by rw [qF, qK]; exact (AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow hKF w).1
  have qv : TotallyRealModularity.q (pl K P hP) = GaloisComparison.qq K P := by rw [qK]; simp only [pl, hu]; rfl
  obtain ⟨un, fr⟩ := hER.2 P hP hl hG
  refine ⟨fun g hg => un g ⟨hg.1, Gal_anti hKF hg.2⟩, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob (PolarisedDeformation.pt K P hP)
  change IsFrob K P ψ at hψ
  have e1 := frob_pow_eq hKF hER.1.1 un hψ hφ qf
  set M := (R ψ⁻¹).val with hM'
  have cM := fr ψ hψ
  rw [Matrix.charpoly_fin_two] at cM
  have tM : M.trace = ((TotallyRealModularity.a W (pl K P hP) : ℤ) : Ol l) := by
    have := congrArg (fun p => p.coeff 1) cM
    simpa [HeckePolynomialOfCurve, Polynomial.coeff_X, Polynomial.coeff_C] using this
  have dM : M.det = ((GaloisComparison.qq K P : ℤ) : Ol l) := by
    have := congrArg (fun p => p.coeff 0) cM
    simpa [HeckePolynomialOfCurve, Polynomial.coeff_X, Polynomial.coeff_C] using this
  have key : (gen R φ⁻¹).val = (M ^ f).map (algebraMap (Ol l) (Ql l)) := by
    simp [gen, e1, M, Matrix.map_pow]
  rw [key, Matrix.charpoly_map, Polynomial.map_map, Matrix.charpoly_fin_two, TotallyRealModularity.FrobeniusRootsBaseChange.trace_pow_eq_lucas M tM dM f,
    Matrix.det_pow, dM]
  have sI' : sI A P hP = (sE W (pl K P hP)).map (· ^ f) := by
    show satI A w = _
    rw [hw, TotallyRealModularity.Bx.satI_singleton₂, ← hu, hM.2]
  obtain ⟨α, β, s1, s2, e⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_roots_eq_pair ((TotallyRealModularity.a W (pl K P hP) : ℂ) / (√(TotallyRealModularity.q (pl K P hP)) : ℝ))
  have eS : sE W (pl K P hP) = {α, β} := e
  rw [sI', eS, qv] at *
  have q0 : (√(GaloisComparison.qq K P : ℝ)) ≠ 0 := by
    have := (AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow hKF w).2
    rw [← qK] at this
    exact (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < GaloisComparison.qq K P))).ne'
  have q0' : ((√(GaloisComparison.qq K P : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast q0
  have sq : ((√(GaloisComparison.qq K P : ℝ) : ℝ) : ℂ) ^ 2 = GaloisComparison.qq K P := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have l1 : (√(GaloisComparison.qq K P : ℝ) : ℝ) * α + (√(GaloisComparison.qq K P : ℝ) : ℝ) * β = ((TotallyRealModularity.a W (pl K P hP) : ℤ) : ℂ) := by
    rw [← mul_add, s1]; field_simp
  have l2 : ((√(GaloisComparison.qq K P : ℝ) : ℝ) * α) * ((√(GaloisComparison.qq K P : ℝ) : ℝ) * β) = ((GaloisComparison.qq K P : ℤ) : ℂ) := by
    rw [mul_mul_mul_comm, s2, mul_one, ← pow_two, sq]; simp
  have rq : ((√(GaloisComparison.qq F P : ℝ) : ℝ) : ℂ) = ((√(GaloisComparison.qq K P : ℝ) : ℝ) : ℂ) ^ f := by
    rw [qf, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
    simp [Real.sqrt_eq_rpow]
  have := poly _ _ f l1 l2
  simp only [hs, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, rq, ← mul_pow]
  rw [← this]
  simp
end ModularityOverCMFields.BaseChangeFrobenius
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (cf satI und fd)
open TotallyRealModularity (pl sE SphericalWithParameterAt IsEllipticCurveGaloisRep hs sI)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.BaseChangeFrobenius
variable {l : ℕ} [Fact l.Prime]

theorem hp2_eq {F : Fld} [NumberField F] (π' : Cusp F (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) :
    hs (GaloisComparison.qq F P) (sI {cf π' two_pos} P hP) = TotallyRealModularity.hp2 π' P hP := by
  exact congrArg (fun s : Multiset ℂ => (s.map fun α : ℂ => X - C (((√(GaloisComparison.qq F P) : ℝ) : ℂ) * α)).prod)
    (TotallyRealModularity.Bx.satI_singleton₂ π' two_pos (PolarisedDeformation.pt F P hP).v)

theorem cg_at {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π' : Cusp F (Fin 2)) (P : Ideal Zb)
    (hP : P.IsMaximal) (h : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι F P R (TotallyRealModularity.hp2 π' P hP)) (φ : G) (hφ : IsFrob F P φ) :
    ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = TotallyRealModularity.hp2 π' P hP ∧
      H.map (IsLocalRing.residue (Ol l)) = (red R φ⁻¹).val.charpoly :=
  ⟨(R φ⁻¹).val.charpoly, by rw [← h.2 φ hφ]; simp [gen, Matrix.charpoly_map, Polynomial.map_map],
    by simp [red, Matrix.charpoly_map]⟩
end ModularityOverCMFields.BaseChangeFrobenius

namespace ModularityOverCMFields
theorem Z.baseChangeCMReduction_of_In (I : AutomorphicTensorProduct.In) : Z.BaseChangeCMReduction := by
  intro hB hX hT hC hCC h0 hW hE hA hL l _ K F _ _ _ _ ι W _ π R U N₀ hKF w0 hMt hKl hER hIrr hU hUN ⟨B₀, hB₀⟩
  have u₀ : AutomorphicTensorProduct.Unit {cf π two_pos} := fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact w0.1
  obtain ⟨A, uA, wb⟩ := hB K F hKF (.inr ‹_›) (.inr ‹_›) _ u₀
  have r₀ : AutomorphicTensorProduct.rank {cf π two_pos} = 2 := by
    rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]
  have sU : ∀ᶠ v in cofinite, (π.loc (AutomorphicTensorProduct.und hKF v)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have : Infinite (AutomorphicTensorProduct.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, e, s, s₀⟩ := (wb.and ((PolarisedDeformation.mm2.sph_ae' A).and sU)).exists
  have rA : AutomorphicTensorProduct.rank A = 2 := by
    have a := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I s
    have b := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I (A := {cf π two_pos}) (v := AutomorphicTensorProduct.und hKF v) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s₀)
    rw [e, Multiset.card_map, b, r₀] at a
    exact a.symm
  have pr : ∀ᶠ v in cofinite, (satI A v).prod = 1 := (wb.and sU).mono fun v ⟨e, s⟩ => by
    have p : (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und hKF v))).prod = 1 := TotallyRealModularity.IwahoriLevelLocal.sat_prod π w0.2.2 _ s
    rw [e, TotallyRealModularity.Bx.satI_singleton₂, Multiset.prod_map_pow, Multiset.map_id', p, one_pow]
  have c₀ : ∀ w', TotallyRealFunctoriality.coI {cf π two_pos} w' = {(1, 0), (-1, 0)} := fun w' => by simpa [TotallyRealFunctoriality.coI] using w0.2.1 w'
  have cA := h0 F A uA rA pr ((hW K F hKF _ A u₀ uA).1 wb fun w' x hx => by
    rw [c₀] at hx
    simpa using hx)
  obtain ⟨Bw, hBw⟩ := LocalLanglandsCorrespondence.pg.off_of_ev wb
  set B : Finset ℕ := B₀ ∪ Bw ∪ {l} with hBdef
  have loc1 : ∀ P hP, Off B P → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι F P R (hs (GaloisComparison.qq F P) (sI A P hP)) := fun P hP o => by
    have o₀ : Off B₀ P := fun p hp => o p (by simp [B, hp])
    have ow : Off Bw P := fun p hp => o p (by simp [B, hp])
    have hl : (l : Zb) ∉ P := o l (by simp [B]) Fact.out
    have nU : P ∉ U := fun m => hB₀ P m o₀
    have g2 := hU P hP nU
    obtain ⟨hP', hG⟩ := g2 1 (one_mem _)
    simp only [one_smul] at hG
    exact BaseChangeFrobenius.frobenius_satake_baseChange hKF ι W π A R P hP hl hG (hMt P hP g2) hER (hBw P hP ow)
  have iR : IsRep (Gal F) R := ⟨fun a ha b hb => hER.1.1 a (Gal_anti hKF ha) b (Gal_anti hKF hb),
    hER.1.2.mono fun x hx => Gal_anti hKF hx⟩
  obtain ⟨π', rfl⟩ := hC l F ι A R uA rA cA iR hIrr ⟨B, fun P hP o _ => loc1 P hP o⟩
  have uπ : π'.Unitary := uA _ (Multiset.mem_singleton_self _)
  have parC : ∀ w, π'.parC w = {(1, 0), (-1, 0)} := fun w => by simpa [TotallyRealFunctoriality.coI] using cA w
  have prπ : ∀ᶠ v in cofinite, (RamanujanSelberg.satR π' v).prod = 1 := pr.mono fun v h => by rwa [TotallyRealModularity.Bx.satI_singleton₂] at h
  have cc : π'.IsCC (Hecke.one F) := hCC F 2 π' two_pos uπ prπ
  have w0' : W0 π' := ⟨uπ, parC, cc⟩
  have rw' := (hX K F hKF (.inr ‹_›) (.inr ‹_›) _ _ u₀ uA).1 wb
  have last : ∀ P hP, ∀ g ∈ WeilDeligneTheory.WW F P, g ∈ WeilDeligneTheory.WW K P ∧ Z.tr π' P hP g = Z.tr π P hP g := fun P hP g hg => by
    refine ⟨SolubleTowers.WeilGroupMonotonicity.weilGroup_anti hKF P hg, ?_⟩
    have := congrFun (rw' P hP) g
    have e2 : WeilDeligneTheory.restrictConjCharacter (PolarisedDeformation.pt F P hP).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) {cf π two_pos}) g =
        LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) {cf π two_pos} g := by
      have hg' : g ∈ (PolarisedDeformation.pt F P hP).W := hg
      simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, hg']
    exact this.trans e2
  have sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → PolarisedDeformation.Sph π' P := fun P hP nU => by
    obtain ⟨hP', s⟩ := (hMt P hP (hU P hP nU)).1
    have x := (hE K F hKF _ _ u₀ uA r₀ wb P hP).1 (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s)
    exact ⟨hP, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 x⟩
  have iw : ∀ P ∈ U, PolarisedDeformation.HasIwahoriFixedVector π' P := fun P hPU => by
    obtain ⟨hP, hIN⟩ := hUN P hPU
    exact (hL F π' w0' P hP fun τ hτ => by
      have hτW : τ ∈ WeilDeligneTheory.WW F P := ((hA F π' cc).1 P hP).2.2.2 hτ
      rw [(last P hP τ hτW).2]
      exact hKl P hP τ ⟨hτ.1, Gal_anti hKF hτ.2⟩ (hIN hτ)).1
  refine ⟨π', B, ⟨w0', sph, iw⟩, fun P hP c φ hφ => ?_, last⟩
  have h := loc1 P hP c.1
  rw [BaseChangeFrobenius.hp2_eq] at h
  exact BaseChangeFrobenius.cg_at ι R π' P hP h φ hφ
end ModularityOverCMFields
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicTensorProduct (cf satI und fd)
open TotallyRealModularity (pl sI hs)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CuspidalCongruenceTransfer
variable {l : ℕ} [Fact l.Prime]

def lr {S : Type} [CommRing S] (a d : S) : ℕ → S
  | 0 => 2
  | 1 => a
  | n + 2 => a * lr a d (n + 1) - d * lr a d n

lemma lr_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (a d : S) (n : ℕ) :
    f (lr a d n) = lr (f a) (f d) n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [lr] using map_ofNat f 2
  | one => simp [lr]
  | more n i1 i2 => simp [lr, i1, i2]

lemma lr_root {S : Type} [CommRing S] (A B : S) (n : ℕ) : A ^ n + B ^ n = lr (A + B) (A * B) n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lr]
  | one => simp [lr]
  | more n i1 i2 =>
    simp only [lr, ← i1, ← i2]
    ring

lemma lr_mat {S : Type} [CommRing S] (M : Matrix (Fin 2) (Fin 2) S) (n : ℕ) :
    (M ^ n).trace = lr M.trace M.det n := by
  have ch : M * M = M.trace • M - M.det • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  induction n using Nat.twoStepInduction with
  | zero => simp [lr, Matrix.trace_one]
  | one => simp [lr]
  | more n i1 i2 =>
    have e : M ^ (n + 2) = M.trace • M ^ (n + 1) - M.det • M ^ n := by
      rw [pow_add, pow_two, ch, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, pow_succ]
    rw [e, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, i1, i2]
    simp [lr]

lemma hs_two (q : ℕ) (a b : ℂ) : hs q {a, b} =
    X ^ 2 - C (((√(q : ℝ) : ℝ) : ℂ) * a + ((√(q : ℝ) : ℝ) : ℂ) * b) * X +
      C (((√(q : ℝ) : ℝ) : ℂ) * a * (((√(q : ℝ) : ℝ) : ℂ) * b)) := by
  simp only [hs, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, map_add, map_mul]
  ring

lemma sqrt_pow' (q f : ℕ) : (√((q ^ f : ℕ) : ℝ) : ℝ) = (√(q : ℝ)) ^ f := by
  rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
    Real.rpow_mul (by positivity), Real.rpow_natCast]
  simp [Real.sqrt_eq_rpow]

theorem cg_pow (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} {q f : ℕ} {a b : ℂ} {φ ψ : G}
    (hc : ReducesToResidualCharpoly ι R (hs q {a, b}) ψ)
    (e : (red R φ⁻¹).val = (red R ψ⁻¹).val ^ f) : ReducesToResidualCharpoly ι R (hs (q ^ f) {a ^ f, b ^ f}) φ := by
  obtain ⟨H, h1, h2⟩ := hc
  set θ : Ol l →+* ℂ := ι.toRingHom.comp (algebraMap (Ol l) (Ql l)) with hθ
  have h1' : H.map θ = hs q {a, b} := by rw [← h1, Polynomial.map_map]
  set A := ((√(q : ℝ) : ℝ) : ℂ) * a with hA
  set B := ((√(q : ℝ) : ℝ) : ℂ) * b with hB
  have c1 : θ (-H.coeff 1) = A + B := by
    have := congrArg (fun p => p.coeff 1) h1'
    simp only [Polynomial.coeff_map, TotallyRealModularity.ChebotarevDegreeOne₃.hs_coeff] at this
    rw [map_neg, this, neg_neg]
  have c0 : θ (H.coeff 0) = A * B := by
    have := congrArg (fun p => p.coeff 0) h1'
    simp only [Polynomial.coeff_map, hs_two] at this
    rw [this]
    simp [Polynomial.coeff_X, Polynomial.coeff_C, ← hA, ← hB]
  set N := (red R ψ⁻¹).val with hN
  have n1 : IsLocalRing.residue (Ol l) (-H.coeff 1) = N.trace := by
    have := congrArg (fun p => p.coeff 1) h2
    simp only [Polynomial.coeff_map, Matrix.charpoly_fin_two] at this
    rw [map_neg, this]
    simp [Polynomial.coeff_C]
  have n0 : IsLocalRing.residue (Ol l) (H.coeff 0) = N.det := by
    have := congrArg (fun p => p.coeff 0) h2
    simp only [Polynomial.coeff_map, Matrix.charpoly_fin_two] at this
    rw [this]
    simp [Polynomial.coeff_X, Polynomial.coeff_C]
  refine ⟨X ^ 2 - C (lr (-H.coeff 1) (H.coeff 0) f) * X + C (H.coeff 0 ^ f), ?_, ?_⟩
  · rw [Polynomial.map_map]
    change Polynomial.map θ _ = _
    have rq : ((√((q ^ f : ℕ) : ℝ) : ℝ) : ℂ) = ((√(q : ℝ) : ℝ) : ℂ) ^ f := by
      rw [sqrt_pow']; simp
    have e1 : θ (lr (-H.coeff 1) (H.coeff 0) f) = A ^ f + B ^ f := by rw [lr_map, c1, c0, ← lr_root]
    have e2 : θ (H.coeff 0 ^ f) = A ^ f * B ^ f := by rw [map_pow, c0, mul_pow]
    rw [hs_two, rq, ← mul_pow, ← mul_pow, ← hA, ← hB]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, e1, e2]
  · rw [e, Matrix.charpoly_fin_two, lr_mat, Matrix.det_pow, ← n1, ← n0, ← lr_map]
    simp

lemma hom_one' {A : Type} [CommRing A] {K : Fld} {r : Rep 2 A} (hR : IsHom (Gal K) r) : r 1 = 1 := by
  have := hR 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact mul_left_cancel (a := r 1) (by rw [mul_one]; exact this.symm)

lemma hom_inv_pow' {A : Type} [CommRing A] {K : Fld} {r : Rep 2 A} (hR : IsHom (Gal K) r) {ψ : G}
    (hψ : ψ ∈ Gal K) (f : ℕ) : r (ψ⁻¹ ^ f) = r ψ⁻¹ ^ f := by
  induction f with
  | zero => simpa using hom_one' hR
  | succ n ih => rw [pow_succ, hR _ (pow_mem (inv_mem hψ) n) _ (inv_mem hψ), ih, pow_succ]

theorem frob_pow_red {A : Type} [CommRing A] {K F : Fld} [NumberField K] [NumberField F] (hKF : K ≤ F) {r : Rep 2 A}
    (hR : IsHom (Gal K) r) {P : Ideal Zb} [P.IsMaximal] (un : Unram K P r) {φ ψ : G} {f : ℕ}
    (hψ : IsFrob K P ψ) (hφ : IsFrob F P φ) (qf : GaloisComparison.qq F P = GaloisComparison.qq K P ^ f) : r φ⁻¹ = r ψ⁻¹ ^ f := by
  have dg : WeilDeligneTheory.IsDeg K P φ f := TotallyRealModularity.FrobeniusRootsBaseChange.isDeg_of (Gal_anti hKF hφ.1) fun x => by rw [← qf]; exact hφ.2 x
  have ii := (WeilDeligneTheory.isDeg_iff hψ).1 dg
  rw [zpow_natCast] at ii
  have e0 : φ⁻¹ = ((ψ ^ f)⁻¹ * φ)⁻¹ * ψ⁻¹ ^ f := by group
  rw [e0, hR _ (inv_mem ii.2) _ (pow_mem (inv_mem hψ.1) f), un _ (inv_mem ii), one_mul, hom_inv_pow' hR hψ.1]

theorem frob_cg {K F : Fld} [NumberField K] [NumberField F] (I : AutomorphicTensorProduct.In) (hKF : K ≤ F) (ι : Ql l ≃+* ℂ)
    (R : Rep 2 (Ol l)) (π : Cusp K (Fin 2)) (A : AutomorphicTensorProduct.Isob F) (P : Ideal Zb) (hP : P.IsMaximal) (sp : PolarisedDeformation.Sph π P)
    (hom : IsHom (Gal K) (red R)) (un : Unram K P (red R))
    (hw : satI A (PolarisedDeformation.pt F P hP).v =
      (satI {cf π two_pos} (und hKF (PolarisedDeformation.pt F P hP).v)).map (· ^ fd hKF (PolarisedDeformation.pt F P hP).v))
    (hc : ∀ ψ, IsFrob K P ψ → ReducesToResidualCharpoly ι R (TotallyRealModularity.hp2 π P hP) ψ) (φ : G) (hφ : IsFrob F P φ) :
    ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq F P) (sI A P hP)) φ := by
  have := hP
  set w := (PolarisedDeformation.pt F P hP).v with hw'
  set f := fd hKF w with hf
  have ou : P.under (𝓞 K) = (und hKF w).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under (PolarisedDeformation.pt F P hP).ov
  have hu : (PolarisedDeformation.pt K P hP).v = und hKF w :=
    IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt K P hP).ov.symm.trans ou)
  have qF : GaloisComparison.qq F P = Ideal.absNorm w.asIdeal := TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ ⟨hP, (PolarisedDeformation.pt F P hP).ov⟩
  have qK : GaloisComparison.qq K P = Ideal.absNorm (und hKF w).asIdeal := TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ ⟨hP, ou⟩
  have qf : GaloisComparison.qq F P = GaloisComparison.qq K P ^ f := by rw [qF, qK]; exact (AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow hKF w).1
  obtain ⟨ψ, hψ⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob (PolarisedDeformation.pt K P hP)
  change IsFrob K P ψ at hψ
  have e1 := frob_pow_red hKF hom un hψ hφ qf
  obtain ⟨hP', s⟩ := sp
  have cd : Multiset.card (sI {cf π two_pos} P hP) = 2 := by
    have := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I (A := {cf π two_pos}) (v := (PolarisedDeformation.pt K P hP).v) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s)
    rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton] at this
    exact this
  obtain ⟨a, b, eS⟩ := Multiset.card_eq_two.1 cd
  have sI' : sI A P hP = {a ^ f, b ^ f} := by
    have e2 : satI A w = (sI {cf π two_pos} P hP).map (· ^ f) := by
      rw [hw, ← hu]; rfl
    change satI A w = _
    rw [e2, eS]
    simp
  have c := hc ψ hψ
  rw [← BaseChangeFrobenius.hp2_eq, eS] at c
  rw [sI', qf]
  exact cg_pow ι c (by rw [e1, Units.val_pow_eq_pow_val])
end ModularityOverCMFields.CuspidalCongruenceTransfer
end
end
