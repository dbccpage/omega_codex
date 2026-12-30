import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.GluingIsomorphisms
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.TwoFieldGluing
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {R : Rep 2 (Ol l)} {ι : Ql l ≃+* ℂ}

def sR (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (R : Rep 2 (Ol l)) (v : Pl F) : Multiset ℂ :=
  ((gen R (Classical.epsilon (IsFrob F (WeilDeligneTheory.ptV F v).P))⁻¹).val.charpoly.map ι.toRingHom).roots.map
    fun z => z / ((√(q v) : ℝ) : ℂ)

lemma hs_roots {Q : ℕ} (hQ : 0 < Q) {f : ℂ[X]} (hf : f.Monic) :
    hs Q (f.roots.map fun z => z / ((√Q : ℝ) : ℂ)) = f := by
  have s0 := ModularityQuadraticParameters.sqrt_ne hQ
  have e := (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
  have c : ((fun α : ℂ => X - C (((√Q : ℝ) : ℂ) * α)) ∘ fun z : ℂ => z / ((√Q : ℝ) : ℂ)) = fun z => X - C z :=
    funext fun z => by simp only [Function.comp]; rw [mul_div_cancel₀ z s0]
  rw [hs, Multiset.map_map, c]
  exact e.symm

theorem charpoly_frobenius_eq_of_same_place (hR : IsHom (Gal F) R) {P Q : Ideal Zb} (hQ : Q.IsMaximal) (s : Same F P Q) (u : Unram F Q R) {φ ψ : G}
    (hφ : IsFrob F P φ) (hψ : IsFrob F Q ψ) : (gen R φ⁻¹).val.charpoly = (gen R ψ⁻¹).val.charpoly := by
  obtain ⟨x, hx, rfl⟩ := s
  have := hQ
  have f' : IsFrob F (x • P) (x * φ * x⁻¹) := by simpa using ClassFieldsTheory.A.frob_conj hφ (inv_mem hx)
  have i := ClassFieldsTheory.A.frob_eq f' hψ
  have hA := UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hR
  have m : x * φ * x⁻¹ ∈ Gal F := f'.1
  have ri : gen R ((x * φ * x⁻¹)⁻¹ * ψ) = 1 := by
    have := u _ (Subgroup.mem_inf.2 ⟨i, mul_mem (inv_mem m) hψ.1⟩)
    show Matrix.GeneralLinearGroup.map _ _ = 1
    rw [this, map_one]
  have e : gen R ψ = gen R (x * φ * x⁻¹) := by
    have : ψ = (x * φ * x⁻¹) * ((x * φ * x⁻¹)⁻¹ * ψ) := by group
    rw [this, hA _ m _ (mul_mem (inv_mem m) hψ.1), ri, mul_one]
  have e2 : gen R ψ⁻¹ = gen R x * gen R φ⁻¹ * (gen R x)⁻¹ := by
    rw [hA.inv hψ.1, e, hA _ (mul_mem hx hφ.1) _ (inv_mem hx), hA _ hx _ hφ.1, hA.inv hx, hA.inv hφ.1]
    group
  rw [e2, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem fr_sR (hR : IsHom (Gal F) R) {P : Ideal Zb} (hP : P.IsMaximal) (u : Unram F P R) :
    UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (sR ι F R (pl F P hP))) := by
  refine ⟨u, fun φ hφ => ?_⟩
  have hQ := (WeilDeligneTheory.ptV F (pl F P hP)).max
  have := hQ
  have sm : Same F (WeilDeligneTheory.ptV F (pl F P hP)).P P :=
    (Se.place_eq_iff_same hQ hP).1 (IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV F (pl F P hP)).ov)
  have f0 : IsFrob F (WeilDeligneTheory.ptV F (pl F P hP)).P (Classical.epsilon (IsFrob F (WeilDeligneTheory.ptV F (pl F P hP)).P)) :=
    Classical.epsilon_spec (WeilDeligneTheory.ex_frob F _)
  rw [sR, ModularityQuadraticParameters.q_pl_eq_qq, charpoly_frobenius_eq_of_same_place hR hP sm u f0 hφ]
  exact (hs_roots (ModularityQuadraticParameters.residueNorm_pos P hP) ((Matrix.charpoly_monic _).map _)).symm

theorem sphericalWithParameterAt_of_frobH {K₀ : Fld} [NumberField K₀] (hF : F ≤ K₀) {P : Ideal Zb} (hP : P.IsMaximal) (hd : loc F P ≤ Gal K₀)
    {s : Pl F → Multiset ℂ} {π : Cusp K₀ (Fin 2)} (hS : Sph π P) (h₀ : UnramifiedWithFrobeniusCharpoly ι K₀ P R (hp2 π P hP))
    (hf : UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (s (pl F P hP)))) : SphericalWithParameterAt F s π P hP := by
  refine ⟨hS, ?_⟩
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hq : qq K₀ P = qq F P := PolarisedDeformation.mh1.residueCard_eq_of_split₂ hF hP hd
  have hK : IsFrob K₀ P φ := ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff hF hP hd).2 φ).2 hφ
  have h1 := h₀.2 φ hK
  rw [hf.2 φ hφ] at h1
  have h2 : hp2 π P hP = hs (qq F P) (AutomorphicTensorProduct.sat (π.loc (pt K₀ P hP).v)) := by rw [← hq]; rfl
  rw [h2] at h1
  exact (ModularityQuadraticParameters.hs_inj (ModularityQuadraticParameters.residueNorm_pos P hP) h1).symm

theorem prod_one' (det : ∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (h : IsFrob F P φ) {s : Multiset ℂ} (c : s.card = 2)
    (e : (gen R φ⁻¹).val.charpoly.map ι.toRingHom = hs (qq F P) s) : s.prod = 1 := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 c
  have d := det _ (inv_mem h.1)
  have e1 := LocalLiftingRing.B.eps_mul (l := l) φ φ⁻¹
  rw [mul_inv_cancel, LocalLiftingRing.B.eps_one, LocalLiftingRing.B.eps_frob hP hl h] at e1
  have d' : (gen R φ⁻¹).val.det = qq F P := by linear_combination (qq F P : Ql l) * d + (gen R φ⁻¹).val.det * e1
  have := congrArg (coeff · 0) e
  have sq : ((√(qq F P) : ℝ) : ℂ) * (√(qq F P) : ℝ) = qq F P := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have q0 : (qq F P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ F P)).ne'
  simp [Matrix.charpoly_fin_two, d', hs] at this
  refine mul_left_cancel₀ q0 ?_
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination -this - a * b * sq

theorem iso_on {k : Fld} [NumberField k] {r r' : Rep 2 (Ol l)} (h : IsRep (Gal k) r) (h' : IsRep (Gal k) r')
    (i : Irr (Gal k) (red r)) (B : Finset ℕ)
    (e : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Dec P ≤ Gal k → ∀ φ, IsFrob k P φ →
      (gen r φ⁻¹).val.charpoly = (gen r' φ⁻¹).val.charpoly) : Iso (Gal k) (gen r) (gen r') := by
  have ig := TensorProductLifting.irr_gen i
  have t := fun g (hg : g ∈ Gal k) => UnitarySimilitudeShimura.FromSplitPrimes.tr_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) h h' B e hg
  have ig' := irr_of_tr (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen h.1) (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen h'.1) ig t
  exact UnitarySimilitudeShimura.FromSplitPrimes.iso_tr h.1 h'.1 (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ ig) (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ ig') t

theorem galOver_sup_imaginaryQuadratic {K E : Fld} (g : GalOver F K) (hE : ImaginaryQuadratic E) : GalOver F (K ⊔ E) :=
  ⟨g.1.trans le_sup_left, fun x hx h hh => by
    obtain ⟨a, b⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨g.2 x hx h a, by simpa using hE.conj x⁻¹ b⟩⟩
end TotallyRealModularity.TwoFieldGluing
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.TwoFieldGluing
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {R : Rep 2 (Ol l)} {ι : Ql l ≃+* ℂ}

theorem exists_weightTwoMatchingOverCM (hB : BcX) (hU : CuspCM) {K₀ E₀ K' : Fld} [NumberField K₀] [IsTotallyReal K₀] [NumberField K']
    [IsCMField K'] (hF : F ≤ K₀) (h : K₀ ⊔ E₀ ≤ K') {s : Pl F → Multiset ℂ} {π₀ : Cusp K₀ (Fin 2)} (w : QuaternionJacquetLanglands.IsWeightTwo π₀)
    (hR : IsRep (Gal F) R) (hi : Irr (Gal K') (red R)) {S : Finset ℕ}
    (fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (s (pl F P hP)))) (a : AtS ι E₀ π₀ R) :
    ∃ π' : Cusp K' (Fin 2), WeightTwoMatchingOverCM F s π' := by
  obtain ⟨B, hB'⟩ := a
  have h₀ : K₀ ≤ K' := le_sup_left.trans h
  obtain ⟨π', w', -⟩ := PotentialModularityFields₂.exW hB hU hF h₀ w ι hR hi fr (B := B ∪ S) fun P hP o d => by
    obtain ⟨sp, f⟩ := hB' P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o) (d.trans (Gal_anti (le_sup_right.trans h)))
    exact sphericalWithParameterAt_of_frobH hF hP (inf_le_left.trans (d.trans (Gal_anti h₀))) sp f (fr P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o))
  exact ⟨π', w'⟩

theorem match_of {L : Fld} [NumberField L] (gL : GalOver F L) {s : Pl F → Multiset ℂ} {π : Cusp L (Fin 2)}
    {ρ : Cusp F (Fin 2)} (w : AlmostAllDegreeOnePlaces L (SphericalWithParameterAt F s π))
    (ex : ∀ P hP, (∀ x ∈ Gal F, loc F (x • P) ≤ Gal L ∧ Sph π (x • P)) →
      Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) = AutomorphicTensorProduct.sat (π.loc (pt L P hP).v)) :
    AlmostAllDegreeOnePlaces L fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) = s (pl F P hP) := by
  obtain ⟨B, hB⟩ := w
  refine ⟨B, fun P hP o d => ?_⟩
  have hx : ∀ x ∈ Gal F, Dec (x • P) ≤ Gal L := fun x hx g hg => by
    simpa [mul_assoc] using gL.2 x hx _ (d (mem_Dec_smul.1 hg))
  obtain ⟨b, c⟩ := ex P hP fun x m => ⟨inf_le_left.trans (hx x m),
    (hB (x • P) (PairingOfInductions.max_smul x hP) (fun p a b => ModularityQuadraticParameters.nat_smul m (o p a b)) (hx x m)).1⟩
  exact ⟨b, c.trans (hB P hP o d).2⟩

theorem common [IsTotallyReal F] (hA : TotallyRealFunctoriality.WeakInductionRealOrCM) (hP : Pair) (hM : Mem) (hE : ExactnessAtSplitPlacesAndInfinity) {L₁ L₂ : Fld} [NumberField L₁]
    [IsCMField L₁] [NumberField L₂] [IsCMField L₂] [NumberField (L₁ ⊔ L₂ : Fld)] [IsCMField (L₁ ⊔ L₂ : Fld)]
    (g₁ : GalOver F L₁) (g₂ : GalOver F L₂) (dj : LinearlyDisjointFromGalois F L₂ L₁) {s : Pl F → Multiset ℂ} {π₁ : Cusp L₁ (Fin 2)}
    {π₂ : Cusp L₂ (Fin 2)} {π : Cusp (L₁ ⊔ L₂ : Fld) (Fin 2)} (w₁ : WeightTwoMatchingOverCM F s π₁) (w₂ : WeightTwoMatchingOverCM F s π₂) (w : WeightTwoMatchingOverCM F s π) :
    ∃ ρ : Cusp F (Fin 2), QuaternionJacquetLanglands.IsWeightTwo ρ ∧ ρ.Unitary ∧
      (AlmostAllDegreeOnePlaces L₁ fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) = s (pl F P hP)) ∧
      AlmostAllDegreeOnePlaces L₂ fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) = s (pl F P hP) := by
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inl inferInstance
  obtain ⟨A₁, u₁, a₁⟩ := hA F L₁ g₁.1 tF (Or.inr inferInstance) {cf π₁ two_pos} (PairingOfInductions.unit_s w₁.1)
  obtain ⟨A₂, u₂, a₂⟩ := hA F L₂ g₂.1 tF (Or.inr inferInstance) {cf π₂ two_pos} (PairingOfInductions.unit_s w₂.1)
  obtain ⟨c, e₁, e₂⟩ := exists_count_eq_one_of_ipI_eq_one (hP F L₁ L₂ _ s g₁ g₂ π₁ π₂ π A₁ A₂ rfl dj w₁ w₂ w u₁ u₂ a₁ a₂)
  have m₁ : c ∈ A₁ := Multiset.count_pos.1 (by omega)
  have m₂ : c ∈ A₂ := Multiset.count_pos.1 (by omega)
  obtain ⟨ρ, rfl, wρ, x₂⟩ := hE F L₂ g₂ π₂ A₂ c w₂.1 u₂ a₂ m₂ (hM F L₂ s g₂ π₂ A₂ c w₂ u₂ a₂ e₂) w₂.2.2.1
  obtain ⟨ρ', e, -, x₁⟩ := hE F L₁ g₁ π₁ A₁ _ w₁.1 u₁ a₁ m₁ (hM F L₁ s g₁ π₁ A₁ _ w₁ u₁ a₁ e₁) w₁.2.2.1
  obtain rfl := PairingOfInductions.cf_injective_rank_two e
  exact ⟨ρ, wρ, u₁ _ m₁, match_of g₁ w₁.2.2.2 x₁, match_of g₂ w₂.2.2.2 x₂⟩

theorem iso_L {L : Fld} [NumberField L] (h : F ≤ L) {R' : Rep 2 (Ol l)} {ρ : Cusp F (Fin 2)} {s : Pl F → Multiset ℂ}
    (hR : IsRep (Gal F) R) (hR' : IsRep (Gal F) R') (i : Irr (Gal L) (red R)) {S : Finset ℕ}
    (fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (s (pl F P hP))))
    (f' : ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → (ρ.loc (pt F P hP).v).Sph → UnramifiedWithFrobeniusCharpoly ι F P R' (HilbertGaloisRepresentation.unitaryFrobeniusPolynomial ρ P hP))
    (m : AlmostAllDegreeOnePlaces L fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) = s (pl F P hP)) : Iso (Gal L) (gen R) (gen R') := by
  obtain ⟨B, hB⟩ := m
  have res : ∀ {r : Rep 2 (Ol l)}, IsRep (Gal F) r → IsRep (Gal L) r := fun hr =>
    ⟨fun a ha b hb => hr.1 a (Gal_anti h ha) b (Gal_anti h hb), hr.2.mono (Gal_anti h)⟩
  refine iso_on (res hR) (res hR') i (B ∪ S ∪ {l}) fun P hP o d φ hφ => ?_
  have oB : Off B P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
  have oS : Off S P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
  have hl : (l : Zb) ∉ P := o l (by simp) Fact.out
  have hF : IsFrob F P φ := ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff h hP (inf_le_left.trans d)).2 φ).1 hφ
  obtain ⟨⟨_, sp⟩, e⟩ := hB P hP oB d
  have a := (f' P hP hl sp).2 φ hF
  have b := (fr P hP oS).2 φ hF
  have c : HilbertGaloisRepresentation.unitaryFrobeniusPolynomial ρ P hP = hs (qq F P) (s (pl F P hP)) := by rw [← e]; rfl
  exact Polynomial.map_injective _ ι.injective (b.trans (c.symm.trans a.symm))

theorem sph_ev (ρ : Cusp F (Fin 2)) : ∀ᶠ v in cofinite, (ρ.loc v).Sph :=
  (LocalHarmonicAnalysis.flathAll F 2 ρ).unr.mono fun v h => h _ (LocalCoefficients.locF_holds F 2 ρ v).1
end TotallyRealModularity.TwoFieldGluing
namespace TotallyRealModularity
open TwoFieldGluing
theorem rankTwoAutomorphyOfInputs_holds : AuxiliaryImplication := by
  intro gl aiw bcx cu pr me ex cc l _ F K₁ K₂ E E' _ _ _ ι R π₁ π₂ tF t₁ t₂ hE hE' g₁ g₂ dj hR ⟨S, hS⟩ det irr w₁ w₂ a₁ a₂
  have := tF.2
  have := t₁.2
  have := t₂.2
  have n₁ : NumberField (K₁ ⊔ E : Fld) := { to_finiteDimensional := fd_sup t₁.1 hE.fd }
  have n₂ : NumberField (K₂ ⊔ E' : Fld) := { to_finiteDimensional := fd_sup t₂.1 hE'.fd }
  have c₁ : IsCMField (K₁ ⊔ E : Fld) := (AutomorphicRepresentationsGL.La.plus_sup t₁ hE).2
  have c₂ : IsCMField (K₂ ⊔ E' : Fld) := (AutomorphicRepresentationsGL.La.plus_sup t₂ hE').2
  have n₃ : NumberField (K₁ ⊔ E ⊔ (K₂ ⊔ E') : Fld) := CharactersWithLocalConditions.nf _
  have c₃ : IsCMField (K₁ ⊔ E ⊔ (K₂ ⊔ E') : Fld) := AutomorphicTensorProduct.isCMField_sup _ _
  have G₁ := galOver_sup_imaginaryQuadratic g₁ hE
  have G₂ := galOver_sup_imaginaryQuadratic g₂ hE'
  have l₁ : Gal (K₁ ⊔ E ⊔ (K₂ ⊔ E')) ≤ Gal (K₁ ⊔ E) := Gal_anti le_sup_left
  have l₂ : Gal (K₁ ⊔ E ⊔ (K₂ ⊔ E')) ≤ Gal (K₂ ⊔ E') := Gal_anti le_sup_right
  have fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (sR ι F R (pl F P hP))) :=
    fun P hP o => fr_sR hR.1 hP (hS P hP o)
  obtain ⟨σ₁, W₁⟩ := exists_weightTwoMatchingOverCM bcx cu g₁.1 le_rfl w₁.1 hR (irr.mono l₁) fr a₁
  obtain ⟨σ₂, W₂⟩ := exists_weightTwoMatchingOverCM bcx cu g₂.1 le_rfl w₂.1 hR (irr.mono l₂) fr a₂
  obtain ⟨σ, W⟩ := exists_weightTwoMatchingOverCM bcx cu (K' := K₁ ⊔ E ⊔ (K₂ ⊔ E')) g₁.1 le_sup_left w₁.1 hR irr fr a₁
  obtain ⟨ρ, wρ, uρ, M₁, M₂⟩ := common aiw pr me ex G₁ G₂ dj W₁ W₂ W
  obtain ⟨R', hR', -, f'⟩ := gl F ρ l ι wρ
  have i₁ := iso_L G₁.1 hR hR' (irr.mono l₁) fr f' M₁
  have i₂ := iso_L G₂.1 hR hR' (irr.mono l₂) fr f' M₂
  obtain ⟨X, hX⟩ := iso_glue (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hR.1) (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hR'.1) (Gal_anti G₁.1) (Gal_anti G₂.1)
    ((TensorProductLifting.irr_gen irr).mono (le_inf l₁ l₂)) i₁ i₂ dj
  have cp : ∀ P (hP : P.IsMaximal) φ, (l : Zb) ∉ P → (ρ.loc (pt F P hP).v).Sph → IsFrob F P φ →
      (gen R φ⁻¹).val.charpoly.map ι.toRingHom = hp2 ρ P hP := fun P hP φ hl sp h => by
    have e := (f' P hP hl sp).2 φ h
    rw [hX _ (inv_mem h.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj] at e
    exact e
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (sph_ev ρ)
  refine ⟨ρ, ⟨wρ, cc F 2 ρ two_pos uρ (((Se.ae_off F l).and (sph_ev ρ)).mono fun v h => ?_)⟩, insert l (B ∪ S),
    fun P hP o => ?_⟩
  · have hP := (WeilDeligneTheory.ptV F v).max
    have := hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F (WeilDeligneTheory.ptV F v).P
    have e : pl F _ hP = v := IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV F v).ov
    have sp : (ρ.loc (pt F _ hP).v).Sph := by
      show (ρ.loc (pl F _ hP)).Sph
      rw [e]; exact h.2
    refine prod_one' det hP h.1 hφ (Se.sat_card ρ v h.2) ((cp _ hP φ h.1 sp hφ).trans ?_)
    have e' : hp2 ρ _ hP = hs (qq F _) (RamanujanSelberg.satR ρ (pl F _ hP)) := rfl
    rw [e', e]
  · have oB : Off B P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
    have oS : Off S P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
    have hl : (l : Zb) ∉ P := o l (by simp) Fact.out
    exact ⟨⟨hP, hB P hP oB⟩, hS P hP oS, fun φ h => cp P hP φ hl (hB P hP oB) h⟩
end TotallyRealModularity
end
end
