import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.PotentialModularityFields₂
variable {l : ℕ} [Fact l.Prime]

lemma le_of_gal {k k' : Fld} (h : Gal k' ≤ Gal k) : k ≤ k' :=
  fun x hx => mem_of_fixed fun _ hg => mem_Gal.1 (h hg) x hx

lemma exY {F : Fld} [NumberField F] {R : Rep 2 (Ol l)} (hR : IsRep (Gal F) R) :
    ∃ Y : Fld, FiniteDimensional ℚ Y ∧ GalOver F Y ∧ ∀ g ∈ Gal Y, red R g = 1 := by
  obtain ⟨N, hN, hNk⟩ := exists_ker' (inferInstance : FiniteDimensional ℚ F) hR
  obtain ⟨X, fX, le, nml, -⟩ := exists_normal' hN
  have sub : ∀ g ∈ Gal X, g ∈ Gal F ∧ red R g = 1 := fun g hg => (hNk g).1 (Gal_anti le hg)
  exact ⟨X, fX, ⟨le_of_gal fun g hg => (sub g hg).1, fun g _ h hh => nml g h hh⟩, fun g hg => (sub g hg).2⟩

lemma irr_up {F K' Y : Fld} {R : Rep 2 (Ol l)} (hR : IsRep (Gal F) R) (le : F ≤ K') (FY : F ≤ Y)
    (hi : Irr (Gal F) (red R)) (d : LinearlyDisjointFromGalois F K' Y) (hY : ∀ g ∈ Gal Y, red R g = 1) : Irr (Gal K') (red R) :=
  fun V hV => hi V fun g hg v hv => by
    obtain ⟨h, hh, hx⟩ := d g hg
    have e : red R g = red R h := by
      have := hR.1.red h (Gal_anti le hh) (h⁻¹ * g) (Gal_anti FY hx)
      rwa [mul_inv_cancel_left, hY _ hx, mul_one] at this
    rw [e]
    exact hV h hh v hv

def nc (F K : Fld) : Subgroup G := ⨅ x : Gal F, (Gal K).comap (MulAut.conj (x : G)⁻¹).toMonoidHom

lemma mem_normalCore_gal_iff {F K : Fld} {g : G} : g ∈ nc F K ↔ ∀ x ∈ Gal F, x⁻¹ * g * x ∈ Gal K := by
  simp [nc, Subgroup.mem_iInf]

lemma exK {F K₀ E₀ : Fld} [NumberField F] [NumberField K₀] [IsTotallyReal K₀] (hC : CyclicBaseChange.TotallyRealGaloisClosure) (hF : F ≤ K₀)
    (hE : ImaginaryQuadratic E₀) : ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K), GalOver F K ∧ K₀ ⊔ E₀ ≤ K ∧
      ∀ P : Ideal Zb, (∀ x ∈ Gal F, loc F (x • P) ≤ Gal (K₀ ⊔ E₀)) → loc F P ≤ Gal K := by
  obtain ⟨L, nL, tL, hKL, gL⟩ := hC F K₀ hF
  have sub : Gal L ≤ nc F K₀ := fun g hg => mem_normalCore_gal_iff.2 fun x hx => by
    have := gL.2 x⁻¹ (inv_mem hx) g hg
    rw [inv_inv] at this
    exact Gal_anti hKL this
  obtain ⟨K₁, f₁, e₁⟩ := fld_of_sub (nc F K₀) (inferInstance : FiniteDimensional ℚ L) sub
  have h1L : K₁ ≤ L := le_of_gal (e₁ ▸ sub)
  have h01 : K₀ ≤ K₁ := le_of_gal (e₁ ▸ fun g hg => by simpa using mem_normalCore_gal_iff.1 hg 1 (one_mem _))
  have tK : TR K₁ := TR.of_le ⟨inferInstance, tL⟩ h1L
  obtain ⟨-, cm⟩ := AutomorphicRepresentationsGL.La.plus_sup tK hE
  have nK : NumberField ↥(K₁ ⊔ E₀) := { to_finiteDimensional := fd_sup f₁ hE.fd }
  refine ⟨K₁ ⊔ E₀, nK, cm, ⟨(hF.trans h01).trans le_sup_left, fun g hg h hh => ?_⟩,
    sup_le_sup_right h01 _, fun P hP g hg => ?_⟩
  · obtain ⟨a, b⟩ := mem_Gal_sup.1 hh
    refine mem_Gal_sup.2 ⟨?_, by simpa using hE.conj g⁻¹ b⟩
    rw [e₁] at a ⊢
    refine mem_normalCore_gal_iff.2 fun x hx => ?_
    have := mem_normalCore_gal_iff.1 a (g⁻¹ * x) (mul_mem (inv_mem hg) hx)
    simpa [mul_assoc] using this
  · have hgF : g ∈ Gal F := hg.2
    refine mem_Gal_sup.2 ⟨?_, ?_⟩
    · rw [e₁]
      refine mem_normalCore_gal_iff.2 fun x hx => ?_
      have : x⁻¹ * g * x ∈ loc F (x⁻¹ • P) :=
        Subgroup.mem_inf.2 ⟨mem_Dec_smul.2 (by simpa [mul_assoc] using hg.1),
          mul_mem (mul_mem (inv_mem hx) hgF) hx⟩
      exact Gal_sup_le_left (hP _ (inv_mem hx) this)
    · exact Gal_sup_le_right (hP 1 (one_mem _) (by simpa using hg))

lemma exT (hc : ChebotarevDegreeOne₂) {F X : Fld} (hFX : F ≤ X) (fX : FiniteDimensional ℚ X) (B : Finset ℕ) :
    ∃ T : Finset (Ideal Zb), (∀ P ∈ T, P.IsMaximal ∧ Off B P) ∧
      ∀ g ∈ Gal F, ∃ P ∈ T, ∃ φ, IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X := by
  have : Finite (G ⧸ Gal X) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal X)
  have ex : ∀ q : G ⧸ Gal X, ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧
      ∀ g ∈ Gal F, (g : G ⧸ Gal X) = q → ∃ φ, IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X := by
    intro q
    by_cases h : ∃ g ∈ Gal F, (g : G ⧸ Gal X) = q
    · obtain ⟨g₀, h₀, rfl⟩ := h
      obtain ⟨P, m, o, -, -, φ, f, e⟩ := hc F X hFX fX g₀ h₀ B
      refine ⟨P, m, o, fun g _ hg => ⟨φ, f, ?_⟩⟩
      have := mul_mem e (QuotientGroup.eq.1 hg.symm)
      simpa [mul_assoc] using this
    · obtain ⟨P, m, o, -⟩ := hc F X hFX fX 1 (one_mem _) B
      exact ⟨P, m, o, fun g hg e => (h ⟨g, hg, e⟩).elim⟩
  choose f m o c using ex
  have := Fintype.ofFinite (G ⧸ Gal X)
  refine ⟨Finset.univ.image f, fun P hP => ?_, fun g hg => ⟨f g, Finset.mem_image_of_mem _ (Finset.mem_univ _), c _ g hg rfl⟩⟩
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hP
  exact ⟨m q, o q⟩

lemma off_mono {A B : Finset ℕ} {P : Ideal Zb} (h : A ⊆ B) (o : Off B P) : Off A P := fun p hp => o p (h hp)

theorem exW (hB : BcX) (hU : CuspCM) {F K₀ K' : Fld} [NumberField F] [NumberField K₀] [IsTotallyReal K₀]
    [NumberField K'] [IsCMField K'] (hF : F ≤ K₀) (h : K₀ ≤ K') {s : TotallyRealModularity.Pl F → Multiset ℂ} {π₀ : Cusp K₀ (Fin 2)}
    (w : QuaternionJacquetLanglands.IsWeightTwo π₀) (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} (hR : IsRep (Gal F) R) (hi : Irr (Gal K') (red R))
    {B₀ B : Finset ℕ} (fr : ∀ P hP, Off B₀ P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (GaloisComparison.qq F P) (s (pl F P hP))))
    (m : ∀ P hP, Off B P → Dec P ≤ Gal K' → SphericalWithParameterAt F s π₀ P hP) :
    ∃ π' : Cusp K' (Fin 2), WeightTwoMatchingOverCM F s π' ∧ ∀ P hP, Sph π₀ P → loc K₀ P ≤ Gal K' →
      Sph π' P ∧ AutomorphicTensorProduct.sat (π'.loc (pt K' P hP).v) = AutomorphicTensorProduct.sat (π₀.loc (pt K₀ P hP).v) := by
  obtain ⟨A, uA, rA, tA, -, cA, sA⟩ := hB K₀ K' h π₀ w
  have FK := hF.trans h
  have key : ∀ P hP, Off B P → Dec P ≤ Gal K' → sI A P hP = s (pl F P hP) ∧ AutomorphicTensorProduct.SphI A (pt K' P hP).v := fun P hP o d => by
    obtain ⟨a, b⟩ := m P hP o d
    obtain ⟨c, e⟩ := sA P hP a (inf_le_left.trans d)
    exact ⟨e.trans b, c⟩
  have rep : IsRep (Gal K') R := ⟨fun a ha b hb => hR.1 a (Gal_anti FK ha) b (Gal_anti FK hb),
    hR.2.mono (Gal_anti FK)⟩
  obtain ⟨π', rfl⟩ := hU l K' ι A R uA rA cA rep hi ⟨B₀ ∪ B, fun P hP o d => by
    have o₀ := off_mono Finset.subset_union_left o
    have e := (key P hP (off_mono Finset.subset_union_right o) d).1
    obtain ⟨u, f⟩ := fr P hP o₀
    have q : GaloisComparison.qq K' P = GaloisComparison.qq F P := PolarisedDeformation.mh1.residueCard_eq_of_split₂ FK hP (inf_le_left.trans d)
    refine ⟨fun g hg => u g ⟨hg.1, Gal_anti FK hg.2⟩, fun φ hφ => ?_⟩
    rw [e, q]
    exact f φ ⟨Gal_anti FK hφ.1, fun x => by
      have := hφ.2 x
      rwa [show Nat.card (𝓞 ↥K' ⧸ Ideal.under (𝓞 ↥K') P) = GaloisComparison.qq F P from q] at this⟩⟩
  have sat1 : ∀ v, satI {cf π' two_pos} v = AutomorphicTensorProduct.sat (π'.loc v) := fun v => by simp [satI]
  refine ⟨π', ⟨uA _ (Multiset.mem_singleton_self _), tA, fun c => by simpa [TotallyRealFunctoriality.coI] using cA c, B, fun P hP o d => ?_⟩,
    fun P hP a d => ?_⟩
  · obtain ⟨e, c⟩ := key P hP o d
    exact ⟨⟨hP, c _ (Multiset.mem_singleton_self _)⟩, (sat1 _).symm.trans e⟩
  · obtain ⟨c, e⟩ := sA P hP a d
    exact ⟨⟨hP, c _ (Multiset.mem_singleton_self _)⟩, (sat1 _).symm.trans e⟩
end TotallyRealModularity.PotentialModularityFields₂
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
noncomputable section
namespace TotallyRealModularity

theorem potentialModularityCMOfInputs_holds : PotentialModularityCMOfInputs := by
  intro hc hC hB hU F _ _ good s hg l _ ι R ⟨hR, hi, B₀, fr⟩ hD
  obtain ⟨Y, fY, gY, tY⟩ := PotentialModularityFields₂.exY hR
  refine ⟨Y, fY, gY, fun X Z fX gX hZ => ?_⟩
  have hFX : F ≤ X ⊔ Y := gX.1.trans le_sup_left
  obtain ⟨B₁, hB₁⟩ := LocalLanglandsCorrespondence.pg.off_of_ev hg
  obtain ⟨T, hT, cT⟩ := PotentialModularityFields₂.exT hc hFX (fd_sup fX fY) B₁
  obtain ⟨K₀, E₀, nK₀, π₀, B, hFK, tK, hE, w, m, z⟩ := hD (Z ∪ T) fun P hP => by
    rcases Finset.mem_union.1 hP with h | h
    · exact hZ P h
    · exact ⟨(hT P h).1, hB₁ P _ (hT P h).2⟩
  have := tK.2
  obtain ⟨K, nK, cK, gK, hKK, sp⟩ := PotentialModularityFields₂.exK hC hFK hE
  have sp' : ∀ P ∈ Z ∪ T, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal K := fun P hP g hg => sp _ fun x hx => by
    rw [smul_smul]
    exact (z P hP _ (mul_mem hx hg)).1
  have hd : LinearlyDisjointFromGalois F K (X ⊔ Y) := fun g hg => by
    obtain ⟨P, hP, φ, f, e⟩ := cT g hg
    have a := sp' P (Finset.mem_union_right _ hP) 1 (one_mem _)
    rw [one_smul] at a
    exact ⟨φ, a (frob_loc inferInstance (hT P hP).1 f), e⟩
  have up : ∀ (K' : Fld) [NumberField K'] [IsCMField K'], K ≤ K' → LinearlyDisjointFromGalois F K' Y →
      ∃ π' : Cusp K' (Fin 2), WeightTwoMatchingOverCM F s π' ∧ ∀ P hP, Sph π₀ P → loc K₀ P ≤ Gal K' →
        Sph π' P ∧ AutomorphicTensorProduct.sat (π'.loc (pt K' P hP).v) = AutomorphicTensorProduct.sat (π₀.loc (pt K₀ P hP).v) := fun K' _ _ le d =>
    have h0 : K₀ ⊔ E₀ ≤ K' := hKK.trans le
    PotentialModularityFields₂.exW hB hU hFK (le_sup_left.trans h0) w ι hR
      (PotentialModularityFields₂.irr_up hR (hFK.trans (le_sup_left.trans h0)) gY.1 hi d tY) fr
      fun P hP o dd => m P hP o (dd.trans (Gal_anti h0))
  obtain ⟨π, wit, tr⟩ := up K le_rfl fun g hg => by
    obtain ⟨h, a, b⟩ := hd g hg
    exact ⟨h, a, Gal_anti le_sup_right b⟩
  refine ⟨K, nK, cK, π, gK, fun g hg => ?_, wit, fun P hP g hg =>
    ⟨sp' P (Finset.mem_union_left _ hP) g hg, fun hQ => ?_⟩,
    fun K' _ _ le d => (up K' le d).imp fun _ h => h.1⟩
  · obtain ⟨h, a, b⟩ := hd g hg
    exact ⟨h, a, Gal_anti le_sup_left b⟩
  · obtain ⟨b, c⟩ := (z P (Finset.mem_union_left _ hP) g hg).2 hQ
    obtain ⟨e, f⟩ := tr _ hQ b ((loc_mono hFK).trans (sp' P (Finset.mem_union_left _ hP) g hg))
    exact ⟨e, f.trans c⟩

end TotallyRealModularity

end
end
