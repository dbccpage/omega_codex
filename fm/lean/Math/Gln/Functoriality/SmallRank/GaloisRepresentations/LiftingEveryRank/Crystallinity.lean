import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.LiftingTheoremB
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
def CrystallineAllRanks : Prop := UnitaryTraceFormula.AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)), 0 < n →
  P.IsRegularAlgebraicConjSelfDual → P.Wt 0 → IsRep (Gal k) r → Irr (Gal k) (red r) →
  (∀ᶠ w in Filter.cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) →
  ∀ (w : AdelicSymplecticBasics.Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ UnitaryTraceFormula.ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.CrisBox n k v.P r

namespace CrystallinityTowerBaseChange
variable {l n : ℕ} [Fact l.Prime]

lemma bc (hAt : E.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) {K K' : Fld} [NumberField K] [NumberField K']
    {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {ι : Ql l ≃+* ℂ} (n0 : 0 < n) (fd : Fd K) (t : FieldTower₃ K K') (w0 : W0 π)
    (att : IsAttachedHalfExponent π ι (hf n) r) (ir : Irr (Gal K' ⊓ Gal (cyc l)) (red r)) :
    ∃ π' : Cusp K' (Fin n), W0 π' ∧ IsWeakBaseChangeOf π π' ∧ IsAttachedHalfExponent π' ι (hf n) r ∧ (∀ P, Sph π P → Sph π' P) := by
  have ig : Irr (Gal K') (gen r) := (TensorProductLifting.irr_gen ir).mono inf_le_left
  have A := (hAt l n K ι π (hf n) r).2 n0 w0.1.1 att
  obtain ⟨π', v, b⟩ := A.2.2.2.2.2.2 K' t ig
  have u := hUp n K K' π π' fd t w0.1.1 v b
  have fd' := u.1
  have ap : HasArithmeticProgressionWeights π 1 := ((hLo n K π ⊥ n0 fd w0.1.1).1.1 w0).2
  have w' : W0 π' := (hLo n K' π' ⊥ n0 fd' v).1.2 ⟨u.2.1 w0.1, (u.2.2.2.2.2.1 1).1 ap⟩
  exact ⟨π', w', b, (A.1 K' π' (mh1.le_of_fieldTower₃ t)).1 b, fun P h => (u.2.2.2.2.2.2 P).2.1 h⟩

variable {K : Fld} [NumberField K] [IsCMField K]

lemma hp_HP {m : ℕ} (π : Cusp K (Fin (m + 1))) {w : AdelicSymplecticBasics.Pl K} (v : UnitarySimilitudeShimura.Over K w) :
    hp π (hf (m + 1)) v.P v.max = UnitaryTraceFormula.NormalizedHeckePolynomial (m + 1) w (AutomorphicTensorProduct.sat (π.loc w)) := by
  have e : (PolarisedDeformation.pt K v.P v.max).v = w := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
  have c : (((GaloisComparison.qq K v.P : ℕ) : ℂ)) = ((SymplecticTransfer.qv w : ℝ) : ℂ) := by
    rw [← Crystallinity.HeckePolynomialFrobenius.residueCard_eq_placeNorm v]; simp
  have hq : ((GaloisComparison.qq K v.P : ℕ) : ℂ) ^ (((hf (m + 1) : ℤ) : ℂ) / 2) =
      ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ ((((m + 1 : ℕ) : ℂ) - 1) / 2) := by
    rw [c]
    congr 1
    simp [hf]
  simp only [hp, UnitaryTraceFormula.NormalizedHeckePolynomial, hq]
  rw [e]

lemma ae_frob {m : ℕ} (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin (m + 1))} {R : Rep (m + 1) (Ol l)}
    (B : Finset ℕ) (hB : ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P R (hp π (hf (m + 1)) P hP)) :
    ∀ᶠ w : AdelicSymplecticBasics.Pl K in Filter.cofinite, ∀ v : UnitarySimilitudeShimura.Over K w,
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P R (UnitaryTraceFormula.NormalizedHeckePolynomial (m + 1) w (AutomorphicTensorProduct.sat (π.loc w))) := by
  have fin : {w : AdelicSymplecticBasics.Pl K | ∃ p ∈ B, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal}.Finite := by
    have : {w : AdelicSymplecticBasics.Pl K | ∃ p ∈ B, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal} ⊆
        ⋃ p ∈ {p ∈ B | p.Prime}, {w : AdelicSymplecticBasics.Pl K | (p : 𝓞 K) ∈ w.asIdeal} := by
      rintro w ⟨p, h1, h2, h3⟩
      simp only [Set.mem_iUnion]
      exact ⟨p, by simp [h1, h2], h3⟩
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_) this
    exact UnitarySimilitudeShimura.E.finite_over p (Finset.mem_filter.1 hp).2
  refine Filter.eventually_cofinite.2 (fin.subset fun w hw => ?_)
  by_contra hc
  refine hw fun v => ?_
  have off : Off B v.P := fun p h1 h2 h3 => hc ⟨p, h1, h2, (UnitarySimilitudeShimura.Cg.nat_over v p).2 h3⟩
  have := (hB v.P v.max off).2
  rw [hp_HP] at this
  exact this

end CrystallinityTowerBaseChange
end AutomorphyLifting.E
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.LiftBaseChangeFields

theorem liftB_of_attachedPropertiesHalfExponent (hL : E.IharaAvoidanceParahoricEveryRank) (hC : E.CongruenceWeightZero) (hD : E.TowerDescentEveryRank) (hG : E.GaloisRepresentationExistsEveryRank) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF)
    (hT : AutomorphyLifting.T.Tow) (hQ : DworkFamily.T.GrothendieckQuasiUnipotence) (hJ : DworkFamily.T.UnipotentJordanForm) (hTG : TameTaylorWilesSystems.T.TameGal) (hAt : E.At) (hUp : PolarisedDeformation.K.Up)
    (hLo : PolarisedDeformation.K.Lo) (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) : E.LiftB := by
  intro n
  obtain ⟨C₁, h1⟩ := hL n
  obtain ⟨C₂, h2⟩ := hC n
  refine ⟨max (max C₁ C₂) (n + 2), ?_⟩
  intro l _ K _ ι π r R n1 fd lrg w0 sl att lf box
  have n0 : 0 < n := by omega
  have ln : n + 2 < l := lt_of_le_of_lt (le_max_right _ _) lrg.1
  have l1 : C₁ < l := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) lrg.1
  have l2 : C₂ < l := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) lrg.1
  obtain ⟨B₁, hB₁⟩ := (hLo n K π ⊥ n0 fd w0.1.1).2.2.1
  obtain ⟨B₂, hB₂⟩ := lf.ae
  obtain ⟨B, hBdef⟩ : ∃ B, B = (B₁ ∪ B₂).erase l := ⟨_, rfl⟩
  have lB : l ∉ B := hBdef ▸ Finset.notMem_erase _ _
  have off : ∀ P, Off B P → (l : Zb) ∉ P → Off B₁ P ∧ Off B₂ P := fun P o hl =>
    have o' : Off (B₁ ∪ B₂) P := off_of (hBdef ▸ o) hl
    ⟨fun p hp => o' p (Finset.mem_union_left _ hp), fun p hp => o' p (Finset.mem_union_right _ hp)⟩
  have offU : ∀ P : Ideal Zb, P.IsMaximal → P ∉ PlacesOver₄ B → Off B P := fun P hP hU => by
    by_contra z
    exact hU ⟨hP, z⟩
  obtain ⟨X, K₁, fX, cX, tX, t1, bf1, ll1, big1⟩ := first hB hIm fd lf.rep lf.big
  have fd1 := bf1.fd
  have le1 := mh1.le_of_fieldTower₃ t1
  obtain ⟨Nq, fq, -, kq⟩ := DworkFamily.ClearedFamilyPolarisation.exists_field_inertia_unipotent_uniform hQ hFl fd.1.fd lf.rep (Z := PlacesOver₄ B) (B := B)
    (fun P h => ⟨h.1, h.2, natCast_notMem_of_mem_Ub lB h⟩)
  obtain ⟨Nw, fw, hw⟩ := hIw n K π n0 fd w0.1.1
  have fN : FiniteDimensional ℚ ((Nw ⊔ X) ⊔ Nq : Fld) := by
    haveI := fq; haveI := fw; haveI := fX; infer_instance
  obtain ⟨K₂, t2, fd2, bf2, ll2, big2, hu2⟩ := second hB hT (N := (Nw ⊔ X) ⊔ Nq) (B := B) fd1 bf1
    (lf.rep.mono (Gal_anti le1)) big1 lB fN
  have le2 := mh1.le_of_fieldTower₃ t2
  have t12 := t1.trans t2
  haveI nf2 : NumberField K₂ := mt1.nf fd2
  have i2 : AutomorphyLiftingStatement.Iso (Gal K₂) (red R) (red r) := mm1.iso_mono (Gal_anti (le1.trans le2)) lf.iso
  have big2r := big_iso i2 big2
  obtain ⟨π₂, w2, b2, a2, s2⟩ := CrystallinityTowerBaseChange.bc hAt hUp hLo n0 fd t12 w0 att big2r.1
  have dU2 : IsSplitPlaceSetAwayFromEll l K₂ (PlacesOver₄ B) := dv_Ub_of_forall_spl lB fun P h => (hu2 P h.1 h.2).1
  have uX : Gal ((Nw ⊔ X) ⊔ Nq : Fld) ≤ Gal X := Gal_anti (le_sup_right.trans le_sup_left)
  have uW : Gal ((Nw ⊔ X) ⊔ Nq : Fld) ≤ Gal Nw := Gal_anti (le_sup_left.trans le_sup_left)
  have uQ : Gal ((Nw ⊔ X) ⊔ Nq : Fld) ≤ Gal Nq := Gal_anti le_sup_right
  have cyc2 : ∀ P ∈ PlacesOver₄ B, loc K₂ P ≤ Gal (cyc l) := fun P h => (hu2 P h.1 h.2).2.trans (uX.trans (Gal_anti cX))
  have iw2 : ∀ P ∈ PlacesOver₄ B, HasIwahoriFixedVector π₂ P := fun P h => hw K₂ π₂ t12 w2.1.1 b2 P h.1 ((hu2 P h.1 h.2).2.trans uW)
  have sph2 : ∀ P : Ideal Zb, P.IsMaximal → P ∉ PlacesOver₄ B → Sph π₂ P := fun P hP hU => s2 P (by
    by_cases hl : (l : Zb) ∈ P
    · exact sl P hP hl
    · exact hB₁ P hP (off P (offU P hP hU) hl).1)
  have gd2 : PolarisedDeformation.Gd π₂ := fun P hP => by
    by_cases h : P ∈ PlacesOver₄ B
    · exact Or.inl (hu2 P h.1 h.2).1
    · exact Or.inr (sph2 P hP h)
  have rg2 : Rg π₂ := ⟨n1, fd2, w2.1, ⟨0, w2.2⟩, gd2⟩
  have dec1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K₁ := fun P hP hl =>
    dec_up (lrg.2 P hP hl) (ll1 P hP hl)
  have dec2 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K₂ := fun P hP hl =>
    dec_up (dec1 P hP hl) (ll2 P hP hl).2
  obtain ⟨π₃, r₃, w3, a3, i3, ps3, sp3⟩ := h2 l K₂ ι π₂ r (PlacesOver₄ B) rg2 w2.2 bf2 ⟨l2, dec2⟩ a2
    (mm1.irr_mono inf_le_left big2r.1) dU2 (fun P h => ⟨iw2 P h, cyc2 P h⟩) sph2
  have i23 : AutomorphyLiftingStatement.Iso (Gal K₂) (red R) (red r₃) := repIso_trans₂ i2 (repIso_symm₃ i3)
  obtain ⟨N₃, f3, -, k3⟩ := hK n K₂ π₃ (PlacesOver₄ B) B fd2 w3.1.1 (fun P h => h.2)
  obtain ⟨K₃, t3, fd3, bf3, ll3, big3, hu3⟩ := second hB hT (N := N₃) (B := B) fd2 bf2
    (lf.rep.mono (Gal_anti (le1.trans le2))) big2 lB f3
  have le3 := mh1.le_of_fieldTower₃ t3
  have leK : K ≤ K₃ := le1.trans (le2.trans le3)
  haveI nf3 : NumberField K₃ := mt1.nf fd3
  have i33 : AutomorphyLiftingStatement.Iso (Gal K₃) (red R) (red r₃) := mm1.iso_mono (Gal_anti le3) i23
  have big3r := big_iso i33 big3
  obtain ⟨π₄, w4, b4, a4, s4⟩ := CrystallinityTowerBaseChange.bc hAt hUp hLo n0 fd2 t3 w3 a3 big3r.1
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P hP => by
    by_cases h : P ∈ PlacesOver₄ B
    · exact (k3 K₃ π₄ t3 w4.1.1 b4 P h (hu3 P h.1 h.2).2).1 (ps3 P h)
    · exact s4 P (sp3 P hP h)
  have ra4 : π₄.IsRegularAlgebraic := ⟨0, w4.2⟩
  have ig4 : Irr (Gal K₃) (gen r₃) := (TensorProductLifting.irr_gen big3r.1).mono inf_le_left
  have cm := (hG l n K₃ ι π₄ n0 fd3 w4.1 ra4).2 r₃ a4 (hu.semisimple_of_irreducible₁₀ ig4)
  have kn : Known K₃ ι π₄ r₃ := ⟨by omega, n1, bf3, w4, a4, fun P hP => sph4 P hP, big3r.1, cm.1,
    fun P hP hl => ((cm.2 P hP hl).1 (sph4 P hP)).1⟩
  have dU3 : IsSplitPlaceSetAwayFromEll l K₃ (PlacesOver₄ B) := dv_Ub_of_forall_spl lB fun P h => (hu3 P h.1 h.2).1
  have loc3 : ∀ P ∈ PlacesOver₄ B, loc K₃ P ≤ Gal ((Nw ⊔ X) ⊔ Nq : Fld) := fun P h =>
    (hu.loc_anti le3 P).trans (hu2 P h.1 h.2).2
  obtain ⟨Y, ok, hYU, hty⟩ := exists_jordanType_data (R := R) (r := r₃) hTG hFl hJ fd3 dU3 (by omega)
    (fun P h => (loc3 P h).trans (uX.trans (Gal_anti cX)))
    (fun P h g hg => by
      obtain ⟨Y₀, hY₀⟩ := i33
      rw [hY₀ g hg.2, tX g (uX (loc3 P h hg))]
      simp)
    (fun P h x hx => kq P h x ⟨⟨hx.1, Gal_anti leK hx.2⟩, uQ (loc3 P h ⟨Ine_le_Dec P hx.1, hx.2⟩)⟩)
  have dec3 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K₃ := fun P hP hl =>
    dec_up (dec2 P hP hl) (ll3 P hP hl).2
  obtain ⟨ex, -⟩ := h1 l K₃ ι π₄ r₃ Y kn ⟨l1, dec3⟩ ok big3r
  have fK : FiniteDimensional ℚ K := fd.1.fd
  have fK₃ : FiniteDimensional ℚ K₃ := fd3.1.fd
  obtain ⟨π₅, out, -⟩ := ex true R ⟨lf.rep.mono (Gal_anti leK), DworkFamily.BrauerDescentCMFields.pol_mono fd fd3 leK lf.pol, i33,
    fun P hP hU hl => by
      rw [hYU] at hU
      exact fun g hg => hB₂ P hP (off P (offU P hP hU) hl).2 g ⟨hg.1, Gal_anti leK hg.2⟩⟩
    (fun P hP => ⟨fun hl => box_up leK (fun x hx => (ll3 P hP hl).2 ⟨hx.1, (ll2 P hP hl).2 ⟨hx.1, ll1 P hP hl hx⟩⟩)
      (box P hP hl), fun hY => by simpa using (hty P hY).1⟩)
    (fun _ P hY => (hty P hY).2)
  have w5 : W0 π₅ := out.1
  have a5 : IsAttachedHalfExponent π₅ ι (hf n) R := out.2.1
  have ra5 : π₅.IsRegularAlgebraic := ⟨0, w5.2⟩
  obtain ⟨π₆, c6, -, -, a6, wt⟩ := hD l n K K₃ ι π₅ R n1 fd (t12.trans t3) w5.1 ra5 lf.rep lf.ae lf.pol
    ((TensorProductLifting.irr_gen big3.1).mono inf_le_left) a5
  exact ⟨π₆, ⟨c6, wt w5.2⟩, a6⟩

theorem crystallineWeightZeroEveryRank_of_crystallineAllRanks (h : CrystallineAllRanks) : E.CrystallineWeightZeroEveryRank := by
  intro l n _ K _ ι π R rg wt bf att irr P hP hl hS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := rg.one; omega⟩
  obtain ⟨-, cm, hcj⟩ := rg.conjSelfDual₂
  obtain ⟨rep, B, hB⟩ := att
  have hm : 0 < m := by have := rg.one; omega
  let v : UnitarySimilitudeShimura.Over K (PolarisedDeformation.pt K P hP).v := ⟨P, hP, rfl⟩
  have hw : (PolarisedDeformation.pt K P hP).v ∈ UnitaryTraceFormula.ovP K l := (UnitarySimilitudeShimura.Cg.nat_over v l).2 hl
  obtain ⟨_, hs⟩ := hS
  have := h K l ι m π R hm ⟨rg.ra, hcj⟩ wt rep irr (CrystallinityTowerBaseChange.ae_frob ι B hB) _ v hw hs
  exact Crystallinity.CrystallineDefiniteCongruences.box_of this
end AutomorphyLifting.E
end
end
