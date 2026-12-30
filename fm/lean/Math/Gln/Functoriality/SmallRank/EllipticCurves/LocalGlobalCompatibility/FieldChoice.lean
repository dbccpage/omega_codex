import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusOverSubfield
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.AuxiliaryField
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.PatchingBaseChanges
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Main
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces ModularityOverCMFields.LastExtensionPlaces
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.FrobeniusOverSubfield

theorem core (hc : UnitarySimilitudeShimura.HasCoh) (hIm : ImOf) {K : Fld} {V : WeierstrassCurve Qb} (oK : IsEllipticCurveOver K V)
    {k₁ E₀ : Fld} (tk : TR k₁) {d : ℕ} {δ : Qb} (h7 : d % 8 = 7) (hδ : δ ^ 2 = -(d : Qb))
    (hE : E₀ = IntermediateField.adjoin ℚ {δ}) (six : SplC 2 E₀ ∧ SplC 3 E₀)
    (real : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k₁ ⊔ E₀ ∧ x ^ 2 = m) (deg : 4 ≤ Module.finrank ℚ k₁)
    (KL : K ≤ k₁ ⊔ E₀) {S : Finset ℕ} (hSd : (4 * d).primeFactors ⊆ S)
    (good : ∀ P : Ideal Zb, P.IsMaximal → Off S P → ∃ a, GoodAt K V P a)
    {P : Ideal Zb} (hP : P.IsMaximal) (PU : ¬ Off S P) {g : G} (hg : IsFrob k₁ P g) (gE : g ∈ Gal E₀)
    {N : Fld} (fN : FiniteDimensional ℚ N) (nN : (Gal N).Normal) (iN : Ine P ⊓ Gal k₁ ≤ Gal N)
    {C n l p₀ : ℕ} [Fact l.Prime] (np : n.Prime) (n50 : 50 < n) (nl : n ≠ l) (nS : n ∉ S) (lS : l ∉ S) (Cl : C < l)
    (p0 : p₀.Prime) (pS : p₀ ∉ S) (sl : SplC l (k₁ ⊔ E₀)) (sp : SplC p₀ (k₁ ⊔ E₀))
    {e : ℕ → Fin 2 → Pt V} {ρ : Rep 2 ℤ_[l]} (t : Tate K V e ρ)
    (norms_le_uniformBound : ∀ F : Fld, K ≤ F → FiniteDimensional ℚ F → SplC l F → Full F ρ ∧ EllipticTateModule.HasBigImageWithConjugation F ρ)
    (hgen : ∀ F : Fld, IsEllipticCurveOver F V → Tate F V e ρ → SplC p₀ F →
      (∀ P : Ideal Zb, P.IsMaximal → (p₀ : Zb) ∈ P → ∃ a, GoodAt F V P a) → Gen F (AutomorphyLiftingStatement.red (du ρ))) :
    ∃ F : Fld, K ≤ F ∧ IsCMNumberField₃ F ∧ IsAdmissibleCMField F ∧ PolarisedDeformation.Lrg C l F ∧ IsAuxiliaryLevelPlaceSet l F {P | P.IsMaximal ∧ ¬ Off S P} ∧
      Tg₀ F {P | P.IsMaximal ∧ ¬ Off S P} (du ρ) ∧ (∀ P' ∈ {P | P.IsMaximal ∧ ¬ Off S P}, Ine P' ⊓ Gal F ≤ Gal N) ∧
      IsFrob F P (g ^ orderOf ((GaloisComparison.qq k₁ P : ℕ) : ZMod (l ^ 2 * n))) ∧
      GaloisComparison.qq F P = GaloisComparison.qq k₁ P ^ orderOf ((GaloisComparison.qq k₁ P : ℕ) : ZMod (l ^ 2 * n)) := by
  have hX := L.existenceProperty
  have hB := L.goodReductionBasics₂
  have hTg := L.tateModuleGoodReduction₂
  have hTd := L.tateDeterminantCyclotomic_holds
  have hC : T.GoodReductionCrystalline := crys hc L.cheb weierstrassProjectiveModel_holds L.pm L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds L.n2
  have := tk.1
  have := CharactersWithLocalConditions.nf k₁
  have d0 : 0 < d := by omega
  have im : ImaginaryQuadratic E₀ := ⟨d, δ, d0, hδ, hE⟩
  have fE := im.fd
  set U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off S P} with hU
  let L : Fld := k₁ ⊔ E₀
  have fL : FiniteDimensional ℚ L := fd_sup tk.1 fE
  have oL : IsEllipticCurveOver L V := isEllipticCurveOver_mono KL fL oK
  have tf₁ := (hX L V oL).2.2.2.1 l (NeZero.ne _)
  set m := l ^ 2 * n with hm
  have m0 : 0 < m := Nat.mul_pos (pow_pos (Fact.out : l.Prime).pos 2) np.pos
  let X₀ : Fld := tf L V l ⊔ N ⊔ cyc m
  have fX₀ : FiniteDimensional ℚ X₀ := fd_sup (fd_sup tf₁.1 fN) (fd_cyc m0)
  have LX₀ : tf L V l ≤ X₀ := le_sup_left.trans le_sup_left
  have LL₀ : L ≤ tf L V l := le_sup_left
  obtain ⟨X, X₀X, fX, gX⟩ := ModularityOverCMFields.M.frobenius_eigenvalue_roots.2.2.2.2 k₁ X₀ fX₀ ((le_sup_left.trans LL₀).trans LX₀)
  let Y : Fld := L ⊔ cyc m
  have fY : FiniteDimensional ℚ Y := fd_sup fL (fd_cyc m0)
  have gY : GalOver k₁ Y := ⟨le_sup_left.trans le_sup_left, fun s hs x hx => by
    obtain ⟨x1, x2⟩ := mem_Gal_sup.1 hx
    obtain ⟨x3, x4⟩ := mem_Gal_sup.1 x1
    exact mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨mul_mem (mul_mem hs x3) (inv_mem hs), by simpa using im.conj s⁻¹ x4⟩,
      TotallyRealModularity.CyclotomicInertiaAction.conj_mem_gal_cyclotomic₄ _ s x2⟩⟩
  have invU : ∀ P ∈ U, ∀ g ∈ Gal k₁, g • P ∈ U := fun P h g _ => inv_U h g
  let B : Finset ℕ := (S ∪ {l, p₀}).filter Nat.Prime
  have offB : ∀ P : Ideal Zb, (P ∈ U ∨ (l : Zb) ∈ P ∨ (p₀ : Zb) ∈ P) → ¬ Off B P := by
    intro P h o
    have o' : ∀ p ∈ S ∪ {l, p₀}, p.Prime → (p : Zb) ∉ P := fun p hp pp =>
      o p (Finset.mem_filter.2 ⟨hp, pp⟩) pp
    rcases h with h | h | h
    · exact h.2 fun p hp pp => o' p (by simp [hp]) pp
    · exact o' l (by simp) Fact.out h
    · exact o' p₀ (by simp) p0 h
  obtain ⟨k₂, sK, tK, hK⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_soluble_extension_two_conditions (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) tk fX gX fY gY (TotallyRealModularity.pl k₁ P hP) U B
    (fun p hp => (Finset.mem_filter.1 hp).2) invU
  have k₁k₂ : k₁ ≤ k₂ := sK.1
  have fK : FiniteDimensional ℚ k₂ := sK.2.1
  have : NumberField k₂ := { to_finiteDimensional := fK }
  have locn : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ (p₀ : Zb) ∈ P) → loc k₂ P = loc k₁ P :=
    fun P hP h => (hK P hP (offB P (.inr h))).2.2 fun w => by
      rcases h with h | h
      · exact off_U Fact.out lS hP w.2 h
      · exact off_U p0 pS hP w.2 h
  have XE : Gal X ≤ Gal E₀ := fun x hx => (mem_Gal_sup.1 (Gal_anti (LL₀.trans (LX₀.trans X₀X)) hx)).2
  have Xc : Gal X ≤ Gal (cyc m) := Gal_anti (le_sup_right.trans X₀X)
  have XN : Gal X ≤ Gal N := Gal_anti ((le_sup_right.trans le_sup_left).trans X₀X)
  have YE : Gal Y ≤ Gal E₀ := fun x hx => (mem_Gal_sup.1 (mem_Gal_sup.1 hx).1).2
  have Yc : Gal Y ≤ Gal (cyc m) := fun x hx => (mem_Gal_sup.1 hx).2
  have locU : ∀ P' ∈ U, loc k₂ P' ≤ Gal E₀ ⊓ Gal (cyc m) := fun P' h => by
    have hP' := h.1
    by_cases c : TotallyRealModularity.pl k₁ P' hP' = TotallyRealModularity.pl k₁ P hP
    · rw [(hK P' hP' (offB P' (.inl h))).2.1 h c]; exact fun x hx => ⟨YE hx.2, Yc hx.2⟩
    · rw [(hK P' hP' (offB P' (.inl h))).1 h c]; exact fun x hx => ⟨XE hx.2, Xc hx.2⟩
  have ineU : ∀ P' ∈ U, Ine P' ⊓ Gal k₂ ≤ Gal N := fun P' h => by
    have hP' := h.1
    by_cases c : TotallyRealModularity.pl k₁ P' hP' = TotallyRealModularity.pl k₁ P hP
    · have := hP'.isPrime
      have := hP.isPrime
      exact TotallyRealModularity.FrobeniusRootsBaseChange.inertia_inf_gal_le_of_under_eq k₁k₂ nN (congrArg HeightOneSpectrum.asIdeal c) iN
    · intro x hx
      have : x ∈ loc k₂ P' := ⟨Ine_le_Dec P' hx.1, hx.2⟩
      rw [(hK P' hP' (offB P' (.inl h))).1 h c] at this
      exact XN this.2
  have unrE : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal k₂ ≤ Gal E₀ := fun P' hP' x hx => by
    by_cases a : P' ∈ U
    · exact (locU P' a ⟨Ine_le_Dec P' hx.1, hx.2⟩).1
    · have o : Off S P' := by by_contra c; exact a ⟨hP', c⟩
      rw [hE]
      exact inertia_le_gal_adjoin_sqrt_neg d0 hδ hP' (fun p hp pp => o p (hSd hp) pp) hx.1
  have cmK := cm_of tK d0 hδ hE unrE
  obtain ⟨cF, ek⟩ := ModularityOverCMFields.M.frobenius_eigenvalue_roots.2.2.2.1 k₂ E₀ tK im
  let F : Fld := k₂ ⊔ E₀
  have fF : FiniteDimensional ℚ F := fd_sup fK fE
  have LF : L ≤ F := sup_le_sup_right k₁k₂ _
  have KF : K ≤ F := KL.trans LF
  have bsF : IsAdmissibleCMField F := by
    obtain ⟨m', x, a, b, c⟩ := real
    exact baseField_sup_of_split tK cmK ek a (LF b) c im h7 hδ hE six deg k₁k₂
  have splF : SplC l F := spl_up sl fun P' hP' h => locn P' hP' (.inl h)
  have sp0 : SplC p₀ F := spl_up sp fun P' hP' h => locn P' hP' (.inr h)
  have oF := isEllipticCurveOver_mono KF fF oK
  have tF := tate_mono KF t
  have goodF : ∀ P' : Ideal Zb, P'.IsMaximal → P' ∉ U → ∃ a, GoodAt F V P' a := fun P' hP' a' => by
    have o : Off S P' := by by_contra c; exact a' ⟨hP', c⟩
    obtain ⟨a, ga⟩ := good P' hP' o
    exact (((hB K V oK).2 P' a hP' ga).2.2.2 F KF fF).1
  have lU : ∀ P' ∈ U, (l : Zb) ∉ P' := fun P' h => off_U Fact.out lS h.1 h.2
  have nU : ∀ P' ∈ U, (n : Zb) ∉ P' := fun P' h => off_U np nS h.1 h.2
  obtain ⟨fullF, bigF⟩ := norms_le_uniformBound F KF fF splF
  have homF := (((hX F V oF).2.2.2.2 l).2 e ρ tF).1
  have img : ImA F (AutomorphyLiftingStatement.red (du ρ)) := (hIm l F ρ homF).1 fullF
  have gn := hgen F oF tF sp0 fun P' hP' h => goodF P' hP' fun w => off_U p0 pS hP' w.2 h
  have tg := tg0 hX hTg hTd hC du' oF tF goodF lU bigF (.inl img) gn
  have GF : Gal F ≤ Gal k₂ := Gal_anti le_sup_left
  have locF : ∀ P' ∈ U, loc F P' ≤ Gal (cyc m) := fun P' h x hx => (locU P' h ⟨hx.1, GF hx.2⟩).2
  have lv : IsAuxiliaryLevelPlaceSet l F U := ⟨fun P' h => h.1, lU, ⟨S, fun P' h => h.2⟩, fun P' h g _ => inv_U h g,
    fun P' h x hx => mem_Gal_sup.2 ⟨(ek ▸ hx : x ∈ loc k₂ P').2, (locU P' h (ek ▸ hx)).1⟩,
    fun P' h => (locF P' h).trans (gal_cyc_dvd (Dvd.intro _ rfl)),
    n, np, n50, nl, fun P' h => ⟨nU P' h, (locF P' h).trans (gal_cyc_dvd (Dvd.intro_left _ rfl))⟩⟩
  have mP : (m : Zb) ∉ P := by
    intro h
    have e1 : ((m : ℕ) : Zb) = (l : Zb) ^ 2 * n := by rw [hm]; push_cast; ring
    rw [e1] at h
    rcases hP.isPrime.mem_or_mem h with h | h
    · exact lU P ⟨hP, PU⟩ (hP.isPrime.mem_of_pow_mem 2 h)
    · exact nU P ⟨hP, PU⟩ h
  have q2 : 2 ≤ GaloisComparison.qq k₁ P := GaloisComparison.two_le_residueCard₄ inferInstance hP
  set f := orderOf ((GaloisComparison.qq k₁ P : ℕ) : ZMod m) with hf
  have Qf : m ∣ GaloisComparison.qq k₁ P ^ f - 1 := by
    have h1 : ((GaloisComparison.qq k₁ P ^ f : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      rw [Nat.cast_pow, Nat.cast_one]; exact pow_orderOf_eq_one _
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h1).symm
  have := hP.isPrime
  have gc : g ^ f ∈ Gal (cyc m) := TotallyRealModularity.CyclotomicInertiaAction.act_cyc (Q := GaloisComparison.qq k₁ P) hg.2 mP Qf (by omega)
  have gl : g ∈ loc k₁ P := WeilDeligneTheory.frob_loc hg
  have gY' : g ^ f ∈ loc Y P := ⟨pow_mem gl.1 f, mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨pow_mem hg.1 f, pow_mem gE f⟩, gc⟩⟩
  have lY : loc k₂ P = loc Y P := (hK P hP (offB P (.inl ⟨hP, PU⟩))).2.1 ⟨hP, PU⟩ rfl
  have gF : g ^ f ∈ Gal F := mem_Gal_sup.2 ⟨(lY ▸ gY' : g ^ f ∈ loc k₂ P).2, pow_mem gE f⟩
  have : NumberField F := { to_finiteDimensional := fF }
  have fr := frob_up (le_sup_left.trans LF) hP hg mP (locF P ⟨hP, PU⟩) gF
  exact ⟨F, KF, cF, bsF, ⟨Cl, splF⟩, lv, tg, fun P' h x hx => ineU P' h ⟨hx.1, GF hx.2⟩, fr.1, fr.2⟩
end ModularityOverCMFields.FrobeniusOverSubfield
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.FrobeniusOverSubfield

theorem cop_of {q l : ℕ} (hl : l.Prime) (q0 : 0 < q) (h : q < l) : q.Coprime l :=
  Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 fun d => by have := Nat.le_of_dvd q0 d; omega)

theorem galOver_of {N : Fld} (g : GalOver ⊥ N) {k : Fld} (h : k ≤ N) : GalOver k N :=
  ⟨h, fun s _ x hx => g.2 s (Gal_bot s) x hx⟩

theorem normal_gal_of_galOver {N : Fld} (g : GalOver ⊥ N) : (Gal N).Normal := ⟨fun x hx s => g.2 s (Gal_bot s) x hx⟩

end ModularityOverCMFields.FrobeniusOverSubfield
namespace ModularityOverCMFields.Z
open ModularityOverCMFields.FrobeniusOverSubfield

theorem fldZOf (hc : UnitarySimilitudeShimura.HasCoh) : FldZOf := by
  intro fa hGen hIm K _ _ W _ bk C P g d N₀ T hP dg d0 fN₀ gN₀ gd2
  have hX := L.existenceProperty
  set V := W.map (algebraMap K Qb) with hV
  have oK : IsEllipticCurveOver K V := (DihedralAuxiliaryChoice.goodAt_map_iff_good_place EllipticTateModule.br W P hP).1
  have cK : IsCMNumberField₃ K := ⟨inferInstance, inferInstance⟩
  have q2 : 2 ≤ GaloisComparison.qq K P := GaloisComparison.two_le_residueCard₄ inferInstance hP
  obtain ⟨p, pp, pP⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_char hP (by omega) (TotallyRealModularity.FrobeniusRootsBaseChange.residueCard_mem (K := K) hP)
  obtain ⟨K₀, D, E₀, M₀, d', r, δ', fl⟩ := ModularityOverCMFields.AuxiliaryPrimeChoices.fields L.sel ModularityOverCMFields.M.frobenius_eigenvalue_roots cK inferInstance (insert p T) 0
  obtain ⟨δ, hδ, hE⟩ := fl.im
  have := fl.fK
  have : NumberField K₀ := { to_finiteDimensional := fl.fK }
  have hk := ModularityOverCMFields.M.frobenius_eigenvalue_roots.2.2.1 K₀ fl.cm
  set k := kp K₀ with hkdef
  have tk : TR k := hk.1
  have := tk.1
  have : NumberField k := { to_finiteDimensional := tk.1 }
  have : IsTotallyReal k := tk.2
  have kK₀ : k ≤ K₀ := inf_le_left
  have eK₀ : k ⊔ E₀ = K₀ := (hk.2.2.2.2.1 E₀ fl.imaginaryQuadratic₂).2 (fl.le.trans (fl.eK ▸ le_sup_right))
  have decD : Dec P ≤ Gal D := fl.spD p (Finset.mem_insert_self _ _) pp P hP pP
  have DE : Gal D ≤ Gal E₀ := Gal_anti fl.le
  have gD : g ∈ Dec P := TotallyRealModularity.CyclotomicInertiaAction.act_Dec (Q := GaloisComparison.qq K P ^ d) (by positivity) dg.2
  have gK₀ : g ∈ Gal K₀ := fl.eK ▸ mem_Gal_sup.2 ⟨dg.1, decD gD⟩
  have gk : g ∈ Gal k := Gal_anti kK₀ gK₀
  have qK₀ : GaloisComparison.qq K₀ P = GaloisComparison.qq K P := PolarisedDeformation.mm2.placeNorm_eq_of_loc_le hP (fun x hx => fl.eK ▸ mem_Gal_sup.2 ⟨hx.2, decD hx.1⟩)
    (fl.eK ▸ le_sup_left)
  have qk : GaloisComparison.qq K₀ P = GaloisComparison.qq k P := PolarisedDeformation.mm2.placeNorm_eq_of_loc_le hP (fun x hx => eK₀ ▸ mem_Gal_sup.2 ⟨hx.2, DE (decD hx.1)⟩) kK₀
  have qKk : GaloisComparison.qq k P = GaloisComparison.qq K P := qk.symm.trans qK₀
  obtain ⟨N, NN, fN, gN⟩ := ModularityOverCMFields.M.frobenius_eigenvalue_roots.2.2.2.2 ⊥ (N₀ ⊔ K₀) (fd_sup fN₀ fl.fK) bot_le
  have N₀N : N₀ ≤ N := le_sup_left.trans NN
  have kN : k ≤ N := kK₀.trans (le_sup_right.trans NN)
  obtain ⟨k₁, kk₁, fk₁, tk₁, frk₁, qk₁, iN⟩ := fa k P g N d hP gk (by rw [qKk]; exact dg.2) fN (galOver_of gN kN) d0
  have Tk₁ : TR k₁ := ⟨fk₁, tk₁⟩
  have qq1 : GaloisComparison.qq k₁ P = GaloisComparison.qq K P ^ d := by rw [qk₁, qKk]
  have gE : g ∈ Gal E₀ := DE (decD gD)
  set S : Finset ℕ := insert p T ∪ (4 * d').primeFactors with hS
  have TS : T ⊆ S := fun q hq => Finset.mem_union_left _ (Finset.mem_insert_of_mem hq)
  have good : ∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → ∃ a, GoodAt K V P' a := fun P' hP' o => by
    have h := gd2 P' hP' (fun q hq => o q (TS hq)) 1 (one_mem _)
    rw [one_smul] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨_, (DihedralAuxiliaryChoice.goodAt_map_iff_good_place EllipticTateModule.br W P' h1).2.2.1 h2⟩
  have PU : ¬ Off S P := fun o => o p (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) pp pP
  have K₀L : K₀ ≤ k₁ ⊔ E₀ := eK₀ ▸ sup_le_sup_right kk₁ _
  have KL : K ≤ k₁ ⊔ E₀ := (fl.eK ▸ le_sup_left : K ≤ K₀).trans K₀L
  have real : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k₁ ⊔ E₀ ∧ x ^ 2 = m := by
    obtain ⟨m, x, a, b, c⟩ := fl.real
    exact ⟨m, x, a, K₀L b, c⟩
  have deg : 4 ≤ Module.finrank ℚ k₁ := fl.deg.trans (IntermediateField.finrank_le_of_le_right kk₁)
  have fL : FiniteDimensional ℚ (k₁ ⊔ E₀ : Fld) := fd_sup fk₁ fl.fE
  obtain ⟨c₀, hc₀⟩ := L.sel.1 (k₁ ⊔ E₀) ∅ fL
  obtain ⟨p₀, pp₀, bp₀, sp₀, -⟩ := hc₀ (S.sup id)
  have pS : p₀ ∉ S := fun h => by have := Finset.le_sup (f := id) h; simp at this; omega
  obtain ⟨C₂, hC₂⟩ := hGen p₀ pp₀
  obtain ⟨C₃, hC₃⟩ := fullImagePersists_of hX L.tateDeterminantCyclotomic_holds ine dck adequate₂
  obtain ⟨Bb, hBb⟩ := bk
  obtain ⟨NM, NMle, fNM, gNM⟩ := ModularityOverCMFields.M.frobenius_eigenvalue_roots.2.2.2.2 ⊥ ((k₁ ⊔ E₀) ⊔ tf K V 5)
    (fd_sup fL ((hX K V oK).2.2.2.1 5 (by norm_num)).1) bot_le
  refine ⟨NM, S.sup id + GaloisComparison.qq K P + 50, Bb, fNM, gNM, fun n np nb c => ?_⟩
  obtain ⟨bc, hbc⟩ := hBb c
  refine ⟨bc + n + C + C₂ + C₃ + p₀ + S.sup id + GaloisComparison.qq K P, fun l _ lb slN hl => ?_⟩
  have lp : l.Prime := Fact.out
  have big := hbc l (by omega) (SolubleExtensionBadPlaces.spl_mono (le_sup_right.trans NMle) slN) hl
  obtain ⟨e, ρ, t⟩ := ((hX K V oK).2.2.2.2 l).1
  have nS : n ∉ S := fun h => by have := Finset.le_sup (f := id) h; simp at this; omega
  have lS : l ∉ S := fun h => by have := Finset.le_sup (f := id) h; simp at this; omega
  obtain ⟨F, KF, cF, bsF, lrg, lv, tg, ine, fr, qF⟩ := core hc hIm oK Tk₁ fl.d7 hδ hE ⟨fl.s2, fl.s3⟩ real deg KL
    Finset.subset_union_right good hP PU frk₁ gE fN (normal_gal_of_galOver gN) iN (C := C) np (by omega) (by omega) nS lS (by omega)
    pp₀ pS (SolubleExtensionBadPlaces.spl_mono (le_sup_left.trans NMle) slN) sp₀ t
    (fun F KF fF sF => hC₃ l K F V e ρ (by omega) oK t (big.2 e ρ t) KF fF sF)
    (fun F oF tF s0 gd => hC₂ l F V e ρ (by omega) oF tF s0 gd)
  rw [qq1] at fr qF
  refine ⟨off_U lp lS hP PU, orderOf_pos_of_coprime (Nat.mul_pos (pow_pos lp.pos 2) np.pos)
    (Nat.Coprime.pow_left d (Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 (cop_of lp (by omega) (by omega)))
      (cop_of np (by omega) (by omega)))), F, _, du ρ, KF, cF, DihedralAuxiliaryChoice.er hX EllipticTateModule.br L.tateModuleGoodReduction₂ du' W oK t, bsF, lrg, lv, tg,
    ⟨hP, PU⟩, fun P' hP' h => ⟨hP', fun o => h fun q hq => o q (TS hq)⟩, fun P' h => (ine P' h).trans (Gal_anti N₀N),
    fr, qF⟩
end ModularityOverCMFields.Z
end
end
