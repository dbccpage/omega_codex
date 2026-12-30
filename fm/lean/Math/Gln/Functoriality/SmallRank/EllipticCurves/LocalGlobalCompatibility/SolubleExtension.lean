import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces
variable {F X Y : Fld} [NumberField F]
theorem exists_soluble_extension_two_conditions (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) (hF : TR F) (fX : FiniteDimensional ℚ X) (gX : GalOver F X)
    (fY : FiniteDimensional ℚ Y) (gY : GalOver F Y) (v₀ : HeightOneSpectrum (𝓞 F))
    (U : Set (Ideal Zb)) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (hU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U) :
    ∃ K : Fld, SolStep F K ∧ TR K ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal), ¬ Off B P →
      (P ∈ U → TotallyRealModularity.pl F P hP ≠ v₀ → loc K P = loc X P) ∧ (P ∈ U → TotallyRealModularity.pl F P hP = v₀ → loc K P = loc Y P) ∧
      (P ∉ U → loc K P = loc F P) := by
  choose Pv hPv ho using WeilDeligneTheory.exists_over F
  obtain ⟨S, hS⟩ := exists_places F B hB
  let M : HeightOneSpectrum (𝓞 F) → Fld := fun v => if Pv v ∈ U then (if v = v₀ then Y else X) else F
  have gF : GalOver F F := ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  have gM : ∀ v, GalOver F (M v) ∧ FiniteDimensional ℚ (M v) := fun v => by
    by_cases h : Pv v ∈ U
    · by_cases c : v = v₀
      · have e : M v = Y := by simp only [M, if_pos h, if_pos c]
        rw [e]; exact ⟨gY, fY⟩
      · have e : M v = X := by simp only [M, if_pos h, if_neg c]
        rw [e]; exact ⟨gX, fX⟩
    · have e : M v = F := if_neg h
      rw [e]; exact ⟨gF, hF.1⟩
  obtain ⟨K, s, -, lK, rK⟩ := h21 F F inferInstance gF S Finset.univ Pv M (fun _ => True) fun v _ =>
    ⟨hPv v, ho v, (gM v).1.1, (gM v).2, fun g hg x hx =>
      ⟨(CharactersWithLocalConditions.Dec _).mul_mem ((CharactersWithLocalConditions.Dec _).mul_mem hg.1 hx.1) ((CharactersWithLocalConditions.Dec _).inv_mem hg.1), (gM v).1.2 g hg.2 x hx.2⟩⟩
  have gK := WeilDeligneTheory.SolStep.galOver s
  refine ⟨K, s, ⟨s.2.1, ⟨fun v => ?_⟩⟩, fun P hP off => ?_⟩
  · have := s.2.1
    have := CharactersWithLocalConditions.nf K
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    obtain ⟨φ, hφ⟩ := exists_ext K v.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have h4 := (rK _ (Finset.mem_univ _) (hF.2.isReal _) c ⟨φ, rfl, hc⟩).2 trivial
    ext x
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hφ, ← hc, mem_Gal.1 h4 x x.2]
  · have : ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal := by
      simp only [Off, not_forall, not_not] at off
      obtain ⟨p, hp, hp', hpP⟩ := off
      have := hP
      exact ⟨placeUnderMaximalIdeal₃ F P, (hS _).2 ⟨p, hp, (nat_mem_under F P p).2 hpP⟩, rfl⟩
    obtain ⟨v, hv, hv'⟩ := this
    have pv : TotallyRealModularity.pl F P hP = v := HeightOneSpectrum.ext hv'
    have := hPv v
    have := hP
    obtain ⟨g, hg, rfl⟩ := trans_primes F (Pv v) P ((ho v).trans hv'.symm)
    have e : loc K (g • Pv v) = loc (M v) (g • Pv v) := by
      ext x
      rw [loc_smul gK hg, loc_smul (gM v).1 hg, lK v hv]
    have e' : g • Pv v ∈ U ↔ Pv v ∈ U := ⟨fun h => by
      simpa using hU _ h g⁻¹ (inv_mem hg), fun h => hU _ h g hg⟩
    refine ⟨fun h c => ?_, fun h c => ?_, fun h => ?_⟩
    · have c' : v ≠ v₀ := fun z => c (pv.trans z)
      have : M v = X := by simp only [M, if_pos (e'.1 h), if_neg c']
      rw [e, this]
    · have c' : v = v₀ := pv.symm.trans c
      have : M v = Y := by simp only [M, if_pos (e'.1 h), if_pos c']
      rw [e, this]
    · rw [e, show M v = F from if_neg (fun h' => h (e'.2 h'))]


open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc in
theorem fixes_iwahori_of_inertia_trivial (S : SupercuspidalCorrespondenceExists) {x y : Pt} {s : G} (ov : Ov x y s) (π : Cusp x.k (Fin 2)) (πK : Cusp y.k (Fin 2))
    (r : Cusp.par y πK = resP x y s (Cusp.par x π)) {N : Fld} (nN : (Gal N).Normal)
    (kN : ∀ a ∈ Cusp.par x π, ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → a.1.1.1 g = a.1.1.1 1)
    (hI : Ine y.P ⊓ Gal y.k ≤ Gal N) : Fixes (πK.loc y.v) (AutomorphicRepresentationsGL.Iw y.v 2) := by
  have hk : ∀ a ∈ Cusp.par x π, ∀ g ∈ LocalInertiaGroup y.k y.P, a.1.1.1 (s⁻¹ * g * s) = a.1.1.1 1 := fun a ha g hg => by
    have c := hI hg
    have c' := nN.conj_mem _ c s⁻¹
    rw [inv_inv] at c'
    exact kN a ha _ (ov.memI.1 ⟨hg.1, Gal_anti ov.le hg.2⟩) c'
  have un : ∀ e ∈ Cusp.par y πK, IsUnramifiedIrreducible e.1.1 := fun e he => by
    rw [r] at he
    obtain ⟨b, hb, c, hc, rfl⟩ := res_mem he
    exact res_unr ov b.1.1 (hk b hb) c hc
  obtain ⟨a1, -⟩ := LocalCoefficients.locF_holds _ 2 πK y.v
  have g : (πK.loc y.v).Good := a1.1
  have R := recX LocalCoefficients.wlf (LocalCoefficients.Det.locP S) y
  have T := R.2.1 2 _ two_pos g
  by_cases j : ∃ e ∈ Cusp.par y πK, e.1.2 ≠ 0
  · obtain ⟨⟨⟨b, j⟩, t⟩, he, hj⟩ := j
    obtain ⟨e1, e2, -⟩ := shape ((LocalCoefficients.Det.parOps S 2 y πK).2.2.2.2.1) he hj
    have e2' : j = 1 := e2
    subst e2'
    exact T.2 (Or.inl (T.1.2 ⟨b, t, un _ he, e1⟩))
  · push_neg at j
    exact T.2 (Or.inr (((LocalCoefficients.Det.parOps S 2 y πK).2.2.2.2.2.1).2 fun e he => ⟨j e he, un e he⟩))
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule

variable {l : ℕ} [Fact l.Prime]
theorem cyclotomicCharacter_inertia_eq_one {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) : ez l g = 1 := by
  have := hP
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  have lp : (l : ℕ) ≠ 0 := (Fact.out : l.Prime).ne_zero
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ lp⟩
  by_cases n0 : n = 0
  · subst n0
    have : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  have out : ClassFieldsTheory.R.Out (l ^ n) P := fun m => hl (by
    have := hP.isPrime.mem_of_pow_mem n (by simpa using m)
    exact this)
  rw [InertiaCyclotomicReciprocity.toZModPow_ez_eq_ep n g, ClassFieldsTheory.R.modCyclotomicChar_eq_one_of_mem_inertia out hg]
  simp
theorem not_dihedralInducedData (hCh : Chebotarev) (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hI : T.AbelianInertiaImages) {k : Fld} {W : WeierstrassCurve Qb} {e}
    {ρ : Rep 2 ℤ_[l]} (o : IsEllipticCurveOver k W) (t : Tate k W e ρ) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (Y : GL (Fin 2) ℤ_[l]) (tri : ∀ g ∈ loc k P, (Y * ρ g * Y⁻¹).val 1 0 = 0 ∧ (Y * ρ g * Y⁻¹).val 0 0 = ez l g ∧
      (Y * ρ g * Y⁻¹).val 1 1 = 1) (ram : ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → ∃ g ∈ Ine P ⊓ Gal K, ρ g ≠ 1)
    {φ : G} (hφ : φ ∈ loc k P) (hq : ez l (φ * φ) ≠ 1) (hq1 : ez l φ ≠ 1) : ¬ EllipticTateModule.IsDihedralCurve k W := by
  rintro ⟨M, kM, two, B, hD⟩
  have := o.fd
  have Q := DihedralCaseInduction.quadraticExtensionNormal_of_relfinrank o.fd kM two
  have tr := fun {g : G} => DihedralCaseInduction.tr0 hCh hX hT hI o Q hD t (g := g)
  obtain ⟨hom, -⟩ := ((hX k W o).2.2.2.2 l).2 e ρ t
  have Zm : ∀ a ∈ Gal k, ∀ b ∈ Gal k, Y * ρ (a * b) * Y⁻¹ = (Y * ρ a * Y⁻¹) * (Y * ρ b * Y⁻¹) := fun a ha b hb => by
    rw [hom a ha b hb]; group
  have Zt : ∀ g ∈ Gal k, g ∉ Gal M → (Y * ρ g * Y⁻¹).val.trace = 0 := fun g hg hgM => by
    have := Matrix.trace_units_conj Y (ρ g).val
    rw [Units.val_mul, Units.val_mul, this]
    exact tr hg hgM
  obtain ⟨i, ⟨iI, iM⟩, iρ⟩ := ram M kM Q.fd
  have iD : i ∈ loc k P := ⟨Ine_le_Dec P iI, Gal_anti kM iM⟩
  obtain ⟨i1, i2, i3⟩ := tri i iD
  rw [cyclotomicCharacter_inertia_eq_one hP hl iI, Units.val_one] at i2
  set b := (Y * ρ i * Y⁻¹).val 0 1 with hb
  have b0 : b ≠ 0 := fun z => iρ (by
    have : Y * ρ i * Y⁻¹ = 1 := Units.ext (by
      ext a c; fin_cases a <;> fin_cases c <;> simp_all [Matrix.one_apply])
    have e2 : ρ i = Y⁻¹ * (Y * ρ i * Y⁻¹) * Y := by group
    rw [e2, this]; group)
  have up : ∀ g ∈ Gal k, g ∉ Gal M → (Y * ρ g * Y⁻¹).val 1 0 = 0 := fun g hg hgM => by
    have h1 := Zt g hg hgM
    have gi : g * i ∉ Gal M := fun m => hgM (by simpa using mul_mem m (inv_mem iM))
    have h2 := Zt (g * i) (mul_mem hg iD.2) gi
    rw [Zm g hg i iD.2, Units.val_mul, Matrix.trace_fin_two] at h2
    rw [Matrix.trace_fin_two] at h1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, i1, i2, i3] at h2
    have : (Y * ρ g * Y⁻¹).val 1 0 * b = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.1 this).resolve_right b0
  have dg : ∀ g₁ ∈ Gal k, g₁ ∉ Gal M → ∀ g₂ ∈ Gal k, g₂ ∉ Gal M →
      (Y * ρ (g₁ * g₂) * Y⁻¹).val 0 0 = (Y * ρ (g₁ * g₂) * Y⁻¹).val 1 1 := fun g₁ h₁ m₁ g₂ h₂ m₂ => by
    have t₁ := Zt g₁ h₁ m₁
    have t₂ := Zt g₂ h₂ m₂
    rw [Matrix.trace_fin_two] at t₁ t₂
    rw [Zm g₁ h₁ g₂ h₂, Units.val_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, up g₁ h₁ m₁, up g₂ h₂ m₂]
    linear_combination (-(Y * ρ g₂ * Y⁻¹).val 1 1) * t₁ + (Y * ρ g₁ * Y⁻¹).val 0 0 * t₂
  obtain ⟨s, sk, sM⟩ := Q.ne
  by_cases c : φ ∈ Gal M
  · have a1 : φ * s ∉ Gal M := fun m => sM (by simpa using mul_mem (inv_mem c) m)
    have a2 : s⁻¹ ∉ Gal M := fun m => sM (by simpa using inv_mem m)
    have := dg _ (mul_mem hφ.2 sk) a1 _ (inv_mem sk) a2
    rw [mul_inv_cancel_right, (tri φ hφ).2.1, (tri φ hφ).2.2] at this
    exact hq1 (Units.ext this)
  · have := dg _ hφ.2 c _ hφ.2 c
    have m : φ * φ ∈ loc k P := mul_mem hφ hφ
    rw [(tri _ m).2.1, (tri _ m).2.2] at this
    exact hq (Units.ext this)
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces
variable {F : Fld} [NumberField F] {l : ℕ} [Fact l.Prime]
abbrev ExceptionalPlaceSet (F E₀ : Fld) (W : WeierstrassCurve Qb) : Set (Ideal Zb) := BadOrRamifiedPlaces F E₀ W W 1 1 ∅
theorem mem_exceptionalPlaceSet_iff {E₀ : Fld} {W : WeierstrassCurve Qb} {P : Ideal Zb} :
    P ∈ ExceptionalPlaceSet F E₀ W ↔ P.IsMaximal ∧ ¬ ((∃ a, GoodAt F W P a) ∧ Ine P ⊓ Gal F ≤ Gal E₀) := by
  constructor
  · rintro ⟨h, -, a, -, b⟩
    exact ⟨h, fun c => b ⟨c.1, c.1, c.2⟩⟩
  · rintro ⟨h, b⟩
    have one : ((1 : ℕ) : Zb) ∉ P := by simpa using (Ideal.ne_top_iff_one P).1 h.ne_top
    exact ⟨h, fun z => z, one, one, fun c => b ⟨c.1, c.2.2⟩⟩
theorem field_K (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) (hB : T.GoodReductionBasics) (hF : TR F) {W : WeierstrassCurve Qb} (oW : IsEllipticCurveOver F W) {E₀ X Y : Fld}
    {d : ℕ} {δ : Qb} (h7 : d % 8 = 7) (hδ : δ ^ 2 = -(d : Qb)) (hE : E₀ = IntermediateField.adjoin ℚ {δ})
    (real : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ F ∧ x ^ 2 = m)
    (fX : FiniteDimensional ℚ X) (gX : GalOver F X) (fY : FiniteDimensional ℚ Y) (gY : GalOver F Y)
    (XE : Gal X ≤ Gal E₀) (YE : Gal Y ≤ Gal E₀) (XC : Gal X ≤ Gal (cyc (l ^ 2))) (YC : Gal Y ≤ Gal (cyc (l ^ 2)))
    (spl : SplC l (F ⊔ E₀)) (hlU : ∀ P ∈ ExceptionalPlaceSet F E₀ W, (l : Zb) ∉ P) (v₀ : HeightOneSpectrum (𝓞 F)) :
    ∃ K : Fld, F ≤ K ∧ FiniteDimensional ℚ K ∧ TR K ∧ IsAdmissibleBasePair K E₀ ∧ SplC l (K ⊔ E₀) ∧ IsAuxiliaryLevelSet l K E₀ (ExceptionalPlaceSet F E₀ W) ∧
      (∀ (P : Ideal Zb) (hP : P.IsMaximal), P ∈ ExceptionalPlaceSet F E₀ W → pl F P hP ≠ v₀ → loc K P = loc X P) ∧
      (∀ (P : Ideal Zb) (hP : P.IsMaximal), P ∈ ExceptionalPlaceSet F E₀ W → pl F P hP = v₀ → loc K P = loc Y P) := by
  have d0 : 0 < d := by omega
  have im : ImaginaryQuadratic E₀ := ⟨d, δ, d0, hδ, hE⟩
  have fE := im.fd
  let U := ExceptionalPlaceSet F E₀ W
  have invU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U := smul_mem_badOrRamifiedPlaces hB oW oW im fun _ h => h.elim
  obtain ⟨B₁, hB₁⟩ : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P := exists_finset_badOrRamifiedPlaces hB oW oW d0 hδ hE
  let B : Finset ℕ := (B₁ ∪ {l}).filter Nat.Prime
  have offB : ∀ P : Ideal Zb, (P ∈ U ∨ (l : Zb) ∈ P) → ¬ Off B P := by
    intro P h o
    have o' : ∀ p ∈ B₁ ∪ {l}, p.Prime → (p : Zb) ∉ P := fun p hp pp =>
      o p (Finset.mem_filter.2 ⟨hp, pp⟩) pp
    rcases h with h | h
    · exact hB₁ P h fun p hp => o' p (by simp [hp])
    · exact o' l (by simp) Fact.out h
  obtain ⟨K, sK, tK, hK⟩ := exists_soluble_extension_two_conditions h21 hF fX gX fY gY v₀ U B (by simp [B]) invU
  have FK : F ≤ K := sK.1
  have fK : FiniteDimensional ℚ K := sK.2.1
  have GK : Gal K ≤ Gal F := Gal_anti FK
  have locl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P = loc F P := fun P hP h =>
    (hK P hP (offB P (.inr h))).2.2 fun w => hlU P w h
  have locU : ∀ P ∈ U, loc K P ≤ Gal E₀ ∧ loc K P ≤ Gal (cyc (l ^ 2)) := fun P hP => by
    have hP' : P.IsMaximal := (mem_exceptionalPlaceSet_iff.1 hP).1
    obtain ⟨a, b, -⟩ := hK P hP' (offB P (.inl hP))
    by_cases c : pl F P hP' = v₀
    · rw [b hP c]
      exact ⟨(inf_le_right).trans YE, (inf_le_right).trans YC⟩
    · rw [a hP c]
      exact ⟨(inf_le_right).trans XE, (inf_le_right).trans XC⟩
  have unrE : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal E₀ := fun P hP x hx => by
    by_cases a : P ∈ U
    · exact (locU P a).1 ⟨Ine_le_Dec P hx.1, hx.2⟩
    · have hg : (∃ a, GoodAt F W P a) ∧ Ine P ⊓ Gal F ≤ Gal E₀ := by
        by_contra c
        exact a (mem_exceptionalPlaceSet_iff.2 ⟨hP, c⟩)
      exact hg.2 ⟨hx.1, GK hx.2⟩
  have bsK : IsAdmissibleBasePair K E₀ := by
    obtain ⟨m, x, a, b, c⟩ := real
    exact bs tK ⟨d, δ, h7, hδ, hE⟩ unrE ⟨m, x, a, FK b, c⟩
  refine ⟨K, FK, fK, tK, bsK, spl_up spl locl, ⟨fun P h => (mem_exceptionalPlaceSet_iff.1 h).1, hlU, ⟨B₁, hB₁⟩,
    fun P h g hg => invU P h g (GK hg), fun P h => (locU P h).1, fun P h => (locU P h).2⟩, ?_, ?_⟩
  · exact fun P hP h c => (hK P hP (offB P (.inl h))).1 h c
  · exact fun P hP h c => (hK P hP (offB P (.inl h))).2.1 h c
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
