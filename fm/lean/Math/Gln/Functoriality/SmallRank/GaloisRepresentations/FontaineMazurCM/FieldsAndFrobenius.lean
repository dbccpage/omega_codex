import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BigImageIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.GenericPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleFieldChebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (kp Spl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.PotentialModularityFields
variable {l : ℕ} [Fact l.Prime]

theorem top_mem (x : G) : x ∈ Gal (⊥ : Fld) := CharactersWithLocalConditions.mem_Gal.2 fun y hy => by
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hy
  exact x.commutes r

theorem exists_galoisClosure_unramIn_split {F K : Fld} (h : F ≤ K) (fK : FiniteDimensional ℚ K) : ∃ L : Fld, GalOver F L ∧ K ≤ L ∧
    FiniteDimensional ℚ L ∧ (UnramIn l K → UnramIn l L) ∧
    ∀ P : Ideal Zb, (∀ x ∈ Gal F, Dec (x • P) ≤ Gal K) → Dec P ≤ Gal L := by
  obtain ⟨N, fN, le, nm, -⟩ := AutomorphyLiftingStatement.exists_normal' fK
  obtain ⟨L, fL, e⟩ := AutomorphyLiftingStatement.fld_of_sub (TotallyRealModularity.PotentialModularityFields₂.nc F K) fN fun g hg =>
    TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x _ => Gal_anti le (by simpa using nm x⁻¹ g hg)
  have h1 : K ≤ L := TotallyRealModularity.PotentialModularityFields₂.le_of_gal (e ▸ fun g hg => by simpa using TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 hg 1 (one_mem _))
  refine ⟨L, ⟨h.trans h1, fun g hg a ha => ?_⟩, h1, fL, fun u P hP hl g hg => ?_,
    fun P hP g hg => ?_⟩ <;> rw [e] at * <;> refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x hx => ?_
  · simpa [mul_assoc] using TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 ha (g⁻¹ * x) (mul_mem (inv_mem hg) hx)
  · exact u (x⁻¹ • P) (TotallyRealModularity.SolubleFieldChebotarev.max_smul hP _) ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 hl) (AutomorphyLiftingStatement.mem_Ine_smul.2 (by simpa [mul_assoc] using hg))
  · exact hP _ (inv_mem hx) (AutomorphyLiftingStatement.mem_Dec_smul.2 (by simpa [mul_assoc] using hg))

theorem frob_conj {p : ℕ} (hp : p.Prime) {Q : Ideal Zb} (hQ : Q.IsMaximal) (pQ : (p : Zb) ∈ Q) {φ : G}
    (h : IsFrob ⊥ Q φ) (x : G) : IsFrob ⊥ (x • Q) (x * φ * x⁻¹) :=
  ModularityOverCMFields.FrobeniusPolynomialPairs.frob_x h x (top_mem _) ((AutomorphyLiftingStatement.card_bot hp (ModularityOverCMFields.FrobeniusPolynomialPairs.max_x hQ x) (ModularityOverCMFields.FrobeniusPolynomialPairs.mem_x pQ x)).trans
    (AutomorphyLiftingStatement.card_bot hp hQ pQ).symm)

theorem frob_diff {Q : Ideal Zb} (hQ : Q.IsMaximal) {φ ψ : G} (h : IsFrob ⊥ Q φ)
    (h' : IsFrob ⊥ Q ψ) : φ⁻¹ * ψ ∈ Ine Q := by
  have := hQ
  have e := (WeilDeligneTheory.isDeg_iff h).1 (WeilDeligneTheory.frob_iff.1 h')
  simpa using e.1

theorem modLCyclotomic_mul (a b : G) : eb l (a * b) = eb l a * eb l b := by
  have e : EllipticTateModule.ez l (a * b) = EllipticTateModule.ez l a * EllipticTateModule.ez l b := map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv
  simp only [eb, e, Units.val_mul, map_mul]

theorem modLCyclotomic_eq_one_of_mem_cyclotomic {g : G} (h : g ∈ Gal (cyc l)) : eb l g = 1 := by
  have e := EllipticTateModule.BigImagePersistence.mem_cyc.1 h
  have e2 : PadicInt.toZMod (EllipticTateModule.ez l g : ℤ_[l]) = 1 := by
    have := congrArg (fun u : (ZMod l)ˣ => (u : ZMod l)) e
    simpa [← EllipticTateModule.BigImagePersistence.um_ez_eq_modCyclotomicCharacter, EllipticTateModule.um] using this
  rw [eb, EllipticTateModule.InertiaUnipotent.res, e2, map_one]

theorem modLCyclotomic_frobenius {q : ℕ} (hp : q.Prime) (hql : q ≠ l) {Q : Ideal Zb} (hm : Q.IsMaximal) (pQ : (q : Zb) ∈ Q) {σ : G}
    (h : IsFrob ⊥ Q σ) : eb l σ = (q : kl l) := by
  have q0 : EllipticTateModule.normOfPlaceUnder ⊥ Q = q := AutomorphyLiftingStatement.card_bot hp hm pQ
  have lP : (l : Zb) ∉ Q := fun c => by
    have h1 := Int.natCast_dvd_natCast.1 ((AutomorphyLiftingStatement.int_mem hp hm pQ l).1 (by simpa using c))
    exact hql ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).1 h1)
  unfold eb
  rw [TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob inferInstance hm lP h, q0, map_natCast, map_natCast]

theorem genericPrime_of_frobenius_conj {k X : Fld} {R : Rep 2 (Ol l)} {q₀ q : ℕ} (hR : IsHom (Gal k) (red R)) (g₀ : L.IsDecomposedGenericPrime k (red R) q₀)
    (gX : GalOver ⊥ X) (kX : k ≤ X) (cX : cyc l ≤ X) (rX : ∀ g ∈ Gal X, red R g = 1) {Q₀ Q : Ideal Zb} {σ φ : G}
    (mQ₀ : Q₀.IsMaximal) (q₀Q : (q₀ : Zb) ∈ Q₀) (fσ : IsFrob ⊥ Q₀ σ) (qp : q.Prime) (ql : q ≠ l) (sq : EllipticTateModule.SplC q k)
    (mQ : Q.IsMaximal) (qQ : (q : Zb) ∈ Q) (fφ : IsFrob ⊥ Q φ) (hσφ : σ⁻¹ * φ ∈ Gal X)
    (un : ∀ Q' : Ideal Zb, Q'.IsMaximal → (q : Zb) ∈ Q' → ∀ g ∈ Ine Q' ⊓ Gal k, red R g = 1) : L.IsDecomposedGenericPrime k (red R) q := by
  obtain ⟨p0, l0, s0, t0, c0⟩ := g₀
  have hfr : ∀ (H : Ideal Zb) (g : G), H.IsMaximal → IsFrob ⊥ H g → g ∈ Dec H := fun H g m f => by
    have := m
    exact (WeilDeligneTheory.frob_loc f).1
  have key : ∀ (Q₁ : Ideal Zb) (φ₁ : G), Q₁.IsMaximal → (q : Zb) ∈ Q₁ → IsFrob ⊥ Q₁ φ₁ →
      ∃ (Q₂ : Ideal Zb) (φ₂ : G), Q₂.IsMaximal ∧ (q₀ : Zb) ∈ Q₂ ∧ IsFrob ⊥ Q₂ φ₂ ∧ red R φ₁ = red R φ₂ := by
    intro Q₁ φ₁ m₁ h₁ f₁
    obtain ⟨x, rfl⟩ := AutomorphyLiftingStatement.same_bot qp mQ m₁ qQ h₁
    have f2 := frob_conj qp mQ qQ fφ x
    have f3 := frob_conj p0 mQ₀ q₀Q fσ x
    have m₀ := ModularityOverCMFields.FrobeniusPolynomialPairs.max_x mQ₀ x
    have h₀ := ModularityOverCMFields.FrobeniusPolynomialPairs.mem_x q₀Q x
    refine ⟨x • Q₀, x * σ * x⁻¹, m₀, h₀, f3, ?_⟩
    have a : x * φ * x⁻¹ ∈ Gal k := sq _ m₁ h₁ (hfr _ _ m₁ f2)
    have b : φ₁ ∈ Gal k := sq _ m₁ h₁ (hfr _ _ m₁ f₁)
    have c : x * σ * x⁻¹ ∈ Gal k := s0 _ m₀ h₀ (hfr _ _ m₀ f3)
    have i := frob_diff m₁ f2 f₁
    have e1 : red R φ₁ = red R (x * φ * x⁻¹) := by
      have := hR _ a _ ((Gal k).mul_mem ((Gal k).inv_mem a) b)
      rw [mul_inv_cancel_left, un _ m₁ h₁ _ ⟨i, (Gal k).mul_mem ((Gal k).inv_mem a) b⟩, mul_one] at this
      exact this
    have d : (x * σ * x⁻¹)⁻¹ * (x * φ * x⁻¹) ∈ Gal X := by
      have := gX.2 x (top_mem x) _ hσφ
      simpa [mul_assoc] using this
    have e2 : red R (x * φ * x⁻¹) = red R (x * σ * x⁻¹) := by
      have := hR _ c _ (Gal_anti kX d)
      rw [mul_inv_cancel_left, rX _ d, mul_one] at this
      exact this
    exact e1.trans e2
  have heq : (q : kl l) = (q₀ : kl l) := by
    rw [← modLCyclotomic_frobenius qp ql mQ qQ fφ, ← modLCyclotomic_frobenius p0 l0 mQ₀ q₀Q fσ,
      show φ = σ * (σ⁻¹ * φ) by group, modLCyclotomic_mul, modLCyclotomic_eq_one_of_mem_cyclotomic (Gal_anti cX hσφ), mul_one]
  refine ⟨qp, ql, sq, heq ▸ t0, fun Q₁ Q₁' φ₁ φ₁' m m' h h' f f' =>
    ⟨un Q₁ m h, fun α β α' β' e e' => ?_⟩⟩
  obtain ⟨Q₂, φ₂, a1, a2, a3, a4⟩ := key Q₁ φ₁ m h f
  obtain ⟨Q₂', φ₂', b1, b2, b3, b4⟩ := key Q₁' φ₁' m' h' f'
  rw [heq]
  exact (c0 Q₂ Q₂' φ₂ φ₂' a1 b1 a2 b2 a3 b3).2 α β α' β' (a4 ▸ e) (b4 ▸ e')

theorem box_up {k F : Fld} {P : Ideal Zb} {R : Rep 2 (Ol l)} (fF : FiniteDimensional ℚ F) (kF : k ≤ F)
    (hb : TameTaylorWilesSystems.Box 2 1 k P R) : TameTaylorWilesSystems.Box 2 1 F P R := by
  obtain ⟨c, M, d, hw⟩ := hb
  have le : AutomorphyLiftingStatement.loc F P ≤ AutomorphyLiftingStatement.loc k P := inf_le_inf_left _ (Gal_anti kF)
  have e : Iso (AutomorphyLiftingStatement.loc F P) (gen R) (gen R) := ⟨1, fun h _ => by simp⟩
  exact ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fF le e c, M, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fF le e d, hw⟩

theorem largeImage_of_unramified_extension {k K : Fld} {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (l5 : 5 ≤ l) (kK : k ≤ K)
    (fK : FiniteDimensional ℚ K) (uK : UnramIn l K) (kp2 : TotallyRealModularity.UnramifiedExtensionKeepsSLTwo) (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r)
    (hd : TotallyRealModularity.DualRed (Gal k) R r) (hI : ImA k (red R)) : ImA K (red R) := by
  obtain ⟨L, gL, KL, fL, uL, -⟩ := exists_galoisClosure_unramIn_split (l := l) kK fK
  obtain ⟨-, sl, -⟩ := kp2 l k L r l5 fL gL (uL uK) res
  obtain ⟨X, h1, h2⟩ := hI
  refine ⟨X, fun g hg => h1 g ⟨Gal_anti kK hg.1, hg.2⟩, fun s hs => ?_⟩
  obtain ⟨g, ⟨hgk, hgc⟩, e⟩ := h2 s hs
  have d1 : (r g).val.det = 1 := (res.det g hgk).trans (TotallyRealModularity.SLTwoPerfect.eb_eq_one_of_mem_Gal_cyc hgc)
  obtain ⟨g', ⟨hL, hc⟩, e'⟩ := sl (r g) d1
  have hgK := Gal_anti KL hL
  refine ⟨g', ⟨hgK, hc⟩, ?_⟩
  have : red R g' = red R g := by
    obtain ⟨i, Y, hY⟩ := hd
    apply Units.ext
    rw [hY g' (Gal_anti kK hgK), hY g hgk, e']
  rw [this]
  exact e

end ModularityOverCMFields.PotentialModularityFields
