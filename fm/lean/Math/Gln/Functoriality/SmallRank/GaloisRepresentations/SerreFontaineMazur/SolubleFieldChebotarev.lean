import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ SplC IsComplexConjugation₄ tf)
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.PotentialModularityFields₂
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.SolubleFieldChebotarev
variable {l : ℕ} [Fact l.Prime]

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (g : G) : (g • P).IsMaximal := by
  have : g • P = P.comap (MulSemiringAction.toRingEquiv G Zb g⁻¹) := by
    ext x; rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; rfl
  rw [this]; infer_instance

theorem cc_conj {c : G} (h : IsComplexConjugation₄ c) (x : G) : IsComplexConjugation₄ (x * c * x⁻¹) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.comp (x⁻¹ : G).toAlgHom.toRingHom, fun z => by simpa using hφ (x⁻¹ z)⟩

theorem dec_smul {F K : Fld} (g : GalOver F K) {P : Ideal Zb} {x : G} (hx : x ∈ Gal F) (h : Dec P ≤ Gal K) :
    Dec (x • P) ≤ Gal K := fun y hy => by simpa [mul_assoc] using g.2 x hx _ (h (mem_Dec_smul.1 hy))

theorem inertia_smul_le_of_galois {F K : Fld} (g : GalOver F K) {P : Ideal Zb} {x : G} (hx : x ∈ Gal F) (h : Ine P ≤ Gal K) :
    Ine (x • P) ≤ Gal K := fun y hy => by simpa [mul_assoc] using g.2 x hx _ (h (mem_Ine_smul.1 hy))

theorem core {F K : Fld} (h : F ≤ K) (tK : TR K) : ∃ L : Fld, GalOver F L ∧ K ≤ L ∧ TR L ∧
    (UnramIn l K → UnramIn l L) ∧ ∀ P : Ideal Zb, (∀ x ∈ Gal F, Dec (x • P) ≤ Gal K) → Dec P ≤ Gal L := by
  obtain ⟨N, fN, le, nm, -⟩ := exists_normal' tK.1
  obtain ⟨L, fL, e⟩ := fld_of_sub (nc F K) fN fun g hg => mem_normalCore_gal_iff.2 fun x _ => Gal_anti le (by simpa using nm x⁻¹ g hg)
  have h1 : K ≤ L := le_of_gal (e ▸ fun g hg => by simpa using mem_normalCore_gal_iff.1 hg 1 (one_mem _))
  refine ⟨L, ⟨h.trans h1, fun g hg a ha => ?_⟩, h1, PolarisedDeformation.hf.tr_of fL fun c hc => ?_, fun u P hP hl g hg => ?_,
    fun P hP g hg => ?_⟩ <;> rw [e] at * <;> refine mem_normalCore_gal_iff.2 fun x hx => ?_
  · simpa [mul_assoc] using mem_normalCore_gal_iff.1 ha (g⁻¹ * x) (mul_mem (inv_mem hg) hx)
  · simpa using PolarisedDeformation.hf.tr_conj tK (cc_conj hc x⁻¹)
  · exact u (x⁻¹ • P) (max_smul hP _) ((nat_smul_mem _ _).2 hl) (mem_Ine_smul.2 (by simpa [mul_assoc] using hg))
  · exact hP _ (inv_mem hx) (mem_Dec_smul.2 (by simpa [mul_assoc] using hg))

theorem exists_soluble_totallyReal_unramified_absorbing {F N : Fld} (tF : TR F) (uF : UnramIn l F) (fN : FiniteDimensional ℚ N) (uN : UnramIn l N) :
    ∃ E : Fld, SolStep F E ∧ TR E ∧ UnramIn l E ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc E P ≤ Gal N := by
  have : NumberField F := { to_finiteDimensional := tF.1 }
  have := tF.2
  obtain ⟨M, fM, le, nm, u⟩ := exists_normal' (fd_sup tF.1 fN)
  have uM := u l (unram_sup uF uN)
  choose R hR ho using WeilDeligneTheory.exists_over F
  have fin : {v : Pl F | v.asIdeal ∣ Ideal.span {(l : 𝓞 F)}}.Finite := Ideal.finite_factors (by
    simpa using (Fact.out : l.Prime).ne_zero)
  obtain ⟨E, sE, -, lE, rE⟩ := WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂ F F inferInstance
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ fin.toFinset Finset.univ R (fun _ => M)
    (fun _ => True) fun v _ => ⟨hR v, ho v, le_sup_left.trans le, fM, fun g hg h hh =>
      ⟨(Dec _).mul_mem ((Dec _).mul_mem hg.1 hh.1) ((Dec _).inv_mem hg.1), nm g h hh.2⟩⟩
  have gE : GalOver F E := WeilDeligneTheory.SolStep.galOver sE
  have key : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P, (g ∈ Gal E ↔ g ∈ Gal M) := fun P hP hl g hg => by
    have hv : pl F P hP ∈ fin.toFinset := by
      exact fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 ((nat_mem_under F P l).2 hl))
    have := hR (pl F P hP)
    obtain ⟨x, hx, e⟩ := CharactersWithLocalConditions.trans_primes F (R (pl F P hP)) P (ho _)
    have d : x⁻¹ * g * x ∈ Dec (R (pl F P hP)) := mem_Dec_smul.1 (e ▸ hg)
    have a := lE _ hv
    constructor
    · intro h
      have : x⁻¹ * g * x ∈ loc E (R (pl F P hP)) := ⟨d, by simpa using gE.2 x⁻¹ (inv_mem hx) g h⟩
      rw [a] at this
      have := nm x (x⁻¹ * g * x) this.2
      rwa [show x * (x⁻¹ * g * x) * x⁻¹ = g by group] at this
    · intro h
      have : x⁻¹ * g * x ∈ loc M (R (pl F P hP)) := ⟨d, by simpa using nm x⁻¹ g h⟩
      rw [← a] at this
      have := gE.2 x hx (x⁻¹ * g * x) this.2
      rwa [show x * (x⁻¹ * g * x) * x⁻¹ = g by group] at this
  refine ⟨E, sE, PolarisedDeformation.hf.tr_of sE.2.1 fun c ⟨φ, hc⟩ => ?_, fun P hP hl g hg => ?_, fun P hP hl g hg => ?_⟩
  · exact (rE _ (Finset.mem_univ _) (IsTotallyReal.isReal _) c ⟨φ, rfl, hc⟩).2 trivial
  · exact (key P hP hl g (Ine_le_Dec P hg)).2 (uM P hP hl hg)
  · exact Gal_anti (le_sup_right.trans le) ((key P hP hl g hg.1).1 hg.2)

theorem reps {F E : Fld} (g : GalOver F E) (fE : FiniteDimensional ℚ E) (T : Finset (Ideal Zb)) :
    ∃ S : Finset (Ideal Zb), (∀ P ∈ S, ∃ Q ∈ T, Same F Q P) ∧ ∀ Q ∈ T, ∀ x ∈ Gal F, ∃ P ∈ S, Same E P (x • Q) := by
  have : Finite (G ⧸ Gal E) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal E)
  have := Fintype.ofFinite (G ⧸ Gal E)
  refine ⟨((Finset.univ.filter fun y : G ⧸ Gal E => y.out ∈ Gal F) ×ˢ T).image fun p => p.1.out • p.2,
    fun P hP => ?_, fun Q hQ x hx => ?_⟩
  · obtain ⟨⟨y, Q⟩, h, rfl⟩ := Finset.mem_image.1 hP
    simp only [Finset.mem_product, Finset.mem_filter] at h
    exact ⟨Q, h.2, _, h.1.2, rfl⟩
  · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Gal E) x
    have m : (x : G ⧸ Gal E).out ∈ Gal F := e ▸ mul_mem hx (Gal_anti g.1 h.2)
    refine ⟨_, Finset.mem_image.2 ⟨((x : G ⧸ Gal E), Q), by simp [m, hQ], rfl⟩, x * h⁻¹ * x⁻¹,
      g.2 x hx _ (inv_mem h.2), ?_⟩
    simp [e, ← mul_smul, mul_assoc]

def ActsOnTorsionAsOneOrComplexConj (T : Fld) (r : Rep 2 (ZMod l)) (g : G) : Prop := ∃ c, (c = 1 ∨ IsComplexConjugation₄ c) ∧ c⁻¹ * g ∈ Gal T ∧ r g = r c
structure IsChebotarevAuxiliaryPlace (F E T Y : Fld) (B : Finset ℕ) (r : Rep 2 (ZMod l)) (P : Ideal Zb) : Prop where
  max : P.IsMaximal
  off : Off B P
  dec : Dec P ≤ Gal E
  ine : Ine P ≤ Gal Y
  fr : ∃ φ, IsFrob F P φ ∧ ActsOnTorsionAsOneOrComplexConj T r φ

theorem IsChebotarevAuxiliaryPlace.smul {F E T Y : Fld} {B : Finset ℕ} {r : Rep 2 (ZMod l)} {P : Ideal Zb} (tF : TR F) (hr : IsHom (Gal F) r)
    (gE : GalOver F E) (gT : GalOver F T) (gY : GalOver F Y) (h : IsChebotarevAuxiliaryPlace F E T Y B r P) {x : G} (hx : x ∈ Gal F) :
    IsChebotarevAuxiliaryPlace F E T Y B r (x • P) := by
  obtain ⟨φ, f, c, hc, a, b⟩ := h.fr
  have cF : c ∈ Gal F := hc.elim (fun e => e ▸ one_mem _) (PolarisedDeformation.hf.tr_conj tF)
  refine ⟨max_smul h.max x, (off_smul x).2 h.off, dec_smul gE hx h.dec, inertia_smul_le_of_galois gY hx h.ine, _,
    EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj hx f, x * c * x⁻¹, hc.imp (fun e => by simp [e]) (cc_conj · x), ?_, ?_⟩
  · simpa [mul_assoc] using gT.2 x hx _ a
  · rw [hr _ (mul_mem hx f.1) _ (inv_mem hx), hr _ hx _ f.1, hr _ (mul_mem hx cF) _ (inv_mem hx), hr _ hx _ cF, b]

theorem exT (hc : ChebotarevDegreeOne₂) {F E T Y : Fld} (B : Finset ℕ) {r : Rep 2 (ZMod l)} (hr : IsHom (Gal F) r) (hE : F ≤ E)
    (hY : E ≤ Y) (hT : T ≤ Y) (fY : FiniteDimensional ℚ Y) (kY : ∀ g ∈ Gal Y, r g = 1) :
    ∃ S : Finset (Ideal Zb), (∀ P ∈ S, IsChebotarevAuxiliaryPlace F E T Y B r P) ∧
      ∀ g ∈ Gal E, ActsOnTorsionAsOneOrComplexConj T r g → ∃ P ∈ S, ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal Y := by
  have : Finite (G ⧸ Gal Y) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal Y)
  have := PolarisedDeformation.hf.fd_le hY
  have := PolarisedDeformation.hf.fd_le hE
  have : NumberField E := { to_finiteDimensional := inferInstance }
  have ex : ∀ g ∈ Gal E, ActsOnTorsionAsOneOrComplexConj T r g → ∃ P, IsChebotarevAuxiliaryPlace F E T Y B r P ∧ ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal Y := by
    rintro g hg ⟨c, h1, h2, h3⟩
    obtain ⟨P, m, o, d, i, φ, f, e⟩ := hc E Y hY fY g hg B
    have q := EllipticTateModule.TeichmullerQuadraticTwisting.qe (P := P) hE (inf_le_left.trans d)
    have f' : IsFrob F P φ := ⟨Gal_anti hE f.1, fun x => by
      have := f.2 x
      rwa [show Nat.card (𝓞 E ⧸ P.under (𝓞 E)) = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) from q] at this⟩
    refine ⟨P, ⟨m, o, d, i, φ, f', c, h1, ?_, ?_⟩, φ, frob_Dec f, e⟩
    · simpa [mul_assoc] using mul_mem h2 (inv_mem (Gal_anti hT e))
    · have := hr φ f'.1 _ (Gal_anti (hE.trans hY) e)
      rw [mul_inv_cancel_left, kY _ e, mul_one] at this
      rw [← this, h3]
  let I := {q : G ⧸ Gal Y // ∃ g ∈ Gal E, ActsOnTorsionAsOneOrComplexConj T r g ∧ (g : G ⧸ Gal Y) = q}
  have ex' : ∀ q : I, ∃ P, IsChebotarevAuxiliaryPlace F E T Y B r P ∧ ∃ φ ∈ Dec P, (φ : G ⧸ Gal Y) = q.1 := fun ⟨_, g, a, b, e⟩ => by
    obtain ⟨P, h, φ, d, m⟩ := ex g a b
    exact ⟨P, h, φ, d, (QuotientGroup.eq.2 m).trans e⟩
  choose f hf hf' using ex'
  have := Fintype.ofFinite I
  refine ⟨Finset.univ.image f, fun P hP => ?_, fun g a b => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hP
    exact hf q
  · obtain ⟨φ, d, e⟩ := hf' ⟨g, g, a, b, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), φ, d, QuotientGroup.eq.1 e⟩
end TotallyRealModularity.SolubleFieldChebotarev
