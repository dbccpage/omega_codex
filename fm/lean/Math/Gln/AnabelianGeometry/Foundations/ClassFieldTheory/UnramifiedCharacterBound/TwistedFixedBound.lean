import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.TwistedConjugate

noncomputable section

namespace PadicSections
namespace G

open HE Classical

theorem twistedFixedCharsOfStableField_holds : TwistedFixedCharsOfStableField := by
  intro hB hF hG p ka E _ _ _ hS r hr hrp x hx hpr N hN s hs b b' hbb hbroot hcyc
  haveI : Finite ka := hS.2.1
  haveI : CharP ka p := hS.2.2.1
  obtain ⟨L, hL, hK, hT, hgeo, hkeep⟩ := hG p ka E hS x hx N hN
  letI := SubfieldInclusionAlgebra hL
  obtain ⟨_, _, Φ, hΦ, _, hΦs⟩ := hB p hS.1 ka E hS.2.2.2.1 L hL hK hT
  have hs' : ∀ h : HE.GK E, h ∈ GeometricSpanWith p N x ↔ s⁻¹ * h * s⁻¹⁻¹ ∈ GeometricSpanWith p N x := by
    intro h
    rw [inv_inv]
    constructor
    · intro hh
      apply (hs _).mpr
      simpa [mul_assoc] using hh
    · intro hh
      have := (hs _).mp hh
      simpa [mul_assoc] using this
  have hkeep' : ∀ z : HE.Cl E, s⁻¹ z ∈ L ↔ z ∈ L := hkeep s⁻¹ hs'
  obtain ⟨σ, hσ, hσΦ⟩ := hΦs s⁻¹ hkeep'
  have hσK : ∀ z : L, (z : HE.Cl E) ∈ Set.range (algebraMap E (HE.Cl E)) → σ.σ z = z := by
    rintro z ⟨a, ha⟩
    apply Subtype.ext
    rw [hσ z, ← ha]
    exact (s⁻¹).commutes a
  have hσroot : ∀ (c : ℕ) (z : L), z ^ (r ^ c) = 1 → σ.σ z = z ^ (PadicInt.appr b' c) := by
    intro c z hz
    have hz' : (z : HE.Cl E) ^ (r ^ c) = 1 := by
      have := congrArg (fun w : L => (w : HE.Cl E)) hz
      simpa using this
    apply Subtype.ext
    rw [hσ z]
    push_cast
    exact inv_apply_rootOfUnity_eq_pow_appr s hbb hcyc c z hz'
  have hb'root : ∀ n : ℕ, 1 ≤ n → b' ^ n ≠ 1 := by
    intro n hn h
    apply hbroot n hn
    have e : (b * b') ^ n = 1 := by rw [hbb, one_pow]
    rw [mul_pow, h, mul_one] at e
    exact e
  obtain ⟨C, hC⟩ := hF p hS.1 ka E hS.2.2.2.1 L hL hK hT r hr hrp σ hσK b' hb'root hσroot
  refine ⟨C, fun c => ?_⟩
  obtain ⟨hfin, hcard⟩ := hC c
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prime_pow_of_functionFieldSetting hS hr.out hrp c
  have hz : ζ ^ (r ^ c) = 1 := hζ.pow_eq_one
  have hr0 : 0 < r := hr.out.pos
  have hn1 : 1 ≤ r ^ c := Nat.one_le_pow _ _ hr0
  have hnp : ¬ p ∣ r ^ c := by
    intro hd
    have h1 := hS.1.dvd_of_dvd_pow hd
    exact hrp ((Nat.prime_dvd_prime_iff_eq hS.1 hr.out).mp h1).symm
  obtain ⟨hΦt, _, hΦeq, _⟩ := hΦ (r ^ c) hn1 hnp
  have hUr : ∀ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)), IsUnramifiedCharModPrimePow p r c N x ψ →
      IsUnramifiedGeometricCharacter (r ^ c) L (RootOfUnityValuedChar N x ζ ψ) := by
    rintro ψ ⟨⟨N', hN'o, hN'⟩, hin⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg h hh
      exact rootOfUnityValuedChar_mul ζ hz hr0 ψ ((hgeo g).mpr hg) ((hgeo h).mpr hh)
    · intro g _
      exact rootOfUnityValuedChar_pow ζ hz ψ g
    · refine ⟨N', isOpen_of_isOpenNormalGalois hN'o, fun g hgN hgL => ?_⟩
      have hgH := (hgeo g).mpr hgL
      rw [rootOfUnityValuedChar_mem ζ ψ hgH, hN' ⟨g, hgH⟩ hgN]
      simp
    · intro w hw g hgL hI
      have hgH := (hgeo g).mpr hgL
      rw [rootOfUnityValuedChar_mem ζ ψ hgH, hin ⟨g, hgH⟩ w hw (isInertiaElement_of_inertAt hI)]
      simp
  let f : {ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)) //
        IsUnramifiedCharModPrimePow p r c N x ψ ∧ ∀ h : GeometricSpanWith p N x,
          ψ h = ψ ⟨s * h * s⁻¹, (hs h).mp h.2⟩ ^ (PadicInt.appr b' c)} →
      {D : B.PicardZero (ClosureConstantField (K := E) p) L //
        (r ^ c) • D = 0 ∧ B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ D = D} :=
    fun ψ => ⟨Φ (r ^ c) (RootOfUnityValuedChar N x ζ ψ.1), hΦt _ (hUr _ ψ.2.1), by
      rw [← hσΦ (r ^ c) hn1 hnp _ (hUr _ ψ.2.1),
        twistedConj_rootOfUnityValuedChar_eq hr0 ζ hz s hs hbb hcyc ψ.1 ψ.2.2]⟩
  have hinj : Function.Injective f := by
    intro ψ₁ ψ₂ h
    have h1 : Φ (r ^ c) (RootOfUnityValuedChar N x ζ ψ₁.1) = Φ (r ^ c) (RootOfUnityValuedChar N x ζ ψ₂.1) :=
      congrArg Subtype.val h
    have h2 := (hΦeq _ _ (hUr _ ψ₁.2.1) (hUr _ ψ₂.2.1)).mp h1
    apply Subtype.ext
    exact eq_of_rootOfUnityValuedChar_eq hζ hr0 ψ₁.1 ψ₂.1 (fun g hg => h2 g ((hgeo g).mp hg))
  haveI : Finite {D : B.PicardZero (ClosureConstantField (K := E) p) L //
      (r ^ c) • D = 0 ∧ B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ D = D} := hfin.to_subtype
  exact le_trans (Nat.card_le_card_of_injective f hinj) hcard

end G
end PadicSections

end
