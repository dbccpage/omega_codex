import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.StableSubgroups
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CyclotomicCharacter
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.PtsA
open SpecializationOpenStabilizer RigA RigD FrobeniusDegreeDensity
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
theorem ab_coe (g : FractionFieldGaloisGroup A) (x : Ab A) : (ab g x : FractionFieldClosure A) = g x := rfl
theorem ab_mul (g h : FractionFieldGaloisGroup A) (x : Ab A) : ab (g * h) x = ab g (ab h x) := rfl
theorem ab_one (x : Ab A) : ab 1 x = x := rfl
theorem ab_alg (g : FractionFieldGaloisGroup A) (x : A) : ab g (algebraMap A _ x) = algebraMap A _ x := Subtype.ext (galois_apply_algebraMap g x)
theorem Frb_iff_exists_ringHom {z : A →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup A} : Frb z n g ↔ ∃ ph : Ab A →+* kb, (∀ a, ph (algebraMap A _ a) = z a) ∧ ∀ x, ph (ab g x) = ph x ^ Nat.card ka ^ n :=
  exists_congr fun _ => and_congr_right fun _ => ⟨fun h x => h x _ rfl, fun h x y e => by rw [← h]; congr 1; exact Subtype.ext e.symm⟩
theorem den {a : A} (h : Nice ka A a) (k : FractionRing A) (hk : IsIntegral A k) : ∃ m r, algebraMap A _ a ^ m * k = algebraMap A _ r := by
  have := h.2.2
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors h.1
  have := IsLocalization.isDomain_localization hle
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away a) (FractionRing A) _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away a) (FractionRing A) _ _ hle
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers a) (Localization.Away a) (FractionRing A)
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Localization.Away a) hk.tower_top
  obtain ⟨m, s, e⟩ := IsLocalization.Away.surj a r
  refine ⟨m, s, ?_⟩
  have := congrArg (algebraMap _ (FractionRing A)) e
  simpa [← IsScalarTower.algebraMap_apply, mul_comm] using this
theorem chr [Finite ka] : ∃ p f, p.Prime ∧ CharP ka p ∧ Nat.card ka = p ^ f := by
  have := Fintype.ofFinite ka
  obtain ⟨p, h, f, h1, h2⟩ := FiniteField.card' ka
  exact ⟨p, f, h1, h, by simpa using h2⟩
theorem conj [Finite ka] {a : A} (hN : Nice ka A a) {F : Type} [Field F] (χ χ' : Ab A →+* F) (h : ∀ r, χ (algebraMap A _ r) = χ' (algebraMap A _ r))
    (h0 : χ (algebraMap A _ a) ≠ 0) : ∃ g : FractionFieldGaloisGroup A, ∀ x, χ (ab g x) = χ' x := by
  obtain ⟨p, -, hp, _, -⟩ := chr (ka := ka)
  have := Fact.mk hp
  have : CharP (FractionFieldClosure A) p := charP_of_injective_ringHom ((algebraMap A _).comp (algebraMap ka A)).injective p
  have : CharP F p := charP_of_injective_ringHom (χ.comp ((algebraMap A _).comp (algebraMap ka A))).injective p
  have : CompactSpace (FractionFieldGaloisGroup A) := absoluteGaloisCompact_holds _
  have : SMulCommClass (FractionFieldGaloisGroup A) A (FractionFieldClosure A) := ⟨fun g r x => map_smul (g.restrictScalars A) r x⟩
  have h1 := many (G := FractionFieldGaloisGroup A) χ χ' (fun x hx => by
    obtain ⟨n, hn⟩ := exists_isSeparable_pow_char_pow (K := FractionRing A) p x.1
    obtain ⟨k, hk⟩ := mem_range_algebraMap_of_isSeparable_of_fixed _ hn fun g => by rw [map_pow]; congr 1; exact congrArg Subtype.val (hx g)
    obtain ⟨m, r, e⟩ := den hN k ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (FractionRing A) (FractionFieldClosure A)).injective).1 (hk ▸ x.2.pow _))
    have : algebraMap A _ a ^ m * x ^ p ^ n = algebraMap A _ r := Subtype.ext (by
      simpa [← IsScalarTower.algebraMap_apply, hk] using congrArg (algebraMap _ (FractionFieldClosure A)) e)
    apply iterateFrobenius_inj F p n
    have e1 := h r
    simp only [← this, map_mul, map_pow, ← h] at e1
    exact mul_left_cancel₀ (pow_ne_zero m h0) e1) (fun u => ((rootSet_finite (minpoly (FractionRing A) u.1) (FractionFieldClosure A)).preimage Subtype.val_injective.injOn).subset (by
      rintro _ ⟨g, rfl⟩
      exact (isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral _)).1 (isConjRoot_of_algEquiv u.1 g)))
  have hc : ∀ x : Ab A, IsClosed {g : FractionFieldGaloisGroup A | χ (ab g x) = χ' x} := fun x => by
    convert closed x.1 {y | ∃ h, χ ⟨y, h⟩ = χ' x} using 3 with g
    exact ⟨fun h => ⟨_, h⟩, fun h => h.2⟩
  obtain ⟨g, -, hg⟩ := isCompact_univ.inter_iInter_nonempty _ hc fun s => by
    obtain ⟨g, hg⟩ := h1 s
    exact ⟨g, trivial, Set.mem_iInter₂.2 hg⟩
  exact ⟨g, Set.mem_iInter.1 hg⟩
variable (ka kb) in
theorem exists_frobenius_pow_ringHom [Finite ka] (n : ℕ) : ∃ φ : kb →+* kb, ∀ x, φ x = x ^ Nat.card ka ^ n := by
  obtain ⟨p, f, hp, _, e⟩ := chr (ka := ka)
  have := Fact.mk hp
  have : CharP kb p := charP_of_injective_ringHom (algebraMap ka kb).injective p
  exact ⟨iterateFrobenius kb p (f * n), fun x => by rw [e, ← pow_mul]; rfl⟩
theorem exF [Finite ka] {a : A} (hN : Nice ka A a) {n} {z : A →ₐ[ka] kb} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) (ph : Ab A →+* kb) (h : ∀ a, ph (algebraMap A _ a) = z a) :
    ∃ g, ∀ x, ph (ab g x) = ph x ^ Nat.card ka ^ n := by
  obtain ⟨φ, e⟩ := exists_frobenius_pow_ringHom ka kb n
  simpa [e] using conj hN ph (φ.comp ph) (fun r => by simp [e, h, hz.2 r]) (h a ▸ hz.1)
theorem deg {z : A →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup A} (h : Frb z n g) : Deg ka g n := fun x hx => by
  obtain ⟨ph, -, h⟩ := Frb_iff_exists_ringHom.1 h
  have : NeZero (orderOf x) := ⟨hx.orderOf_pos.ne'⟩
  have h1 := (IsPrimitiveRoot.orderOf x).neZero'.1
  have h2 : ((orderOf x : ℕ) : kb) ≠ 0 := by
    rw [← map_natCast ((algebraMap A (FractionFieldClosure A)).comp (algebraMap ka A)), _root_.map_ne_zero] at h1
    rwa [← map_natCast (algebraMap ka kb), _root_.map_ne_zero]
  let y : Ab A := ⟨x, IsIntegral.of_pow hx.orderOf_pos (by simpa using isIntegral_one)⟩
  have hy : y ^ orderOf x = 1 := Subtype.ext (pow_orderOf_eq_one x)
  exact congrArg Subtype.val (PushforwardCyclotomicCharacter.root ph h2 (a := ab g y) (b := y ^ Nat.card ka ^ n) (by rw [← map_pow, hy, map_one])
    (by rw [pow_right_comm, hy, one_pow]) (by rw [h, map_pow]))
theorem ev [Finite ka] {a : A} (hN : Nice ka A a) {n} {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {g} {R : LadicGaloisSystem l A} (hg : Frb z n g) (hR : R.Unr kb ka a) :
    R.ev n z = (R.ρ g⁻¹).val.charpoly.roots := by
  have e : ∃ g, Frb z n g := ⟨g, hg⟩
  rw [LadicGaloisSystem.ev, dif_pos e]
  obtain ⟨ph', a1, a2⟩ := Frb_iff_exists_ringHom.1 e.choose_spec
  generalize e.choose = g' at *
  obtain ⟨ph, b1, b2⟩ := Frb_iff_exists_ringHom.1 hg
  obtain ⟨s, hs⟩ := conj hN ph ph' (fun r => by rw [a1, b1]) (b1 a ▸ hz)
  obtain ⟨φ, e⟩ := exists_frobenius_pow_ringHom ka kb n
  have := hR z hz (g⁻¹ * (s * g' * s⁻¹)) (Frb_iff_exists_ringHom.2 ⟨ph, b1, fun x => φ.injective (by
    rw [e, ← b2, ← ab_mul, mul_inv_cancel_left, mul_assoc, ab_mul, hs, ab_mul, a2, ← hs, ← ab_mul, mul_inv_cancel, ab_one, e]; simp)⟩)
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  rw [map_inv _ g, this, ← map_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, map_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, ← map_mul]
  simp
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.PtsA
