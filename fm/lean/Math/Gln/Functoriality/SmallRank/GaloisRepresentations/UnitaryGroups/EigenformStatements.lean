import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
def dualHeckePolynomial (N q : ℕ) (H : ℂ[X]) : ℂ[X] := (H.roots.map fun a => X - C ((q : ℂ) ^ (N - 1) / a)).prod
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {C : AdConj k}
def unitaryToSimilitude₃ : FiniteAdelicUnitaryGroup₄ B C →* UnitarySimilitudeGroupType B C where
  toFun g := ⟨g.1, 1, by
    have h : dag B (adc C) (g.1 : (Ad k ⊗[k] B)ˣ).val * (g.1 : (Ad k ⊗[k] B)ˣ).val = 1 := g.2
    simp [Sim, ← Algebra.TensorProduct.one_def, h]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
def IsExt (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) : Prop :=
  (∀ y ∈ P, (fun u (_ : Fin 1) => (starRingEnd ℂ) (y (unitaryToSimilitude₃ u))) ∈ π) ∧ ∀ y ∈ P, (∀ u, y (unitaryToSimilitude₃ u) = 0) → y = 0
end

def ExtensionToSimilitudeGroup : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)), Hyp k E₀ B N C S → Const (RationalPoints B C) (tr1 _) π →
  MultOne C (tr1 _) π → Gen C N (tr1 _) π → ∀ (w₀ : Pl k) (ψ₀ : Spl B N w₀) (H₀ : ℂ[X]), SplitE E₀ w₀ →
  Far S w₀ → HasHeckePolynomialAt C (tr1 _) π ψ₀ H₀ → ∃ (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (ω : WeilDeligneTheory.IdeleGroup₄ k →* ℂˣ),
    ConstU P ∧ IsExt π P ∧ HasMultiplicityOneRegular P ∧ HasGenericSplitParameters N P ∧ ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω ∧ (∃ m, 0 < m ∧ ∀ y, ω y ^ m = 1) ∧
    (∃ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (K : Set (UnitarySimilitudeGroupType B C)) ∧ GoodAt E₀ K ψ₀ ∧
      P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) ∧
    ∀ w (ψ : Spl B N w) (K : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) →
      IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → GoodAt E₀ K ψ → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ClassFieldsTheory.UnrAt ω w ∧
      ∀ c (b : (w.adicCompletion k)ˣ), IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → WeilDeligneTheory.F.od b = 1 →
        ∀ y ∈ P, rt _ c y = ((ω (WeilDeligneTheory.F.atI w b) : ℂˣ) : ℂ) • y

def EHk : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)), Hyp k E₀ B N C S → Const (RationalPoints B C) (tr1 _) π →
  MultOne C (tr1 _) π → Gen C N (tr1 _) π →
  (∀ w (ψ : Spl B N w) H H', SplitE E₀ w → HasHeckePolynomialAt C (tr1 _) π ψ H → HasHeckePolynomialAt C (tr1 _) π ψ H' → H = H') ∧
  ∀ (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) w (ψ : Spl B N w) a y α, ConstU P → IsExt π P → SplitE E₀ w → IsInc ψ a →
    y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α →
    HasHeckePolynomialAt C (tr1 _) π ψ (∏ i, (X - Polynomial.C ((qw w : ℂ) ^ (N - 1) / α i)))

def SphericalEigenvectorExists : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)), Hyp k E₀ B N C S → ConstU P → ∀ w (ψ : Spl B N w) a (K : Subgroup (UnitarySimilitudeGroupType B C)),
    SplitE E₀ w → IsInc ψ a → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → GoodAt E₀ K ψ →
    P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ∃ y α, y ∈ P ∧ y ≠ 0 ∧ EigV w N ((rt _).comp a) y α

def SphericalAlmostAllSplitPlaces : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)), Hyp k E₀ B N C S → Const (RationalPoints B C) (tr1 _) π →
  MultOne C (tr1 _) π → Gen C N (tr1 _) π →
  ∃ R : Finset (Pl k), ∀ w ∉ R, SplitE E₀ w → ∃ (ψ : Spl B N w) (H : ℂ[X]), HasHeckePolynomialAt C (tr1 _) π ψ H

def ConjugatePlaceContragredient : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)), Hyp k E₀ B N C S → Const (RationalPoints B C) (tr1 _) π →
  MultOne C (tr1 _) π → Gen C N (tr1 _) π → ∀ (w : Pl k) (ψ : Spl B N w) (H : ℂ[X]), SplitE E₀ w →
    HasHeckePolynomialAt C (tr1 _) π ψ H → ∃ ψ' : Spl B N (conjPlace k w), HasHeckePolynomialAt C (tr1 _) π ψ' (dualHeckePolynomial N (qw w) H)

def GaloisCharacterOfHeckeCharacter : Prop := ∀ (k : Fld) [NumberField k] (ω : WeilDeligneTheory.IdeleGroup₄ k →* ℂˣ), ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω → (∃ m, 0 < m ∧ ∀ y, ω y ^ m = 1) →
  ∃ χ : Gal k →* ℂˣ, ClassFieldsTheory.IsArt k χ ω ∧ (∃ m, 0 < m ∧ ∀ g, χ g ^ m = 1) ∧
    (∃ L : Fld, FiniteDimensional ℚ L ∧ ∀ g : Gal k, (g : G) ∈ Gal L → χ g = 1) ∧
    ∀ (v : Pl k) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → ClassFieldsTheory.UnrAt ω v →
      ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1

def ESplit : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k], Base k E₀ → ∀ (R : Finset (Pl k)) (Bp : Finset ℕ),
  (∀ p ∈ Bp, p.Prime) → ∃ w ∉ R, SplitE E₀ w ∧ ∀ p ∈ Bp, (p : 𝓞 k) ∉ w.asIdeal

def IsoOfChebotarevBrauerNesbitt : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (N l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (r r' : Rep N (Ol l)), Base k E₀ → IsRep (Gal k) r → IsRep (Gal k) r' → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r') → (∃ R : Finset (Pl k), ∀ w ∉ R, SplitE E₀ w → ∀ v : Over k w, (l : Zb) ∉ v.P →
    ∃ H, HasFrobeniusCharpoly ι k v.P r H ∧ HasFrobeniusCharpoly ι k v.P r' H) → Iso (Gal k) (gen r) (gen r')

def ConjSelfDualOfFrobeniusPoly : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (N l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (r : Rep N (Ol l)), Base k E₀ → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∃ R : Finset (Pl k), ∀ w ∉ R, SplitE E₀ w → ∃ H : ℂ[X], (∀ v : Over k w, (l : Zb) ∉ v.P → HasFrobeniusCharpoly ι k v.P r H) ∧
    ∀ v : Over k (conjPlace k w), (l : Zb) ∉ v.P → HasFrobeniusCharpoly ι k v.P r (dualHeckePolynomial N (qw w) H)) → IsConjugateSelfDual k r
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.E
variable {N l : ℕ} [Fact l.Prime]

def tw (f : G → (Ol l)ˣ) (r : Rep N (Ol l)) : Rep N (Ol l) := fun g =>
  Units.map (algebraMap (Ol l) (Matrix (Fin N) (Fin N) (Ol l))).toMonoidHom (f g) * r g

lemma tw_val (f : G → (Ol l)ˣ) (r : Rep N (Ol l)) (g : G) : (tw f r g).val = ((f g : Ol l)) • (r g).val := by
  simp [tw, Algebra.smul_def]

lemma gen_val (r : Rep N (Ol l)) (g : G) : (gen r g).val = (r g).val.map (algebraMap (Ol l) (Ql l)) := rfl

lemma gen_tw (f : G → (Ol l)ˣ) (r : Rep N (Ol l)) (g : G) :
    (gen (tw f r) g).val = (((f g : Ol l) : Ql l)) • (gen r g).val := by
  rw [gen_val, gen_val, tw_val]
  ext i j
  simp [Matrix.map_apply, Matrix.smul_apply]

lemma c_ne (f : G → (Ol l)ˣ) (g : G) : (((f g : Ol l)) : Ql l) ≠ 0 := fun h =>
  (f g).ne_zero (Subtype.ext h)

lemma semisimple_twist₂ {H : Subgroup G} (f : G → (Ol l)ˣ) (r : Rep N (Ol l)) (h : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r)) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen (tw f r)) := by
  have key : ∀ g (V : Submodule (Ql l) (Fin N → Ql l)) v,
      ((gen (tw f r) g).val *ᵥ v ∈ V ↔ (gen r g).val *ᵥ v ∈ V) := fun g V v => by
    rw [gen_tw, Matrix.smul_mulVec, Submodule.smul_mem_iff _ (c_ne f g)]
  intro V hV
  obtain ⟨V', h1, h2⟩ := h V fun g hg v hv => (key g V v).1 (hV g hg v hv)
  exact ⟨V', fun g hg v hv => (key g V' v).2 (h1 g hg v hv), h2⟩

lemma unram_tw {k : Fld} {P : Ideal Zb} (f : G → (Ol l)ˣ) (r : Rep N (Ol l)) (h : Unram k P r)
    (hf : ∀ g ∈ Ine P ⊓ Gal k, f g = 1) : Unram k P (tw f r) := fun g hg => by
  simp [tw, h g hg, hf g hg]

lemma contOn_lc {X : Type} [TopologicalSpace X] {c : G → X} {k L : Fld} [FiniteDimensional ℚ k]
    (fd : FiniteDimensional ℚ L) (h : ∀ g ∈ Gal k, ∀ x ∈ Gal L, x ∈ Gal k → c (g * x) = c g) :
    ContinuousOn c (Gal k) := by
  intro g hg
  have o : (fun x => g⁻¹ * x) ⁻¹' ((Gal L : Set G) ∩ Gal k) ∈ nhds g := by
    apply ContinuousAt.preimage_mem_nhds (by fun_prop)
    simpa using ((isOpen_Gal L).inter (isOpen_Gal k)).mem_nhds ⟨one_mem _, one_mem _⟩
  refine (continuousWithinAt_const (b := c g)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds o] with x hx
  have := h g hg _ hx.1 hx.2
  simpa using this

lemma isRep_tw {k : Fld} (f : G → (Ol l)ˣ) (r : Rep N (Ol l)) (h : IsRep (Gal k) r) (hf : IsHom (Gal k) f)
    (hc : ContinuousOn (fun g => (((f g : Ol l)) : Ql l)) (Gal k)) : IsRep (Gal k) (tw f r) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · apply Units.ext
    simp only [Units.val_mul, tw_val, h.1 a ha b hb, hf a ha b hb, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  · simp only [gen_tw]
    exact hc.smul h.2

lemma prod_pol {E : Type} [Field E] (β : Fin N → E) : ∏ i, (X - C (β i)) = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Finset.univ.val.map β) := by
  simp [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Finset.prod_eq_multiset_prod, Function.comp_def]

lemma frobeniusCharpoly_twist {k : Fld} {P : Ideal Zb} (ι : Ql l ≃+* ℂ) (f : G → (Ol l)ˣ) (r : Rep N (Ol l)) (β : Fin N → ℂ)
    (z : ℂ) (h : HasFrobeniusCharpoly ι k P r (∏ i, (X - C (z * β i)))) (hu : ∀ g ∈ Ine P ⊓ Gal k, f g = 1)
    (hz : ∀ φ, IsFrob k P φ → ι ((f φ⁻¹ : Ol l) : Ql l) * z = 1) : HasFrobeniusCharpoly ι k P (tw f r) (∏ i, (X - C (β i))) := by
  refine ⟨unram_tw f r h.1 hu, fun φ hφ => ?_⟩
  have e := h.2 φ hφ
  rw [gen_tw, ← Matrix.charpoly_map]
  rw [← Matrix.charpoly_map, prod_pol] at e
  have hs : ((((f φ⁻¹ : Ol l)) : Ql l) • (gen r φ⁻¹).val).map ι.toRingHom =
      ι ((f φ⁻¹ : Ol l) : Ql l) • (gen r φ⁻¹).val.map ι.toRingHom := by
    ext i j; simp [Matrix.map_apply, Matrix.smul_apply]
  rw [hs, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ e, prod_pol, Multiset.map_map]
  congr 2
  funext i
  simp only [Function.comp_apply]
  rw [mul_comm z, mul_assoc, mul_comm z, hz φ hφ, mul_one]

def chO (ι : Ql l ≃+* ℂ) (k : Fld) (χ : Gal k →* ℂˣ) (g : G) : Ql l :=
  if h : g ∈ Gal k then ι.symm (χ ⟨g, h⟩ : ℂ) else 1

lemma ladicCharacter_pow_eq_one (ι : Ql l ≃+* ℂ) {k : Fld} {χ : Gal k →* ℂˣ} {m : ℕ} (hm : ∀ g, χ g ^ m = 1) (g : G) :
    chO ι k χ g ^ m = 1 := by
  unfold chO; split_ifs with h
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, hm, Units.val_one, map_one]
  · exact one_pow m

lemma ladicCharacter_mem_integers (ι : Ql l ≃+* ℂ) {k : Fld} {χ : Gal k →* ℂˣ} {m : ℕ} (hm0 : 0 < m) (hm : ∀ g, χ g ^ m = 1)
    (g : G) : chO ι k χ g ∈ Ol l := by
  show Valued.v (chO ι k χ g) ≤ 1
  have : Valued.v (chO ι k χ g) ^ m = 1 := by rw [← map_pow, ladicCharacter_pow_eq_one ι hm, map_one]
  rcases pow_eq_one_iff.1 this with h | h
  · exact h.le
  · omega

def chU (ι : Ql l ≃+* ℂ) (k : Fld) (χ : Gal k →* ℂˣ) (m : ℕ) (hm0 : 0 < m) (hm : ∀ g, χ g ^ m = 1) (g : G) :
    (Ol l)ˣ := Units.ofPowEqOne (⟨chO ι k χ g, ladicCharacter_mem_integers ι hm0 hm g⟩ : Ol l) m
    (Subtype.ext (by simp [ladicCharacter_pow_eq_one ι hm])) hm0.ne'

lemma ladicUnitCharacter_val (ι : Ql l ≃+* ℂ) (k : Fld) (χ : Gal k →* ℂˣ) (m : ℕ) (hm0 : 0 < m) (hm : ∀ g, χ g ^ m = 1)
    (g : G) : (((chU ι k χ m hm0 hm g : Ol l)) : Ql l) = chO ι k χ g := rfl

lemma ladicCharacter_mul (ι : Ql l ≃+* ℂ) {k : Fld} (χ : Gal k →* ℂˣ) {a b : G} (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    chO ι k χ (a * b) = chO ι k χ a * chO ι k χ b := by
  have hab : a * b ∈ Gal k := mul_mem ha hb
  simp only [chO, dif_pos ha, dif_pos hb, dif_pos hab]
  rw [show (⟨a * b, hab⟩ : Gal k) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, Units.val_mul, map_mul]

lemma isHom_ladicUnitCharacter (ι : Ql l ≃+* ℂ) {k : Fld} (χ : Gal k →* ℂˣ) (m : ℕ) (hm0 : 0 < m) (hm : ∀ g, χ g ^ m = 1) :
    IsHom (Gal k) (chU ι k χ m hm0 hm) := fun a ha b hb => by
  apply Units.ext; apply Subtype.ext
  rw [Units.val_mul]
  show chO ι k χ (a * b) = chO ι k χ a * chO ι k χ b
  exact ladicCharacter_mul ι χ ha hb

lemma continuousOn_ladicUnitCharacter (ι : Ql l ≃+* ℂ) {k : Fld} [FiniteDimensional ℚ k] (χ : Gal k →* ℂˣ) (m : ℕ) (hm0 : 0 < m)
    (hm : ∀ g, χ g ^ m = 1) {L : Fld} (fd : FiniteDimensional ℚ L) (hL : ∀ g : Gal k, (g : G) ∈ Gal L → χ g = 1) :
    ContinuousOn (fun g => (((chU ι k χ m hm0 hm g : Ol l)) : Ql l)) (Gal k) := by
  refine contOn_lc fd fun g hg x hx hxk => ?_
  simp only [ladicUnitCharacter_val]
  rw [ladicCharacter_mul ι χ hg hxk]
  simp [chO, dif_pos hxk, hL ⟨x, hxk⟩ hx]

end UnitarySimilitudeShimura.E
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.E
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)} {I : Inf k B N}
  {l : ℕ} [Fact l.Prime]

lemma residueCard_cast_ne_zero₅ {w : Pl k} (v : Over k w) : (qw w : ℚ) ≠ 0 := by
  have : qw w = GaloisComparison.qq k v.P := by rw [qw, GaloisComparison.qq, Ideal.under, ← v.ov]
  rw [this]; exact_mod_cast (lt_trans zero_lt_one (WeilDeligneTheory.one_lt_residueCard₁₃ k v.P)).ne'

def TwistedRepLocalProperties (T : Tower C I) (E₀ : Fld) (ι : Ql l ≃+* ℂ) (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ))
    (r : Rep N (Ol l)) : Prop :=
  IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ ∀ w (ψ : Spl B N w) (_ : Model T E₀ K ψ) (v : Over k w),
    SplitE E₀ w → GoodAt E₀ K ψ → ((l : Zb) ∈ v.P → CrisBox (N - 1) k v.P r) ∧
    ((l : Zb) ∉ v.P → ∀ a y α, IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α →
      HasFrobeniusCharpoly ι k v.P r (∏ i, (X - Polynomial.C ((qw w : ℂ) ^ (N - 1) / α i))))

theorem good (hSoft : StSoft) (hCr : CrystallineSemisimplificationTwist) (hD : StD) (T : Tower C I) (ι : Ql l ≃+* ℂ)
    (hy : Hyp k E₀ B N C S) (hfull : T.Full E₀) (hpk : Nonempty (Pack T E₀ l))
    (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (cu : ConstU P) (mu : HasMultiplicityOneRegular P) (gu : HasGenericSplitParameters N P) (ω : WeilDeligneTheory.IdeleGroup₄ k →* ℂˣ)
    (hω : ∀ w (ψ : Spl B N w) (K : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) →
      IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → GoodAt E₀ K ψ → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ClassFieldsTheory.UnrAt ω w ∧
      ∀ c (b : (w.adicCompletion k)ˣ), IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → WeilDeligneTheory.F.od b = 1 →
        ∀ y ∈ P, rt _ c y = ((ω (WeilDeligneTheory.F.atI w b) : ℂˣ) : ℂ) • y)
    (χ : Gal k →* ℂˣ) (art : ClassFieldsTheory.IsArt k χ ω) (m : ℕ) (hm0 : 0 < m) (hm : ∀ g, χ g ^ m = 1) {L : Fld}
    (fdL : FiniteDimensional ℚ L) (hL : ∀ g : Gal k, (g : G) ∈ Gal L → χ g = 1)
    (ram : ∀ (v : Pl k) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → ClassFieldsTheory.UnrAt ω v →
      ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1)
    (K : Subgroup (UnitarySimilitudeGroupType B C)) (sK : T.sm K) (hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) :
    ∃ r : Rep N (Ol l), TwistedRepLocalProperties T E₀ ι K P r := by
  obtain ⟨r₀, hr₀, ss₀, hD'⟩ := hD k E₀ B N C S I T l ι K P hy hfull hpk sK cu hK mu gu
  set f := chU ι k χ m hm0 hm
  have hrep : IsRep (Gal k) (tw f r₀) := isRep_tw f r₀ hr₀ (isHom_ladicUnitCharacter ι χ m hm0 hm) (continuousOn_ladicUnitCharacter ι χ m hm0 hm fdL hL)
  refine ⟨tw f r₀, hrep, semisimple_twist₂ f r₀ ss₀, fun w ψ M v hs hg => ?_⟩
  have oc := T.small_isOpen_isCompact K sK
  obtain ⟨hun, descentField1⟩ := hω w ψ K hs oc.1 oc.2 hg hK
  have hov : v.P.under (𝓞 k) = w.asIdeal := v.ov.symm
  have hram : ∀ g ∈ Ine v.P ⊓ Gal k, f g = 1 := fun g hg' => by
    apply Units.ext; apply Subtype.ext
    show chO ι k χ g = 1
    simp [chO, dif_pos hg'.2, ram w v.P v.max hov hun ⟨g, hg'.2⟩ hg'.1]
  refine ⟨fun hl => ?_, fun hl a y α ha hy0 hyne he => ?_⟩
  · have cr := (hD' w ψ M v hs hg).1 hl
    refine (hCr l k v.P N (N - 1) r₀ (tw f r₀) hr₀ hrep cr).2 (fun g => (f g : Ol l)) m hm0
      (fun g _ => ⟨Subtype.ext ?_, tw_val f r₀ g⟩) fun g hg' => by rw [hram g hg', Units.val_one]
    show chO ι k χ g ^ m = 1
    exact ladicCharacter_pow_eq_one ι hm g
  · obtain ⟨-, c, hc, -, -⟩ := (hSoft k E₀ B N C S hy).2.2.2.1 w ((qw w : ℚ)⁻¹) hs (inv_ne_zero (residueCard_cast_ne_zero₅ v))
    obtain ⟨b, hb⟩ := WeilDeligneTheory.F.ex_pi w
    have hcz := descentField1 c b hc hb y hy0
    have fr := (hD' w ψ M v hs hg).2 hl a y α c _ ha hy0 hyne he hc hcz
    refine frobeniusCharpoly_twist ι f r₀ (fun i => (qw w : ℂ) ^ (N - 1) / α i) (ω (WeilDeligneTheory.F.atI w b) : ℂ)
      (by simpa only [mul_div_assoc] using fr) hram fun φ hφ => ?_
    have hφk : φ ∈ Gal k := hφ.1
    have e := art.2 w v.P v.max hov (fun g hg' => ram w v.P v.max hov hun g hg') ⟨φ, hφk⟩ hφ b
    rw [hb, zpow_one] at e
    show ι (chO ι k χ φ⁻¹) * _ = 1
    rw [chO, dif_pos (inv_mem hφk), RingEquiv.apply_symm_apply, e]
    rw [show (⟨φ⁻¹, inv_mem hφk⟩ : Gal k) = (⟨φ, hφk⟩ : Gal k)⁻¹ from rfl, map_inv, ← Units.val_mul,
      inv_mul_cancel, Units.val_one]
end UnitarySimilitudeShimura.E
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.E
variable {N l : ℕ} [Fact l.Prime]

lemma gen_eq_one {r : Rep N (Ol l)} {g : G} (h : (gen r g).val = 1) : r g = 1 := by
  apply Units.ext; ext i j
  have := congrFun (congrFun h i) j
  rw [gen_val, Matrix.map_apply] at this
  rw [Units.val_one]
  by_cases e : i = j <;> simp_all [Matrix.one_apply]

lemma frobeniusCharpoly_of_iso {k : Fld} {P : Ideal Zb} {ι : Ql l ≃+* ℂ} {r r' : Rep N (Ol l)} {H : ℂ[X]}
    (e : Iso (Gal k) (gen r') (gen r)) (h : HasFrobeniusCharpoly ι k P r' H) : HasFrobeniusCharpoly ι k P r H := by
  obtain ⟨X, hX⟩ := e
  refine ⟨fun g hg => gen_eq_one ?_, fun φ hφ => ?_⟩
  · rw [hX g hg.2, show gen r' g = 1 by rw [gen, h.1 g hg, map_one]]
    simp
  · rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    exact h.2 φ hφ

lemma tr_iso {k : Fld} {r r' : Rep N (Ol l)} (e : Iso (Gal k) (gen r') (gen r)) :
    ∀ g ∈ Gal k, (r' g).val.trace = (r g).val.trace := fun g hg => by
  obtain ⟨X, hX⟩ := e
  have tg : ∀ ρ : Rep N (Ol l), (gen ρ g).val.trace = ((ρ g).val.trace : Ol l) := fun ρ =>
    (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)) (ρ g).val).symm
  apply Subtype.ext
  rw [← tg, ← tg, hX g hg, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] [NeZero N] {C : AdConj k} {S : Finset (Pl k)} {I : Inf k B N}

theorem cmp (hSoft : StSoft) (hEig : SphericalEigenvectorExists) (hHk : EHk) (hIso : IsoOfChebotarevBrauerNesbitt) (T : Tower C I) (ι : Ql l ≃+* ℂ)
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (hy : Hyp k E₀ B N C S) (hc : Const (RationalPoints B C) (tr1 _) π)
    (hmo : MultOne C (tr1 _) π) (hg : Gen C N (tr1 _) π) (hfull : T.Full E₀) {K K' : Subgroup (UnitarySimilitudeGroupType B C)}
    (sK : T.sm K) (sK' : T.sm K') {P P' : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (cu : ConstU P) (cu' : ConstU P')
    (ext : IsExt π P) (ext' : IsExt π P') (hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) (hK' : P' ⊓ subgroupFixedVectors K' (rt _) ≠ ⊥)
    {r r' : Rep N (Ol l)} (gr : TwistedRepLocalProperties T E₀ ι K P r) (gr' : TwistedRepLocalProperties T E₀ ι K' P' r') :
    Iso (Gal k) (gen r) (gen r') := by
  obtain ⟨R1, h1⟩ := (hfull K sK).1
  obtain ⟨R2, h2⟩ := (hfull K' sK').1
  have oc := T.small_isOpen_isCompact K sK
  have oc' := T.small_isOpen_isCompact K' sK'
  have hsoft := hSoft k E₀ B N C S hy
  obtain ⟨R3, h3⟩ := (hsoft.2.2.2.2 K oc.1 oc.2).2.2.1 K' oc'.1 oc'.2
  refine hIso k E₀ N l ι r r' hy.base gr.1 gr'.1 gr.2.1 gr'.2.1 ⟨R1 ∪ R2 ∪ R3, fun w hw hs v hl => ?_⟩
  simp only [Finset.mem_union, not_or] at hw
  obtain ⟨ψ, g1, g2⟩ := h3 w hw.2 hs
  obtain ⟨M1⟩ := h1 w hw.1.1 ψ hs g1
  obtain ⟨M2⟩ := h2 w hw.1.2 ψ hs g2
  have hcw : conjPlace k w ≠ w := (hsoft.2.2.2.1 w 1 hs one_ne_zero).1
  obtain ⟨a, ha, -⟩ := hsoft.2.2.1 w ψ hcw
  obtain ⟨y, α, hy1, hy2, he⟩ := hEig k E₀ B N C S P hy cu w ψ a K hs ha oc.1 oc.2 g1 hK
  obtain ⟨y', α', hy1', hy2', he'⟩ := hEig k E₀ B N C S P' hy cu' w ψ a K' hs ha oc'.1 oc'.2 g2 hK'
  have f1 := (gr.2.2 w ψ M1 v hs g1).2 hl a y α ha hy1 hy2 he
  have f2 := (gr'.2.2 w ψ M2 v hs g2).2 hl a y' α' ha hy1' hy2' he'
  have hk := hHk k E₀ B N C S π hy hc hmo hg
  have p1 := hk.2 P w ψ a y α cu ext hs ha hy1 hy2 he
  have p2 := hk.2 P' w ψ a y' α' cu' ext' hs ha hy1' hy2' he'
  rw [hk.1 w ψ _ _ hs p2 p1] at f2
  exact ⟨_, f1, f2⟩

end UnitarySimilitudeShimura.E
end
end
