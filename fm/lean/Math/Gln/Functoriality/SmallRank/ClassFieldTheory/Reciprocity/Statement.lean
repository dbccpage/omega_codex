import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNorm
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist
import Gln.Functoriality.SmallRank.NumberFields.SUnits.ChevalleyStatement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNormCompatibility
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
noncomputable section
namespace ClassFieldsTheory
abbrev Pl (k : Type) [Field k] [NumberField k] : Type := HeightOneSpectrum (𝓞 k)
section
variable {k : Type} [Field k] [NumberField k] {A : Type} [CommGroup A]
def C0 (k : Type) [Field k] [NumberField k] : Subgroup (IdeleGroup₄ k) where
  carrier := {a | a.2 = 1 ∧ ∀ v, 0 < (a.1.1 v : ℝ)}
  one_mem' := ⟨rfl, fun _ => by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun v => by simpa using mul_pos (ha.2 v) (hb.2 v)⟩
  inv_mem' := fun {a} ha => ⟨by simp [ha.1], fun v => by simpa using ha.2 v⟩
def IsOpenKernelHeckeCharacter₃ (ω : IdeleGroup₄ k →* A) : Prop := IsOpen (ω.ker : Set (IdeleGroup₄ k)) ∧ ∀ u, ω (principalIdele₄ k u) = 1
def UnrAt (ω : IdeleGroup₄ k →* A) (v : Pl k) : Prop := ∀ u ∈ CompletionUnits v, ω (atI v u) = 1
end
def IdeleNormGroup (k L : Fld) [NumberField k] : Subgroup (IdeleGroup₄ k) := Subgroup.closure (NmI k L) ⊔ (principalIdele₄ k).range
def IsArt (k : Fld) [NumberField k] {A : Type} [CommGroup A] (χ : Gal k →* A) (ω : IdeleGroup₄ k →* A) : Prop :=
  IsOpenKernelHeckeCharacter₃ ω ∧ ∀ (v : Pl k) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
    (∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1) → ∀ φ : Gal k, IsFrob k P φ → ∀ a, ω (atI v a) = χ φ ^ od a
def IsCyclicQuotient₂ (H H' : Subgroup G) : Prop := ∃ σ ∈ H, ∀ g ∈ H, ∃ n : ℤ, (σ ^ n)⁻¹ * g ∈ H'
def NmS (x y : Pt) : Subgroup x.Kˣ := Subgroup.closure (x.LocalNormGroup y)
def ContainsRootsOfUnity₂ (k : Fld) (n : ℕ) : Prop := ∀ z : Qb, z ^ n = 1 → z ∈ k

namespace T
def WeakApproximation₃ : Prop := ∀ (k : Type) [Field k] [NumberField k] (Z : Subgroup (IdeleGroup₄ k)) (S : Finset (Pl k)),
  IsOpen (Z : Set (IdeleGroup₄ k)) → (principalIdele₄ k).range ≤ Z → (∀ v ∉ S, ∀ b, atI v b ∈ Z) → Z = ⊤
def OpenSub : Prop := ∀ (k : Type) [Field k] [NumberField k] (Z : Subgroup (IdeleGroup₄ k)), IsOpen (Z : Set (IdeleGroup₄ k)) →
  C0 k ≤ Z ∧ (∃ S : Finset (Pl k), ∀ a : IdeleGroup₄ k, a.1 = 1 → (∀ v, evI v a ∈ CompletionUnits v) → (∀ v ∈ S, evI v a = 1) → a ∈ Z) ∧
  ((principalIdele₄ k).range ≤ Z → Z.FiniteIndex) ∧
  ∀ a : IdeleGroup₄ k, (∀ v, atI v (evI v a) ∈ Z) → (∀ v, atR v (a.1.1 v) ∈ Z) → a ∈ Z
def IsIdeleNorm {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L) (n : IdeleGroup₄ L →* IdeleGroup₄ k) : Prop := Continuous n ∧
  (∀ (u : Lˣ) (a : kˣ), (letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; (a : k) = Algebra.norm k (u : L)) →
    n (principalIdele₄ L u) * (principalIdele₄ k a)⁻¹ ∈ C0 k) ∧
  (∀ v, ∀ w ∈ placesOver₅ h v, ∀ (b : (ptV L w).Kˣ) (a : (ptV k v).Kˣ), (a : (ptV k v).K) = (ptV k v).nm (ptV L w) b →
    n (atI w b) = atI v a) ∧
  (∀ w b, n (atR w b) = atR (reBelow h w) b) ∧ (∀ z, n ((1, z), 1) = 1) ∧
  (GalOver k L → ∀ a, a ∈ NmI k L ↔ a ∈ n.range ⊔ C0 k)
def ExistsIdeleNorm : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L), ∃ n, IsIdeleNorm h n
def NormGroupProperties : Prop := ∀ (k L : Fld) [NumberField k], FiniteDimensional ℚ L → GalOver k L →
  IsOpen (IdeleNormGroup k L : Set (IdeleGroup₄ k)) ∧ ∀ a, a ∈ IdeleNormGroup k L ↔ ∃ u, ∃ b ∈ NmI k L, a = principalIdele₄ k u * b
def HerbrandQuotientMultiplicativity : Prop := ∀ (M' M M'' : Type) [CommGroup M'] [CommGroup M] [CommGroup M''] (i : M' →* M) (p : M →* M'')
  (f' g' : M' →* M') (f g : M →* M) (f'' g'' : M'' →* M''), Function.Injective i → Function.Surjective p →
  i.range = p.ker → f.comp g = 1 → g.comp f = 1 → i.comp f' = f.comp i → i.comp g' = g.comp i →
  p.comp f = f''.comp p → p.comp g = g''.comp p →
  let a' := g'.range.relIndex f'.ker; let b' := f'.range.relIndex g'.ker
  let a := g.range.relIndex f.ker; let b := f.range.relIndex g.ker
  let a'' := g''.range.relIndex f''.ker; let b'' := f''.range.relIndex g''.ker
  (a' * b' ≠ 0 → a'' * b'' ≠ 0 → a * b ≠ 0) ∧ (a' * b' ≠ 0 → a * b ≠ 0 → a'' * b'' ≠ 0) ∧
  (a * b ≠ 0 → a'' * b'' ≠ 0 → a' * b' ≠ 0) ∧
  (a' * b' ≠ 0 → a'' * b'' ≠ 0 → a * (b' * b'') = b * (a' * a'')) ∧ (Finite M → a = b ∧ a ≠ 0)

def LocGal : Prop := ∀ x y : Pt, x.IsLocalExtension y → (∀ g ∈ x.D, ∀ h ∈ y.D, g * h * g⁻¹ ∈ y.D) → ∀ f, x.IsExt y f →
  letI := f.toAlgebra; IsGalois x.K y.K ∧ ∃ r : x.D →* (y.K ≃ₐ[x.K] y.K), Function.Surjective r ∧
    (∀ g, r g = 1 ↔ (g : G) ∈ y.D) ∧ (∀ g b, Valued.v (r g b) = Valued.v b) ∧
    ∀ (g : x.D) (a b : y.k), (b : Qb) = (g : G) a → r g (algebraMap y.k y.K a) = algebraMap y.k y.K b
def LocCyc : Prop := ∀ x y : Pt, x.Ab y → IsCyclicQuotient₂ x.D y.D → (NmS x y).index = y.D.relIndex x.D
def LocUnr : Prop := ∀ x y : Pt, x.IsLocalExtension y → LocalInertiaGroup x.k x.P ≤ y.D → ∀ u ∈ CompletionUnits x.v, u ∈ x.LocalNormGroup y
def LocAb : Prop := ∀ x y : Pt, x.Ab y → (NmS x y).index ≤ y.D.relIndex x.D ∧ (NmS x y).index ≠ 0
def LocalNormSubgroupOpen : Prop := ∀ x y : Pt, x.IsLocalExtension y → (NmS x y : Set x.Kˣ) = x.LocalNormGroup y ∧ IsOpen (x.LocalNormGroup y) ∧
  (y.D = x.D → x.LocalNormGroup y = Set.univ) ∧ ∀ y', x.IsLocalExtension y' → y'.D ≤ y.D → x.LocalNormGroup y' ⊆ x.LocalNormGroup y
def LocPow : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (m : (FinitePlaceCompletion v)ˣ), (m : FinitePlaceCompletion v) = n →
  (powMonoidHom n : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion v)ˣ).range.index =
    n * Nat.card {z : FinitePlaceCompletion v // z ^ n = 1} * Ideal.absNorm v.asIdeal ^ (od m).toNat

def FirstInequality : Prop := ∀ (k L : Fld) [NumberField k], AbG k L → IsCyclicQuotient₂ (Gal k) (Gal L) →
  (Gal L).relIndex (Gal k) ≤ (IdeleNormGroup k L).index
def HasseF : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L), AbG k L → IsCyclicQuotient₂ (Gal k) (Gal L) →
  (IdeleNormGroup k L).index ≤ (Gal L).relIndex (Gal k) → ∀ a : kˣ, principalIdele₄ k a ∈ NmI k L →
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; ∃ b : L, Algebra.norm k b = a
def SUnitPowerIndex₂ : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (Pl k)) (n : ℕ) (U : Subgroup kˣ), 0 < n → ContainsRootsOfUnity₂ k n →
  (∀ u, u ∈ U ↔ ∀ v ∉ S, v.valuation k (u : k) = 1) →
  (U.map (powMonoidHom n)).relIndex U = n ^ (S.card + Fintype.card (InfinitePlace k))
def SecondInequality : Prop := ∀ (k L : Fld) [NumberField k], FiniteDimensional ℚ L → GalOver k L →
  (IdeleNormGroup k L).index ≤ (Gal L).relIndex (Gal k)
def CycRec : Prop := ∀ (k : Fld) [NumberField k] (m : ℕ), 0 < m → ∃ ω : IdeleGroup₄ k →* (ZMod m)ˣ, IsOpenKernelHeckeCharacter₃ ω ∧
  ∀ v : Pl k, (m : 𝓞 k) ∉ v.asIdeal → ∀ (a) (q : (ZMod m)ˣ), (q : ZMod m) = Ideal.absNorm v.asIdeal →
    ω (atI v a) = q ^ od a
def Recip : Prop := ∀ (k L : Fld) [NumberField k], AbG k L → ∀ (A : Type) [CommGroup A] (χ : Gal k →* A),
  (∀ g, χ g = 1 ↔ (g : G) ∈ Gal L) → ∃ ω, IsArt k χ ω ∧ ω.ker = IdeleNormGroup k L ∧ ω.range = χ.range
def KummerExistence : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ), 0 < n → ContainsRootsOfUnity₂ k n → ∀ U : Subgroup (IdeleGroup₄ k),
  IsOpen (U : Set (IdeleGroup₄ k)) → (principalIdele₄ k).range ≤ U → (∀ a : IdeleGroup₄ k, a ^ n ∈ U) → ∃ L, AbG k L ∧ IdeleNormGroup k L ≤ U
def KummerCompleteSplitting : Prop := ∀ (k L : Fld) [NumberField k] (n : ℕ), 0 < n → ContainsRootsOfUnity₂ k n → AbG k L → (∀ g ∈ Gal k, g ^ n ∈ Gal L) →
  (∀ (v : Pl k) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → (∀ b, atI v b ∈ IdeleNormGroup k L) →
    AutomorphyLiftingStatement.loc k P ≤ Gal L) ∧
  ∀ v c, IsConjAt k v.1 c → atR v (-1) ∈ IdeleNormGroup k L → c ∈ Gal L
def Split : Prop := ∀ (k L : Fld) [NumberField k], AbG k L →
  (∀ (v : Pl k) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → (∀ b, atI v b ∈ IdeleNormGroup k L) →
    AutomorphyLiftingStatement.loc k P ≤ Gal L) ∧
  ∀ v c, IsConjAt k v.1 c → atR v (-1) ∈ IdeleNormGroup k L → c ∈ Gal L
def LocGlob : Prop := ∀ (x y : Pt), x.IsLocalExtension y → AbG x.k y.k → ∀ (A : Type) [CommGroup A] (χ : Gal x.k →* A)
  (ω : IdeleGroup₄ x.k →* A), (∀ g, χ g = 1 ↔ (g : G) ∈ Gal y.k) → IsArt x.k χ ω →
  (∀ b, ω (atI x.v b) = 1 ↔ b ∈ x.LocalNormGroup y) ∧
  ∀ z, (∃ b, ω (atI x.v b) = z) ↔ ∃ g : Gal x.k, (g : G) ∈ x.D ∧ χ g = z
def RealGlob : Prop := ∀ (k L : Fld) [NumberField k], AbG k L → ∀ (A : Type) [CommGroup A] (χ : Gal k →* A)
  (ω : IdeleGroup₄ k →* A), (∀ g, χ g = 1 ↔ (g : G) ∈ Gal L) → IsArt k χ ω →
  ∀ v (c : Gal k), IsConjAt k v.1 c → ω (atR v (-1)) = χ c
end T
end ClassFieldsTheory
end
end
section
noncomputable section
namespace ClassFieldsTheory.I
open LinearMap
variable {M M' M'' : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
def CyclicNormOperator (s : Module.End ℤ M) (n : ℕ) : Module.End ℤ M := ∑ i ∈ Finset.range n, s ^ i
def h0 (s : Module.End ℤ M) (n : ℕ) : ℕ := (range (CyclicNormOperator s n)).toAddSubgroup.relIndex (ker (s - 1)).toAddSubgroup
def h1 (s : Module.End ℤ M) (n : ℕ) : ℕ := (range (s - 1)).toAddSubgroup.relIndex (ker (CyclicNormOperator s n)).toAddSubgroup
def hq (s : Module.End ℤ M) (n : ℕ) : ℚ := (h0 s n : ℚ) / h1 s n
variable {s : Module.End ℤ M} {s' : Module.End ℤ M'} {s'' : Module.End ℤ M''} {n : ℕ}
lemma hq_ne : hq s n ≠ 0 ↔ h0 s n * h1 s n ≠ 0 := by simp [hq]
lemma eq_pow {φ : M →ₗ[ℤ] M'} (h : ∀ x, φ (s x) = s' (φ x)) (k : ℕ) (x : M) : φ ((s ^ k) x) = (s' ^ k) (φ x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, h, ih]; rfl
lemma eq_N {φ : M →ₗ[ℤ] M'} (h : ∀ x, φ (s x) = s' (φ x)) (x : M) : φ (CyclicNormOperator s n x) = CyclicNormOperator s' n (φ x) := by
  simp [CyclicNormOperator, LinearMap.sum_apply, eq_pow h]
lemma sub_one_apply_cyclicNorm_eq_zero (h : s ^ n = 1) (x : M) : (s - 1) (CyclicNormOperator s n x) = 0 := by
  rw [← Module.End.mul_apply, CyclicNormOperator, mul_geom_sum, h, sub_self]; rfl
lemma cyclicNorm_sub_one_apply_eq_zero (h : s ^ n = 1) (x : M) : CyclicNormOperator s n ((s - 1) x) = 0 := by
  rw [← Module.End.mul_apply, CyclicNormOperator, geom_sum_mul, h, sub_self]; rfl
def mu (f : M →ₗ[ℤ] M') : Multiplicative M →* Multiplicative M' := AddMonoidHom.toMultiplicative f.toAddMonoidHom
lemma mu_idx (f g : Module.End ℤ M) :
    (mu g).range.relIndex (mu f).ker = (range g).toAddSubgroup.relIndex (ker f).toAddSubgroup := by
  rw [← AddSubgroup.relIndex_toSubgroup]
  congr 1
lemma herbrandQuotient_properties (H : T.HerbrandQuotientMultiplicativity) (i : M' →ₗ[ℤ] M) (p : M →ₗ[ℤ] M'') (hi : Function.Injective i)
    (hp : Function.Surjective p) (e : range i = ker p) (h : s ^ n = 1) (ei : ∀ x, i (s' x) = s (i x))
    (ep : ∀ x, p (s x) = s'' (p x)) :
    (hq s' n ≠ 0 → hq s'' n ≠ 0 → hq s n = hq s' n * hq s'' n) ∧ (hq s' n ≠ 0 → hq s n ≠ 0 → hq s'' n ≠ 0) ∧
    (hq s n ≠ 0 → hq s'' n ≠ 0 → hq s' n ≠ 0) ∧ (Finite M → hq s n = 1) := by
  have := H _ _ _ (mu i) (mu p) (mu (s' - 1)) (mu (CyclicNormOperator s' n)) (mu (s - 1)) (mu (CyclicNormOperator s n)) (mu (s'' - 1)) (mu (CyclicNormOperator s'' n))
    hi hp (Subgroup.ext fun x => (SetLike.ext_iff.1 e x.toAdd)) (MonoidHom.ext fun x => sub_one_apply_cyclicNorm_eq_zero h x.toAdd)
    (MonoidHom.ext fun x => cyclicNorm_sub_one_apply_eq_zero h x.toAdd)
    (MonoidHom.ext fun x => show i ((s' - 1) x.toAdd) = (s - 1) (i x.toAdd) by simp [ei])
    (MonoidHom.ext fun x => eq_N ei x.toAdd)
    (MonoidHom.ext fun x => show p ((s - 1) x.toAdd) = (s'' - 1) (p x.toAdd) by simp [ep])
    (MonoidHom.ext fun x => eq_N ep x.toAdd)
  simp only [mu_idx] at this
  obtain ⟨a, b, c, d, f⟩ := this
  simp only [hq_ne]
  refine ⟨fun x y => ?_, b, c, fun x => ?_⟩
  · have z := a x y
    have d := congrArg (Nat.cast : ℕ → ℚ) (d x y)
    simp only [ne_eq, mul_eq_zero, not_or] at x y z
    obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
    unfold hq h0 h1 at *
    push_cast at d
    field_simp
    linear_combination d
  · obtain ⟨f1, f2⟩ := f x
    unfold hq h0 h1
    rw [← f1, div_self (by exact_mod_cast f2)]
lemma herbrandQuotient_eq_one_of_finite (H : T.HerbrandQuotientMultiplicativity) [Finite M] (h : s ^ n = 1) : hq s n = 1 :=
  (herbrandQuotient_properties (s' := s) (s'' := (1 : Module.End ℤ PUnit)) H LinearMap.id 0 (fun _ _ => id) (fun _ => ⟨0, rfl⟩) (by simp) h
    (fun _ => rfl) (fun _ => rfl)).2.2.2 ‹_›
lemma hq_eq_of_surjective_of_finite_ker (H : T.HerbrandQuotientMultiplicativity) (p : M →ₗ[ℤ] M'') (hp : Function.Surjective p) [Finite (ker p)] (h : s ^ n = 1)
    (ep : ∀ x, p (s x) = s'' (p x)) : hq s n = hq s'' n := by
  let t : Module.End ℤ (ker p) := s.restrict fun x hx => by rw [mem_ker] at *; rw [ep, hx, map_zero]
  have ht : hq t n = 1 := herbrandQuotient_eq_one_of_finite H (LinearMap.ext fun x => Subtype.ext (by
    rw [show ((t ^ n) x : M) = _ from eq_pow (φ := (ker p).subtype) (s' := s) (fun _ => rfl) n x, h]; rfl))
  obtain ⟨a, b, -⟩ := herbrandQuotient_properties (s' := t) H (ker p).subtype p Subtype.val_injective hp (by simp) h (fun _ => rfl) ep
  rw [ht] at a b
  by_cases z : hq s'' n = 0
  · rw [z]; by_contra y; exact b one_ne_zero y z
  · rw [a one_ne_zero z, one_mul]
lemma herbrandQuotient_eq_of_finite_cokernel (H : T.HerbrandQuotientMultiplicativity) (i : M' →ₗ[ℤ] M) (hi : Function.Injective i) [Finite (M ⧸ range i)] (h : s ^ n = 1)
    (ei : ∀ x, i (s' x) = s (i x)) : hq s' n = hq s n := by
  let t : Module.End ℤ (M ⧸ range i) := (range i).mapQ _ s (by rintro _ ⟨x, rfl⟩; exact ⟨_, ei x⟩)
  have ht : hq t n = 1 := herbrandQuotient_eq_one_of_finite H (LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := (range i).mkQ_surjective x
    rw [← eq_pow (φ := (range i).mkQ) (s := s) (fun _ => rfl) n x, h]; rfl)
  obtain ⟨a, -, b, -⟩ := herbrandQuotient_properties (s'' := t) H i (range i).mkQ hi (range i).mkQ_surjective (by simp) h ei (fun _ => rfl)
  rw [ht] at a b
  by_cases z : hq s' n = 0
  · rw [z]; by_contra y; exact b (Ne.symm y) one_ne_zero z
  · rw [a z one_ne_zero, mul_one]
lemma isogeny_hq_eq_of_finite_ker_of_finite_coker (H : T.HerbrandQuotientMultiplicativity) (φ : M →ₗ[ℤ] M') [Finite (ker φ)] [Finite (M' ⧸ range φ)] (h : s ^ n = 1)
    (h' : s' ^ n = 1) (e : ∀ x, φ (s x) = s' (φ x)) : hq s n = hq s' n := by
  let t : Module.End ℤ (range φ) := s'.restrict (by rintro _ ⟨x, rfl⟩; exact ⟨_, e x⟩)
  haveI : Finite (ker φ.rangeRestrict) := by rwa [ker_rangeRestrict]
  haveI : Finite (M' ⧸ range (range φ).subtype) := by rwa [Submodule.range_subtype]
  exact (hq_eq_of_surjective_of_finite_ker (s'' := t) H φ.rangeRestrict φ.surjective_rangeRestrict h fun x => Subtype.ext (e x)).trans
    (herbrandQuotient_eq_of_finite_cokernel H (range φ).subtype Subtype.val_injective h' fun _ => rfl)
lemma herbrandQuotient_mul_of_exact (H : T.HerbrandQuotientMultiplicativity) (i : M' →ₗ[ℤ] M) (p : M →ₗ[ℤ] M'') (hi : Function.Injective i)
    [Finite (M'' ⧸ range p)] (e : range i = ker p) (h : s ^ n = 1) (h'' : s'' ^ n = 1) (ei : ∀ x, i (s' x) = s (i x))
    (ep : ∀ x, p (s x) = s'' (p x)) (a : hq s' n ≠ 0) (b : hq s'' n ≠ 0) : hq s n = hq s' n * hq s'' n := by
  let t : Module.End ℤ (range p) := s''.restrict (by rintro _ ⟨x, rfl⟩; exact ⟨_, ep x⟩)
  haveI : Finite (M'' ⧸ range (range p).subtype) := by rwa [Submodule.range_subtype]
  have : hq t n = hq s'' n := herbrandQuotient_eq_of_finite_cokernel H (range p).subtype Subtype.val_injective h'' fun _ => rfl
  rw [← this] at b ⊢
  exact (herbrandQuotient_properties (s'' := t) H i p.rangeRestrict hi p.surjective_rangeRestrict (by rwa [ker_rangeRestrict]) h ei
    fun x => Subtype.ext (ep x)).1 a b

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
def pm (τ : Equiv.Perm W) (R : Type) [AddCommGroup R] : Module.End ℤ (W → R) := LinearMap.funLeft ℤ R τ
omit [Fintype W] in
lemma permAction_pow_apply (τ : Equiv.Perm W) {R : Type} [AddCommGroup R] (k : ℕ) (f : W → R) (w) :
    (pm τ R ^ k) f w = f ((τ ^ k) w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, pow_succ]; exact ih _
omit [Fintype W] in
lemma pm_one {τ : Equiv.Perm W} {R : Type} [AddCommGroup R] (h : τ ^ n = 1) : pm τ R ^ n = 1 :=
  LinearMap.ext fun f => funext fun w => by rw [permAction_pow_apply, h]; rfl
lemma herbrandQuotient_permModule_eq_prod (τ : Equiv.Perm W) (h : τ ^ n = 1) (p : W → V) (hp : Function.Surjective p) (e : V → ℕ)
    (ho : ∀ w w', p w = p w' ↔ ∃ k : ℕ, (τ ^ k) w = w') (he : ∀ v, e v * (Finset.univ.filter (p · = v)).card = n)
    (hn : n ≠ 0) : hq (pm τ ℤ) n = ∏ v, (e v : ℚ) := by
  classical
  have inv : ∀ f : W → ℤ, (pm τ ℤ - 1) f = 0 → ∀ w w', p w = p w' → f w = f w' := by
    intro f hf w w' hw
    obtain ⟨k, rfl⟩ := (ho _ _).1 hw
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih ((ho _ _).2 ⟨k, rfl⟩), pow_succ']
      exact (sub_eq_zero.1 (congrFun hf ((τ ^ k) w))).symm
  let σ : (W → ℤ) → V → ℤ := fun f v => ∑ w with p w = v, f w
  have hN : ∀ f w, CyclicNormOperator (pm τ ℤ) n f w = e (p w) * σ f (p w) := by
    intro f w
    have c : ((Finset.univ.filter (p · = p w)).card : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.2 fun z => hn (by rw [← he (p w), z, mul_zero])
    apply mul_left_cancel₀ c
    have h1 : σ (CyclicNormOperator (pm τ ℤ) n f) (p w) = (Finset.univ.filter (p · = p w)).card * CyclicNormOperator (pm τ ℤ) n f w := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun w' hw => inv _ (sub_one_apply_cyclicNorm_eq_zero (pm_one h) f) _ _ (Finset.mem_filter.1 hw).2
    rw [← h1, ← mul_assoc, mul_comm _ (e _ : ℤ), ← Nat.cast_mul, he]
    simp only [σ, CyclicNormOperator, LinearMap.sum_apply, Finset.sum_apply, permAction_pow_apply]
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_equiv (τ ^ k) (fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← (ho x _).2 ⟨k, rfl⟩]
  choose r hr using hp
  have e0 : ∀ v, e v ≠ 0 := fun v z => hn (by rw [← he v, z, zero_mul])
  have H1 : h1 (pm τ ℤ) n = 1 := by
    refine AddSubgroup.relIndex_eq_one.2 fun f hf => ?_
    have hs : ∀ v, σ f v = 0 := fun v => by
      have := hN f (r v)
      rw [show CyclicNormOperator (pm τ ℤ) n f = 0 from hf, hr] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 (e0 v))
    have k1 : ∀ (k : ℕ) w, Pi.single ((τ ^ k) w) (1 : ℤ) - Pi.single w 1 ∈ range (pm τ ℤ - 1) := by
      intro k w
      induction k with
      | zero => simp
      | succ k ih =>
        have : (pm τ ℤ - 1) (Pi.single ((τ ^ (k + 1)) w) (1 : ℤ)) =
            Pi.single ((τ ^ k) w) 1 - Pi.single ((τ ^ (k + 1)) w) 1 := by
          funext x; simp [pm, pow_succ', Pi.single_apply]
        convert sub_mem ih ⟨_, this⟩ using 1; abel
    have : f = -∑ w, f w • (Pi.single (r (p w)) (1 : ℤ) - Pi.single w 1 : W → ℤ) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_fiberwise (g := p), Finset.sum_eq_zero]
      · funext x; simp [Finset.sum_apply, Pi.single_apply]
      · intro v _
        rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], ← Finset.sum_smul]
        exact (congrArg (· • _) (hs v)).trans (zero_smul _ _)
    rw [this]
    refine neg_mem (Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ ?_)
    obtain ⟨k, hk⟩ := (ho w (r (p w))).1 (hr _).symm
    rw [← hk]; exact k1 k w
  have H0 : h0 (pm τ ℤ) n = ∏ v, e v := by
    let j : (V → ℤ) →+ (W → ℤ) := (LinearMap.funLeft ℤ ℤ p).toAddMonoidHom
    have j1 : (ker (pm τ ℤ - 1)).toAddSubgroup = (⊤ : AddSubgroup _).map j := by
      ext f; constructor
      · exact fun hf => ⟨f ∘ r, trivial, funext fun w => inv f hf _ _ (hr _)⟩
      · rintro ⟨g, -, rfl⟩
        exact funext fun w => sub_eq_zero.2 (congrArg g ((ho w _).2 ⟨1, rfl⟩).symm)
    have j2 : (range (CyclicNormOperator (pm τ ℤ) n)).toAddSubgroup.comap j =
        AddSubgroup.pi Set.univ fun v => AddSubgroup.zmultiples (e v : ℤ) := by
      ext g; constructor
      · rintro ⟨f, hf⟩ v -
        have := (hN f (r v)).symm.trans (congrFun hf (r v))
        exact Int.mem_zmultiples_iff.2 ⟨σ f v, by simpa [j, hr] using this.symm⟩
      · intro hg
        choose c hc using fun v => Int.mem_zmultiples_iff.1 (hg v trivial)
        refine ⟨fun w => if w = r (p w) then c (p w) else 0, funext fun w => ?_⟩
        rw [hN, show j g w = g (p w) from rfl, hc]
        congr 1
        rw [show σ _ (p w) = ∑ w with _, _ from rfl, Finset.sum_eq_single (r (p w))]
        · simp [hr]
        · intro b hb hb'
          rw [if_neg]; rwa [(Finset.mem_filter.1 hb).2]
        · simp [hr]
    rw [h0, j1, ← AddSubgroup.relIndex_comap, j2, AddSubgroup.relIndex_top_right, AddSubgroup.index_pi]
    simp
  rw [hq, H0, H1]; simp
end ClassFieldsTheory.I
end
end
section
open scoped NumberField
open NumberField
noncomputable section
namespace ClassFieldsTheory.I
open LinearMap
variable {M : Type} [AddCommGroup M] {s : Module.End ℤ M} {n : ℕ}
lemma herbrandQuotient_lattice_mul (H : T.HerbrandQuotientMultiplicativity) [Module.Finite ℤ M] {W : Type} [Fintype W] (τ : Equiv.Perm W) (hs : s ^ n = 1)
    (hτ : τ ^ n = 1) (hn : n ≠ 0) (l : M →ₗ[ℤ] W → ℝ) (hl : ∀ x w, l (s x) w = l x (τ w))
    (h0 : ∀ x, ∑ w, l x w = 0) (hu : ∀ w₁, ∃ u, ∀ w, w ≠ w₁ → l u w < 0)
    (hr : Module.finrank ℤ M + 1 = Fintype.card W) : hq s n * n = hq (pm τ ℤ) n := by
  classical
  choose u hu using hu
  let y : W → M := fun w => ∑ i ∈ Finset.range n, (s ^ i) (u ((τ ^ i) w))
  have hy : ∀ w, s (y (τ w)) = y w := fun w => by
    have := (Finset.sum_range_succ (fun i => (s ^ i) (u ((τ ^ i) w))) n).symm.trans (Finset.sum_range_succ' _ n)
    rw [hs, hτ, pow_zero, pow_zero, add_left_inj] at this
    simp only [y, map_sum]
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ' s, pow_succ τ]; rfl
  have hneg : ∀ w w', w' ≠ w → l (y w) w' < 0 := fun w w' h => by
    simp only [y, map_sum, Finset.sum_apply]
    refine Finset.sum_neg (fun i _ => ?_) (Finset.nonempty_range_iff.2 hn)
    rw [eq_pow (s' := pm τ ℝ) (fun x => funext (hl x)), permAction_pow_apply]
    exact hu _ _ ((τ ^ i).injective.ne h)
  obtain ⟨ε, e0, he⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ w w', w' ≠ w → l (y w) w' + ε < 0 := by
    have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ w w', w' ≠ w → l (y w) w' + ε < 0 := by
      simp only [Filter.eventually_all]
      intro w w' h
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [Iio_mem_nhds (neg_pos.2 (hneg w w' h))] with ε hε
      linarith [Set.mem_Iio.1 hε]
    obtain ⟨ε, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, b, a⟩
  let φ : (W → ℤ) →ₗ[ℤ] M × (Unit → ℤ) := Fintype.linearCombination ℤ fun w => (y w, 1)
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have c1 : ∑ w, c w • y w = 0 := by simpa [φ, Fintype.linearCombination_apply, Prod.fst_sum] using congrArg Prod.fst hc
    have c2 : ∑ w, c w = 0 := by
      simpa [φ, Fintype.linearCombination_apply, Prod.snd_sum] using congrFun (congrArg Prod.snd hc) ()
    let A : Matrix W W ℝ := Matrix.of fun w' w => l (y w) w' + ε
    have hA : A.det ≠ 0 := Matrix.det_ne_zero_of_sum_col_pos (fun i j h => he j i h) fun j => by
      simp only [A, Matrix.of_apply, Finset.sum_add_distrib, h0, zero_add]
      exact Finset.sum_pos (fun _ _ => e0) ⟨j, Finset.mem_univ _⟩
    have : A.mulVec (fun w => (c w : ℝ)) = 0 := funext fun w' => by
      have d1 := congrFun (congrArg l c1) w'
      have d2 := congrArg (Int.cast : ℤ → ℝ) c2
      simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply] at d1
      simp only [zsmul_eq_mul, map_zero, Pi.zero_apply] at d1
      push_cast at d2
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, d2,
        mul_zero, add_zero, Pi.zero_apply]
      simpa only [mul_comm] using d1
    funext w
    simpa using congrFun (Matrix.eq_zero_of_mulVec_eq_zero hA this) w
  have : Finite ((M × (Unit → ℤ)) ⧸ range φ) := by
    refine Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.1 ?_)
    have a := (range φ).finrank_quotient_add_finrank
    have b := (range (LinearMap.inl ℤ M (Unit → ℤ))).finrank_quotient_add_finrank
    rw [finrank_range_of_inj hφ, Module.finrank_fintype_fun_eq_card] at a
    rw [finrank_range_of_inj inl_injective, range_inl,
      (quotKerEquivOfSurjective _ snd_surjective).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_unit] at b
    omega
  let t : Module.End ℤ (M × (Unit → ℤ)) := s.prodMap (pm 1 ℤ)
  have ht : t ^ n = 1 := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · rw [show ((t ^ n) x).1 = _ from eq_pow (φ := fst ℤ _ _) (s' := s) (fun _ => rfl) n x, hs]; rfl
    · rw [show ((t ^ n) x).2 = _ from eq_pow (φ := snd ℤ _ _) (s' := pm 1 ℤ) (fun _ => rfl) n x,
        pm_one (one_pow n)]; rfl
  rw [herbrandQuotient_eq_of_finite_cokernel (s := t) H φ hφ ht]
  · have hZ : hq (pm (1 : Equiv.Perm Unit) ℤ) n = n := by
      rw [herbrandQuotient_permModule_eq_prod 1 (one_pow n) _root_.id (fun _ => ⟨_, rfl⟩) (fun _ => n) (by simp) (by simp) hn]; simp
    obtain ⟨a, -, b, -⟩ := herbrandQuotient_properties (s' := s) (s'' := pm 1 ℤ) H (inl ℤ M (Unit → ℤ)) (snd ℤ _ _) inl_injective
      snd_surjective (range_inl _ _ _) ht (fun _ => by simp [t]) fun _ => rfl
    rw [hZ] at a b
    have z : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    by_cases e : hq s n = 0
    · rw [e, zero_mul]; by_contra x; exact b (Ne.symm x) z e
    · rw [a e z]
  · intro c
    simp only [φ, Fintype.linearCombination_apply, map_sum, map_zsmul]
    refine Fintype.sum_equiv τ _ _ fun w => ?_
    rw [show t (y (τ w), 1) = (s (y (τ w)), 1) from rfl, hy]; rfl

variable {L : Type} [Field L] [NumberField L]
def pI (σ : L ≃+* L) : Equiv.Perm (InfinitePlace L) where
  toFun w := w.comap σ.toRingHom
  invFun w := w.comap σ.symm.toRingHom
  left_inv w := by ext x; simp
  right_inv w := by ext x; simp
omit [NumberField L] in
lemma infinitePlacePerm_pow_apply₂ (σ : RingAut L) (k : ℕ) (w x) : ((pI σ ^ k) w) x = w ((σ ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ]; exact ih _
omit [NumberField L] in
lemma infinitePlacePerm_pow_eq_one₂ {σ : RingAut L} (h : σ ^ n = 1) : pI σ ^ n = 1 :=
  Equiv.ext fun w => InfinitePlace.ext _ _ fun x => by rw [infinitePlacePerm_pow_apply₂, h]; rfl
def sO (σ : L ≃+* L) : Module.End ℤ (Additive (𝓞 L)ˣ) :=
  (MonoidHom.toAdditive (Units.map (RingOfIntegers.mapRingHom σ.toRingHom).toMonoidHom)).toIntLinearMap
lemma herbrandQuotient_units_mul (H : T.HerbrandQuotientMultiplicativity) (σ : RingAut L) (h : σ ^ n = 1) (hn : n ≠ 0) (hs : sO σ ^ n = 1) :
    hq (sO σ) n * n = hq (pm (pI σ) ℤ) n := by
  let l : Additive (𝓞 L)ˣ →+ InfinitePlace L → ℝ := AddMonoidHom.mk'
    (fun x w => w.mult * Real.log (w (x.toMul : L))) fun a b => funext fun w => by
      simp [Real.log_mul (Units.pos_at_place _ _).ne' (Units.pos_at_place _ _).ne', mul_add]
  refine herbrandQuotient_lattice_mul H _ hs (infinitePlacePerm_pow_eq_one₂ h) hn l.toIntLinearMap (fun x w => ?_) (fun x => Units.sum_mult_mul_log _)
    (fun w => ?_) ?_
  · have : (pI σ w).mult = w.mult := by
      classical
      unfold InfinitePlace.mult
      exact if_congr (InfinitePlace.isReal_comap_iff σ) rfl rfl
    change (w.mult : ℝ) * _ = (pI σ w).mult * _
    rw [this]; rfl
  · obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit L w
    exact ⟨Additive.ofMul u, fun w' h => mul_neg_of_pos_of_neg (Nat.cast_pos.2 InfinitePlace.mult_pos) (hu w' h)⟩
  · rw [Units.finrank_eq, Units.rank, Nat.sub_add_cancel Fintype.card_pos]
end ClassFieldsTheory.I
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WithZero CharactersWithLocalConditions
noncomputable section
namespace ClassFieldsTheory.I
open LinearMap
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
def og (w : Pl L) (u : Lˣ) : ℤ := od (evI w (principalIdele₄ L u))
lemma orderAtPlace_mul₂ (w : Pl L) (a b : Lˣ) : og w (a * b) = og w a + og w b := by simp [og, completion_ord_mul]
lemma orderAtPlace_zpow (w : Pl L) (a : Lˣ) (k : ℤ) : og w (a ^ k) = k * og w a := by simp [og, completion_ord_zpow]
lemma orderAtPlace_prod₂ (w : Pl L) {I : Type} (s : Finset I) (f : I → Lˣ) : og w (∏ i ∈ s, f i) = ∑ i ∈ s, og w (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using orderAtPlace_zpow w 1 0
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, orderAtPlace_mul₂, ih]
lemma orderAtPlace_eq_iff_valuation {w : Pl L} {u : Lˣ} {k : ℤ} : og w u = k ↔ w.valuation L u = exp (-k) := by
  rw [og, completion_ord_eq_iff, ← val_alg]; rfl
lemma valuation_eq_exp_neg_orderAtPlace (w : Pl L) (u : Lˣ) : w.valuation L u = exp (-og w u) := orderAtPlace_eq_iff_valuation.1 rfl
lemma mem_unit {T : Set (Pl L)} {u : Lˣ} : u ∈ T.unit L ↔ ∀ w ∉ T, og w u = 0 := by
  simp only [orderAtPlace_eq_iff_valuation]; rfl
lemma exists_orderAtPlace_eq_ite_of_isPrincipal (w : Pl L) (k : ℕ) (I : Ideal (𝓞 L)) (hI : I ≠ 0) (h : (w.asIdeal ^ k * I).IsPrincipal) :
    ∃ u : Lˣ, ∀ v : Pl L, ¬ v.asIdeal ∣ I → og v u = if v = w then (k : ℤ) else 0 := by
  obtain ⟨a, ha⟩ := h
  have h0 : w.asIdeal ^ k * I ≠ 0 := mul_ne_zero (pow_ne_zero _ w.ne_bot) hI
  have a0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha)
  refine ⟨Units.mk0 (a : L) (by simpa using a0), fun v hv => orderAtPlace_eq_iff_valuation.2 ?_⟩
  have : v.valuation L (a : L) = v.intValuation a := v.valuation_of_algebraMap a
  rw [Units.val_mk0, this, v.intValuation_if_neg a0, show Ideal.span {a} = _ from ha.symm, ← Associates.mk_mul_mk,
    Associates.count_mul (by simpa using pow_ne_zero k w.ne_bot) (by simpa using hI) v.associates_irreducible,
    not_not.1 (mt (Associates.count_ne_zero_iff_dvd hI v.irreducible).1 hv), Associates.mk_pow,
    Associates.count_pow (by simpa using w.ne_bot) v.associates_irreducible]
  split_ifs with e
  · rw [e, Associates.count_self w.associates_irreducible]; simp
  · rw [Associates.count_eq_zero_of_ne v.associates_irreducible w.associates_irreducible]
    · simp
    · exact fun x => e (HeightOneSpectrum.ext (associated_iff_eq.1 (Associates.mk_eq_mk_iff_associated.1 x)))
lemma exists_uniform_orderAtPlace_eq_ite : ∃ h : ℕ, h ≠ 0 ∧ ∀ w : Pl L, ∃ u : Lˣ, ∀ v, og v u = if v = w then (h : ℤ) else 0 := by
  refine ⟨Fintype.card (ClassGroup (𝓞 L)), Fintype.card_ne_zero, fun w => ?_⟩
  obtain ⟨u, hu⟩ := exists_orderAtPlace_eq_ite_of_isPrincipal w (Fintype.card (ClassGroup (𝓞 L))) 1 one_ne_zero (by
    have := pow_card_eq_one (x := ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)
    rw [← map_pow] at this
    rw [mul_one]; exact (ClassGroup.mk0_eq_one_iff _).1 this)
  exact ⟨u, fun v => hu v fun x => v.irreducible.not_isUnit (isUnit_of_dvd_one x)⟩
def Big (T : Set (Pl L)) : Prop := ∀ w ∉ T, ∃ u : Lˣ, ∀ v ∉ T, og v u = if v = w then 1 else 0
lemma Big.mono {T T' : Set (Pl L)} (h : Big T) (l : T ⊆ T') : Big T' := fun w hw =>
  (h w (mt (@l w) hw)).imp fun _ hu v hv => hu v (mt (@l v) hv)
lemma exists_big (L : Type) [Field L] [NumberField L] : ∃ T : Set (Pl L), T.Finite ∧ Big T := by
  choose I hI using ClassGroup.mk0_surjective (R := 𝓞 L)
  refine ⟨⋃ c, {v | v.asIdeal ∣ (I c).1}, Set.finite_iUnion fun c =>
    Ideal.finite_factors (nonZeroDivisors.ne_zero (I c).2), fun w _ => ?_⟩
  let p : nonZeroDivisors (Ideal (𝓞 L)) := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  obtain ⟨u, hu⟩ := exists_orderAtPlace_eq_ite_of_isPrincipal w 1 _ (nonZeroDivisors.ne_zero (I (ClassGroup.mk0 p)⁻¹).2) (by
    have : ClassGroup.mk0 (p * I (ClassGroup.mk0 p)⁻¹) = 1 := by rw [map_mul, hI, mul_inv_cancel]
    rw [pow_one]; exact (ClassGroup.mk0_eq_one_iff _).1 this)
  exact ⟨u, fun v hv => by simpa using hu v fun x => hv (Set.mem_iUnion.2 ⟨_, x⟩)⟩
lemma Big.div {T : Set (Pl L)} (h : Big T) (d : Pl L → ℤ) (hd : ∀ᶠ v in Filter.cofinite, d v = 0) :
    ∃ u : Lˣ, ∀ v ∉ T, og v u = d v := by
  choose! π hπ using h
  have hf := Filter.eventually_cofinite.1 hd
  refine ⟨∏ w ∈ hf.toFinset with w ∉ T, π w ^ d w, fun v hv => ?_⟩
  rw [orderAtPlace_prod₂, Finset.sum_congr rfl fun w hw => by rw [orderAtPlace_zpow, hπ w (Finset.mem_filter.1 hw).2 v hv]]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with e
  · rfl
  · by_contra x; exact e (by simpa [hv] using Ne.symm x)
lemma orderAtPlace_eventually_eq_zero (u : Lˣ) : ∀ᶠ v in Filter.cofinite, og v u = 0 := (val_one_ae u.ne_zero).mono fun _ h => orderAtPlace_eq_iff_valuation.2 h

def cmp (σ : L ≃+* L) (w : Pl L) : Pl L :=
  w.comap (RingOfIntegers.mapRingHom σ.toRingHom) (RingOfIntegers.mapRingEquiv σ).surjective
lemma val_cmp (σ : L ≃+* L) (w : Pl L) (a : L) : (cmp σ w).valuation L a = w.valuation L (σ a) := by
  obtain ⟨e, -, he⟩ := PlaceLiesOverAlong₂.val (c := σ.toRingHom) (v := cmp σ w) (w := w) rfl
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have h1 := he (σ.symm π)
  have p0 : σ.symm π ≠ 0 := by rintro z; rw [(map_eq_zero _).1 z] at hπ; simp at hπ; exact exp_ne_zero hπ.symm
  have h2 := valuation_eq_exp_neg_orderAtPlace (cmp σ w) (Units.mk0 _ p0)
  rw [Units.val_mk0] at h2
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at h1
  rw [hπ, h2, ← WithZero.exp_nsmul, exp_inj, nsmul_eq_mul, mul_neg, neg_inj] at h1
  have : e = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg e) h1.symm
  simpa [this] using (he a).symm
lemma finitePlace_ext_valuation {v w : Pl L} (h : ∀ a, v.valuation L a = w.valuation L a) : v = w :=
  HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := L) (by rw [Valuation.ext h])
def pF (σ : L ≃+* L) : Equiv.Perm (Pl L) where
  toFun := cmp σ
  invFun := cmp σ.symm
  left_inv w := finitePlace_ext_valuation fun a => by simp [val_cmp]
  right_inv w := finitePlace_ext_valuation fun a => by simp [val_cmp]
lemma finitePlacePerm_pow_valuation₂ (σ : RingAut L) (k : ℕ) (w x) : ((pF σ ^ k) w).valuation L x = w.valuation L ((σ ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ]; exact (val_cmp _ _ _).trans (ih _)
lemma finitePlacePerm_pow_eq_one₂ {σ : RingAut L} (h : σ ^ n = 1) : pF σ ^ n = 1 :=
  Equiv.ext fun w => finitePlace_ext_valuation fun x => by rw [finitePlacePerm_pow_valuation₂, h]; rfl
lemma orderAtPlace_finitePlacePerm (σ : L ≃+* L) (w : Pl L) (u : Lˣ) : og (pF σ w) u = og w (Units.map σ.toMonoidHom u) :=
  orderAtPlace_eq_iff_valuation.2 ((val_cmp _ _ _).trans (valuation_eq_exp_neg_orderAtPlace w (Units.map σ.toMonoidHom u)))
variable {T : Set (Pl L)}
def sU (σ : L ≃+* L) (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T) : Module.End ℤ (Additive (T.unit L)) :=
  (MonoidHom.toAdditive (((Units.map σ.toMonoidHom).comp (T.unit L).subtype).codRestrict _ fun u =>
    mem_unit.2 fun w hw => (orderAtPlace_finitePlacePerm σ w u).symm.trans (mem_unit.1 u.2 _ (mt (hT w).1 hw)))).toIntLinearMap
def vv (x : Additive (T.unit L)) : L := (x.toMul.1 : Lˣ)
lemma sUnitVal_injective {x y : Additive (T.unit L)} (h : vv x = vv y) : x = y :=
  Additive.toMul.injective (Subtype.ext (Units.ext h))
lemma sUnitVal_action_pow (σ : RingAut L) (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T) (k : ℕ) (x) : vv ((sU σ hT ^ k) x) = (σ ^ k) (vv x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ']; exact congrArg σ ih
lemma sUnitVal_cyclicNormOperator (σ : RingAut L) (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T) (x) :
    vv (CyclicNormOperator (sU σ hT) n x) = ∏ i ∈ Finset.range n, (σ ^ i) (vv x) := by
  simp only [← sUnitVal_action_pow σ hT]; simp [CyclicNormOperator, vv]
lemma sUnitVal_action_sub_one (σ : RingAut L) (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T) (x) : vv ((sU σ hT - 1) x) = σ (vv x) / vv x := by
  simp [vv, sU]
lemma val_O (u : (𝓞 L)ˣ) (w : Pl L) : og w (Units.map (algebraMap (𝓞 L) L).toMonoidHom u) = 0 :=
  orderAtPlace_eq_iff_valuation.2 (w.valuation_eq_one_iff_notMem.2 fun x => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ x u.isUnit))
def iO (T : Set (Pl L)) : Additive (𝓞 L)ˣ →ₗ[ℤ] Additive (T.unit L) := (MonoidHom.toAdditive
  ((Units.map (algebraMap (𝓞 L) L).toMonoidHom).codRestrict (T.unit L) fun u =>
    mem_unit.2 fun w _ => val_O u w)).toIntLinearMap
lemma sUnitVal_unitsInclusion (x) : vv (iO T x) = (x.toMul.1 : L) := rfl
lemma unitsToSUnits_injective : Function.Injective (iO T) := fun x y e =>
  Additive.toMul.injective (Units.ext (RingOfIntegers.ext (by rw [← sUnitVal_unitsInclusion (T := T), e, sUnitVal_unitsInclusion])))
def unitValuationMap (T : Set (Pl L)) : Additive (T.unit L) →ₗ[ℤ] T → ℤ := (AddMonoidHom.mk'
  (fun (x : Additive (T.unit L)) (w : T) => og w.1 x.toMul.1)
  fun a b => funext fun w => orderAtPlace_mul₂ w.1 a.toMul.1 b.toMul.1).toIntLinearMap
lemma pU_eq_og_toMul (x w) : unitValuationMap T x w = og w.1 x.toMul.1 := rfl
lemma finite_quotient_range_sUnitOrderMap [Finite T] : Finite ((T → ℤ) ⧸ range (unitValuationMap T)) := by
  obtain ⟨c, c0, hc⟩ := exists_uniform_orderAtPlace_eq_ite (L := L)
  choose u hu using hc
  refine Module.finite_of_fg_torsion _ fun x => ?_
  obtain ⟨x, rfl⟩ := (range (unitValuationMap T)).mkQ_surjective x
  refine ⟨⟨c, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 c0)⟩, ?_⟩
  have := Fintype.ofFinite T
  rw [Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, pi_eq_sum_univ x,
    Finset.smul_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ⟨Additive.ofMul ⟨u w, mem_unit.2 fun v hv => ?_⟩, funext fun v => (hu w v).trans ?_⟩
  · rw [hu, if_neg]; rintro rfl; exact hv w.2
  · simp [Subtype.ext_iff, eq_comm]
lemma range_unitsToSUnits_eq_ker : range (iO T) = ker (unitValuationMap T) := by
  ext x; constructor
  · rintro ⟨y, rfl⟩
    exact funext fun w => val_O _ _
  · intro hx
    have k : ∀ w, og w x.toMul.1 = 0 := fun w => if e : w ∈ T then congrFun hx ⟨w, e⟩ else mem_unit.1 x.toMul.2 w e
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L (vv x) fun w => (orderAtPlace_eq_iff_valuation.1 (k w)).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L (vv x)⁻¹ fun w => by
      rw [map_inv₀, vv, orderAtPlace_eq_iff_valuation.1 (k w)]; simp
    have : a * b = 1 := RingOfIntegers.ext (by
      rw [show ((a * b : 𝓞 L) : L) = algebraMap _ L a * algebraMap _ L b from rfl, ha, hb]
      exact mul_inv_cancel₀ (Units.ne_zero _))
    exact ⟨Additive.ofMul (Units.mkOfMulEqOne a b this), sUnitVal_injective ha⟩
lemma herbrandQuotient_sUnits_mul (H : ClassFieldsTheory.T.HerbrandQuotientMultiplicativity) (σ : RingAut L) (h : σ ^ n = 1) (hn : n ≠ 0) [Finite T] (hT : ∀ w, pF σ w ∈ T ↔ w ∈ T)
    (a : hq (pm (pI σ) ℤ) n ≠ 0) (b : hq (pm ((pF σ).subtypePerm hT) ℤ) n ≠ 0) :
    hq (sU σ hT) n * n = hq (pm (pI σ) ℤ) n * hq (pm ((pF σ).subtypePerm hT) ℤ) n := by
  have hs : sU σ hT ^ n = 1 := LinearMap.ext fun x => sUnitVal_injective (by rw [sUnitVal_action_pow, h]; rfl)
  have ei : ∀ x, iO T (sO σ x) = sU σ hT (iO T x) := fun x => sUnitVal_injective rfl
  have hO := herbrandQuotient_units_mul H σ h hn (LinearMap.ext fun x => unitsToSUnits_injective (T := T) (by rw [eq_pow ei, hs]; rfl))
  have := finite_quotient_range_sUnitOrderMap (T := T)
  have e : (pF σ).subtypePerm hT ^ n = 1 := by rw [Equiv.Perm.subtypePerm_pow]; exact Equiv.ext fun x => Subtype.ext (congrArg (· x.1) (finitePlacePerm_pow_eq_one₂ h))
  rw [herbrandQuotient_mul_of_exact (s'' := pm ((pF σ).subtypePerm hT) ℤ) H (iO T) (unitValuationMap T) unitsToSUnits_injective range_unitsToSUnits_eq_ker hs (pm_one e) ei
    (fun x => funext fun w => (orderAtPlace_finitePlacePerm σ _ _).symm) (fun z => a (by rw [← hO, z, zero_mul])) b, ← hO]
  ring
lemma idx {G : Type} [Group G] (A B : Subgroup G) (A' B' : Submodule ℤ (Additive (T.unit L))) (j : G →* Lˣ)
    (hj : Function.Injective j) (hA : ∀ u : Lˣ, (∃ a ∈ A, j a = u) ↔ ∃ x ∈ A', vv x = u)
    (hB : ∀ u : Lˣ, (∃ a ∈ B, j a = u) ↔ ∃ x ∈ B', vv x = u) :
    A'.toAddSubgroup.relIndex B'.toAddSubgroup = A.relIndex B := by
  have k : ∀ (A : Subgroup G) (A' : Submodule ℤ (Additive (T.unit L))),
      (∀ u : Lˣ, (∃ a ∈ A, j a = u) ↔ ∃ x ∈ A', vv x = u) →
      (AddSubgroup.toSubgroup' A'.toAddSubgroup).map (T.unit L).subtype = A.map j := fun A A' h =>
    Subgroup.ext fun u => ((h u).trans ⟨fun ⟨x, a, b⟩ => ⟨x.toMul, a, Units.ext b⟩,
      fun ⟨x, a, b⟩ => ⟨Additive.ofMul x, a, congrArg Units.val b⟩⟩).symm
  rw [← Subgroup.relIndex_map_map_of_injective A B hj, ← k A A' hA, ← k B B' hB,
    Subgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective]
  rfl
lemma herbrandQuotient_trivial_permModule {W : Type} [Fintype W] {τ : Equiv.Perm W} (h : τ = 1) (hn : n ≠ 0) :
    hq (pm τ ℤ) n = n ^ Fintype.card W := by
  rw [h, herbrandQuotient_permModule_eq_prod 1 (one_pow n) _root_.id (fun _ => ⟨_, rfl⟩) (fun _ => n) (by simp)
    (fun v => by rw [Finset.card_eq_one.2 ⟨v, by ext; simp⟩, mul_one]) hn]; simp
end ClassFieldsTheory.I
namespace ClassFieldsTheory
open I
theorem sUnit (H : T.HerbrandQuotientMultiplicativity) : T.SUnitPowerIndex₂ := by
  intro k _ S n U hn hμ hU
  obtain rfl : U = (S : Set (Pl k)).unit k := Subgroup.ext hU
  have : NeZero n := ⟨hn.ne'⟩
  have e1 : pF (1 : RingAut k) = 1 := by simpa using finitePlacePerm_pow_eq_one₂ (σ := (1 : RingAut k)) (n := 1) (one_pow 1)
  have e2 : pI (1 : RingAut k) = 1 := by simpa using infinitePlacePerm_pow_eq_one₂ (σ := (1 : RingAut k)) (n := 1) (one_pow 1)
  have hT : ∀ w, pF (1 : RingAut k) w ∈ (S : Set (Pl k)) ↔ w ∈ (S : Set (Pl k)) := by simp [e1]
  have n0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have a := herbrandQuotient_trivial_permModule e2 hn.ne'
  have b := herbrandQuotient_trivial_permModule (τ := (pF (1 : RingAut k)).subtypePerm hT) (Equiv.ext fun x => Subtype.ext (congrArg (· x.1) e1)) hn.ne'
  have := herbrandQuotient_sUnits_mul H 1 (one_pow n) hn.ne' hT (a ▸ pow_ne_zero _ n0) (b ▸ pow_ne_zero _ n0)
  have hN : ∀ x, vv (CyclicNormOperator (sU (1 : RingAut k) hT) n x) = vv x ^ n := fun x => by simp [sUnitVal_cyclicNormOperator]
  have hD : ∀ x, (sU (1 : RingAut k) hT - 1) x = 0 := fun x => sUnitVal_injective (by
    rw [sUnitVal_action_sub_one]; exact div_self (Units.ne_zero _))
  have H0 : h0 (sU (1 : RingAut k) hT) n = (((S : Set (Pl k)).unit k).map (powMonoidHom n)).relIndex ((S : Set (Pl k)).unit k) := by
    refine idx _ _ _ _ (MonoidHom.id _) Function.injective_id (fun u => ⟨?_, ?_⟩) fun u => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨Additive.ofMul ⟨x, hx⟩, rfl⟩, (hN _).trans (by simp [vv])⟩
    · rintro ⟨_, ⟨x, rfl⟩, e⟩; exact ⟨_, ⟨_, x.toMul.2, rfl⟩, Units.ext (by rw [← e, hN]; simp [vv])⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨Additive.ofMul ⟨x, hx⟩, hD _, rfl⟩
    · rintro ⟨x, -, e⟩; exact ⟨_, x.toMul.2, Units.ext e⟩
  have H1 : h1 (sU (1 : RingAut k) hT) n = n := by
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
    have hz' : IsPrimitiveRoot (⟨z, hμ z hz.pow_eq_one⟩ : k) n := IsPrimitiveRoot.coe_submonoidClass_iff.1 hz
    refine (idx ⊥ (rootsOfUnity n k) _ _ (MonoidHom.id _) Function.injective_id (fun u => ⟨?_, ?_⟩) fun u => ⟨?_, ?_⟩).trans
      ((Subgroup.relIndex_bot_left _).trans hz'.card_rootsOfUnity)
    · rintro ⟨_, rfl, rfl⟩; exact ⟨0, zero_mem _, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, e⟩; exact ⟨1, rfl, Units.ext (by rw [← e, hD]; rfl)⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ^ n = 1 := hx
      refine ⟨Additive.ofMul ⟨x, mem_unit.2 fun w _ => ?_⟩, sUnitVal_injective ((hN _).trans (congrArg Units.val hx')), rfl⟩
      have := orderAtPlace_zpow w x n
      rw [zpow_natCast, hx', show og w 1 = 0 by simpa using orderAtPlace_zpow w 1 0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hn.ne')
    · rintro ⟨x, hx, e⟩
      refine ⟨u, Units.ext ?_, rfl⟩
      rw [Units.val_pow_eq_pow_val, ← e, ← hN, show CyclicNormOperator _ n x = 0 from hx]; rfl
  rw [a, b, hq, H0, H1, div_mul_cancel₀ _ n0] at this
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at this
  rw [pow_add, mul_comm]
  exact_mod_cast this
end ClassFieldsTheory
end
end
section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WithZero
noncomputable section
namespace ClassFieldsTheory.I
open LinearMap
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K) in
def bl (w : Pl L) : Pl K := w.under (𝓞 K)
lemma mem_Tv' {v : Pl K} {w : Pl L} : w ∈ PlacesOverHom (algebraMap K L) v ↔ bl K w = v :=
  mem_placesOverHom.trans ⟨fun h => HeightOneSpectrum.ext h, fun h => congrArg HeightOneSpectrum.asIdeal h⟩
lemma placeBelow_surjective₄ : Function.Surjective (bl K : Pl L → Pl K) := fun v => by
  have := v.isMaximal
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext h2.over.symm⟩
abbrev up (a : Kˣ) : Lˣ := Units.map (algebraMap K L).toMonoidHom a
lemma orderAtPlace_algebraMap_eq_zero_iff (w : Pl L) (a : Kˣ) : og w (up a) = 0 ↔ og (bl K w) a = 0 := by
  obtain ⟨e, e0, he⟩ := PlaceLiesOverAlong₂.val (mem_placesOverHom.1 (mem_Tv'.2 (rfl : bl K w = _)))
  have : og w (up a) = e * og (bl K w) a := orderAtPlace_eq_iff_valuation.2 ((he a).trans (by rw [valuation_eq_exp_neg_orderAtPlace, ← WithZero.exp_nsmul]; simp))
  simp [this, e0]
variable (K L) in
lemma unr_ae : ∃ S : Set (Pl K), S.Finite ∧ ∀ w : Pl L, bl K w ∉ S → ∀ a : Kˣ, og w (up a) = og (bl K w) a := by
  let _ : Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  have : Algebra.IsSeparable (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) := inferInstance
  refine ⟨_, (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L))).image (bl K), fun w hw a => ?_⟩
  have := w.isPrime
  have : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := not_dvd_differentIdeal_iff.1 fun h => hw ⟨w, h, rfl⟩
  have : w.asIdeal.LiesOver (bl K w).asIdeal := ⟨rfl⟩
  have h := HeightOneSpectrum.valuation_liesOver L (bl K w) w (a : K)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (bl K w).ne_bot, Ideal.ramificationIdx_eq_one, pow_one] at h
  exact orderAtPlace_eq_iff_valuation.2 (h.symm.trans (valuation_eq_exp_neg_orderAtPlace _ _))
abbrev ra (g : L ≃ₐ[K] L) : RingAut L := MulSemiringAction.toRingAut (L ≃ₐ[K] L) L g
lemma placeBelow_finitePlacePerm (g : L ≃ₐ[K] L) (w : Pl L) : bl K (pF (ra g) w) = bl K w :=
  HeightOneSpectrum.ext (Ideal.ext fun x => by
    change RingOfIntegers.mapRingHom (ra g).toRingHom (algebraMap _ _ x) ∈ w.asIdeal ↔ algebraMap _ _ x ∈ w.asIdeal
    rw [show RingOfIntegers.mapRingHom (ra g).toRingHom (algebraMap _ _ x) = algebraMap _ _ x from
      RingOfIntegers.ext (g.commutes x)])
variable [IsGalois K L] {g : L ≃ₐ[K] L} (hg : ∀ x, x ∈ Subgroup.zpowers g)
include hg
lemma pw (τ : L ≃ₐ[K] L) : ∃ k : ℕ, ra g ^ k = ra τ := by
  obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg τ)
  exact ⟨k, (map_pow _ _ _).symm⟩
lemma placeBelow_eq_iff_exists_pow (w w' : Pl L) : bl K w = bl K w' ↔ ∃ k : ℕ, (pF (ra g) ^ k) w = w' := by
  have e : ∀ k : ℕ, (pF (ra g) ^ k) w = pF (ra g ^ k) w := fun k => finitePlace_ext_valuation fun a => (finitePlacePerm_pow_valuation₂ _ _ _ _).trans
    (val_cmp _ _ _).symm
  constructor
  · intro h
    have := w.isPrime; have := w'.isPrime
    have : w.asIdeal.LiesOver (bl K w).asIdeal := ⟨rfl⟩
    have : w'.asIdeal.LiesOver (bl K w).asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal h⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (bl K w).asIdeal w'.asIdeal w.asIdeal (L ≃ₐ[K] L)
    obtain ⟨k, hk⟩ := pw hg τ
    refine ⟨k, (e k).trans (HeightOneSpectrum.ext (Ideal.ext fun x => ?_))⟩
    rw [hk]
    change τ • x ∈ w.asIdeal ↔ _
    rw [← hτ, Ideal.smul_mem_pointwise_smul_iff]
  · rintro ⟨k, rfl⟩
    rw [e, ← map_pow, placeBelow_finitePlacePerm]
lemma infinitePlace_comap_eq_iff_exists_pow (w w' : InfinitePlace L) :
    w.comap (algebraMap K L) = w'.comap (algebraMap K L) ↔ ∃ k : ℕ, (pI (ra g) ^ k) w = w' := by
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq h
    obtain ⟨k, hk⟩ := pw hg τ⁻¹
    exact ⟨k, InfinitePlace.ext _ _ fun x => by rw [infinitePlacePerm_pow_apply₂, hk]; rfl⟩
  · rintro ⟨k, rfl⟩
    refine InfinitePlace.ext _ _ fun x => ?_
    rw [InfinitePlace.comap_apply, InfinitePlace.comap_apply, infinitePlacePerm_pow_apply₂, ← map_pow]
    exact congrArg w ((g ^ k).commutes x).symm
lemma ringAut_pow_finrank_eq_one : ra g ^ Module.finrank K L = 1 := by
  rw [← map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one', map_one]
lemma algebraMap_norm_eq_prod_pow₂ (x : L) : algebraMap K L (Algebra.norm K x) = ∏ i ∈ Finset.range (Module.finrank K L), (ra g ^ i) x := by
  rw [Algebra.norm_eq_prod_automorphisms, ← IsCyclic.image_range_card hg, IsGalois.card_aut_eq_finrank,
    Finset.prod_image]
  · exact Finset.prod_congr rfl fun i _ => by rw [← map_pow]; rfl
  · rw [← IsGalois.card_aut_eq_finrank, ← orderOf_eq_card_of_forall_mem_zpowers hg, Finset.coe_range]
    exact pow_injOn_Iio_orderOf
omit hg
variable (L) in
def eI (v : InfinitePlace K) : ℕ := if v.IsUnramifiedIn L then 1 else 2
lemma infiniteLocalDegree_mul_card_eq_finrank (v : InfinitePlace K) :
    eI L v * (Finset.univ.filter fun w : InfinitePlace L => w.comap (algebraMap K L) = v).card = Module.finrank K L := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group _ w, mul_comm,
    ← Nat.card_eq_fintype_card (α := MulAction.stabilizer _ w), InfinitePlace.card_stabilizer, eI,
    InfinitePlace.isUnramifiedIn_comap, ← Set.toFinset_card]
  congr 2
  · ext w'; simp [InfinitePlace.mem_orbit_iff, eq_comm]
variable (L) in
def SUnitNorms₂ (S : Set (Pl K)) : Subgroup Kˣ := ((bl K ⁻¹' S : Set (Pl L)).unit L).map (Units.map (Algebra.norm K : L →* K))
include hg in
theorem glob (H : T.HerbrandQuotientMultiplicativity) (S : Finset (Pl K)) (big : Big (S : Set (Pl K)))
    (hu : ∀ w : Pl L, bl K w ∉ S → ∀ a : Kˣ, og w (up a) = og (bl K w) a) (e : Pl K → ℕ)
    (he : ∀ v ∈ S, e v * (PlacesOverHom (algebraMap K L) v).card = Module.finrank K L) :
    (SUnitNorms₂ L S).relIndex ((S : Set (Pl K)).unit K) * Module.finrank K L = (∏ v : InfinitePlace K, eI L v) * ∏ v ∈ S, e v := by
  have hn : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  let T : Set (Pl L) := bl K ⁻¹' S
  have hT : ∀ w, pF (ra g) w ∈ T ↔ w ∈ T := fun w => by simp only [T, Set.mem_preimage, placeBelow_finitePlacePerm]
  have : Finite T := (S.biUnion (PlacesOverHom (algebraMap K L))).finite_toSet.subset fun w hw =>
    Finset.mem_biUnion.2 ⟨_, hw, mem_Tv'.2 rfl⟩
  have := Fintype.ofFinite T
  have a := herbrandQuotient_permModule_eq_prod _ (infinitePlacePerm_pow_eq_one₂ (ringAut_pow_finrank_eq_one hg)) _ InfinitePlace.comap_surjective (eI L) (infinitePlace_comap_eq_iff_exists_pow hg) infiniteLocalDegree_mul_card_eq_finrank hn
  have b := herbrandQuotient_permModule_eq_prod ((pF (ra g)).subtypePerm hT) (by
      rw [Equiv.Perm.subtypePerm_pow]; exact Equiv.ext fun x => Subtype.ext (congrArg (· x.1) (finitePlacePerm_pow_eq_one₂ (ringAut_pow_finrank_eq_one hg))))
    (fun w => (⟨bl K w.1, w.2⟩ : S)) (fun v => by
      obtain ⟨w, hw⟩ := placeBelow_surjective₄ (L := L) v.1
      exact ⟨⟨w, show bl K w ∈ S from hw ▸ v.2⟩, Subtype.ext hw⟩) (fun v => e v)
    (fun w w' => by simp only [Subtype.ext_iff, placeBelow_eq_iff_exists_pow hg, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply])
    (fun v => by
      rw [← he v v.2]
      congr 1
      refine Finset.card_bij (fun w _ => w.1) (fun w hw => mem_Tv'.2 (congrArg Subtype.val (Finset.mem_filter.1 hw).2))
        (fun _ _ _ _ => Subtype.ext) fun w hw => ⟨⟨w, show bl K w ∈ S from mem_Tv'.1 hw ▸ v.2⟩, ?_, rfl⟩
      simpa [Subtype.ext_iff] using mem_Tv'.1 hw) hn
  have := herbrandQuotient_sUnits_mul H (ra g) (ringAut_pow_finrank_eq_one hg) hn hT
    (a ▸ Finset.prod_ne_zero_iff.2 fun v _ => Nat.cast_ne_zero.2 fun z => hn (by rw [← infiniteLocalDegree_mul_card_eq_finrank v, z, zero_mul]))
    (b ▸ Finset.prod_ne_zero_iff.2 fun v _ => Nat.cast_ne_zero.2 fun z => hn (by rw [← he v v.2, z, zero_mul]))
  have hN : ∀ x, vv (CyclicNormOperator (sU (ra g) hT) (Module.finrank K L) x) = algebraMap K L (Algebra.norm K (vv x)) :=
    fun x => by rw [sUnitVal_cyclicNormOperator, algebraMap_norm_eq_prod_pow₂ hg]
  have H0 : h0 (sU (ra g) hT) (Module.finrank K L) = (SUnitNorms₂ L S).relIndex ((S : Set (Pl K)).unit K) := by
    refine idx _ _ _ _ (Units.map (algebraMap K L).toMonoidHom) (Units.map_injective (algebraMap K L).injective)
      (fun u => ⟨?_, ?_⟩) fun u => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨Additive.ofMul ⟨x, hx⟩, rfl⟩, hN _⟩
    · rintro ⟨_, ⟨x, rfl⟩, e⟩; exact ⟨_, ⟨_, x.toMul.2, rfl⟩, Units.ext (by rw [← e, hN]; rfl)⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Additive.ofMul ⟨up x, mem_unit.2 fun w hw => (orderAtPlace_algebraMap_eq_zero_iff w x).2 (mem_unit.1 hx _ hw)⟩, sUnitVal_injective ?_, rfl⟩
      rw [sUnitVal_action_sub_one]
      exact (congrArg (· / _) (g.commutes x)).trans (div_self (up x : Lˣ).ne_zero)
    · rintro ⟨x, hx, e⟩
      have h1 := sUnitVal_action_sub_one (ra g) hT x
      rw [show (sU (ra g) hT - 1) x = 0 from hx, e, eq_div_iff u.ne_zero] at h1
      have h2 : g u = u := h1.symm.trans (one_mul _)
      obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (u : L)).2 fun f =>
        (Subgroup.zpowers_le (H := MulAction.stabilizer _ (u : L))).2 h2 (hg f)
      have a0 : a ≠ 0 := by rintro rfl; exact u.ne_zero (by simpa using ha.symm)
      have h3 : up (Units.mk0 a a0) = x.toMul.1 := Units.ext (ha.trans e.symm)
      refine ⟨Units.mk0 a a0, mem_unit.2 fun v hv => ?_, Units.ext ha⟩
      obtain ⟨w, rfl⟩ := placeBelow_surjective₄ (L := L) v
      rw [← orderAtPlace_algebraMap_eq_zero_iff, h3]
      exact mem_unit.1 x.toMul.2 w hv
  have H1 : h1 (sU (ra g) hT) (Module.finrank K L) = 1 := by
    refine AddSubgroup.relIndex_eq_one.2 fun x hx => ?_
    have : IsCyclic (L ≃ₐ[K] L) := ⟨g, hg⟩
    have h1 := hN x
    rw [show CyclicNormOperator _ _ x = 0 from hx] at h1
    obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg (x := vv x)
      ((algebraMap K L).injective (h1.symm.trans (map_one _).symm))
    have h2 : y = x.toMul.1 * Units.map (ra g).toMonoidHom y :=
      Units.ext ((div_eq_iff (Units.map (ra g).toMonoidHom y).ne_zero).1 hy)
    have h3 : ∀ w ∉ T, og (pF (ra g) w) y = og w y := fun w hw => by
      have := congrArg (og w) h2
      rw [orderAtPlace_mul₂, mem_unit.1 x.toMul.2 w hw, zero_add, ← orderAtPlace_finitePlacePerm] at this
      exact this.symm
    have h4 : ∀ w ∉ T, ∀ w', bl K w = bl K w' → og w' y = og w y := fun w hw w' e => by
      obtain ⟨k, rfl⟩ := (placeBelow_eq_iff_exists_pow hg _ _).1 e
      clear e
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, h3, ih]
        exact show bl K _ ∉ S from (placeBelow_eq_iff_exists_pow hg _ _).2 ⟨k, rfl⟩ ▸ hw
    choose r hr using placeBelow_surjective₄ (K := K) (L := L)
    obtain ⟨c, hc⟩ := big.div (fun v => og (r v) y)
      ((Function.LeftInverse.injective hr).tendsto_cofinite.eventually (orderAtPlace_eventually_eq_zero y))
    refine ⟨Additive.ofMul ⟨up c * y⁻¹, mem_unit.2 fun w hw => ?_⟩, sUnitVal_injective ?_⟩
    · rw [orderAtPlace_mul₂, hu w hw, hc _ hw, ← zpow_neg_one, orderAtPlace_zpow, h4 w hw _ (hr _).symm]; ring
    · rw [sUnitVal_action_sub_one, ← hy]
      change g (algebraMap K L c * (y⁻¹ : Lˣ)) / (algebraMap K L c * (y⁻¹ : Lˣ)) = _
      have := (up c : Lˣ).ne_zero
      have : algebraMap K L c ≠ 0 := this
      have := y.ne_zero
      simp only [map_mul, AlgEquiv.commutes, Units.val_inv_eq_inv_val, map_inv₀]
      field_simp
  rw [a, b, hq, H0, H1, Finset.prod_coe_sort S fun v => (e v : ℚ)] at this
  rw [Nat.cast_one, div_one] at this
  exact_mod_cast this
end ClassFieldsTheory.I
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
noncomputable section
namespace ClassFieldsTheory.K

structure Hyp : Prop where
  rc : T.Recip
  wa : T.WeakApproximation₃
  os : T.OpenSub
  ni : T.ExistsIdeleNorm
  ng : T.NormGroupProperties
variable {k L F : Fld} [NumberField k] {A B : Type} [CommGroup A] [CommGroup B]
def IsArtinMapAlmostEverywhere (k : Fld) [NumberField k] (χ : Gal k →* A) (ω : IdeleGroup₄ k →* A) : Prop :=
  IsOpenKernelHeckeCharacter₃ ω ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ (v : Pl k) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
    (m : Zb) ∉ P → ∀ (g : Gal k) a, IsDeg k P g (od a) → ω (atI v a) = χ g
def Cut (χ : Gal k →* A) (L : Fld) : Prop := ∀ g, χ g = 1 ↔ (g : G) ∈ Gal L
def Op (χ : Gal k →* A) : Prop := ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1
variable {χ χ' : Gal k →* A} {ω ω' : IdeleGroup₄ k →* A}

lemma Op.cut (h : Op χ) : ∃ L, AbG k L ∧ Cut χ L := by
  obtain ⟨N, _, hN⟩ := h
  have : FiniteDimensional ℚ k := inferInstance
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_fld' (H := Gal k) (V := χ.ker.map (Gal k).subtype) (N := N) le_rfl
    (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, hg.1⟩, hN _ hg.2, rfl⟩
  have c : Cut χ L := fun g => ⟨fun e => h3 ⟨g, e, rfl⟩, fun e => by
    obtain ⟨g', e1, e2⟩ := h4 ⊤ le_top inf_le_right ⟨trivial, e⟩
    rwa [← show g' = g from Subtype.ext e2]⟩
  have e : ∀ a b : Gal k, χ (a * b * a⁻¹ * b⁻¹) = 1 := fun a b => by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (χ a), mul_inv_cancel_right, mul_inv_cancel]
  exact ⟨L, ⟨h2, h1, fun a ha b hb => (c _).1 (e ⟨a, ha⟩ ⟨b, hb⟩)⟩, c⟩
omit [NumberField k] in
lemma Op.comp (h : Op χ) (q : A →* B) : Op (q.comp χ) := h.imp fun _ h => ⟨h.1, fun g e => by simp [h.2 g e]⟩
omit [NumberField k] in
lemma Op.prod {χ' : Gal k →* B} (h : Op χ) (h' : Op χ') : Op (χ.prod χ') := by
  obtain ⟨N, _, h⟩ := h
  obtain ⟨N', _, h'⟩ := h'
  exact ⟨N ⊔ N', inferInstance, fun g e => Prod.ext (h g (Gal_anti le_sup_left e)) (h' g (Gal_anti le_sup_right e))⟩
omit [NumberField k] in
lemma Cut.op (h : Cut χ L) (hL : AbG k L) : Op χ := ⟨L, hL.2.1, fun g => (h g).2⟩
abbrev res (h : k ≤ F) (χ : Gal k →* A) : Gal F →* A := χ.comp (Subgroup.inclusion (Gal_anti h))
omit [NumberField k] in
lemma Op.res (h : Op χ) (hF : k ≤ F) : Op (res hF χ) := h.imp fun _ h => ⟨h.1, fun _ e => h.2 _ e⟩
omit [NumberField k] in
lemma galois_of_abelian (h : AbG k L) : GalOver k L := ⟨h.1, fun g hg n hn => by
  simpa using mul_mem (h.2.2 g hg n (Gal_anti h.1 hn)) hn⟩
omit [NumberField k] in
lemma ex_char (h : AbG k L) : ∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (χ : Gal k →* A),
    Function.Surjective χ ∧ Cut χ L := by
  have : ((Gal L).subgroupOf (Gal k)).Normal := ⟨fun n hn g => (galois_of_abelian h).2 g g.2 n hn⟩
  have := h.2.1
  have := finiteIndex_gal_of_finiteDimensional L
  refine ⟨_, { (inferInstance : Group (Gal k ⧸ (Gal L).subgroupOf (Gal k))) with mul_comm := fun a b => ?_ },
    inferInstance, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, fun g => QuotientGroup.eq_one_iff _⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  refine QuotientGroup.eq.2 ?_
  simpa [Subgroup.mem_subgroupOf, mul_assoc] using h.2.2 _ (inv_mem b.2) _ (inv_mem a.2)

lemma isArt_deg (h : IsArt k χ ω) {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (hu : ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1) (g : Gal k) (a) (hg : IsDeg k P g (od a)) :
    ω (atI v a) = χ g := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  rw [h.2 v P hP ho hu ⟨φ, hφ.1⟩ hφ a, ← map_zpow, eq_comm, eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact hu _ ((isDeg_iff hφ).1 hg).1
lemma ex_deg (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] (n : ℤ) : ∃ g : Gal k, IsDeg k P g n := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  exact ⟨⟨φ, hφ.1⟩ ^ n, (isDeg_iff hφ).2 (by simp)⟩
lemma isArt_w (h : IsArt k χ ω) (ho : Op χ) : IsArtinMapAlmostEverywhere k χ ω := by
  obtain ⟨N, _, hN⟩ := ho
  obtain ⟨m, h0, hm⟩ := ram_finite N
  exact ⟨h.1, m, h0, fun v P hP ho hn => isArt_deg h hP ho fun g e => hN g (hm P hn e)⟩
lemma IsOpenKernelHeckeCharacter₄.comp (h : IsOpenKernelHeckeCharacter₃ ω) (q : A →* B) : IsOpenKernelHeckeCharacter₃ (q.comp ω) :=
  ⟨Subgroup.isOpen_mono (fun a e => by simp [MonoidHom.mem_ker.1 e]) h.1, fun u => by simp [h.2 u]⟩
lemma IsArtinMapAlmostEverywhere.comp (h : IsArtinMapAlmostEverywhere k χ ω) (q : A →* B) : IsArtinMapAlmostEverywhere k (q.comp χ) (q.comp ω) :=
  ⟨IsOpenKernelHeckeCharacter₄.comp h.1 q, h.2.imp fun _ h => ⟨h.1, fun v P a b c g d e => congrArg q (h.2 v P a b c g d e)⟩⟩
lemma ex_S {K : Type} [Field K] [NumberField K] {m : ℕ} (h : m ≠ 0) :
    ∃ S : Finset (Pl K), ∀ v, v ∈ S ↔ (m : 𝓞 K) ∈ v.asIdeal :=
  ⟨(Ideal.finite_factors (I := Ideal.span {(m : 𝓞 K)}) (by simpa)).toFinset, fun v => by
    simp [Ideal.dvd_span_singleton]⟩
lemma heckeCharacter_ext_outside_finset₂ (H : Hyp) (h : IsOpenKernelHeckeCharacter₃ ω) (h' : IsOpenKernelHeckeCharacter₃ ω') (S : Finset (Pl k)) (e : ∀ v ∉ S, ∀ b, ω (atI v b) = ω' (atI v b)) :
    ω = ω' := by
  have := H.wa k (ω.eqLocus ω') S (Subgroup.isOpen_mono (H₁ := ω.ker ⊓ ω'.ker)
    (fun a e => e.1.trans e.2.symm) (h.1.inter h'.1)) (by rintro _ ⟨u, rfl⟩; exact (h.2 u).trans (h'.2 u).symm) e
  exact MonoidHom.ext fun a => (this.ge trivial : a ∈ ω.eqLocus ω')
lemma IsArtinMapAlmostEverywhere.uniq (H : Hyp) (h : IsArtinMapAlmostEverywhere k χ ω) (h' : IsArtinMapAlmostEverywhere k χ ω') : ω = ω' := by
  obtain ⟨m, h0, hm⟩ := h.2
  obtain ⟨m', h0', hm'⟩ := h'.2
  obtain ⟨S, hS⟩ := ex_S (K := k) (mul_ne_zero h0 h0')
  refine heckeCharacter_ext_outside_finset₂ H h.1 h'.1 S fun v hv b => ?_
  obtain ⟨P, hP, ho⟩ := exists_over k v
  rw [hS, ← ho, nat_mem_under, Nat.cast_mul] at hv
  obtain ⟨g, hg⟩ := ex_deg k P (od b)
  rw [hm v P hP ho (fun e => hv (P.mul_mem_right _ e)) g b hg, hm' v P hP ho (fun e => hv (P.mul_mem_left _ e)) g b hg]
lemma IsArtinMapAlmostEverywhere.spec (H : Hyp) (h : IsArtinMapAlmostEverywhere k χ ω) (hL : AbG k L) (c : Cut χ L) :
    IsArt k χ ω ∧ ω.ker = IdeleNormGroup k L ∧ ω.range = χ.range := by
  obtain ⟨ω', h'⟩ := H.rc k L hL A χ c
  rwa [h.uniq H (isArt_w h'.1 (c.op hL))]
lemma Op.art (H : Hyp) (h : Op χ) : ∃ ω, IsArtinMapAlmostEverywhere k χ ω ∧ ω.range = χ.range := by
  obtain ⟨L, hL, c⟩ := h.cut
  obtain ⟨ω', h'⟩ := H.rc k L hL A χ c
  exact ⟨ω', isArt_w h'.1 h, h'.2.2⟩
lemma IsArtinMapAlmostEverywhere.rel (H : Hyp) {χ' : Gal k →* B} {ω' : IdeleGroup₄ k →* B} (h : IsArtinMapAlmostEverywhere k χ ω) (h' : IsArtinMapAlmostEverywhere k χ' ω') (o : Op χ)
    (o' : Op χ') (g : Gal k) : ∃ a, ω a = χ g ∧ ω' a = χ' g := by
  obtain ⟨μ, hμ, e⟩ := (o.prod o').art H
  obtain ⟨a, ha⟩ := e.ge ⟨g, rfl⟩
  refine ⟨a, ?_, ?_⟩
  · rw [h.uniq H (hμ.comp (MonoidHom.fst _ _))]; exact congrArg Prod.fst ha
  · rw [h'.uniq H (hμ.comp (MonoidHom.snd _ _))]; exact congrArg Prod.snd ha
lemma exists_artinMap_of_abelian (H : Hyp) (h : AbG k L) : ∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (χ : Gal k →* A)
    (ω : IdeleGroup₄ k →* A), Function.Surjective χ ∧ Function.Surjective ω ∧ Cut χ L ∧ IsArt k χ ω ∧ ω.ker = IdeleNormGroup k L := by
  obtain ⟨A, _, _, χ, h1, c⟩ := ex_char h
  obtain ⟨ω, h2, h3, h4⟩ := H.rc k L h A χ c
  exact ⟨A, _, ‹_›, χ, ω, h1, MonoidHom.range_eq_top.1 (h4.trans (MonoidHom.range_eq_top.2 h1)), c, h2, h3⟩
lemma gal_le (H : Hyp) (h : AbG k L) (h' : AbG k F) (e : IdeleNormGroup k L ≤ IdeleNormGroup k F) : Gal L ≤ Gal F := fun g hg => by
  obtain ⟨A, _, _, χ, ω, -, -, c, a, n⟩ := exists_artinMap_of_abelian H h
  obtain ⟨A', _, _, χ', ω', -, -, c', a', n'⟩ := exists_artinMap_of_abelian H h'
  obtain ⟨b, b1, b2⟩ := (isArt_w a (c.op h)).rel H (isArt_w a' (c'.op h')) (c.op h) (c'.op h') ⟨g, Gal_anti h.1 hg⟩
  rw [(c _).2 hg, ← MonoidHom.mem_ker, n] at b1
  exact (c' _).1 (b2.symm.trans (n'.ge (e b1)))
lemma ideleNormGroup_index_eq_relIndex (H : Hyp) (h : AbG k L) : (IdeleNormGroup k L).index = (Gal L).relIndex (Gal k) := by
  obtain ⟨A, _, _, χ, ω, s, s', c, -, n⟩ := exists_artinMap_of_abelian H h
  rw [← n, Subgroup.index_ker, Subgroup.relIndex,
    show (Gal L).subgroupOf (Gal k) = χ.ker from Subgroup.ext fun g => (c g).symm, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 s, MonoidHom.range_eq_top.2 s']

section norm
variable [NumberField F] {h : k ≤ F} {n : IdeleGroup₄ F →* IdeleGroup₄ k}
lemma C0_le (H : Hyp) (hω : IsOpenKernelHeckeCharacter₃ ω) : C0 k ≤ ω.ker := (H.os k _ hω.1).1
lemma IsOpenKernelHeckeCharacter₄.norm (H : Hyp) (hn : T.IsIdeleNorm h n) (hω : IsOpenKernelHeckeCharacter₃ ω) : IsOpenKernelHeckeCharacter₃ (ω.comp n) := ⟨hω.1.preimage hn.1, fun u => by
  let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := C0_le H hω (hn.2.1 u (Units.map (Algebra.norm k) u) rfl)
  simpa [hω.2] using this⟩
lemma ideleNorm_localIdele_of_eq_localNorm (hn : T.IsIdeleNorm h n) {v : Pl k} {w : Pl F} {P : Ideal Zb} (hP : P.IsMaximal) (hv : P.under (𝓞 k) = v.asIdeal)
    (hw : P.under (𝓞 F) = w.asIdeal) {b : (FinitePlaceCompletion w)ˣ} {a : (FinitePlaceCompletion v)ˣ}
    (e : (a : FinitePlaceCompletion v) = Pt.nm ⟨k, inferInstance, v, P, hP, hv⟩ ⟨F, inferInstance, w, P, hP, hw⟩ b.val) :
    n (atI w b) = atI v a :=
  hn.2.2.1 v w ((mem_plOver h v).2 (by rw [← hw, ← hv]; rfl)) b a e
lemma exists_ideleNorm_localIdele_eq (hn : T.IsIdeleNorm h n) {v : Pl k} {w : Pl F} {P : Ideal Zb} (hP : P.IsMaximal) (hv : P.under (𝓞 k) = v.asIdeal)
    (hw : P.under (𝓞 F) = w.asIdeal) (b : (FinitePlaceCompletion w)ˣ) : ∃ a, n (atI w b) = atI v a ∧
      ∀ g, IsDeg F P g (od b) → IsDeg k P g (od a) := by
  have l : Pt.IsLocalExtension ⟨k, inferInstance, v, P, hP, hv⟩ ⟨F, inferInstance, w, P, hP, hw⟩ := ⟨h, rfl⟩
  obtain ⟨N, hN⟩ := exists_localNorm_hom l
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ h P
  exact ⟨N b, ideleNorm_localIdele_of_eq_localNorm hn hP hv hw (hN b), fun g hg => L.ord_localNorm l f0 hf (hN b) ▸ isDeg_sub h hf hg⟩
lemma IsArtinMapAlmostEverywhere.norm (H : Hyp) (hn : T.IsIdeleNorm h n) (hω : IsArtinMapAlmostEverywhere k χ ω) : IsArtinMapAlmostEverywhere F (res h χ) (ω.comp n) :=
  ⟨IsOpenKernelHeckeCharacter₄.norm H hn hω.1, hω.2.imp fun m hm => ⟨hm.1, fun w P hP hw c g b e => by
    obtain ⟨a, e1, e2⟩ := exists_ideleNorm_localIdele_eq hn (v := placeUnderMaximalIdeal₃ k P) hP rfl hw b
    rw [MonoidHom.comp_apply, e1]
    exact hm.2 _ P hP rfl c _ a (e2 _ e)⟩⟩
lemma ideleNorm_mem_ideleNormGroup (hn : T.IsIdeleNorm h n) (hF : GalOver k F) (b) : n b ∈ IdeleNormGroup k F :=
  Subgroup.mem_sup_left (Subgroup.subset_closure ((hn.2.2.2.2.2 hF _).2 (Subgroup.mem_sup_left ⟨b, rfl⟩)))
lemma ideleNormGroup_le_ker (H : Hyp) (hn : T.IsIdeleNorm h n) (hF : GalOver k F) (hω : IsOpenKernelHeckeCharacter₃ ω) (e : ω.comp n = 1) : IdeleNormGroup k F ≤ ω.ker :=
  sup_le ((Subgroup.closure_le _).2 fun a ha => sup_le (by rintro _ ⟨b, rfl⟩; exact DFunLike.congr_fun e b)
    (C0_le H hω) ((hn.2.2.2.2.2 hF _).1 ha)) (by rintro _ ⟨u, rfl⟩; exact hω.2 u)
end norm

end ClassFieldsTheory.K
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
noncomputable section
namespace ClassFieldsTheory.K

variable {k : Fld} {n : ℕ}
def Fix (n : ℕ) (Δ : Subgroup kˣ) (g : G) : Prop := ∀ d ∈ Δ, ∀ y : Qb, y ^ n = ((d : k) : Qb) → g y = y
lemma fix_mu (hμ : ContainsRootsOfUnity₂ k n) {g : G} (hg : g ∈ Gal k) {z : Qb} (h : z ^ n = 1) : g z = z := mem_Gal.1 hg z (hμ z h)
lemma root_ne (hn : 0 < n) {d : kˣ} {y : Qb} (h : y ^ n = ((d : k) : Qb)) : y ≠ 0 := by
  rintro rfl; rw [zero_pow hn.ne'] at h; exact d.ne_zero (by exact_mod_cast h.symm)
lemma root_eq (hn : 0 < n) (hμ : ContainsRootsOfUnity₂ k n) {g : G} (hg : g ∈ Gal k) {y y' : Qb} (h0 : y ≠ 0) (h : y' ^ n = y ^ n) :
    g y' / y' = g y / y := by
  have h1 : y' ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at h; exact pow_ne_zero _ h0 h.symm
  have := fix_mu hμ hg (z := y' / y) (by rw [div_pow, h, div_self (pow_ne_zero _ h0)])
  rw [map_div₀, div_eq_div_iff (by simpa) h0] at this
  rw [div_eq_div_iff h1 h0, this, mul_comm]
lemma root_mu (hn : 0 < n) {g : G} (hg : g ∈ Gal k) {d : kˣ} {y : Qb} (h : y ^ n = ((d : k) : Qb)) :
    (g y / y) ^ n = 1 := by
  rw [div_pow, ← map_pow, h, mem_Gal.1 hg _ (d : k).2, ← h, div_self (pow_ne_zero _ (root_ne hn h))]
lemma ex_pair (hn : 0 < n) (hμ : ContainsRootsOfUnity₂ k n) : ∃ χ : Gal k →* kˣ →* Qbˣ,
    ∀ g d y, y ^ n = (((d : kˣ) : k) : Qb) → (χ g d : Qb) = (g : G) y / y := by
  choose r hr using fun d : kˣ => IsAlgClosed.exists_pow_nat_eq ((d : k) : Qb) hn
  have r0 := fun d => root_ne hn (hr d)
  let c : Gal k → kˣ → Qbˣ := fun g d => Units.mk0 ((g : G) (r d) / r d) (by simp [r0])
  have hc : ∀ g d y, y ^ n = (((d : kˣ) : k) : Qb) → (c g d : Qb) = (g : G) y / y := fun g d y e =>
    root_eq hn hμ g.2 (root_ne hn e) ((hr d).trans e.symm)
  refine ⟨MonoidHom.mk' (fun g => MonoidHom.mk' (c g) fun a b => Units.ext ?_) fun g h => ?_, hc⟩
  · rw [hc g _ (r a * r b) (by simp [mul_pow, hr]), map_mul, mul_div_mul_comm]; rfl
  · ext d
    have := fix_mu hμ g.2 (root_mu hn h.2 (hr d))
    rw [map_div₀, div_eq_iff (by simp [r0])] at this
    change (g : G) ((h : G) (r d)) / r d = (g : G) (r d) / r d * ((h : G) (r d) / r d)
    rw [this]; ring


lemma pair_idx {Γ D : Type} [Group Γ] [CommGroup D] (χ : Γ →* D →* Qbˣ) (h : χ.ker.index ≠ 0) :
    χ.flip.ker.index ≤ χ.ker.index := by
  rw [Subgroup.index_ker] at h
  have : Finite χ.range := Nat.finite_of_card_ne_zero h
  have : NeZero (Monoid.exponent χ.range) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have e := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity χ.range Qb
  have : Finite (χ.range →* Qbˣ) := Nat.finite_of_card_ne_zero (e ▸ h)
  have e' : χ.flip.ker = χ.range.subtype.flip.ker := Subgroup.ext fun d =>
    ⟨fun h => MonoidHom.ext (by rintro ⟨_, g, rfl⟩; exact DFunLike.congr_fun h g),
      fun h => MonoidHom.ext fun g => DFunLike.congr_fun h ⟨_, g, rfl⟩⟩
  rw [e', Subgroup.index_ker, Subgroup.index_ker χ, ← e]
  exact Subgroup.card_le_card_group _

lemma exists_kummer_field₂ [NumberField k] (hn : 0 < n) (hμ : ContainsRootsOfUnity₂ k n) {Δ P : Subgroup kˣ} (h0 : P.relIndex Δ ≠ 0)
    (hP : ∀ d ∈ Δ, d ∈ P ↔ ∃ z, z ^ n = d) : ∃ K, AbG k K ∧ (∀ g ∈ Gal k, g ∈ Gal K ↔ Fix n Δ g) ∧
      (∀ g ∈ Gal k, g ^ n ∈ Gal K) ∧ P.relIndex Δ ≤ (Gal K).relIndex (Gal k) := by
  obtain ⟨κ, hκ⟩ := ex_pair hn hμ
  choose r hr using fun d : kˣ => IsAlgClosed.exists_pow_nat_eq ((d : k) : Qb) hn
  have r0 := fun d => root_ne hn (hr d)
  let χ : Gal k →* Δ →* Qbˣ := (MonoidHom.compHom' Δ.subtype).comp κ
  have hχ : ∀ g (d : Δ), χ g d = κ g d := fun _ _ => rfl
  have h1 : ∀ g d y, y ^ n = (((d : kˣ) : k) : Qb) → (κ g d = 1 ↔ (g : G) y = y) := fun g d y e => by
    rw [← Units.val_eq_one, hκ g d y e, div_eq_one_iff_eq (root_ne hn e)]
  have hk : χ.flip.ker = P.subgroupOf Δ := Subgroup.ext fun d => by
    rw [Subgroup.mem_subgroupOf, hP d d.2]
    refine ⟨fun h => ?_, fun ⟨z, e⟩ => MonoidHom.ext fun g =>
      (h1 g d (z : k) (by simp [← e])).2 (mem_Gal.1 g.2 _ (z : k).2)⟩
    have : r d ∈ k := mem_of_fixed fun g hg => (h1 ⟨g, hg⟩ d _ (hr d)).1 (DFunLike.congr_fun h ⟨g, hg⟩)
    exact ⟨Units.mk0 ⟨_, this⟩ (fun e => r0 d (congrArg Subtype.val e)), Units.ext (Subtype.ext (by simpa using hr d))⟩
  have : Finite (Δ ⧸ P.subgroupOf Δ) := Nat.finite_of_card_ne_zero h0
  have op : Op χ := by
    let s : Set Qb := Set.range fun q : Δ ⧸ P.subgroupOf Δ => r q.out
    have : Finite s := Set.finite_range _
    refine ⟨IntermediateField.adjoin ℚ s, IntermediateField.finiteDimensional_adjoin fun _ _ =>
      Algebra.IsIntegral.isIntegral _, fun g hg => MonoidHom.ext fun d => ?_⟩
    obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul (P.subgroupOf Δ) d
    have e := (h1 g _ _ (hr _)).2 (mem_Gal.1 hg _ (IntermediateField.subset_adjoin ℚ s ⟨d, rfl⟩))
    rw [← hχ, hp, map_mul, show χ g p = 1 from DFunLike.congr_fun (hk.ge p.2) g, mul_one] at e
    exact e
  obtain ⟨K, hK, c⟩ := op.cut
  have e : χ.ker = (Gal K).subgroupOf (Gal k) := Subgroup.ext c
  refine ⟨K, hK, fun g hg => (c ⟨g, hg⟩).symm.trans ⟨fun h d hd y e => (h1 ⟨g, hg⟩ d y e).1
    (DFunLike.congr_fun h ⟨d, hd⟩), fun h => MonoidHom.ext fun d => (h1 _ _ _ (hr d)).2 (h d d.2 _ (hr d))⟩,
    fun g hg => (c (⟨g, hg⟩ ^ n)).1 (MonoidHom.ext fun d => Units.ext ?_), ?_⟩
  · rw [map_pow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, hχ, hκ _ _ _ (hr d)]
    exact root_mu hn hg (hr d)
  · have := hK.2.1
    have := finiteIndex_gal_of_finiteDimensional K
    rw [Subgroup.relIndex, Subgroup.relIndex, ← hk, ← e]
    exact pair_idx χ (e ▸ Subgroup.FiniteIndex.index_ne_zero)

lemma fix_unr [NumberField k] (hn : 0 < n) {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (hv : (n : 𝓞 k) ∉ v.asIdeal) {d : kˣ} (hd : v.valuation k (d : k) = 1)
    {y : Qb} (hy : y ^ n = ((d : k) : Qb)) {g : G} (hg : g ∈ Gal k) (hI : g ∈ Ine P) : g y = y := by
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) _ hd.le
  have hb : (b : 𝓞 k) ∉ v.asIdeal := b.2
  obtain ⟨b, hb'⟩ := b
  have ha : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := k)] at hb ⊢
    have h2 := congrArg (v.valuation k) hab
    rw [map_mul, hd] at h2
    exact h2.symm.trans ((one_mul _).trans hb)
  replace hb : b ∉ v.asIdeal := hb
  rw [← ho] at ha hb hv
  set A := algebraMap (𝓞 k) Zb a
  set B := algebraMap (𝓞 k) Zb b
  have hq : ((d : k) : Qb) * (B : Qb) = A := congrArg (fun x : k => (x : Qb)) hab
  have hY : ((B : Qb) * y) ^ n = ((B ^ (n - 1) * A : Zb) : Qb) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change _ = (B : Qb) ^ (s.succ - 1) * (A : Qb)
    rw [← hq, mul_pow, hy]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  have hint : IsIntegral ℤ ((B : Qb) * y) := IsIntegral.of_pow hn (hY ▸ (B ^ (n - 1) * A).2)
  let Y : Zb := ⟨_, hint⟩
  have hY' : Y ^ n = B ^ (n - 1) * A := NumberField.RingOfIntegers.ext hY
  have hgB : g • B = B := smul_alg hg _
  have hgA : g • A = A := smul_alg hg _
  have key : g • Y = Y := kummer_eq (P := P) (mt (nat_mem_under k P n).2 hv) (fun h => by
      rcases hP.isPrime.mem_or_mem (hY' ▸ P.pow_mem_of_mem h n hn) with h | h
      exacts [hb (hP.isPrime.mem_of_pow_mem _ h), ha h])
    (by rw [← smul_pow', hY', smul_mul', smul_pow', hgB, hgA]) (hI Y)
  have e : g ((B : Qb) * y) = B * y := congrArg (fun x : Zb => (x : Qb)) key
  rw [map_mul, show g (B : Qb) = B from congrArg (fun x : Zb => (x : Qb)) hgB] at e
  exact mul_left_cancel₀ (fun h => hb (by
    rw [Ideal.mem_comap, show algebraMap (𝓞 k) Zb b = 0 from NumberField.RingOfIntegers.ext h]; exact zero_mem _)) e

lemma ex_prim (hn : 0 < n) (hμ : ContainsRootsOfUnity₂ k n) : ∃ ζ : k, IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  exact ⟨⟨ζ, hμ ζ hζ.pow_eq_one⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap k Qb) hζ Subtype.val_injective⟩
lemma root_k (hn : 0 < n) (hμ : ContainsRootsOfUnity₂ k n) {E : Type} [Field E] (f : k →+* E) {a b : E} (h : a ^ n = b ^ n)
    (h0 : b ≠ 0) : ∃ z, a = f z * b := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hn hμ
  obtain ⟨i, -, e⟩ := (hζ.map_of_injective f.injective).eq_pow_of_pow_eq_one (ξ := a / b)
    (by rw [div_pow, h, div_self (pow_ne_zero _ h0)])
  exact ⟨ζ ^ i, by rw [map_pow, e, div_mul_cancel₀ _ h0]⟩

lemma fix_real [NumberField k] (hn : 0 < n) (hμ : ContainsRootsOfUnity₂ k n) {v : {w : InfinitePlace k // w.IsReal}} {c : G}
    (hc : IsConjAt k v.1 c) {d : kˣ} {z : ℝˣ} (hd : z ^ n = (principalIdele₄ k d).1.1 v) {y : Qb}
    (hy : y ^ n = ((d : k) : Qb)) : c y = y := by
  obtain ⟨φ, h1, h2⟩ := hc
  obtain ⟨v, hv⟩ := v
  obtain rfl : _ = v := h1
  have hr := InfinitePlace.isReal_mk_iff.1 hv
  have e : ∀ a : k, φ a = (InfinitePlace.embedding_of_isReal hv a : ℝ) := fun a => by
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hr]; rfl
  obtain ⟨u, hu⟩ := root_k hn hμ (φ.comp (algebraMap k Qb)) (a := φ y) (b := (z : ℝ))
    (by rw [← map_pow, hy, e, ← Complex.ofReal_pow, ← Units.val_pow_eq_pow_val, hd]; rfl) (by simp)
  refine φ.injective ((h2 y).trans ?_)
  rw [hu, show (φ.comp (algebraMap k Qb)) u = _ from e u, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

lemma fix_loc (H : T.LocGal) {x : Pt} (hn : 0 < n) (hμ : ContainsRootsOfUnity₂ x.k n) {K : Fld} (hK : AbG x.k K) {d : x.kˣ} {z : x.Kˣ}
    (hd : z ^ n = evI x.v (principalIdele₄ x.k d)) {y : Qb} (hy : y ^ n = ((d : x.k) : Qb)) (hyK : y ∈ K) {g : G}
    (hg : g ∈ x.D) : g y = y := by
  let X := ptP K hK.2.1 x.P x.max
  have l : x.IsLocalExtension X := ⟨hK.1, rfl⟩
  obtain ⟨f, hf, -⟩ := ext x X l
  let _ := f.toAlgebra
  obtain ⟨-, r, -, -, -, h⟩ := H x X l (fun a ha b hb => ⟨mul_mem (mul_mem ha.1 hb.1) ((Dec _).inv_mem ha.1),
    (galois_of_abelian hK).2 a ha.2 b hb.2⟩) f hf
  have hgy : g y ∈ K := mem_of_fixed fun s hs => by
    have := mem_Gal.1 ((galois_of_abelian hK).2 _ ((Gal _).inv_mem hg.2) s hs) y hyK
    rw [inv_inv] at this
    simpa using congrArg g this
  obtain ⟨u, hu⟩ := root_k hn hμ (f.comp (algebraMap x.k x.K)) (a := algebraMap X.k X.K ⟨y, hyK⟩) (b := f z)
    (by rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hd]
        exact (hf.2 d _ (by simp [hy])).symm) (by simp)
  have e := h ⟨g, hg⟩ ⟨y, hyK⟩ ⟨_, hgy⟩ rfl
  rw [hu, RingHom.comp_apply, ← map_mul, show r _ (f _) = f _ from AlgEquiv.commutes _ _, map_mul] at e
  exact congrArg Subtype.val ((algebraMap X.k X.K).injective (e.symm.trans hu.symm))

end ClassFieldsTheory.K
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
noncomputable section
namespace ClassFieldsTheory.K

lemma idx_key {M D : Type} [CommGroup M] [CommGroup D] (f : D →* M) (U C : Subgroup M) (h : f.range ⊔ U = ⊤) :
    (f.range ⊔ C ⊓ U).index * ((C ⊓ U).comap f).relIndex (U.comap f) = C.relIndex U := by
  have e : (f.range ⊔ C ⊓ U) ⊓ U = f.range ⊓ U ⊔ C ⊓ U := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, sup_comm]
  have e' : f.range ⊔ C ⊓ U ⊔ U = ⊤ := by rw [sup_assoc, sup_eq_right.2 (inf_le_right : C ⊓ U ≤ U), h]
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq, ← Subgroup.relIndex_top_right, ← e',
    Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right (f.range ⊔ C ⊓ U), e,
    ← Subgroup.relIndex_sup_right (f.range ⊓ U), mul_comm,
    Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right (sup_le inf_le_right inf_le_right), Subgroup.inf_relIndex_right]
abbrev PowerSubgroup₂ (n : ℕ) (M : Type) [CommGroup M] : Subgroup M := (powMonoidHom n : M →* M).range
lemma idx_comap {M D : Type} [Group M] [Group D] (f : D →* M) {H : Subgroup M} (h : H.index ≠ 0) :
    (H.comap f).index ≠ 0 ∧ (H.comap f).index ≤ H.index := by
  rw [Subgroup.index_comap, ← Subgroup.relIndex_top_right] at *
  exact ⟨fun e => h (Subgroup.relIndex_eq_zero_of_le_right le_top e), Subgroup.relIndex_le_of_le_right le_top h⟩
lemma idx_real {n : ℕ} (hn : 0 < n) : (PowerSubgroup₂ n ℝˣ).index ≠ 0 ∧ (PowerSubgroup₂ n ℝˣ).index ≤ n := by
  have p : ∀ b : ℝˣ, 0 < (b : ℝ) → b ∈ PowerSubgroup₂ n ℝˣ := fun b hb =>
    ⟨Units.mk0 ((b : ℝ) ^ (n : ℝ)⁻¹) (by positivity), Units.ext (by simpa using Real.rpow_inv_natCast_pow hb.le hn.ne')⟩
  have h : (PowerSubgroup₂ n ℝˣ).index ∣ 2 := Subgroup.index_dvd_two_iff.2 ⟨-1, fun b =>
    (lt_or_gt_of_ne b.ne_zero).imp (fun h => p _ (by simpa)) (p b)⟩
  refine ⟨fun e => by simp [e] at h, ?_⟩
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · exact (Subgroup.index_eq_one.2 (MonoidHom.range_eq_top.2 fun b => ⟨b, by simp⟩)).le
  · exact (Nat.le_of_dvd two_pos h).trans h2
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def nu (hn : 0 < n) (v : Pl k) : (FinitePlaceCompletion v)ˣ := evI v (principalIdele₄ k (Units.mk0 n (by simpa using hn.ne')))
lemma nu_val (hn : 0 < n) (v : Pl k) : (nu hn v : FinitePlaceCompletion v) = n := map_natCast (algebraMap k (FinitePlaceCompletion v)) n
lemma idx_fin (H : ClassFieldsTheory.T.LocPow) (hn : 0 < n) (v : Pl k) : (PowerSubgroup₂ n (FinitePlaceCompletion v)ˣ).index ≠ 0 ∧
    (PowerSubgroup₂ n (FinitePlaceCompletion v)ˣ).index ≤ n ^ 2 * Ideal.absNorm v.asIdeal ^ (od (nu hn v)).toNat := by
  have : NeZero n := ⟨hn.ne'⟩
  let e : {z : FinitePlaceCompletion v // z ^ n = 1} ≃ rootsOfUnity n (FinitePlaceCompletion v) :=
    (Equiv.subtypeEquivRight fun z => (Polynomial.mem_nthRoots hn).symm).trans (rootsOfUnityEquivNthRoots _ _).symm
  rw [H k v n _ (nu_val hn v), Nat.card_congr e]
  exact ⟨mul_ne_zero (mul_ne_zero hn.ne' Nat.card_pos.ne') (pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)),
    Nat.mul_le_mul_right _ (sq n ▸ Nat.mul_le_mul_left _ (card_rootsOfUnity _ _))⟩
lemma prod_norm (hn : 0 < n) (S : Finset (Pl k)) :
    ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ (od (nu hn v)).toNat ≤ n ^ Module.finrank ℚ k := by
  rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
  refine Nat.le_of_dvd (by rw [Ideal.absNorm_span_natCast]; positivity) ?_
  simp only [← map_pow, ← map_prod]
  refine Ideal.absNorm_dvd_absNorm_of_le ?_
  rw [← HeightOneSpectrum.inf_pow_eq_prod S _ (fun v => v) fun _ _ _ _ h => h]
  refine Finset.le_inf fun v _ => (Ideal.span_singleton_le_iff_mem _).2 ?_
  have e : Valued.v (nu hn v : FinitePlaceCompletion v) = v.intValuation n := by
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := k), ← val_alg, nu_val]; simp
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, Int.toNat_of_nonneg
    (L.ord_nonneg_iff₂.2 (e ▸ v.intValuation_le_one _)), ← completion_valued_eq_exp_neg_ord₂, e]
def evR (w : {w : InfinitePlace k // w.IsReal}) : IdeleGroup₄ k →* ℝˣ :=
  (Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))
def LocalPowerIdeleSubgroup (n : ℕ) (S : Finset (Pl k)) (T : Set (Pl k)) (R : Set {w : InfinitePlace k // w.IsReal}) : Subgroup (IdeleGroup₄ k) :=
  (⨅ v : S, (if v.1 ∈ T then PowerSubgroup₂ n _ else ⊤).comap (evI v.1)) ⊓ ⨅ w, (if w ∈ R then PowerSubgroup₂ n _ else ⊤).comap (evR w)
variable {S : Finset (Pl k)} {T : Set (Pl k)} {R : Set {w : InfinitePlace k // w.IsReal}}
lemma mem_CC {a : IdeleGroup₄ k} : a ∈ LocalPowerIdeleSubgroup n S T R ↔
    (∀ v ∈ S, v ∈ T → evI v a ∈ PowerSubgroup₂ n _) ∧ ∀ w ∈ R, a.1.1 w ∈ PowerSubgroup₂ n _ := by
  simp only [LocalPowerIdeleSubgroup, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, Subtype.forall]
  refine and_congr (forall₂_congr fun v _ => ?_) (forall₂_congr fun w _ => ?_) <;> split_ifs <;> simp [*, evR]
lemma CC_idx (H : ClassFieldsTheory.T.LocPow) (hn : 0 < n) (T R) : (LocalPowerIdeleSubgroup n S T R).index ≠ 0 ∧ (LocalPowerIdeleSubgroup n S T R).index ≤
    (∏ v ∈ S, if v ∈ T then n ^ 2 * Ideal.absNorm v.asIdeal ^ (od (nu hn v)).toNat else 1) *
      ∏ w, if w ∈ R then n else 1 := by
  have a : ∀ v : S, (if v.1 ∈ T then PowerSubgroup₂ n (FinitePlaceCompletion v.1)ˣ else ⊤).index ≠ 0 := fun v => by
    split_ifs; exacts [(idx_fin H hn _).1, by simp]
  have b : ∀ w, (if w ∈ R then PowerSubgroup₂ n ℝˣ else ⊤).index ≠ 0 := fun v => by
    split_ifs; exacts [(idx_real hn).1, by simp]
  refine ⟨Subgroup.index_inf_ne_zero (Subgroup.index_iInf_ne_zero fun v => (idx_comap _ (a v)).1)
    (Subgroup.index_iInf_ne_zero fun v => (idx_comap _ (b v)).1), Subgroup.index_inf_le.trans (Nat.mul_le_mul
    ((Subgroup.index_iInf_le _).trans ?_) ((Subgroup.index_iInf_le _).trans ?_))⟩
  · rw [← Finset.prod_coe_sort S]
    refine Finset.prod_le_prod' fun v _ => (idx_comap _ (a v)).2.trans ?_
    split_ifs; exacts [(idx_fin H hn _).2, by simp]
  · refine Finset.prod_le_prod' fun v _ => (idx_comap _ (b v)).2.trans ?_
    split_ifs; exacts [(idx_real hn).2, by simp]
lemma CC_mul (H : ClassFieldsTheory.T.LocPow) (hn : 0 < n) : (LocalPowerIdeleSubgroup n S T R).index * (LocalPowerIdeleSubgroup n S Tᶜ Rᶜ).index ≤
    n ^ (S.card + Fintype.card (InfinitePlace k)) * n ^ (S.card + Fintype.card (InfinitePlace k)) := by
  refine (Nat.mul_le_mul (CC_idx H hn T R).2 (CC_idx H hn Tᶜ Rᶜ).2).trans ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl (g := fun v => n ^ 2 * Ideal.absNorm v.asIdeal ^ (od (nu hn v)).toNat)
      fun v _ => by by_cases h : v ∈ T <;> simp [h],
    Finset.prod_congr (s₂ := Finset.univ) rfl (g := fun _ => n) fun v _ => by by_cases h : v ∈ R <;> simp [h],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (prod_norm hn S))).trans_eq ?_
  rw [← InfinitePlace.card_add_two_mul_card_eq_rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    Finset.card_univ, ← Nat.card_eq_fintype_card, show InfinitePlace.nrRealPlaces k = Nat.card _ from Fintype.card_eq_nat_card]
  ring
lemma ex_gen (H : Hyp) (S₀ : Finset (Pl k)) : ∃ S : Finset (Pl k), S₀ ⊆ S ∧ (principalIdele₄ k).range ⊔ IdelesUnitOutside₂ S = ⊤ := by
  let Z := (principalIdele₄ k).range ⊔ IdelesUnitOutside₂ (k := k) ∅
  have := (H.os k Z (Subgroup.isOpen_mono le_sup_right (isOpen_idelesUnitOutside _))).2.2.1 le_sup_left
  have : ∀ a : IdeleGroup₄ k, {v | ¬ Valued.v (evI v a : FinitePlaceCompletion v) = 1}.Finite := fun a =>
    Filter.eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2
  let S := (Set.finite_iUnion fun q : IdeleGroup₄ k ⧸ Z => this q.out).toFinset
  refine ⟨S₀ ∪ S, Finset.subset_union_left, eq_top_iff.2 fun a _ => ?_⟩
  obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul Z a
  rw [← mul_mem_cancel_right ((sup_le_sup_left (fun b hb => mem_idelesUnitOutside₂.2 fun v _ => mem_idelesUnitOutside₂.1 hb v (by simp)) _ :
    Z ≤ _) p.2), ← hp]
  refine Subgroup.mem_sup_right (mem_idelesUnitOutside₂.2 fun v hv => by_contra fun h => hv ?_)
  exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 (Set.mem_iUnion.2 ⟨_, h⟩))

end ClassFieldsTheory.K
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
noncomputable section
namespace ClassFieldsTheory.K

variable {k : Fld} [NumberField k] {n : ℕ} {S : Finset (Pl k)}
lemma mem_O {d : kˣ} : d ∈ (IdelesUnitOutside₂ (S : Set (Pl k))).comap (principalIdele₄ k) ↔ ∀ v ∉ S, v.valuation k (d : k) = 1 :=
  mem_idelesUnitOutside₂.trans (forall₂_congr fun v _ => by rw [← val_alg]; rfl)
lemma realIdele_mem_ideleNormGroup {K : Fld} {w : {w : InfinitePlace k // w.IsReal}} (h : ∀ c, IsConjAt k w.1 c → c ∈ Gal K) (b) :
    atR w b ∈ IdeleNormGroup k K := by
  refine Subgroup.mem_sup_left (Subgroup.subset_closure ⟨fun v P hP ho y l _ => ?_, fun v c hc hn => ?_⟩)
  · obtain ⟨N, hN⟩ := exists_localNorm_hom l
    exact ⟨1, (hN 1).symm ▸ (congrArg Units.val (map_one N)).symm⟩
  · have : v ≠ w := by rintro rfl; exact hn (h c hc)
    simp [atR, Pi.mulSingle_eq_of_ne this]
lemma localIdele_mem_ideleNormGroup_of_split_or_unit (H : Hyp) {K : Fld} (hK : AbG k K) {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (hI : LocalInertiaGroup k P ≤ Gal K) {b : (FinitePlaceCompletion v)ˣ} (h : AutomorphyLiftingStatement.loc k P ≤ Gal K ∨ od b = 0) :
    atI v b ∈ IdeleNormGroup k K := by
  obtain ⟨A, _, _, χ, ω, -, -, c, a, e⟩ := exists_artinMap_of_abelian H hK
  obtain ⟨g, hg⟩ := ex_deg k P (od b)
  rw [← e, MonoidHom.mem_ker, isArt_deg a hP ho (fun g h => (c g).2 (hI ⟨h, g.2⟩)) g b hg, c]
  exact h.elim (fun h => h (weilGroup_le_loc (mem_weilGroup_iff_exists_isDeg.2 ⟨_, hg⟩))) fun h => hI (isDeg_zero.1 (h ▸ hg))
lemma pow_mem_ideleNormGroup (H : Hyp) {K : Fld} (hK : AbG k K) (h : ∀ g ∈ Gal k, g ^ n ∈ Gal K) (a : IdeleGroup₄ k) : a ^ n ∈ IdeleNormGroup k K := by
  obtain ⟨A, _, _, χ, ω, s, -, c, -, e⟩ := exists_artinMap_of_abelian H hK
  obtain ⟨g, hg⟩ := s (ω a)
  rw [← e, MonoidHom.mem_ker, map_pow, ← hg, ← map_pow, c]
  exact h g g.2
lemma B_le (H : Hyp) {K : Fld} (hK : AbG k K) (h : ∀ g ∈ Gal k, g ^ n ∈ Gal K) {T R}
    (h1 : ∀ v ∉ S, ∀ u ∈ CompletionUnits v, atI v u ∈ IdeleNormGroup k K) (h2 : ∀ v ∈ S, v ∉ T → ∀ b, atI v b ∈ IdeleNormGroup k K)
    (h3 : ∀ w ∉ R, atR w (-1) ∈ IdeleNormGroup k K) : (principalIdele₄ k).range ⊔ LocalPowerIdeleSubgroup n S T R ⊓ IdelesUnitOutside₂ S ≤ IdeleNormGroup k K := by
  have ho := H.os k _ (H.ng k K hK.2.1 (galois_of_abelian hK)).1
  refine sup_le le_sup_right fun a ha => ho.2.2.2 a (fun v => ?_) fun w => ?_
  · by_cases hv : v ∈ S
    · by_cases hT : v ∈ T
      · obtain ⟨z, e⟩ := (mem_CC.1 ha.1).1 v hv hT
        rw [← e, powMonoidHom_apply, map_pow]; exact pow_mem_ideleNormGroup H hK h _
      · exact h2 v hv hT _
    · exact h1 v hv _ (mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 ha.2 v hv))
  · by_cases hw : w ∈ R
    · obtain ⟨z, e⟩ := (mem_CC.1 ha.1).2 w hw
      rw [← e, powMonoidHom_apply, map_pow]; exact pow_mem_ideleNormGroup H hK h _
    · have p : ∀ b : ℝˣ, 0 < (b : ℝ) → atR w b ∈ IdeleNormGroup k K := fun b hb => ho.1 ⟨rfl, fun v => by
        by_cases e : v = w
        · subst e; simpa [atR] using hb
        · simp [atR, Pi.mulSingle_eq_of_ne e]⟩
      rcases lt_or_gt_of_ne (a.1.1 w).ne_zero with e | e
      · rw [← mul_mem_cancel_left (h3 w hw), ← map_mul]; exact p _ (by simpa using e)
      · exact p _ e
def Spl (S : Finset (Pl k)) (T : Set (Pl k)) (R : Set {w : InfinitePlace k // w.IsReal}) (K : Fld) : Prop :=
  (∀ v ∈ S, v ∉ T → ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → AutomorphyLiftingStatement.loc k P ≤ Gal K) ∧
  ∀ w ∉ R, ∀ c, IsConjAt k w.1 c → c ∈ Gal K
lemma half (H : Hyp) (LG : T.LocGal) (hn : 0 < n) (hμ : ContainsRootsOfUnity₂ k n) (hS : ∀ v ∉ S, (n : 𝓞 k) ∉ v.asIdeal)
    (h0 : (((IdelesUnitOutside₂ (S : Set (Pl k))).comap (principalIdele₄ k)).map (powMonoidHom n)).relIndex ((IdelesUnitOutside₂ S).comap (principalIdele₄ k)) ≠ 0) (T R) :
    ∃ K, AbG k K ∧ Spl S T R K ∧ (principalIdele₄ k).range ⊔ LocalPowerIdeleSubgroup n S T R ⊓ IdelesUnitOutside₂ S ≤ IdeleNormGroup k K ∧
    (((IdelesUnitOutside₂ (S : Set (Pl k))).comap (principalIdele₄ k)).map (powMonoidHom n)).relIndex
      ((LocalPowerIdeleSubgroup n S Tᶜ Rᶜ ⊓ IdelesUnitOutside₂ S).comap (principalIdele₄ k)) ≤ (IdeleNormGroup k K).index := by
  obtain ⟨K, hK, h1, h2, h3⟩ := exists_kummer_field₂ hn hμ (Δ := (LocalPowerIdeleSubgroup n S Tᶜ Rᶜ ⊓ IdelesUnitOutside₂ S).comap (principalIdele₄ k))
    (fun e => h0 (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.comap_mono inf_le_right) e)) fun d hd =>
    ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, mem_O.2 fun v hv => by
      have := mem_O.1 hd.2 v hv
      rw [← e, Units.val_pow_eq_pow_val, map_pow] at this
      exact (pow_eq_one_iff_left hn.ne').1 this, e⟩⟩
  have sp : Spl S T R K := ⟨fun v hv hT P hP ho g hg => (h1 g hg.2).2 fun d hd y hy => by
      obtain ⟨z, e⟩ := (mem_CC.1 hd.1).1 v hv hT
      exact fix_loc LG (x := ⟨k, inferInstance, v, P, hP, ho⟩) hn hμ hK e hy
        (mem_of_fixed fun s hs => (h1 s (Gal_anti hK.1 hs)).1 hs d hd y hy) hg,
    fun w hw c hc => (h1 c (B.conj_mem w.2 hc)).2 fun d hd y hy => by
      obtain ⟨z, e⟩ := (mem_CC.1 hd.1).2 w hw
      exact fix_real hn hμ hc e hy⟩
  refine ⟨K, hK, sp, B_le H hK h2 (fun v hv u hu => ?_) (fun v hv hT b => ?_) fun w hw => realIdele_mem_ideleNormGroup (sp.2 w hw) _,
    ideleNormGroup_index_eq_relIndex H hK ▸ h3⟩
  · obtain ⟨P, hP, ho⟩ := exists_over k v
    exact localIdele_mem_ideleNormGroup_of_split_or_unit H hK hP ho (fun g hg => (h1 g hg.2).2 fun d hd y hy =>
      fix_unr hn hP ho (hS v hv) (mem_O.1 hd.2 v hv) hy hg.2 hg.1) (.inr hu)
  · obtain ⟨P, hP, ho⟩ := exists_over k v
    exact localIdele_mem_ideleNormGroup_of_split_or_unit H hK hP ho (localInertiaGroup_le_loc.trans (sp.1 v hv hT P hP ho)) (.inl (sp.1 v hv hT P hP ho))
lemma arith {N m m' b b' c c' d d' e e' : ℕ} (h1 : c * b * e = m) (h2 : c' * b' * e' = m') (h3 : d * e = N)
    (h4 : d' * e' = N) (h5 : d' ≤ b) (h6 : d ≤ b') (h7 : m * m' ≤ N * N) (m0 : m ≠ 0) (m0' : m' ≠ 0) : c = 1 := by
  subst h1 h2
  simp only [ne_eq, mul_eq_zero, not_or] at m0 m0'
  have h8 : c * c' * (b * b' * (e * e')) ≤ 1 * (b * b' * (e * e')) := calc
    _ = c * b * e * (c' * b' * e') := by ring
    _ ≤ d * e * (d' * e') := by rw [h3, h4]; exact h7
    _ = d' * d * (e * e') := by ring
    _ ≤ _ := by rw [one_mul]; gcongr
  have := Nat.le_of_mul_le_mul_right h8 (by simp [Nat.pos_iff_ne_zero, m0, m0'])
  have := Nat.mul_le_mul_left c (Nat.pos_of_ne_zero m0'.1.1)
  have := m0.1.1
  omega
lemma key (H : Hyp) (LG : T.LocGal) (LP : T.LocPow) (SU : T.SUnitPowerIndex₂) (hn : 0 < n) (hμ : ContainsRootsOfUnity₂ k n) (S₀ : Finset (Pl k)) :
    ∃ S, S₀ ⊆ S ∧ ∀ T R, ∃ K, AbG k K ∧ Spl S T R K ∧ IdeleNormGroup k K ≤ (principalIdele₄ k).range ⊔ LocalPowerIdeleSubgroup n S T R ⊓ IdelesUnitOutside₂ S := by
  obtain ⟨S₁, h1⟩ := ex_S (K := k) hn.ne'
  obtain ⟨S, h2, h3⟩ := ex_gen H (S₀ ∪ S₁)
  refine ⟨S, Finset.subset_union_left.trans h2, fun T R => ?_⟩
  have hS : ∀ v ∉ S, (n : 𝓞 k) ∉ v.asIdeal := fun v hv e => hv (h2 (Finset.mem_union_right _ ((h1 v).2 e)))
  have su := SU k S n _ hn hμ fun u => mem_O
  have h0 := su.trans_ne (pow_pos hn _).ne'
  obtain ⟨K, hK, sp, le, ix⟩ := half H LG hn hμ hS h0 T R
  obtain ⟨K', hK', -, le', ix'⟩ := half H LG hn hμ hS h0 Tᶜ Rᶜ
  rw [compl_compl, compl_compl] at ix'
  have e : ∀ T R, (((IdelesUnitOutside₂ (S : Set (Pl k))).comap (principalIdele₄ k)).map (powMonoidHom n)) ≤
      (LocalPowerIdeleSubgroup n S T R ⊓ IdelesUnitOutside₂ S).comap (principalIdele₄ k) := fun T R => by
    rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_comap, powMonoidHom_apply, map_pow]
    exact ⟨mem_CC.2 ⟨fun v _ _ => ⟨_, (map_pow _ _ _).symm⟩, fun w _ => ⟨_, rfl⟩⟩, (IdelesUnitOutside₂ _).pow_mem hz n⟩
  have i : ∀ T R, (LocalPowerIdeleSubgroup n S T R).relIndex (IdelesUnitOutside₂ S) ≠ 0 ∧ (LocalPowerIdeleSubgroup n S T R).relIndex (IdelesUnitOutside₂ S) ≤ (LocalPowerIdeleSubgroup n S T R).index :=
    fun T R => idx_comap _ (CC_idx LP hn T R).1
  refine ⟨K, hK, sp, Subgroup.relIndex_eq_one.1 (arith
    ((congrArg (· * _) (Subgroup.relIndex_mul_index le)).trans (idx_key _ _ _ h3))
    ((congrArg (· * _) (Subgroup.relIndex_mul_index le')).trans (idx_key _ _ _ h3))
    ((Subgroup.relIndex_mul_relIndex _ _ _ (e T R) (Subgroup.comap_mono inf_le_right)).trans su)
    ((Subgroup.relIndex_mul_relIndex _ _ _ (e _ _) (Subgroup.comap_mono inf_le_right)).trans su) ix ix'
    ((Nat.mul_le_mul (i _ _).2 (i _ _).2).trans (CC_mul LP hn)) (i _ _).1 (i _ _).1)⟩

theorem kummerExistence_of_local_and_sUnit (H : Hyp) (LG : T.LocGal) (LP : T.LocPow) (SU : T.SUnitPowerIndex₂) : T.KummerExistence := fun k _ n hn hμ U ho hp hU => by
  obtain ⟨h1, ⟨S₀, h2⟩, -, h4⟩ := H.os k U ho
  obtain ⟨S, hS, h⟩ := key H LG LP SU hn hμ S₀
  obtain ⟨K, hK, -, le⟩ := h Set.univ Set.univ
  refine ⟨K, hK, le.trans (sup_le hp fun a ha => h4 a (fun v => ?_) fun w => ?_)⟩
  · by_cases hv : v ∈ S
    · obtain ⟨z, e⟩ := (mem_CC.1 ha.1).1 v hv trivial
      rw [← e, powMonoidHom_apply, map_pow]; exact hU _
    · refine h2 _ (isLocalIdeleAtFinitePlace_localIdele _ _).1 (fun w => ?_) fun w hw => (isLocalIdeleAtFinitePlace_localIdele _ _).ne fun e => hv (hS (e ▸ hw))
      by_cases e : w = v
      · subst e; rw [(isLocalIdeleAtFinitePlace_localIdele _ _).self]; exact mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 ha.2 w hv)
      · rw [(isLocalIdeleAtFinitePlace_localIdele _ _).ne e]; exact one_mem _
  · obtain ⟨z, e⟩ := (mem_CC.1 ha.1).2 w trivial
    rw [← e, powMonoidHom_apply, map_pow]; exact hU _
theorem second_kummer_statement (H : Hyp) (LG : T.LocGal) (LP : T.LocPow) (SU : T.SUnitPowerIndex₂) : T.KummerCompleteSplitting := fun k L _ n hn hμ hL he => by
  have := hL.2.1
  obtain ⟨m, m0, hm⟩ := ram_finite L
  obtain ⟨S₀, h0⟩ := ex_S (K := k) m0
  have unr : ∀ S : Finset (Pl k), S₀ ⊆ S → ∀ v ∉ S, ∀ u ∈ CompletionUnits v, atI v u ∈ IdeleNormGroup k L := fun S hS v hv u hu => by
    obtain ⟨P, hP, ho⟩ := exists_over k v
    exact localIdele_mem_ideleNormGroup_of_split_or_unit H hL hP ho (inf_le_left.trans (hm P fun e => hv (hS ((h0 v).2 (ho ▸ (nat_mem_under k P m).2 e)))))
      (.inr hu)
  refine ⟨fun v P hP ho hv => ?_, fun w c hc hw => ?_⟩
  · obtain ⟨S, hS, h⟩ := key H LG LP SU hn hμ (insert v S₀)
    obtain ⟨K, hK, sp, le⟩ := h {v}ᶜ Set.univ
    exact (sp.1 v (hS (Finset.mem_insert_self _ _)) (by simp) P hP ho).trans (gal_le H hK hL (le.trans
      (B_le H hL he (unr S ((Finset.subset_insert _ _).trans hS))
        (fun v' _ e => by obtain rfl : v' = v := by simpa using e
                          exact hv) (by simp))))
  · obtain ⟨S, hS, h⟩ := key H LG LP SU hn hμ S₀
    obtain ⟨K, hK, sp, le⟩ := h Set.univ {w}ᶜ
    exact gal_le H hK hL (le.trans (B_le H hL he (unr S hS) (by simp) (by simpa))) (sp.2 w (by simp) c hc)

end ClassFieldsTheory.K
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
noncomputable section
namespace ClassFieldsTheory.K

variable {k L F : Fld} [NumberField k] {A : Type} [CommGroup A] {χ : Gal k →* A} {ω : IdeleGroup₄ k →* A}
lemma ex_cyc {n : ℕ} (hn : 0 < n) : ∃ θ : G →* (ZMod n)ˣ, ∀ g, θ g = 1 ↔ g ∈ Gal (AutomorphyLiftingStatement.cyc n) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  refine ⟨hζ.autToPow ℚ, fun g => ?_⟩
  have e := hζ.autToPow_spec ℚ g
  have e1 : ζ ^ ((1 : (ZMod n)ˣ) : ZMod n).val = ζ := by simpa using hζ.autToPow_spec ℚ 1
  rw [mem_Gal_cyc]
  refine ⟨fun h z hz => ?_, fun h => ?_⟩
  · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← e, h, e1]
  · exact Units.ext (ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (e.trans ((h ζ hζ.pow_eq_one).trans e1.symm))))
omit [NumberField k] in
lemma mu_of {n : ℕ} (h : Gal k ≤ Gal (AutomorphyLiftingStatement.cyc n)) : ContainsRootsOfUnity₂ k n := fun z hz =>
  mem_of_fixed fun _ hg => mem_Gal_cyc.1 (h hg) z hz
lemma up_kill [NumberField F] {h : k ≤ F} {n} (hn : T.IsIdeleNorm h n) {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (hv : ∀ b, ω (atI v b) = 1) (b) : ω (n (atI (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F P) b)) = 1 := by
  obtain ⟨a, e, -⟩ := exists_ideleNorm_localIdele_eq hn hP ho (w := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F P) rfl b
  rw [e, hv]
lemma split_p (H : Hyp) (K2 : T.KummerCompleteSplitting) {p : ℕ} (hp : p.Prime) (o : Op χ) (hω : IsArtinMapAlmostEverywhere k χ ω) {v : Pl k} {P : Ideal Zb}
    (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) (hv : ∀ b, ω (atI v b) = 1)
    (hD : ∀ g : Gal k, (g : G) ∈ Dec P → χ g ^ p = 1) (g : Gal k) (hg : (g : G) ∈ Dec P) : χ g = 1 := by
  have := Fact.mk hp
  obtain ⟨θ, hθ⟩ := ex_cyc hp.pos
  have o' : Op (θ.comp (Gal k).subtype) := ⟨_, fd_cyc hp.pos, fun g => (hθ g).2⟩
  obtain ⟨E, hE, c⟩ := ((o.comp (powMonoidHom p)).prod o').cut
  have := hE.2.1
  have := nf E
  obtain ⟨n, hn⟩ := H.ni k E hE.1
  obtain ⟨L, hL, c'⟩ := (o.res hE.1).cut
  have sp := (hω.norm H hn).spec H hL c'
  have := (K2 E L p hp.pos (mu_of fun s hs => (hθ s).1 (congrArg Prod.snd ((c ⟨s, Gal_anti hE.1 hs⟩).2 hs))) hL
    fun s hs => (c' (⟨s, hs⟩ ^ p)).1 ((map_pow _ _ _).trans
      (congrArg Prod.fst ((c ⟨s, Gal_anti hE.1 hs⟩).2 hs)))).1 (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ E P) P hP rfl
      fun b => sp.2.1.le (up_kill hn hP ho hv b)
  have m : ((g ^ (p - 1) : Gal k) : G) ∈ Gal E := (c _).1 (Prod.ext (hD _ ((Dec P).pow_mem hg _))
    ((map_pow _ _ _).trans (ZMod.units_pow_card_sub_one_eq_one p _)))
  have e : χ (g ^ (p - 1)) = 1 := (c' ⟨_, m⟩).2 (this ⟨(Dec P).pow_mem hg _, m⟩)
  have e' := hD g hg
  rwa [← Nat.sub_add_cancel hp.pos, pow_succ, ← map_pow, e, one_mul] at e'
lemma split_m (H : Hyp) (K2 : T.KummerCompleteSplitting) {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (m : ℕ) : m ≠ 0 → ∀ {χ : Gal k →* A} {ω}, Op χ → IsArtinMapAlmostEverywhere k χ ω → (∀ b, ω (atI v b) = 1) →
    (∀ g : Gal k, (g : G) ∈ Dec P → χ g ^ m = 1) → ∀ g : Gal k, (g : G) ∈ Dec P → χ g = 1 := by
  induction m using Nat.recOnMul with
  | zero => simp
  | one => exact fun _ _ _ _ _ _ h => by simpa using h
  | prime p hp => exact fun _ _ _ o hω => split_p H K2 hp o hω hP ho
  | mul a b ha hb => exact fun h χ ω o hω hv hD => ha (left_ne_zero_of_mul h) o hω hv (hb (right_ne_zero_of_mul h)
      (o.comp (powMonoidHom a)) (hω.comp _) (fun b => by simp [hv]) fun g hg => (pow_mul _ _ _).symm.trans (hD g hg))
lemma split_f (H : Hyp) (K2 : T.KummerCompleteSplitting) (o : Op χ) (hω : IsArtinMapAlmostEverywhere k χ ω) {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (hv : ∀ b, ω (atI v b) = 1) (g : Gal k) (hg : (g : G) ∈ Dec P) : χ g = 1 := by
  obtain ⟨L, hL, c⟩ := o.cut
  have := hL.2.1
  have := finiteIndex_gal_of_finiteDimensional L
  have e : χ.ker = (Gal L).subgroupOf (Gal k) := Subgroup.ext c
  exact split_m H K2 hP ho χ.ker.index (e ▸ Subgroup.FiniteIndex.index_ne_zero) o hω hv
    (fun g _ => (map_pow _ _ _).symm.trans (χ.ker.pow_index_mem g)) g hg
omit [NumberField k] in
lemma real_up (h : k ≤ F) {v : {w : InfinitePlace k // w.IsReal}} {c : G} (hc : IsConjAt k v.1 c) (hF : c ∈ Gal F) :
    ∃ w : {w : InfinitePlace F // w.IsReal}, IsConjAt F w.1 c ∧ reBelow h w = v := by
  obtain ⟨φ, h1, h2⟩ := hc
  refine ⟨⟨.mk (φ.comp (algebraMap F Qb)), InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2
    (RingHom.ext fun a => (h2 a).symm.trans (congrArg φ (mem_Gal.1 hF _ a.2))))⟩, ⟨φ, rfl, h2⟩, Subtype.ext ?_⟩
  rw [← h1]; exact InfinitePlace.comap_mk _ _
omit [NumberField k] in
lemma chi_sq (χ : Gal k →* A) {v} {c : Gal k} (hc : IsConjAt k v c) : χ c * χ c = 1 := by
  obtain ⟨φ, -, h⟩ := hc
  have : c * c = 1 := Subtype.ext (AlgEquiv.ext fun z => φ.injective (by simp [h]))
  rw [← map_mul, this, map_one]
omit [NumberField k] in
lemma pow_cut {m : ℕ} (h : k ≤ F) (c : Cut ((powMonoidHom m).comp χ) F) (c' : Cut (res h χ) L) :
    ∀ s ∈ Gal F, s ^ m ∈ Gal L := fun s hs =>
  (c' (⟨s, hs⟩ ^ m)).1 ((map_pow _ _ _).trans ((c ⟨s, Gal_anti h hs⟩).2 hs))
lemma split_r (H : Hyp) (K2 : T.KummerCompleteSplitting) (o : Op χ) (hω : IsArtinMapAlmostEverywhere k χ ω) {v} {c : Gal k} (hc : IsConjAt k v.1 c)
    (hv : ω (atR v (-1)) = 1) : χ c = 1 := by
  obtain ⟨E, hE, ce⟩ := (o.comp (powMonoidHom 2)).cut
  have := hE.2.1
  have := nf E
  have m : (c : G) ∈ Gal E := (ce c).1 ((sq _).trans (chi_sq χ hc))
  obtain ⟨w, hw, rfl⟩ := real_up hE.1 hc m
  obtain ⟨n, hn⟩ := H.ni k E hE.1
  obtain ⟨L, hL, c'⟩ := (o.res hE.1).cut
  have sp := (hω.norm H hn).spec H hL c'
  have mu : ContainsRootsOfUnity₂ E 2 := fun z hz => by
    rcases sq_eq_one_iff.1 hz with rfl | rfl
    exacts [one_mem _, neg_mem (one_mem _)]
  have h1 : atR w (-1) ∈ (ω.comp n).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hn.2.2.2.1, hv]
  exact (c' ⟨_, m⟩).2 ((K2 E L 2 two_pos mu hL
    (pow_cut hE.1 ce c')).2 w c hw
      (sp.2.1.le h1))
theorem split (H : Hyp) (K2 : T.KummerCompleteSplitting) : T.Split := fun k L _ hL => by
  obtain ⟨A, _, _, χ, ω, -, -, c, a, e⟩ := exists_artinMap_of_abelian H hL
  have o := c.op hL
  exact ⟨fun v P hP ho hv g hg => (c ⟨g, hg.2⟩).1 (split_f H K2 o (isArt_w a o) hP ho (fun b => e.ge (hv b)) _ hg.1),
    fun v s hs hv => (c ⟨s, B.conj_mem v.2 hs⟩).1 (split_r H K2 o (isArt_w a o) hs (e.ge hv))⟩

theorem realGlob (H : Hyp) (K2 : T.KummerCompleteSplitting) : T.RealGlob := fun k L _ hL A _ χ ω c a v s hs => by
  have o := Cut.op c hL
  have hω := isArt_w a o
  let q := QuotientGroup.mk' (Subgroup.zpowers (χ s))
  obtain ⟨E, hE, ce⟩ := (o.comp q).cut
  have := hE.2.1
  have := nf E
  obtain ⟨w, -, rfl⟩ := real_up hE.1 hs ((ce s).1 ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)))
  obtain ⟨n, hn⟩ := H.ni k E hE.1
  have h1 := ((hω.comp q).spec H hE ce).2.1.ge (ideleNorm_mem_ideleNormGroup hn (galois_of_abelian hE) (atR w (-1)))
  rw [hn.2.2.2.1] at h1
  obtain ⟨i, hi⟩ := (QuotientGroup.eq_one_iff _).1 h1
  have h2 : χ s ^ (2 : ℤ) = 1 := (zpow_two _).trans (chi_sq χ hs)
  rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
  · simp only [zpow_mul, h2, one_zpow] at hi
    rw [← hi, split_r H K2 o hω hs hi.symm]
  · simpa only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] using hi.symm

lemma ideleNorm_localIdele_of_le {x y : Pt} (l : x.IsLocalExtension y) {n} (hn : T.IsIdeleNorm l.1 n) {a : x.Kˣ} {b : y.Kˣ} (e : (a : x.K) = x.nm y b) :
    n (atI y.v b) = atI x.v a := ideleNorm_localIdele_of_eq_localNorm hn x.max x.ov (l.2 ▸ y.ov) e
lemma comm_mem {Γ : Type} [Group Γ] {D : Subgroup Γ} {a b : Γ} (ha : a ∈ D) (hb : b ∈ D) : a * b * a⁻¹ * b⁻¹ ∈ D :=
  mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
lemma loc_range (H : Hyp) (K2 : T.KummerCompleteSplitting) (o : Op χ) (hω : IsArtinMapAlmostEverywhere k χ ω) {v : Pl k} {P : Ideal Zb} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) : (ω.comp (atI v)).range = ((Dec P).subgroupOf (Gal k)).map χ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨b, rfl⟩
    let q := QuotientGroup.mk' (((Dec P).subgroupOf (Gal k)).map χ)
    obtain ⟨E, hE, ce⟩ := (o.comp q).cut
    have hD : AutomorphyLiftingStatement.loc k P ≤ Gal E := fun g hg =>
      (ce ⟨g, hg.2⟩).1 ((QuotientGroup.eq_one_iff _).2 ⟨⟨g, hg.2⟩, hg.1, rfl⟩)
    exact (QuotientGroup.eq_one_iff _).1 (((hω.comp q).spec H hE ce).2.1.ge
      (localIdele_mem_ideleNormGroup_of_split_or_unit H hE hP ho (localInertiaGroup_le_loc.trans hD) (.inl hD)))
  · rintro _ ⟨g, hg, rfl⟩
    let q := QuotientGroup.mk' (ω.comp (atI v)).range
    exact (QuotientGroup.eq_one_iff _).1 (split_f H K2 (o.comp q) (hω.comp q) hP ho
      (fun b => (QuotientGroup.eq_one_iff _).2 ⟨b, rfl⟩) g hg)
lemma eq_of_idx {Γ : Type} [Group Γ] {U V : Subgroup Γ} (h : U ≤ V) (h0 : U.index ≠ 0) (h1 : U.index ≤ V.index) :
    V ≤ U := by
  rw [← Subgroup.relIndex_mul_index h] at h0 h1
  have := Nat.le_of_mul_le_mul_right (h1.trans_eq (one_mul _).symm) (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))
  have := left_ne_zero_of_mul h0
  exact Subgroup.relIndex_eq_one.1 (by omega)
lemma card_map {Γ : Type} [Group Γ] {K D N : Subgroup Γ} (χ : K →* A) (c : ∀ g, χ g = 1 ↔ (g : Γ) ∈ N) :
    Nat.card ((D.subgroupOf K).map χ) = (D ⊓ K ⊓ N).relIndex (D ⊓ K) := by
  rw [← Subgroup.relIndex_ker, show χ.ker = N.subgroupOf K from Subgroup.ext c, Subgroup.inf_relIndex_left,
    ← Subgroup.inf_subgroupOf_right D, Subgroup.relIndex_subgroupOf inf_le_right]
theorem locGlob (H : Hyp) (K2 : T.KummerCompleteSplitting) (LN : T.LocalNormSubgroupOpen) (LA : T.LocAb) : T.LocGlob := fun x y l hL A _ χ ω c a => by
  have o := Cut.op c hL
  have hω := isArt_w a o
  have e := loc_range H K2 o hω x.max x.ov
  refine ⟨fun b => ?_, fun z => (SetLike.ext_iff.1 e z).trans
    ⟨fun ⟨g, m, h⟩ => ⟨g, ⟨m, g.2⟩, h⟩, fun ⟨g, m, h⟩ => ⟨g, m.1, h⟩⟩⟩
  have ab : x.Ab y := ⟨l, fun a ha b hb => (ab_D l).ge ⟨comm_mem ha hb, hL.2.2 a ha.2 b hb.2⟩⟩
  obtain ⟨n, hn⟩ := H.ni x.k y.k l.1
  have le : NmS x y ≤ (ω.comp (atI x.v)).ker := (Subgroup.closure_le _).2 fun a ⟨b, h⟩ => by
    have := (hω.spec H hL c).2.1.ge (ideleNorm_mem_ideleNormGroup hn (galois_of_abelian hL) (atI y.v b))
    rwa [ideleNorm_localIdele_of_le l hn h] at this
  have ix : (ω.comp (atI x.v)).ker.index = y.D.relIndex x.D := by
    rw [Subgroup.index_ker, e, ab_D l]; exact card_map χ c
  have h3 := eq_of_idx le (LA x y ab).2 ((LA x y ab).1.trans ix.ge)
  rw [← (LN x y l).1]
  exact ⟨fun h => h3 h, fun h => le h⟩

end ClassFieldsTheory.K
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
noncomputable section
namespace ClassFieldsTheory.K

variable {k L F : Fld} [NumberField k] {A : Type} [CommGroup A] {χ : Gal k →* A} {ω : IdeleGroup₄ k →* A}
def IsOfGaloisCharacter (k : Fld) [NumberField k] (ω : IdeleGroup₄ k →* A) : Prop := ∃ χ, Op χ ∧ IsArtinMapAlmostEverywhere k χ ω
lemma isOfGaloisCharacter_of_ideleNormGroup_le (H : Hyp) (hL : AbG k L) (h : IdeleNormGroup k L ≤ ω.ker) : IsOfGaloisCharacter k ω := by
  obtain ⟨B, _, _, χ, μ, -, s, c, a, e⟩ := exists_artinMap_of_abelian H hL
  let q := μ.liftOfSurjective s ⟨ω, e.le.trans h⟩
  have e' : q.comp μ = ω := MonoidHom.liftOfRightInverse_comp _ _ _ ⟨ω, e.le.trans h⟩
  exact ⟨q.comp χ, (c.op hL).comp q, e' ▸ (isArt_w a (c.op hL)).comp q⟩
lemma heckeCharacter_unramified_outside₂ (H : Hyp) (h : IsOpenKernelHeckeCharacter₃ ω) : ∃ m : ℕ, m ≠ 0 ∧ ∀ v : Pl k, (m : 𝓞 k) ∉ v.asIdeal → ∀ a b : (FinitePlaceCompletion v)ˣ,
    od a = od b → ω (atI v a) = ω (atI v b) := by
  obtain ⟨S, hS⟩ := (H.os k _ h.1).2.1
  refine ⟨∏ v ∈ S, Ideal.absNorm v.asIdeal, Finset.prod_ne_zero_iff.2 fun v _ =>
    mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot, fun v hv a b e => ?_⟩
  have hv : v ∉ S := fun h => hv (by
    rw [Nat.cast_prod]; exact Ideal.prod_mem _ h (Ideal.absNorm_mem _))
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
  refine hS _ (isLocalIdeleAtFinitePlace_localIdele _ _).1 (fun w => ?_) fun w hw => (isLocalIdeleAtFinitePlace_localIdele _ _).ne fun e => hv (e ▸ hw)
  by_cases e' : w = v
  · subst e'; rw [(isLocalIdeleAtFinitePlace_localIdele _ _).self, mem_completionUnits_iff_ord, completion_ord_mul, ← zpow_neg_one, completion_ord_zpow, e]; ring
  · rw [(isLocalIdeleAtFinitePlace_localIdele _ _).ne e']; exact one_mem _
variable [NumberField F] {h : k ≤ F} {n : IdeleGroup₄ F →* IdeleGroup₄ k} {ρ : Gal F →* A}
def cj (hF : GalOver k F) (s : Gal k) : Gal F →* Gal F :=
  MonoidHom.mk' (fun g => ⟨s * g * s⁻¹, hF.2 s s.2 g g.2⟩) fun a b => Subtype.ext (by simp [mul_assoc])
lemma isArtinMapAlmostEverywhere_comp_conj (H : Hyp) (hn : T.IsIdeleNorm h n) (hF : GalOver k F) (hω : IsOpenKernelHeckeCharacter₃ ω) (hρ : IsArtinMapAlmostEverywhere F ρ (ω.comp n)) (s : Gal k) :
    IsArtinMapAlmostEverywhere F (ρ.comp (cj hF s)) (ω.comp n) := by
  obtain ⟨m, m0, hm⟩ := hρ.2
  obtain ⟨m', m0', hm'⟩ := heckeCharacter_unramified_outside₂ H hω
  refine ⟨hρ.1, m * m', mul_ne_zero m0 m0', fun w P hP hw c g b e => ?_⟩
  rw [Nat.cast_mul] at c
  have hP' : ((s : G) • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
  have hv : ((s : G) • P).under (𝓞 k) = (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P).asIdeal := (Same.under (P := P) ⟨s, s.2, rfl⟩).symm
  obtain ⟨a, e1, e2⟩ := exists_ideleNorm_localIdele_eq hn (v := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P) hP rfl hw b
  have d1 : IsDeg k ((s : G) • P) (cj hF s g) (od a) := (isDeg_smul s.2).2 (by simpa [cj, mul_assoc] using e2 _ e)
  have d2 : (cj hF s g : G) ∈ WW F ((s : G) • P) := (weilGroup_eq_inf_gal h).ge ⟨mem_weilGroup_iff_exists_isDeg.2 ⟨_, d1⟩, (cj hF s g).2⟩
  obtain ⟨π, hπ⟩ := ex_pi (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F ((s : G) • P))
  have d3 : IsDeg F ((s : G) • P) (cj hF s g) (od (π ^ deg F ((s : G) • P) (cj hF s g))) := by
    rw [completion_ord_zpow, hπ, mul_one]; exact isDeg_deg d2
  obtain ⟨a', e1', e2'⟩ := exists_ideleNorm_localIdele_eq hn hP' hv (w := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F ((s : G) • P)) rfl (π ^ deg F ((s : G) • P) (cj hF s g))
  have c' : (m : Zb) ∉ (s : G) • P := fun e => c (P.mul_mem_right _ (by
    rwa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, show (s : G)⁻¹ • (m : Zb) = m from
      map_natCast (MulSemiringAction.toRingHom G Zb _) m] at e))
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← hm _ _ hP' rfl c' _ _ d3, MonoidHom.comp_apply, e1, e1']
  exact hm' _ (fun e => c (P.mul_mem_left _ ((nat_mem_under k P m').1 e))) _ _ (d1.uniq (e2' _ d3))
lemma artinMap_conj_invariant (H : Hyp) (hn : T.IsIdeleNorm h n) (hF : GalOver k F) (hω : IsOpenKernelHeckeCharacter₃ ω) (o : Op ρ) (hρ : IsArtinMapAlmostEverywhere F ρ (ω.comp n))
    (s : Gal k) (g : Gal F) : ρ (cj hF s g) = ρ g := by
  have o' : Op (ρ.comp (cj hF s)) := by
    obtain ⟨N, _, hN⟩ := o
    obtain ⟨M, hM, le, nm⟩ := exists_normal N
    exact ⟨M, hM, fun g e => hN _ (Gal_anti le (nm s g e))⟩
  obtain ⟨a, e1, e2⟩ := hρ.rel H (isArtinMapAlmostEverywhere_comp_conj H hn hF hω hρ s) o o' g
  exact e2.symm.trans e1
lemma ab_ext {Γ : Type} [Group Γ] {K F N : Subgroup Γ} {σ : Γ} (hσ : σ ∈ K) (hN : N ≤ F)
    (h1 : ∀ g ∈ K, ∃ i : ℤ, (σ ^ i)⁻¹ * g ∈ F) (h2 : ∀ s ∈ K, ∀ g ∈ F, s * g * s⁻¹ * g⁻¹ ∈ N) :
    ∀ a ∈ K, ∀ b ∈ K, a * b * a⁻¹ * b⁻¹ ∈ N := fun a ha b hb => by
  have : (N.subgroupOf K).Normal := ⟨fun x hx s => by simpa [Subgroup.mem_subgroupOf] using N.mul_mem (h2 s s.2 x (hN hx)) hx⟩
  let q := QuotientGroup.mk' (N.subgroupOf K)
  have c : ∀ s g : K, (g : Γ) ∈ F → Commute (q s) (q g) := fun s g hg => by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 (h2 s s.2 g hg)
  have d : ∀ g : K, ∃ (i : ℤ) (f : K), (f : Γ) ∈ F ∧ g = ⟨σ, hσ⟩ ^ i * f := fun g =>
    (h1 g g.2).imp fun i hi => ⟨(⟨σ, hσ⟩ ^ i)⁻¹ * g, hi, by simp⟩
  have : Commute (q ⟨a, ha⟩) (q ⟨b, hb⟩) := by
    obtain ⟨i, f, hf, e⟩ := d ⟨a, ha⟩
    obtain ⟨j, f', hf', e'⟩ := d ⟨b, hb⟩
    rw [e', map_mul]
    refine Commute.mul_right ?_ (c _ _ hf')
    rw [e, map_mul]
    exact Commute.mul_left (((Commute.refl _).zpow_zpow _ _).map q) (c _ _ hf).symm
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement] at this
  exact (QuotientGroup.eq_one_iff (N := N.subgroupOf K) _).1 this
lemma ideleNorm_tower_localIdele {K : Fld} [NumberField K] {h' : F ≤ K} {h'' : k ≤ K} {n₁ n₂} (hn : T.IsIdeleNorm h n) (h₁ : T.IsIdeleNorm h' n₁)
    (h₂ : T.IsIdeleNorm h'' n₂) (u b) : n (n₁ (atI u b)) = n₂ (atI u b) := by
  obtain ⟨P, hP, ho⟩ := exists_over K u
  let x := ptP k inferInstance P hP
  let y := ptP F inferInstance P hP
  let z : Pt := ⟨K, inferInstance, u, P, hP, ho⟩
  obtain ⟨N, hN⟩ := exists_localNorm_hom (x := y) (y := z) ⟨h', rfl⟩
  obtain ⟨N', hN'⟩ := exists_localNorm_hom (x := x) (y := y) ⟨h, rfl⟩
  exact ((congrArg n (ideleNorm_localIdele_of_le (x := y) (y := z) ⟨h', rfl⟩ h₁ (hN b))).trans (ideleNorm_localIdele_of_le (x := x) (y := y) ⟨h, rfl⟩ hn
    (hN' _))).trans (Eq.symm <| ideleNorm_localIdele_of_le (x := x) (y := z) ⟨h'', rfl⟩ h₂ (a := N' (N b))
    (by rw [hN', hN]; exact L.localNorm_trans₂ (x := x) (y := y) (z := z) ⟨h, rfl⟩ ⟨h', rfl⟩ _))
lemma descent (H : Hyp) (hn : T.IsIdeleNorm h n) (hF : GalOver k F) (cy : IsCyclicQuotient₂ (Gal k) (Gal F)) (hω : IsOpenKernelHeckeCharacter₃ ω)
    (g : IsOfGaloisCharacter F (ω.comp n)) : IsOfGaloisCharacter k ω := by
  obtain ⟨ρ, o, hρ⟩ := g
  obtain ⟨K, hK, c⟩ := o.cut
  obtain ⟨σ, hσ, cy⟩ := cy
  have e : ∀ s g, ρ (cj hF s g * g⁻¹) = 1 := fun s g => by
    rw [map_mul, artinMap_conj_invariant H hn hF hω o hρ, map_inv, mul_inv_cancel]
  have ab : AbG k K := ⟨h.trans hK.1, hK.2.1, ab_ext hσ (Gal_anti hK.1) cy fun s hs g hg =>
    (c _).1 (e ⟨s, hs⟩ ⟨g, hg⟩)⟩
  have := hK.2.1
  have := nf K
  obtain ⟨n₁, h₁⟩ := H.ni F K hK.1
  obtain ⟨n₂, h₂⟩ := H.ni k K ab.1
  refine isOfGaloisCharacter_of_ideleNormGroup_le H ab (ideleNormGroup_le_ker H h₂ (galois_of_abelian ab) hω (heckeCharacter_ext_outside_finset₂ H (IsOpenKernelHeckeCharacter₄.norm H h₂ hω) ⟨by simp, fun _ => rfl⟩ ∅
    fun u _ b => ?_))
  rw [MonoidHom.comp_apply, ← ideleNorm_tower_localIdele hn h₁ h₂]
  exact (hρ.spec H hK c).2.1.ge (ideleNorm_mem_ideleNormGroup h₁ (galois_of_abelian hK) (atI u b))
lemma ex_cov {B : Type} [CommGroup B] [Finite B] {U : Subgroup B} (h : U ≠ ⊥) :
    ∃ V < U, ∃ σ ∈ U, ∀ g ∈ U, ∃ i : ℤ, (σ ^ i)⁻¹ * g ∈ V := by
  obtain ⟨V, -, hV⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 h)
  obtain ⟨σ, h1, h2⟩ := SetLike.exists_of_lt hV.lt
  refine ⟨V, hV.lt, σ, h1, fun g hg => ?_⟩
  have : Subgroup.zpowers σ ⊔ V = U := (hV.eq_or_eq le_sup_right (sup_le (by simpa) hV.le)).resolve_left
    fun e => h2 (e.le (Subgroup.mem_sup_left (Subgroup.mem_zpowers σ)))
  obtain ⟨_, ⟨i, rfl⟩, v, hv, rfl⟩ := Subgroup.mem_sup.1 (this.ge hg)
  exact ⟨i, by simpa using hv⟩
lemma gl_all (H : Hyp) (K1 : T.KummerExistence) {m : ℕ} (hm : 0 < m) {θ : G →* (ZMod m)ˣ}
    (hθ : ∀ g, θ g = 1 ↔ g ∈ Gal (AutomorphyLiftingStatement.cyc m)) (U : Subgroup (ZMod m)ˣ) : ∀ (k : Fld) [NumberField k] (ω : IdeleGroup₄ k →* A),
    (Gal k).map θ = U → IsOpenKernelHeckeCharacter₃ ω → (∀ a, ω a ^ m = 1) → IsOfGaloisCharacter k ω := by
  have : NeZero m := ⟨hm.ne'⟩
  induction U using WellFoundedLT.induction with
  | ind U ih =>
  intro k _ ω e hω hp
  by_cases hU : U = ⊥
  · obtain ⟨L, hL, le⟩ := K1 k m hm (mu_of fun g hg => (hθ g).1 ((e.trans hU).le ⟨g, hg, rfl⟩)) ω.ker hω.1
      (by rintro _ ⟨u, rfl⟩; exact hω.2 u) fun a => (map_pow _ _ _).trans (hp a)
    exact isOfGaloisCharacter_of_ideleNormGroup_le H hL le
  obtain ⟨V, hV, σ, hσ, cy⟩ := ex_cov hU
  have o : Op (θ.comp (Gal k).subtype) := ⟨_, fd_cyc hm, fun g => (hθ g).2⟩
  obtain ⟨F, hF, c⟩ := (o.comp (QuotientGroup.mk' V)).cut
  have c' : ∀ g ∈ Gal k, θ g ∈ V ↔ g ∈ Gal F := fun g hg => (QuotientGroup.eq_one_iff _).symm.trans (c ⟨g, hg⟩)
  have := hF.2.1
  have := nf F
  obtain ⟨n, hn⟩ := H.ni k F hF.1
  obtain ⟨s, hs, rfl⟩ := e.ge hσ
  refine descent H hn (galois_of_abelian hF) ⟨s, hs, fun g hg => (cy _ (e.le ⟨g, hg, rfl⟩)).imp fun i hi =>
    (c' _ (mul_mem (inv_mem (zpow_mem hs i)) hg)).1 (by simpa using hi)⟩ hω
    (ih _ (lt_of_le_of_lt ?_ hV) F _ rfl (IsOpenKernelHeckeCharacter₄.norm H hn hω) fun a => hp _)
  rintro _ ⟨g, hg, rfl⟩
  exact (c' g (Gal_anti hF.1 hg)).2 hg
theorem globEx (H : Hyp) (K1 : T.KummerExistence) : GlobEx := fun k _ U ho hi hp => by
  have hm := Nat.pos_of_ne_zero hi.index_ne_zero
  obtain ⟨θ, hθ⟩ := ex_cyc hm
  obtain ⟨χ, o, hχ⟩ := gl_all (A := IdeleGroup₄ k ⧸ U) H K1 hm hθ _ k (QuotientGroup.mk' U) rfl
    ⟨by rwa [QuotientGroup.ker_mk'], fun u => (QuotientGroup.eq_one_iff _).2 (hp ⟨u, rfl⟩)⟩
    fun a => (map_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 (U.pow_index_mem a))
  obtain ⟨L, hL, c⟩ := o.cut
  have e := (hχ.spec H hL c).2.1
  rw [QuotientGroup.ker_mk'] at e
  exact ⟨L, hL, e ▸ (H.ng k L hL.2.1 (galois_of_abelian hL)).2⟩

end ClassFieldsTheory.K
end
end
