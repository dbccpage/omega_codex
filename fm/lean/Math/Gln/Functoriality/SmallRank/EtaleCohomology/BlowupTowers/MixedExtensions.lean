import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.LinearFormCoefficients
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable {Λ : Type} [CommRing Λ] {S S' T T' : SmallScheme₂}
variable (Λ) in
structure MixedExtension (S : SmallScheme₂) (P N : Set S) where
  V : SmallScheme₂
  k : V ⟶ S
  [op : IsOpenImmersion k]
  hk : Set.range k = Pᶜ
  J : D Λ V
  ι : DerivedArrowOver (𝟙 V) 0 (done Λ V) J
  hι : IsSub (k ⁻¹' N) ι
  M : D Λ S
  φ : DerivedArrowOver k 0 J M
  hφ : φ.IsPush
  A : D Λ S
  ρ : DerivedArrowOver (𝟙 S) 0 A M
  hρ : IsRes (P ∩ N) ρ
attribute [instance] MixedExtension.op
def MixedExtension.IsCanonicalArrow₂ {P N : Set S} {P' N' : Set S'} (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N) (g : S' ⟶ S) (α : DerivedArrowOver g 0 x'.A x.A) : Prop :=
  ∃ (g₀ : x'.V ⟶ x.V) (w : g₀ ≫ x.k = x'.k ≫ g) (a : DerivedArrowOver g₀ 0 x'.J x.J) (b : DerivedArrowOver g 0 x'.M x.M),
    x'.ι.comp a g₀ 0 = (DerivedArrowOver.u g₀).comp x.ι g₀ 0 ∧ x'.φ.comp b (x'.k ≫ g) 0 = a.comp x.φ (x'.k ≫ g) 0 w ∧
    α.comp x.ρ g 0 = x'.ρ.comp b g 0
def IsZeroOnStalkCohomology {g : S' ⟶ S} {K : D Λ S'} {L : D Λ S} (α : DerivedArrowOver g 0 K L) : Prop :=
  ∀ (y : GPt S') (β : DerivedArrowOver (𝟙 (Sp y.Ω)) 0 ((derivedEtalePullback Λ y.x).obj K) ((derivedEtalePullback Λ (y.x ≫ g)).obj L)),
    β.comp (DerivedArrowOver.cartesianArrow (y.x ≫ g) L) (y.x ≫ g) 0 = (DerivedArrowOver.cartesianArrow y.x K).comp α (y.x ≫ g) 0 → ∀ (n : ℤ) (c : EtaleHypercohomology _ n), β.act c n = 0
def EtDeg (g : S' ⟶ S) (U : Set S) (δ : ℕ) : Prop :=
  IsFinite g ∧ ∀ W : S.Opens, (W : Set S) = U → Etale (g ∣_ W) ∧
    ∀ y : GPt S, y.pt ∈ W → Nat.card {z : Sp y.Ω ⟶ S' // z ≫ g = y.x} = δ
structure Ch (T : SmallScheme₂) (r q n : ℕ) where
  A : Fin r → SmallScheme₂
  j : ∀ i, A i ⟶ T
  [op : ∀ i, IsOpenImmersion (j i)]
  cov : ∀ x, ∃ i, x ∈ Set.range (j i)
  c : ∀ i, Fin r → Γ(A i, ⊤)
  v : ∀ i, Fin q → Γ(A i, ⊤)
  one : ∀ i, c i i = 1
  ov : ∀ i k x, j i x ∈ Set.range (j k) ↔ x ∈ (A i).basicOpen (c i k)
  rel : ∀ i k (B : SmallScheme₂) (a : B ⟶ A i) (b : B ⟶ A k), a ≫ j i = b ≫ j k →
    (∀ m, fn a (c i m) = fn a (c i k) * fn b (c k m)) ∧ ∀ m, fn a (v i m) = fn a (c i k) ^ n * fn b (v k m)
attribute [instance] Ch.op
variable {r q n m : ℕ}
def ChartEquations (n : ℕ) (p : T ⟶ S) (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) (i : Fin r) (c : Fin r → Γ(T, ⊤))
    (v : Fin q → Γ(T, ⊤)) : Prop :=
  c i = 1 ∧ (∀ k, c k * fn p (f i) = fn p (f k)) ∧ ∀ a, v a * fn p (f i) ^ n = fn p (h a)
def Ch.Sol (C : Ch T r q n) (p : T ⟶ S) (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) : Prop :=
  ∀ i, ChartEquations n (C.j i ≫ p) f h i (C.c i) (C.v i)
def Ch.IsUniversalBlowup (C : Ch T r q n) (p : T ⟶ S) (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) : Prop :=
  C.Sol p f h ∧ ∀ i (B : SmallScheme₂) (g : B ⟶ S) (c : Fin r → Γ(B, ⊤)) (v : Fin q → Γ(B, ⊤)), ChartEquations n g f h i c v →
    ∃! a : B ⟶ C.A i, a ≫ C.j i ≫ p = g ∧ (∀ k, fn a (C.c i k) = c k) ∧ ∀ e, fn a (C.v i e) = v e
def Ch.Tr (C' : Ch T' r q m) (C : Ch T r q n) (p' : T' ⟶ S) (f : Fin r → Γ(S, ⊤)) (t : T' ⟶ T) : Prop :=
  ∀ i, ∃ a : C'.A i ⟶ C.A i, IsPullback a (C'.j i) (C.j i) t ∧ (∀ k, fn a (C.c i k) = C'.c i k) ∧
    ∀ e, fn a (C.v i e) = fn (C'.j i ≫ p') (f i) ^ (m - n) * C'.v i e
abbrev gf {A : Type} [CommRing A] (a : A) : Γ(Sp A, ⊤) := (Scheme.ΓSpecIso (.of A)).inv a
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FunctionPullbackUnits
variable {X Y Z S : SmallScheme₂}

theorem fn_comp (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]; rfl
theorem fn_id (t : Γ(X, ⊤)) : fn (𝟙 X) t = t := by simp [fn]
theorem fn_mul (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s * t) = fn a s * fn a t := map_mul _ _ _
theorem fn_one (a : X ⟶ Y) : fn a (1 : Γ(Y, ⊤)) = 1 := map_one _
theorem fn_zero (a : X ⟶ Y) : fn a (0 : Γ(Y, ⊤)) = 0 := map_zero _
theorem fn_pow (a : X ⟶ Y) (s : Γ(Y, ⊤)) (n : ℕ) : fn a (s ^ n) = fn a s ^ n := map_pow _ _ _
theorem fn_sub (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s - t) = fn a s - fn a t := map_sub _ _ _

theorem basicOpen_fn (a : X ⟶ Y) (s : Γ(Y, ⊤)) : X.basicOpen (fn a s) = a ⁻¹ᵁ Y.basicOpen s :=
  (Scheme.preimage_basicOpen_top a s).symm

theorem isUnit_iff_top (s : Γ(X, ⊤)) : IsUnit s ↔ ∀ x, x ∈ X.basicOpen s := by
  constructor
  · intro h x; rw [Scheme.basicOpen_of_isUnit _ h]; trivial
  · intro h
    exact RingedSpace.isUnit_of_isUnit_germ X.toRingedSpace _ s fun x _ ↦
      (Scheme.mem_basicOpen X s x trivial).1 (h x)

theorem isUnit_fn (a : X ⟶ Y) (s : Γ(Y, ⊤)) : IsUnit (fn a s) ↔ ∀ x, a x ∈ Y.basicOpen s := by
  rw [isUnit_iff_top, basicOpen_fn]; rfl
end FunctionPullbackUnits
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace BlowupRelationFamilies
open FunctionPullbackUnits
variable {S B T : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)}

def RepresentsChartSolutions (n : ℕ) {A : SmallScheme₂} (p : A ⟶ S) (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) (i : Fin r) (c : Fin r → Γ(A, ⊤))
    (v : Fin q → Γ(A, ⊤)) : Prop :=
  ChartEquations n p f h i c v ∧ ∀ (B : SmallScheme₂) (g : B ⟶ S) (c' : Fin r → Γ(B, ⊤)) (v' : Fin q → Γ(B, ⊤)), ChartEquations n g f h i c' v' →
    ∃! a : B ⟶ A, a ≫ p = g ∧ (∀ k, fn a (c k) = c' k) ∧ ∀ e, fn a (v e) = v' e

theorem chartEquations_pullback {A : SmallScheme₂} {p : A ⟶ S} {i : Fin r} {c : Fin r → Γ(A, ⊤)} {v : Fin q → Γ(A, ⊤)}
    (H : ChartEquations n p f h i c v) (a : B ⟶ A) : ChartEquations n (a ≫ p) f h i (fun k ↦ fn a (c k)) (fun e ↦ fn a (v e)) := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨show fn a (c i) = 1 by rw [h1, fn_one], fun k ↦ ?_, fun e ↦ ?_⟩
  · rw [fn_comp, fn_comp, ← h2 k, fn_mul]
  · rw [fn_comp, fn_comp, ← h3 e, fn_mul, fn_pow]

theorem RepresentsChartSolutions.ext {A : SmallScheme₂} {p : A ⟶ S} {i : Fin r} {c : Fin r → Γ(A, ⊤)} {v : Fin q → Γ(A, ⊤)}
    (H : RepresentsChartSolutions n p f h i c v) {a b : B ⟶ A} (e1 : a ≫ p = b ≫ p) (e2 : ∀ k, fn a (c k) = fn b (c k))
    (e3 : ∀ e, fn a (v e) = fn b (v e)) : a = b :=
  (H.2 B (b ≫ p) _ _ (chartEquations_pullback H.1 b)).unique ⟨e1, e2, e3⟩ ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

structure Fam (S : SmallScheme₂) (r q n : ℕ) (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) where
  A : Fin r → SmallScheme₂
  p : ∀ i, A i ⟶ S
  c : ∀ i, Fin r → Γ(A i, ⊤)
  v : ∀ i, Fin q → Γ(A i, ⊤)
  rp : ∀ i, RepresentsChartSolutions n (p i) f h i (c i) (v i)

variable (F : Fam S r q n f h)

def Fam.GluingRelation (i k : Fin r) (a : B ⟶ F.A i) (b : B ⟶ F.A k) : Prop :=
  a ≫ F.p i = b ≫ F.p k ∧ (∀ m, fn a (F.c i m) = fn a (F.c i k) * fn b (F.c k m)) ∧
    ∀ e, fn a (F.v i e) = fn a (F.c i k) ^ n * fn b (F.v k e)

variable {F}
theorem Fam.one_eq {i k : Fin r} {a : B ⟶ F.A i} {b : B ⟶ F.A k} (H : F.GluingRelation i k a b) :
    fn a (F.c i k) * fn b (F.c k i) = 1 := by
  have := H.2.1 i
  rw [(F.rp i).1.1, fn_one] at this
  exact this.symm

theorem Fam.gluingRelation_isUnit {i k : Fin r} {a : B ⟶ F.A i} {b : B ⟶ F.A k} (H : F.GluingRelation i k a b) : IsUnit (fn a (F.c i k)) :=
  IsUnit.of_mul_eq_one _ (Fam.one_eq H)

theorem Fam.gluingRelation_refl (i : Fin r) (a : B ⟶ F.A i) : F.GluingRelation i i a a :=
  ⟨rfl, fun m ↦ by rw [(F.rp i).1.1, fn_one, one_mul], fun e ↦ by rw [(F.rp i).1.1, fn_one, one_pow, one_mul]⟩

theorem Fam.gluingRelation_symm {i k : Fin r} {a : B ⟶ F.A i} {b : B ⟶ F.A k} (H : F.GluingRelation i k a b) : F.GluingRelation k i b a := by
  have u := Fam.one_eq H
  refine ⟨H.1.symm, fun m ↦ ?_, fun e ↦ ?_⟩
  · rw [H.2.1 m]; linear_combination (-(fn b (F.c k m))) * u
  · rw [H.2.2 e, ← mul_assoc, ← mul_pow, mul_comm (fn b _), u, one_pow, one_mul]

theorem Fam.gluingRelation_trans {i j k : Fin r} {a : B ⟶ F.A i} {b : B ⟶ F.A j} {d : B ⟶ F.A k} (H : F.GluingRelation i j a b)
    (H' : F.GluingRelation j k b d) : F.GluingRelation i k a d := by
  have ek : fn a (F.c i k) = fn a (F.c i j) * fn b (F.c j k) := H.2.1 k
  refine ⟨H.1.trans H'.1, fun m ↦ ?_, fun e ↦ ?_⟩
  · rw [H.2.1 m, H'.2.1 m, ek, mul_assoc]
  · rw [H.2.2 e, H'.2.2 e, ek, mul_pow, mul_assoc]

theorem Fam.gluingRelation_precomp {i k : Fin r} {a : B ⟶ F.A i} {b : B ⟶ F.A k} (H : F.GluingRelation i k a b) (e : T ⟶ B) :
    F.GluingRelation i k (e ≫ a) (e ≫ b) := by
  refine ⟨by rw [Category.assoc, H.1, Category.assoc], fun m ↦ ?_, fun l ↦ ?_⟩
  · simp only [fn_comp]; rw [H.2.1 m, fn_mul]
  · simp only [fn_comp]; rw [H.2.2 l, fn_mul, fn_pow]

theorem Fam.gluingRelation_unique {i k : Fin r} {a : B ⟶ F.A i} {b b' : B ⟶ F.A k} (H : F.GluingRelation i k a b) (H' : F.GluingRelation i k a b') :
    b = b' := by
  obtain ⟨w, hw⟩ := (Fam.gluingRelation_isUnit H).exists_left_inv
  refine (F.rp k).ext (H.1.symm.trans H'.1) (fun m ↦ ?_) (fun e ↦ ?_)
  · have e1 := H.2.1 m; have e2 := H'.2.1 m
    linear_combination (-w) * e1 + w * e2 - (fn b (F.c k m) - fn b' (F.c k m)) * hw
  · have e1 := H.2.2 e; have e2 := H'.2.2 e
    have hw' : w ^ n * fn a (F.c i k) ^ n = 1 := by rw [← mul_pow, hw, one_pow]
    linear_combination (-w ^ n) * e1 + w ^ n * e2 - (fn b (F.v k e) - fn b' (F.v k e)) * hw'

theorem Fam.exists_gluingRelation_of_isUnit {i k : Fin r} (a : B ⟶ F.A i) (hu : IsUnit (fn a (F.c i k))) : ∃ b, F.GluingRelation i k a b := by
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  set x := fn a (F.c i k)
  obtain ⟨e1, e2, e3⟩ := chartEquations_pullback (F.rp i).1 a
  have hfk : fn (a ≫ F.p i) (f k) = x * fn (a ≫ F.p i) (f i) := (e2 k).symm
  have E : ChartEquations n (a ≫ F.p i) f h k (fun m ↦ w * fn a (F.c i m)) (fun l ↦ w ^ n * fn a (F.v i l)) := by
    refine ⟨by simpa using hw, fun m ↦ ?_, fun l ↦ ?_⟩
    · rw [hfk, ← e2 m]; linear_combination (fn a (F.c i m) * fn (a ≫ F.p i) (f i)) * hw
    · rw [hfk, ← e3 l, mul_pow]
      have hw' : w ^ n * x ^ n = 1 := by rw [← mul_pow, hw, one_pow]
      linear_combination (fn a (F.v i l) * fn (a ≫ F.p i) (f i) ^ n) * hw'
  obtain ⟨b, ⟨b1, b2, b3⟩, -⟩ := (F.rp k).2 B _ _ _ E
  refine ⟨b, b1.symm, fun m ↦ ?_, fun l ↦ ?_⟩
  · rw [b2 m]; linear_combination (-(fn a (F.c i m))) * hw
  · rw [b3 l]
    have hw' : w ^ n * x ^ n = 1 := by rw [← mul_pow, hw, one_pow]
    linear_combination (-(fn a (F.v i l))) * hw'
end BlowupRelationFamilies
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace BlowupChartZeroScheme
open FunctionPullbackUnits BlowupRelationFamilies
variable (S : SmallScheme₂) {r q : ℕ} (n : ℕ) (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) (i : Fin r)

abbrev E (r q : ℕ) := 𝔸(Fin r ⊕ Fin q; S)
abbrev pE (r q : ℕ) : E S r q ⟶ S := 𝔸(Fin r ⊕ Fin q; S) ↘ S
abbrev E2 (r q : ℕ) := 𝔸(Option (Fin r ⊕ Fin q); E S r q)
abbrev affineSpaceOptionProjection (r q : ℕ) : E2 S r q ⟶ E S r q := 𝔸(Option (Fin r ⊕ Fin q); E S r q) ↘ E S r q
abbrev s0 (r q : ℕ) : E S r q ⟶ E2 S r q := AffineSpace.homOfVector (𝟙 (E S r q)) (fun _ : Option (Fin r ⊕ Fin q) ↦ 0)
def dd : Option (Fin r ⊕ Fin q) → Γ(E S r q, ⊤)
  | none => AffineSpace.coord S (.inl i) - 1
  | some (.inl k) => AffineSpace.coord S (.inl k) * fn (pE S r q) (f i) - fn (pE S r q) (f k)
  | some (.inr a) => AffineSpace.coord S (.inr a) * fn (pE S r q) (f i) ^ n - fn (pE S r q) (h a)
abbrev s1 : E S r q ⟶ E2 S r q := AffineSpace.homOfVector (𝟙 (E S r q)) (dd S n f h i)
abbrev BlowupChart₂ := pullback (s1 S n f h i) (s0 S r q)
abbrev zc : BlowupChart₂ S n f h i ⟶ E S r q := pullback.fst _ _

variable {S n f h i}
theorem snd_eq : pullback.snd (s1 S n f h i) (s0 S r q) = zc S n f h i := by
  have := pullback.condition (f := s1 S n f h i) (g := s0 S r q) =≫ affineSpaceOptionProjection S r q
  simpa using this.symm

theorem eq_iff {T : SmallScheme₂} (a : T ⟶ E S r q) :
    a ≫ s1 S n f h i = a ≫ s0 S r q ↔ ∀ l, fn a (dd S n f h i l) = 0 := by
  constructor
  · intro e l
    have := congrArg (fun u ↦ fn u (AffineSpace.coord (E S r q) l)) e
    simp only [fn_comp] at this
    simpa [fn] using this
  · intro H
    refine AffineSpace.hom_ext (by simp) fun l ↦ ?_
    have e1 := fn_comp a (s1 S n f h i) (AffineSpace.coord (E S r q) l)
    have e2 := fn_comp a (s0 S r q) (AffineSpace.coord (E S r q) l)
    simp only [fn, AffineSpace.homOfVector_appTop_coord] at e1 e2 H ⊢
    rw [e1, e2, H, map_zero]

instance : IsClosedImmersion (s0 S r q) := by
  have : IsClosedImmersion (s0 S r q ≫ affineSpaceOptionProjection S r q) := by
    rw [AffineSpace.homOfVector_over]; infer_instance
  exact IsClosedImmersion.of_comp _ (affineSpaceOptionProjection S r q)

theorem zeroSchemeInclusion_comp_sections_eq : zc S n f h i ≫ s1 S n f h i = zc S n f h i ≫ s0 S r q := by
  rw [pullback.condition, snd_eq]

theorem chart_represents_chartFunctor : RepresentsChartSolutions n (zc S n f h i ≫ pE S r q) f h i (fun k ↦ fn (zc S n f h i) (AffineSpace.coord S (.inl k)))
    (fun a ↦ fn (zc S n f h i) (AffineSpace.coord S (.inr a))) := by
  have H := (eq_iff _).1 (zeroSchemeInclusion_comp_sections_eq (S := S) (n := n) (f := f) (h := h) (i := i))
  refine ⟨⟨?_, fun k ↦ ?_, fun a ↦ ?_⟩, ?_⟩
  · have := H none; simp only [dd, fn_sub, fn_one] at this; exact sub_eq_zero.1 this
  · have := H (some (.inl k)); simp only [dd, fn_sub, fn_mul, fn_comp] at this ⊢; exact sub_eq_zero.1 this
  · have := H (some (.inr a)); simp only [dd, fn_sub, fn_mul, fn_pow, fn_comp] at this ⊢; exact sub_eq_zero.1 this
  intro B g c v ⟨e1, e2, e3⟩
  set a0 := AffineSpace.homOfVector g (Sum.elim c v)
  have ha : ∀ l, fn a0 (AffineSpace.coord S l) = Sum.elim c v l := fun l ↦ by
    simp [fn, a0]
  have hp : fn a0 ∘ fn (pE S r q) = fn g := by
    funext x; rw [Function.comp_apply, ← fn_comp, AffineSpace.homOfVector_over]
  have H0 : a0 ≫ s1 S n f h i = a0 ≫ s0 S r q := by
    rw [eq_iff]
    rintro (_ | (k | a))
    · simp only [dd, fn_sub, fn_one, ha, Sum.elim_inl, e1, sub_self]
    · simp only [dd, fn_sub, fn_mul, ha, Sum.elim_inl]
      rw [← Function.comp_apply (f := fn a0), ← Function.comp_apply (f := fn a0) (g := fn (pE S r q)), hp, e2, sub_self]
    · simp only [dd, fn_sub, fn_mul, fn_pow, ha, Sum.elim_inr]
      rw [← Function.comp_apply (f := fn a0), ← Function.comp_apply (f := fn a0) (g := fn (pE S r q)), hp, e3, sub_self]
  refine ⟨pullback.lift a0 a0 H0, ⟨?_, fun k ↦ ?_, fun a ↦ ?_⟩, ?_⟩
  · rw [← Category.assoc, pullback.lift_fst]; exact AffineSpace.homOfVector_over _ _
  · rw [← fn_comp, pullback.lift_fst, ha]; rfl
  · rw [← fn_comp, pullback.lift_fst, ha]; rfl
  · rintro b ⟨b1, b2, b3⟩
    have hb : b ≫ zc S n f h i = a0 := by
      refine AffineSpace.hom_ext (by rw [Category.assoc, b1, AffineSpace.homOfVector_over]) fun l ↦ ?_
      change fn (b ≫ zc S n f h i) _ = fn a0 _
      rw [ha, fn_comp]
      rcases l with k | a
      · exact b2 k
      · exact b3 a
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hb]
    · rw [pullback.lift_snd, snd_eq, hb]

instance : IsClosedImmersion (zc S n f h i) := by dsimp [zc]; infer_instance

theorem isAffineHom_and_locallyOfFiniteType_chart : IsAffineHom (zc S n f h i ≫ pE S r q) ∧ LocallyOfFiniteType (zc S n f h i ≫ pE S r q) := by
  exact ⟨inferInstance, inferInstance⟩

end BlowupChartZeroScheme
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace BlowupChartGluing
open FunctionPullbackUnits BlowupRelationFamilies
variable {S : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} (F : Fam S r q n f h)

abbrev U (i k : Fin r) : (F.A i).Opens := (F.A i).basicOpen (F.c i k)

theorem unit_U (i k : Fin r) : IsUnit (fn (U F i k).ι (F.c i k)) :=
  (isUnit_fn _ _).2 fun x ↦ by
    have := Set.mem_range_self (f := (U F i k).ι) x; rwa [Scheme.Opens.range_ι] at this

def liftToOverlap {B : SmallScheme₂} {i k : Fin r} (b : B ⟶ F.A i) (hb : IsUnit (fn b (F.c i k))) : B ⟶ (U F i k).toScheme :=
  IsOpenImmersion.lift (U F i k).ι b (by
    rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; exact (isUnit_fn b _).1 hb x)

@[simp] theorem liftU_ι {B : SmallScheme₂} {i k : Fin r} (b : B ⟶ F.A i) (hb : IsUnit (fn b (F.c i k))) :
    liftToOverlap F b hb ≫ (U F i k).ι = b := IsOpenImmersion.lift_fac _ _ _

theorem exists_gluingRelation_overlap (i k : Fin r) : ∃ b, F.GluingRelation i k (U F i k).ι b := Fam.exists_gluingRelation_of_isUnit _ (unit_U F i k)
def bb (i k : Fin r) : (U F i k).toScheme ⟶ F.A k := (exists_gluingRelation_overlap F i k).choose
theorem rl_iota_bb (i k : Fin r) : F.GluingRelation i k (U F i k).ι (bb F i k) := (exists_gluingRelation_overlap F i k).choose_spec

def tt (i k : Fin r) : (U F i k).toScheme ⟶ (U F k i).toScheme :=
  liftToOverlap F (bb F i k) (Fam.gluingRelation_isUnit (Fam.gluingRelation_symm (rl_iota_bb F i k)))
@[simp] theorem tt_ι (i k : Fin r) : tt F i k ≫ (U F k i).ι = bb F i k := liftU_ι _ _ _
theorem gluingRelation_transition (i k : Fin r) : F.GluingRelation i k (U F i k).ι (tt F i k ≫ (U F k i).ι) := by
  rw [tt_ι]; exact rl_iota_bb F i k

theorem rl_pullback_fst_snd_transition (i j k : Fin r) : F.GluingRelation j k (pullback.fst (U F i j).ι (U F i k).ι ≫ tt F i j ≫ (U F j i).ι)
    (pullback.snd (U F i j).ι (U F i k).ι ≫ tt F i k ≫ (U F k i).ι) := by
  have h1 := Fam.gluingRelation_precomp (gluingRelation_transition F i j) (pullback.fst (U F i j).ι (U F i k).ι)
  have h2 := Fam.gluingRelation_precomp (gluingRelation_transition F i k) (pullback.snd (U F i j).ι (U F i k).ι)
  rw [← pullback.condition] at h2
  exact Fam.gluingRelation_trans (Fam.gluingRelation_symm h1) h2

def tp (i j k : Fin r) : pullback (U F i j).ι (U F i k).ι ⟶ pullback (U F j k).ι (U F j i).ι :=
  pullback.lift (liftToOverlap F _ (Fam.gluingRelation_isUnit (rl_pullback_fst_snd_transition F i j k))) (pullback.fst _ _ ≫ tt F i j)
    (by rw [liftU_ι, Category.assoc])

abbrev α (i j k : Fin r) : pullback (U F i j).ι (U F i k).ι ⟶ F.A i := pullback.fst _ _ ≫ (U F i j).ι

theorem tp_comp_alpha (i j k : Fin r) : tp F i j k ≫ α F j k i = pullback.fst _ _ ≫ tt F i j ≫ (U F j i).ι := by
  rw [α, ← Category.assoc, tp, pullback.lift_fst, liftU_ι]

theorem rl_alpha_tp_comp_alpha (i j k : Fin r) : F.GluingRelation i j (α F i j k) (tp F i j k ≫ α F j k i) := by
  rw [tp_comp_alpha]; exact Fam.gluingRelation_precomp (gluingRelation_transition F i j) _

theorem cocycle (i j k : Fin r) : tp F i j k ≫ tp F j k i ≫ tp F k i j = 𝟙 _ := by
  rw [← cancel_mono (α F i j k), Category.id_comp]
  have R1 := rl_alpha_tp_comp_alpha F i j k
  have R2 := Fam.gluingRelation_precomp (rl_alpha_tp_comp_alpha F j k i) (tp F i j k)
  have R3 := Fam.gluingRelation_precomp (rl_alpha_tp_comp_alpha F k i j) (tp F i j k ≫ tp F j k i)
  simp only [Category.assoc] at R2 R3
  have := Fam.gluingRelation_trans (Fam.gluingRelation_trans R1 R2) R3
  exact (Fam.gluingRelation_unique (Fam.gluingRelation_refl i (α F i j k)) this).symm

theorem t_id (i : Fin r) : tt F i i = 𝟙 _ := by
  rw [← cancel_mono (U F i i).ι, tt_ι, Category.id_comp]
  exact (Fam.gluingRelation_unique (Fam.gluingRelation_refl i (U F i i).ι) (rl_iota_bb F i i)).symm

theorem f_id (i : Fin r) : IsIso (U F i i).ι := by
  have hs : Function.Surjective (U F i i).ι := by
    rw [← Set.range_eq_univ, Scheme.Opens.range_ι]
    ext x; simp [U, (F.rp i).1.1]
  exact (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, ⟨hs⟩⟩

def gd : Scheme.GlueData where
  J := Fin r
  U := F.A
  V := fun p ↦ (U F p.1 p.2).toScheme
  f := fun i k ↦ (U F i k).ι
  f_id := f_id F
  t := tt F
  t_id := t_id F
  t' := tp F
  t_fac := fun i j k ↦ pullback.lift_snd _ _ _
  cocycle := cocycle F
  f_open := fun _ _ ↦ inferInstance
end BlowupChartGluing
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace NaiveBlowupExistence
open FunctionPullbackUnits BlowupRelationFamilies BlowupChartGluing
variable {S : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} (F : Fam S r q n f h)

abbrev jg (i : Fin r) : F.A i ⟶ (gd F).glued := (gd F).ι i

theorem gluingRelation_of_comp_glue_eq {B : SmallScheme₂} {i k : Fin r} (a : B ⟶ F.A i) (b : B ⟶ F.A k) (e : a ≫ jg F i = b ≫ jg F k) :
    F.GluingRelation i k a b := by
  obtain ⟨l, h1, h2⟩ : ∃ l : B ⟶ (U F i k).toScheme, l ≫ (U F i k).ι = a ∧ l ≫ tt F i k ≫ (U F k i).ι = b :=
    ⟨PullbackCone.IsLimit.lift ((gd F).vPullbackConeIsLimit i k) a b e,
      PullbackCone.IsLimit.lift_fst _ _ _ _, PullbackCone.IsLimit.lift_snd _ _ _ _⟩
  subst h1 h2
  exact Fam.gluingRelation_precomp (gluingRelation_transition F i k) l

theorem comp_glue_eq_of_gluingRelation {B : SmallScheme₂} {i k : Fin r} (a : B ⟶ F.A i) (b : B ⟶ F.A k) (H : F.GluingRelation i k a b) :
    a ≫ jg F i = b ≫ jg F k := by
  have hl := liftU_ι F a (Fam.gluingRelation_isUnit H)
  have H2 := Fam.gluingRelation_precomp (gluingRelation_transition F i k) (liftToOverlap F a (Fam.gluingRelation_isUnit H))
  rw [hl] at H2
  have eb := Fam.gluingRelation_unique H H2
  have gc : tt F i k ≫ (U F k i).ι ≫ jg F k = (U F i k).ι ≫ jg F i := (gd F).glue_condition i k
  calc a ≫ jg F i = liftToOverlap F a (Fam.gluingRelation_isUnit H) ≫ ((U F i k).ι ≫ jg F i) := by rw [← Category.assoc, hl]
    _ = liftToOverlap F a (Fam.gluingRelation_isUnit H) ≫ (tt F i k ≫ (U F k i).ι ≫ jg F k) := by rw [gc]
    _ = b ≫ jg F k := by conv_rhs => rw [eb]
                         simp only [Category.assoc]

theorem ov (i k : Fin r) (x : F.A i) : jg F i x ∈ Set.range (jg F k) ↔ x ∈ (F.A i).basicOpen (F.c i k) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, -⟩ := ((gd F).ι_eq_iff i k x y).1 hy.symm
    have hz' : (U F i k).ι z = x := hz
    rw [← hz']
    have := Set.mem_range_self (f := (U F i k).ι) z
    rw [Scheme.Opens.range_ι] at this
    exact this
  · intro hx
    obtain ⟨z, rfl⟩ : x ∈ Set.range (U F i k).ι := by rw [Scheme.Opens.range_ι]; exact hx
    refine ⟨(tt F i k ≫ (U F k i).ι) z, ?_⟩
    have gc : tt F i k ≫ (U F k i).ι ≫ jg F k = (U F i k).ι ≫ jg F i := (gd F).glue_condition i k
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, gc]

def pg : (gd F).glued ⟶ S :=
  (gd F).openCover.glueMorphisms F.p fun i k ↦ (gluingRelation_of_comp_glue_eq F _ _ (by exact pullback.condition)).1

theorem jg_comp_pg (i : Fin r) : jg F i ≫ pg F = F.p i :=
  Scheme.Cover.ι_glueMorphisms (gd F).openCover F.p _ i

def ch : Ch (gd F).glued r q n where
  A := F.A
  j := jg F
  op := fun i ↦ (gd F).ι_isOpenImmersion i
  cov := fun x ↦ by obtain ⟨i, y, rfl⟩ := (gd F).ι_jointly_surjective x; exact ⟨i, y, rfl⟩
  c := F.c
  v := F.v
  one := fun i ↦ (F.rp i).1.1
  ov := ov F
  rel := fun i k B a b e ↦ (gluingRelation_of_comp_glue_eq F a b e).2

theorem isW : (ch F).IsUniversalBlowup (pg F) f h := by
  refine ⟨fun i ↦ ?_, fun i B g c v E ↦ ?_⟩
  · change ChartEquations n (jg F i ≫ pg F) f h i (F.c i) (F.v i)
    rw [jg_comp_pg]; exact (F.rp i).1
  · change ∃! a : B ⟶ F.A i, a ≫ jg F i ≫ pg F = g ∧ (∀ k, fn a (F.c i k) = c k) ∧ ∀ e, fn a (F.v i e) = v e
    rw [jg_comp_pg]; exact (F.rp i).2 B g c v E

def standardChartFamily (S : SmallScheme₂) (r q n : ℕ) (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) : Fam S r q n f h where
  A := fun i ↦ BlowupChartZeroScheme.BlowupChart₂ S n f h i
  p := fun i ↦ BlowupChartZeroScheme.zc S n f h i ≫ BlowupChartZeroScheme.pE S r q
  c := fun i k ↦ fn (BlowupChartZeroScheme.zc S n f h i) (AffineSpace.coord S (.inl k))
  v := fun i a ↦ fn (BlowupChartZeroScheme.zc S n f h i) (AffineSpace.coord S (.inr a))
  rp := fun _ ↦ BlowupChartZeroScheme.chart_represents_chartFunctor

theorem ex (S : SmallScheme₂) {r q : ℕ} (n : ℕ) (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) :
    ∃ (W : SmallScheme₂) (p : W ⟶ S) (C : Ch W r q n), C.IsUniversalBlowup p f h :=
  ⟨_, _, _, isW (standardChartFamily S r q n f h)⟩
end NaiveBlowupExistence
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace BlowupUniversalProperty₂
open FunctionPullbackUnits BlowupRelationFamilies
variable {S W T : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S}

def famOf (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) : Fam S r q n f h where
  A := C.A
  p := fun i ↦ C.j i ≫ p
  c := C.c
  v := C.v
  rp := fun i ↦ ⟨hW.1 i, hW.2 i⟩

theorem gluingRelation_iff_comp_chart_eq (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) {B : SmallScheme₂} {i k : Fin r} (a : B ⟶ C.A i) (b : B ⟶ C.A k) :
    (famOf C hW).GluingRelation i k a b ↔ a ≫ C.j i = b ≫ C.j k := by
  constructor
  · intro H
    have hr : Set.range (a ≫ C.j i) ⊆ Set.range (C.j k) := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Hom.comp_apply, C.ov]
      exact (isUnit_fn a _).1 (Fam.gluingRelation_isUnit H) x
    have H' : (famOf C hW).GluingRelation i k a (IsOpenImmersion.lift (C.j k) (a ≫ C.j i) hr : B ⟶ C.A k) := by
      have e := (IsOpenImmersion.lift_fac (C.j k) (a ≫ C.j i) hr).symm
      refine ⟨?_, (C.rel i k B a _ e).1, (C.rel i k B a _ e).2⟩
      change a ≫ C.j i ≫ p = IsOpenImmersion.lift (C.j k) (a ≫ C.j i) hr ≫ C.j k ≫ p
      rw [← Category.assoc, ← Category.assoc, IsOpenImmersion.lift_fac]
    rw [Fam.gluingRelation_unique H H', IsOpenImmersion.lift_fac]
  · intro e
    refine ⟨?_, (C.rel i k B a b e).1, (C.rel i k B a b e).2⟩
    change a ≫ C.j i ≫ p = b ≫ C.j k ≫ p
    rw [← Category.assoc, e, Category.assoc]

theorem glue_into (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) {I : Type} (A' : I → SmallScheme₂) (j' : ∀ i, A' i ⟶ T)
    [∀ i, IsOpenImmersion (j' i)] (cov : ∀ x, ∃ i, x ∈ Set.range (j' i)) (σ : I → Fin r)
    (c' : ∀ i, Fin r → Γ(A' i, ⊤)) (v' : ∀ i, Fin q → Γ(A' i, ⊤)) (g : T ⟶ S)
    (E : ∀ i, ChartEquations n (j' i ≫ g) f h (σ i) (c' i) (v' i))
    (rel : ∀ i k (B : SmallScheme₂) (a : B ⟶ A' i) (b : B ⟶ A' k), a ≫ j' i = b ≫ j' k →
      (∀ m, fn a (c' i m) = fn a (c' i (σ k)) * fn b (c' k m)) ∧
        ∀ e, fn a (v' i e) = fn a (c' i (σ k)) ^ n * fn b (v' k e)) :
    ∃ (t : T ⟶ W) (a : ∀ i, A' i ⟶ C.A (σ i)), t ≫ p = g ∧ ∀ i, a i ≫ C.j (σ i) = j' i ≫ t ∧
      (∀ k, fn (a i) (C.c (σ i) k) = c' i k) ∧ ∀ e, fn (a i) (C.v (σ i) e) = v' i e := by
  choose a ha _ using fun i ↦ hW.2 (σ i) (A' i) (j' i ≫ g) (c' i) (v' i) (E i)
  let 𝒰 : T.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) I A' j'
    (fun x ↦ by obtain ⟨i, y, hy⟩ := cov x; exact ⟨i, y, hy⟩) inferInstance
  have compat : ∀ i k, pullback.fst (j' i) (j' k) ≫ a i ≫ C.j (σ i) = pullback.snd (j' i) (j' k) ≫ a k ≫ C.j (σ k) := by
    intro i k
    rw [← Category.assoc, ← Category.assoc, ← gluingRelation_iff_comp_chart_eq C hW]
    have R := rel i k _ _ _ pullback.condition
    refine ⟨?_, fun m ↦ ?_, fun e ↦ ?_⟩
    · change (pullback.fst (j' i) (j' k) ≫ a i) ≫ C.j (σ i) ≫ p = (pullback.snd (j' i) (j' k) ≫ a k) ≫ C.j (σ k) ≫ p
      simp only [Category.assoc]
      rw [(ha i).1, (ha k).1, ← Category.assoc, pullback.condition, Category.assoc]
    · change fn (_ ≫ a i) (C.c (σ i) m) = fn (_ ≫ a i) (C.c (σ i) (σ k)) * fn (_ ≫ a k) (C.c (σ k) m)
      simp only [fn_comp, (ha i).2.1, (ha k).2.1]
      exact R.1 m
    · change fn (_ ≫ a i) (C.v (σ i) e) = fn (_ ≫ a i) (C.c (σ i) (σ k)) ^ n * fn (_ ≫ a k) (C.v (σ k) e)
      simp only [fn_comp, (ha i).2.1, (ha i).2.2, (ha k).2.2]
      exact R.2 e
  let t := 𝒰.glueMorphisms (fun i ↦ a i ≫ C.j (σ i)) compat
  have ht : ∀ i, j' i ≫ t = a i ≫ C.j (σ i) := fun i ↦ Scheme.Cover.ι_glueMorphisms 𝒰 _ compat i
  refine ⟨t, a, ?_, fun i ↦ ⟨(ht i).symm, (ha i).2.1, (ha i).2.2⟩⟩
  refine Scheme.Cover.hom_ext 𝒰 _ _ fun (i : I) ↦ ?_
  change j' i ≫ t ≫ p = j' i ≫ g
  rw [← Category.assoc, ht, Category.assoc, (ha i).1]

theorem isPullback_into (C : Ch W r q n) {I : Type} {A' : I → SmallScheme₂} {j' : ∀ i, A' i ⟶ T}
    [∀ i, IsOpenImmersion (j' i)] (cov : ∀ x, ∃ i, x ∈ Set.range (j' i)) {σ : I → Fin r}
    {c' : ∀ i, Fin r → Γ(A' i, ⊤)} (ov' : ∀ i k x, j' k x ∈ Set.range (j' i) ↔ x ∈ (A' k).basicOpen (c' k (σ i)))
    (t : T ⟶ W) (a : ∀ i, A' i ⟶ C.A (σ i)) (ha : ∀ i, a i ≫ C.j (σ i) = j' i ≫ t)
    (hc : ∀ i k, fn (a i) (C.c (σ i) k) = c' i k) (i : I) : IsPullback (a i) (j' i) (C.j (σ i)) t := by
  refine IsOpenImmersion.isPullback _ _ _ _ (ha i).symm ?_
  ext x
  obtain ⟨k, y, rfl⟩ := cov x
  change (j' k ≫ t) y ∈ Set.range (C.j (σ i)) ↔ j' k y ∈ Set.range (j' i)
  rw [← ha k, Scheme.Hom.comp_apply, C.ov, ov', ← hc k, basicOpen_fn]
  rfl
end BlowupUniversalProperty₂
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace BlowupFunctoriality
open FunctionPullbackUnits BlowupRelationFamilies BlowupUniversalProperty₂

theorem map {S W T : SmallScheme₂} {r q n m : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S} {p' : T ⟶ S}
    (C : Ch W r q n) (C' : Ch T r q m) (hnm : n ≤ m) (hW : C.IsUniversalBlowup p f h) (hs : C'.Sol p' f h) :
    ∃ t : T ⟶ W, t ≫ p = p' ∧ C'.Tr C p' f t := by
  have E : ∀ i, ChartEquations n (C'.j i ≫ p') f h i (C'.c i) (fun e ↦ fn (C'.j i ≫ p') (f i) ^ (m - n) * C'.v i e) := by
    intro i
    obtain ⟨e1, e2, e3⟩ := hs i
    refine ⟨e1, e2, fun a ↦ ?_⟩
    rw [← e3 a, mul_assoc, mul_comm (C'.v i a), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm, mul_comm]
  have R : ∀ (i k : Fin r) (B : SmallScheme₂) (a : B ⟶ C'.A i) (b : B ⟶ C'.A k), a ≫ C'.j i = b ≫ C'.j k →
      (∀ l, fn a (C'.c i l) = fn a (C'.c i (id k)) * fn b (C'.c k l)) ∧
      ∀ l, fn a (fn (C'.j i ≫ p') (f i) ^ (m - n) * C'.v i l) =
        fn a (C'.c i (id k)) ^ n * fn b (fn (C'.j k ≫ p') (f k) ^ (m - n) * C'.v k l) := by
    intro i k B a b e
    obtain ⟨R1, R2⟩ := C'.rel i k B a b e
    refine ⟨R1, fun l ↦ ?_⟩
    have E := (chartEquations_pullback (hs i) a).2.1 k
    have hk : fn (a ≫ C'.j i ≫ p') (f k) = fn (b ≫ C'.j k ≫ p') (f k) := by
      rw [← Category.assoc, e, Category.assoc]
    simp only [fn_comp, fn_mul, fn_pow, id] at E hk ⊢
    rw [R2 l, ← hk, ← E, mul_pow]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [Nat.add_sub_cancel_left, pow_add]
    ring
  obtain ⟨t, a, ht, ha⟩ := glue_into C hW C'.A C'.j C'.cov id C'.c
    (fun i e ↦ fn (C'.j i ≫ p') (f i) ^ (m - n) * C'.v i e) p' E R
  exact ⟨t, ht, fun i ↦ ⟨a i, isPullback_into C C'.cov (fun i k x ↦ C'.ov k i x) t a (fun i ↦ (ha i).1)
      (fun i k ↦ (ha i).2.1 k) i, (ha i).2.1, (ha i).2.2⟩⟩
end BlowupFunctoriality
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory HomogeneousLocalization
noncomputable section
namespace EtaleDuality
namespace ProjStandardCharts
open FunctionPullbackUnits
attribute [local instance] MvPolynomial.gradedAlgebra

theorem fn_specMap {R S : CommRingCat} (f : R ⟶ S) (x : R) :
    fn (Spec.map f) ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  rw [fn, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

theorem fn_toSpecΓ {B : SmallScheme₂} {A : Type} [CommRing A] (φ : A →+* Γ(B, ⊤)) (y : A) :
    fn (B.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) ((Scheme.ΓSpecIso (.of A)).inv y) = φ y := by
  rw [fn_comp, fn_specMap]
  change (B.toSpecΓ.appTop) _ = _
  rw [Scheme.toSpecΓ_appTop]
  exact (Scheme.ΓSpecIso Γ(B, ⊤)).inv_hom_id_apply (φ y)

theorem hom_spec_ext_of_sections {B : SmallScheme₂} {R : Type} [CommRing R] {u v : B ⟶ Sp R}
    (H : ∀ r : R, fn u ((Scheme.ΓSpecIso (.of R)).inv r) = fn v ((Scheme.ΓSpecIso (.of R)).inv r)) : u = v := by
  refine ext_of_isAffine ?_
  ext x
  obtain ⟨r, rfl⟩ : ∃ r, (Scheme.ΓSpecIso (.of R)).inv r = x := ⟨(Scheme.ΓSpecIso (.of R)).hom x, by simp⟩
  exact H r

variable (R : Type) [CommRing R] (M : ℕ)
abbrev HomogeneousCoordinateGrading := MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R
abbrev chj (i : Fin (M + 1)) : Sp (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i)) ⟶ Proj (HomogeneousCoordinateGrading R M) :=
  Proj.awayι (HomogeneousCoordinateGrading R M) (MvPolynomial.X i) (ProjSpace.X_mem_one R M i) one_pos
abbrev cr (i k : Fin (M + 1)) : Γ(Sp (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i)), ⊤) :=
  (Scheme.ΓSpecIso _).inv (ProjSpace.ratio R M i k)

theorem ratio_mul (i k m : Fin (M + 1)) :
    awayMap (HomogeneousCoordinateGrading R M) (ProjSpace.X_mem_one R M k) (x := MvPolynomial.X i * MvPolynomial.X k) rfl (ProjSpace.ratio R M i m) =
      awayMap (HomogeneousCoordinateGrading R M) (ProjSpace.X_mem_one R M k) (x := MvPolynomial.X i * MvPolynomial.X k) rfl (ProjSpace.ratio R M i k) *
      awayMap (HomogeneousCoordinateGrading R M) (ProjSpace.X_mem_one R M i) (x := MvPolynomial.X i * MvPolynomial.X k) (mul_comm _ _)
        (ProjSpace.ratio R M k m) := by
  rw [ProjSpace.ratio, ProjSpace.ratio, ProjSpace.ratio, awayMap_mk, awayMap_mk, awayMap_mk]
  apply val_injective
  rw [val_mul, Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by push_cast; ring⟩

theorem ov (i k : Fin (M + 1)) (x : Sp (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i))) :
    chj R M i x ∈ Set.range (chj R M k) ↔ x ∈ (Sp _).basicOpen (cr R M i k) := by
  have e1 : Set.range (chj R M k) = (Proj.basicOpen (HomogeneousCoordinateGrading R M) (MvPolynomial.X k) : Set _) := by
    rw [← Proj.opensRange_awayι _ _ (ProjSpace.X_mem_one R M k) one_pos]; rfl
  have e2 : Away.isLocalizationElem (ProjSpace.X_mem_one R M i) (ProjSpace.X_mem_one R M k) =
      ProjSpace.ratio R M i k := by
    apply val_injective; simp [ProjSpace.ratio, Away.val_mk]
  rw [e1, basicOpen_eq_of_affine]
  change x ∈ (chj R M i ⁻¹ᵁ Proj.basicOpen (HomogeneousCoordinateGrading R M) (MvPolynomial.X k)) ↔ _
  rw [Proj.awayι_preimage_basicOpen _ (ProjSpace.X_mem_one R M i) one_pos (ProjSpace.X_mem_one R M k) one_pos, e2]

theorem rel (i k : Fin (M + 1)) (B : SmallScheme₂) (a : B ⟶ Sp (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i)))
    (b : B ⟶ Sp (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X k))) (e : a ≫ chj R M i = b ≫ chj R M k) (m : Fin (M + 1)) :
    fn a (cr R M i m) = fn a (cr R M i k) * fn b (cr R M k m) := by
  let Φ := Proj.pullbackAwayιIso (HomogeneousCoordinateGrading R M) (ProjSpace.X_mem_one R M i) one_pos (ProjSpace.X_mem_one R M k) one_pos
    (x := (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial (Fin (M + 1)) R)) rfl
  let l := pullback.lift a b e ≫ Φ.hom
  have ha : a = l ≫ Spec.map (CommRingCat.ofHom (awayMap (HomogeneousCoordinateGrading R M) (ProjSpace.X_mem_one R M k)
      (x := (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial (Fin (M + 1)) R)) rfl)) := by
    simp [l, Φ]; exact (pullback.lift_fst _ _ _).symm
  have hb : b = l ≫ Spec.map (CommRingCat.ofHom (awayMap (HomogeneousCoordinateGrading R M) (ProjSpace.X_mem_one R M i)
      (x := (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial (Fin (M + 1)) R)) (mul_comm _ _))) := by
    simp [l, Φ]; exact (pullback.lift_snd _ _ _).symm
  rw [ha, hb, fn_comp l, fn_comp l, fn_comp l, fn_specMap, fn_specMap, fn_specMap, ← fn_mul, ← map_mul]
  congr 2
  exact ratio_mul R M i k m
end ProjStandardCharts
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace AffineBlowupGenerators
open FunctionPullbackUnits BlowupRelationFamilies ProjStandardCharts
variable {S : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)}

theorem fn_isoSpec_inv [IsAffine S] (y : Γ(S, ⊤)) : fn S.isoSpec.inv y = (Scheme.ΓSpecIso Γ(S, ⊤)).inv y := by
  have h1 : fn S.isoSpec.hom ((Scheme.ΓSpecIso Γ(S, ⊤)).inv y) = y := by
    rw [Scheme.isoSpec_hom]
    change (S.toSpecΓ.appTop) _ = _
    rw [Scheme.toSpecΓ_appTop]
    exact (Scheme.ΓSpecIso Γ(S, ⊤)).inv_hom_id_apply y
  conv_lhs => rw [← h1]
  rw [← fn_comp, Iso.inv_hom_id, fn_id]

theorem gen [IsAffine S] {A : SmallScheme₂} {p : A ⟶ S} {i : Fin r} {c : Fin r → Γ(A, ⊤)} {v : Fin q → Γ(A, ⊤)}
    (H : RepresentsChartSolutions n p f h i c v) (x : Γ(A, ⊤)) :
    x ∈ Subring.closure (Set.range (fn p) ∪ Set.range c ∪ Set.range v) := by
  set Rs := Subring.closure (Set.range (fn p) ∪ Set.range c ∪ Set.range v)
  have mp : ∀ y, fn p y ∈ Rs := fun y ↦ Subring.subset_closure (Or.inl (Or.inl ⟨y, rfl⟩))
  have mc : ∀ k, c k ∈ Rs := fun k ↦ Subring.subset_closure (Or.inl (Or.inr ⟨k, rfl⟩))
  have mv : ∀ e, v e ∈ Rs := fun e ↦ Subring.subset_closure (Or.inr ⟨e, rfl⟩)
  let u : A ⟶ Sp Rs := A.toSpecΓ ≫ Spec.map (CommRingCat.ofHom Rs.subtype)
  have fu : ∀ y : Rs, fn u ((Scheme.ΓSpecIso (.of Rs)).inv y) = (y : Γ(A, ⊤)) := fun y ↦ fn_toSpecΓ Rs.subtype y
  let ψ : Γ(S, ⊤) →+* Rs := RingHom.codRestrict p.appTop.hom Rs mp
  let g0 : Sp Rs ⟶ S := Spec.map (CommRingCat.ofHom ψ) ≫ S.isoSpec.inv
  have fg : ∀ y, fn g0 y = (Scheme.ΓSpecIso (.of Rs)).inv (ψ y) := fun y ↦ by
    rw [fn_comp, fn_isoSpec_inv]
    exact fn_specMap (R := Γ(S, ⊤)) (S := .of Rs) (CommRingCat.ofHom ψ) y
  let gf' : Rs →+* Γ(Sp Rs, ⊤) := (Scheme.ΓSpecIso (.of Rs)).inv.hom
  have E : ChartEquations n g0 f h i (fun k ↦ gf' ⟨c k, mc k⟩) (fun e ↦ gf' ⟨v e, mv e⟩) := by
    obtain ⟨e1, e2, e3⟩ := H.1
    refine ⟨?_, fun k ↦ ?_, fun e ↦ ?_⟩
    · change gf' ⟨c i, mc i⟩ = 1
      rw [← map_one gf']; congr 1; exact Subtype.ext e1
    · rw [fg, fg]; change gf' _ * gf' _ = gf' _
      rw [← map_mul]; congr 1; exact Subtype.ext (e2 k)
    · rw [fg, fg]; change gf' _ * gf' _ ^ n = gf' _
      rw [← map_pow, ← map_mul]; congr 1; exact Subtype.ext (e3 e)
  obtain ⟨s, ⟨s1, s2, s3⟩, -⟩ := H.2 (Sp Rs) g0 _ _ E
  have hug : u ≫ g0 = p := by
    refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun y ↦ ?_))
    change fn (u ≫ g0) y = fn p y
    rw [fn_comp, fg, fu]
    rfl
  have hus : u ≫ s = 𝟙 A := by
    refine H.ext ?_ (fun k ↦ ?_) (fun e ↦ ?_)
    · rw [Category.assoc, s1, hug, Category.id_comp]
    · rw [fn_comp, s2, fn_id]; exact fu ⟨c k, mc k⟩
    · rw [fn_comp, s3, fn_id]; exact fu ⟨v e, mv e⟩
  have : x = fn u (fn s x) := by rw [← fn_comp, hus, fn_id]
  rw [this]
  obtain ⟨y, hy⟩ : ∃ y, (Scheme.ΓSpecIso (.of Rs)).inv y = fn s x :=
    ⟨(Scheme.ΓSpecIso (.of Rs)).hom (fn s x), (Scheme.ΓSpecIso (.of Rs)).hom_inv_id_apply (fn s x)⟩
  rw [← hy, fu]
  exact y.2
end AffineBlowupGenerators
end EtaleDuality
end
end
