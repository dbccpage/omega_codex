import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

variable (O) in
abbrev R0 (n : ℕ) : Type := MvPowerSeries (Fin (n + 1)) (ResidueField O)

variable (O) in
abbrev RootPowerSeriesRing (n : ℕ) : Type := MvPowerSeries (Fin (n + 1) × Fin (n + 1)) (R0 O n)

def kindOf (s : Seeds D) (m : ℕ) : 𝔾 p → ℤ_[p] := if m < 3 * D.N then s.γ' else s.γ

variable (O) in
def chr {τ : Type} (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) : MvPowerSeries τ (ResidueField O) :=
  PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)))

def TamePrimesSquareInput (s : Seeds D) (A : D.Cls) : Prop :=
  ∃ T : Finset D.K.Prime, (∀ v ∈ s.S.primes, ¬ Wild v → ∃ w ∈ T, w.place.prime s.F' = v.place.prime s.F') ∧
    (∀ w ∈ T, ¬ Wild w ∧ w.place.prime s.F' ⊆ s.S.set ∪ A.set ∧ w.place.prime s.F' ⊆ D.all.set) ∧ (T : Set D.K.Prime).InjOn (·.place.prime s.F') ∧
    ∃ γ : D.K.Prime → 𝔾 p → ℤ_[p], (∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v)) ∧
      (Matrix.of fun v w : T => γ v.1 (tau w.1)).det ≠ 0

variable (D) in
def mix (a n : ℕ) : R0 O n :=
  ∏ y : Fin (n + 1), if 3 * D.N ≤ a + y.1 then MvPowerSeries.X y * ∏ y' : Fin (n + 1),
    (if 3 * D.N ≤ a + y'.1 ∧ y < y' then MvPowerSeries.X y - MvPowerSeries.X y' else 1) else 1

variable (D) in
def fv (a n M : ℕ) (x : Fin (n + 1)) : R0 O n :=
  if 3 * D.N ≤ a + n ∧ a + x.1 < 3 * D.N then MvPowerSeries.X x * mix (O := O) D a n ^ M else MvPowerSeries.X x

variable (O) in
structure IsRootPre (s : Seeds D) (A : D.Cls) (a n : ℕ) {R' : Type} [CommRing R'] [Algebra O R'] [Algebra (R0 O n) R']
    (P : Pl D Unit n R') : Prop where
  inj : Function.Injective (algebraMap (R0 O n) R')
  ev : ∀ i, P.hom O (Ser.X O i) = P.co i
  l : P.l () = 0
  t : P.t = 0
  chars : ∃ M, (∀ g ∈ D.F ⊓ D.E.E, ∀ x, P.r g x x = algebraMap (R0 O n) R' (chr O (kindOf s (a + x.1) g) (fv D a n M x))) ∧
    ∀ v g i, P.δ v g i = algebraMap (R0 O n) R' (chr O (kindOf s (a + i.1) g.1.1) (fv D a n M i))
  sol : ∃ S : A.Level, parallelDiagonalIdeal O (disc n) (quiet D (a + n)) S.1 ≤ RingHom.ker (P.hom O)
  cls : ∀ x y, x ≠ y → ∀ c : FractionRing R', ∃ g ∈ D.Γ,
    algebraMap R' (FractionRing R') (P.r g x y) ≠ c * algebraMap R' (FractionRing R') (P.r g x x - P.r g y y)

structure Pre (s : Seeds D) (A : D.Cls) (P : ∀ a n, Pl D Unit n (RootPowerSeriesRing O n)) : Prop where
  pt : ∀ a n, IsRootPre O s A a n (P a n)
  small : ∀ a n i, MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff ((P a n).co i)) = 0
  charts : ∀ a n v i, ∃ e : R0 O n, (P a n).η v i = MvPowerSeries.C e
  sub : ∀ a n c k, c + k ≤ n → ∃ φ : RootPowerSeriesRing O k →ₐ[O] RootPowerSeriesRing O n, Function.Injective φ ∧ (P a n).along (sh c) = (P (a + c) k).map φ
  symm : ∀ n < 3 * D.N, ∀ k (e : Fin (k + 1) ↪ Fin (n + 1)), ∃ φ : RootPowerSeriesRing O k →ₐ[O] RootPowerSeriesRing O n, Function.Injective φ ∧
    (P 0 n).along e = (P 0 k).map φ

structure IsRootPt (s : Seeds D) (A : D.Cls) (a n : ℕ) (P : Pl D Unit n (RootPowerSeriesRing O n)) : Prop where
  ev : ∀ i, P.hom O (Ser.X O i) = P.co i
  small : ∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff (P.co i)) = 0
  l : P.l () = 0
  t : P.t = 0
  chars : ∃ f : Fin (n + 1) → R0 O n, (∀ x, MvPowerSeries.constantCoeff (f x) = 0 ∧ f x ≠ 0) ∧
    (∀ g ∈ D.F ⊓ D.E.E, ∀ x, P.r g x x = MvPowerSeries.C (chr O (kindOf s (a + x.1) g) (f x))) ∧
    ∀ v g i, P.δ v g i = MvPowerSeries.C (chr O (kindOf s (a + i.1) g.1.1) (f i))
  charts : ∀ v i, ∃ e : R0 O n, P.η v i = MvPowerSeries.C e
  base : IsPBase (disc n) A (RingHom.ker (P.hom O)) (quiet D (a + n))
  pre : IsRootPre O s A a n P

structure Fam (s : Seeds D) (A : D.Cls) (P : ∀ a n, Pl D Unit n (RootPowerSeriesRing O n)) : Prop where
  pt : ∀ a n, IsRootPt s A a n (P a n)
  sub : ∀ a n c k, c + k ≤ n →
    (RingHom.ker ((P a n).hom O)).comap (((uP O D Unit n).along (sh c)).hom O) = RingHom.ker ((P (a + c) k).hom O)
  symm : ∀ n < 3 * D.N, ∀ k (e : Fin (k + 1) ↪ Fin (n + 1)),
    (RingHom.ker ((P 0 n).hom O)).comap (((uP O D Unit n).along e).hom O) = RingHom.ker ((P 0 k).hom O)

variable (O) in
structure IsSumPt (s : Seeds D) {n : ℕ} (Φ : PlainUniversalRing O D Unit n →ₐ[O] PowerSeries (ResidueField O)) : Prop where
  loc : IsLocalHom Φ
  t : ∀ j, ((uP O D Unit n).map Φ).t j = .X
  l : ((uP O D Unit n).map Φ).l () = 0
  j : ∀ v i, (((uP O D Unit n).map Φ).j (base D v)).y i i = 1
  r : ∀ g ∈ D.k, ∀ i, ((uP O D Unit n).map Φ).r g i i =
    (PowerSeries.binomialSeries ℤ_[p] (p ^ i.1 * s.γ₁ g)).map ((residue O).comp (padicIntHom p O))

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

variable {R : Type} [CommRing R] {n : ℕ}

def rE (χ : Fin (n + 1) → 𝔾 p → R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (g : 𝔾 p) : Mat n R :=
  .of fun x y => if x = y then χ x g else if x < y then E x y g
    else -(E y x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ x g * χ y g)

variable (D) in
def mkR (χ : Fin (n + 1) → 𝔾 p → R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (g : 𝔾 p) : Mat n R :=
  if g ∈ D.F then (if g ∈ D.E.E then rE χ E g else rE χ E (g * (complexConjugation p)⁻¹)) else 1

def frm (z : Fin (n + 1) → Fin (n + 1) → R) : Mat n R := .of fun x y => if x = y then 1 else z x y

variable (D) in
def mkPt (χ : Fin (n + 1) → 𝔾 p → R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (η : TamePrime D.K → Fin (n + 1) → R)
    (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R) (t : Fin n → R) : Pl D Unit n R where
  w := 0
  δ v g i := χ i g.1.1
  t := t
  c v g := ⟨.diagonal fun i => χ i g.1.1, 0⟩
  x g := ⟨mkR D χ E g.1, 0⟩
  η := η
  j v := ⟨scaledMul (disc n) t (fun _ => 0) (mkR D χ E (carry D v))
    (star D (disc n) t (fun _ => 0) (carry D v) (frm (z (base D v)))), 0⟩
  l _ := 0
  r := mkR D χ E

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

def kb (s : Seeds D) (k : Bool) : 𝔾 p → ℤ_[p] := if k then s.γ' else s.γ

variable (O) in
def cU (s : Seeds D) (k : Bool) (g : 𝔾 p) : MvPowerSeries (Fin 2) (ResidueField O) := chr O (kb s k g) (MvPowerSeries.X 0)

variable (O) in
def cV (s : Seeds D) (k : Bool) (g : 𝔾 p) : MvPowerSeries (Fin 2) (ResidueField O) := chr O (kb s k g) (MvPowerSeries.X 1)

def sub2 {n : ℕ} (u v : R0 O n) (F : MvPowerSeries (Fin 2) (ResidueField O)) : R0 O n :=
  MvPowerSeries.subst (fun i : Fin 2 => if i = 0 then u else v) F

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

variable (O) in
abbrev FirstStepSeriesRing (n : ℕ) (T : Finset D.K.Prime) : Type := MvPowerSeries (Option (Fin (n + 1) × T)) (R0 O n)

variable (O) in
def oneAddPadicPow {τ S : Type} [CommRing S] [Algebra (ResidueField O) S] (c : ℤ_[p]) (f : MvPowerSeries τ S) : MvPowerSeries τ S :=
  PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)))

def deformedCharacter (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (x : Fin (n + 1)) (g : 𝔾 p) : FirstStepSeriesRing O n T :=
  MvPowerSeries.C (chr O (kindOf s (a + x.1) g) (f x)) *
    (oneAddPadicPow O ((p : ℤ_[p]) ^ x.1 * s.γ₁ g) (MvPowerSeries.X none) * ∏ v : T, oneAddPadicPow O (γ v.1 g) (MvPowerSeries.X (some (x, v))))

end ArtinAllFieldsProofs.GrowthAtP
end
end
