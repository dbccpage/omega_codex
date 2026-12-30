import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Pair
open ArtinGalois.Aut
abbrev Dat (F : Type) [Field F] [NumberField F] : Type := RamanujanSelberg.Pl F → ℕ → ℂ
def ps (a : Multiset ℂ) (m : ℕ) : ℂ := (a.map (· ^ m)).sum
section one
variable {F : Type} [Field F] [NumberField F]
def sat {n : ℕ} (φ : RamanujanSelberg.G F n → ℂ) (v : RamanujanSelberg.Pl F) : Multiset ℂ :=
  if h : ∃ a, RamanujanSelberg.Sat v φ a then h.choose else 0
def cuspFormDatum (f : RamanujanSelberg.Form F) : Dat F := fun v m => ps (sat f.φ v) m
def isobaricSumDatum (S : RamanujanSelberg.RealIsobaricSum F) : Dat F := fun v m => ∑ i, ((RamanujanSelberg.q v ^ (-(S.x i * m)) : ℝ) : ℂ) * cuspFormDatum (S.f i) v m
def EqAtAlmostAllPlaces (a a' : Dat F) : Prop := ∀ᶠ v in cofinite, ∀ m, 0 < m → a v m = a' v m
def term (a a' : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) : ℂ :=
  a p.1 (p.2 + 1) * star (a' p.1 (p.2 + 1)) / ((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 + z)))
def Z (a a' : Dat F) (z : ℂ) : ℂ := ∑' p, term a a' z p
def Conv (a : Dat F) : Prop := ∀ x : ℝ, 0 < x → Summable fun p => ‖term a a x p‖
def Pair (a a' : Dat F) (c : ℂ) : Prop := Conv a ∧ Conv a' ∧
  Tendsto (fun x : ℝ => Z a a' x / (Real.log (1 / x) : ℂ)) (𝓝[>] 0) (𝓝 c)
def Cont (a a' : Dat F) (G : ℂ → ℂ) : Prop := (∃ U : Set ℂ, IsOpen U ∧ {z | 0 ≤ z.re} ⊆ U ∧ MeromorphicOn G U) ∧
  ∀ z : ℂ, 0 < z.re → G z = Complex.exp (Z a a' z)
def Bd (ϑ : ℝ) (a : Dat F) : Prop := ∃ C : ℝ, ∀ v m, 0 < m → ‖a v m‖ ≤ C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m)
def IsSum (S : RamanujanSelberg.RealIsobaricSum F) : Prop := S.Unitary ∧ ∀ i, Sph (S.f i).φ
def Near (f g : RamanujanSelberg.Form F) : Prop := EqAtAlmostAllPlaces (cuspFormDatum f) (cuspFormDatum g)
def IsVirtualSum (a : Dat F) : Prop := ∃ (r : ℕ) (f : Fin r → RamanujanSelberg.Form F) (n : Fin r → ℤ), (∀ i, Sph (f i).φ) ∧
  EqAtAlmostAllPlaces a fun v m => ∑ i, (n i : ℂ) * cuspFormDatum (f i) v m
def Auto (a : Dat F) : Prop := ∃ S, IsSum S ∧ EqAtAlmostAllPlaces a (isobaricSumDatum S)
end one
section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable (F) in
def ind (b : Dat K) : Dat F := fun v m => ∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v},
  if w.asIdeal.inertiaDeg (𝓞 F) ∣ m then (w.asIdeal.inertiaDeg (𝓞 F) : ℂ) * b w (m / w.asIdeal.inertiaDeg (𝓞 F)) else 0
variable (K) in
def res (a : Dat F) : Dat K := fun w m => a (w.under (𝓞 F)) (w.asIdeal.inertiaDeg (𝓞 F) * m)
end two

def AllExt (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], P F K

def Orth : Prop := ∀ (F : Type) [Field F] [NumberField F] (f g : RamanujanSelberg.Form F), Sph f.φ → Sph g.φ →
  (∃ G, Cont (cuspFormDatum f) (cuspFormDatum g) G) ∧ Pair (cuspFormDatum f) (cuspFormDatum g) (if Near f g then 1 else 0)
def LuoRudnickSarnakExponentBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F), Sph f.φ → ∃ ϑ : ℝ, 0 < ϑ ∧ Bd ϑ (cuspFormDatum f)
def WeakTransferIffDataEq : Prop := AllExt fun F K _ _ _ _ _ =>
  (∀ (f : RamanujanSelberg.Form K) (S : RamanujanSelberg.RealIsobaricSum F), Sph f.φ → IsSum S → (WeakInd f S ↔ EqAtAlmostAllPlaces (isobaricSumDatum S) (ind F (cuspFormDatum f)))) ∧
  (∀ (f : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum K), Sph f.φ → IsSum S → (WeakBC f S ↔ EqAtAlmostAllPlaces (isobaricSumDatum S) (res K (cuspFormDatum f)))) ∧
  (∀ (f : RamanujanSelberg.Form K) (S : RamanujanSelberg.RealIsobaricSum F), WeakInd f S → IsSum S) ∧ ∀ (f : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum K), WeakBC f S → IsSum S
def Adj : Prop := AllExt fun F K _ _ _ _ _ =>
  (∀ (b : Dat K) (a : Dat F) (z : ℂ), Conv b → Conv a → 0 < z.re → Z (ind F b) a z = Z b (res K a) z) ∧
  (∀ (b : Dat K) (x : ℝ), Conv b → 0 < x → Conv (ind F b) ∧ (Z (ind F b) (ind F b) x).re ≤ Module.finrank F K * (Z b b x).re) ∧
  (∀ (a : Dat F) (x : ℝ), Conv a → 0 < x → Conv (res K a) ∧ (Z (res K a) (res K a) x).re ≤ Module.finrank F K * (Z a a x).re) ∧
  (∀ (b : Dat K) (a : Dat F) v m, 0 < m → ind F (b * res K a) v m = ind F b v m * a v m) ∧
  ∀ (a a' b : Dat F) (c : ℂ) (ϑ : ℝ), 0 < ϑ → Bd ϑ a → Bd ϑ a' → Bd ϑ b → EqAtAlmostAllPlaces a a' → Pair a b c → Pair a' b c
def WeakTensorProductExists (k : Type) [Field k] [NumberField k] : Prop := ∀ f g : RamanujanSelberg.Form k, Sph f.φ → Sph g.φ →
  ∃ S : RamanujanSelberg.RealIsobaricSum k, (∀ i, Sph (S.f i).φ) ∧ EqAtAlmostAllPlaces (isobaricSumDatum S) (cuspFormDatum f * cuspFormDatum g) ∧ (f.IsTemperedAtAlmostAllPlaces ∨ g.IsTemperedAtAlmostAllPlaces → S.Unitary)
def WeakTensorProductExistsCM : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCMField k], WeakTensorProductExists k
end ArtinGalois.Pair
