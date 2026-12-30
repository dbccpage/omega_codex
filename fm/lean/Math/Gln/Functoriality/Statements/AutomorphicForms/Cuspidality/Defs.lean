import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.SatakeStatement
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
section
variable {F : Type} [Field F] [NumberField F]
def dual (b : Fam F) : Fam F := fun v => (b v).map (·⁻¹)
def triv : Fam F := fun _ => {1}
def sing (c : Pl F → ℂ) : Fam F := fun v => {c v}
def pord (x : Fam F) : ℕ := if h : ∃ m, Pole x m then h.choose else 0
def homPoleOrder (a b : Fam F) : ℕ := pord (hom a b)
def IsTemperedFamily₂ (b : Fam F) : Prop := ∀ᶠ v in cofinite, ∀ z ∈ b v, ‖z‖ = 1
def Rank (b : Fam F) (n : ℕ) : Prop := ∀ᶠ v in cofinite, (b v).card = n
def IsTemperedAutomorphic (b : Fam F) : Prop := Aut b ∧ IsTemperedFamily₂ b
end
open Complex in
def RankinSelbergFacts : Prop := All fun F _ _ => ∀ (f g : Form F) (S : Finset (Pl F)) (a b : Fam F),
  (∀ v ∉ S, Sat v f.φ (a v) ∧ Sat v g.φ (b v)) → ∃ (φ : ℂ → ℂ) (e : ℕ) (t : ℝ), Differentiable ℂ φ ∧ (∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0) ∧
    e ≤ 1 ∧ Euler (fun v => inverseEulerFactor (hom a b v)) S 1 (fun s => φ s / (s - 1 - t * I) ^ e) ∧ (e = 1 ∧ t = 0 ↔ Iso a b)
def FamilyOperations : Prop := All fun F _ _ => IsUnitaryHeckeCharacter₂ (fun _ : Pl F => 1) ∧ (∀ (f : Form F) v a a', Sat v f.φ a → Sat v f.φ a' → a = a') ∧
  ∀ b : Fam F, IsCuspidalFamily b → IsCuspidalFamily (dual b) ∧ IsUnitaryHeckeCharacter₂ (fun v => (b v).prod) ∧ (∀ c, IsUnitaryHeckeCharacter₂ c → IsCuspidalFamily (tw c b)) ∧
    ∀ᶠ v in cofinite, 0 ∉ b v ∧ (b v).map star = (b v).map (·⁻¹)
def CuspidalConjugatesExist : Prop := Ext fun F K _ _ _ _ _ => ∀ (σ : Gal(K/F)) (b : Fam K), IsCuspidalFamily b → ∃ b', IsCuspidalFamily b' ∧ IsGaloisConjugate σ b b'
def TransfersOverField (F : Type) [Field F] [NumberField F] : Prop := SolubleTowers.TensorProductWithTemperedFactor F ∧ SymmetricPowerLifts F ∧ ∀ f : Form F, f.n ≤ 6 → Unr f → f.IsTemperedAtAlmostAllPlaces
def AdmissibleTransfers : Prop := Adm TransfersOverField ∧ Ext fun F K _ _ _ _ _ => Good F K → C1 F K ∧ BaseChangeExists F K
def AdmissibleSecondCondition : Prop := Adm C2
def InfinityTypeOfTensor : Prop := Adm (Pairs fun F _ _ f f' a a' => ∀ g : Form F, Par g (tensorSatake a a') → ∃ g' : Form F, g'.n = g.n ∧
  (∀ v c, Sat v g.φ c → Sat v g'.φ c) ∧ ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → HasInfinitesimalCharacter τ g'.φ (l.bind fun z => l'.map (z + ·)))
def FiniteOrderCharacterField : Prop := All fun F _ _ => ∀ (c : Pl F → ℂ) (n : ℕ), IsNontrivialHeckeCharacter c → 0 < n → (∀ᶠ v in cofinite, c v ^ n = 1) →
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (j : ℕ), IsGalois F K ∧ (Module.finrank F K).Prime ∧
    IsNontrivialHeckeCharacter (c ^ j) ∧ Iso (bc K fun v => {c v ^ j}) fun _ => {1}
def AbelianZetaFactorisation : Prop := Ext fun F K _ _ _ _ _ => IsAbelianGalois F K → ∃ c : Fin (Module.finrank F K) → Pl F → ℂ, (∀ i, IsUnitaryHeckeCharacter₂ (c i)) ∧
  Iso (zeta F K) fun v => Finset.univ.val.map (c · v)
def PrimeCyclicExtensions : Prop := Ext fun F K _ _ _ _ _ => SolubleTowers.Admissible F → IsGalois F K → (Module.finrank F K).Prime →
  C1 F K ∧ BaseChangeExists F K ∧ SolubleTowers.Criteria F K ∧ SolubleTowers.Fibres F K
def TrichotomyWithInfinityType : Prop := All fun F _ _ => TransfersOverField F → ∀ (f : Form F) (α β : Pl F → ℂ), Par f (two α β) →
  Dihedral f ∨ (Bounded f ∧ ∀ τ s t, HasInfinitesimalCharacter τ f.φ {s, t} → s = t) ∨ ∀ k, IsCuspidalFamily (sym α β k)
def PoleOrderCalculus : Prop := All fun F _ _ => (∀ (x : Fam F) m m', Pole x m → Pole x m' → m = m') ∧
  (∀ (x y : Fam F) m, Iso x y → Pole x m → Pole y m) ∧ (∀ (x y : Fam F) m m', Pole x m → Pole y m' → Pole (x + y) (m + m')) ∧
  Pole (0 : Fam F) 0 ∧ (∀ (x : Fam F) m, Pole x m → pord x = m) ∧ ∀ x y : Fam F, Iso x y → pord x = pord y
def CuspidalPairPoleOrder : Prop := All fun F _ _ => ∀ a b : Fam F, IsCuspidalFamily a → IsCuspidalFamily b → (Iso a b → Pole (hom a b) 1) ∧ (¬ Iso a b → Pole (hom a b) 0)
def EulerProductRegrouping₃ : Prop := Ext fun F K _ _ _ _ _ => ∀ (x : Fam K) (m : ℕ), Pole x m → Pole (automorphicInductionSatake F x) m
structure DecompositionFacts (F : Type) [Field F] [NumberField F] : Prop where
  zero : Aut (0 : Fam F)
  ofCusp : ∀ a : Fam F, IsCuspidalFamily a → Aut a
  add : ∀ a b : Fam F, Aut a → Aut b → Aut (a + b)
  isoA : ∀ a b : Fam F, Iso a b → Aut a → Aut b
  isoC : ∀ a b : Fam F, Iso a b → IsCuspidalFamily a → IsCuspidalFamily b
  list : ∀ a : Fam F, Aut a → ∃ l : List (Fam F), (∀ d ∈ l, IsCuspidalFamily d) ∧ Iso a l.sum
  rankC : ∀ a : Fam F, IsCuspidalFamily a → ∃ n, 0 < n ∧ Rank a n
  rankA : ∀ a : Fam F, Aut a → ∃ n, Rank a n
  rankP : ∀ (f : Form F) a, Par f a → Rank a f.n
  rankU : ∀ (a : Fam F) n m, Rank a n → Rank a m → n = m
  dualA : ∀ a : Fam F, Aut a → Aut (dual a)
  twA : ∀ (a : Fam F) c, IsUnitaryHeckeCharacter₂ c → Aut a → Aut (tw c a)
  nz : ∀ a : Fam F, Aut a → ∀ᶠ v in cofinite, 0 ∉ a v ∧ (a v).map star = (a v).map (·⁻¹) ∧ ‖(a v).prod‖ = 1
  chr : ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → IsTemperedFamily₂ (sing c) ∧ IsUnitaryHeckeCharacter₂ c⁻¹ ∧ (∀ c', IsUnitaryHeckeCharacter₂ c' → IsUnitaryHeckeCharacter₂ (c * c')) ∧ ∀ n : ℕ, IsUnitaryHeckeCharacter₂ (c ^ n)
  rank1 : ∀ a : Fam F, Aut a → Rank a 1 → ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a (sing c)
  stw : ∀ (a : Fam F) c n, Aut a → Rank a n → Iso (tw c a) a → ∀ᶠ v in cofinite, c v ^ n = 1
def DecompositionOfOperations : Prop := FamilyOperations → All DecompositionFacts
structure Pairing (F : Type) [Field F] [NumberField F] : Prop where
  pole : ∀ a b : Fam F, Aut a → Aut b → Pole (hom a b) (homPoleOrder a b)
  congr : ∀ a b a' b' : Fam F, Iso (hom a b) (hom a' b') → homPoleOrder a b = homPoleOrder a' b'
  iso : ∀ a b a' b' : Fam F, Iso a a' → Iso b b' → homPoleOrder a b = homPoleOrder a' b'
  addL : ∀ a a' b : Fam F, Aut a → Aut a' → Aut b → homPoleOrder (a + a') b = homPoleOrder a b + homPoleOrder a' b
  addR : ∀ a b b' : Fam F, Aut a → Aut b → Aut b' → homPoleOrder a (b + b') = homPoleOrder a b + homPoleOrder a b'
  zeroL : ∀ a : Fam F, homPoleOrder 0 a = 0
  zeroR : ∀ a : Fam F, homPoleOrder a 0 = 0
  cusp : ∀ a b : Fam F, IsCuspidalFamily a → IsCuspidalFamily b → homPoleOrder a b = if Iso a b then 1 else 0
  symm : ∀ a b : Fam F, Aut a → Aut b → homPoleOrder a b = homPoleOrder b a
  crit : ∀ a : Fam F, Aut a → (IsCuspidalFamily a ↔ homPoleOrder a a = 1)
  critP : ∀ a : Fam F, Aut a → (IsCuspidalFamily a ↔ Pole (hom a a) 1)
  occ : ∀ d b : Fam F, IsCuspidalFamily d → Aut b → (IsCuspidalConstituent d b ↔ 0 < homPoleOrder d b)
  common : ∀ a b : Fam F, Aut a → Aut b → 0 < homPoleOrder a b → ∃ d, IsCuspidalConstituent d a ∧ IsCuspidalConstituent d b
  disj : ∀ a b : Fam F, Aut a → Aut b → (NoCommonConstituent a b ↔ homPoleOrder a b = 0)
  le : ∀ a b : Fam F, Aut a → Aut b → (∀ d, IsCuspidalFamily d → homPoleOrder d a ≤ homPoleOrder d b) → ∃ r, Aut r ∧ Iso b (a + r)
  smo : ∀ a b : Fam F, Aut a → Aut b → (∀ d, IsCuspidalFamily d → homPoleOrder d a = homPoleOrder d b) → Iso a b
  iso_of_cuspidalConstituent : ∀ d b : Fam F, IsCuspidalConstituent d b → IsCuspidalFamily b → Iso d b
  adj : ∀ a : Fam F, IsCuspidalFamily a → Aut (hom a a) → Aut (ad a) ∧ Iso (hom a a) (triv + ad a) ∧ homPoleOrder triv (ad a) = 0
def PairingOfPoleOrders : Prop := PoleOrderCalculus → CuspidalPairPoleOrder → FamilyOperations → All DecompositionFacts → All Pairing
def CuspidalSumSingleton : Prop := All fun F _ _ => ∀ (S : RealIsobaricSum F) (b : Fam F), (∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (b v)) → IsCuspidalFamily b →
  ∃ g : Form F, g.n = S.rank ∧ (∀ v c, S.HasIsobaricSatakeParameters v c → Sat v g.φ c) ∧ ∀ τ l, S.HasIsobaricInfinitesimalCharacter τ l → HasInfinitesimalCharacter τ g.φ l
def TensorExtendsToSums : Prop := All fun F _ _ => TransfersOverField F → (∀ a b : Fam F, Aut a → IsTemperedAutomorphic b → Aut (tensorSatake a b)) ∧
  (∀ a b : Fam F, IsTemperedAutomorphic a → IsTemperedAutomorphic b → IsTemperedAutomorphic (tensorSatake a b) ∧ IsTemperedAutomorphic (hom a b)) ∧ (∀ d b : Fam F, IsCuspidalConstituent d b → IsTemperedFamily₂ b → IsTemperedFamily₂ d) ∧
  (∀ (f : Form F) a, Par f a → f.IsTemperedAtAlmostAllPlaces ∨ f.n ≤ 6 → IsTemperedFamily₂ a) ∧ (∀ (a : Fam F) n, IsCuspidalFamily a → Rank a n → n ≤ 6 → IsTemperedFamily₂ a) ∧
  ∀ (α β : Pl F → ℂ) k, IsCuspidalFamily (two α β) → IsTemperedAutomorphic (sym α β k)
structure Model (F : Type) [Field F] [NumberField F] (R : Type) [CommRing R] where
  B : Based R
  g : Fam F → R
  inj : ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → (g a = g b ↔ Iso a b)
  add : ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → g (a + b) = g a + g b
  mul : ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → g (tensorSatake a b) = g a * g b
  du : ∀ a, IsTemperedAutomorphic a → g (dual a) = B.θ (g a)
  one : g triv = 1
  memC : ∀ x, x ∈ B.C ↔ ∃ a, IsCuspidalFamily a ∧ IsTemperedFamily₂ a ∧ g a = x
  memP : ∀ x, x ∈ B.Pos ↔ ∃ a, IsTemperedAutomorphic a ∧ g a = x
  rk : ∀ a (n : ℕ), IsTemperedAutomorphic a → Rank a n → B.rk (g a) = n
  ip : ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → B.ip (g a) (g b) = homPoleOrder a b
def MOD : Prop := All fun F _ _ => TransfersOverField F → ∃ (R : Type) (_ : CommRing R), Nonempty (Model F R)
end TransferCuspidality
