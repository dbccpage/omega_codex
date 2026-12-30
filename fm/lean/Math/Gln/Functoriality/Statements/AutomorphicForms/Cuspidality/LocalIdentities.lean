import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Defs
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
structure SatakeFamilyIdentities₂ (F : Type) [Field F] [NumberField F] : Prop where
  refl : ∀ a : Fam F, Iso a a
  symm : ∀ a b : Fam F, Iso a b → Iso b a
  trans : ∀ a b c : Fam F, Iso a b → Iso b c → Iso a c
  addI : ∀ a a' b b' : Fam F, Iso a a' → Iso b b' → Iso (a + b) (a' + b')
  tensorIso₂ : ∀ a a' b b' : Fam F, Iso a a' → Iso b b' → Iso (tensorSatake a b) (tensorSatake a' b')
  homI : ∀ a a' b b' : Fam F, Iso a a' → Iso b b' → Iso (hom a b) (hom a' b')
  dualI : ∀ a a' : Fam F, Iso a a' → Iso (dual a) (dual a')
  adI : ∀ a a' : Fam F, Iso a a' → Iso (ad a) (ad a')
  twI : ∀ (c : Pl F → ℂ) (a a' : Fam F), Iso a a' → Iso (tw c a) (tw c a')
  cancel : ∀ a b c : Fam F, Iso (a + b) (a + c) → Iso b c
  comm : ∀ a b : Fam F, tensorSatake a b = tensorSatake b a
  assoc : ∀ a b c : Fam F, tensorSatake (tensorSatake a b) c = tensorSatake a (tensorSatake b c)
  addL : ∀ a a' b : Fam F, tensorSatake (a + a') b = tensorSatake a b + tensorSatake a' b
  addR : ∀ a b b' : Fam F, tensorSatake a (b + b') = tensorSatake a b + tensorSatake a b'
  zeroL : ∀ a : Fam F, tensorSatake 0 a = 0
  oneL : ∀ a : Fam F, tensorSatake triv a = a
  homE : ∀ a b : Fam F, hom a b = tensorSatake a (dual b)
  dualT : ∀ a b : Fam F, dual (tensorSatake a b) = tensorSatake (dual a) (dual b)
  dualD : ∀ a : Fam F, dual (dual a) = a
  dualA : ∀ a b : Fam F, dual (a + b) = dual a + dual b
  dual0 : dual (0 : Fam F) = 0
  dual1 : dual (triv : Fam F) = triv
  dualS : ∀ c : Pl F → ℂ, dual (sing c) = sing c⁻¹
  twE : ∀ (c : Pl F → ℂ) (a : Fam F), tw c a = tensorSatake (sing c) a
  singM : ∀ c c' : Pl F → ℂ, tensorSatake (sing c) (sing c') = sing (c * c')
  sing1 : sing (fun _ : Pl F => 1) = triv
  rankAdd : ∀ (a b : Fam F) n m, Rank a n → Rank b m → Rank (a + b) (n + m)
  rank_tensorSatake : ∀ (a b : Fam F) n m, Rank a n → Rank b m → Rank (tensorSatake a b) (n * m)
  rankDual : ∀ (a : Fam F) n, Rank a n → Rank (dual a) n
  rankI : ∀ (a b : Fam F) n, Iso a b → Rank a n → Rank b n
  rankS : ∀ c : Pl F → ℂ, Rank (sing c) 1
  tempered_add_iff : ∀ a b : Fam F, IsTemperedFamily₂ (a + b) ↔ IsTemperedFamily₂ a ∧ IsTemperedFamily₂ b
  tempered_tensor : ∀ a b : Fam F, IsTemperedFamily₂ a → IsTemperedFamily₂ b → IsTemperedFamily₂ (tensorSatake a b)
  tempered_dual : ∀ a : Fam F, IsTemperedFamily₂ a → IsTemperedFamily₂ (dual a)
  tempered_of_iso₃ : ∀ a b : Fam F, Iso a b → IsTemperedFamily₂ a → IsTemperedFamily₂ b
  adE : ∀ (a : Fam F) n, Rank a n → 0 < n → (∀ᶠ v in cofinite, 0 ∉ a v) → Iso (hom a a) (triv + ad a) ∧ Iso (dual (ad a)) (ad a)
  inf : ¬ ∀ᶠ _v : Pl F in cofinite, False
structure BaseChangeSatakeIdentities (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop where
  up : ∀ p : Pl F → Prop, (∀ᶠ v in cofinite, p v) → ∀ᶠ w : Pl K in cofinite, p (w.under (𝓞 F))
  down : ∀ p : Pl K → Prop, (∀ᶠ w in cofinite, p w) → ∀ᶠ v : Pl F in cofinite, ∀ w : Pl K, w.under (𝓞 F) = v → p w
  surj : ∀ v : Pl F, ∃ w : Pl K, w.under (𝓞 F) = v
  fin : ∀ v : Pl F, {w : Pl K | w.under (𝓞 F) = v}.Finite
  unr : ∀ᶠ v : Pl F in cofinite, ∀ w : Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1
  deg : ∀ w : Pl K, 0 < w.asIdeal.inertiaDeg (𝓞 F) ∧ w.asIdeal.inertiaDeg (𝓞 F) ≤ Module.finrank F K ∧
    q w = q (w.under (𝓞 F)) ^ w.asIdeal.inertiaDeg (𝓞 F)
  bcI : ∀ a a' : Fam F, Iso a a' → Iso (bc K a) (bc K a')
  bcAdd : ∀ a a' : Fam F, bc K (a + a') = bc K a + bc K a'
  baseChangeSatake_zero : bc K (0 : Fam F) = 0
  baseChange_tensor : ∀ a a' : Fam F, bc K (tensorSatake a a') = tensorSatake (bc K a) (bc K a')
  bcHom : ∀ a a' : Fam F, bc K (hom a a') = hom (bc K a) (bc K a')
  baseChange_dual : ∀ a : Fam F, bc K (dual a) = dual (bc K a)
  bcOne : bc K (triv : Fam F) = triv
  rank_baseChangeSatake : ∀ (a : Fam F) n, Rank a n → Rank (bc K a) n
  tempered_baseChange_iff : ∀ a : Fam F, IsTemperedFamily₂ (bc K a) ↔ IsTemperedFamily₂ a
  aiI : ∀ b b' : Fam K, Iso b b' → Iso (automorphicInductionSatake F b) (automorphicInductionSatake F b')
  aiAdd : ∀ b b' : Fam K, automorphicInductionSatake F (b + b') = automorphicInductionSatake F b + automorphicInductionSatake F b'
  inductionSatake_zero : automorphicInductionSatake F (0 : Fam K) = 0
  induction_dual : ∀ b : Fam K, automorphicInductionSatake F (dual b) = dual (automorphicInductionSatake F b)
  rank_induction : ∀ (b : Fam K) n, Rank b n → Rank (automorphicInductionSatake F b) (n * Module.finrank F K)
  tempered_induction_iff : ∀ b : Fam K, IsTemperedFamily₂ (automorphicInductionSatake F b) ↔ IsTemperedFamily₂ b
  proj : ∀ (a : Fam F) (b : Fam K), tensorSatake (automorphicInductionSatake F b) a = automorphicInductionSatake F (tensorSatake b (bc K a))
  homL : ∀ (a : Fam F) (b : Fam K), hom (automorphicInductionSatake F b) a = automorphicInductionSatake F (hom b (bc K a))
  homR : ∀ (a : Fam F) (b : Fam K), hom a (automorphicInductionSatake F b) = automorphicInductionSatake F (hom (bc K a) b)
  zetaE : zeta F K = automorphicInductionSatake F (triv : Fam K)
  zetaR : ∀ v, ∀ z ∈ zeta F K v, z ^ (Module.finrank F K).factorial = 1
  fix : ∀ (c : Pl F → ℂ) (b : Fam K), Iso (bc K (sing c)) triv → Iso (tw c (automorphicInductionSatake F b)) (automorphicInductionSatake F b)
structure GaloisConjugateSatakeIdentities (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop where
  ex : ∀ (σ : Gal(K/F)) (b : Fam K), ∃ b', IsGaloisConjugate σ b b'
  one : ∀ b b' : Fam K, IsGaloisConjugate (1 : Gal(K/F)) b b' ↔ Iso b b'
  uniq : ∀ (σ : Gal(K/F)) (b b' b'' : Fam K), IsGaloisConjugate σ b b' → (IsGaloisConjugate σ b b'' ↔ Iso b' b'')
  isoL : ∀ (σ : Gal(K/F)) (b d b' : Fam K), Iso b d → IsGaloisConjugate σ b b' → IsGaloisConjugate σ d b'
  mul : ∀ (σ τ : Gal(K/F)) (b b' b'' : Fam K), IsGaloisConjugate σ b b' → IsGaloisConjugate τ b' b'' → IsGaloisConjugate (σ * τ) b b''
  inv : ∀ (σ : Gal(K/F)) (b b' : Fam K), IsGaloisConjugate σ b b' → IsGaloisConjugate σ⁻¹ b' b
  add : ∀ (σ : Gal(K/F)) (b b' d d' : Fam K), IsGaloisConjugate σ b b' → IsGaloisConjugate σ d d' → IsGaloisConjugate σ (b + d) (b' + d')
  zero : ∀ σ : Gal(K/F), IsGaloisConjugate σ (0 : Fam K) 0
  tens : ∀ (σ : Gal(K/F)) (b b' d d' : Fam K), IsGaloisConjugate σ b b' → IsGaloisConjugate σ d d' → IsGaloisConjugate σ (tensorSatake b d) (tensorSatake b' d')
  bcC : ∀ (σ : Gal(K/F)) (a : Fam F), IsGaloisConjugate σ (bc K a) (bc K a)
  aiC : ∀ (σ : Gal(K/F)) (b b' : Fam K), IsGaloisConjugate σ b b' → Iso (automorphicInductionSatake F b) (automorphicInductionSatake F b')
  rank : ∀ (σ : Gal(K/F)) (b b' : Fam K) n, IsGaloisConjugate σ b b' → Rank b n → Rank b' n
  mackey : IsGalois F K → ∀ (b : Fam K) (c : Gal(K/F) → Fam K), (∀ σ, IsGaloisConjugate σ b (c σ)) → Iso (bc K (automorphicInductionSatake F b)) (∑ σ, c σ)
structure RankTwoSatakeIdentities (F : Type) [Field F] [NumberField F] : Prop where
  s0 : ∀ α β : Pl F → ℂ, sym α β 0 = triv
  s1 : ∀ α β : Pl F → ℂ, sym α β 1 = two α β
  cg : ∀ (α β : Pl F → ℂ) k, tensorSatake (two α β) (sym α β (k + 1)) = sym α β (k + 2) + tw (α * β) (sym α β k)
  rank : ∀ (α β : Pl F → ℂ) k, Rank (sym α β k) (k + 1)
  adj : ∀ α β : Pl F → ℂ, (∀ᶠ v in cofinite, 0 ∉ two α β v) → Iso (ad (two α β)) (tw (α * β)⁻¹ (sym α β 2)) ∧
    Iso (tw (α * β) (dual (two α β))) (two α β) ∧ Iso (ad (two α β)) fun v => {α v / β v, 1, β v / α v}
  bdd : ∀ (α β : Pl F → ℂ) N, 0 < N → (∀ᶠ v in cofinite, α v ^ N = β v ^ N) →
    Iso (sym α β (2 * N)) (sing ((α * β) ^ N) + (sing ((α * β) ^ N) + tw (α * β) (sym α β (2 * N - 2))))
  two : ∀ a : Fam F, Rank a 2 → ∃ α β, Iso a (two α β)
  swap : ∀ (x y x' y' : ℂ) (k : ℕ), ({x, y} : Multiset ℂ) = {x', y'} → (Multiset.range (k + 1)).map (fun j => x ^ (k - j) * y ^ j) =
    (Multiset.range (k + 1)).map fun j => x' ^ (k - j) * y' ^ j
def ExteriorPowersOfSplitTensor : Prop := (∀ a a' x y : Multiset ℂ, a.card = 2 → a'.card = 2 → x.card = 2 → y.card = 2 → 0 ∉ a → 0 ∉ a' →
    pairs (· * ·) a a' = x + y → ((pairs (· / ·) a a).erase 1 + (pairs (· / ·) a' a').erase 1).map (a.prod * a'.prod * ·) =
      {x.prod} + ({y.prod} + pairs (· * ·) x y)) ∧
  ∀ (α β : ℂ) (a' x y : Multiset ℂ), a'.card = 3 → x.card = 3 → y.card = 3 → α ≠ 0 → β ≠ 0 → 0 ∉ a' →
    pairs (· * ·) {α, β} a' = x + y →
    ((Multiset.range 4).map fun j => α ^ (3 - j) * β ^ j).map (a'.prod * ·) +
      (pairs (· * ·) {α, β} ((pairs (· / ·) a' a').erase 1)).map (α * β * a'.prod * ·) =
      {x.prod} + {y.prod} + ((pairs (· / ·) y x).map (x.prod * ·) + (pairs (· / ·) x y).map (y.prod * ·))
structure CuspidalityInputs : Prop where
  poleOrderCalculus₂ : PoleOrderCalculus
  ops : FamilyOperations
  dec : All DecompositionFacts
  pr : All Pairing
  l0 : All SatakeFamilyIdentities₂
  l1 : Ext BaseChangeSatakeIdentities
  l2 : Ext GaloisConjugateSatakeIdentities
  l3 : All RankTwoSatakeIdentities
  l4 : ExteriorPowersOfSplitTensor
  grp : EulerProductRegrouping₃
  conjugation₂ : CuspidalConjugatesExist
  jacquetShalikaCriterion₂ : JacquetShalikaCuspidalityCriterion
  exa : CuspidalSumSingleton
  tena : TensorExtendsToSums
  cf1 : FiniteOrderCharacterField
  cf2 : AbelianZetaFactorisation
structure Adj (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop where
  ai : C1 F K → ∀ b : Fam K, Aut b → Aut (automorphicInductionSatake F b)
  bc : BaseChangeExists F K → ∀ a : Fam F, Aut a → Aut (bc K a)
  left : ∀ (a : Fam F) (b : Fam K), Aut b → Aut (TransferCuspidality.bc K a) → homPoleOrder (TransferCuspidality.automorphicInductionSatake F b) a = homPoleOrder b (TransferCuspidality.bc K a) ∧
    homPoleOrder a (TransferCuspidality.automorphicInductionSatake F b) = homPoleOrder (TransferCuspidality.bc K a) b
  norm : ∀ a a' : Fam F, Aut (TransferCuspidality.bc K a) → Aut (TransferCuspidality.bc K a') → Pole (tensorSatake (hom a a') (zeta F K)) (homPoleOrder (TransferCuspidality.bc K a) (TransferCuspidality.bc K a'))
  conj : ∀ (σ : Gal(K/F)) (b b' : Fam K), IsGaloisConjugate σ b b' → (Aut b → Aut b') ∧ (IsCuspidalFamily b → IsCuspidalFamily b')
  gal : IsGalois F K → ∀ (b d : Fam K) (c : Gal(K/F) → Fam K), Aut b → Aut d → (∀ σ, IsGaloisConjugate σ d (c σ)) →
    homPoleOrder (TransferCuspidality.automorphicInductionSatake F b) (TransferCuspidality.automorphicInductionSatake F d) = ∑ σ, homPoleOrder b (c σ)
  zeta1 : ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → Aut (TransferCuspidality.bc K (sing c)) → Pole (tw c (zeta F K)) (if Iso (TransferCuspidality.bc K (sing c)) triv then 1 else 0)
def AdjunctionInExtensions : Prop := Ext Adj
structure BasedRingDictionary {F : Type} [Field F] [NumberField F] {R : Type} [CommRing R] (M : Model F R) : Prop where
  cusp : ∀ a, IsTemperedAutomorphic a → (M.g a ∈ M.B.C ↔ IsCuspidalFamily a)
  pos : ∀ a, IsTemperedAutomorphic a → M.g a ∈ M.B.Pos
  chr : ∀ x, M.B.Char x ↔ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ M.g (sing c) = x
  chrT : ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → IsTemperedAutomorphic (sing c) ∧ ∀ a, IsTemperedAutomorphic a → IsTemperedAutomorphic (tw c a) ∧ M.g (tw c a) = M.g (sing c) * M.g a
  chrM : ∀ c c' : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → IsUnitaryHeckeCharacter₂ c' → M.g (sing (c * c')) = M.g (sing c) * M.g (sing c')
  chrP : ∀ (c : Pl F → ℂ) (n : ℕ), IsUnitaryHeckeCharacter₂ c → M.g (sing (c ^ n)) = M.g (sing c) ^ n
  chrI : ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → M.g (sing c⁻¹) = M.B.θ (M.g (sing c))
  chr1 : ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → (M.g (sing c) = 1 ↔ ∀ᶠ v in cofinite, c v = 1)
  stw : ∀ a, IsTemperedAutomorphic a → (M.B.Stw (M.g a) ↔ SelfTw a)
  hasC : ∀ a, IsTemperedAutomorphic a → (M.B.ContainsCharacter (M.g a) ↔ ∃ c : Pl F → ℂ, IsCuspidalConstituent (fun v => {c v}) a)
  adj : ∀ a, IsCuspidalFamily a → IsTemperedFamily₂ a → IsTemperedAutomorphic (ad a) ∧ M.g a * M.B.θ (M.g a) = 1 + M.g (ad a)
  rank : ∀ a (n : ℕ), IsTemperedAutomorphic a → (M.B.rk (M.g a) = n ↔ Rank a n)
  tow : ∀ α β : Pl F → ℂ, IsCuspidalFamily (two α β) → IsUnitaryHeckeCharacter₂ (α * β) ∧ IsTemperedAutomorphic (two α β) ∧
    M.B.Tow (M.g (two α β)) (M.g (sing (α * β))) fun k => M.g (sym α β k)
def BasedRingDictionaryHolds : Prop := All fun F _ _ => TransfersOverField F → ∀ (R : Type) [CommRing R] (M : Model F R), BasedRingDictionary M
def SymM : Prop := GL2 fun _ _ _ _ α β => ∃ m : ℕ∞, (∀ k : ℕ, IsCuspidalFamily (sym α β k) ↔ k < m) ∧
  (∀ k, IsCuspidalFamily (sym α β k) ↔ ∀ j, 0 < j → j ≤ k → Pole (tw ((α * β)⁻¹ ^ j) (sym α β (2 * j))) 0) ∧
  (m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = ⊤) ∧ (IsDihedral₂ α β ↔ m = 2) ∧ (IsTetrahedral α β ↔ m = 3) ∧ (IsOctahedral α β ↔ m = 4) ∧ (IsQuasiIcosahedral α β ↔ m = 6) ∧
  (m = 2 → IsLeast {j | 0 < j ∧ HasChr α β j} 2) ∧ (m = 3 → IsLeast {j | 0 < j ∧ HasChr α β j} 4) ∧
  (m = 4 → IsLeast {j | 0 < j ∧ HasChr α β j} 6) ∧ (m = 6 → IsLeast {j | 0 < j ∧ HasChr α β j} 12) ∧
  (m = ⊤ → ∀ j, 0 < j → ¬ HasChr α β j)
def BaseChangeCuspidalityCriterion₂ : Prop := Ext fun F K _ _ _ _ _ =>
  ∀ a : Fam F, IsCuspidalFamily a → Aut (bc K a) → (IsCuspidalFamily (bc K a) ↔ Pole (tensorSatake (hom a a) (zeta F K)) 1) ∧
    (IsAbelianGalois F K → (IsCuspidalFamily (bc K a) ↔ ¬ ∃ c, IsNontrivialHeckeCharacter c ∧ Iso (bc K fun v => {c v}) (fun _ => {1}) ∧ Iso (tw c a) a))
def InductionCuspidalityCriterion : Prop := Ext fun F K _ _ _ _ _ =>
  ∀ b : Fam K, IsCuspidalFamily b → Aut (automorphicInductionSatake F b) → (IsCuspidalFamily (automorphicInductionSatake F b) ↔ Pole (hom (automorphicInductionSatake F b) (automorphicInductionSatake F b)) 1) ∧
    (IsGalois F K → (IsCuspidalFamily (automorphicInductionSatake F b) ↔ ∀ σ : Gal(K/F), σ ≠ 1 → ¬ IsGaloisConjugate σ b b))
end TransferCuspidality
