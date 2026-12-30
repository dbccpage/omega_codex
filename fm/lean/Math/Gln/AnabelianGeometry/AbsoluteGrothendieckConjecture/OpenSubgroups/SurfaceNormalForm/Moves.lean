import Mathlib

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm

def pairCommutator {G : Type} [Group G] (x : G × G) : G := x.1 * x.2 * x.1⁻¹ * x.2⁻¹

def commutatorListProd₂ {G : Type} [Group G] (l : List (G × G)) : G := (l.map pairCommutator).prod

def pairListForm {G R : Type} [Group G] [CommRing R] (L L' : G →* Multiplicative R)
    (l : List (G × G)) : R :=
  (l.map fun x => Multiplicative.toAdd (L x.1) * Multiplicative.toAdd (L' x.2) -
    Multiplicative.toAdd (L x.2) * Multiplicative.toAdd (L' x.1)).sum

@[simp] lemma rel_nil {G : Type} [Group G] : commutatorListProd₂ ([] : List (G × G)) = 1 := by
  simp [commutatorListProd₂]

@[simp] lemma commutatorListProd_cons {G : Type} [Group G] (x : G × G) (l : List (G × G)) :
    commutatorListProd₂ (x :: l) = pairCommutator x * commutatorListProd₂ l := by
  simp [commutatorListProd₂]

@[simp] lemma pairListForm_nil {G R : Type} [Group G] [CommRing R] (L L' : G →* Multiplicative R) :
    pairListForm L L' ([] : List (G × G)) = 0 := by
  simp [pairListForm]

@[simp] lemma pairListForm_cons {G R : Type} [Group G] [CommRing R] (L L' : G →* Multiplicative R)
    (x : G × G) (l : List (G × G)) :
    pairListForm L L' (x :: l) = (Multiplicative.toAdd (L x.1) * Multiplicative.toAdd (L' x.2) -
      Multiplicative.toAdd (L x.2) * Multiplicative.toAdd (L' x.1)) + pairListForm L L' l := by
  simp [pairListForm]

lemma pairCommutator_map {G H : Type} [Group G] [Group H] (φ : G →* H) (x : G × G) :
    pairCommutator (Prod.map φ φ x) = φ (pairCommutator x) := by
  simp [pairCommutator]

structure pairListMove where
  f : {G : Type} → [Group G] → List (G × G) → List (G × G)
  g : {G : Type} → [Group G] → List (G × G) → List (G × G)
  nf : ∀ {G H : Type} [Group G] [Group H] (φ : G →* H) (l : List (G × G)),
    f (l.map (Prod.map φ φ)) = (f l).map (Prod.map φ φ)
  ng : ∀ {G H : Type} [Group G] [Group H] (φ : G →* H) (l : List (G × G)),
    g (l.map (Prod.map φ φ)) = (g l).map (Prod.map φ φ)
  gf : ∀ {G : Type} [Group G] (l : List (G × G)), g (f l) = l
  fg : ∀ {G : Type} [Group G] (l : List (G × G)), f (g l) = l
  rf : ∀ {G : Type} [Group G] (l : List (G × G)), commutatorListProd₂ (f l) = commutatorListProd₂ l
  lf : ∀ {G : Type} [Group G] (l : List (G × G)), (f l).length = l.length
  of : ∀ {G R : Type} [Group G] [CommRing R] (L L' : G →* Multiplicative R) (l : List (G × G)),
    pairListForm L L' (f l) = pairListForm L L' l

def identityPairMove : pairListMove where
  f l := l
  g l := l
  nf _ _ := rfl
  ng _ _ := rfl
  gf _ := rfl
  fg _ := rfl
  rf _ := rfl
  lf _ := rfl
  of _ _ _ := rfl

def compPairMove (M N : pairListMove) : pairListMove where
  f l := N.f (M.f l)
  g l := M.g (N.g l)
  nf φ l := by rw [M.nf, N.nf]
  ng φ l := by rw [N.ng, M.ng]
  gf l := by rw [N.gf, M.gf]
  fg l := by rw [M.fg, N.fg]
  rf l := by rw [N.rf, M.rf]
  lf l := by rw [N.lf, M.lf]
  of L L' l := by rw [N.of, M.of]

def mapPairListTail {G : Type} [Group G] (F : List (G × G) → List (G × G)) : List (G × G) → List (G × G)
  | [] => []
  | x :: l => x :: F l

def tailPairMove (M : pairListMove) : pairListMove where
  f l := mapPairListTail M.f l
  g l := mapPairListTail M.g l
  nf φ l := by cases l <;> simp [mapPairListTail, M.nf]
  ng φ l := by cases l <;> simp [mapPairListTail, M.ng]
  gf l := by cases l <;> simp [mapPairListTail, M.gf]
  fg l := by cases l <;> simp [mapPairListTail, M.fg]
  rf l := by cases l <;> simp [mapPairListTail, M.rf]
  lf l := by cases l <;> simp [mapPairListTail, M.lf]
  of L L' l := by cases l <;> simp [mapPairListTail, M.of]

def firstPairMulFstZpow (k : ℤ) {G : Type} [Group G] : List (G × G) → List (G × G)
  | [] => []
  | x :: l => (x.1, x.2 * x.1 ^ k) :: l

def firstPairMulSndZpow (k : ℤ) {G : Type} [Group G] : List (G × G) → List (G × G)
  | [] => []
  | x :: l => (x.1 * x.2 ^ k, x.2) :: l

lemma c_m1 {G : Type} [Group G] (k : ℤ) (x : G × G) : pairCommutator (x.1, x.2 * x.1 ^ k) = pairCommutator x := by
  simp only [pairCommutator]; group

lemma c_m2 {G : Type} [Group G] (k : ℤ) (x : G × G) : pairCommutator (x.1 * x.2 ^ k, x.2) = pairCommutator x := by
  simp only [pairCommutator]; group

def mulFstZpowMove (k : ℤ) : pairListMove where
  f l := firstPairMulFstZpow k l
  g l := firstPairMulFstZpow (-k) l
  nf φ l := by cases l <;> simp [firstPairMulFstZpow, map_zpow]
  ng φ l := by cases l <;> simp [firstPairMulFstZpow, map_zpow]
  gf l := by cases l <;> simp [firstPairMulFstZpow, mul_assoc, ← zpow_add]
  fg l := by cases l <;> simp [firstPairMulFstZpow, mul_assoc, ← zpow_add]
  rf l := by cases l <;> simp [firstPairMulFstZpow, c_m1]
  lf l := by cases l <;> simp [firstPairMulFstZpow]
  of L L' l := by
    cases l <;> simp [firstPairMulFstZpow, map_mul, map_zpow, toAdd_mul, toAdd_zpow, zsmul_eq_mul] ; ring

def mulSndZpowMove (k : ℤ) : pairListMove where
  f l := firstPairMulSndZpow k l
  g l := firstPairMulSndZpow (-k) l
  nf φ l := by cases l <;> simp [firstPairMulSndZpow, map_zpow]
  ng φ l := by cases l <;> simp [firstPairMulSndZpow, map_zpow]
  gf l := by cases l <;> simp [firstPairMulSndZpow, mul_assoc, ← zpow_add]
  fg l := by cases l <;> simp [firstPairMulSndZpow, mul_assoc, ← zpow_add]
  rf l := by cases l <;> simp [firstPairMulSndZpow, c_m2]
  lf l := by cases l <;> simp [firstPairMulSndZpow]
  of L L' l := by
    cases l <;> simp [firstPairMulSndZpow, map_mul, map_zpow, toAdd_mul, toAdd_zpow, zsmul_eq_mul] ; ring

def swapPairs {G : Type} [Group G] : List (G × G) → List (G × G)
  | [] => []
  | [x] => [x]
  | x :: y :: l => (pairCommutator x * y.1 * (pairCommutator x)⁻¹, pairCommutator x * y.2 * (pairCommutator x)⁻¹) :: x :: l

def swapPairsInv {G : Type} [Group G] : List (G × G) → List (G × G)
  | [] => []
  | [x] => [x]
  | y :: x :: l => x :: ((pairCommutator x)⁻¹ * y.1 * pairCommutator x, (pairCommutator x)⁻¹ * y.2 * pairCommutator x) :: l

def swapPairMove : pairListMove where
  f l := swapPairs l
  g l := swapPairsInv l
  nf φ l := by rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [swapPairs, pairCommutator_map]
  ng φ l := by rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [swapPairsInv, pairCommutator_map]
  gf l := by rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [swapPairs, swapPairsInv, mul_assoc]
  fg l := by rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [swapPairs, swapPairsInv, mul_assoc]
  rf l := by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [swapPairs]
    simp only [pairCommutator]; group
  lf l := by rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [swapPairs]
  of L L' l := by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [swapPairs, map_mul, map_inv, toAdd_mul, toAdd_inv]
    ring

def mixingElement {G : Type} [Group G] (x y : G × G) : G := x.2 * x.1⁻¹ * x.2⁻¹ * y.1

def mixPairs {G : Type} [Group G] : List (G × G) → List (G × G)
  | [] => []
  | [x] => [x]
  | x :: y :: l =>
      (x.1, mixingElement x y * x.2) :: (mixingElement x y * y.1 * (mixingElement x y)⁻¹, y.2 * (mixingElement x y)⁻¹) :: l

def mixPairsInv {G : Type} [Group G] : List (G × G) → List (G × G)
  | [] => []
  | [x] => [x]
  | x :: y :: l =>
      (x.1, (mixingElement x y)⁻¹ * x.2) :: ((mixingElement x y)⁻¹ * y.1 * mixingElement x y, y.2 * mixingElement x y) :: l

lemma ga_prod_map {G H : Type} [Group G] [Group H] (φ : G →* H) (x y : G × G) :
    mixingElement (Prod.map φ φ x) (Prod.map φ φ y) = φ (mixingElement x y) := by
  simp [mixingElement]

lemma ga_mul_conj {G : Type} [Group G] (x y : G × G) (w : G) :
    mixingElement (x.1, mixingElement x y * x.2) (mixingElement x y * y.1 * (mixingElement x y)⁻¹, w) = mixingElement x y := by
  simp only [mixingElement]; group

lemma ga_inv_mul_conj {G : Type} [Group G] (x y : G × G) (w : G) :
    mixingElement (x.1, (mixingElement x y)⁻¹ * x.2) ((mixingElement x y)⁻¹ * y.1 * mixingElement x y, w) = mixingElement x y := by
  simp only [mixingElement]; group

lemma c_mul_c_mixingMove {G : Type} [Group G] (x y : G × G) :
    pairCommutator (x.1, mixingElement x y * x.2) * pairCommutator (mixingElement x y * y.1 * (mixingElement x y)⁻¹, y.2 * (mixingElement x y)⁻¹) =
      pairCommutator x * pairCommutator y := by
  simp only [pairCommutator, mixingElement]; group

def mixPairMove : pairListMove where
  f l := mixPairs l
  g l := mixPairsInv l
  nf φ l := by rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [mixPairs, ga_prod_map]
  ng φ l := by rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [mixPairsInv, ga_prod_map]
  gf l := by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [mixPairs, mixPairsInv]
    rw [ga_mul_conj]; simp [mul_assoc]
  fg l := by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [mixPairs, mixPairsInv]
    rw [ga_inv_mul_conj]; simp [mul_assoc]
  rf l := by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp only [mixPairs, commutatorListProd_cons]
    rw [← mul_assoc, c_mul_c_mixingMove, mul_assoc]
  lf l := by rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [mixPairs]
  of L L' l := by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;>
      simp [mixPairs, mixingElement, map_mul, map_inv, toAdd_mul, toAdd_inv]
    ring

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm
