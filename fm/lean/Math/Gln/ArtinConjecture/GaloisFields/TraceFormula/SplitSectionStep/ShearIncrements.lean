import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.MatrixEntries
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

abbrev FlatSectionIndex (n r j : ℕ) : Type := ((Fin (j - r) × Fin r) ⊕ (QL.TYd n r j ⊕ ((QL.TYk n r j ⊕ (Fin r × Fin (n - j - 1))) ⊕
  (QL.TYk n r j ⊕ (Fin r × Fin (n - j - 1)))))) ⊕ (Fin r ⊕ Fin r)

variable {K : Type} [Field K] (n r j : ℕ)

def xp {r : ℕ} (v : Fin r → K) (b : ℕ) : K := if h : b < r then v ⟨b, h⟩ else 0

def FX (a : FlatSectionIndex n r j → K) (i k : ℕ) : K := lowerLeftBlockEntry (fun p => a (.inl (.inl p))) i k
def FlatFirstUpperEntry (a : FlatSectionIndex n r j → K) (i c : ℕ) : K :=
  deltaCoordEntry (n := n) (fun p => a (.inl (.inr (.inl p)))) i c + baseCoordEntry (fun p => a (.inl (.inr (.inr (.inl (.inl p)))))) i c
def FlatSecondUpperEntry (a : FlatSectionIndex n r j → K) (i c : ℕ) : K := baseCoordEntry (fun p => a (.inl (.inr (.inr (.inr (.inl p)))))) i c
def FlatFirstColumnEntry (a : FlatSectionIndex n r j → K) (i c : ℕ) : K :=
  if c = j then xp (fun b => a (.inr (.inl b))) i else upperRightBlockEntry (n := n) (fun p => a (.inl (.inr (.inr (.inl (.inr p)))))) i c
def FlatSecondColumnEntry (a : FlatSectionIndex n r j → K) (i c : ℕ) : K :=
  if c = j then xp (fun b => a (.inr (.inr b))) i else upperRightBlockEntry (n := n) (fun p => a (.inl (.inr (.inr (.inr (.inr p)))))) i c

variable (tw : K) (x : (Fin r → K) × (Fin r → K)) (a : FlatSectionIndex n r j → K)

def v1 (c : ℕ) : K := ∑ b : Fin n, xp x.1 b * FlatFirstColumnEntry n r j a b c
def v2 (c : ℕ) : K := ∑ b : Fin n, xp x.2 b * FlatSecondColumnEntry n r j a b c
def mm (c : ℕ) : K := if c < n - r then -v2 n r j x a c else
  (FX n r j a (j - 1) (c - (n - r)) - xp x.1 (c - (n - r)) + xp x.2 (c - (n - r))) * tw⁻¹
def sK (c : ℕ) : K := ∑ b : Fin n, (if j ≤ b.val then mm n r j tw x a b else 0) * FlatSecondUpperEntry n r j a b c
def sY (c : ℕ) : K := ∑ b : Fin n, (if j ≤ b.val then mm n r j tw x a b else 0) * FlatFirstUpperEntry n r j a b c
def t2 (c : ℕ) : K := v2 n r j x a c + mm n r j tw x a c + sK n r j tw x a c
def shearIncrementEntry (i c : ℕ) : K := if r ≤ i ∧ i < j - 1 ∧ j ≤ c then FlatFirstUpperEntry n r j a i (j - 1) * v1 n r j x a c else
  if i = j - 1 ∧ j ≤ c then v1 n r j x a c + mm n r j tw x a c + sY n r j tw x a c else 0
def dX (i k : ℕ) : K := if i < j - 1 then -(FlatFirstUpperEntry n r j a i (j - 1) * xp x.1 k) else
  tw * (v2 n r j x a (n - r + k) + sK n r j tw x a (n - r + k)) + xp x.2 k - xp x.1 k

def inc : FlatSectionIndex n r j → K
  | .inl (.inl p) => dX n r j tw x a (p.1.val + r) p.2.val
  | .inl (.inr (.inl p)) => shearIncrementEntry n r j tw x a (p.1.1.val + r) (p.1.2.val + r)
  | .inl (.inr (.inr _)) => 0
  | .inr _ => 0

def ht : FlatSectionIndex n r j → ℕ
  | .inl (.inl p) => if p.1.val + r = j - 1 then p.2.val + 1 else 1
  | .inl (.inr (.inl p)) => if p.1.1.val + r ≤ j - 1 ∧ j ≤ p.1.2.val + r then r + 1 else 0
  | .inl (.inr (.inr _)) => 0
  | .inr _ => 0

section Cont
variable [TopologicalSpace K] [IsTopologicalRing K]
variable {n r j}
omit [IsTopologicalRing K] in
theorem cA {P : Type} [TopologicalSpace P] (s : FlatSectionIndex n r j) : Continuous fun q : P × (FlatSectionIndex n r j → K) => q.2 s :=
  (continuous_apply s).comp continuous_snd

theorem cFX {P : Type} [TopologicalSpace P] (i k : ℕ) : Continuous fun q : P × (FlatSectionIndex n r j → K) => FX n r j q.2 i k := by
  unfold FX lowerLeftBlockEntry; split_ifs
  · exact cA _
  · exact continuous_const
theorem continuous_flatY_first {P : Type} [TopologicalSpace P] (i c : ℕ) : Continuous fun q : P × (FlatSectionIndex n r j → K) => FlatFirstUpperEntry n r j q.2 i c := by
  unfold FlatFirstUpperEntry deltaCoordEntry baseCoordEntry
  refine Continuous.add ?_ ?_ <;> split_ifs <;> first | exact cA _ | exact continuous_const
theorem continuous_flatK_second {P : Type} [TopologicalSpace P] (i c : ℕ) : Continuous fun q : P × (FlatSectionIndex n r j → K) => FlatSecondUpperEntry n r j q.2 i c := by
  unfold FlatSecondUpperEntry baseCoordEntry; split_ifs
  · exact cA _
  · exact continuous_const
theorem continuous_flatZ_first {P : Type} [TopologicalSpace P] (i c : ℕ) : Continuous fun q : P × (FlatSectionIndex n r j → K) => FlatFirstColumnEntry n r j q.2 i c := by
  unfold FlatFirstColumnEntry upperRightBlockEntry xp; split_ifs <;> first | exact cA _ | exact continuous_const
theorem continuous_flatZ_second {P : Type} [TopologicalSpace P] (i c : ℕ) : Continuous fun q : P × (FlatSectionIndex n r j → K) => FlatSecondColumnEntry n r j q.2 i c := by
  unfold FlatSecondColumnEntry upperRightBlockEntry xp; split_ifs <;> first | exact cA _ | exact continuous_const
theorem continuous_xp_fst {β : Type} [TopologicalSpace β] (b : ℕ) :
    Continuous fun q : ((Fin r → K) × (Fin r → K)) × β => xp q.1.1 b := by
  unfold xp; split_ifs
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)
  · exact continuous_const
theorem continuous_xp_snd {β : Type} [TopologicalSpace β] (b : ℕ) :
    Continuous fun q : ((Fin r → K) × (Fin r → K)) × β => xp q.1.2 b := by
  unfold xp; split_ifs
  · exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
  · exact continuous_const

abbrev PP (r : ℕ) (K : Type) := (Fin r → K) × (Fin r → K)

theorem cv1 (c : ℕ) : Continuous fun q : PP r K × (FlatSectionIndex n r j → K) => v1 n r j q.1 q.2 c :=
  continuous_finsetSum _ fun b _ => (continuous_xp_fst _).mul (continuous_flatZ_first _ _)
theorem cv2 (c : ℕ) : Continuous fun q : PP r K × (FlatSectionIndex n r j → K) => v2 n r j q.1 q.2 c :=
  continuous_finsetSum _ fun b _ => (continuous_xp_snd _).mul (continuous_flatZ_second _ _)
theorem cmm (c : ℕ) : Continuous fun q : PP r K × (FlatSectionIndex n r j → K) => mm n r j tw q.1 q.2 c := by
  unfold mm; split_ifs
  · exact (cv2 c).neg
  · exact ((((cFX _ _).sub (continuous_xp_fst _)).add (continuous_xp_snd _))).mul continuous_const
theorem csK (c : ℕ) : Continuous fun q : PP r K × (FlatSectionIndex n r j → K) => sK n r j tw q.1 q.2 c := by
  refine continuous_finsetSum _ fun b _ => Continuous.mul ?_ (continuous_flatK_second _ _)
  split_ifs
  · exact cmm tw _
  · exact continuous_const
theorem csY (c : ℕ) : Continuous fun q : PP r K × (FlatSectionIndex n r j → K) => sY n r j tw q.1 q.2 c := by
  refine continuous_finsetSum _ fun b _ => Continuous.mul ?_ (continuous_flatY_first _ _)
  split_ifs
  · exact cmm tw _
  · exact continuous_const
theorem cdY (i c : ℕ) : Continuous fun q : PP r K × (FlatSectionIndex n r j → K) => shearIncrementEntry n r j tw q.1 q.2 i c := by
  unfold shearIncrementEntry; split_ifs
  · exact (continuous_flatY_first _ _).mul (cv1 _)
  · exact ((cv1 _).add (cmm tw _)).add (csY tw _)
  · exact continuous_const
theorem cdX (i k : ℕ) : Continuous fun q : PP r K × (FlatSectionIndex n r j → K) => dX n r j tw q.1 q.2 i k := by
  unfold dX; split_ifs
  · exact ((continuous_flatY_first _ _).mul (continuous_xp_fst _)).neg
  · exact ((continuous_const.mul ((cv2 _).add (csK tw _))).add (continuous_xp_snd _)).sub (continuous_xp_fst _)
theorem continuous_shearIncrement : Continuous fun q : PP r K × (FlatSectionIndex n r j → K) => inc n r j tw q.1 q.2 := by
  refine continuous_pi fun s => ?_
  rcases s with ((p | (p | p)) | p)
  · exact cdX tw _ _
  · exact cdY tw _ _
  · exact continuous_const
  · exact continuous_const
end Cont

end ArtinGaloisProofs.TriangularShearMeasure
