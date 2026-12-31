import Gln.GaussianModel.AllRanks.Weight.AbstractWeights
import Gln.GaussianModel.AllRanks.Weight.Curve
import Gln.GaussianModel.AllRanks.Weight.Operators

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set
open Maass (HaarGroup)

variable {E E' : Type} [VField E] [VField E'] {G : HaarGroup}

def rksQuot (s : ℝ) (X : (lin E).Sub Unit) (a : E) : ℝ := ⨅ b : {b : E // ran b ≤ X}, rks s (a - b)

def lenQuot (s : ℝ) (X : (lin E).Sub Unit) (a : E) : ℝ := ∫ r in Ioc 0 s, rksQuot r X a

namespace FunField

variable (F : FunField (lin E) G)

structure VPoint (E' : Type) [VField E'] where
  hom : E →ᵥ E'
  pt : Point F.K (lin E')
  pt_emb {ι : Type} [Finite ι] (X : (lin E).Sub ι) : pt (F.emb X) = linEmb hom.toOpHom X

attribute [simp] VPoint.pt_emb

@[ext] structure Space where
  lenQuot : ℝ → F.K.Sub Unit → 𝒪 E → ℝ
  out : ∃ (E' : Type) (_ : VField E') (x : F.VPoint E'), ∀ s B a, lenQuot s B a = Grand.lenQuot s (x.pt B) (x.hom a)

instance : TopologicalSpace F.Space := .induced Space.lenQuot inferInstance
instance : MeasurableSpace F.Space := borel _
instance : BorelSpace F.Space := ⟨rfl⟩

@[ext] structure System where
  N : (lin E).Sub Unit
  B : F.K.Sub Unit
  bdl : F.var.Subbundle₃ B
  lt : B < F.emb N

variable {F}

def VPoint.space (x : F.VPoint E') : F.Space := ⟨_, E', _, x, fun _ _ _ => rfl⟩

@[simp] theorem VPoint.lenQuot_space (x : F.VPoint E') (s B a) : x.space.lenQuot s B a = lenQuot s (x.pt B) (x.hom a) := rfl

namespace Space

theorem exists_point (x : F.Space) : ∃ (E' : Type) (_ : VField E') (y : F.VPoint E'), y.space = x :=
  let ⟨E', _, y, h⟩ := x.out; ⟨E', _, y, by ext; simp [h]⟩

theorem isEmbedding : Topology.IsEmbedding (lenQuot (F := F)) := ⟨⟨rfl⟩, fun _ _ => Space.ext⟩

instance instT2Space : T2Space F.Space := isEmbedding.t2Space

theorem tendsto_iff {I : Type*} {l : Filter I} {x : I → F.Space} {y : F.Space} :
    l.Tendsto x (nhds y) ↔ ∀ s B a, l.Tendsto (fun i => (x i).lenQuot s B a) (nhds (y.lenQuot s B a)) := by
  simp [isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]

@[fun_prop] theorem continuous_lenQuot (s B a) : Continuous fun x : F.Space => x.lenQuot s B a :=
  continuous_iff_continuousAt.2 fun _ => tendsto_iff.1 Filter.tendsto_id s B a

end Space

namespace System

variable (S : F.System)

def unit : ℝ := rk S.N - rk S.B

def deg : ℝ := F.var.ht S.B / S.unit

theorem unit_pos : 0 < S.unit := by simpa [unit] using rk_strictMono S.lt

theorem deg_nonneg : 0 ≤ S.deg := div_nonneg (F.var.ht_nonneg S.bdl) S.unit_pos.le

def exponent (a : 𝒪 E) (η : ℝ) : C(F.Space, ℝ) := ⟨fun x => η - x.lenQuot η S.B a / S.unit, by fun_prop⟩

theorem exponent_apply (a η x) : S.exponent a η x = η - x.lenQuot η S.B a / S.unit := rfl

abbrev Zeros (Y : (lin E).Sub Unit) (m D : ℝ) : Prop := HasZeros F.var (F.emb S.N) S.B (F.emb Y) m D

end System

variable (F) in
structure Capped where
  sys : F.System
  op : 𝒪 E
  cap : ℝ
  le : ran (op : E) ≤ sys.N
  pos : 0 < cap

def Capped.masses (b : F.Capped) (Z : Set F.Space) : Set ℝ := insert 0 {r | ∃ Y m D τ, b.sys.Zeros Y m D ∧ ran (b.op : E) ≤ Y ∧ 0 < τ ∧
  {x | τ * b.cap ≤ b.sys.exponent b.op b.cap x} ⊆ Z ∧ r = m - τ * D}

theorem System.zeros_le_deg {S : F.System} {Y m D} (h : S.Zeros Y m D) : m ≤ S.deg :=
  (le_div_iff₀' S.unit_pos).2 <| by simpa [unit] using (F.var.ht_nonneg (Class.inf _ S.bdl (F.bundle_emb Y))).trans (h.ht_inf_le S.lt)

theorem Capped.bddAbove (b : F.Capped) (Z) : BddAbove (b.masses Z) :=
  .insert _ ⟨b.sys.deg, fun _ ⟨_, _, _, _, z, _, p, _, e⟩ => by nlinarith [System.zeros_le_deg z, z.nonneg]⟩

variable (F)

@[reducible] def cappedLattices : CappedLatticeSystems F.Space where
  Sys := F.System
  deg := System.deg
  deg_nonneg := System.deg_nonneg
  Basic := F.Capped
  sys := Capped.sys
  fn b := b.sys.exponent b.op b.cap
  trap b Z := sSup (b.masses Z)
  basicInnerMassNonneg b Z := le_csSup (b.bddAbove Z) (mem_insert ..)
  capturedWeight_mono b _ Z l := csSup_le_csSup (b.bddAbove Z) (insert_nonempty ..) <|
    insert_subset_insert fun _ ⟨Y, m, D, τ, z, y, p, s, e⟩ => ⟨Y, m, D, τ, z, y, p, s.trans l, e⟩

abbrev Weight := F.cappedLattices.Weight

variable {F}

theorem Capped.le_capturedWeight (b : F.Capped) {Y m D τ Z} (z : b.sys.Zeros Y m D) (l : ran (b.op : E) ≤ Y) (p : 0 < τ)
    (s : {x | τ * b.cap ≤ b.sys.exponent b.op b.cap x} ⊆ Z) : m - τ * D ≤ (F.cappedLattices.basic b).trap Z :=
  le_csSup (b.bddAbove Z) (.inr ⟨Y, m, D, τ, z, l, p, s, rfl⟩)

instance {ι : Type} [Finite ι] : MulAction 𝔖 (F.K.Sub ι) where
  smul g A := perm g A
  one_smul := perm_one
  mul_smul := perm_mul

instance {ι : Type} [Finite ι] : Nominal (F.K.Sub ι) := ⟨fun A => let ⟨T, c, e⟩ := Sited.exists_fixed A; ⟨T, subset_univ _, c, e⟩⟩

theorem smul_eq_perm {ι : Type} [Finite ι] (g : 𝔖) (A : F.K.Sub ι) : g • A = perm g A := rfl

end FunField

end Grand
