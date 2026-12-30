import Mathlib
import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Main
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.Shtuka₂
open FiniteCoverTheory.Flags MeasureTheory ProbabilityTheory

section
variable {Ω ι : Type}

def ent (q : Setoid Ω) : ℝ := (∑ᶠ x, Real.log (Nat.card Ω / Nat.card {y // q x y})) / Nat.card Ω

def IsChart (q : ι → Setoid Ω) : Prop := Function.Bijective fun x k => Quotient.mk (q k) x

def IsEquipartitionReading (q : Setoid Ω) : Prop := ∀ x x', Nat.card {y // q x y} = Nat.card {y // q x' y}

def complete (q : Setoid Ω) : Fin 2 → Setoid Ω := ![q, Classical.epsilon fun r => IsChart ![q, r]]

end

structure Spaces where
  L : Type → Type
  [rankLat : ∀ Ω, CompleteLattice (L Ω)]
  [rankLatRk : ∀ Ω, GaussianFoundations.RankLattice (L Ω)]
  [rankLatCs : ∀ Ω, CompleteSpace (L Ω)]
  map {Ω Ω' : Type} : Ω ≃ Ω' → L Ω → L Ω'
  inl {Ω : Type} (Ω' : Type) : L Ω → L (Ω × Ω')
  chart {Ω ι : Type} : (ι → Setoid Ω) → (ι → ℝ) → GaussianFoundations.Flag (L Ω)

attribute [instance] Spaces.rankLat Spaces.rankLatRk Spaces.rankLatCs

namespace Spaces
variable (S : Spaces) {Ω Ω' : Type}

abbrev Flag (Ω : Type) := GaussianFoundations.Flag (S.L Ω)

def inr (Ω) (X : S.L Ω') : S.L (Ω × Ω') := S.map (.prodComm _ _) (S.inl Ω X)
theorem inr_apply (Ω) (X : S.L Ω') : S.inr Ω X = S.map (.prodComm _ _) (S.inl Ω X) := rfl

def move (e : Ω ≃ Ω') (y : S.Flag Ω) : S.Flag Ω' := flagImage₂ (S.map e) y

def oplus (y : S.Flag Ω) (y' : S.Flag Ω') : S.Flag (Ω × Ω') := (flagImage₂ (S.inl Ω') y + flagImage₂ (S.inr Ω) y')

def read (q : Setoid Ω) : S.Flag Ω := S.chart (complete q) ![1, 0]

def whole (Ω : Type) (b : ℝ) : S.Flag Ω := S.chart (fun _ : Unit => ⊥) fun _ => b

def quot {X : Type} [AddCommGroup X] (A : AddSubgroup X) : S.Flag X := S.read (QuotientAddGroup.leftRel A)

def Exact : Prop := ∀ {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (X : S.L Ω) (Y : S.L Ω'),
  GaussianFoundations.rk (S.inl Ω' X ⊓ S.inr Ω Y) = GaussianFoundations.rk X * GaussianFoundations.rk Y

end Spaces

structure System extends Spaces where
  total_eq (Ω) : GaussianFoundations.rk (⊤ : L Ω) = 1
  exists_map {Ω Ω'} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') : ∃ g : GaussianFoundations.Flag.Map (L Ω) (L Ω'), g.IsEmb ∧ ⇑g = map e
  map_refl {Ω} [Finite Ω] [Nonempty Ω] (X : L Ω) : map (.refl Ω) X = X
  map_trans {Ω Ω' Ω''} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') (f : Ω' ≃ Ω'') (X) : map (e.trans f) X = map f (map e X)
  exists_inl (Ω Ω') [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] : ∃ g : GaussianFoundations.Flag.Map (L Ω) (L (Ω × Ω')), g.IsEmb ∧ ⇑g = inl Ω'
  map_inl {Ω Ω' Γ Γ'} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] (e : Ω ≃ Ω') (f : Γ ≃ Γ') (X) :
    map (e.prodCongr f) (inl Γ X) = inl Γ' (map e X)
  assoc {Ω Ω' Ω''} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ω''] [Nonempty Ω''] (X : L Ω) :
    map (.prodAssoc Ω Ω' Ω'') (inl Ω'' (inl Ω' X)) = inl (Ω' × Ω'') X
  unit {Ω} [Finite Ω] [Nonempty Ω] (X : L Ω) : map (.prodPUnit Ω) (inl Unit X) = X
  pair_chart' {Ω ι} [Finite Ω] [Nonempty Ω] [Fintype ι] {q : ι → Setoid Ω} (c c') : IsChart q →
    GaussianFoundations.Flag.pair (chart q c) (chart q c') = ∑ k, c k * c' k * ent (q k)
  law_chart {Ω ι} [Finite Ω] [Nonempty Ω] [Fintype ι] {q : ι → Setoid Ω} (c) : IsChart q →
    (chart q c).law = gaussianReal 0 (∑ k, c k ^ 2 * ent (q k)).toNNReal
  chart_congr {Ω ι ι'} [Finite Ω] [Nonempty Ω] [Finite ι] [Finite ι'] {q : ι → Setoid Ω} {q' : ι' → Setoid Ω} {c c'} :
    IsChart q → IsChart q' → (∀ (t : ℝ) x y, (∀ k, t ≤ c k → q k x y) ↔ ∀ k, t ≤ c' k → q' k x y) →
    chart q c = chart q' c'
  dist_read {Ω} [Finite Ω] [Nonempty Ω] {q q' : Setoid Ω} : IsEquipartitionReading q → IsEquipartitionReading q' →
    dist (toSpaces.read q) (toSpaces.read q') ≤ 10000 * √(2 * ent (q ⊓ q') - ent q - ent q')
  move_chart {Ω Ω' ι} [Finite Ω] [Nonempty Ω] [Finite ι] (e : Ω ≃ Ω') {q : ι → Setoid Ω} (c) : IsChart q →
    toSpaces.move e (chart q c) = chart (fun k => (q k).comap e.symm) c
  oplus_chart {Ω Ω' ι ι'} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite ι] [Finite ι']
      {q : ι → Setoid Ω} {q' : ι' → Setoid Ω'} (c c') : IsChart q → IsChart q' →
    toSpaces.oplus (chart q c) (chart q' c') =
      chart (Sum.elim (fun k => (q k).comap Prod.fst) fun k => (q' k).comap Prod.snd) (Sum.elim c c')

structure System.Hom (S T : System) where
  sub {Ω : Type} : S.L Ω → T.L Ω
  exists_sub (Ω) [Finite Ω] [Nonempty Ω] : ∃ g : GaussianFoundations.Flag.Map (S.L Ω) (T.L Ω), g.IsSpec ∧ ⇑g = sub
  sub_map {Ω Ω'} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') (X) : sub (S.map e X) = T.map e (sub X)
  sub_inl {Ω Ω'} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (X : S.L Ω) : sub (S.inl Ω' X) = T.inl Ω' (sub X)
  indep {Ω Ω'} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (X : S.L Ω) (Y : T.L Ω') :
    GaussianFoundations.rk (T.inl Ω' (sub X) ⊓ T.inr Ω Y) = GaussianFoundations.rk X * GaussianFoundations.rk Y
  push_chart {Ω ι} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (c) : IsChart q →
    flagImage₂ sub (S.chart q c) = T.chart q c

def System.Hom.flag {S T : System} {Ω : Type} (f : S.Hom T) (y : S.Flag Ω) : T.Flag Ω := flagImage₂ f.sub y

def System.Hom.id {S : System} (h : S.Exact) : S.Hom S :=
  ⟨fun X => X, fun _ _ _ => ⟨.id, GaussianFoundations.Flag.Map.IsEmb.id.toIsSpec, rfl⟩, fun _ _ => rfl, fun _ => rfl, h,
    fun _ _ => FiniteCoverTheory.Flags.push_id _⟩

namespace System
variable (S : System) {T : System} {Ω Ω' : Type} [Finite Ω] [Nonempty Ω]

def mapM (e : Ω ≃ Ω') : GaussianFoundations.Flag.Map (S.L Ω) (S.L Ω') := (S.exists_map e).choose.copy _ (S.exists_map e).choose_spec.2
@[simp] theorem coe_mapM (e : Ω ≃ Ω') : ⇑(S.mapM e) = S.map e := rfl
theorem embed_map (e : Ω ≃ Ω') : (S.mapM e).IsEmb := by
  rw [mapM, GaussianFoundations.Flag.Map.copy_eq]; exact (S.exists_map e).choose_spec.1
theorem move_eq (e : Ω ≃ Ω') (y : S.Flag Ω) : S.move e y = GaussianFoundations.Flag.map y (S.mapM e) := FiniteCoverTheory.Flags.flagImage_eq_map y (S.mapM e)

def inlFlagMap (Ω' : Type) [Finite Ω'] [Nonempty Ω'] : GaussianFoundations.Flag.Map (S.L Ω) (S.L (Ω × Ω')) := (S.exists_inl Ω Ω').choose.copy _ (S.exists_inl Ω Ω').choose_spec.2
def inrFlagMap (Ω' : Type) [Finite Ω'] [Nonempty Ω'] : GaussianFoundations.Flag.Map (S.L Ω) (S.L (Ω' × Ω)) := ((S.mapM (.prodComm _ _)).comp (S.inlFlagMap Ω')).copy (S.inr Ω') rfl

variable [Finite Ω'] [Nonempty Ω']
@[simp] theorem coe_inlFlagMap : ⇑(S.inlFlagMap (Ω := Ω) Ω') = S.inl Ω' := rfl
@[simp] theorem coe_inrFlagMap : ⇑(S.inrFlagMap (Ω := Ω) Ω') = S.inr Ω' := rfl
variable (Ω Ω') in
theorem embed_inl : (S.inlFlagMap (Ω := Ω) Ω').IsEmb := by
  rw [inlFlagMap, GaussianFoundations.Flag.Map.copy_eq]; exact (S.exists_inl Ω Ω').choose_spec.1
theorem inrFlagMap_eq : S.inrFlagMap (Ω := Ω) Ω' = (S.mapM (.prodComm _ _)).comp (S.inlFlagMap Ω') := rfl
theorem flagImage_inl (y : S.Flag Ω) : FiniteCoverTheory.Flags.flagImage₂ (S.inl Ω') y = GaussianFoundations.Flag.map y (S.inlFlagMap Ω') := FiniteCoverTheory.Flags.flagImage_eq_map y (S.inlFlagMap Ω')
theorem flagImage_inr (y : S.Flag Ω) : FiniteCoverTheory.Flags.flagImage₂ (S.inr Ω') y = GaussianFoundations.Flag.map y (S.inrFlagMap Ω') := FiniteCoverTheory.Flags.flagImage_eq_map y (S.inrFlagMap Ω')
theorem oplus_eq_map (y : S.Flag Ω) (y' : S.Flag Ω') : S.oplus y y' = GaussianFoundations.Flag.map y (S.inlFlagMap Ω') + GaussianFoundations.Flag.map y' (S.inrFlagMap Ω) := by
  rw [Spaces.oplus, S.flagImage_inl, S.flagImage_inr]
end System

namespace System.Hom
variable {S T : System} (f : S.Hom T) {Ω : Type} [Finite Ω] [Nonempty Ω]

def subFlagMap : GaussianFoundations.Flag.Map (S.L Ω) (T.L Ω) := (f.exists_sub Ω).choose.copy _ (f.exists_sub Ω).choose_spec.2
@[simp] theorem coe_subFlagMap : ⇑(f.subFlagMap (Ω := Ω)) = f.sub := rfl
variable (Ω) in
theorem grade : (f.subFlagMap (Ω := Ω)).IsSpec := by
  rw [subFlagMap, GaussianFoundations.Flag.Map.copy_eq]; exact (f.exists_sub Ω).choose_spec.1
theorem flag_eq_map (y : S.Flag Ω) : f.flag y = GaussianFoundations.Flag.map y f.subFlagMap := FiniteCoverTheory.Flags.flagImage_eq_map y f.subFlagMap
end System.Hom

end FiniteCoverTheory.Shtuka₂
