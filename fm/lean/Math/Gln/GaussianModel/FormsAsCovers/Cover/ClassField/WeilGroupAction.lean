import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Points
import Gln.GaussianModel.LanglandsGroup.CountableCovers.Main

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology Powers
open Grand.Far (Const)
open Shtuka (Kbar)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] {ι : Type} [Finite ι] {F : CoverField L}

variable (F) in
theorem le_bar : F.field ≤ (Kbar L).field := F.le_closure

variable (F) in
abbrev toBar : SitedFieldEmbedding F.lin (Kbar L).lin := SubField.inclusion (le_bar F)

variable (F) in
structure Weil where
  Z : GaussianFoundations.Flow
  N : Integers.Cover (thetaCode L) Z
  eq : N.field = F.field

abbrev Weil.of {Z} (N : Integers.Cover (thetaCode L) Z) : Weil (.of N) := ⟨Z, N, rfl⟩

instance : Nonempty (Weil (Kbar L)) :=
  have ⟨Z, N, abs⟩ := LanglandsGroupTheory.Countable.exists_absolute (thetaCode L)
  ⟨Z, N, (exists_act_frob N 0).1.antisymm (IsClosure.le abs (closedFlow L).isClosure.1)⟩

variable (L) in
def absolute : Weil (Kbar L) := Classical.arbitrary _

theorem rich_of_le [Complete Ω] {k E : SubField Ω} [Volume.Exact k] (le : k ≤ E) : E.Rich :=
  have : Volume.Exact E := ⟨Volume.Exact.packings.mono le, Volume.Exact.exchanges.mono le le_rfl⟩
  Volume.Exact.rich _

theorem le_of_hasRoots [Complete Ω] (a : SitedFieldEmbedding (Kbar L).lin Ω) {E : SubField Ω} (h : a.range.HasRoots E) : E ≤ a.range := by
  have rich := rich_of_le (le_top (a := (Kbar L).consts))
  have := Integers.isClosure_of_le (closedFlow L).isClosure (intField_le_closure L) le_rfl
  refine le_sup_right.trans (((IsClosure.of_image (N := ⊤) (Kbar L).incl ?_ rich).image a).le (h.isGaloisExt (rich.packings.image a)))
  rwa [show SubField.image (Kbar L).incl ⊤ = _ from SubField.range_incl _]

namespace Weil
variable (G : Weil F) (X : F.lin.Sub ι)

theorem mem : G.N.field (F.incl X) := G.eq.ge (F.field.incl_mem X)

theorem exists_act : ∃ ρ : Action G.Z F.lin, ∀ {ι : Type} [Finite ι] (z) (X : F.lin.Sub ι), F.incl (ρ z X) = G.N.act z (F.incl X) :=
  ⟨⟨fun z => ((G.N.act z).after F.incl fun _ _ => G.mem).codRestrict F.field fun _ _ X => G.eq.le (G.N.act.mem z (G.mem X)),
    fun X => F.incl.eq_iff.1 (by simp [G.mem]), fun _ _ X => F.incl.eq_iff.1 (by simp [G.mem]),
    fun X => F.incl.isometry.isEmbedding.continuous_iff.2 (by simpa [Function.comp_def] using G.N.act.continuous (G.mem X))⟩, by simp⟩

def act : Action G.Z F.lin := G.exists_act.choose

@[simp] theorem incl_act (z) : F.incl (G.act z X) = G.N.act z (F.incl X) := G.exists_act.choose_spec z X

@[simp] theorem act_const (z) (C : (Const L).Sub ι) : G.act z (F.const C) = F.const C :=
  F.incl.eq_iff.1 (by simpa using G.N.act.const z ((Integers.constants L).incl_mem C))

theorem ext_act {a b : G.Z} (pos : G.Z.pos a = G.Z.pos b) (h : ∀ (ι : Type) [Finite ι] (X : F.lin.Sub ι), G.act a X = G.act b X) : a = b :=
  mul_inv_eq_one.1 (G.N.faithful _ (by simp [pos]) fun _ _ X m => by
    obtain ⟨X, rfl⟩ := F.field.exists_incl (G.eq.le m)
    exact (G.incl_act X _).symm.trans (by rw [Action.mul_apply, h, Action.inv_apply_apply]))

def time (t : ℝ) : G.Z := (exists_act_frob G.N t).2.choose

@[simp] theorem pos_time (t) : G.Z.pos (G.time t) = t := (exists_act_frob G.N t).2.choose_spec.1

@[simp] theorem act_time (t) : G.act (G.time t) X = F.flow t X :=
  F.incl.eq_iff.1 (by rw [incl_act, CoverField.incl_flow]; exact (exists_act_frob G.N t).2.choose_spec.2 (G.mem X))

theorem time_add (s t) : G.time (s + t) = G.time s * G.time t := G.ext_act (by simp) (by simp [Action.mul_apply, add_comm])

@[simp] theorem time_zero : G.time 0 = 1 := G.ext_act (by simp) (by simp [Action.one_apply])

abbrev gal : Action G.Z.ker F.lin := G.act.restrict _

theorem fixed_gal : G.gal.fixed X ↔ intField L (F.incl X) := by
  rw [Action.fixed_apply]; simp only [Action.restrict_apply, ← F.incl.eq_iff, incl_act]
  exact (G.N.galExt.fixed_iff.trans (and_iff_right (G.mem X))).symm

theorem conjugate (σ τ : SitedFieldEmbedding F.lin Ω) (h : ∀ (ι : Type) [Finite ι] (X : F.lin.Sub ι), intField L (F.incl X) → τ X = σ X) :
    ∃ g : G.Z.ker, ∀ {ι : Type} [Finite ι] (X : F.lin.Sub ι), τ X = σ (G.act g X) :=
  G.gal.conjugate σ.toPoint τ.toPoint fun _ _ X m => h _ X ((G.fixed_gal X).1 m)

theorem rich_fixedField : G.gal.fixed.Rich := rich_of_le (k := F.consts) ((SitedFieldEmbedding.range_le _).2 (by simp))

include G in
theorem hasRoots [Complete Ω] (σ : SitedFieldEmbedding F.lin Ω) {E : SubField Ω} (h : ∀ (ι : Type) [Finite ι] (X : F.lin.Sub ι), intField L (F.incl X) → E (σ X)) : E.HasRoots σ.range :=
  G.gal.isGalois.hasRoots G.rich_fixedField σ fun _ _ X m => h _ X ((G.fixed_gal X).1 m)

theorem act_flow (G : Weil (Kbar L)) (z t) (X : (Kbar L).lin.Sub ι) : G.act z ((Kbar L).flow t X) = (Kbar L).flow t (G.act z X) := (Kbar L).incl.eq_iff.1 <| by
  simp only [incl_act, CoverField.incl_flow]
  exact ((closedFlow L).central ((G.N.act z).restrict G.eq.ge) (fun _ _ _ => G.N.act.const z)
    ((PartialFieldEmb.range_le _).2 fun _ _ _ m => G.eq.le (G.N.act.mem z (G.eq.ge m))) t ((Kbar L).closure_incl X)).symm

variable (n : ℕ) [HasField n]

def overLeg : Subgroup G.Z.ker := G.gal.fixing ((legField L n).preimage F.incl)

variable {G n} in
theorem mem_overLeg {g} : g ∈ G.overLeg n ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.lin.Sub ι⦄, legField L n (F.incl X) → G.act g X = X := .rfl

theorem index_overLeg (G : Weil (Kbar L)) : (G.overLeg n).index = Module.finrank ℚ (Fld n) := by
  obtain ⟨M, Γ, _, _, _, _, E, H, index, iff⟩ := degree_coverField L (embeddingInAlgebraicClosure₂ n)
  have le : M ≤ (Kbar L).field := (closedFlow L).isClosure.le E.isGaloisExt
  obtain ⟨f, -, onto, res⟩ := E.exists_onto G.N.galExt (.refl _) (by simp) (by simpa using le.trans G.eq.ge)
  rw [← index, ← H.index_comap_of_surjective onto]; congr 1; ext g
  simp only [mem_overLeg, ← (Kbar L).incl.eq_iff, incl_act]
  refine ⟨fun h => E.subgroup (isClosed_discrete _) fun _ _ X m fix => ?_, fun h _ _ X m => (res g ((iff _ _).1 m).1).trans (((iff _ _).1 m).2 _ h)⟩
  obtain ⟨X, rfl⟩ := SubField.exists_incl _ (le m)
  exact (res g m).symm.trans (h ((iff _ _).2 ⟨m, fix⟩))

end Weil
end FormsAsCovers.Cover.ClassField
