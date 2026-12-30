import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Factor
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Points
import Gln.GaussianModel.AllRanks.ShtukaField.FarValues

noncomputable section
namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Grand.Far
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Laurent (Op Products)
open Grand.Volume (Exact)
open Grand.Variety (HasPoints)

theorem exists_sections {I D : Type} (𝒰 : Ultrafilter I) (π : I → D) :
    ∃ 𝒱 : Ultrafilter (D → I), ∀ S ∈ 𝒰, ∀ᶠ ω : D → I in 𝒱, ∀ᶠ i in 𝒰, ω (π i) ∈ S ∧ π (ω (π i)) = π i := by
  have : Nonempty I := (𝒰 : Filter I).nonempty_of_neBot
  have : ((𝒰 : Filter I).lift' fun S => {ω : D → I | ∀ᶠ i in 𝒰, ω (π i) ∈ S ∧ π (ω (π i)) = π i}).NeBot :=
    (lift'_neBot_iff fun _ _ l _ h => by exact Eventually.mono h fun _ => And.imp_left (l ·)).2 fun S m => by
      exact ⟨Function.invFunOn π S, mem_of_superset m fun i m => Function.invFunOn_pos (f := π) ⟨i, m, rfl⟩⟩
  exact ⟨@Ultrafilter.of _ _ this, fun S m => @Ultrafilter.of_le _ _ this _ (mem_lift' m)⟩

structure Base where
  𝒰 : Ultrafilter ℕ
  ξ : ℕ → ℝ
  tendsto : Tendsto ξ 𝒰 atTop

variable (L : Lin) [World L] [Arith L] {ι : Type} [Finite ι] {n : ℕ} [HasField n]

abbrev Kbar : CoverField L := .closure L

namespace Base
variable (B : Base)

theorem le_atTop : (B.𝒰 : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ le_cofinite_iff_eventually_ne.2 fun i =>
  (B.tendsto.eventually_ne_atTop (B.ξ i)).mono fun _ h e => h (e ▸ rfl)

theorem far : Tendsto B.ξ B.𝒰 (cocompact ℝ) := B.tendsto.mono_right atTop_le_cocompact

abbrev Field : Lin := FieldUltrapower B.𝒰 (Kbar L).lin

abbrev consts : SubField (B.Field L) := (Kbar L).powConsts B.𝒰

def graphs : Ultrafilter (Set.range B.ξ) := B.𝒰.map (Set.rangeFactorization B.ξ)

instance : Countable (Set.range B.ξ) := Set.countable_range _

theorem tendsto_graphs : Tendsto (Set.rangeFactorization B.ξ) B.𝒰 B.graphs := tendsto_map

def baseEmb : SitedFieldEmbedding (FieldUltrapower B.graphs (Kbar L).lin) (B.Field L) := FieldUltraproduct.reindex (fun _ => (Kbar L).lin) B.tendsto_graphs

def base : SubField (B.Field L) := (B.baseEmb L).range

variable {L}

theorem base_iff {X : (B.Field L).Sub ι} : B.base L X ↔ ∃ Z : ℝ → (Kbar L).lin.Sub ι, (ulim B.𝒰 fun i => Z (B.ξ i)) = X := by
  rw [base, SitedFieldEmbedding.range_apply]
  refine ⟨fun ⟨Y, e⟩ => ?_, fun ⟨Z, e⟩ => ⟨ulim _ fun d => Z d, e ▸ FieldUltraproduct.reindex_ultralimit ..⟩⟩
  obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
  refine ⟨Function.extend Subtype.val Y ⊥, ?_⟩
  rw [← e, baseEmb, FieldUltraproduct.reindex_ultralimit]
  exact congrArg _ (funext fun i => Subtype.val_injective.extend_apply Y ⊥ (Set.rangeFactorization B.ξ i))

theorem base_leg₁ (Z : (Kbar L).lin.Sub ι) : B.base L (udiag _ _ Z) := B.base_iff.2 ⟨fun _ => Z, by simp⟩

theorem base_leg₂ (Z : (Kbar L).lin.Sub ι) : B.base L (ulim _ fun i => (Kbar L).flow (B.ξ i) Z) := B.base_iff.2 ⟨((Kbar L).flow · Z), rfl⟩

theorem consts_le : B.consts L ≤ B.base L := by rintro _ _ _ ⟨C, -, rfl⟩; exact B.base_leg₁ _

instance : Exact (B.base L) := ⟨Exact.packings.mono B.consts_le, Exact.exchanges.mono B.consts_le le_rfl⟩

instance : HasPoints (Op (B.base L).lin) (Op (B.Field L)) := by
  obtain ⟨𝒱, h⟩ := exists_sections B.𝒰 (Set.rangeFactorization B.ξ)
  have t : Tendsto (fun p => p.1 p.2) (uiter 𝒱 fun _ => B.graphs).toFilter B.𝒰 := fun S m => eventually_uiter.2 ((h S m).mono fun _ h => h.mono fun _ => And.left)
  let j := (B.baseEmb L).codRestrict (B.base L) fun _ _ X => SitedFieldEmbedding.range_self _ X
  refine Variety.hasPoints_of_emb ((j.upow 𝒱).comp ((FieldUltraproduct.iterate 𝒱 (fun _ => B.graphs) fun _ _ => (Kbar L).lin).comp (FieldUltraproduct.reindex (fun _ => (Kbar L).lin) t))) fun C => ?_
  obtain ⟨Y, e⟩ := (SitedFieldEmbedding.range_apply _).1 ((B.base L).incl_mem C)
  obtain rfl : j Y = C := (B.base L).incl.isometry.injective (((B.base L).incl_toLin (SitedFieldEmbedding.range_self _ Y)).trans e)
  suffices FieldUltraproduct.iterate 𝒱 (fun _ => B.graphs) (fun _ _ => (Kbar L).lin) (FieldUltraproduct.reindex (fun _ => (Kbar L).lin) t (B.baseEmb L Y)) = udiag _ _ Y by
    rw [← e, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.comp_apply, this]; simp
  obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
  have := HasLim.comp Y fun p : (Set.range B.ξ → ℕ) × Set.range B.ξ => Set.rangeFactorization B.ξ (p.1 p.2)
  rw [baseEmb, FieldUltraproduct.reindex_ultralimit, FieldUltraproduct.reindex_ultralimit, FieldUltraproduct.iterate_ultralimit, ← ulim_const_eq_ultrapowerDiagonal]
  have := HasLim.outer (M := fun _ _ => (Kbar L).lin) (fun _ => B.graphs) fun p : (Set.range B.ξ → ℕ) × Set.range B.ξ => Y (Set.rangeFactorization B.ξ (p.1 p.2))
  exact ultralimit_congr₄ ((h _ univ_mem).mono fun ω h => ultralimit_congr₄ (h.mono fun _ h => congrArg Y h.2))

variable (L)

def flow : Powers.Flow (B.consts L) := let φ := (Kbar L).powScaling B.𝒰; ⟨φ.emb, φ.emb_one, φ.emb_mul, fun _ m => (φ.emb_const _ m).symm ▸ m⟩

def baseFlow : Powers.Flow (B.base L) := { B.flow L with
  emb_mem {_ _ t _} _ m := let ⟨Z, e⟩ := B.base_iff.1 m; B.base_iff.2 ⟨fun d => (Kbar L).flow t.log (Z d), by simp [← e, flow]⟩ }

variable (n) in
structure Point where
  pt : ℕ → FarPoint n
  tendsto : Tendsto pt B.𝒰 (generic (matrices L) n)
  density : Tendsto (fun i => (density (pt i).g).log - B.ξ i) B.𝒰 (𝓝 0)

end Base

variable {L}

theorem exists_val (X : (Sht (matrices L) n).Sub ι) : ∃ Y : FarPoint n → (Kbar L).lin.Sub ι, Sht.HasValues X fun x => (Kbar L).incl (Y x) :=
  let ⟨Y, h, _⟩ := Sht.exists_values X
  ⟨fun x => (Kbar L).field.toLin (Y x), by rwa [funext fun x => (Kbar L).field.incl_toLin (h.mem x)]⟩

def val (X : (Sht (matrices L) n).Sub ι) : FarPoint n → (Kbar L).lin.Sub ι := (exists_val X).choose

theorem hasValues_val (X : (Sht (matrices L) n).Sub ι) : Sht.HasValues X fun x => (Kbar L).incl (val X x) := (exists_val X).choose_spec

namespace Base.Point
variable {B : Base} (x : B.Point L n) (X : (Sht (matrices L) n).Sub ι)

abbrev generic : GenericPoint (matrices L) n := ⟨B.𝒰, B.le_atTop, x.pt, x.tendsto⟩

theorem exists_emb : ∃ σ : SitedFieldEmbedding (Sht (matrices L) n) (B.Field L), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), (Kbar L).incl.upow B.𝒰 (σ X) = x.generic.emb X :=
  ((Kbar L).incl.upow B.𝒰).exists_lift x.generic.emb fun _ _ X => (SitedFieldEmbedding.range_apply _).2 ⟨ulim _ fun i => val X (x.pt i), by simp [(hasValues_val X).emb_eq x.generic]⟩

def emb : SitedFieldEmbedding (Sht (matrices L) n) (B.Field L) := x.exists_emb.choose

theorem incl_emb : (Kbar L).incl.upow B.𝒰 (x.emb X) = x.generic.emb X := x.exists_emb.choose_spec X

theorem emb_eq : x.emb X = ulim B.𝒰 fun i => val X (x.pt i) :=
  ((Kbar L).incl.upow B.𝒰).isometry.injective ((x.incl_emb X).trans (by simp [(hasValues_val X).emb_eq x.generic]))

theorem emb_const (C : (Const L).Sub ι) : x.emb (Sht.const _ n C) = (Kbar L).powConst B.𝒰 C :=
  ((Kbar L).incl.upow B.𝒰).isometry.injective ((x.incl_emb _).trans (by simp [CoverField.powConst, GenericPoint.const]))

theorem emb_flow (t : ℝ) : x.emb ((Sht.scaling _ n).emb t X) = (B.flow L).emb t (x.emb X) :=
  ((Kbar L).incl.upow B.𝒰).isometry.injective ((x.incl_emb _).trans (((hasValues_val X).emb_flow x.generic _).trans (by simp [x.emb_eq, flow])))

variable [NeZero n] {Z : (Kbar L).lin.Sub ι} (z : legField L n ((Kbar L).incl Z))
include z

theorem emb_leg₁ : x.emb (Sht.leg₁ L n ((Kbar L).incl Z)) = udiag _ _ Z :=
  ((Kbar L).incl.upow B.𝒰).isometry.injective ((x.incl_emb _).trans ((Sht.emb_leg₁ z _).trans (by simp)))

theorem emb_leg₂ : x.emb (Sht.leg₂ L n ((Kbar L).incl Z)) = ulim _ fun i => (Kbar L).flow (B.ξ i) Z := by
  refine ((Kbar L).incl.upow B.𝒰).isometry.injective ((x.incl_emb _).trans ((Sht.emb_leg₂ z _).trans ?_))
  have t := ((((closedFlow L).continuous ((Kbar L).closure_incl Z)).tendsto 0).comp x.density).dist (tendsto_const_nhds (x := frob L 0 ((Kbar L).incl Z)))
  suffices (ulim B.𝒰 fun i => frob L (Far.density (x.pt i).g).log ((Kbar L).incl Z)) = ulim B.𝒰 fun i => frob L (B.ξ i) ((Kbar L).incl Z) by simpa
  refine ultralimit_eq_iff.2 (Tendsto.congr (fun i => ?_) (t.trans_eq (congrArg _ (dist_self _))))
  change dist (frob L _ ((Kbar L).incl Z)) _ = _
  simp only [← CoverField.incl_flow, (Kbar L).incl.isometry.dist_eq]
  rw [← ((Kbar L).flow (B.ξ i)).isometry.dist_eq]; simp only [CoverField.flow_flow, add_sub_cancel, add_zero]

end Base.Point
end FormsAsCovers.Powers.Shtuka
