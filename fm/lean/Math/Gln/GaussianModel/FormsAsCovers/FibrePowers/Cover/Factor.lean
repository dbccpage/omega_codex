import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Square
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Units
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.Defs
import Gln.GaussianModel.AllRanks.Heights.RationalPowers

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Finset Filter Topology Cover
open Grand.Volume (Exact IsUnits)
open Grand.Variety (late)
variable {L : Lin} [World L] [Arith L] {ι : Type} [Finite ι] {D : ℝ}

namespace Cover
variable (L)

def two (t : ℝ) : InvertibleMatrixClass L := matrixClass (numPow (matrices L) 2 t)

theorem isRay_two : IsRay (two L) (Real.log 2) := by
  refine ⟨by simp [two, numPow_zero], fun s t => ?_, fun t => ⟨_, InvertibleMatrixClass.size_matrixClass.2 (.of_height_le₂ (bounded_numPow_graph ..) le_rfl)⟩,
    fun t Λ l => by simpa [two, InvertibleMatrixClass.tilt_matrixClass] using tiltHt_numPow (matrices L) 2 t l⟩
  have mul (s t) : two L s * two L t = two L (s + t) := by
    rw [two, two, two, numPow_add]; exact .symm <| matrixClass_mul_of_indep ⟨∅, on_numPow (matrices L) 2 s, On.mono (on_numPow (matrices L) 2 t) (Set.empty_subset _)⟩
  rw [mul, disc, div_eq_mul_inv, show (two L (s + t))⁻¹ = two L (-(s + t)) by simp only [two, numPow_neg, matrixClass_inv], mul]
  simp [two, numPow_zero, InvertibleMatrixClass.tilt_one]

variable {L}

omit [Arith L] in
theorem tilt_stay (X : InvertibleMatrixClass L) {Λ} (l : 0 ≤ Λ) : (InvertibleMatrixClass.emb (stay L).toFieldEmbedding X).tilt Λ = X.tilt Λ := (InvertibleMatrixClass.tilt_emb ..).trans <|
  tendsto_nhds_unique (ModelUltralimit.tendsto_tiltHt (to_stay X.graph) l) (by simp [InvertibleMatrixClass.tilt])

omit [Arith L] in
theorem disc_stay (X Y : InvertibleMatrixClass L) : disc (InvertibleMatrixClass.emb (stay L).toFieldEmbedding X) (InvertibleMatrixClass.emb (stay L).toFieldEmbedding Y) = disc X Y := by
  rw [disc, ← emb_div, tilt_stay _ zero_le_one, disc]

theorem isRay_stay : IsRay (fun t => InvertibleMatrixClass.emb (stay L).toFieldEmbedding (two L t)) (Real.log 2) := by
  have r := isRay_two L
  refine ⟨by simp [r.zero], fun s t => by rw [← map_mul, disc_stay, r.add], fun t => ?_, fun t Λ l => by rw [tilt_stay _ l, r.tilt t l]⟩
  simp only [two, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.size_matrixClass, Auto.graph_hom]
  exact ⟨_, .of_height_le₂ ((stay L).bdl_iff.2 (bounded_numPow_graph ..)) le_rfl⟩

end Cover

namespace CoverField
variable {F : CoverField L}

variable (F) in
structure Two where
  x : ℕ → InvertibleMatrixClass F.lin
  tendsto (t) : Tendsto (fun i => disc (InvertibleMatrixClass.emb F.incl (InvertibleMatrixClass.emb (F.flow t) (x i))) (two L t.exp)) atTop (𝓝 0)

theorem two_of_imitates {n : ℕ} [HasField n] (le : legField L n ≤ F.field) {x : ℕ → InvertibleMatrixClass L} (h : Graph.Imitates (.mk0 (2 : Fld n) two_ne_zero) atTop x) :
    ∃ 𝓣 : F.Two, ∀ i, InvertibleMatrixClass.emb F.incl (𝓣.x i) = x i := by
  have m (i) : F.field (x i).rep.1.graph := le (h.mem i)
  refine ⟨⟨fun i => (x i).map F.field.toLin, fun t => tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (disc_nonneg ..), fun ε p => ?_⟩⟩,
    fun i => (InvertibleMatrixClass.emb_eq _ (by rw [Auto.graph_map _ (m i)]; exact F.field.incl_toLin (m i))).trans (x i).matrixClass_rep⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (t.exp + 1)
  refine (h.near δ δ0).mono fun i near => lt_of_le_of_lt (le_trans (le_of_eq ?_) (near t).disc_le) (by linarith)
  congr 1
  · rw [← InvertibleMatrixClass.emb_comp]
    refine InvertibleMatrixClass.emb_eq _ ?_
    rw [Auto.graph_map _ (m i), Auto.graph_map _ (F.le_closure (m i)), SitedFieldEmbedding.comp_apply, incl_flow]
    exact congrArg _ (F.field.incl_toLin (m i))
  · exact congrArg (fun x => matrixClass (number _ x)) (funext fun _ => by simp [FarCycle.powAt, powSeq, map_ofNat])

namespace Two
variable (𝓣 : F.Two)

theorem follows : Follows F.scaling F.height 𝓣.x (Real.log 2) := ⟨two L, isRay_two L, fun t p => by
  have := (𝓣.tendsto t.log).mono_left Nat.hyperfilter_le_atTop
  rwa [Real.exp_log p] at this⟩

theorem tendsto_leg₁ (t) : Tendsto (fun i => disc (InvertibleMatrixClass.emb (F.sight.comp (F.leg₁.comp (F.flow t))) (𝓣.x i)) (InvertibleMatrixClass.emb (stay L).toFieldEmbedding (two L t.exp))) late (𝓝 0) := by
  rw [show F.sight.comp (F.leg₁.comp (F.flow t)) = (stay L).toFieldEmbedding.comp (F.incl.comp (F.flow t)) from SitedFieldEmbedding.ext fun _ _ _ => F.sight_leg₁ _]
  simpa only [InvertibleMatrixClass.emb_comp, disc_stay] using (𝓣.tendsto t).mono_left Nat.hyperfilter_le_atTop

theorem tendsto_leg₂ (t) : Tendsto (fun i => disc (InvertibleMatrixClass.emb (F.sight.comp (F.leg₂.comp (F.flow t))) (𝓣.x i)) 1) late (𝓝 0) :=
  tendsto_const_nhds.congr fun i => by
    rw [disc, div_one, InvertibleMatrixClass.tilt_emb, tiltHt_neutral zero_le_one]; simpa using F.neutral_frozen _

def legs (j : Fin 2) (i : ℕ) : InvertibleMatrixClass F.Sq := InvertibleMatrixClass.emb (![F.leg₁, F.leg₂] j) (𝓣.x i)

theorem follows_legs (l j : Fin 2) : Follows F.sqScaling (![F.height₁, F.height₂] l) (𝓣.legs j) (if j = l then Real.log 2 else 0) := by
  have key {σ : SitedFieldEmbedding F.Sq (ConstantUltralimit L)} {a b : SitedFieldEmbedding F.lin F.Sq} {t : ℝ} {X} (h : Tendsto (fun i => disc (InvertibleMatrixClass.emb (F.sight.comp (b.comp (F.flow t))) (𝓣.x i)) X) late (𝓝 0))
      (e : ∀ (ι : Type) [Finite ι] (Y : F.lin.Sub ι), σ (F.flows t t (a Y)) = F.sight (b (F.flow t Y))) :
      Tendsto (fun i => disc (InvertibleMatrixClass.emb σ (InvertibleMatrixClass.emb (F.flows t t) (InvertibleMatrixClass.emb a (𝓣.x i)))) X) late (𝓝 0) := by
    rw [← show σ.comp ((F.flows t t).comp a) = F.sight.comp (b.comp (F.flow t)) from SitedFieldEmbedding.ext e] at h
    simpa only [InvertibleMatrixClass.emb_comp] using h
  have own {t : ℝ} (p : 0 < t) := 𝓣.tendsto_leg₁ t.log
  simp +contextual only [Real.exp_log] at own
  fin_cases l <;> fin_cases j
  · exact ⟨_, isRay_stay, fun t p => key (σ := F.sight) (a := F.leg₁) (own p) (by simp)⟩
  · exact ⟨_, .one, fun t _ => key (σ := F.sight) (a := F.leg₂) (𝓣.tendsto_leg₂ t.log) (by simp)⟩
  · exact ⟨_, .one, fun t _ => key (σ := F.sight.comp F.swap) (a := F.leg₁) (𝓣.tendsto_leg₂ t.log) (by simp)⟩
  · exact ⟨_, isRay_stay, fun t p => key (σ := F.sight.comp F.swap) (a := F.leg₂) (own p) (by simp)⟩

theorem follows_all : ∀ h ∈ F.sqSizes, ∀ j, ∃ D, Follows F.sqScaling h (𝓣.legs j) D :=
  F.forall_sqSizes.2 ⟨fun j => ⟨_, 𝓣.follows_legs 0 j⟩, fun j => ⟨_, 𝓣.follows_legs 1 j⟩⟩

abbrev sqUnits : (Fin 2 → ℚ) → ℕ → InvertibleMatrixClass F.Sq := units F.sqScaling 𝓣.legs

theorem isUnits_sq : IsUnits F.sqScaling F.sqSizes late 𝓣.sqUnits := (Cover.isUnits 𝓣.follows_all).1

theorem follows_one : ∀ h ∈ ({F.height} : Count.Sizes _), Unit → ∃ D, Follows F.scaling h 𝓣.x D := by
  simp only [mem_singleton, forall_eq]; exact fun _ => ⟨_, 𝓣.follows⟩

end Two

namespace Moderate
variable (𝓜 : F.Moderate) (𝓣 : F.Two)
include 𝓜

theorem rough : Rough F.scaling {F.height} late 1 (cubeSys F.consts fun j => units F.scaling (fun _ : Unit => 𝓣.x) (Pi.single j 1)) :=
  ⟨𝓜.rich, by simpa only [mem_singleton, forall_eq] using F.scales, ⟨_, 𝓜.upLow⟩, bounded_cube (Cover.isUnits 𝓣.follows_one).1 _,
    .of_forall fun i => (size_cubeSys 𝓜.rich _ i).trans_eq (by simp),
    ((follows_units (fun _ : Unit => 𝓣.follows) ()).gains 𝓜.rich (by positivity)).imp fun N h => (eventually_gt_atTop 0).mono fun a p => by
      simpa only [cubeSys, Fintype.prod_unique] using h a p⟩

theorem sq_rough : Rough F.sqScaling F.sqSizes late 2 (cubeSys F.sqConsts fun j => 𝓣.sqUnits (Pi.single j 1)) := by
  have r := 𝓜.square.rich
  refine ⟨r, F.sqScales, ⟨_, 𝓜.sq_upLow⟩, bounded_cube 𝓣.isUnits_sq _, .of_forall fun i => (size_cubeSys r _ i).trans_eq (by simp), ?_⟩
  choose N h using fun j => (follows_units (𝓣.follows_legs j) j).gains r (by simp only [ite_true]; positivity)
  refine (Count.Sizes.Gains.mul (k := F.sqConsts) 1 1 (N 0 + N 1 + 1)).imp fun C both => (eventually_gt_atTop 0).mono fun a p => ?_
  filter_upwards [h 0 a p, h 1 a p, Follows.small r (follows_units (𝓣.follows_legs 1) 0) F.scales₂ a] with i x y small
  have := both F.sqSizes {F.height₁} {F.height₂} _ _ _ r (by simp [sqSizes]) (by simp [sqSizes]) (x.mono subset_rfl (by omega)) (y.mono subset_rfl (by omega))
    (small.trans (mod_cast Nat.le_add_left ..))
  simpa only [cubeSys, Fin.prod_univ_two, Scaling.box, map_mul, prod_mul_distrib] using this

abbrev factor : Factor where
  F := F.lin
  k := F.consts
  φ := F.scaling
  H := {F.height}
  d := 1
  𝒯 := 𝓜.IsTame
  upLow := 𝓜.upLow
  grows := ⟨_, fun _ x _ => x.grows⟩
  stable := (exists_stable_vol (Cover.isUnits 𝓣.follows_one).1 _ (𝓜.rough 𝓣)).choose
  E := Unit → ℚ
  u := units F.scaling fun _ => 𝓣.x
  isUnits := (Cover.isUnits 𝓣.follows_one).1
  cauchy := (Cover.isUnits 𝓣.follows_one).2
  big := ⟨_, by unfold cube; fun_prop, one_pos.trans_eq (exists_stable_vol (Cover.isUnits 𝓣.follows_one).1 _ (𝓜.rough 𝓣)).choose_spec.symm⟩

def sqStable : Count.Stable F.sqScaling F.sqSizes late 2 := (exists_stable_vol 𝓣.isUnits_sq _ (𝓜.sq_rough 𝓣)).choose

theorem vol_cube : Volume.vol (𝓣.isUnits_sq.numbers (𝓜.sqStable 𝓣)) (cube (Pi.single · 1)) = 1 := (exists_stable_vol 𝓣.isUnits_sq _ (𝓜.sq_rough 𝓣)).choose_spec

abbrev sqFactor : Factor where
  F := F.Sq
  k := F.sqConsts
  φ := F.sqScaling
  H := F.sqSizes
  d := 2
  𝒯 := 𝓜.IsSqTame
  upLow := 𝓜.sq_upLow
  grows := ⟨_, fun _ x _ => x.grows⟩
  stable := 𝓜.sqStable 𝓣
  E := Fin 2 → ℚ
  u := 𝓣.sqUnits
  isUnits := 𝓣.isUnits_sq
  cauchy := (Cover.isUnits 𝓣.follows_all).2
  big := ⟨_, by unfold cube; fun_prop, one_pos.trans_eq (𝓜.vol_cube 𝓣).symm⟩

end Moderate
end CoverField
end FormsAsCovers.Powers
