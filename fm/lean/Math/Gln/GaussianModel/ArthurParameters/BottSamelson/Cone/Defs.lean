import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.PluckerWeights
import Gln.GaussianModel.ArthurParameters.BottSamelson.Chart
import Gln.GaussianModel.ArthurParameters.BottSamelson.FrobeniusTwist
import Gln.GaussianModel.ArthurParameters.Degeneration.Cone.Defs

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound
variable {k R P : Type} [Field k] [CommRing R] [Algebra k R] [AddCommGroup P] {T : Tower k P} {d : ℕ} (ξ : P →+ ℤ)

variable (d) in
def fine : (ℕ → ℤ) × P →+ (Fin d → ℤ) × ℤ := (plain P d).prod (ξ.comp (.snd _ _))

@[instance_reducible] def Tower.Model.scaling (M : T.Model d) : Cut.Scaling k where
  B := M.X
  part := M.deg (fine d ξ)
  graded := (M.variety (fine d ξ)).graded
  part_le g (f : M.A) h := (forms_comp (γ := fun j a => fine d ξ (T.γ j a)) (f := f.1) (g := g) (.fst (Fin d → ℤ) ℤ) h :)
  irr_homog := (M.variety (fine d ξ)).irr_homog

theorem Tower.Model.exists_gal (M : T.Model d) (p : Ideal M.A) [p.IsPrime] (h : ¬M.irr ≤ p) : ∃ m : Gal p.ResidueField, ∀ f : M.A, f ∈ p ↔ value m f.1 = 0 :=
  (M.coords_surjective ⟨IsScalarTower.toAlgHom k M.A p.ResidueField, fun l => h fun _ m => Ideal.algebraMap_residueField_eq_zero.1 (l m)⟩).imp
    fun _ e f => Ideal.algebraMap_residueField_eq_zero.symm.trans congr(($e).eval f = 0).symm.to_iff

theorem Twist.gal_chart (F : Twist k) (e) (c : ℕ → R) : F.gal (chart e c) = chart e fun j => if j < F.len then c j ^ F.q else c j := funext fun j => by
  rw [gal, map_chart]; unfold chart; by_cases l : j < F.len <;> simp only [l, ite_true, ite_false, frob_apply]

end ArthurParameters.Word

namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word RamanujanBound Variety
open scoped LaurentSeries
variable (w : List C.Node) (k : Type) [Field k] [Algebra k R] {j : ℕ}

structure ConeData extends Twist k where
  len_le : len ≤ w.length
  ξ : (ι → ℤ) × ℤ →+ ℤ
  contracts : G.Contracts ξ

def coneSpread (j : ℕ) (ξ : (ι → ℤ) × ℤ →+ ℤ) : ℕ := Finset.univ.sup fun S : ∀ b, G.Rows w k j b => (ξ ((∑ b, G.hodge w k j b).2 + ∑ b, G.excess (S b))).natAbs

namespace ConeData
variable {G w k} (F : G.ConeData w k)

abbrev tower : Tower k ((ι → ℤ) × ℤ) := (G.rational_tower w F.toTwist).tower

@[irreducible] def model : F.tower.Model w.length := ((G.rational_tower w F.toTwist).exists_model (G.model w k)).choose

theorem pull_mem {f} (h : f ∈ (G.model w k).A) : F.pull f ∈ F.model.A := by
  unfold model; exact ((G.rational_tower w F.toTwist).exists_model (G.model w k)).choose_spec h

abbrev scaling : Cut.Scaling k := F.model.scaling F.ξ

def map : Variety.Map F.model.X (G.B w k) where
  ring := (F.pull.comp (G.model w k).A.val).codRestrict F.model.A fun f => F.pull_mem f.2
  deg := .mulLeft (R := Fin w.length → ℤ) fun j => if j < F.len then F.q else 1
  map_mem {g f} h R _ _ χ m := by
    change value _ (F.pull f.1) = _ * value m (F.pull f.1)
    rw [F.value_pull, F.value_pull]
    exact (congrArg (value · f.1) (F.gal_scale (G.tower w k) (χ.compAddMonoidHom (plain _ _)) m)).trans
      (h R (χ.compAddMonoidHom (.mulLeft (R := Fin w.length → ℤ) fun j => if j < F.len then F.q else 1)) _)
  irr_le := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p ⟨le, _⟩ => by_contra fun no => ?_
    obtain ⟨m, e⟩ := F.model.exists_gal p no
    exact ((G.model w k).coords (F.gal m)).relevant fun f h => (F.value_pull m f.1).symm.trans ((e _).1 (le (Ideal.mem_map_of_mem _ h)))

instance : F.map.Linear := ⟨fun c => Subtype.ext (F.pull.commutes c)⟩

theorem map_deg (g : Degree ι) : F.map.deg (plain _ _ g) = plain _ _ (F.deg g) := rfl

theorem map_pt {K : Type} [Field K] [Algebra k K] (m : Gal K) : F.map.pt (F.model.coords m).pt = ((G.model w k).coords (F.gal m)).pt :=
  (Coords.pt_map ..).symm.trans (congrArg _ (Coords.ext (AlgHom.ext fun f => F.value_pull m f.1)))

def wedge (l : j ≤ w.length) (S : ∀ b, G.Rows w k j b) : F.model.A := ⟨_, F.pull_mem (G.wedge_mem w k j l S)⟩

@[simp] theorem value_wedge (l : j ≤ w.length) (S) (m : Gal R) : value m (F.wedge l S).1 = value (F.gal m) (G.wedge w k j S) := F.value_pull ..

theorem wedge_mem (l : j ≤ w.length) (S) :
    F.wedge l S ∈ F.scaling.part (plain _ _ (F.deg (∑ b, G.hodge w k j b)), F.q * F.ξ ((∑ b, G.hodge w k j b).2 + ∑ b, G.excess (S b))) := by
  have (g : Degree ι) (p) : fine w.length F.ξ (F.deg (g + (0, p))) = (plain _ _ (F.deg g), F.q * F.ξ (g.2 + p)) :=
    Prod.ext (by simp [fine, plain, Twist.deg]) ((map_nsmul F.ξ ..).trans (nsmul_eq_mul ..))
  rw [← this]; exact (forms_comp (fine w.length F.ξ) ((G.rational_tower w F.toTwist).pull_mem_forms (G.wedge_mem_forms w k j S)) :)

theorem wedge_mem_deg (l : j ≤ w.length) (S) : F.wedge l S ∈ F.model.X.deg (plain _ _ (F.deg (∑ b, G.hodge w k j b))) := (F.scaling.part_le _ (F.wedge_mem l S) :)

theorem exists_wedge (l : j ≤ w.length) (y : F.model.X.Point) : ∃ S, F.wedge l S ∉ y.ideal ∧ (F.wedge l (fun _ => G.top _ _) ∈ y.ideal → 0 < F.ξ (∑ b, G.excess (S b))) := by
  obtain ⟨m, e⟩ := @Tower.Model.exists_gal _ _ _ _ _ _ F.model y.ideal y.isPrime y.relevant
  obtain ⟨S, ne⟩ := G.exists_wedge w k j (F.gal m) ⊥
  replace e (S) := (e (F.wedge l S)).trans (F.value_wedge ..).congr_left
  exact ⟨S, mt (e S).1 ne, fun h => not_le.1 fun l => ne (Ideal.mem_of_dvd _ (map_dvd _ (F.contracts.dvd_wedge l)) ((e _).1 h))⟩

open Classical in
def cell (e : ℕ → Bool) : F.model.X.Point := F.model.face e {j ∈ .range w.length | IsFree w e j}

theorem wedge_mem_cell {e} (one : path w e w.length = 1) {S : ∀ b, G.Rows w k _ b} (pos : 0 < F.ξ (∑ b, G.excess (S b))) : F.wedge le_rfl S ∈ (F.cell e).ideal := by
  refine (F.model.mem_face e _ (F.wedge_mem_deg le_rfl S)).2 ?_
  rw [value_wedge, F.gal_chart]
  refine F.contracts.mem_I_iff.1 ?_ S pos
  generalize h : (fun j => ite (j < F.len) _ _) = c
  obtain ⟨u, p, i, q, r⟩ := G.inCell_chart w e (c := c) (by simp +contextual [← h, Tower.Model.general, F.q_ne_zero]) le_rfl
  rw [r, one]; exact mul_mem (mul_mem p (G.affLift_one _)) q

def lam : F.model.X.G := plain _ _ (∑ b, G.hodge w k F.len b)

theorem smul_lam : F.q • F.lam = F.map.deg F.lam := funext fun j => by
  change F.q • F.lam j = (if j < F.len then F.q else 1 : ℤ) * F.lam j
  split_ifs with l
  exacts [nsmul_eq_mul .., by simp [show F.lam j = 0 from G.sum_hodge_eq_zero w k _ (not_lt.1 l)]]

@[instance_reducible] def cone : Cut.Cone k where
  toScaling := F.scaling
  projective := F.model.projective
  integral := inferInstanceAs F.model.X.Integral
  domain := inferInstanceAs (IsDomain F.model.A)
  smooth := F.model.smooth _
  θ := ⟨_, F.wedge le_rfl fun _ => G.top _ _, (F.wedge_mem le_rfl fun _ => G.top _ _ :)⟩
  θ_ne e := (G.isUnit_wedge w k w.length (m := F.gal (1 : Gal k)) (by simp [show F.gal (1 : Gal k) = 1 from funext (by simp [Twist.gal, Gal.map])])).ne_zero <| by
    rw [← F.value_wedge le_rfl, show F.wedge _ _ = 0 from e]; exact map_zero _
  ι := {S : ∀ b, G.Rows w k w.length b // 0 < F.ξ (∑ b, G.excess (S b))}
  π S := F.wedge le_rfl S
  unit := F.q
  unit_pos := Nat.pos_of_ne_zero F.q_ne_zero
  π_mem S := ⟨F.q * (F.ξ (∑ b, G.excess (S.1 b))).toNat, Nat.le_mul_of_pos_right _ (Int.pos_iff_toNat_pos.1 S.2), by
    simpa only [Nat.cast_mul, Int.toNat_of_nonneg S.2.le, excess_top, Finset.sum_const_zero, add_zero, map_add, mul_add] using F.wedge_mem le_rfl S⟩
  proper y h := have ⟨S, ne, pos⟩ := F.exists_wedge le_rfl y; ⟨⟨S, pos h⟩, ne⟩
  lam := F.q • F.lam
  spread := G.coneSpread w k F.len F.ξ
  free y := by
    obtain ⟨S, ne, -⟩ := F.exists_wedge F.len_le y
    have := F.wedge_mem F.len_le S
    rw [← map_deg, ← lam, ← smul_lam] at this
    rw [← one_nsmul (F.q • F.lam)] at this
    refine ⟨1, _, one_pos, ?_, _, this, ne⟩
    rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs, Nat.cast_one, one_mul, mul_comm]
    norm_cast
    refine Nat.mul_le_mul_right _ ?_
    exact Finset.le_sup_of_le (Finset.mem_univ S) le_rfl
  probes := {y | ∀ S : ∀ b, G.Rows w k w.length b, 0 < F.ξ (∑ b, G.excess (S b)) → F.wedge le_rfl S ∈ y.ideal}
  memIdealOfMemInvariantSubvarieties h S := h S.1 S.2

theorem core_iff {m : Gal R} : (∀ l, value m (F.cone.π l).1 = 0) ↔ G.last w (F.gal m) ∈ G.I (loop R) :=
  .trans (Subtype.forall.trans (forall₂_congr fun S _ => (F.value_wedge le_rfl S m).congr_left)) F.contracts.mem_I_iff.symm

theorem isUnit_θ {m : Gal R} : IsUnit (value m F.cone.θ.val.1) ↔ ∃ p, G.Birkhoff (G.last w (F.gal m)) p :=
  .trans congr(IsUnit $(F.value_wedge le_rfl _ m)).to_iff (G.birkhoff_iff w k _).symm

theorem mem_core {K : Type} [Field K] [Algebra k K] {m : Gal K} : (F.model.coords m).pt ∈ F.cone.B.zeros F.cone.core ↔ G.last w (F.gal m) ∈ G.I (loop K) := by
  rw [← core_iff]
  refine Ideal.span_le.trans (Set.range_subset_iff.trans (forall_congr' ?_))
  rintro ⟨S, _⟩
  exact ((F.model.coords m).mem_pt (F.wedge_mem_deg le_rfl S) :)

theorem gal_eq (h : F.q = 1) (m : Gal R) : F.gal m = m := funext fun j => ite_eq_right_iff.2 fun _ => by ext; simp [h]

theorem tower_eq (h : F.q = 1) : F.tower = G.tower w k := by
  unfold tower Twist.Rational.tower
  conv_rhs => unfold Chevalley.tower
  congr
  · ext1; simp [Twist.slope, Twist.deg, h]; rfl
  · funext; simp [Twist.coef, F.gal_eq h]; rfl

end ConeData
end ArthurParameters.Chevalley
