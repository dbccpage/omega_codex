import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension.BorelFiltration
import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module Finset
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)} {v : F.Prime}

structure IsLocTan (z : Point (Y n b S)) (v : F.Prime) (h : Dec v → Mat n z.k) : Prop where
  tri : ∀ g, h g ∈ tri n z.k (up v)
  mul : ∀ g g', h (g * g') = h g * (z.pt.loc v g').y + (z.pt.loc v g).y * h g'
  cont : ∀ i l, IsCont (Y n b S) fun g => h g i l
  tors : ∀ g : Dec v, ↑g ∈ Tors v → ∀ i, h g i i = 0

namespace Count

theorem fl (z : Point (Y n b S)) : IsFlagged S (Y n b S) z.pt :=
  (isLocPt_universalPoint n b S).toIsFlagged.map (.id _) le_rfl z.f fun _ => rfl
variable (n b S) in
theorem ufl : IsFlagged S (Y n b S) (upt n b S) := (isLocPt_universalPoint n b S).toIsFlagged

section
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {P : GPt F n R} (h : IsFlagged S A P)
include h
theorem loc_mul (v g g') : (P.loc v (g * g')).y = triangularAlgebraMul P.t (P.loc v g).y (P.loc v g').y := by
  simp only [GPt.loc, h.mul, (h.uni v).uconj_gmul_distrib, groupMul_y_eq_algebraMul]
theorem loc_y_eq_one_of_x_y_eq_one (v) {g} (e : (P.x g).y = 1) : (P.loc v g).y = 1 := by
  simpa only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, e, El.one_y] using congrArg El.y ((h.uni v).uconj_one P.t)
theorem loc_one (v) : (P.loc v 1).y = 1 := loc_y_eq_one_of_x_y_eq_one h v (by simp [h.one])
theorem loc_tame (hv : ¬ Wild v) (g) : P.loc v g = P.x g := by simp [GPt.loc, h.k_tame v hv]
theorem loc_cont (v i l) : IsCont A fun g => (P.loc v g).y i l := by
  simp only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, orderMul_apply]
  exact .sum _ fun _ _ => ((IsCont.const _).mul (.sum _ fun _ _ => (IsCont.const _).mul (h.cont_y _ _))).mul (.const _)
def ch (hv : Wild v) (i : Fin (n + 1)) : Dec v →* Rˣ := MonoidHom.toHomUnits
  ⟨⟨fun g => P.δ v i g, by simp [GPt.δ, loc_one h]⟩, fun g g' => by
    simp only [GPt.δ, Subgroup.coe_mul, loc_mul h]; exact (triangularAlgebraMul_mem_triangular _ (h.tri v hv g g.2) (h.tri v hv g' g'.2)).2 i⟩
@[simp] theorem localCharacter_apply₃ (hv : Wild v) (i g) : (ch h hv i g : R) = P.δ v i g := rfl
theorem root_apply (hv : Wild v) (i l g) : ((ch h hv i / ch h hv l) g : R) = P.δ v i g * P.δ v l g.1⁻¹ := rfl
theorem root_cont (hv : Wild v) (i l) : IsCont A fun g => ((ch h hv i / ch h hv l) g : R) :=
  ((loc_cont h v i i).mul ((loc_cont h v l l).comp continuous_inv)).comp continuous_subtype_val
end

theorem δ_ne (z : Point (Y n b S)) (hv : Wild v) (i) (g : Dec v) : z.pt.δ v i g ≠ 0 := (ch (fl z) hv i g).ne_zero
theorem map_loc (z : Point (Y n b S)) (v g) : ((upt n b S).loc v g).y.map z.f = (z.pt.loc v g).y := by simp [Point.pt]
theorem f_loc (z : Point (Y n b S)) (v g i l) : z.f (((upt n b S).loc v g).y i l) = (z.pt.loc v g).y i l := by simp [Point.pt]
theorem f_δ (z : Point (Y n b S)) (v g i) : z.f ((upt n b S).δ v i g) = z.pt.δ v i g := f_loc ..

theorem hom_eq_zero (hp : (p : Y n b S) ∈ z.ker) (B : LocBasis v) {u : Dec v → z.k} (c : IsCont (Y n b S) u)
    (m : ∀ g g', u (g * g') = u g + u g') (hs : u B.s = 0) (hg : ∀ j, u (B.g j) = 0) (g) : u g = 0 := by
  obtain ⟨N, fg, -, c⟩ := c
  refine IsCont.krull fg fun a => ?_
  replace c := c a
  generalize Ring.jacobson (Y n b S) ^ a • N = M at c ⊢
  let f : Dec v →* Multiplicative (z.k ⧸ M) := .mk' (fun g => .ofAdd (M.mkQ (u g))) fun _ _ => by simp [m]
  have p0 : (p : z.k) = 0 := by simpa using hp
  have e := B.gen _ f ((IsLocallyConstant.iff_eventually_eq _).2 fun g => (c g).mono fun _ h =>
    congrArg Multiplicative.ofAdd ((Submodule.Quotient.eq M).2 h)) (by
      rintro ⟨_, g, rfl⟩
      refine ⟨1, Subtype.ext ?_⟩
      change (p ^ 1) • M.mkQ (u g) = 0
      rw [← map_nsmul, pow_one, nsmul_eq_mul, p0, zero_mul, map_zero])
  rw [Subgroup.closure_eq_bot_iff.2 (by rintro _ (rfl | ⟨j, rfl⟩) <;> simp [f, hs, hg])] at e
  simpa [f] using e.le ⟨g, rfl⟩

variable (z v) in
def Z1 (i l : Fin (n + 1)) : Submodule z.k (Dec v → z.k) where
  carrier := {u | IsCont (Y n b S) u ∧ ∀ g g', u (g * g') = u g + z.pt.δ v i g / z.pt.δ v l g * u g'}
  zero_mem' := ⟨.const 0, by simp⟩
  add_mem' a c := ⟨a.1.add c.1, fun _ _ => by simp only [Pi.add_apply, a.2, c.2]; ring⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, a.2]; ring⟩

variable {i l : Fin (n + 1)} {h : Dec v → Mat n z.k}

theorem finrank_rankOneForms_le (hp : (p : Y n b S) ∈ z.ker) (hv : Wild v) (ne : ∃ g ∈ Dec v, z.pt.δ v i g ≠ z.pt.δ v l g) :
    FiniteDimensional z.k (Z1 z v i l) ∧ finrank z.k (Z1 z v i l) ≤ v.place.locDeg F.G + 1 := by
  obtain ⟨e, ec, es⟩ : ∃ e : Tate.Loc F.G v.place →* Dec v, Continuous e ∧ Function.Surjective e :=
    ⟨.mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _,
      fun g => ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩⟩
  let r := MatRep.ofChar ((ch (fl z) hv i / ch (fl z) hv l).comp e)
  have hr (g a c) : r g a c = z.pt.δ v i (e g) / z.pt.δ v l (e g) := by simp [r]
  have t : Tate.IsTate (Y n b S) r (r.tate (Y n b S)) := ⟨ResFin.p_mem p _, .ofChar ((root_cont (fl z) hv i l).comp ec), rfl⟩
  obtain ⟨fd, d⟩ := t.finrank_contCocycles
  let f : Z1 z v i l →ₗ[z.k] contCocycles (Y n b S) r.lin ∅ :=
    ⟨⟨fun u => ⟨fun g _ => u.1 (e g), fun g g' => by ext; simp [u.2.2, Matrix.mulVec, dotProduct, hr],
      .pi fun _ => u.2.1.comp ec, by simp⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective f := fun x y q => Subtype.ext (funext (es.forall.2 fun g => congrArg (·.1 g ()) q))
  refine ⟨.of_injective f inj, (f.finrank_le_finrank_of_injective inj).trans ?_⟩
  rw [d, (Submodule.eq_bot_iff (Representation.invariants _)).2, Dual.pDeg, if_pos (show v.place ∈ pPlaces p from hv)]
  · simp [add_comm]
  intro x m
  obtain ⟨g, hg, ne⟩ := ne
  obtain ⟨a, ha⟩ := es ⟨g, hg⟩
  have q := congrFun (m a⁻¹) ()
  obtain ⟨c, hc⟩ := F.mu _ a⁻¹.2.2
  have p0 : (p : z.k) = 0 := by simpa using hp
  rw [MatRep.lin_apply, t.apply, Tate.ep_eq_map_eps t.p_mem (algebraMap _ _), eq_add_of_sub_eq hc, ← algebraMap_smul z.k] at q
  simp only [map_add, map_mul, map_natCast, p0, zero_mul, zero_add, map_one, one_smul] at q
  ext
  by_contra w
  exact ne (eq_of_div_eq_one (mul_right_cancel₀ w (by simpa [Matrix.mulVec, dotProduct, hr, ha] using q)))

def Low (h : Dec v → Mat n z.k) (i l : Fin (n + 1)) : Prop := (fun g => h g i l / z.pt.δ v l g) ∈ Z1 z v i l

theorem low (hv : Wild v) (t : IsLocTan z v h) {a : ℕ} (f : ∀ g, Fil (up v) a (h g)) (e : pos (up v) l = pos (up v) i + a) :
    Low h i l := by
  refine ⟨((t.cont i l).mul (((loc_cont (fl z) v l l).comp continuous_inv).comp continuous_subtype_val)).congr fun g => ?_, fun g g' => ?_⟩
  · change _ * (ch (fl z) hv l g⁻¹ : z.k) = _
    simp [div_eq_mul_inv]
  have r (g : Dec v) := fil_zero.2 ((fl z).tri v hv g g.2)
  have m : z.pt.δ v l ↑(g * g') = z.pt.δ v l g * z.pt.δ v l g' := congrArg Units.val ((ch (fl z) hv l).map_mul g g')
  have := δ_ne z hv l g
  have := δ_ne z hv l g'
  dsimp only
  rw [t.mul, Matrix.add_apply, (f g).mul_apply (r g') l e rfl, (r g).mul_apply (f g') i rfl e, m]
  simp only [GPt.δ] at *
  field_simp

theorem Low.eq_zero (w : Low h i l) (hp : (p : Y n b S) ∈ z.ker) (hv : Wild v) (B : LocBasis v)
    (e : ∀ g ∈ Dec v, z.pt.δ v i g = z.pt.δ v l g) (hs : h B.s i l = 0) (hg : ∀ j, h (B.g j) i l = 0) (g) : h g i l = 0 := by
  simpa [δ_ne z hv] using hom_eq_zero hp B w.1 (fun g g' => (w.2 g g').trans (by simp [e, δ_ne z hv])) (by simp [hs]) (by simp [hg]) g

variable (z v) in
def ev (g : Dec v) (i l : Fin (n + 1)) : Module.Dual z.k (Dec v → Mat n z.k) := ⟨⟨fun h => h g i l, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (P : (Dec v → Mat n z.k) → Prop) {r r' r₀ : ℤ}

def DiagonalDimensionDrop (r : ℤ) : Prop :=
  Cut z.k (fun h => P h ∧ IsLocTan z v h) (fun h => ∀ g j, h g j j = 0) ((v.place.locDeg F.G + 1) * (n + 1) - r)
def RootDimensionDrop (i l : Fin (n + 1)) (r : ℤ) : Prop :=
  Cut z.k (fun h => P h ∧ (∀ g j, h g j j = 0) ∧ Low h i l) (fun h => ∀ g, h g i l = 0) (v.place.locDeg F.G + 1 - r)
def TotalDimensionDrop (r : ℤ) : Prop := Cut z.k (fun h => P h ∧ IsLocTan z v h) (· = 0) ((v.place.locDeg F.G + 1) * β n - r)

variable {P}

theorem DiagonalDimensionDrop.total (d : DiagonalDimensionDrop P r) (hv : Wild v) (c : Fin (n + 1) × Fin (n + 1) → ℤ)
    (H : ∀ a ∈ roots n (up v), RootDimensionDrop P a.1 a.2 (c a)) (le : r₀ ≤ r + ∑ a ∈ roots n (up v), c a) : TotalDimensionDrop P r₀ := by
  refine (Cut.trans d ((Cut.all _ H).imp le_rfl ?_)).mono ?_
  swap
  · rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← card_roots n (up v)]; push_cast; linarith
  rintro h H ⟨⟨m, t⟩, d⟩
  have key (a : ℕ) : ∀ g, Fil (up v) a (h g) := by
    induction a with
    | zero => exact fun g => fil_zero.2 (t.tri g)
    | succ a ih =>
      intro g i l q
      rcases eq_or_ne i l with rfl | e; · exact d g i
      by_cases q' : pos (up v) l < pos (up v) i + a; · exact ih g i l q'
      rw [Ne, ← pos_inj (up v)] at e
      exact H trivial (i, l) (by simp; omega) ⟨m, d, low hv t ih (by dsimp only; omega)⟩ g
  ext g i l
  exact key (n + 1) g i l (by have := pos_le (up v) l; omega)

variable (hp : (p : Y n b S) ∈ z.ker) (hv : Wild v)
include hp hv

theorem rootDimensionDrop_card (ne : ∃ g ∈ Dec v, z.pt.δ v i g ≠ z.pt.δ v l g) {I : Type} (s : Finset I) (g : I → Dec v)
    (fr : ∀ c : I → z.k, ∃ u ∈ Z1 z v i l, ∀ j ∈ s, u (g j) = c j) (H : ∀ h, P h → ∀ j ∈ s, h (g j) = 0) : RootDimensionDrop P i l s.card := by
  obtain ⟨fd, le⟩ := finrank_rankOneForms_le hp hv ne
  refine ((cut_ker (Z1 z v i l) (LinearMap.funLeft z.k z.k fun j : s => g j) fun c => ?_).comap (X := Dec v → Mat n z.k)
    ⟨⟨fun h g => h g i l / z.pt.δ v l g, fun _ _ => by ext; simp [add_div]⟩, fun _ _ => by ext; simp [mul_div]⟩).imp ?_ fun h e m a => ?_
  · obtain ⟨c, rfl⟩ := Subtype.val_injective.surjective_comp_right c
    obtain ⟨u, m, e⟩ := fr c
    exact ⟨u, m, funext fun j => e j j.2⟩
  · rw [finrank_fintype_fun_eq_card, Fintype.card_coe]; omega
  · simpa [δ_ne z hv] using congrFun (e ⟨m.2.2, funext fun j => by simp [H h m.1 j j.2]⟩) a

theorem rootDimensionDrop_zero_of_ne (ne : ∃ g ∈ Dec v, z.pt.δ v i g ≠ z.pt.δ v l g) : RootDimensionDrop P i l 0 :=
  rootDimensionDrop_card hp hv ne ∅ id (fun _ => ⟨0, zero_mem _, by simp⟩) (by simp)

variable (B : LocBasis v)

theorem dLoss_of_le_sum_card (D : Fin (v.place.locDeg F.G + 1) → Finset (Fin (n + 1))) (le : r ≤ ∑ j, ((D j).card : ℤ))
    (H : ∀ h, P h → ∀ j, (∀ i ∉ D j, h (B.g j) i i = 0) → ∀ i, h (B.g j) i i = 0) : DiagonalDimensionDrop P r := by
  refine cut_of (univ.sigma D)ᶜ (fun a => ev z v (B.g a.1) a.2 a.2) ?_ fun h ⟨m, t⟩ e g i => ?_
  · have := card_compl_add_card (univ.sigma D)
    simp only [card_sigma, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ, smul_eq_mul] at this
    zify at this; linarith
  · exact (low hv t (fun g => fil_zero.2 (t.tri g)) rfl).eq_zero hp hv B (fun _ _ => rfl) (t.tors _ B.s_mem i)
      (fun j => H h m j (fun i q => e ⟨j, i⟩ (by simpa)) i) g

include B
theorem diagonalDimensionDrop_zero : DiagonalDimensionDrop P 0 := dLoss_of_le_sum_card hp hv B (fun _ => ∅) (by simp) (by simp)

theorem rootDimensionDrop_neg_one : RootDimensionDrop P i l (-1) := by
  by_cases! e : ∃ g ∈ Dec v, z.pt.δ v i g ≠ z.pt.δ v l g
  · exact Cut.mono (rootDimensionDrop_zero_of_ne hp hv e) (by omega)
  exact cut_of univ (fun j : Option _ => ev z v (j.elim B.s B.g) i l) (by simp) fun h m q =>
    m.2.2.eq_zero hp hv B e (q none (mem_univ _)) fun j => q (some j) (mem_univ _)

theorem DiagonalDimensionDrop.any (d : DiagonalDimensionDrop P r) (le : r₀ + β n ≤ r) : TotalDimensionDrop P r₀ :=
  d.total hv _ (fun _ _ => rootDimensionDrop_neg_one hp hv B) (by have := card_roots n (up v); simp; omega)

theorem DiagonalDimensionDrop.one (d : DiagonalDimensionDrop P r) (q : pos (up v) i < pos (up v) l) (H : RootDimensionDrop P i l r') (le : r₀ + β n ≤ r + r' + 1) : TotalDimensionDrop P r₀ := by
  refine d.total hv (fun a => (if a = (i, l) then r' + 1 else 0) - 1) (fun a _ => ?_) ?_
  · split_ifs with e
    · simpa [e] using H
    · exact rootDimensionDrop_neg_one hp hv B
  · have := card_roots n (up v); simp [q]; omega

theorem totalDimensionDrop_zero (hd : z.pt.Distinct v) : TotalDimensionDrop P 0 :=
  (diagonalDimensionDrop_zero hp hv B).total hv _ (fun a m => rootDimensionDrop_zero_of_ne hp hv (hd fun e => by simp [e] at m)) (by simp)

omit hp hv B
variable (z v) in
def locTan : Submodule z.k (Dec v → Mat n z.k) where
  carrier := {h | IsLocTan z v h}
  zero_mem' := ⟨by simp, by simp, fun _ _ => .const 0, by simp⟩
  add_mem' a c := ⟨fun g => add_mem (a.1 g) (c.1 g), fun _ _ => by simp only [Pi.add_apply, a.2, c.2, mul_add, add_mul]; abel,
    fun i l => (a.3 i l).add (c.3 i l), fun g m i => by simp [a.4 g m, c.4 g m]⟩
  smul_mem' r _ a := ⟨fun g => Submodule.smul_mem _ r (a.1 g), fun _ _ => by simp [a.2], fun i l => (a.3 i l).const_smul r,
    fun g m i => by simp [a.4 g m]⟩

end Count
end ArtinAllFields.Gal
