import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Limits
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Generic
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Dense

noncomputable section
namespace ArtinSoluble.D.BoundaryPointRing
open Lines Filter Topology
open PadicHodge (Qp)
open P (Chars ev coord)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {C σ ι : Type} [NormedField C] [NormedAlgebra (Qp p) C]
  [Fintype σ] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ} {T : Set (Place p)} {F : L.G → ℤ_[p]}
  {B : P.Boundary p C} (G : Big Y B)

variable (Y) in
def finPts : Set Y.Pt := {x | ∀ i, ∃ n : ℕ, (1 + x (Y.wt (.X i))) ^ p ^ n = 1}

theorem exists_res (y : G.Pt) : ∃ x : Y.Pt, ∀ a, y (algebraMap Y.𝕋 _ a) = algebraMap _ C (x a) := by
  have inj := (algebraMap (Qp p) C).injective
  have rng {c : C} (h : IsIntegral (Qp p) c) : ∃ a, algebraMap (Qp p) C a = c :=
    minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h))
  have hO (a : Y.O) : y (algebraMap Y.𝕋 _ (algebraMap _ _ a)) = algebraMap (Qp p) C (algebraMap _ _ a) := by
    obtain ⟨w, h1, h2⟩ := G.consts a
    rw [h2, y.lin, h1]
  have H (i) : ∃ t : Qp p, ‖t‖ < 1 ∧ y (algebraMap Y.𝕋 _ (Y.wt (.X i))) = algebraMap _ C t := by
    obtain ⟨n, h⟩ := y.root (G.idx i)
    rw [G.vars] at h
    generalize y.hom _ = c at h ⊢
    obtain ⟨a, e⟩ := rng (c := 1 + c) (.of_pow (NeZero.pos (p ^ n)) (by rw [h]; exact isIntegral_one))
    exact ⟨a - 1, P.Disc.norm_lt_of_pow (n := n) (inj (by simp [e, h])), by simp [e]⟩
  choose t t1 t2 using H
  obtain ⟨κ, rfl, -⟩ := P.existsUnique_char t t1
  obtain ⟨f, -, f1, f2⟩ := exists_point (Algebra.ofId Y.O (Qp p)) κ
  have e : (y.hom.comp (algebraMap Y.𝕋 _)).comp Y.wt.toRingHom = (algebraMap _ C).comp (f.comp ser.symm.toAlgHom.toRingHom) :=
    RingHom.ext fun a => (eq_ev _ (fun _ => y.norm_le _) (j := ptC C (Algebra.ofId Y.O (Qp p)))
      (fun o => (congrArg (fun a => y (algebraMap Y.𝕋 _ a)) (Y.wt.commutes o)).trans (hO o)) t2 a).trans (by
        rw [RingHom.comp_apply, RingHom.comp_apply, eval_eq C _ f1 f2]; simp)
  choose x hx using fun a => rng (c := y (algebraMap Y.𝕋 _ a)) (by
    have := (RingHom.Finite.to_isIntegral Y.wt_finite a).map (y.hom.comp (algebraMap Y.𝕋 _))
    rw [e] at this
    exact this.of_comp)
  exact ⟨⟨⟨⟨⟨x, inj (by simp [hx])⟩, fun _ _ => inj (by simp [hx])⟩, inj (by simp [hx]), fun _ _ => inj (by simp [hx])⟩,
    fun o => inj ((hx _).trans (hO o))⟩, fun a => (hx a).symm⟩

def res (y : G.Pt) : Y.Pt := (exists_res G y).choose

theorem res_apply (y : G.Pt) (a) : y (algebraMap Y.𝕋 _ a) = algebraMap _ C (res G y a) := (exists_res G y).choose_spec a

theorem res_mem (y : G.Pt) : res G y ∈ finPts Y := fun i => (y.root (G.idx i)).imp fun n h =>
  (algebraMap (Qp p) C).injective (by simpa [G.vars, res_apply] using h)

theorem exists_lift {x : Y.Pt} (h : x ∈ finPts Y) : ∃ y, res G y = x := by
  obtain ⟨y, h1, h2⟩ := G.lift x h
  exact ⟨⟨y, h1, G.idx.surjective.forall.2 fun i => (h i).imp fun n h => by simpa [G.vars, h2] using congrArg (algebraMap _ C) h⟩,
    AlgHom.ext fun a => (algebraMap (Qp p) C).injective ((res_apply G _ a).symm.trans (h2 a))⟩

include G in
theorem isDense_finPts : IsDense (finPts Y) := by
  have := G.isDomain
  refine ⟨fun g x h i => (h i).imp fun n h => by simpa using congrArg g h, fun a h => by_contra fun a0 => ?_⟩
  obtain ⟨y, hy⟩ := exists_isGeneric G.toOver
  obtain ⟨j, hj⟩ := (hy.eventually_ne (a := algebraMap _ _ a) (by simpa)).exists
  exact hj (by rw [res_apply, h _ (res_mem G _), map_zero])

theorem IsSteep.reindex [Fintype ι] {κ : ℕ → Chars p σ} (h : IsSteep κ) (e : ι ≃ σ) :
    ∃ κ' : ℕ → Chars p ι, IsSteep κ' ∧ ∀ j i, coord (κ' j) i = coord (κ j) (e i) := by
  choose κ' k using fun j => (P.existsUnique_char (fun i => coord (κ j) (e i)) fun _ => P.norm_coord_lt _ _).exists
  refine ⟨κ', ⟨fun s => by simpa only [k] using h.tendsto (e s), fun m m' ne => ?_⟩, by simp [k]⟩
  simpa only [k, ← e.prod_comp, Function.comp, Equiv.symm_apply_apply] using h.ne _ _ (e.symm.surjective.injective_comp_right.ne ne)

theorem isGeneric_lift {s : Seq Y} (hs : s.Generic) : ∃ y : ℕ → G.Pt, IsGeneric y ∧ ∀ j, res G (y j) = s.x j := by
  choose y hy using fun j => exists_lift G (hs.finite j)
  obtain ⟨κ, h1, h2⟩ := hs.steep
  obtain ⟨κ', h3, h4⟩ := h1.reindex G.idx.symm
  exact ⟨y, ⟨κ', h3, fun j => eq_ev ((y j).hom.comp G.str) (fun _ => (y j).norm_le _) (j := G.W.subtype) (y j).lin
    (G.idx.surjective.forall.2 fun i => by simp [G.vars, res_apply, hy, h2, h4])⟩, hy⟩

theorem exists_seq {φ : Y.Pt → Chars p σ → B.F} (hφ : (fun y => φ (res G y)) ∈ G.ring σ) {s : Seq Y} (hs : s.Monomial) :
    ∃ s' : Seq Y, s'.Generic ∧ ∀ r : ℝ, 1 < r → ∀ᶠ j in NatHyperfilter, gauss (φ (s.x j)) ≤ r * gauss (φ (s'.x j)) := by
  have := G.isDomain
  choose y hy using fun j => exists_lift G (G.axis s hs j)
  obtain ⟨x, hx, h1, h2⟩ := exists_generic hφ y
  refine ⟨⟨fun j => res G (x j), fun _ => pt_norm_le _, fun a ha => ?_⟩, ⟨fun j => res_mem G _, fun a ha => ?_, ?_⟩, fun r hr => ?_⟩
  · have := tendsto_limitNorm x (algebraMap _ _ a)
    rw [h1 _ (tendsto_nhds_unique (tendsto_limitNorm y _) (by simp only [res_apply, norm_algebraMap', hy]; exact s.unit a ha))] at this
    simp only [res_apply, norm_algebraMap'] at this
    exact this
  · obtain ⟨r, r0, h⟩ := exists_le_norm G.toOver (a := algebraMap _ _ a) (by simpa)
    exact ⟨r, r0, Nat.hyperfilter_le_atTop ((h x hx).mono fun j h => by simpa [res_apply] using h)⟩
  · obtain ⟨κ, k1, k2⟩ := hx
    obtain ⟨κ', k3, k4⟩ := k1.reindex G.idx
    exact ⟨κ', k3, fun j i => by simpa [G.vars, res_apply, k4] using k2 j (.X (G.idx i))⟩
  simp only [← hy]
  by_cases z : (fun y => φ (res G y)) = 0
  · exact .of_forall fun j => by simp [show ∀ y, φ (res G y) = 0 from congr_fun z, gauss]
  obtain ⟨ε, ε0, h⟩ := exists_le_val hφ z
  exact ((tendsto_val hφ y).eventually_lt ((tendsto_val hφ x).const_mul r) (by nlinarith [h x hx])).mono fun _ => le_of_lt

theorem eq_zero_of_small {φ : Y.Pt → Chars p σ → B.F} (hφ : (fun y => φ (res G y)) ∈ G.ring σ)
    (h : ∀ ε > 0, ∃ s : Seq Y, s.Generic ∧ ∀ᶠ j in NatHyperfilter, gauss (φ (s.x j)) ≤ ε) {x} (hx : x ∈ finPts Y) : φ x = 0 := by
  have := G.isDomain
  obtain ⟨x, rfl⟩ := exists_lift G hx
  by_contra z
  obtain ⟨ε, ε0, k⟩ := exists_le_val hφ fun e => z (congr_fun e x)
  obtain ⟨s, hs, h⟩ := h _ (half_pos ε0)
  obtain ⟨y, hy, e⟩ := isGeneric_lift G hs
  simp only [← e] at h
  linarith [k y hy, le_of_tendsto (tendsto_val hφ y) h]

end ArtinSoluble.D.BoundaryPointRing
