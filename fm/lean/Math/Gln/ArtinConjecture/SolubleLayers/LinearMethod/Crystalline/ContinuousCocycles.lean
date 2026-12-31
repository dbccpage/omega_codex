import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
open Filter Topology Matrix IsLocalRing
namespace ArtinSoluble.L.Crys
variable {Λ B R G ν : Type} [CommRing Λ] [CommRing B] [NormedCommRing R] [IsUltrametricDist R] [Algebra Λ R] [Algebra B R]
  [TopologicalSpace G] [Fintype ν] [DecidableEq ν]

variable (B R) in
def lattice (ε : {ε : ℝ // 0 < ε}) : Submodule B R where
  carrier := {x | ∀ a : B, ‖a • x‖ < ε}
  zero_mem' := by simp [ε.2]
  add_mem' x y a := by rw [smul_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (x a) (y a))
  smul_mem' c _ x a := by rw [smul_smul]; exact x _

theorem norm_lt_of_lattice {ε x} (h : x ∈ lattice B R ε) : ‖x‖ < ε := by simpa using h 1

theorem mem_lattice {M} (b : ∀ a, ‖algebraMap B R a‖ ≤ M) {ε : {ε : ℝ // 0 < ε}} {x : R} (h : M * ‖x‖ < ε) : x ∈ lattice B R ε := fun a => by
  rw [Algebra.smul_def]; exact (norm_mul_le_of_le (b a) le_rfl).trans_lt h

theorem continuous_of_isCont [IsLocalRing Λ] (pt : IsPoint (algebraMap Λ R)) {f : G → R} (c : IsCont Λ f) : Continuous f := by
  obtain ⟨M, r, r0, r1, le⟩ := pt
  obtain ⟨_, ⟨s, rfl⟩, -, c⟩ := c
  refine Metric.continuous_iff'.2 fun t ε pos => ?_
  obtain ⟨n, hn⟩ := (s.eventually_all.2 fun x _ => (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).mul_const ‖x‖).eventually_lt_const
    (u := ε) (by simpa)).exists
  refine (c n t).mono fun t' h => ?_
  rw [ringJacobson_eq_maximalIdeal] at h
  rw [dist_eq_norm]
  refine norm_lt_of_lattice (ε := ⟨ε, pos⟩) (Submodule.smul_le.2 (fun a ha x hx => ?_) h)
  refine (Submodule.span_le (p := (lattice Λ R ⟨ε, pos⟩).comap (LinearMap.lsmul Λ R a))).2 (fun x hx b => ?_) hx
  rw [LinearMap.lsmul_apply, smul_smul, Algebra.smul_def]
  exact (norm_mul_le_of_le (le n _ (Ideal.mul_mem_left _ _ ha)) le_rfl).trans_lt (hn x hx)

theorem isCont_of_presents [Group G] [CompactSpace G] [Algebra Λ B] [IsScalarTower Λ B R] {M} (b : ∀ a, ‖algebraMap B R a‖ ≤ M)
    {ρ : MatRep G ν B} {m n : Type} [Fintype n] {D : Matrix m n B} {J u} (P : Presents (ρ.cocycleFam Λ J) D u) {h : G → ν → R}
    (c : Continuous h) (mul : ∀ a b, h (a * b) = h a + ρ.base R a *ᵥ h b) (unr : ∀ g ∈ J, h g = 0) : IsCont Λ h := by
  let U := Finsupp.linearCombination B fun x : G × ν => (Submodule.mkQ _ (u x.1 x.2) : RowCoker D)
  let H := Finsupp.linearCombination B fun x : G × ν => h x.1 x.2
  have onto : Function.Surjective U := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, ← P.span_univ]; congr 1; ext; simp
  have le : U.ker ≤ H.ker := fun x (hx : U x = 0) => by
    by_contra ne
    have pos : 0 < ‖H x‖ := norm_pos_iff.2 ne
    let N := lattice B R ⟨_, pos⟩
    have : (fun g i => N.mkQ (h g i)) ∈ ρ.cocycleFam Λ J (R ⧸ N) := by
      refine ⟨fun a b => funext fun i => ?_, .pi fun i => .of_isLocallyConstant ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_),
        fun g hg => by rw [unr g hg]; rfl⟩
      · rw [mul, Pi.add_apply, map_add, ← MatRep.lin_apply, MatRep.base_tensor, MatRep.tensor_apply, map_matVec]; rfl
      have : Continuous fun g => M * ‖h g i - h t i‖ := by fun_prop
      exact ((this.tendsto t).eventually_lt_const (u := ‖H x‖) (by simpa using pos)).mono fun g lt =>
        (Submodule.Quotient.eq _).2 (mem_lattice b lt)
    obtain ⟨f, -, hf⟩ := (P.represents _).surjOn this
    have : f ∘ₗ U = N.mkQ ∘ₗ H := by ext y; simpa [U, H] using congrFun₂ hf y.1 y.2
    exact (norm_lt_of_lattice ((Submodule.Quotient.mk_eq_zero N).1 ((LinearMap.congr_fun this x).symm.trans (by simp [hx])))).false
  refine ((P.represents R).mapsTo (Set.mem_univ (U.ker.liftQ H le ∘ₗ (U.quotKerEquivOfSurjective onto).symm.toLinearMap))).cont.congr
    fun t => funext fun i => ?_
  beta_reduce
  rw [show (Submodule.mkQ _ (u t i) : RowCoker D) = U (.single (t, i) 1) by simp [U], LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  simp [H]

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T : Set (Place p)} [CA.IsCNL Λ] [NormOneClass R] {ρ : MatRep K.toSubgroup ν R}

variable (Λ R) in
abbrev order : Subalgebra Λ R := Algebra.adjoin Λ (Submonoid.unitClosedBall R)

variable (Λ ρ S) in
structure AtPoint : Prop where
  point : IsPoint (algebraMap Λ R)
  rep : ρ.IsRep Λ S
  mem : ∀ g i j, ρ g i j ∈ order Λ R

namespace AtPoint
set_option linter.unusedSectionVars false

theorem base (pt : IsPoint (algebraMap Λ R)) {ρ : MatRep K.toSubgroup ν Λ} (h : ρ.IsRep Λ S) : AtPoint Λ S (ρ.base R) :=
  ⟨pt, h.base R, fun _ _ _ => Subalgebra.algebraMap_mem _ _⟩

variable (a : AtPoint Λ S ρ)
include a

theorem mono (h : S ⊆ T) : AtPoint Λ T ρ := ⟨a.point, a.rep.mono h, a.mem⟩

theorem twist {η : K.toSubgroup →* Rˣ} (c : IsLocallyConstant fun g => (η g : R)) (le : ∀ g, ‖(η g : R)‖ ≤ 1)
    (unr : ∀ g ∈ inertiaOff K.toSubgroup S, η g = 1) : AtPoint Λ S (ρ.twist η) :=
  ⟨a.point, a.rep.twist (.of_isLocallyConstant c) unr, fun g i j =>
    Subalgebra.mul_mem _ (Algebra.subset_adjoin (mem_closedBall_zero_iff.2 (le g))) (a.mem g i j)⟩

theorem exists_order : ∃ (M : ℝ) (r : MatRep K.toSubgroup ν (order Λ R)), (∀ x, ‖algebraMap (order Λ R) R x‖ ≤ M) ∧ r.IsRep Λ S ∧ r.base R = ρ := by
  obtain ⟨M, _, -, -, le⟩ := a.point
  have b : ∀ x, ‖algebraMap Λ R x‖ ≤ M := by simpa using le 0
  have M0 := (norm_nonneg _).trans (b 0)
  let r (g) : Matrix ν ν (order Λ R) := .of fun i j => ⟨_, a.mem g i j⟩
  have inj : Function.Injective ((algebraMap (order Λ R) R).mapMatrix (m := ν)) := Matrix.map_injective Subtype.val_injective
  have e (g) : (algebraMap (order Λ R) R).mapMatrix (r g) = ρ g := rfl
  refine ⟨M + 1, ⟨⟨r, inj (by simp only [e, map_one])⟩, fun x y => inj (by simp only [e, map_mul])⟩, fun x => ?_,
    ⟨a.rep.p_mem, fun i j => .of_injective (order Λ R).val.toLinearMap Subtype.val_injective (a.rep.cont i j),
      fun g hg => inj ((a.rep.unr g hg).trans (map_one _).symm)⟩, rfl⟩
  have : (order Λ R).toSubmodule ≤ lattice Λ R ⟨M + 1, by positivity⟩ := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
    exact fun x hx => mem_lattice b ((mul_le_of_le_one_right M0 (mem_closedBall_zero_iff.1 hx)).trans_lt (lt_add_one _))
  exact (norm_lt_of_lattice (this x.2)).le

theorem mem_cocycles (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) {h} : h ∈ ρ.cocycles Λ S ↔
    (Continuous h ∧ ∀ x y, h (x * y) = h x + ρ x *ᵥ h y) ∧ ∀ g ∈ inertiaOff K.toSubgroup S, h g = 0 := by
  refine ⟨fun c => ⟨⟨continuous_pi fun i => continuous_of_isCont a.point (c.cont.apply i), c.mul⟩, c.unr⟩, fun c => ⟨c.1.2, ?_, c.2⟩⟩
  obtain ⟨M, r, b, hr, rfl⟩ := a.exists_order
  obtain ⟨m, n, D, u, _, P, -⟩ := hr.exists_presents_Z1 hK hS
  exact isCont_of_presents b P c.1.1 c.1.2 c.2

theorem mem_locZ1 {w : Place p} {h} : h ∈ ρ.localOneCocycles Λ w ↔ Continuous h ∧ ∀ x y, h (x * y) = h x + ρ (Tate.toK x) *ᵥ h y := by
  refine ⟨fun c => ⟨continuous_pi fun i => continuous_of_isCont a.point (c.cont.apply i), c.mul⟩, fun c => ⟨c.2, ?_, by simp⟩⟩
  obtain ⟨M, r, b, hr, rfl⟩ := a.exists_order
  obtain ⟨m, n, D, u, _, P, -⟩ := hr.exists_presents_local w
  have : CompactSpace ↥(w.D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact
  exact isCont_of_presents b P c.1 c.2 (by simp)

end AtPoint
end ArtinSoluble.L.Crys
