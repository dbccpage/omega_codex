import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Cycles.Subquotients

noncomputable section
namespace RamanujanBound.Variety

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {x y z : X.Point}

variable (X) in
abbrev Component := {x : X.Point // IsMin x}

instance : Finite X.Component := Set.Finite.to_subtype (s := {x : X.Point | IsMin x}) <|
  (finite_minimal (isClosed_univ (X := X.Point))).subset fun _ m => ⟨trivial, fun _ _ l => m l⟩

instance : Fintype X.Component := .ofFinite _

theorem Point.pureDim_cut (x : X.Point) : (X.cut x.ideal).PureDim x.dim := X.dim_cut_point x ▸ pureDim_of_integral _

variable [X.IsSmooth]

instance Point.isDomain_ring (x : X.Point) : IsDomain x.Ring := (IsSmooth.out (X := X)).regular.isDomain (X.mem_zeros.2 bot_le) (le_refl x)

theorem Point.mem_isMin_iff (m : IsMin x) (l : x ≤ y) {a : X.A} : a ∈ x.ideal ↔ ∃ b ∉ y.ideal, b * a = 0 := by
  have e {a} : a ∈ RingHom.ker (algebraMap X.A y.Ring) ↔ ∃ b ∉ y.ideal, b * a = 0 := by simp [IsLocalization.map_eq_zero_iff y.ideal.primeCompl]
  have le : RingHom.ker (algebraMap X.A y.Ring) ≤ x.ideal := fun _ z =>
    have ⟨_, n, z⟩ := e.1 z
    (x.isPrime.mem_or_mem_of_mul_eq_zero z).resolve_left (n <| l ·)
  have := RingHom.ker_isPrime (algebraMap X.A y.Ring)
  exact .trans ⟨fun h => core_le (m (b := .of _ fun i => x.relevant (i.trans le)) (core_le.trans le) h), (le ·)⟩ e

theorem Point.isMin_unique (m : IsMin x) (m' : IsMin z) (l : x ≤ y) (l' : z ≤ y) : x = z :=
  Point.ext (Ideal.ext fun _ => (mem_isMin_iff m l).trans (mem_isMin_iff m' l').symm)

instance (c : X.Component) : (X.cut c.1.ideal).IsSmooth := (isSmooth_iff _).2 fun y =>
  (isSmoothAt_cut_iff rfl (X.isSmooth_iff.1 ‹_› _)).2 fun _ m _ =>
    have ⟨b, n, e⟩ := (Point.mem_isMin_iff (y := (X.cutMap _).pt y) c.2 ((X.range_pt_cut c.1.ideal).le ⟨y, rfl⟩)).1 m
    ⟨b, n, e ▸ zero_mem _⟩

theorem IsAdditive.sum_components {B : Type*} [AddCommGroup B] {l : X.Mod → B} (hl : IsAdditive .univ l) : ∑ c : X.Component, l c.1.sheaf = l X.O := by
  classical
  rw [← hl.pi fun _ => .of_finite (Set.subset_univ _)]
  refine (hl.of_isoOn (.of_finite (Set.subset_univ _)) (V := X.O) (W := .pi fun c : X.Component => c.1.sheaf)
    ⟨LinearMap.pi fun c => c.1.ideal.mkQ, fun m _ _ => ⟨_, m, rfl⟩⟩ fun y _ => ?_).symm
  obtain ⟨x, le, m⟩ := y.exists_isMin_le
  refine ⟨Point.injective_iff.2 fun a z => (Point.mem_isMin_iff m le).1 ((Submodule.Quotient.mk_eq_zero _).1 (congrFun z ⟨x, m⟩)), Point.surjective_iff.2 fun v => ?_⟩
  obtain ⟨b, hb, n⟩ := SetLike.not_le_iff_exists.1 fun h : (Finset.univ.erase (⟨x, m⟩ : X.Component)).inf (·.1.ideal) ≤ y.ideal =>
    have ⟨c, n, l⟩ := y.isPrime.inf_le'.1 h
    Finset.ne_of_mem_erase n (Subtype.ext (Point.isMin_unique c.2 m l le))
  obtain ⟨a, e⟩ := x.ideal.mkQ_surjective (v ⟨x, m⟩)
  refine ⟨b, n, b • a, funext fun c => show b • c.1.ideal.mkQ a = b • v c from ?_⟩
  obtain rfl | ne := eq_or_ne c ⟨x, m⟩
  · exact congrArg _ e
  · have := c.1.over.kills b (Submodule.mem_finsetInf.1 hb c (by simpa))
    exact (this _).trans (this _).symm

end RamanujanBound.Variety
