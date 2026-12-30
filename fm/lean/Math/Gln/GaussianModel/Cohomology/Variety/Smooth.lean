import Gln.GaussianModel.Cohomology.Defs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

namespace RamanujanBound.Variety

section
variable {k : Type} [CommRing k] (X Y : Variety k)

theorem isSmooth_iff : X.IsSmooth ↔ ∀ x : X.Point, Algebra.IsSmoothAt k x.ideal :=
  ⟨fun h x => h.out x (X.mem_zeros.2 bot_le), fun h => ⟨fun x _ => h x⟩⟩

theorem isSmoothAt_of_under {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallySmooth A B]
    (p : Ideal B) [p.IsPrime] (_ : Algebra.IsSmoothAt k (p.under A)) : Algebra.IsSmoothAt k p :=
  letI := Localization.AtPrime.algebraOfLiesOver (p.under A) p
  have : Algebra.FormallySmooth (Localization.AtPrime (p.under A)) (Localization.AtPrime p) := .localization_base (p.under A).primeCompl
  Algebra.FormallySmooth.comp k (Localization.AtPrime (p.under A)) _

instance isSmooth_toric {σ β G : Type} [Finite σ] [Fintype β] [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G] (w : σ → G) (block : β → Set σ) :
    (toric k w block).IsSmooth :=
  have : Algebra.FormallySmooth k (toric k w block).A := inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial σ k))
  ⟨smoothAlong_of_formallySmooth⟩

instance isSmooth_prod [X.Projective] [Y.Projective] [h : X.IsSmooth] [h' : Y.IsSmooth] : (X.prod Y).IsSmooth :=
  ⟨by simpa only [Ideal.map_bot, sup_idem] using h.out.prod h'.out⟩

instance isSmooth_extend [X.Projective] [h : X.IsSmooth] (K : Type) [CommRing K] [Algebra k K] : (X.extend K).IsSmooth :=
  ⟨by simpa only [Ideal.map_bot] using h.out.extend K⟩

end

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {d e : ℕ}

theorem Point.exists_isMin_le (x : X.Point) : ∃ y ≤ x, IsMin y := by
  obtain ⟨y, l, h⟩ := (measure fun y : X.Point => X.dim - y.dim).wf.has_min (Set.Iic x) ⟨x, Set.mem_Iic.2 le_rfl⟩
  refine ⟨y, l, isMin_iff_forall_not_lt.2 fun z lt => h z (lt.le.trans l) ?_⟩
  have := Point.dim_lt lt
  have := z.dim_le
  change X.dim - z.dim < X.dim - y.dim
  omega

theorem PureDim.dim_le (h : X.PureDim d) (x : X.Point) : x.dim ≤ d :=
  have ⟨y, l, m⟩ := x.exists_isMin_le
  h y m ▸ Point.dim_anti l

theorem PureDim.exists_le (h : X.PureDim d) (x : X.Point) : ∃ y ≤ x, y.dim = d :=
  x.exists_isMin_le.imp fun y e => ⟨e.1, h y e.2⟩

omit [X.Projective] in
theorem PureDim.of_exists (h : ∀ x : X.Point, ∃ y ≤ x, y.dim = d) : X.PureDim d := fun x m =>
  have ⟨_, l, e⟩ := h x
  m.eq_of_le l ▸ e

theorem PureDim.dim_eq [n : Nonempty X.Point] (h : X.PureDim d) : X.dim = d :=
  have ⟨y, _, e⟩ := h.exists_le n.some
  (dim_le_iff.2 h.dim_le).antisymm (e ▸ y.dim_le)

variable (X) in
theorem pureDim_of_integral [X.Integral] : X.PureDim X.dim := .of_exists fun x => ⟨_, generic_le x, dim_generic⟩

variable (k) in
theorem pureDim_space (σ : Type) [Fintype σ] [Nonempty σ] : (space k σ).PureDim (Fintype.card σ - 1) :=
  dim_space (k := k) σ ▸ pureDim_of_integral _

variable (k) in
theorem pureDim_space_fin (n : ℕ) : (space k (Fin (n + 1))).PureDim n := by simpa using pureDim_space k (Fin (n + 1))

theorem PureDim.prod (h : X.PureDim d) (h' : Y.PureDim e) : (X.prod Y).PureDim (d + e) := .of_exists fun z => by
  obtain ⟨x, a, rfl⟩ := h.exists_le ((X.fst Y).pt z)
  obtain ⟨y, b, rfl⟩ := h'.exists_le ((X.snd Y).pt z)
  exact (X.exists_le_prod Y a b).imp fun _ e => ⟨e.1, e.2.2.2⟩

theorem PureDim.extend (h : X.PureDim d) (K : Type) [Field K] [Algebra k K] : (X.extend K).PureDim d := .of_exists fun z => by
  obtain ⟨x, a, rfl⟩ := h.exists_le ((X.extendMap K).pt z)
  exact (X.exists_le_extend K a).imp fun _ e => ⟨e.1, e.2.2⟩

end RamanujanBound.Variety
