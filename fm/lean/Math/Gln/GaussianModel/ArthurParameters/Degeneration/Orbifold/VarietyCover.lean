import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.SmoothFiniteCover
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.Defs

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Function
variable {k ι : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {W : Variety k} [Algebra.FiniteType k W.A] [IsDomain W.A] [Finite ι]
  {θ : W.G}
include p

theorem IsOrbifoldAmple.exists_cover [AddGroup.FG W.G] (h : IsOrbifoldAmple W θ) (fg : (W.deg 0).FG) (J : ι → Ideal W.A) : ∃ c : Cover W J, c.V.Generated (c.f.deg θ) := by
  obtain ⟨d, anti⟩ : ∃ d : PrimeSpectrum W.A → ℕ, StrictAnti d := ⟨_, Dim.strictAnti_td_quotient (k := k)⟩
  suffices ∀ n, ∃ c : Cover W J, ∀ y : c.V.Point, c.f.deg θ ∉ y.cone → d (c.f.pt y).toSpec + n ≤ d ⊥ from
    (this (d ⊥ + 1)).imp fun c H y => by_contra fun n => by have := H y n; omega
  intro n
  induction n with
  | zero => exact ⟨default, fun _ _ => anti.antitone bot_le⟩
  | succ n ih =>
    obtain ⟨c, ih⟩ := ih
    have := Algebra.FiniteType.isNoetherianRing k c.V.A
    have closed : IsClosed {y : c.V.Point | c.f.deg θ ∉ y.cone} := by
      convert isClosed_zeros (.span (c.V.deg (c.f.deg θ) : Set c.V.A)); ext; simp [Point.mem_cone, Ideal.span_le, Set.subset_def]
    obtain ⟨e, H⟩ := (h.comap c.deg.2).step p (c.fg_zero fg) (fun i => (J i).map c.f.ring) (finite_minimal closed)
    refine ⟨c.comp e, fun y base => ?_⟩
    obtain ⟨x, l, min⟩ := exists_minimal_le closed (mt e.f.mem_cone base)
    have := @anti (c.f.pt x).toSpec (c.f.pt (e.f.pt y)).toSpec (c.strictMono (l.lt_of_ne fun q => base (H y (q ▸ min))))
    have := ih x min.1
    rw [Map.pt_comp]; omega

theorem exists_projective (h : Orbifold W θ) (J : ι → Ideal W.A) : ∃ c : Cover W J, c.V.Projective := by
  have fg := h.fg_group
  have amp : IsOrbifoldAmple W θ := h.ample
  choose n H using amp.exists_add
  obtain ⟨s, span⟩ := fg.out
  obtain ⟨c, gen, all⟩ : ∃ c : Cover W J, c.V.Generated (c.f.deg θ) ∧ ∀ g ∈ s, c.V.Generated (c.f.deg (g + n g • θ)) := by
    clear span
    induction s using Finset.induction with
    | empty => simpa using amp.exists_cover p h.fg_zero J
    | insert g s _ ih =>
      obtain ⟨c, a, b⟩ := ih
      obtain ⟨e, q⟩ := ((H g).comap c.deg.2).exists_cover p (c.fg_zero h.fg_zero) fun i => (J i).map c.f.ring
      exact ⟨c.comp e, a.comap e.f, (Finset.forall_mem_insert ..).2 ⟨q, fun g m => (b g m).comap e.f⟩⟩
  refine ⟨c, inferInstance, inferInstance, c.fg_zero h.fg_zero, inferInstance, _,
    gen.ample fun x => c.deg.2.forall.2 fun g => (amp.comap c.deg.2).of_span ?_, fun {i _} pos => c.f.sumsOf.mem_radical c.finite.to_isIntegral fun s m p e => ?_⟩
  · refine (AddSubgroup.closure_le ((AddSubgroup.closure x.cone).comap c.f.deg)).2 (fun g m => ?_) (span.ge (AddSubgroup.mem_top g))
    simpa using sub_mem (AddSubgroup.subset_closure (all g m x)) (AddSubgroup.subset_closure (gen.nsmul (n g) x))
  have e : s.deg = (m * i) • θ := c.deg.1 (by simpa [mul_smul] using e)
  exact Map.Affine.mem_radical c.f (h.irrelevant (n := m * i) (by positivity) (e ▸ s.mem))

end ArthurParameters.Cut.Orbifold₂
