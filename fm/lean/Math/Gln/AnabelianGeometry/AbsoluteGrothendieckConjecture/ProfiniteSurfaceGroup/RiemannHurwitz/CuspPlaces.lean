import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.QuotientAction

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {KK : Type} [Field KK] [Algebra k KK] {ac : G →* RingAut KK}

theorem fixes_translatePlace_iff_conj_fixes (hk : ∀ (f : G) (s : k), ac f (algebraMap k KK s) = algebraMap k KK s) (f t : G)
    (O : Place k KK) : MapsPlaceTo ac f (translatePlace hk t O) (translatePlace hk t O) ↔ MapsPlaceTo ac (t⁻¹ * f * t) O O := by
  constructor
  · intro h
    have := movesPlace_mul (movesPlace_mul (movesPlace_translatePlace hk t O) h) (movesPlace_inv (movesPlace_translatePlace hk t O))
    rwa [← mul_assoc] at this
  · intro h
    have := movesPlace_mul (movesPlace_mul (movesPlace_inv (movesPlace_translatePlace hk t O)) h) (movesPlace_translatePlace hk t O)
    have e : t * ((t⁻¹ * f * t) * t⁻¹) = f := by group
    rwa [e] at this

variable {M : Type} [Field M] [Algebra k M] [CompactSpace G] {j : M →ₐ[k] KK}
  {N : Subgroup G} {n : ℕ} {x : Fin n → G} {O : Fin n → Place k KK}

theorem fixes_cuspPlace_of_mem_procyclic (hP : HasCuspStabilisers ac N x O) (c : Fin n) {z : G} (hz : z ∈ Cyc (x c)) : MapsPlaceTo ac z (O c) (O c) :=
  (hP.1 c z).2 (Subgroup.mem_sup_left hz)

theorem cusp_places_injective (hOrb : Orb_Cut) (hlin : Lin k ac) (hfix : Fix ac j) (hP : HasCuspStabilisers ac N x O) (malnormal_quotientKernel : Mal N x)
    (bp : Fin n → Place k M) (hbp : ∀ c, (O c).1.comap (j : M →+* KK) = (bp c).1) : Function.Injective bp := by
  intro c c' h
  obtain ⟨f, hf⟩ := ((hOrb k M G KK ac j hlin hfix).2.2 (O c) (O c')).1 (by rw [hbp, hbp, h])
  refine (malnormal_quotientKernel.2 c c' f fun z hz => (hP.1 c' _).1 ?_).1
  have := movesPlace_mul (movesPlace_mul (movesPlace_inv hf) (fixes_cuspPlace_of_mem_procyclic hP c hz)) hf
  rwa [← mul_assoc] at this

theorem mem_of_fixes_place_outside_branch_points (hOrb : Orb_Cut) (hlin : Lin k ac) (hfix : Fix ac j) (hP : HasCuspStabilisers ac N x O)
    (bp : Fin n → Place k M) (hbp : ∀ c, (O c).1.comap (j : M →+* KK) = (bp c).1) (S : Finset (Place k M))
    (hSb : ∀ V, V ∈ S ↔ ∃ c, bp c = V) :
    ∀ (O' : Place k KK) (V : Place k M), O'.1.comap (j : M →+* KK) = V.1 → V ∉ S →
      ∀ f : G, MapsPlaceTo ac f O' O' → f ∈ N := by
  intro O' V hV hS
  rcases hP.2 O' with ⟨c, f, hf⟩ | h
  · exfalso
    have h1 := ((hOrb k M G KK ac j hlin hfix).2.2 (O c) O').2 ⟨f, hf⟩
    rw [hbp, hV] at h1
    exact hS ((hSb V).2 ⟨c, Subtype.ext h1⟩)
  · exact h

end

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
