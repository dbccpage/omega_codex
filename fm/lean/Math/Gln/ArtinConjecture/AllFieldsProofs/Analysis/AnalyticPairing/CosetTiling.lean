import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

theorem tile (h : ℕ) : ∃ 𝔉 : Vec.Frame N F, ∀ᶠ j in atTop, ∀ W, IsBox F h W → ∀ g ∈ Vec.cpt K N,
    ∃ t : Finset (GL (Fin N) K × GL (Fin N) K), (∀ ab ∈ t, ab.1 ∈ Vec.cpt K N ∧ ab.2 ∈ Vec.cpt K N) ∧
      (t : Set (GL (Fin N) K × GL (Fin N) K)).PairwiseDisjoint (fun ab => coset F 𝔉 j g ab.1 ab.2) ∧
      W = ⋃ ab ∈ t, coset F 𝔉 j g ab.1 ab.2 := by
  classical
  have o : IsOpen {u : GL (Fin N) K × GL (Fin N) K | ∃ z, (Vec.cen N F z)⁻¹ * u.1 ∈ lev K N h ∧ Vec.cen N F z * u.2 ∈ lev K N h} := by
    have op : IsOpen (lev K N h : Set (GL (Fin N) K)) :=
      (lev K N h).isOpen_of_mem_nhds (g := 1) ((basis_lev (K := K) (N := N)).mem h)
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun z => (op.preimage ((continuous_const_mul _).comp continuous_fst)).inter
      (op.preimage ((continuous_const_mul _).comp continuous_snd))
  obtain ⟨𝔉, ev⟩ := Vec.OverconvergentVectorExistence.shrink F (Fact.out : 7 ≤ p) (NeZero.pos N) o fun z => ⟨z, by simp, by simp⟩
  refine ⟨𝔉, ?_⟩
  filter_upwards [ev, 𝔉.eventually_subgroup] with j sub ⟨U, e, oU, _⟩ W hW g hg
  let φ : GL (Fin N) K × GL (Fin N) K → GL (Fin N) K × GL (Fin N) K := fun k => (k.1, g * k.2 * g⁻¹)
  let r : Setoid (GL (Fin N) K × GL (Fin N) K) :=
    ⟨fun k l => ((φ k).1⁻¹ * (φ l).1, (φ l).2 * (φ k).2⁻¹) ∈ 𝔉.U j, (Vec.OverconvergentVectorExistence.equivalence U e).comap φ⟩
  have hc (k l : GL (Fin N) K × GL (Fin N) K) : l ∈ coset F 𝔉 j g (φ k).1 (φ k).2 ↔ r k l := Iff.rfl
  have closed {k l} (hk : k ∈ W) (kl : r k l) : l ∈ W := by
    obtain ⟨z, hu, hv⟩ := sub kl
    have hgk : (g * k.2)⁻¹ ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := inv_mem (mul_mem hg (hW.le hk).2)
    refine Eq.mp ?_ (hW.mem k hk z _ hu _ (Circ.conj_lev hgk hv))
    congr 1
    ext1 <;> simp only [φ, mul_inv_rev, inv_inv, map_inv, ← mul_assoc]
    · simp [Circ.cen_comm, mul_assoc]
    · simp [Circ.cen_comm, mul_assoc]
  obtain ⟨s, hs⟩ := (Vec.OverconvergentVectorExistence.isCompact_sq (K := K) (N := N)).elim_finite_subcover (fun k => {l | r k l})
    (fun k => oU.preimage (by fun_prop)) fun k _ => Set.mem_iUnion.2 ⟨k, r.iseqv.refl k⟩
  let rep : Quotient r → GL (Fin N) K × GL (Fin N) K := fun q => φ q.out
  refine ⟨((s.image (Quotient.mk r)).filter fun q => q.out ∈ W).image rep, ?_, ?_, ?_⟩
  · intro ab hab
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hab
    have := hW.le (Finset.mem_filter.1 hq).2
    exact ⟨this.1, (mul_mem (mul_mem hg this.2) (inv_mem hg) : _ ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N)⟩
  · intro a ha b hb ne
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hb
    refine Set.disjoint_left.2 fun l hl hl' => ne (congrArg rep ?_)
    rw [← q.out_eq, ← q'.out_eq]
    exact Quotient.sound (r.iseqv.trans ((hc _ _).1 hl) (r.iseqv.symm ((hc _ _).1 hl')))
  · ext l
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_filter, exists_prop]
    refine ⟨fun hl => ?_, ?_⟩
    swap
    · rintro ⟨_, ⟨q, ⟨_, hq⟩, rfl⟩, hl'⟩
      exact closed hq ((hc _ _).1 hl')
    obtain ⟨k, hk, kl⟩ := Set.mem_iUnion₂.1 (hs (hW.le hl))
    have eq : r (Quotient.mk r k).out l := r.iseqv.trans (Quotient.mk_out k) kl
    exact ⟨_, ⟨_, ⟨⟨k, hk, rfl⟩, closed hl (r.iseqv.symm eq)⟩, rfl⟩, (hc _ _).2 eq⟩

end ArtinAllFieldsProofs.AnalyticPairing
