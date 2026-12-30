import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.CompactGroupQuotient

namespace AbsoluteGrothendieck.PuncturedLineGroup.Cv
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
  {U : Subgroup π.ker} {EU : Subgroup E} {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1] [TopologicalSpace E1]
  [IsTopologicalGroup E1] [T2Space E1] {π1 : E1 →* Γ1} {Q : EU →* E1} {q : U →* π1.ker}

theorem exists_quotient_action_on_tower (hQ : Quo p π U EU π1 Q q) {N : Subgroup π.ker} (hk : ∀ e : EU, Q e = 1 → ∃ f ∈ N, (f : E) = e)
    {n n1 g g1 : ℕ} {x : Fin n → π.ker} {y : Fin n1 → π1.ker} {L : Type} [Field L] [Algebra (Qb p) L]
    {al : E →* RingAut L} (hA : IsSemilinearTowerAction₂ p π N x g al) {af : π1.ker →* RingAut L}
    (h1 : ∀ u : U, (al.comp π.ker.subtype) u = af (q u)) (h2 : IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1) :
    ∃ a1 : E1 →* RingAut L, IsSemilinearTowerAction₂ p π1 ⊥ y g1 a1 := by
  obtain ⟨q1, q2, -, -, -, q6, q7, q8, q9, q10⟩ := hQ
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen q1).isCompact
  obtain ⟨a1, ha⟩ := ProLQuotients.gr_lift Q q7 (al.comp EU.subtype) fun e he => by
    obtain ⟨f, hf, h⟩ := hk e he
    change al (e : E) = 1
    rw [← h]
    exact (hA.2.2.2.1 f).2 hf
  have e1 : a1.comp π1.ker.subtype = af := MonoidHom.ext fun z => by
    obtain ⟨u, rfl⟩ := q10.2.1 z
    change a1 (q u : E1) = _
    rw [← q9 u ⟨_, (q2 _).2 u.2⟩ rfl, ha, ← h1]
    rfl
  refine ⟨a1, fun e => ?_, fun z => ?_, e1 ▸ h2⟩
  · obtain ⟨e, rfl⟩ := q7 e
    rw [ha, q8]
    exact hA.1 e
  · refine (q6.isClosedMap.isQuotientMap q6 q7).isOpen_preimage.1 ?_
    convert (hA.2.1 z).preimage (continuous_subtype_val : Continuous fun e : EU => (e : E)) using 1
    ext e
    change a1 (Q e) z = z ↔ _
    rw [ha]
    rfl

theorem quotient_map_conjNormal (hQ : Quo p π U EU π1 Q q) (e : EU) (v v' : U)
    (hv : (v' : π.ker) = MulAut.conjNormal (e : E) (v : π.ker)) : q v' = MulAut.conjNormal (Q e) (q v) := by
  obtain ⟨-, q2, -, -, -, -, -, -, q9, -⟩ := hQ
  refine Subtype.ext ?_
  let v0 : EU := ⟨((v : π.ker) : E), (q2 _).2 v.2⟩
  rw [← q9 v' (e * v0 * e⁻¹) (by rw [hv]; rfl), MulAut.conjNormal_apply, ← q9 v v0 rfl, map_mul, map_mul, map_inv]

end
end AbsoluteGrothendieck.PuncturedLineGroup.Cv
