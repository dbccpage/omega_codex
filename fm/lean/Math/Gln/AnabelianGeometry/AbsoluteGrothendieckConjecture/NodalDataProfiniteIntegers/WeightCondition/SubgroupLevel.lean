import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.Theorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Defs

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ Γ1 Γ' : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]
  {E2 : Type} [Group E2] [TopologicalSpace E2] [IsTopologicalGroup E2] [CompactSpace E2] [T2Space E2]
  [TotallyDisconnectedSpace E2]
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
  [TotallyDisconnectedSpace E']

theorem map_mem_proP_kernel {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] (φ : A →* B)
    (hc : Continuous φ) (hs : Function.Surjective φ) {a : A}
    (h : ∀ V : Subgroup A, V.Normal → IsOpen (V : Set A) → (∃ b : ℕ, V.index = p ^ b) → a ∈ V) :
    ∀ V : Subgroup B, V.Normal → IsOpen (V : Set B) → (∃ b : ℕ, V.index = p ^ b) → φ a ∈ V := fun V h1 h2 h3 =>
  h (V.comap φ) (h1.comap _) (h2.preimage hc) (by rwa [Subgroup.index_comap_of_surjective _ hs])

theorem exists_level_of_subgroup {π : E →* Γ} (hπ : Continuous π) {N : Subgroup π.ker} (hN : IsOpenNormalInExtension p π N) {EU : Subgroup E}
    {π1 : E2 →* Γ1} {Q : EU →* E2} {q : N →* π1.ker} (hQ : Quo p π N EU π1 Q q) {π' : E' →* Γ'}
    (hπ' : Continuous π') (j : E' →* E) (hj : Continuous j) (hi : Function.Injective j)
    (hpr : ∀ e : E', ((π (j e) : Γ) : padicAbsGaloisGroup p) = π' e)
    (hs : ∀ e ∈ EU, ∃ u ∈ N, ∃ γ ∈ j.range, e = (u : E) * γ) (D : Subgroup N)
    (hD : ∀ d : N, d ∈ D ↔ ((d : π.ker) : E) ∈ j.range) (hO : ∀ u ∈ D, q u = 1 ↔ CurveGroupIsomorphisms.InO p D u) :
    ∃ (B : Subgroup E2) (U : Subgroup π'.ker) (EU' : Subgroup E') (Q' : EU' →* B)
      (q' : U →* (π1.comp B.subtype).ker) (r : U →* N), IsClosed (B : Set E2) ∧ IsOpenNormalInExtension p π' U ∧
      Quo p π' U EU' (π1.comp B.subtype) Q' q' ∧
      (∀ u : U, ((r u : π.ker) : E) = j (u : π'.ker) ∧ ((q' u : B) : E2) = q (r u)) ∧
      (∀ b : E2, b ∈ B ↔ ∃ e : EU, (e : E) ∈ j.range ∧ Q e = b) ∧ ∀ d : π1.ker, (d : E2) ∈ B ↔ d ∈ D.map q := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ'
  let κ : π'.ker →* π.ker := (j.comp π'.ker.subtype).codRestrict _ fun d => Subtype.ext (by
    rw [MonoidHom.comp_apply, hpr, show π' (π'.ker.subtype d) = 1 from d.2]; rfl)
  have hκ : Continuous κ := (hj.comp continuous_subtype_val).subtype_mk _
  let U := N.comap κ
  have hU : IsOpen (U : Set π'.ker) := hN.1.preimage hκ
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  let r : U →* N := (κ.comp U.subtype).codRestrict N fun u => u.2
  have hr : Continuous r := (hκ.comp continuous_subtype_val).subtype_mk _
  let EU' := EU.comap j
  have hE : IsOpen (EU' : Set E') := q1.preimage hj
  have : CompactSpace EU' := isCompact_iff_compactSpace.1 (EU'.isClosed_of_isOpen hE).isCompact
  let j' : EU' →* EU := (j.comp EU'.subtype).codRestrict EU fun e => e.2
  have hj' : Continuous (Q.comp j') := q6.comp ((hj.comp continuous_subtype_val).subtype_mk _)
  let B := (Q.comp j').range
  have hB : ∀ b : E2, b ∈ B ↔ ∃ e : EU, (e : E) ∈ j.range ∧ Q e = b := fun b =>
    ⟨fun ⟨e, he⟩ => ⟨j' e, ⟨e, rfl⟩, he⟩, fun ⟨e, ⟨γ, hγ⟩, he⟩ => ⟨⟨γ, show j γ ∈ EU from hγ ▸ e.2⟩,
      (congrArg Q (Subtype.ext hγ)).trans he⟩⟩
  have hc : ∀ d : π1.ker, (d : E2) ∈ B ↔ d ∈ D.map q := fun d => by
    rw [hB]
    constructor
    · rintro ⟨e, h1, h2⟩
      have h3 : π e = 1 := Subtype.ext (by rw [← q8, h2, show π1 d = 1 from d.2]; rfl)
      exact ⟨⟨⟨e, h3⟩, (q2 _).1 e.2⟩, (hD _).2 h1, Subtype.ext ((q9 _ e rfl).symm.trans h2)⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨_, (q2 _).2 u.2⟩, (hD _).1 hu, q9 u _ rfl⟩
  have hrD : ∀ u : U, r u ∈ D := fun u => (hD _).2 ⟨_, rfl⟩
  let q' : U →* (π1.comp B.subtype).ker := ((π1.ker.subtype.comp (q.comp r)).codRestrict B fun u =>
    (hc _).2 ⟨_, hrD u, rfl⟩).codRestrict _ fun u => (q (r u)).2
  have hb : Function.Bijective (r.codRestrict D hrD) := by
    refine ⟨fun a b h => Subtype.ext (Subtype.ext (hi (congrArg (fun c : D => (((c : N) : π.ker) : E)) h))), fun d => ?_⟩
    obtain ⟨γ, hγ⟩ := (hD _).1 d.2
    have h1 : π' γ = 1 := Subtype.ext (by rw [← hpr, hγ, show π ((d : N) : π.ker) = 1 from ((d : N) : π.ker).2]; rfl)
    have h2 : κ ⟨γ, h1⟩ = (d : N) := Subtype.ext hγ
    exact ⟨⟨⟨γ, h1⟩, show κ _ ∈ N from h2 ▸ (d : N).2⟩, Subtype.ext (Subtype.ext h2)⟩
  let θ := MulEquiv.ofBijective _ hb
  have hθ : Continuous θ := hr.subtype_mk _
  have hθ' : Continuous θ.symm := (show Continuous θ.toEquiv from hθ).continuous_symm_of_equiv_compact_to_t2
  refine ⟨B, U, EU', (Q.comp j').rangeRestrict, q', r, (isCompact_range hj').isClosed, ⟨hU, fun e u hu => ?_⟩,
    ⟨hE, fun f => q2 (κ f), q3, q4.comp continuous_subtype_val, fun σ => ?_, hj'.subtype_mk _,
      MonoidHom.rangeRestrict_surjective _, fun e => (q8 (j' e)).trans (hpr e), fun u e he => Subtype.ext
        (q9 (r u) (j' e) (congrArg j he)), ((continuous_subtype_val.comp (q10.1.comp hr)).subtype_mk _).subtype_mk _,
      fun z => ?_, fun u => ?_⟩, fun u => ⟨rfl, rfl⟩, hB, hc⟩
  · have h1 : κ (MulAut.conjNormal e u) = MulAut.conjNormal (j e) (κ u) := Subtype.ext (by
      show j _ = j e * j _ * (j e)⁻¹
      rw [← map_inv, ← map_mul, ← map_mul]; rfl)
    show κ _ ∈ N
    rw [h1]
    exact hN.2 _ _ hu
  · obtain ⟨e, rfl⟩ := q5 σ
    obtain ⟨e, rfl⟩ := q7 e
    obtain ⟨u, hu, γ, hγ, h1⟩ := hs e e.2
    have h2 : γ ∈ EU := by
      have := EU.mul_mem (EU.inv_mem ((q2 u).2 hu)) e.2
      rwa [h1, inv_mul_cancel_left] at this
    refine ⟨⟨Q ⟨γ, h2⟩, (hB _).2 ⟨_, hγ, rfl⟩⟩, Subtype.ext ?_⟩
    show ((π1 (Q _) : Γ1) : padicAbsGaloisGroup p) = _
    rw [q8, q8, h1, map_mul, show π u = 1 from u.2, one_mul]
  · obtain ⟨d, hd, e⟩ := (hc ⟨((z : B) : E2), z.2⟩).1 (z : B).2
    obtain ⟨u, hu⟩ := hb.2 ⟨d, hd⟩
    refine ⟨u, Subtype.ext (Subtype.ext ?_)⟩
    show ((q (r u) : π1.ker) : E2) = _
    rw [show r u = d from congrArg Subtype.val hu, e]
  · refine Iff.trans (b := q (r u) = 1) ⟨fun h => Subtype.ext (congrArg (fun c : (π1.comp B.subtype).ker => ((c : B) : E2)) h),
      fun h => Subtype.ext (Subtype.ext (congrArg (fun c : π1.ker => (c : E2)) h))⟩ ((hO _ (hrD u)).trans ⟨fun ⟨_, h⟩ => ?_, fun h =>
        ⟨hrD u, map_mem_proP_kernel θ.toMonoidHom hθ θ.surjective h⟩⟩)
    have := map_mem_proP_kernel θ.symm.toMonoidHom hθ' θ.symm.surjective (a := θ u) h
    rwa [show θ.symm.toMonoidHom (θ u) = u from θ.symm_apply_apply u] at this

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
