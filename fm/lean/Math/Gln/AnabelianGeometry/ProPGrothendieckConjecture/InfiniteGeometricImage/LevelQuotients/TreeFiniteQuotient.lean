import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology MulAction
section
variable (B X : Type) [Group B] [TopologicalSpace B] [MulAction B X]
@[reducible] def tbT : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∀ᶠ b in 𝓝 (1 : B), b • x ∈ U
  isOpen_univ := fun _ _ => .of_forall fun _ => trivial
  isOpen_inter _ _ a b x m := (a x m.1).and (b x m.2)
  isOpen_sUnion _ h x := fun ⟨t, m, n⟩ => (h t m x n).mono fun _ e => ⟨t, m, e⟩
def tbS : Prop := Finite (orbitRel.Quotient B X) ∧ ∀ x y : X, x ≠ y → ∀ᶠ b in 𝓝 (1 : B), b • x ≠ y
variable {X}
def isLocallyInvariant {Z : Type} (f : X → Z) : Prop := ∀ x, ∀ᶠ b in 𝓝 (1 : B), f (b • x) = f x
variable {B}
theorem isLocallyConstant_iff_isLocallyInvariant {Z : Type} (f : X → Z) : @IsLocallyConstant X Z (tbT B X) f ↔ isLocallyInvariant B f :=
  ⟨fun h x => h {f x} x rfl, fun h s x m => (h x).mono fun b e => show f (b • x) ∈ s from e ▸ m⟩
theorem continuous_equivariant_orbitTopology {X' : Type} [MulAction B X'] (f : X →[B] X') : Continuous[tbT B X, tbT B X'] f :=
  continuous_def.2 fun U h x m => (h (f x) m).mono fun b e => show f (b • x) ∈ U from map_smul f b x ▸ e
variable [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
theorem orbitTopology_compact_totallySeparated_continuousSMul (s : tbS B X) : @CompactSpace X (tbT B X) ∧ @TotallySeparatedSpace X (tbT B X) ∧ @ContinuousSMul B X _ _ (tbT B X) := by
  let _ := tbT B X
  have := s.1
  have nb : ∀ P : B → Prop, (∀ᶠ b in 𝓝 (1 : B), P b) → ∃ N : OpenNormalSubgroup B, ∀ b ∈ N.toSubgroup, P b := fun P h => by
    obtain ⟨W, hW, o, m⟩ := mem_nhds_iff.1 h
    exact (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m).imp fun N n b a => hW (n a)
  have iv : ∀ (N : OpenNormalSubgroup B) (U : Set X), (∀ b ∈ N.toSubgroup, ∀ x ∈ U, b • x ∈ U) → IsOpen U := fun N U h x m =>
    eventually_of_mem N.toOpenSubgroup.mem_nhds_one fun b a => h b a x m
  have ob : ∀ (N : OpenNormalSubgroup B) (x : X), ∀ b ∈ N.toSubgroup, ∀ y ∈ {y | ∃ n ∈ N.toSubgroup, n • x = y}, b • y ∈ {y | ∃ n ∈ N.toSubgroup, n • x = y} := by
    rintro N x b a _ ⟨n, m, rfl⟩
    exact ⟨_, mul_mem a m, mul_smul _ _ _⟩
  have cs : ContinuousSMul B X := ⟨continuous_def.2 fun U h => isOpen_prod_iff.2 fun b x m => by
    obtain ⟨N, n⟩ := nb _ (h _ m)
    refine ⟨(· * b⁻¹) ⁻¹' N.toSubgroup, _, N.isOpen.preimage (by fun_prop), iv N _ (ob N x), by simp, ⟨1, one_mem _, one_smul _ _⟩, ?_⟩
    rintro ⟨c, _⟩ ⟨a, d, e, rfl⟩
    simpa [← mul_smul, mul_assoc] using n _ (mul_mem a (N.isNormal'.conj_mem d e b))⟩
  refine ⟨⟨?_⟩, totallySeparatedSpace_iff_exists_isClopen.2 fun x y e => ?_, cs⟩
  · convert isCompact_iUnion fun q : orbitRel.Quotient B X => isCompact_range (f := fun b : B => b • q.out) (by fun_prop)
    exact (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⟦x⟧, (orbitRel B X).symm (Quotient.exact (Quotient.out_eq _))⟩).symm
  · obtain ⟨N, n⟩ := nb _ (s.2 x y e)
    exact ⟨_, ⟨⟨iv N _ fun b a z m k => m (by simpa using ob N x _ (inv_mem a) _ k)⟩, iv N _ (ob N x)⟩, ⟨1, one_mem _, one_smul _ _⟩, fun ⟨b, a, k⟩ => n b a k⟩
def treeOfAction (p : ℕ) {V E : Type} [MulAction B V] [MulAction B E] (o t : E →[B] V) (n : Nonempty V) (v : tbS B V) (e : tbS B E)
    (con : ∀ f : V → ZMod p, isLocallyInvariant B f → f ∘ t = f ∘ o → ∀ v w, f v = f w) (sur : ∀ h : E → ZMod p, isLocallyInvariant B h → ∃ f : V → ZMod p, isLocallyInvariant B f ∧ f ∘ t - f ∘ o = h) : FiniteOrbitTree p B :=
  letI := tbT B V
  letI := tbT B E
  haveI := (orbitTopology_compact_totallySeparated_continuousSMul v).2.1
  haveI := (orbitTopology_compact_totallySeparated_continuousSMul e).2.1
  { V := V, E := E, v2 := (orbitTopology_compact_totallySeparated_continuousSMul v).1, v3 := TotallySeparatedSpace.t2Space, v6 := (orbitTopology_compact_totallySeparated_continuousSMul v).2.2, e2 := (orbitTopology_compact_totallySeparated_continuousSMul e).1, e3 := TotallySeparatedSpace.t2Space, e6 := (orbitTopology_compact_totallySeparated_continuousSMul e).2.2
    o := o, t := t, co := ⟨continuous_equivariant_orbitTopology o, continuous_equivariant_orbitTopology t⟩, fin := ⟨n, v.1, e.1⟩, con := fun f a => con f ((isLocallyConstant_iff_isLocallyInvariant f).1 a)
    sur := fun h a => (sur h ((isLocallyConstant_iff_isLocallyInvariant h).1 a)).imp fun f b => ⟨(isLocallyConstant_iff_isLocallyInvariant f).2 b.1, b.2⟩ }
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {O : Subgroup B} (o : IsOpen (O : Set B)) {q : O →* F} (c : Continuous q) (s : Function.Surjective q)
include o c s
omit [TotallyDisconnectedSpace B] in
theorem eventually_smul_iff_eventually_nhds {n : F → X} (h : ∀ (u : O) f, u.1 • n f = n (q u * f)) (P : X → Prop) (f : F) : (∀ᶠ b in 𝓝 (1 : B), P (b • n f)) ↔ ∀ᶠ g in 𝓝 f, P (n g) := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have e1 : map Subtype.val (𝓝 (1 : O)) = 𝓝 (1 : B) := o.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : O)
  have e2 := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).map_nhds_eq 1
  rw [map_one] at e2
  rw [← e1, ← map_mul_right_nhds_one f, ← e2]
  simp only [eventually_map, h]
omit [TotallyDisconnectedSpace B] in
theorem isLocallyConstant_iff_eventually_smul {n : F → X} (h : ∀ (u : O) f, u.1 • n f = n (q u * f)) {Z : Type} (φ : X → Z) : IsLocallyConstant (fun f => φ (n f)) ↔ ∀ f, ∀ᶠ b in 𝓝 (1 : B), φ (b • n f) = φ (n f) :=
  (IsLocallyConstant.iff_eventually_eq _).trans (forall_congr' fun f => (eventually_smul_iff_eventually_nhds o c s h (φ · = φ (n f)) f).symm)
omit o c [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] in
theorem finite_orbitRel_quotient_of_cover {I : Type} [Finite I] (n : I → F → X) (h : ∀ i (u : O) f, u.1 • n i f = n i (q u * f)) (k : ∀ x, ∃ i f, x = n i f) : Finite (orbitRel.Quotient B X) :=
  .of_surjective (fun i => (⟦n i 1⟧ : orbitRel.Quotient B X)) fun z => z.inductionOn fun x => by
    obtain ⟨i, f, rfl⟩ := k x
    obtain ⟨u, rfl⟩ := s f
    exact ⟨i, Eq.symm (Quotient.sound ⟨u.1, (h i u 1).trans (by rw [mul_one])⟩)⟩
end
end ProPGrothendieck.SO.M
