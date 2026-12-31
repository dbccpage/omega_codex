import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Finiteness

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p}

theorem continuous_hom_map_mem_procyclic (φ : X.F →* X.F) (hφ : Continuous φ) (y d : X.F) (hd : d ∈ Cyc y) : φ d ∈ Cyc (φ y) := by
  have hd' : d ∈ closure ((Subgroup.zpowers y : Subgroup X.F) : Set X.F) := hd
  show φ d ∈ closure ((Subgroup.zpowers (φ y) : Subgroup X.F) : Set X.F)
  refine closure_mono ?_ (image_closure_subset_closure_image hφ ⟨d, hd', rfl⟩)
  rintro _ ⟨b, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, by simp⟩

theorem mem_procyclic_trans₃ (y z d : X.F) (hz : z ∈ Cyc y) (hd : d ∈ Cyc z) : d ∈ Cyc y :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hz)
    (Subgroup.isClosed_topologicalClosure _) hd

theorem padicHom_mem_procyclic_apply_one (e : Multiplicative ℤ_[p] →* X.F) (he : Continuous e) (a : ℤ_[p]) :
    e (Multiplicative.ofAdd a) ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
  let g : ℤ_[p] → X.F := fun b => e (Multiplicative.ofAdd b)
  have hg : Continuous g := he.comp continuous_ofAdd
  have ha : a ∈ closure (Set.range (Nat.cast : ℕ → ℤ_[p])) := (PadicInt.denseRange_natCast (p := p)).closure_eq ▸ trivial
  show g a ∈ closure ((Subgroup.zpowers (e (Multiplicative.ofAdd 1)) : Subgroup X.F) : Set X.F)
  refine closure_mono ?_ (image_closure_subset_closure_image hg ⟨a, ha, rfl⟩)
  rintro _ ⟨b, ⟨n, rfl⟩, rfl⟩
  refine ⟨n, ?_⟩
  show e (Multiplicative.ofAdd 1) ^ (n : ℤ) = e (Multiplicative.ofAdd (n : ℤ_[p]))
  rw [zpow_natCast, ← map_pow, ← ofAdd_nsmul, nsmul_one]

variable {A : Arith X} (T : Pre A) (f : ArithSemidirectProduct₂ A)

def placeToConjugate (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfConjugate (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have h := O.2.1 (omS f c)
    rw [show algebraMap (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹) (omS f c) =
      (algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f c)) : T.KK) from rfl, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at h
    exact h, O.2.2⟩

theorem placeToConjugate_placeOfConjugate (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) : placeToConjugate T f (placeOfConjugate T f O) = O := rfl
theorem placeOfConjugate_placeToConjugate (O : Place (Qb p) T.KK) : placeOfConjugate T f (placeToConjugate T f O) = O := rfl

theorem mem_conjBarePretower_geometric_iff (d : X.F) : d ∈ (conjBarePretower T.toPre0 f).D ↔ (omK A f).symm d ∈ T.D := by
  show SemidirectProduct.inl d ∈ omE T.toPre0 f ↔ SemidirectProduct.inl _ ∈ T.E
  rw [mem_conjSubgroup_iff₃, inv_conj_inl_eq_inl_kernelConj_symm]

theorem geometricAction_of_mem {T : Pre0 A} {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := dif_pos h

theorem geometricAction_of_notMem {T : Pre0 A} {d : X.F} (h : SemidirectProduct.inl d ∉ T.E) (z : T.KK) :
    T.a d z = z := dif_neg h

theorem conjBarePretower_geometricAction (d : X.F) (z : T.KK) : (conjBarePretower T.toPre0 f).a d z = T.a ((omK A f).symm d) z := by
  by_cases h : SemidirectProduct.inl d ∈ omE T.toPre0 f
  · have h' : SemidirectProduct.inl ((omK A f).symm d) ∈ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConj_symm, ← mem_conjSubgroup_iff₃]; exact h
    have e1 : ((conjSubgroupEquiv T.toPre0 f).symm ⟨_, h⟩ : T.E) = ⟨_, h'⟩ := by
      apply Subtype.ext
      rw [conjSubgroupEquiv_symm]
      exact inv_conj_inl_eq_inl_kernelConj_symm A f d
    exact (geometricAction_of_mem (T := conjBarePretower T.toPre0 f) h z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (geometricAction_of_mem h' z).symm)
  · have h' : SemidirectProduct.inl ((omK A f).symm d) ∉ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConj_symm, ← mem_conjSubgroup_iff₃]; exact h
    exact (geometricAction_of_notMem (T := conjBarePretower T.toPre0 f) h z).trans (geometricAction_of_notMem h' z).symm

theorem conjSubgroupAction_ramified_places_finite₂ : ∃ S : Finset (Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) (e : omE T.toPre0 f), (e : ArithSemidirectProduct₂ A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ conjSubgroupAction T.toPre0 f e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : omE T.toPre0 f,
      (d : ArithSemidirectProduct₂ A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ conjSubgroupAction T.toPre0 f d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToConjugate T f), fun O e he1 he2 he3 => ?_⟩
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct₂ A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he1]
  have k2 : (conjSubgroupEquiv T.toPre0 f).symm e ≠ 1 := fun h => he2 (by
    have := congrArg (conjSubgroupEquiv T.toPre0 f) h
    rwa [MulEquiv.apply_symm_apply, map_one] at this)
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfConjugate T f O) _ k1 k2 he3
  refine ⟨placeToConjugate T f O0, Finset.mem_image_of_mem _ hO0, conjSubgroupEquiv T.toPre0 f d, ?_, fun z => ?_⟩
  · rw [conjSubgroupEquiv_apply]; simp [hd1]
  · have e2 := conjSubgroupAction_iso T.toPre0 f d z
    refine (hd2 z).trans ?_
    exact iff_of_eq (congrArg (fun y => y ∈ O.1) e2.symm)

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
