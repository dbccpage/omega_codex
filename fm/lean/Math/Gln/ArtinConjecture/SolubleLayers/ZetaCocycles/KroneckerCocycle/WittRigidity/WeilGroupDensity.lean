import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.Congruences
noncomputable section
open IsLocalRing
open scoped Pointwise
namespace ArtinSoluble.Z.K.WittRigidity
open C.Rec

theorem lift_residue {G B κ : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    [CommRing B] [IsLocalRing B] [MulSemiringAction G B] [Field κ] (o : ∀ b : B, IsOpen (MulAction.stabilizer G b : Set G))
    (α β : B →+* κ) (hα : Function.Surjective α) (hβ : Function.Surjective β) (h : ∀ b, (∀ g : G, g • b = b) → α b = β b) :
    ∃ g : G, ∀ b, α (g • b) = β b := by
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have := continuousSMul_iff_stabilizer_isOpen.2 o
  let A := FixedPoints.subring B G
  have : Algebra.IsInvariant A B G := ⟨fun b h => ⟨⟨b, h⟩, rfl⟩⟩
  have : SMulCommClass G A B := ⟨fun g a b => (smul_mul' g a.1 b).trans (congrArg (· * _) (a.2 g))⟩
  have eq {α : B →+* κ} (h : Function.Surjective α) : ∃ e : B ⧸ maximalIdeal B ≃+* κ, ∀ b, α b = e (Ideal.Quotient.mk _ b) :=
    ⟨(Ideal.quotEquivOfEq (ker_eq_maximalIdeal α h).symm).trans (RingHom.quotientKerEquivOfSurjective h), fun _ => rfl⟩
  obtain ⟨e, he⟩ := eq hα
  obtain ⟨f, hf⟩ := eq hβ
  simp only [he, hf] at h ⊢
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) ((maximalIdeal B).under A) (maximalIdeal B)
    (.ofRingEquiv (f := f.trans e.symm) (by rintro ⟨a⟩; exact e.symm_apply_eq.2 (h a.1 a.2).symm))
  exact ⟨g, fun b => e.eq_symm_apply.1 (DFunLike.congr_fun hg (Ideal.Quotient.mk _ b))⟩

variable {p : ℕ} [hp : Fact p.Prime]

theorem lift_frob {K E : Type} [Field K] [NormedField E] [IsUltrametricDist E] [IsAlgClosed E] [Algebra K E] [IsGalois K E]
    (iso : ∀ (g : E ≃ₐ[K] E) x, ‖g x‖ = ‖x‖) (lt : ‖(p : E)‖ < 1) (s : E ≃+* E) (hs : ∀ x, ‖s x‖ = ‖x‖) {a b : ℕ}
    (h : ∀ x : K, ‖algebraMap K E x‖ ≤ 1 → ‖s (algebraMap K E x) ^ p ^ b - algebraMap K E x ^ p ^ a‖ < 1) :
    ∃ g : E ≃ₐ[K] E, ∀ x, ‖x‖ ≤ 1 → ‖s (g x) ^ p ^ b - x ^ p ^ a‖ < 1 := by
  let res (s : E ≃+* E) (hs : ∀ x, ‖s x‖ = ‖x‖) : LF.O E ≃+* LF.O E := s.restrict _ _ fun x => by rw [LF.mem_O, LF.mem_O, hs]
  let : MulSemiringAction (E ≃ₐ[K] E) (LF.O E) := .compHom (M := RingAut (LF.O E)) _ ⟨⟨fun g => res g.toRingEquiv (iso g), rfl⟩, fun _ _ => rfl⟩
  have : CharP (ResidueField (LF.O E)) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (residue (LF.O E)), LF.residue_eq_zero]; exact lt)
  let φ (a : ℕ) := (iterateFrobenius _ p a).comp (residue (LF.O E))
  have e (a x) : φ a x = residue _ (x ^ p ^ a) := (map_pow _ _ _).symm
  have sur (a) : Function.Surjective (φ a) := residue_surjective.forall.2 fun x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x.1 (pow_pos hp.out.pos a)
    exact ⟨⟨y, (pow_le_one_iff_of_nonneg (norm_nonneg y) (NeZero.ne (p ^ a))).1 (by rw [← norm_pow, hy]; exact x.2)⟩,
      (e _ _).trans (congrArg _ (Subtype.ext hy))⟩
  have key (x y) : (φ b).comp (res s hs).toRingHom x = φ a y ↔ ‖s x.1 ^ p ^ b - y.1 ^ p ^ a‖ < 1 := by
    rw [RingHom.comp_apply, e, e, LF.residue_eq]; rfl
  obtain ⟨g, hg⟩ := lift_residue (G := E ≃ₐ[K] E) (B := LF.O E)
    (fun x => Subgroup.isOpen_mono (H₁ := MulAction.stabilizer _ x.1) (fun _ h => Subtype.ext h) (stabilizer_isOpen_of_isIntegral x.1))
    ((φ b).comp (res s hs).toRingHom) (φ a) ((sur b).comp (res s hs).surjective) (sur a) (by
      rintro ⟨x, l⟩ f
      obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).2 fun g => congrArg Subtype.val (f g)
      exact (key _ _).2 (h y l))
  exact ⟨g, fun x l => (key _ _).1 (hg ⟨x, l⟩)⟩

theorem exists_weil (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (A : Set (PadicAlgCl p)) [Finite A] :
    ∃ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (S : ℂ_[p] ≃+* ℂ_[p]) (a b : ℕ), (∀ x ∈ A, g x = s x) ∧
      (∀ x, S (algebraMap _ _ x) = algebraMap _ _ (g x)) ∧ (∀ x, ‖S x‖ = ‖x‖) ∧ ∀ x, ‖x‖ ≤ 1 → ‖S x ^ p ^ b - x ^ p ^ a‖ < 1 := by
  have iso (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x) : ‖g x‖ = ‖x‖ := (spectralNorm_eq_of_equiv g x).symm
  obtain ⟨g, a, b, h1, h2⟩ : ∃ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (a b : ℕ), (∀ x ∈ A, g x = s x) ∧
      ∀ x, ‖x‖ ≤ 1 → ‖g x ^ p ^ b - x ^ p ^ a‖ < 1 := by
    let K := IntermediateField.adjoin ℚ_[p] A
    have : FiniteDimensional ℚ_[p] K := IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
    obtain ⟨a, b, h⟩ : ∃ a b : ℕ, ∀ x : K, ‖x.1‖ ≤ 1 → ‖algebraMap _ ℂ_[p] (s x) ^ p ^ b - algebraMap _ ℂ_[p] x.1 ^ p ^ a‖ < 1 := by
      let : NormedAlgebra ℚ_[p] K := ⟨fun c x => norm_smul_le c x.1⟩
      obtain ⟨U⟩ := LF.nonempty_unif p K
      let i := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
      exact ⟨_, _, U.residue (i.comp (s.toAlgHom.comp K.val)) (i.comp K.val)⟩
    obtain ⟨g, hg⟩ := lift_frob (K := K) (fun g => iso (g.restrictScalars ℚ_[p])) (LF.norm_p_lt p _) s.toRingEquiv (iso s) (a := a) (b := b)
      fun x l => by have := h x l; rwa [← map_pow, ← map_pow _ x.1, ← map_pow, ← map_sub, norm_algebraMap', map_pow] at this
    exact ⟨s * g.restrictScalars ℚ_[p], a, b, fun x hx => congrArg s (g.commutes ⟨x, IntermediateField.subset_adjoin _ _ hx⟩), hg⟩
  have ct (g) := (AddMonoidHomClass.isometry_of_norm _ (iso g)).continuous
  obtain ⟨S, c, e⟩ : ∃ S : ℂ_[p] ≃+* ℂ_[p], Continuous S ∧ ∀ x, S (algebraMap _ _ x) = algebraMap _ _ (g x) :=
    ⟨UniformSpace.Completion.mapRingEquiv g.toRingEquiv (ct g) (ct g.symm), UniformSpace.Completion.continuous_map,
      UniformSpace.Completion.map_coe (AddMonoidHomClass.isometry_of_norm _ (iso g)).uniformContinuous⟩
  have d : DenseRange (algebraMap (PadicAlgCl p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  have hs (x) : ‖S x‖ = ‖x‖ := d.induction_on x (isClosed_eq c.norm continuous_norm) fun y => by rw [e, norm_algebraMap', norm_algebraMap', iso]
  refine ⟨g, S, a, b, h1, e, hs, fun x l => ?_⟩
  obtain ⟨y, hy⟩ := d.exists_dist_lt x one_pos
  rw [dist_eq_norm] at hy
  have l' := LF.norm_le_of_near l hy
  have := h2 y ((norm_algebraMap' ℂ_[p] y).ge.trans l')
  rw [← norm_algebraMap' ℂ_[p], map_sub, map_pow, map_pow, ← e] at this
  simpa only [sub_add_sub_cancel] using padicComplex_norm_add_lt (padicComplex_norm_add_lt ((LF.norm_pow_sub_le ((hs _).trans_le l) ((hs _).trans_le l') (p ^ b)).trans_lt
    (by rwa [← map_sub, hs])) this) ((LF.norm_pow_sub_le l' l (p ^ a)).trans_lt (by rwa [norm_sub_rev]))

end ArtinSoluble.Z.K.WittRigidity
