import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Fields

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) {d : ℕ} (ι : Fin (d + 1) ↪ Fin g)
  (hg : d + 1 ≤ g) (K : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) K]
  (hU : IsOpen (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K : Set (padicInertiaSubgroup p)))
  (res : isometricAutFixing (gaussFixedSubfield G K hU) →* (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K) hU).U)
  (hR : GaussFieldAbelConverse.IsRes (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K) hU) res)

include hR in
theorem isometricAut_mem_constants (σ : isometricAutFixing (gaussFixedSubfield G K hU)) : ∀ x ∈ G.C', σ.1 x ∈ G.C' := by
  intro x hx
  obtain ⟨z, rfl⟩ := (G.memIffMemRangeEmbedding x).1 hx
  rw [show σ.1 (G.io z) = G.io (((res σ : padicInertiaSubgroup p)) • z) from hR σ z]
  exact (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩

theorem gaussField_C_le_FF : G.C' ≤ G.FF := fun _ h => mem_FF_of_mem_closure_union_range G (Subfield.subset_closure (Or.inl h))

theorem isometricAut_fixes_gaussBaseVariable (σ : isometricAutFixing (gaussFixedSubfield G K hU)) (i : Fin (d + (g - d))) :
    σ.1 (gaussBaseVariable G ι hg i) = gaussBaseVariable G ι hg i :=
  σ.2.2 _ (gaussBaseVariable_mem G ι hg _ (fun k => gaussVariable_mem_gaussArithmeticForm G _ hU k) i)

theorem FF_le_of_isClosed_of_theta_mem (T : Subfield G.CC) (hT : IsClosed (T : Set G.CC)) (hC : G.C' ≤ T)
    (hθ : ∀ k, G.θ k ∈ T) : G.FF ≤ T := by
  intro x hx
  change x ∈ (G.FF : Set G.CC) at hx
  rw [G.FF_eq] at hx
  refine closure_minimal (Subfield.closure_le.2 ?_) hT hx
  rintro _ (h | ⟨k, rfl⟩)
  · exact hC h
  · exact hθ k

include hR in
theorem isometricAutFixing_apply_mem_FF (σ : isometricAutFixing (gaussFixedSubfield G K hU)) : ∀ x ∈ G.FF, σ.1 x ∈ G.FF := by
  have hc : Continuous σ.1 := continuous_isometricAut _ σ
  refine FF_le_of_isClosed_of_theta_mem G (G.FF.comap σ.1.toRingHom) ((gaussField_isClosed_FF G).preimage hc)
    (fun x hx => gaussField_C_le_FF G (isometricAut_mem_constants G K hU res hR σ x hx)) fun k => ?_
  show σ.1 (G.θ k) ∈ G.FF
  rw [σ.2.2 _ (gaussVariable_mem_gaussArithmeticForm G _ hU k)]
  exact mem_FF_of_mem_closure_union_range G (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))

theorem fix_of_C (σ : isometricAutFixing (gaussFixedSubfield G K hU)) (hσ : ∀ x ∈ G.C', σ.1 x = x) :
    ∀ x ∈ G.FF, σ.1 x = x := by
  have hc : Continuous σ.1 := continuous_isometricAut _ σ
  let T : Subfield G.CC := RingHom.eqLocusField σ.1.toRingHom (RingHom.id G.CC)
  have hT : IsClosed (T : Set G.CC) := isClosed_eq hc continuous_id
  exact fun x hx => FF_le_of_isClosed_of_theta_mem G T hT (fun y hy => hσ y hy) (fun k => σ.2.2 _ (gaussVariable_mem_gaussArithmeticForm G _ hU k)) hx

include hR in
theorem restriction_smul_eq_of_fixes (σ : isometricAutFixing (gaussFixedSubfield G K hU)) (hσ : ∀ x ∈ G.FF, σ.1 x = x) (z : ℂ_[p]) :
    ((res σ : padicInertiaSubgroup p)) • z = z := by
  apply gaussFieldBase_lemma6 G
  rw [← show σ.1 (G.io z) = G.io (((res σ : padicInertiaSubgroup p)) • z) from hR σ z]
  exact hσ _ (gaussField_C_le_FF G ((G.memIffMemRangeEmbedding _).2 ⟨z, rfl⟩))

include hR in
theorem isometricAut_rootOfUnity_eq_pow_cyclotomicChar (n : ℕ) (ζ : G.CC) (hζ : ζ ^ (p ^ n) = 1) (σ : isometricAutFixing (gaussFixedSubfield G K hU)) :
    σ.1 ζ = ζ ^ ((PadicInt.toZModPow n ((inertiaCyclotomicChar p ((res σ : padicInertiaSubgroup p)) : ℤ_[p]ˣ) : ℤ_[p])).val) := by
  have hpn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hal : IsAlgebraic G.C' ζ :=
    ⟨Polynomial.X ^ (p ^ n) - 1, Polynomial.X_pow_sub_C_ne_zero hpn 1, by simp [hζ]⟩
  obtain ⟨z, rfl⟩ := (G.memIffMemRangeEmbedding ζ).1 (gaussFieldBase_lemma1 G hal)
  have hz : z ^ (p ^ n) = 1 := gaussFieldBase_lemma6 G (by rw [map_pow, map_one, hζ])
  rw [show σ.1 (G.io z) = G.io (((res σ : padicInertiaSubgroup p)) • z) from hR σ z, inertiaCyclotomicChar_cyc n z hz, map_pow]

theorem galois_exists_isometricAut_fixing_extending_algEquiv (hHle : gaussFixedSubfield G K hU ≤ G.FF) (L : IntermediateField G.FF G.CC)
    (hL : FiniteDimensional G.FF L) (e : L ≃ₐ[G.FF] L) :
    ∃ σ : isometricAutFixing (gaussFixedSubfield G K hU), (∀ x ∈ G.FF, σ.1 x = x) ∧ ∀ y : L, σ.1 (y : G.CC) = (e y : G.CC) := by
  have hD : closure {s : G.CC | isAlgebraicOverSubfield G.FF s} = Set.univ := G.dense
  obtain ⟨σ, hn, hK, he⟩ := exists_isometric_extension_of_algEquiv (p := p) G.FF G.norm_p (gaussField_isClosed_FF G) hD L e
  exact ⟨⟨σ, hn, fun a ha => hK a (hHle ha)⟩, hK, he⟩

end

end AbsoluteGrothendieck.W71.GaussFieldBase
