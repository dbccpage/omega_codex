import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Cohomology
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Embedding
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Scalars
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.TorsionBases
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Transfers

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open Module ProPGrothendieck ProPGrothendieck.FreeCase ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N

section
variable {p : ℕ} [hp : Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
  [CharZero k] [IsAlgClosed F] {C : IntermediateField k F} {w : ℕ}
  {b : (Fin w → ℚ_[p]) →+ FW.To k C}

set_option maxHeartbeats 1600000 in
theorem Kummer.exists_equiv (h : Kummer) (cv : Cv C ∅) (m : Nonempty (k →+* PadicAlgCl p))
    (ker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) (range : ∀ x (n : ℕ), p ^ n • x = 0 → x ∈ b.range) :
    ∃ E : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 1 → PadicH1OfSubfield p C),
      (∀ (ψ : FW.To k C →+ FW.To k C) (N : End ℚ_[p] (Fin w → ℚ_[p])), FW.Co ψ →
        (∀ v, b (N v) = ψ (b v)) → ∀ 𝒮 : AddSubgroup (End ℚ_[p] (Fin 1 → PadicH1OfSubfield p C)),
        (∀ N ∈ CorrespondenceEndomorphisms p fun _ : Fin 1 => C, N ∈ 𝒮) →
        (∀ (c d : ℕ), ∀ N ∈ 𝒮, ((c : ℚ_[p]) / d) • N ∈ 𝒮) → E.conj N ∈ 𝒮) ∧
      ∀ (a : ConstantPreservingAutomorphisms k F) (s : RingAut C) (M : End ℚ_[p] (Fin w → ℚ_[p])), (∀ z : C, a.1.1 z = s z) →
        (∀ v, FW.Ph s.symm.toRingHom (b v) (b (M v))) → ∀ v i, CarriesFunctionTo a.1.1 (E v i).1
          (E ((((cyclotomicCharacter k p a.1.2 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])⁻¹ • M v) i).1 := by
  classical
  obtain ⟨push, κ, χ, hχ, hκ⟩ := h p k F m
  obtain ⟨β, hβ⟩ : ∃ β : ∀ C : IntermediateField k F, PadicH1OfSubfield p C →+ FW.To k C,
      ∀ C, Cv C ∅ → ∀ v, (β C v).1 = κ C v := by
    have torsion (C : IntermediateField k F) (c : Cv C ∅) (v) :
        κ C v ∈ AddCommGroup.torsion (FW.Pic k C) := by
      obtain ⟨_, e, he⟩ := (hκ C c).1
      obtain ⟨v, rfl⟩ := e.surjective v
      obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero ((κ C).comp e.toLinearMap.toAddMonoidHom) he v
      exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos hp.out.pos n, hn⟩
    exact ⟨fun C => if c : Cv C ∅ then (κ C).codRestrict _ (torsion C c) else 0,
      fun C c v => congrArg (fun f : PadicH1OfSubfield p C →+ FW.To k C => (f v).1) (dif_pos c)⟩
  obtain ⟨e, he⟩ : ∃ e : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] PadicH1OfSubfield p C, ∀ v, β C (e v) = b v := by
    obtain ⟨_, e, he⟩ := (hκ C cv).1
    obtain ⟨e', he'⟩ := exists_equiv_of_torsion b ((β C).comp e.toLinearMap.toAddMonoidHom) ker
      (fun v => by rw [← he, ← hβ C cv]; exact Subtype.ext_iff) range fun x n hx => by
        obtain ⟨v, hv⟩ := (hκ C cv).2.1 x.1 n (congrArg Subtype.val hx)
        obtain ⟨v, rfl⟩ := e.surjective v
        exact ⟨v, Subtype.ext ((hβ C cv _).trans hv)⟩
    exact ⟨e'.trans e, he'⟩
  have cancel (R : (Fin w → ℚ_[p]) →ₗ[ℚ_[p]] PadicH1OfSubfield p C) (M : End ℚ_[p] (Fin w → ℚ_[p]))
      (H : ∀ v, β C (R v) = b (M v)) (v) : R v = e (M v) :=
    e.symm_apply_eq.1 <| LinearMap.congr_fun (linearMap_eq_of_torsion b ker
      (M := e.symm.toLinearMap ∘ₗ R) (M' := M) fun v => (he _).symm.trans
        ((congrArg (β C) (e.apply_symm_apply _)).trans (H v))) v
  obtain ⟨E, hE⟩ : ∃ E : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 1 → PadicH1OfSubfield p C), ∀ v i, E v i = e v :=
    ⟨e.trans (LinearEquiv.funUnique (Fin 1) ℚ_[p] (PadicH1OfSubfield p C)).symm, fun _ _ => rfl⟩
  refine ⟨E, fun ψ N hψ hN 𝒮 mem div => ?_, fun a s M ha hM v i => ?_⟩
  · obtain ⟨T, hT, hψT⟩ := exists_combination_of_transfers (C := fun _ : Fin 1 => C) (b := β)
      (fun _ => cv) m push (fun C X a e U c c' s t =>
        (((hκ C c).2.2 ⟨(a.toRingEquiv, 1), a.commutes⟩).2 X e U c' rfl s t).imp fun d =>
          .imp_right fun q v v' o => by rw [hβ _ c, hβ _ c', q v v' o]) mem div (i := 0) (j := 0) hψ
    suffices E.conj N = T by rwa [this]
    refine LinearMap.ext (E.surjective.forall.2 fun v => funext (Fin.forall_fin_one.2 ?_))
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply, hE]
    exact (cancel (.proj 0 ∘ₗ T ∘ₗ E.toLinearMap) N
      (fun v => (hψT (E v)).2.trans (by rw [hE, he, hN])) v).symm
  · obtain ⟨R, hR⟩ := exists_linearMap_moving_classes (p := p) cv cv a fun z hz => ha ⟨z, hz⟩ ▸ Subtype.prop _
    obtain ⟨U, hU, hUR⟩ := ((hκ C cv).2.2 a).1 s ha
    have key : (χ a.1.2 : ℚ_[p]) • R (e v) = e (M v) :=
      cancel ((χ a.1.2 : ℚ_[p]) • (R ∘ₗ e.toLinearMap)) M (fun v => Subtype.ext <|
        (hβ C cv _).trans <| (hUR _ _ (hR (e v))).trans <| by
          rw [← hβ C cv, he]; exact ((up_p hU _ _).1 (hM v)).symm) v
    have : (((cyclotomicCharacter k p a.1.2 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = χ a.1.2 := by rw [hχ]; rfl
    rw [hE, hE, this, e.map_smul, ← key, inv_smul_smul₀ (χ a.1.2).ne_zero]
    exact hR _

set_option maxHeartbeats 1600000 in
theorem Kummer.exists_ringHom (h : Kummer) (cv : Cv C ∅) (m : Nonempty (k →+* PadicAlgCl p))
    (ker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) (range : ∀ x (n : ℕ), p ^ n • x = 0 → x ∈ b.range) :
    ∃ L : End ℚ_[p] (Fin w → ℚ_[p]) →+* End ℂ_[p] (CurveHomProduct p fun _ : Fin 1 => C),
      (∀ M, LinearMap.trace _ _ (L M) = algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace _ _ M)) ∧
      (∀ (ψ : FW.To k C →+ FW.To k C) (N : End ℚ_[p] (Fin w → ℚ_[p])), FW.Co ψ →
        (∀ v, b (N v) = ψ (b v)) →
        L N ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p fun _ : Fin 1 => C)) ∧
      ∀ (a : ConstantPreservingAutomorphisms k F) (s : RingAut C) (M : End ℚ_[p] (Fin w → ℚ_[p])), (∀ z : C, a.1.1 z = s z) →
        (∀ v, FW.Ph s.symm.toRingHom (b v) (b (M v))) → ∀ i l, CarriesFunctionTo a.1.1 (l i).1
          (L ((((cyclotomicCharacter k p a.1.2 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])⁻¹ • M) l i).1 := by
  obtain ⟨E, correspondence, galois⟩ := h.exists_equiv cv m ker range
  obtain ⟨L, smul, trace, transfer, move⟩ :=
    exists_baseChange (p := p) (C := fun _ : Fin 1 => C) (fun _ => cv) m
  refine ⟨L.comp E.conjRingEquiv.toRingHom,
    fun M => (trace _).trans (congrArg _ (LinearMap.trace_conj' M E)),
    fun ψ N hψ hN => ?_, fun a s M ha hM i => move _ i _ fun v => ?_⟩
  · let S := Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p fun _ : Fin 1 => C)
    refine correspondence ψ N hψ hN (S.toAddSubgroup.comap L.toAddMonoidHom)
      (fun N hN => Submodule.subset_span (transfer N hN)) fun c d N hN => ?_
    change L _ ∈ S
    rw [smul, map_div₀, map_natCast, map_natCast]
    exact S.smul_mem ⟨_, div_mem (natCast_mem _ c) (natCast_mem _ d)⟩ hN
  · have := galois a s M ha hM (E.symm v) i
    rwa [E.apply_symm_apply] at this

end

set_option maxHeartbeats 800000 in
theorem cohomologyTrace (h : Kummer) : CohomologyTrace := by
  intro ℓ _ K k Γ _ _ _ _ _ _ _ _ π f hπ _ hf
  have := IsAlgClosure.isAlgClosed K (K := k)
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have := Algebra.IsAlgebraic.trans ℚ K k
  obtain ⟨F, _, _, _, C, J, w, b, ψ, N, fg, trdeg, algebraic, hJ, ker, range, hψ, hN, act⟩ :=
    hf.exists_subfield
  have cv : Cv C ∅ := ⟨fg, trdeg, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _,
    algebraic, Set.finite_empty⟩
  obtain ⟨L, trace, correspondence, galois⟩ :=
    h.exists_ringHom cv ⟨(IsAlgClosed.lift : k →ₐ[ℚ] PadicAlgCl ℓ).toRingHom⟩ ker range
  choose s M hs fix hM commute hf using act
  choose a ha using fun γ => exists_ringAut_extending₂ cv (s γ)
  have constants (γ c) : a γ (algebraMap k F c) = algebraMap k F (π γ c) :=
    (ha γ (algebraMap k C c)).trans (congrArg Subtype.val (hs γ c))
  refine ⟨F, _, _, ‹_›, 1, fun _ => C, fun γ =>
    L ((((cyclotomicCharacter k ℓ (π γ).toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ])⁻¹ • M γ), L N,
    ⟨1, fun γ _ => a γ, fun i => ⟨cv, fun z hz => ?_⟩, fun γ i => ⟨constants γ, fun z => ?_,
      galois ⟨(a γ, (π γ).toRingEquiv), constants γ⟩ (s γ) (M γ) (ha γ) (hM γ) i⟩⟩,
    correspondence ψ N hψ hN, fun γ => ⟨((commute γ).smul_right _).map L, ?_⟩⟩
  · obtain ⟨z, rfl⟩ : ∃ z' : C, z' = z := ⟨⟨z, hz⟩, rfl⟩
    simpa [ha] using smooth_of_fixes_generators hπ hJ hs fix z
  · refine ⟨fun hz => ?_, fun hz => ha γ ⟨z, hz⟩ ▸ Subtype.prop _⟩
    exact (a γ).injective ((ha γ ((s γ).symm ⟨_, hz⟩)).trans
      (congrArg Subtype.val ((s γ).apply_symm_apply _))) ▸ Subtype.prop _
  · refine .trans (congrArg _ ?_) ((trace _).symm.trans (congrArg _ (L.map_mul _ _)))
    rw [mul_smul_comm, map_smul, hf, smul_eq_mul, div_eq_inv_mul]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
