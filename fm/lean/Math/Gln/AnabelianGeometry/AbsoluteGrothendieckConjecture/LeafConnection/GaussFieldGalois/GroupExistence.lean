import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.FaithfulBase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.GaloisCorrespondence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.Main

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.GaussFieldBase

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem smul_eq_self_of_mem_gaussSubfield {g : ℕ} (G : GaussField₂ p g) {Γ : Type} [Group Γ] [MulSemiringAction Γ G.CC] (σ : Γ)
    (hi : ∀ x : G.CC, ‖σ • x‖ = ‖x‖) (hC : ∀ z, σ • G.io z = G.io z) (hθ : ∀ k, σ • G.θ k = G.θ k) :
    ∀ x ∈ G.FF, σ • x = x := by
  let f := MulSemiringAction.toRingHom Γ G.CC σ
  have hc : Continuous f := (AddMonoidHomClass.isometry_of_norm f hi).continuous
  intro x hx
  change x ∈ (G.FF : Set G.CC) at hx
  rw [G.FF_eq] at hx
  refine closure_minimal (t := (RingHom.eqLocusField f (RingHom.id _) : Set G.CC))
    (Subfield.closure_le.2 ?_) (isClosed_eq hc continuous_id) hx
  rintro c (hc | ⟨k, rfl⟩)
  · obtain ⟨z, rfl⟩ := (G.memIffMemRangeEmbedding c).1 hc
    exact hC z
  · exact hθ k

theorem gl_gal (p : ℕ) [Fact p.Prime] : GaloisTheoryStatement p := by
  classical
  intro _ g G H0 hg hH
  obtain ⟨d, rfl⟩ : ∃ d, g = d + 1 := ⟨g - 1, by omega⟩
  obtain ⟨Γ, i1, i2, i3, i4, S, O, hio, hF, hta, hθ, hf⟩ := gl_base H0 hH d G
  have hcp := S.G_compact
  have hequiv : ∀ (σ : Γ) (x : ℂ_[p]), σ • G.io x = G.io (((O.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • x) :=
    fun σ x => by rw [← hio]; exact O.io_equiv σ x
  have hC : ∀ y : G.CC, y ∈ S.C ↔ ∃ x, G.io x = y := fun y => by rw [← hio]; exact O.memIffMemRangeEmbedding y
  have hker : ∀ σ : Γ, O.res σ = 1 ↔ ∀ x ∈ G.FF, σ • x = x := by
    intro σ
    constructor
    · intro h
      refine smul_eq_self_of_mem_gaussSubfield G σ (S.isom σ) (fun z => ?_) (hθ σ)
      rw [hequiv, h]
      exact congrArg G.io (one_smul (padicAbsGaloisGroup p) z)
    · intro h
      refine gl_faith _ fun x => gaussFieldBase_lemma6 G ?_
      rw [← hequiv]
      exact h _ (mem_FF_of_mem_closure_union_range G (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).2 ⟨x, rfl⟩))))
  have hDe : ∀ σ : Γ, σ ∈ S.De ↔ O.res σ = 1 := fun σ => by
    rw [hker, ← hF]; rfl
  have hfix : ∀ (H : Subgroup Γ) (x : G.CC), x ∈ S.fix H ↔ ∀ τ ∈ H, O.res τ = 1 → τ • x = x :=
    fun H x => ⟨fun h τ h1 h2 => h τ ⟨h1, (hDe τ).2 h2⟩, fun h τ h1 => h τ h1.1 ((hDe τ).1 h1.2)⟩
  refine ⟨{ Γ := Γ, isom := S.isom, orbit := S.orbit_cont, res := O.res, res_cont := O.res_cont
            res_mem := O.res_mem, res_open := gl_map_open O.res O.res_cont O.res_open
            galoisEmbeddingEquivariant := hequiv, θ_fix := hθ, val := gl_val G, units := gl_units, ker_fix := hker
            gal := ?_, fin := ?_, tn := ?_ }⟩
  · have h := S.galois
    simp_rw [hker]
    rw [hF] at h
    exact h
  · intro H hH
    obtain ⟨N, M, o, o', σ, h1, h2, h3, h4, h5, h6⟩ := gl_fin S hf H hH
    rw [hF] at h2 h6
    exact ⟨N, M, o, o', σ, fun k => (hDe _).1 (h1 k), h2,
      fun i τ a b => ⟨(hfix H _).1 (h3 i).1 τ a b, (hfix H _).1 (h3 i).2 τ a b⟩, h4,
      fun τ a => h5 τ ((hDe τ).2 a), fun x hx => h6 x ((hfix H x).2 hx)⟩
  · intro H hH
    obtain ⟨A, l, hl⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases.baseEquivariantFunctionals_thm S
    obtain ⟨A', l', hl'⟩ := traceFunctionalsExtendToFixed_thm S H hH _ S.ta A l (fun i => S.H'_le_F' (S.pointCoordMem i))
      fun j => ⟨(hl j).1, (hl j).2.1, (hl j).2.2.1, (hl j).2.2.2.1, (hl j).2.2.2.2.1,
        fun σ _ => (hl j).2.2.2.2.2 σ⟩
    let cs : Fin (d + 1) → Fin (S.d + 1) := Fin.cast (congrArg (· + 1) O.hd).symm
    let iv : G.CC → ℂ_[p] := Function.invFun G.io
    have hiv : ∀ z, iv (G.io z) = z := Function.leftInverse_invFun (gaussFieldBase_lemma6 G)
    have key : ∀ (j : Fin (S.d + 1)) (t : G.CC), ‖t‖ = 1 → (∀ σ : Γ, σ • t = t) → ∀ x,
        (∀ τ ∈ H, O.res τ = 1 → τ • x = x) → ‖iv (l' j (x * t))‖ ≤ A' * ‖x‖ ∧
        (∀ c : ℂ_[p], iv (l' j (G.io c * x * t)) = c * iv (l' j (x * t))) ∧
        (∀ y, (∀ τ ∈ H, O.res τ = 1 → τ • y = y) →
          iv (l' j ((x + y) * t)) = iv (l' j (x * t)) + iv (l' j (y * t))) ∧
        ∀ σ ∈ H, iv (l' j (σ • x * t)) = ((O.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • iv (l' j (x * t)) := by
      intro j t ht htf x hx
      have hm : ∀ y, (∀ τ ∈ H, O.res τ = 1 → τ • y = y) → y * t ∈ S.fix H :=
        fun y hy => mul_mem ((hfix H y).2 hy) fun σ _ => htf σ
      obtain ⟨q1, q2, q3, q4, -, q6⟩ := hl' j
      obtain ⟨z, hz⟩ := (hC _).1 (q1 _ (hm x hx))
      refine ⟨?_, fun c => ?_, fun y hy => ?_, fun σ hσ => ?_⟩
      · have h := q4 _ (hm x hx)
        rw [norm_mul, ht, mul_one, ← hz, G.io_norm] at h
        rwa [← hz, hiv]
      · rw [mul_assoc, q3 _ ((hC _).2 ⟨c, rfl⟩) _ (hm x hx), ← hz, ← map_mul, hiv, hiv]
      · obtain ⟨z', hz'⟩ := (hC _).1 (q1 _ (hm y hy))
        rw [add_mul, q2 _ (hm x hx) _ (hm y hy), ← hz, ← hz', ← map_add, hiv, hiv, hiv]
      · have e : σ • x * t = σ • (x * t) := by rw [smul_mul', htf]
        rw [e, q6 σ hσ _ (hm x hx), ← hz, hequiv, hiv, hiv]
    refine ⟨A', fun k x => match k with
      | none => iv (l' 0 (x * 1))
      | some k => iv (l' (cs k) (x * (G.θ 0)⁻¹)), fun k k' => ?_, ?_, fun k => ?_⟩
    · show iv (l' (cs k) (G.θ k' * (G.θ 0)⁻¹)) = _
      rw [← div_eq_mul_inv, ← hta, (hl' _).2.2.2.2.1]
      by_cases h : k = k'
      · subst h
        rw [if_pos rfl, if_pos rfl, ← map_one G.io, hiv]
      · rw [if_neg h, if_neg fun e => h (Fin.cast_injective _ e).symm, ← map_zero G.io, hiv]
    · show iv (l' 0 (1 * 1)) = 1
      have h := (hl' 0).2.2.2.2.1 0
      rw [S.auxiliary_zero_case, if_pos rfl] at h
      rw [mul_one, h, ← map_one G.io, hiv]
    · cases k with
      | none => exact key 0 1 norm_one fun σ => smul_one σ
      | some k =>
        exact key (cs k) _ (by rw [norm_inv, norm_gaussVariable₂, inv_one]) fun σ => by rw [smul_inv'', hθ]

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
