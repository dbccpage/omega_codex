import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Sel
namespace ArtinGaloisProofs.CoboundaryLimit
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem mk_eq_iff (m : ℕ) (a b : OE E) :
    Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m}) a = Ideal.Quotient.mk _ b ↔ (p : OE E) ^ m ∣ a - b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem integralAdjoint_map_quotient (δ : Qb) (r₀ : Rep p (OE E)) (m : ℕ) (g : G) (x : Matrix (Fin p) (Fin p) (OE E)) :
    (aO E δ r₀ g x).map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) =
      am E δ r₀ m g (x.map (Ideal.Quotient.mk _)) := by
  ext i j
  simp only [aO, am, adA, AddMonoidHom.mk'_apply, ArtinGalois.Newton.adM, push, Matrix.map_apply, map_sum]
  split_ifs <;> simp [map_mul, smul_eq_mul, ← map_inv]

theorem mem_iff (δ : Qb) (F : Fld) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E)) (m : ℕ)
    (x : Matrix (Fin p) (Fin p) (OE E)) :
    (∀ g ∈ Gal F, ArtinGalois.Sel.red E m z g =
        am E δ r₀ m g (x.map (Ideal.Quotient.mk _)) - x.map (Ideal.Quotient.mk _)) ↔
      ∀ g ∈ Gal F, ∀ i j, (p : OE E) ^ m ∣ (z g - (aO E δ r₀ g x - x)) i j := by
  refine forall₂_congr fun g _ => ?_
  rw [← integralAdjoint_map_quotient, ← Matrix.ext_iff]
  simp only [ArtinGalois.Sel.red, Matrix.sub_apply, Matrix.map_apply, ← map_sub, mk_eq_iff]

theorem locConst (m : ℕ) : IsLocallyConstant
    (fun x : Matrix (Fin p) (Fin p) (OE E) => x.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m}))) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have hp : ((p : OE E) : Ql p) ≠ 0 := by simpa using (l_ne : (p : Ql p) ≠ 0)
  refine ⟨⋂ i, ⋂ j, (fun y : Matrix (Fin p) (Fin p) (OE E) => y i j) ⁻¹'
      Metric.ball (x i j) (‖((p : OE E) : Ql p)‖ ^ m),
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      Metric.isOpen_ball.preimage (continuous_id.matrix_elem i j), ?_, ?_⟩
  · simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_self]
    intro i j
    exact pow_pos (norm_pos_iff.2 hp) m
  · intro y hy
    ext i j
    simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_ball] at hy
    simp only [Matrix.map_apply]
    rw [mk_eq_iff]
    apply dvd_of_norm
    · simpa using pow_ne_zero m hp
    · have := hy i j
      rw [Subtype.dist_eq, dist_eq_norm] at this
      simpa [norm_pow] using this.le

theorem zero_of_dvd {w : OE E} (h : ∀ m : ℕ, (p : OE E) ^ m ∣ w) : w = 0 := by
  have h1 : ∀ m : ℕ, ‖(w : Ql p)‖ ≤ ‖((p : OE E) : Ql p)‖ ^ m := fun m => by
    simpa [norm_pow] using norm_of_dvd (h m)
  have h2 : ‖(w : Ql p)‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_natCast_coefficientRing_lt_one) h1
  exact Subtype.ext (by simpa using norm_le_zero_iff.1 h2)

theorem main : CobLim := by
  intro p _ δ F E r₀ z fd h
  have : CompactSpace (OE E) := isCompact_iff_compactSpace.1 (isCompact_coefficientRing fd)
  have : CompactSpace (Matrix (Fin p) (Fin p) (OE E)) :=
    inferInstanceAs (CompactSpace (Fin p → Fin p → OE E))
  let T : ℕ → Set (Matrix (Fin p) (Fin p) (OE E)) := fun m =>
    {x | ∀ g ∈ Gal F, ∀ i j, (p : OE E) ^ m ∣ (z g - (aO E δ r₀ g x - x)) i j}
  have hcl : ∀ m, IsClosed (T m) := fun m => by
    have e : T m = (fun x : Matrix (Fin p) (Fin p) (OE E) =>
        x.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m}))) ⁻¹'
        {y | ∀ g ∈ Gal F, ArtinGalois.Sel.red E m z g = am E δ r₀ m g y - y} := by
      ext x
      exact (mem_iff δ F r₀ z m x).symm
    rw [e, ← isOpen_compl_iff, ← Set.preimage_compl]
    exact locConst m _
  have hne : ∀ m, (T m).Nonempty := fun m => by
    obtain ⟨y, hy⟩ := h m
    obtain ⟨x, rfl⟩ : ∃ x : Matrix (Fin p) (Fin p) (OE E), x.map (Ideal.Quotient.mk _) = y :=
      ⟨fun i j => (Ideal.Quotient.mk_surjective (y i j)).choose, by
        ext i j; exact (Ideal.Quotient.mk_surjective (y i j)).choose_spec⟩
    exact ⟨x, (mem_iff δ F r₀ z m x).1 hy⟩
  have hmono : ∀ m, T (m + 1) ⊆ T m := fun m x hx g hg i j =>
    (pow_dvd_pow _ m.le_succ).trans (hx g hg i j)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hmono hne
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hx
  refine ⟨x, fun g hg => ?_⟩
  rw [← sub_eq_zero]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.zero_apply]
  exact zero_of_dvd fun m => hx m g hg i j

end ArtinGaloisProofs.CoboundaryLimit

theorem ArtinGalois.Sel.cobLim_holds : ArtinGalois.Sel.CobLim := ArtinGaloisProofs.CoboundaryLimit.main
