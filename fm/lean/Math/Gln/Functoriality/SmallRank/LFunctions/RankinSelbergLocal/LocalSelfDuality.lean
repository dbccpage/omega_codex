import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.ShalikaGenericity
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.LocalZetaIntegrals₂
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

def ClosedBallSubgroup₃ (v : Pl F) (k : ℤ) : AddSubgroup (Fv F v) where
  carrier := {x | ‖x‖ ≤ qv v ^ k}
  zero_mem' := by simp [(zpow_pos (residueCard_pos₃ v) k).le]
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  neg_mem' {a} ha := by simpa using ha

theorem mem_closedBallSubgroup {k : ℤ} {x : Fv F v} : x ∈ ClosedBallSubgroup₃ v k ↔ ‖x‖ ≤ qv v ^ k := Iff.rfl

theorem coe_Bl_eq_closedBall (k : ℤ) : (ClosedBallSubgroup₃ v k : Set (Fv F v)) = Metric.closedBall 0 (qv v ^ k) := by
  ext x; simp [mem_closedBallSubgroup]

theorem isOpen_closedBallSubgroup (k : ℤ) : IsOpen (ClosedBallSubgroup₃ v k : Set (Fv F v)) := by
  rw [coe_Bl_eq_closedBall]; exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (residueCard_pos₃ v) k).ne'

theorem isCompact_closedBallSubgroup (k : ℤ) : IsCompact (ClosedBallSubgroup₃ v k : Set (Fv F v)) := by
  rw [coe_Bl_eq_closedBall]; exact isCompact_closedBall _ _

theorem small {ψ0 : AddChar (Fv F v) Circle} {c0 : ℤ} (hz : ∃ z, ‖z‖ ≤ qv v ^ (c0 + 1) ∧ ψ0 z ≠ 1)
    {y : Fv F v} {k : ℤ} (h : ∀ x, ‖x‖ ≤ qv v ^ k → ψ0 (y * x) = 1) : ‖y‖ ≤ qv v ^ (c0 - k) := by
  obtain ⟨z, hz1, hz2⟩ := hz
  by_contra hy
  push Not at hy
  have y0 : y ≠ 0 := by
    rintro rfl; simp at hy; linarith [zpow_pos (residueCard_pos₃ v) (c0 - k)]
  obtain ⟨j, hj⟩ := exists_norm_zpow y0
  have hjk : c0 - k < j := by
    rw [hj] at hy; exact (zpow_lt_zpow_iff_right₀ (one_lt_residueCard₇ v)).1 hy
  apply hz2
  have := h (z / y) (by
    rw [norm_div, hj, div_le_iff₀ (zpow_pos (residueCard_pos₃ v) j), ← zpow_add₀ (residueCard_ne_zero₄ v)]
    exact hz1.trans (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega)))
  rwa [mul_div_cancel₀ _ y0] at this

abbrev ClosedBallQuotient (v : Pl F) (k N : ℤ) := ↥(ClosedBallSubgroup₃ v k) ⧸ (ClosedBallSubgroup₃ v (-N)).addSubgroupOf (ClosedBallSubgroup₃ v k)

theorem finite_Gq (k N : ℤ) : Finite (ClosedBallQuotient v k N) := by
  have : CompactSpace ↥(ClosedBallSubgroup₃ v k) := isCompact_iff_compactSpace.mp (isCompact_closedBallSubgroup k)
  refine AddSubgroup.quotient_finite_of_isOpen _ ?_
  rw [AddSubgroup.coe_addSubgroupOf]
  exact (isOpen_closedBallSubgroup (-N)).preimage continuous_subtype_val

def chG (k N : ℤ) (χ : AddChar (Fv F v) Circle) (h : ∀ x, ‖x‖ ≤ qv v ^ (-N) → χ x = 1) : AddChar (ClosedBallQuotient v k N) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift _
    ((AddChar.toAddMonoidHomEquiv (Circle.coeHom.compAddChar χ)).comp (ClosedBallSubgroup₃ v k).subtype) (by
      intro x hx
      rw [AddSubgroup.mem_addSubgroupOf, mem_closedBallSubgroup] at hx
      simp [h _ hx]))

theorem quotientBallCharacter_mk {k N : ℤ} {χ : AddChar (Fv F v) Circle} {h} (x : ↥(ClosedBallSubgroup₃ v k)) :
    chG k N χ h (QuotientAddGroup.mk x) = (χ x : ℂ) := by
  simp [chG]; rfl

theorem norm_u (e : ℤ) : ‖((unif v ^ (-e) : (Fv F v)ˣ) : Fv F v)‖ = qv v ^ e := by
  rw [norm_unif_zpow, neg_neg]

theorem step {ψ0 ψ : AddChar (Fv F v) Circle} {c0 : ℤ} (h0 : ∀ x, ‖x‖ ≤ qv v ^ c0 → ψ0 x = 1)
    (hz : ∃ z, ‖z‖ ≤ qv v ^ (c0 + 1) ∧ ψ0 z ≠ 1) (k N : ℤ)
    (hψ : ∀ x, ‖x‖ ≤ qv v ^ (-N) → ψ x = 1) : ∃ a : Fv F v, ∀ x, ‖x‖ ≤ qv v ^ k → ψ0 (a * x) = ψ x := by
  have := finite_Gq (v := v) k N
  have := Fintype.ofFinite (ClosedBallQuotient v k N)
  set u : Fv F v := ((unif v ^ (-(c0 + N - k)) : (Fv F v)ˣ) : Fv F v) with hu
  have nu : ‖u‖ = qv v ^ (c0 + N - k) := norm_u _
  have q0 := residueCard_pos₃ v
  have hb : ∀ a : ↥(ClosedBallSubgroup₃ v k), ∀ x : Fv F v, ‖x‖ ≤ qv v ^ (-N) → ψ0.mulShift (u * a) x = 1 := by
    intro a x hx
    rw [AddChar.mulShift_apply]
    refine h0 _ ?_
    rw [norm_mul, norm_mul, nu]
    calc qv v ^ (c0 + N - k) * ‖(a : Fv F v)‖ * ‖x‖ ≤ qv v ^ (c0 + N - k) * qv v ^ k * qv v ^ (-N) := by
          gcongr; exact a.2
      _ = qv v ^ c0 := by rw [← zpow_add₀ q0.ne', ← zpow_add₀ q0.ne']; congr 1; ring
  let Φ : ClosedBallQuotient v k N → AddChar (ClosedBallQuotient v k N) ℂ := fun g => chG k N (ψ0.mulShift (u * (Quotient.out g : ↥(ClosedBallSubgroup₃ v k)))) (hb _)
  have inj : Function.Injective Φ := by
    intro g1 g2 e
    rw [← QuotientAddGroup.out_eq' g1, ← QuotientAddGroup.out_eq' g2, QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf, mem_closedBallSubgroup]
    set a1 : ↥(ClosedBallSubgroup₃ v k) := Quotient.out g1
    set a2 : ↥(ClosedBallSubgroup₃ v k) := Quotient.out g2
    have e1 : ∀ x, ‖x‖ ≤ qv v ^ k → ψ0 ((u * ((a2 : Fv F v) - a1)) * x) = 1 := by
      intro x hx
      have := congrArg (fun χ : AddChar (ClosedBallQuotient v k N) ℂ => χ (QuotientAddGroup.mk ⟨x, hx⟩)) e
      simp only [Φ, quotientBallCharacter_mk, AddChar.mulShift_apply] at this
      have := Circle.coe_injective this
      rw [mul_sub, sub_mul, AddChar.map_sub_eq_div, this, div_self']
    have := small hz e1
    rw [norm_mul, nu] at this
    have : ‖(a2 : Fv F v) - a1‖ ≤ qv v ^ (-N) := by
      rw [← mul_le_mul_iff_of_pos_left (zpow_pos q0 (c0 + N - k)), ← zpow_add₀ q0.ne']
      exact this.trans_eq (by congr 1; ring)
    simpa [neg_add_eq_sub] using this
  have bij : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨inj, (AddChar.card_eq (α := ClosedBallQuotient v k N)).symm⟩
  obtain ⟨g, hg⟩ := bij.2 (chG k N ψ hψ)
  refine ⟨u * (Quotient.out g : ↥(ClosedBallSubgroup₃ v k)), fun x hx => Circle.coe_injective ?_⟩
  have := congrArg (fun χ : AddChar (ClosedBallQuotient v k N) ℂ => χ (QuotientAddGroup.mk ⟨x, hx⟩)) hg
  simpa only [Φ, quotientBallCharacter_mk, AddChar.mulShift_apply] using this

theorem exists_shift {ψ0 ψ : AddChar (Fv F v) Circle} (h0c : Continuous ψ0) (h01 : ψ0 ≠ 1)
    (hc : Continuous ψ) (h1 : ψ ≠ 1) : ∃ a : (Fv F v)ˣ, ψ = ψ0.mulShift a := by
  obtain ⟨c0, h0, hz⟩ := exists_conductor ψ0 h0c h01
  obtain ⟨c, hcψ, -⟩ := exists_conductor ψ hc h1
  let t : ℕ → Set (Fv F v) := fun n => {a | ∀ x, ‖x‖ ≤ qv v ^ (c + n) → ψ0 (a * x) = ψ x}
  have td : ∀ i, t (i + 1) ⊆ t i := fun i a ha x hx =>
    ha x (hx.trans (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by push_cast; omega)))
  have tn : ∀ i, (t i).Nonempty := fun i => step h0 hz (c + i) (-c) (by simpa using hcψ)
  have tcl : ∀ i, IsClosed (t i) := fun i => by
    have : t i = ⋂ x ∈ {x : Fv F v | ‖x‖ ≤ qv v ^ (c + i)}, {a | ψ0 (a * x) = ψ x} := by
      ext a; simp [t]
    rw [this]
    exact isClosed_biInter fun x _ => isClosed_eq (h0c.comp (continuous_mul_const x)) continuous_const
  have tb : t 0 ⊆ Metric.closedBall 0 (qv v ^ (c0 - c)) := fun a ha => by
    rw [mem_closedBall_zero_iff]
    exact small hz fun x hx => (ha x (by simpa using hx)).trans (hcψ x hx)
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t td tn
    ((isCompact_closedBall (0 : Fv F v) (qv v ^ (c0 - c))).of_isClosed_subset (tcl 0) tb) tcl
  rw [Set.mem_iInter] at ha
  have all : ∀ x, ψ0 (a * x) = ψ x := fun x => by
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨j, hj⟩ := exists_norm_zpow x0
    exact ha (j - c).toNat x (hj.le.trans (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega)))
  have a0 : a ≠ 0 := by
    rintro rfl
    exact h1 (AddChar.ext _ _ fun x => by simpa using (all x).symm)
  exact ⟨Units.mk0 a a0, AddChar.ext _ _ fun x => by simp [AddChar.mulShift_apply, all]⟩

end RankinSelbergTheory.LocalZetaIntegrals₂
end
end
section
open NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.LocalZetaIntegrals₂
open AutomorphicRepresentationsGL

theorem sha (hF : FacEx) : Sha := by
  intro K _ _ n π v ψ hn hc h1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hu⟩ := π.exists_unitary
  obtain ⟨hl, -⟩ := hF K n (π.twAbs x) true hn hu
  obtain ⟨-, hg⟩ := (hl v).imp_right And.right
  have L := LocalCoefficients.locF_holds K n π v
  have gπ : Generic (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) := by
    have i : IsIsomorphicRep ((π.loc v).tw (x : ℂ)) ((π.twAbs x).loc v) := (LocalCoefficients.locF_holds K n (π.twAbs x) v).2.2.1 _ (L.2.2.2.2.1 x)
    have := AutomorphicRepresentationsGL.Red.gen_iso i (by simpa [ψb] using hg)
    exact AutomorphicRepresentationsGL.Red.gen_tw.1 this
  obtain ⟨a, rfl⟩ := exists_shift (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) hc h1
  exact ⟨L.1.1, RankinSelbergTheory.gen_shift gπ a⟩

end RankinSelbergTheory.LocalZetaIntegrals₂
end
end
