import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobiStatement
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties
namespace Lemmas₃

def MorphismIntegerMultiple : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C : Cv K Ω) (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → ∀ m : ℤ, Mor k C T (fun V => m • π V)

def KcN : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d η i →
    (∀ V : C.CurvePlace₂, ∃ y : T.M, π V = ZarhinThetaJacobians.cl T y ∧ (i y : C.Dv) = C.pnt V - C.pnt C.inf) →
    ∀ (n : ℕ) (a : T.M), HasThetaPullbackDatum C T (fun V => (-(n : ℤ)) • π V) a (n • (i a : C.Dv))

def ImageOfBaseFieldClosed : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], IsUniversalDomain p k k Ω → IsAlgClosedFiniteTrdeg (k0 k k Ω)

def FstOfGenericIsGeneric : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (g : ℕ) (T₀ : ThetaVarietyData k Ω), T₀.IsThetaVariety p k g → ∀ (r : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k ((r + 1) * g) →
  ∀ (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
    Pw k T₀ T ι pr → ∀ (A : T.M) (a₀ : T₀.M), pr 0 (ZarhinThetaJacobians.cl T A) = ZarhinThetaJacobians.cl T₀ a₀ →
    T.Gen ((r + 1) * g) (k0 k k Ω) A → T₀.Gen g (k0 k k Ω) a₀

def MultipleOfGenericIsGeneric : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (g : ℕ) (T₀ : ThetaVarietyData k Ω), T₀.IsThetaVariety p k g → ∀ (a : T₀.M) (n : ℕ), n ≠ 0 →
    T₀.Gen g (k0 k k Ω) a → T₀.Gen g (k0 k k Ω) (n • a)

theorem coverMapGenericPoints_of (hZm : FixedAdjoinField.AbelJacobiIsMorphism) (hMorZ : MorphismIntegerMultiple) (hKcN : KcN) (hCl0 : ImageOfBaseFieldClosed) (hGenA : FstOfGenericIsGeneric)
    (hMultipleOfGenericIsGeneric : MultipleOfGenericIsGeneric) (hKtf : Ktf) : CoverMapGenericPoints := by
  intro p k Ω _ _ _ hp hU C hC T₀ Φ d η i hJd hT₀ r T hT ι pr hPw hPwK n hn πY hπY
  obtain ⟨π₀, hM₀, hπ₀⟩ := hZm p k k Ω hp hU C hC T₀ hT₀ Φ d η i hJd
  have hC0 : C.IsCurveModel := hC.1
  have hY : πY = fun V => ι 0 ((-(n : ℤ)) • π₀ V) := by
    funext V
    obtain ⟨y, hy, hiy⟩ := hπ₀ V
    rw [hπY V y hiy, hy]
  let πs : Fin (r + 1) → C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀ := fun j V => (if j = 0 then (-(n : ℤ)) else 0) • π₀ V
  have hMs : ∀ j, Mor k C T₀ (πs j) := fun j => hMorZ p k k Ω hp hU C C.g T₀ hT₀ π₀ hM₀ _
  have hsum : (fun V => ∑ j, ι j (πs j V)) = πY := by
    rw [hY]; funext V
    rw [Finset.sum_eq_single 0]
    · simp [πs]
    · intro b _ hb; simp [πs, hb]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hMor : Mor k C T πY := hsum ▸ hPwK.2 C πs hC0 hMs
  refine ⟨hMor, hT.o6c _ (hCl0 p k Ω hU), fun A => ?_⟩
  choose a ha using fun j : Fin (r + 1) => QuotientAddGroup.mk_surjective (pr j (ZarhinThetaJacobians.cl T A))
  refine ⟨a 0, (ha 0).symm, ?_, fun hG => ?_⟩
  · have hA : ZarhinThetaJacobians.cl T A = ∑ j, ι j (ZarhinThetaJacobians.cl T₀ (a j)) := by
      have e1 : ∀ j, ZarhinThetaJacobians.cl T₀ (a j) = pr j (ZarhinThetaJacobians.cl T A) := ha
      simp only [e1]; exact (hPw.2.2 _).symm
    let D : Fin (r + 1) → C.Dv := fun j => if j = 0 then n • (i (a 0) : C.Dv) else 0
    obtain ⟨hMj, hKimp⟩ := hPwK.1 C πY a A D hC0 hMor hA
    have hD : ∑ j, D j = n • (i (a 0) : C.Dv) := by
      rw [Finset.sum_eq_single 0]
      · simp [D]
      · intro b _ hb; simp [D, hb]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [← hD]
    refine hKimp (fun j => ?_)
    by_cases hj : j = 0
    · subst hj
      have e2 : (pr 0 ∘ πY) = fun V => (-(n : ℤ)) • π₀ V := by
        funext V; rw [hY]; simp [hPw.2.1 0 0]
      simp only [D, if_pos rfl]
      rw [e2]
      exact hKcN p k k Ω hp hU C hC0 C.g T₀ hT₀ π₀ hM₀ Φ d η i hJd hπ₀ n (a 0)
    · have hc : ∀ V, (pr j ∘ πY) V = 0 := by
        intro V; rw [hY]; simp [hPw.2.1 j 0, hj]
      simp only [D, if_neg hj]
      exact hKtf p k k Ω hp hU C hC0 C.g T₀ hT₀ _ (hMj j) (a j) (Or.inr ⟨0, hc⟩)
  · have h0 := hGenA p k Ω hp hU C.g T₀ hT₀ r T hT ι pr hPw A (a 0) (ha 0).symm hG
    exact ⟨h0, hMultipleOfGenericIsGeneric p k Ω hp hU C.g T₀ hT₀ (a 0) n hn h0⟩

theorem morphismIntegerMultiples_holds : MorphismIntegerMultiple := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C h T hT π hπ m V y' hy'
  have hy'' : m • π V = ZarhinThetaJacobians.cl T y' := hy'
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
  obtain ⟨h1, h2, h3⟩ := hπ V y hy.symm
  have hcl : (QuotientAddGroup.mk y' : T.M ⧸ T.Λ) = QuotientAddGroup.mk (m • y) := by
    rw [QuotientAddGroup.mk_zsmul, hy]; exact hy''.symm
  have hw : y' - m • y ∈ T.Λ := (QuotientAddGroup.eq_iff_sub_mem).1 hcl
  have hy'eq : y' = m • y + (y' - m • y) := by abel
  generalize y' - m • y = w at hw hy'eq
  subst hy'eq
  have fl0 : T.fl 0 = ⊥ := hT.o5c 0 (zero_mem _)
  have flneg : ∀ X, T.fl (-X) ≤ T.fl X := fun X => by
    have := hT.o5d 0 X; rwa [zero_sub, fl0, bot_sup_eq] at this
  have fladd : ∀ X Y, T.fl (X + Y) ≤ T.fl X ⊔ T.fl Y := fun X Y => by
    have := hT.o5d X (-Y); rw [sub_neg_eq_add] at this
    exact this.trans (sup_le_sup_left (flneg Y) _)
  have flnsmul : ∀ (j : ℕ) X, T.fl (j • X) ≤ T.fl X := by
    intro j X
    induction j with
    | zero => rw [zero_smul, fl0]; exact bot_le
    | succ j ih => rw [succ_nsmul]; exact (fladd _ _).trans (sup_le ih le_rfl)
  have flzsmul : ∀ (z : ℤ) X, T.fl (z • X) ≤ T.fl X := by
    intro z X
    cases z with
    | ofNat j => rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact flnsmul j X
    | negSucc j => rw [negSucc_zsmul]; exact (flneg _).trans (flnsmul _ X)
  refine ⟨?_, ?_, ?_⟩
  · refine (fladd _ _).trans (sup_le ((flzsmul m y).trans h1) ?_)
    rw [hT.o5c w hw]; exact bot_le
  · intro σ hσ
    change m • π (C.gp σ V) = (QuotientAddGroup.mk (σ • (m • y + w)) : T.M ⧸ T.Λ)
    rw [h2 σ hσ]
    change m • (QuotientAddGroup.mk (σ • y) : T.M ⧸ T.Λ) = _
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_iff_sub_mem, smul_add]
    have e : σ • (m • y) = m • (σ • y) := map_zsmul (DistribSMul.toAddMonoidHom T.M σ) m y
    rw [e, show m • (σ • y) - (m • (σ • y) + σ • w) = -(σ • w) by abel]
    exact neg_mem ((hT.o4 σ).1 w hw)
  · intro s u rd rp hs hR
    change m • π (rp V) = (QuotientAddGroup.mk (T.red s (m • y + w)) : T.M ⧸ T.Λ)
    rw [h3 s u rd rp hs hR]
    change m • (QuotientAddGroup.mk (T.red s y) : T.M ⧸ T.Λ) = _
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_iff_sub_mem, map_add, map_zsmul,
      show m • T.red s y - (m • T.red s y + T.red s w) = -(T.red s w) by abel]
    exact neg_mem ((hT.o8 s hs).1 w hw)

end Lemmas₃
end PadicSections.G.Mv
