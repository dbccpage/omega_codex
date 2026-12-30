import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.DetectingSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.StableStepInduction

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem sc_U2 {X : Ctx p} (A : Arith X.toBase) (V0 V' : Subgroup X.F) (hV0 : IsOpen (V0 : Set X.F))
    (hV' : IsOpen (V' : Set X.F)) (W : Subgroup (padicAbsGaloisGroup p)) (hW : IsOpen (W : Set (padicAbsGaloisGroup p))) :
    ∃ U2 : Subgroup (padicAbsGaloisGroup p), IsOpen (U2 : Set (padicAbsGaloisGroup p)) ∧ U2.Normal ∧ U2 ≤ W ∧
      ∀ τ : A.G1, (τ : padicAbsGaloisGroup p) ∈ U2 → ∀ g ∈ V0, A.ρ1 τ g * g⁻¹ ∈ V' := by
  have hK : IsCompact (V0 : Set X.F) := (V0.isClosed_of_isOpen hV0).isCompact
  have hΦ : Continuous fun q : A.G1 × X.F => A.ρ1 q.1 q.2 * q.2⁻¹ := A.cont.mul continuous_snd.inv
  have hev : ∀ᶠ τ in 𝓝 (1 : A.G1), ∀ g ∈ (V0 : Set X.F), A.ρ1 τ g * g⁻¹ ∈ V' :=
    hK.eventually_forall_of_forall_eventually fun g _ => by
      have h1 : (fun q : A.G1 × X.F => A.ρ1 q.1 q.2 * q.2⁻¹) (1, g) ∈ (V' : Set X.F) := by
        simp only [map_one, MulAut.one_apply, mul_inv_cancel]
        exact one_mem V'
      exact hΦ.continuousAt.preimage_mem_nhds (hV'.mem_nhds h1)
  obtain ⟨t, hts, hto, h1t⟩ := mem_nhds_iff.1 hev
  have hto' : IsOpen (Subtype.val '' t : Set (padicAbsGaloisGroup p)) := A.G1_open.isOpenMap_subtype_val t hto
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hto'.inter hW)
    ⟨⟨1, h1t, rfl⟩, one_mem W⟩
  refine ⟨H.toSubgroup, H.isOpen, inferInstance, fun x hx => (hH hx).2, fun τ hτ g hg => ?_⟩
  obtain ⟨τ', hτ't, hτ'⟩ := (hH hτ).1
  rw [Subtype.ext hτ'] at hτ't
  exact hts hτ't g hg

theorem sc_gam {X : Ctx p} {A : Arith X.toBase} (b : sc_B0 A) (V' : Subgroup X.F) (hV' : IsOpen (V' : Set X.F))
    (hk : ∀ e ∈ b.E0, ∀ w ∈ V', cj e w ∈ V') (W : Subgroup (padicAbsGaloisGroup p)) (hW : IsOpen (W : Set (padicAbsGaloisGroup p))) :
    ∃ (U2 : Subgroup (padicAbsGaloisGroup p)) (Γ' : Subgroup b.E0), IsOpen (U2 : Set (padicAbsGaloisGroup p)) ∧ U2 ≤ W ∧ U2 ≤ b.U0 ∧
      Γ'.Normal ∧ Γ'.FiniteIndex ∧ ∀ e : b.E0, e ∈ Γ' ↔ (e : ArithSemidirectProduct A).left ∈ V' ∧ gl (e : ArithSemidirectProduct A) ∈ U2 := by
  obtain ⟨U2, ho, hn, hle, hmv⟩ := sc_U2 A b.M.V V' (exists_pair_foxDerivationMatrix₂ b.M).1 hV' (W ⊓ b.U0) (hW.inter b.U0_open)
  have hρ : ∀ e ∈ b.E0, ∀ w ∈ V', A.ρ1 e.right w ∈ V' := fun e he w hw => by
    have h := hk (SemidirectProduct.inr e.right) ((b.mem0 _).2 ⟨one_mem _, ((b.mem0 e).1 he).2⟩) w hw
    simpa [cj] using h
  let Γ' : Subgroup b.E0 :=
    { carrier := {e | (e : ArithSemidirectProduct A).left ∈ V' ∧ gl (e : ArithSemidirectProduct A) ∈ U2}
      mul_mem' := fun {a c} ha hc => ⟨mul_mem ha.1 (hρ a a.2 _ hc.1), mul_mem ha.2 hc.2⟩
      one_mem' := ⟨one_mem _, one_mem _⟩
      inv_mem' := fun {a} ha => ⟨hρ _ (inv_mem a.2) _ (inv_mem ha.1), inv_mem ha.2⟩ }
  refine ⟨U2, Γ', ho, fun x hx => (hle hx).1, fun x hx => (hle hx).2, ⟨fun u hu e => ?_⟩, ?_, fun e => Iff.rfl⟩
  · have h2 : gl ((e : ArithSemidirectProduct A) * (u : ArithSemidirectProduct A) * (e : ArithSemidirectProduct A)⁻¹) ∈ U2 := hn.conj_mem _ hu.2 (gl (e : ArithSemidirectProduct A))
    refine ⟨?_, h2⟩
    have h3 := mul_mem (hk e e.2 _ hu.1)
      (inv_mem (hmv ((e : ArithSemidirectProduct A) * (u : ArithSemidirectProduct A) * (e : ArithSemidirectProduct A)⁻¹).right h2 _ ((b.mem0 _).1 e.2).1))
    convert h3 using 1
    simp [cj, mul_assoc]
  · have := Subgroup.quotient_finite_of_isOpen V' hV'
    have := Subgroup.quotient_finite_of_isOpen U2 ho
    have : Finite (b.E0 ⧸ Γ') := Finite.of_injective
      (fun q : b.E0 ⧸ Γ' => (((q.out : ArithSemidirectProduct A).left : X.F ⧸ V'), (gl (q.out : ArithSemidirectProduct A) : padicAbsGaloisGroup p ⧸ U2)))
      fun q q' h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        rw [← q.out_eq', ← q'.out_eq']
        refine QuotientGroup.eq.2 ⟨?_, QuotientGroup.eq.1 h2⟩
        have h3 := hρ _ (inv_mem q.out.2) _ (QuotientGroup.eq.1 h1)
        convert h3 using 1
        simp
    exact Subgroup.finiteIndex_of_finite_quotient

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem sc_form_hom {X : Ctx p} (M : Mod X) (c : Fin M.h → ℂ_[p]) :
    isContinuousHomToCp p M.V (fun v : M.V => form c (M.ab v)) := by
  refine ⟨?_, fun u v => ?_⟩
  · simp only [form]
    exact continuous_finsetSum _ fun i _ =>
      ((SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (isHom_ab_coord₇ M i).1.domRestrict).mul continuous_const
  · change form c (M.ab ((u : X.F) * v)) = _
    rw [ab_mul_of_mem₄ M u.2 v.2, sc_form_add]

theorem sc_sym_one {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (y : Sym M M1) : y.φ 1 = 1 := by
  have h := y.mul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact left_eq_mul.1 h

theorem sc_sym_inv {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (y : Sym M M1) {v : X.F} (hv : v ∈ M.V) :
    y.φ v⁻¹ = (y.φ v)⁻¹ := by
  have h := y.mul v hv v⁻¹ (inv_mem hv)
  rw [mul_inv_cancel, sc_sym_one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem sc_twist {X : Ctx p} {M : Mod X} (y : Sym M M) (c : Fin M.h → ℂ_[p]) (hc : M.ClosedFormHasWeight 1 c) :
    M.ClosedFormHasWeight 1 (sc_tw y.σ y.q.toLinearMap c) ∧
    ∀ v ∈ M.V, form c (M.ab (y.φ v)) = chi p y.σ * y.σ • form (sc_tw y.σ y.q.toLinearMap c) (M.ab v) := by
  set σ := y.σ
  set c' := sc_tw y.σ y.q.toLinearMap c
  have hrel : ∀ v ∈ M.V, form c (M.ab (y.φ v)) = chi p σ * σ • form c' (M.ab v) := fun v hv => by
    rw [y.hq v hv]
    exact sc_tw_form σ y.q.toLinearMap c (M.ab v)
  refine ⟨?_, hrel⟩
  obtain ⟨Hc, hco, hcH0, -, hceq⟩ := hc
  obtain ⟨Ht, hto, htH0, -, htw⟩ := y.tw
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 hco
  let H' : Subgroup (padicInertiaSubgroup p) :=
    { carrier := {τ | τ ∈ Ht ∧ ∃ hτ : σ * (τ : padicAbsGaloisGroup p) * σ⁻¹ ∈ padicInertiaSubgroup p, (⟨_, hτ⟩ : padicInertiaSubgroup p) ∈ Hc}
      mul_mem' := fun {a a'} ha ha' => by
        obtain ⟨h1, h2, h3⟩ := ha
        obtain ⟨h1', h2', h3'⟩ := ha'
        have e : σ * ((a * a' : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * σ⁻¹ =
            (σ * (a : padicAbsGaloisGroup p) * σ⁻¹) * (σ * (a' : padicAbsGaloisGroup p) * σ⁻¹) := by
          simp only [Subgroup.coe_mul]; group
        refine ⟨mul_mem h1 h1', e ▸ mul_mem h2 h2', ?_⟩
        convert mul_mem h3 h3' using 1
        exact Subtype.ext e
      one_mem' := by
        have e : σ * ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * σ⁻¹ = 1 := by simp
        refine ⟨one_mem _, e ▸ one_mem _, ?_⟩
        convert one_mem Hc using 1
        exact Subtype.ext e
      inv_mem' := fun {a} ha => by
        obtain ⟨h1, h2, h3⟩ := ha
        have e : σ * ((a⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * σ⁻¹ = (σ * (a : padicAbsGaloisGroup p) * σ⁻¹)⁻¹ := by
          simp only [Subgroup.coe_inv]; group
        refine ⟨inv_mem h1, e ▸ inv_mem h2, ?_⟩
        convert inv_mem h3 using 1
        exact Subtype.ext e }
  have hH'open : IsOpen (H' : Set (padicInertiaSubgroup p)) := by
    have hs : (H' : Set (padicInertiaSubgroup p)) = (Ht : Set (padicInertiaSubgroup p)) ∩ (fun τ : padicInertiaSubgroup p => σ * (τ : padicAbsGaloisGroup p) * σ⁻¹) ⁻¹' O := by
      ext τ
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_⟩
        have : (⟨_, h2⟩ : padicInertiaSubgroup p) ∈ (Subtype.val ⁻¹' O : Set (padicInertiaSubgroup p)) := by rw [hOc]; exact h3
        exact this
      · rintro ⟨h1, h2⟩
        obtain ⟨-, τ1, hτ1, -⟩ := htw ⟨τ, htH0 h1⟩ h1
        have hmem : σ * (τ : padicAbsGaloisGroup p) * σ⁻¹ ∈ padicInertiaSubgroup p := hτ1 ▸ (τ1 : padicInertiaSubgroup p).2
        refine ⟨h1, hmem, ?_⟩
        have : (⟨_, hmem⟩ : padicInertiaSubgroup p) ∈ (Subtype.val ⁻¹' O : Set (padicInertiaSubgroup p)) := h2
        rwa [hOc] at this
    rw [hs]
    exact hto.inter (hO.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const))
  refine ⟨H', hH'open, fun τ hτ => htH0 hτ.1, sc_form_hom M c', fun τ0 hτ0 u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hτ0
  obtain ⟨huτ, τ1, hτ1, hφ⟩ := htw τ0 h1
  change ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = σ * _ * σ⁻¹ at hτ1
  have hτ1H : (τ1 : padicInertiaSubgroup p) ∈ Hc := by
    convert h3 using 1
    exact Subtype.ext hτ1
  have hφu : y.φ u ∈ M.V := y.bij.mapsTo u.2
  have hmem : X.ρ τ1 (y.φ u) ∈ M.V := by
    rw [hφ u u.2]
    exact y.bij.mapsTo (mul_mem (mul_mem huτ hu) (inv_mem huτ))
  have hE := hceq τ1 hτ1H ⟨y.φ u, hφu⟩ hmem
  dsimp only at hE
  have hab : M.ab (X.ρ τ1 (y.φ u)) = M.ab (y.φ (X.ρ τ0 u)) := by
    rw [hφ u u.2, y.mul _ (mul_mem huτ hu) _ (inv_mem huτ), y.mul _ huτ _ hu, sc_sym_inv y huτ]
    exact ab_conj_of_mem₂ M (y.bij.mapsTo huτ) (y.bij.mapsTo hu)
  have hχ : inertiaCyclotomicChar p (τ1 : padicInertiaSubgroup p) = inertiaCyclotomicChar p (τ0 : padicInertiaSubgroup p) := inertiaCyclotomicChar_conj₄ σ _ _ hτ1
  rw [hχ] at hE
  set ι0 := (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((inertiaCyclotomicChar p (τ0 : padicInertiaSubgroup p) ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) with hι0
  have hιfix : ∀ g : padicAbsGaloisGroup p, g • ι0 = ι0 := fun g => absGalois_smul_zc₂ g _
  change form c' (M.ab (X.ρ τ0 u)) = ι0 * ((τ0 : padicInertiaSubgroup p) • form c' (M.ab u))
  change form c _ = ι0 * ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form c _ at hE
  change form c' _ = ι0 * ((τ0 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form c' _
  rw [hab, hrel _ hu, hrel _ u.2, hτ1] at hE
  have h4 := congrArg (σ⁻¹ • ·) hE
  simp only [padicAbsGalois_smul_mul₂, padicAbsGalois_mul_smul₂, padicAbsGalois_inv_smul_smul, absGalois_smul_chi₂, hιfix] at h4
  apply mul_left_cancel₀ (chi_absGalois_ne_zero σ)
  linear_combination h4

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem sc_wt_of {M : Mod X} (c : Fin M.h → ℂ_[p]) (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p)))
    (h : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
      form c (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c (M.ab v)) : M.ClosedFormHasWeight 1 c := by
  refine ⟨(U ⊓ A.G1).comap (padicInertiaSubgroup p).subtype, (hU.inter A.G1_open).preimage continuous_subtype_val,
    fun τ hτ => (A.mem τ).2 hτ.2, sc_form_hom M c, fun τ hτ u hu => ?_⟩
  have h1 := h ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), hτ.2⟩ hτ.1 u u.2
  rw [A.res τ _ rfl] at h1
  rw [zpow_one]
  exact h1

theorem sc_change {M : Mod X} (z : Pt M) (hz : z.Alg A) (P : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p])
    (hP : IsUnit P.det) (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p)))
    (hfix : ∀ u ∈ U, ∀ i j, u • P i j = P i j) :
    ∃ (c : Fin (M.d + 1) → Fin M.h → ℂ_[p]) (h1 : ∀ j, M.ClosedFormHasWeight 1 (c j)) (h2 : LinearIndependent ℂ_[p] c),
      (∀ i, c i = ∑ j, P i j • z.c j) ∧ (⟨c, h1, h2, z.G⟩ : Pt M).Alg A := by
  obtain ⟨U', hU', hl⟩ := hz
  have key : ∀ i, ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U ⊓ U' → ∀ v ∈ M.V,
      form (∑ j, P i j • z.c j) (M.ab (A.ρ1 u v)) =
        chi p u * (u : padicAbsGaloisGroup p) • form (∑ j, P i j • z.c j) (M.ab v) := fun i u hu v hv => by
    simp only [form_sum_smul₅, (hl u hu.2 v hv).2, padicAbsGalois_smul_sum, padicAbsGalois_smul_mul₂, hfix _ hu.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun i => ∑ j, P i j • z.c j, fun i => sc_wt_of _ (U ⊓ U') (hU.inter hU') (key i), ?_, fun i => rfl,
    U ⊓ U', hU.inter hU', fun u hu v hv => ⟨(hl u hu.2 v hv).1, fun i => key i u hu v hv⟩⟩
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h3 : g ᵥ* P = 0 := funext (Fintype.linearIndependent_iff.1 z.c_ind (g ᵥ* P) (by
    rw [← hg]
    simp only [Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm))
  have h4 := congrArg (· ᵥ* P⁻¹) h3
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hP, Matrix.vecMul_one, Matrix.zero_vecMul] at h4
  exact congrFun h4

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase} {b : sc_B0 A}

theorem semidirect_conj_one (v : X.F) : cj (1 : ArithSemidirectProduct A) v = v := by simp [cj]

theorem semidirect_conj_inv_conj (e : ArithSemidirectProduct A) (v : X.F) : cj e⁻¹ (cj e v) = v := by
  rw [← semidirect_conj_mul, inv_mul_cancel, semidirect_conj_one]

theorem mem_iff_conj_mem_stableLevel (L : sc_St b) {e : ArithSemidirectProduct A} (he : e ∈ b.E0) (w : X.F) : w ∈ L.M.V ↔ cj e w ∈ L.M.V :=
  ⟨fun hw => (L.N_eq e he w hw).1, fun hw => by
    have := (L.N_eq e⁻¹ (inv_mem he) _ hw).1
    rwa [semidirect_conj_inv_conj] at this⟩

theorem sc_sym (hI : In p) {M : Mod X} (hM : M.IsFull) {e : ArithSemidirectProduct A} (hk : ∀ w, w ∈ M.V ↔ cj e w ∈ M.V) :
    ∃ y : Sym M M, y.σ = gl e ∧ ∀ w ∈ M.V, y.φ w = cj e w :=
  (hI.pair.2 X M).2.1 A e.left e.right hM hk

theorem conj_mem_of_isModPowerKernel₃ (hI : In p) (L : sc_St b) {M' : Mod X} {k : ℕ} (hV : L.M.IsModPowerKernel k M'.V) {e : ArithSemidirectProduct A}
    (he : e ∈ b.E0) {w : X.F} (hw : w ∈ M'.V) : cj e w ∈ M'.V := by
  obtain ⟨y, -, hy⟩ := sc_sym hI L.full (mem_iff_conj_mem_stableLevel L he)
  obtain ⟨hwV, hd⟩ := (hV w).1 hw
  refine (hV (cj e w)).2 ⟨(mem_iff_conj_mem_stableLevel L he w).1 hwV, fun i => ?_⟩
  choose a ha using hd
  have h1 : L.M.ab w = (p : ℤ_[p]) ^ k • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact ha j
  rw [← hy w hwV, y.hq w hwV, h1, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Dvd.intro _ rfl

theorem sc_keep' (hI : In p) (L : sc_St b) {M' : Mod X} {k : ℕ} (hV : L.M.IsModPowerKernel k M'.V) {e : ArithSemidirectProduct A}
    (he : e ∈ b.E0) (w : X.F) : w ∈ M'.V ↔ cj e w ∈ M'.V :=
  ⟨conj_mem_of_isModPowerKernel₃ hI L hV he, fun hw => by
    have := conj_mem_of_isModPowerKernel₃ hI L hV (inv_mem he) hw
    rwa [semidirect_conj_inv_conj] at this⟩

theorem exists_semilinear_matrix_on_forms₂ (hI : In p) {M : Mod X} (z : Pt M) (y : Sym M M) :
    ∃ N1 : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p], ∀ v ∈ M.V, ∀ i,
      form (z.c i) (M.ab (y.φ v)) = chi p y.σ * ∑ j, N1 i j * y.σ • form (z.c j) (M.ab v) := by
  have h : ∀ i, ∃ μ : Fin (M.d + 1) → ℂ_[p], ∑ j, μ j • z.c j = sc_tw y.σ y.q.toLinearMap (z.c i) := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp
      ((((hI.ex.2.2.2 X).2.2 M).2.2.2.2 z).1 _ (sc_twist y (z.c i) (z.c_wt i)).1)
  choose μ hμ using h
  refine ⟨fun i j => y.σ • μ i j, fun v hv i => ?_⟩
  rw [(sc_twist y (z.c i) (z.c_wt i)).2 v hv, ← hμ i, form_sum_smul₅, padicAbsGalois_smul_sum]
  simp only [padicAbsGalois_smul_mul₂]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

def sc_Law {M : Mod X} (z : Pt M) (e : ArithSemidirectProduct A) (N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) : Prop :=
  ∀ v ∈ M.V, ∀ i, form (z.c i) (M.ab (cj e v)) = chi p (gl e) * ∑ j, N i j * gl e • form (z.c j) (M.ab v)

theorem sc_law_row {M : Mod X} {z : Pt M} {e : ArithSemidirectProduct A} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (i : Fin (M.d + 1)) (r : Fin (M.d + 1) → ℂ_[p])
    (hr : ∀ v ∈ M.V, form (z.c i) (M.ab (cj e v)) = chi p (gl e) * ∑ j, r j * gl e • form (z.c j) (M.ab v)) :
    N i = r :=
  coeff_eq_of_sum_smul_form_eq₂ z (gl e) (N i) r fun v hv => mul_left_cancel₀ (chi_absGalois_ne_zero _) ((h v hv i).symm.trans (hr v hv))

theorem sc_law_mul {M : Mod X} {z : Pt M} {e e' : ArithSemidirectProduct A} {N N' N'' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (h' : sc_Law z e' N') (h'' : sc_Law z (e * e') N'') (hk : ∀ v ∈ M.V, cj e' v ∈ M.V) :
    N'' = N * N'.map (gl e • ·) := by
  funext i
  refine sc_law_row h'' i _ fun v hv => ?_
  rw [semidirect_conj_mul, h _ (hk v hv) i, galoisPart_mul, chi_mul_absGalois]
  simp only [h' v hv, padicAbsGalois_smul_mul₂, absGalois_smul_chi₂, padicAbsGalois_smul_sum, Matrix.mul_apply, Matrix.map_apply, padicAbsGalois_mul_smul₂,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem sc_law_one {M : Mod X} {z : Pt M} {e : ArithSemidirectProduct A} {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (hl : e.left ∈ M.V) (hr : ∀ v ∈ M.V, A.ρ1 e.right v ∈ M.V ∧
      ∀ j, form (z.c j) (M.ab (A.ρ1 e.right v)) = chi p (gl e) * gl e • form (z.c j) (M.ab v)) : N = 1 := by
  funext i
  refine sc_law_row h i _ fun v hv => ?_
  simp only [cj]
  rw [ab_conj_of_mem₂ M hl (hr v hv).1, (hr v hv).2 i]
  simp [Matrix.one_apply]

theorem sc_law_conj {M : Mod X} {z z' : Pt M} {e : ArithSemidirectProduct A} {N N' P : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (hc : ∀ i, z'.c i = ∑ j, P i j • z.c j) (hP : P * N = N' * P.map (gl e • ·)) :
    sc_Law z' e N' := by
  intro v hv i
  have h1 := congrFun (congrArg (fun Q => Q *ᵥ fun j => gl e • form (z.c j) (M.ab v)) hP) i
  simp only [← Matrix.mulVec_mulVec] at h1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h1
  simp only [hc, form_sum_smul₅, h v hv, padicAbsGalois_smul_sum, padicAbsGalois_smul_mul₂]
  rw [← h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_iota_rows_block {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') {e : ArithSemidirectProduct A}
    {N : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]} {N' : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]}
    (h : sc_Law z e N) (h' : sc_Law z' e N') (hk : ∀ v ∈ M'.V, cj e v ∈ M'.V) (a : Fin (M.d + 1)) :
    (∀ a', N' (s.ι a) (s.ι a') = N a a') ∧ ∀ j, j ∉ Set.range s.ι → N' (s.ι a) j = 0 := by
  have h1 : N' (s.ι a) = Function.extend s.ι (N a) 0 := sc_law_row h' _ _ fun v hv => by
    rw [sc_sum_emb]
    simp only [s.hc, ← s.hπ v hv, ← s.hπ _ (hk v hv)]
    exact h v ((s.hV v).1 hv).1 a
  rw [h1]
  exact ⟨fun a' => s.ι.injective.extend_apply _ _ _, fun j hj => Function.extend_apply' _ _ _ hj⟩

theorem sc_law_ex (hI : In p) {b : sc_B0 A} (L : sc_St b) {M' : Mod X} {z' : Pt M'} (s : Step L.z z')
    (hM' : M'.IsFull) (e : b.E0) : ∃ N, sc_Law z' (e : ArithSemidirectProduct A) N := by
  obtain ⟨y, hσ, hy⟩ := sc_sym hI hM' (sc_keep' hI L s.hV e.2)
  obtain ⟨N, hN⟩ := exists_semilinear_matrix_on_forms₂ hI z' y
  exact ⟨N, fun v hv i => by rw [← hy v hv, ← hσ]; exact hN v hv i⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem sc_core (hI : In p) (X : Ctx p) (A : Arith X.toBase) (b : sc_B0 A) : StableStepExtension b := by
  classical
  intro L k _
  obtain ⟨M', z', s, hk, hM', hz', -⟩ := hI.stepEx X A L.M L.z L.alg k
  have hkeep : ∀ e ∈ b.E0, ∀ w ∈ M'.V, cj e w ∈ M'.V := fun e he w hw => conj_mem_of_isModPowerKernel₃ hI L s.hV he hw
  choose N1 hN1 using sc_law_ex hI L s hM'
  obtain ⟨U', hU', hl⟩ := id hz'
  obtain ⟨U2, Γ', hU2, hle, hle0, hn, hf, hmem⟩ := sc_gam b M'.V (exists_pair_foxDerivationMatrix₂ M').1 hkeep U' hU'
  let σ : b.E0 →* padicAbsGaloisGroup p :=
    { toFun := fun e => gl (e : ArithSemidirectProduct A), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hold := fun (e : b.E0) a =>
    matrix_iota_rows_block s (fun v hv => (L.N_eq e e.2 v hv).2) (hN1 e) (hkeep e e.2) a
  obtain ⟨P, N, hP, hPι, hfix, hint, hblk, hrel⟩ := sc_blocks s.ι σ Γ' N1
    (fun e e' => sc_law_mul (hN1 e) (hN1 e') (hN1 (e * e')) (hkeep e' e'.2))
    (fun e he => sc_law_one (hN1 e) ((hmem e).1 he).1 (hl _ (hle ((hmem e).1 he).2)))
    (fun e a => (hold e a).2) (fun e a a' => by rw [(hold e a).1]; exact L.N_int e e.2 a a')
  obtain ⟨c, h1, h2, hc, halg⟩ := sc_change z' hz' P hP U2 hU2 fun u hu =>
    hfix ⟨SemidirectProduct.inr ⟨u, b.U0_le (hle0 hu)⟩, (b.mem0 _).2 ⟨one_mem _, hle0 hu⟩⟩
      ((hmem _).2 ⟨one_mem _, hu⟩)
  have hcι : ∀ a, c (s.ι a) = z'.c (s.ι a) := fun a => by simp [hc, hPι]
  refine ⟨⟨M', ⟨c, h1, h2, z'.G⟩, hM', halg, fun e => if h : e ∈ b.E0 then N ⟨e, h⟩ else 0,
    fun e he i j => ?_, fun e he v hv => ⟨hkeep e he v hv, ?_⟩⟩,
    ⟨s.k, s.hV, s.π, s.hπ, s.ι, fun j a => ?_, s.φ, s.φ_norm, s.mapCompEmbedding, s.φ_θ⟩, hk, fun e he l j h => ?_⟩
  · rw [dif_pos he]
    exact hint _ i j
  · rw [dif_pos he]
    exact sc_law_conj (z' := ⟨c, h1, h2, z'.G⟩) (hN1 ⟨e, he⟩) hc (hrel ⟨e, he⟩) v hv
  · change form (c (s.ι j)) a = _
    rw [hcι]
    exact s.hc j a
  · change (if h : e ∈ b.E0 then N ⟨e, h⟩ else 0) l j = 0
    rw [dif_pos he]
    exact hblk _ l j h

theorem sc_ScEx (hI : In p) : StableStepChainsExist p := sc_ScEx_of_core (sc_core hI)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
end
