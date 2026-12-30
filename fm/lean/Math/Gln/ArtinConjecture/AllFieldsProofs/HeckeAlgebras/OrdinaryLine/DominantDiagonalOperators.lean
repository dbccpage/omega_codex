import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.AntiInvolutionCommutation
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
set_option autoImplicit false
open scoped Classical
open Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_LineEig
open ThetaMeasures

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {P : Finset (Pl E)} {r : P → ℕ}

def IsDominantDiagonal₅ (g : LocalGLProduct₂ E N P) : Prop :=
  ∀ w, ∃ u : Fin N → (Fv E w.1)ˣ, (Antitone fun i => ‖(u i).val‖) ∧ g w = SymplecticTransfer.dg u

theorem dm_tP_of_domP {e : P → Fin N → ℤ} (he : IsDominantAtPlaces e) : IsDominantDiagonal₅ (tP N P e) := fun w => by
  refine ⟨fun i => SymplecticTransfer.unif w.1 ^ e w i, fun i j hij => ?_, rfl⟩
  simp only [SymplecticTransfer.norm_unif_zpow]
  exact zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ w.1).le (neg_le_neg (he w hij))

theorem dominant_of_mem_integralTorus {d : LocalGLProduct₂ E N P} (hd : d ∈ DiagonalUnits₂ N P) : IsDominantDiagonal₅ d := fun w => by
  obtain ⟨u, hu, e⟩ := hd w
  exact ⟨u, fun i j _ => le_of_eq ((hu j).trans (hu i).symm), e⟩

theorem integralTorus_normalises_congruence {d : LocalGLProduct₂ E N P} (hd : d ∈ DiagonalUnits₂ N P) : ∀ j ∈ PrincipalCongruenceProduct N P r, d⁻¹ * j * d ∈ PrincipalCongruenceProduct N P r := by
  intro j hj w hw
  obtain ⟨u, hu, e⟩ := hd w
  have hk : (d w)⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup w.1 (Fin N) := inv_mem (e ▸ SymplecticTransfer.diagonal_mem_integralGL_iff.2 hu)
  have h := hj w hw
  change (d w)⁻¹ * j w * d w ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (r w)
  change j w ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (r w) at h
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at h ⊢
  simpa using SymplecticTransfer.principalCongruenceSubgroupGL_conj hk h

section loc
variable {w : Pl E}

theorem conj_entry (u : Fin N → (Fv E w)ˣ) (g : GL (Fin N) (Fv E w)) (a b : Fin N) :
    (SymplecticTransfer.dg u * g * (SymplecticTransfer.dg u)⁻¹).val a b = (u a).val * g.val a b * ((u b)⁻¹).val := by
  simp [SymplecticTransfer.dg, diagonal_mul, mul_diagonal]

theorem conj_cong {m : ℕ} (hm : 0 < m) {u : Fin N → (Fv E w)ˣ} {g : GL (Fin N) (Fv E w)}
    (hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m)
    (h : ∀ a b, a ≠ b → ‖(u a).val‖ ≤ ‖(u b).val‖ ∨ g.val a b = 0) :
    SymplecticTransfer.dg u * g * (SymplecticTransfer.dg u)⁻¹ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m := by
  rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hm]
  intro a b
  have hab := hg.1 a b
  rw [Matrix.sub_apply, conj_entry]
  rw [Matrix.sub_apply] at hab
  by_cases e : a = b
  · subst e
    have : (u a).val * g.val a a * ((u a)⁻¹).val = g.val a a := by
      rw [mul_right_comm, Units.mul_inv, one_mul]
    rwa [this]
  · rw [one_apply_ne e, sub_zero] at hab ⊢
    rcases h a b e with h1 | h1
    · rw [norm_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
      have hb : 0 < ‖(u b).val‖ := norm_pos_iff.2 (u b).ne_zero
      have h2 : ‖(u a).val‖ * ‖(u b).val‖⁻¹ ≤ 1 := (mul_inv_le_iff₀ hb).2 (by rwa [one_mul])
      calc _ = (‖(u a).val‖ * ‖(u b).val‖⁻¹) * ‖g.val a b‖ := by ring
        _ ≤ 1 * ‖g.val a b‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ _ := by rwa [one_mul]
    · simp only [h1, mul_zero, zero_mul, norm_zero]
      exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) m

theorem dominant_mul_congruence_mul_dominant {m : ℕ} (hm : 0 < m) {t s : Fin N → (Fv E w)ˣ}
    (ht : Antitone fun i => ‖(t i).val‖) (hs : Antitone fun i => ‖(s i).val‖)
    {j : GL (Fin N) (Fv E w)} (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m) :
    ∃ a ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m, ∃ b ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m,
      SymplecticTransfer.dg t * j * SymplecticTransfer.dg s = a * (SymplecticTransfer.dg t * SymplecticTransfer.dg s) * b := by
  obtain ⟨u, hu, huJ, hup⟩ := LocalHarmonicAnalysis.Jac.iwahori hm (fun i : Fin N => (i : ℤ)) hj
  refine ⟨_, conj_cong hm (u := t) (inv_mem huJ) fun a b e => ?_,
    _, conj_cong hm (u := s⁻¹) (mul_mem huJ hj) fun a b e => ?_, ?_⟩
  · rcases le_total b a with h | h
    · exact Or.inl (ht h)
    · refine Or.inr ?_
      rw [SymplecticTransfer.mem_unipotentRadicalGL.1 (inv_mem hu) a b (by simpa using h), one_apply_ne e]
  · rcases le_total a b with h | h
    · refine Or.inl ?_
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (s b).ne_zero) (hs h)
    · exact Or.inr (hup a b (by
        have : b < a := lt_of_le_of_ne h (Ne.symm e)
        simpa using this))
  · rw [SymplecticTransfer.diagonalGL_inv₃]
    group

theorem tr_cong {m : ℕ} {j : GL (Fin N) (Fv E w)} (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m) :
    UnitarySimilitudeShimura.LocalHeckeLift.tr j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hj.1 b a
    rw [Matrix.sub_apply] at this ⊢
    simpa [UnitarySimilitudeShimura.LocalHeckeLift.tr_val, one_apply, eq_comm] using this
  · have := hj.2 b a
    rw [Matrix.sub_apply] at this ⊢
    rw [UnitarySimilitudeShimura.LocalHeckeLift.tr_inv_val, transpose_apply]
    simpa [one_apply, eq_comm] using this

theorem tr_loc (m : ℕ) {t s : Fin N → (Fv E w)ˣ}
    (ht : Antitone fun i => ‖(t i).val‖) (hs : Antitone fun i => ‖(s i).val‖)
    {j : GL (Fin N) (Fv E w)} (hj : j ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m) :
    ∃ a ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, ∃ b ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m,
      UnitarySimilitudeShimura.LocalHeckeLift.tr (SymplecticTransfer.dg t * j * SymplecticTransfer.dg s) = a * (SymplecticTransfer.dg t * j * SymplecticTransfer.dg s) * b := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hj ⊢
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨k, hk, k', hk', e⟩ := UnitarySimilitudeShimura.LocalHeckeLift.transpose_mem_doubleCoset₂ (SymplecticTransfer.dg t * j * SymplecticTransfer.dg s)
    rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq, ← SymplecticTransfer.principalCongruenceSubgroupGL_zero] at hk hk'
    exact ⟨k, hk, k', hk', e⟩
  · obtain ⟨a, ha, b, hb, e⟩ := dominant_mul_congruence_mul_dominant hm ht hs hj
    refine ⟨UnitarySimilitudeShimura.LocalHeckeLift.tr b * a⁻¹, mul_mem (tr_cong hb) (inv_mem ha), b⁻¹ * UnitarySimilitudeShimura.LocalHeckeLift.tr a,
      mul_mem (inv_mem hb) (tr_cong ha), ?_⟩
    rw [e, ← SymplecticTransfer.diagonalGL_mul₂, UnitarySimilitudeShimura.LocalHeckeLift.tr_mul, UnitarySimilitudeShimura.LocalHeckeLift.tr_mul, UnitarySimilitudeShimura.LocalHeckeLift.transpose_diagonalUnit]
    group

end loc

def th (g : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P := fun w => UnitarySimilitudeShimura.LocalHeckeLift.tr (g w)

theorem th_fix {g : LocalGLProduct₂ E N P} (hg : IsDominantDiagonal₅ g) : th g = g := funext fun w => by
  obtain ⟨u, -, e⟩ := hg w
  simp only [th, e, UnitarySimilitudeShimura.LocalHeckeLift.transpose_diagonalUnit]

theorem doubleCosetOp_comm_of_dominant {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (LocalGLProduct₂ E N P) V}
    {t s : LocalGLProduct₂ E N P} (ht : IsDominantDiagonal₅ t) (hs : IsDominantDiagonal₅ s) {y : V} (hy : y ∈ levelInvariants π (PrincipalCongruenceProduct N P r)) :
    hk π (PrincipalCongruenceProduct N P r) t (hk π (PrincipalCongruenceProduct N P r) s y) = hk π (PrincipalCongruenceProduct N P r) s (hk π (PrincipalCongruenceProduct N P r) t y) := by
  refine doubleCosetOperator_comm₂ (J := PrincipalCongruenceProduct N P r) th (fun a b => funext fun w => UnitarySimilitudeShimura.LocalHeckeLift.tr_mul (a w) (b w))
    (fun a => funext fun w => UnitarySimilitudeShimura.LocalHeckeLift.tr_tr (a w)) (fun k hk w hw => ?_) (th_fix ht) (th_fix hs) (fun j hj => ?_) hy
  · have h := hk w hw
    change UnitarySimilitudeShimura.LocalHeckeLift.tr (k w) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (r w)
    change k w ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (r w) at h
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at h ⊢
    exact tr_cong h
  · have H : ∀ w : P, ∃ a ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (r w), ∃ b ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (r w),
        UnitarySimilitudeShimura.LocalHeckeLift.tr (t w * j w * s w) = a * (t w * j w * s w) * b := fun w => by
      obtain ⟨u, hu, eu⟩ := ht w
      obtain ⟨u', hu', eu'⟩ := hs w
      rw [eu, eu']
      exact tr_loc (r w) hu hu' (hj w (Set.mem_univ _))
    choose a ha b hb e using H
    exact ⟨a, fun w _ => ha w, b, fun w _ => hb w, funext e⟩

end ArtinAllFieldsLemmas.JO3_d11_LineEig
