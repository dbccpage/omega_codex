import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.EtaDerivationBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.Xr
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.Dx Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem etaComponentsExtensionBound_of_single_atEveryPrime (hC : InCAtEveryPrime p) (h2 : singleFieldEtaBound p) : OldEtaComponentsExtensionBound p := by
  intro N
  obtain ⟨c, hc⟩ := h2 N
  refine ⟨c, fun g g' h h' k G G' ι φ π W W' W'' P P' hn hio hθ hπ hW hN hP hPa hW'' hle hW' hN' hP' hPa' i j => ?_⟩
  have hmul : ∀ τ τ', π (τ * τ') = π τ * π τ' := fun τ τ' => Subtype.ext (RingEquiv.ext fun a => φ.injective (by
    change _ = φ ((π τ).1 ((π τ').1 a))
    rw [hπ, hπ, hπ]; rfl))
  let π' : G'.De →* G.De := MonoidHom.mk' π hmul
  have hG := ((hC.hyn g g' h G G' 1 (fun l k => if l = ι k then 1 else 0) φ hn (fun a => (hio a).trans (congrArg G'.io (one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) a).symm))
    fun k => by rw [hθ, Finset.sum_eq_single (ι k) (fun l _ hl => by simp [hl]) (by simp)]; simp).2 π hπ P hP).1
  refine hc g' h h' k G' (W.comap π') W' W'' (fun τ => P (π τ)) P'
    (gaussField_ev_comap G G' φ (map_mem_FF_of_isometric G G' ι φ hn hio hθ) π hπ hW) ?_ hG
    (fun σ hσ τ hτ => by simp only [hmul]; exact hPa _ hσ _ hτ) hW'' hle hW' hN' hP' hPa' i _
  rw [Subgroup.index_comap]
  exact (Subgroup.relIndex_le_of_le_right le_top (by
    rw [Subgroup.relIndex_top_right]; exact (hC.fld.1 g G W hW).1)).trans (by rwa [Subgroup.relIndex_top_right])

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.Xr

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.Xr
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.Dx Polynomial Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_eta_le_of_derivation_bound_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) {g h : ℕ} (G : GaussField₂ p g) (W : Subgroup G.De)
    (P : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P) (hPa : ∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ)
    {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x F)
    (hfix : ∀ σ : G.De, (∀ a ∈ L, σ.1 a = a) ↔ σ ∈ W) (B : ℝ) (D : Fin g → G.CC → G.CC)
    (hD : isLogDerivations (G.ext hL) D) (hB : ∀ l, ∀ z ∈ L, ‖D l z‖ ≤ B * ‖z‖) (i : Fin h) (l : Fin g) :
    ‖G.hy P i l‖ ≤ B := by
  have hle : G.FF ≤ L := fun a ha => hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  let j : isometricAutFixing L → G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hle ha)⟩
  have hjW : ∀ σ, j σ ∈ W := fun σ => (hfix _).1 σ.2.2
  have hHom : ∀ i, GaussFieldAbelConverse.Hom L fun σ => P (j σ) i := fun i => by
    refine ⟨fun σ τ => congrFun (hPa _ (hjW σ) _ (hjW τ)) i, fun n => ?_⟩
    obtain ⟨T, t1, t2⟩ := hP.choose_spec.2.2 n
    refine ⟨T, fun s hs => ?_, fun σ τ hst => ?_⟩
    · obtain ⟨q, q0, q1, q2⟩ := t1 s hs
      exact ⟨q, q0, fun m => hle (q1 m), q2⟩
    · have h1 := t2 (j (τ⁻¹ * σ)) (fun s hs => by
        change τ.1.symm (σ.1 s) = s
        rw [hst s hs, RingEquiv.symm_apply_apply]) i
      have h2 : j σ = j τ * j (τ⁻¹ * σ) := by
        change j σ = j (τ * (τ⁻¹ * σ))
        rw [mul_inv_cancel_left]
      change PadicInt.toZModPow n (P (j σ) i) = PadicInt.toZModPow n (P (j τ) i)
      rw [h2, hPa _ (hjW _) _ (hjW _), Pi.add_apply, map_add, add_eq_left, ← RingHom.mem_ker,
        PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact h1
  have he := (((hC.hy _ h G).2.2 L x F hL).2 j P (fun _ => rfl) hHom).2 D hD i l
  have hε : isCompatibleRootsOfUnity p fun n => G.io (eps p n) := ⟨by simp only [hC.ex.1.1, map_one],
    fun h => hC.ex.1.2.1 (G.io.injective (h.trans (map_one _).symm)), fun n => by rw [← map_pow, hC.ex.1.2.2]⟩
  obtain ⟨f, ⟨rf, κf, hf⟩, lim⟩ := ((hG.eta p _ (G.ext hL) _ G.rt (fun i σ => G.κ i (j σ)) D
    ⟨hε, fun i => ⟨(G.kum i).1, fun σ n => (G.kum i).2 (j σ) n⟩⟩ hD).1 _ (hHom i)).1
  rw [← mul_one ‖G.hy P i l‖, ← norm_gaussField_theta G l, ← norm_mul, he]
  refine le_of_tendsto' (lim l).norm fun n => ?_
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hf n).2.1)]
  exact hB l _ (hf n).1

theorem single_eta_bound_of_kummer_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hDU : DerivationAgreementNormBound p) (hDb : simpleExtensionDerivationBound p) (hK : kummerFieldDerivationBound p) : singleFieldEtaBound p := by
  classical
  refine fun N => ⟨18 * N + 3, fun g h h' k G W W' W'' P P' hW hN hP hPa hW'' hle hW' hN' hP' hPa' i l => ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨T, t1, t2⟩ := gaussField_ev_forall_fintype G (Q := ![(· ∈ W), fun σ => ∀ i, (p : ℤ_[p]) ^ k ∣ P σ i]) fun i => by
    fin_cases i
    exacts [hW, hP.choose_spec.2.2 k]
  obtain ⟨-, L1, x1, F1, hL1, -, f1⟩ := hC.fld.1 g G W'' ⟨T, t1, fun σ hσ => (hW'' σ).2 ⟨t2 σ hσ 0, t2 σ hσ 1⟩⟩
  obtain ⟨i3, L3, x3, F3, hL3, -, f3⟩ := hC.fld.1 g G W' hW'
  obtain ⟨D1, hD1⟩ := ((hC.hy g 0 G).2.2 _ _ _ hL1).1
  obtain ⟨D3, hD3⟩ := ((hC.hy g 0 G).2.2 _ _ _ hL3).1
  have l1 : G.FF ≤ L1 := fun a ha => hL1.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  have l3 : G.FF ≤ L3 := fun a ha => hL3.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  have l13 : L1 ≤ L3 := fun a ha => GaussFieldAbelConverse.Ch.mem_of_forall_isometricAutFixing_fixed (G.ext hL3) a fun τ =>
    (f1 ⟨τ.1, τ.2.1, fun b hb => τ.2.2 b (l3 hb)⟩).2 (hle ((f3 _).1 τ.2.2)) a ha
  have hC1 : G.C' ≤ L1 := fun a ha => l1 (by
    change a ∈ (G.FF : Set G.CC)
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl ha)))
  have hcl := isClosed_FF (G.ext hL1)
  obtain ⟨x, F, hF, hde⟩ := hG.d p G.CC G.C' L1 x3 G.norm_p G.C'_alg hC1 hcl (G.ext hL1).dense
    ⟨F3, hL3.1.ne_zero, fun n => l1 (hL3.2.1 n).1, hL3.2.2.1⟩
  have e3 : Subfield.closure ((L1 : Set G.CC) ∪ {x3}) = L3 := by
    refine le_antisymm (Subfield.closure_le.2 (Set.union_subset l13 (Set.singleton_subset_iff.2 ?_))) ?_
    · exact hL3.2.2.2.2 ▸ Subfield.subset_closure (Or.inr rfl)
    · conv_lhs => rw [hL3.2.2.2.2]
      exact Subfield.closure_mono (Set.union_subset_union_left _ l1)
  rw [e3] at hF
  have hx : x ∈ L3 := hF.2.2.2.2 ▸ Subfield.subset_closure (Or.inr rfl)
  have : W'.FiniteIndex := ⟨i3⟩
  obtain ⟨s, s1, s2⟩ := exists_finset_orbit_card_le_relIndex G W' W'' Subgroup.FiniteIndex.index_ne_zero x fun σ hσ => (f3 σ).2 hσ x hx
  have hdeg : F.natDegree ≤ N := (natDegree_le_card_orbit G.norm_p L1 hcl (G.ext hL1).dense hF.1.ne_zero (fun n => (hF.2.1 n).1)
    hF.2.2.1 hF.2.2.2.1 s fun σ => s1 ⟨σ.1, σ.2.1, fun b hb => σ.2.2 b (l1 hb)⟩ ((f1 _).1 σ.2.2)).trans (s2.trans hN')
  have hDD := (hDU g G L1 L3 _ _ _ _ hL1 hL3 D1 D3 hD1 hD3).1
  have hc : ‖((p : G.CC) ^ (k + 9 * N + 2))⁻¹‖ = (p : ℝ) ^ ((k : ℝ) + 9 * N + 2) := by
    rw [norm_inv, norm_pow, G.norm_p, inv_pow, inv_inv, ← Real.rpow_natCast]; push_cast; rfl
  refine norm_eta_le_of_derivation_bound_atEveryPrime hC hG G W' P' hP' hPa' hL3 f3 _ D3 hD3 (fun l z hz => ?_) i l
  refine (hDb G.norm_p L1 L3 x F hcl hF (D3 l) (hD3 l).1 (hD3 l).2.1 (hD3 l).2.2.1
    (fun a ha => hDD l a ha (l13 ha) ▸ (hD1 l).1 a ha) _ (L1.inv_mem (L1.pow_mem (natCast_mem L1 p) (k + 9 * N + 2)))
    (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))) (fun a ha => ?_) z hz).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  · rw [hc, ← hDD l a ha (l13 ha)]
    exact hK N k G W W'' P hW hN hP hPa hW'' L1 x1 F1 hL1 f1 D1 hD1 l a ha
  · have h1 : ‖F.derivative.eval x‖⁻¹ ≤ (p : ℝ) ^ (3 * (N : ℝ)) := by
      refine (inv_anti₀ (by positivity) hde).trans ?_
      rw [← Real.rpow_neg (by positivity), neg_neg]
      have : (F.natDegree : ℝ) ≤ N := by exact_mod_cast hdeg
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    rw [hc]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (p : ℝ), ← Real.rpow_add_one (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.Xr

end
