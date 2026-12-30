import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.Jets
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.SplitPlaces
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.LevelReduction
import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CrystallineHypothesis
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.FiniteModule
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.CoboundaryOrthogonality
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BNodes
namespace ArtinGaloisProofs.AdjointSelmerVanishing

theorem large_fin {p : ℕ} [Fact p.Prime] (F : Fld) (hF : FiniteDimensional ℚ F) (V : Finset (Ideal Zb)) (E₀ : Cf p)
    (h0 : FiniteDimensional ℚ_[p] E₀) : ∃ E₁ : Cf p, FiniteDimensional ℚ_[p] E₁ ∧ E₀ ≤ E₁ ∧
      ∀ P ∈ V, ∀ E : Cf p, E₁ ≤ E → Large E F P := by
  induction V using Finset.induction_on with
  | empty => exact ⟨E₀, h0, le_rfl, by simp⟩
  | insert P V hP ih =>
    obtain ⟨E₁, h1, h01, hL⟩ := ih
    obtain ⟨E₂, h2, hL2⟩ := LocalLiftingRing.largeEx p F P hF
    have := h1; have := h2
    refine ⟨E₁ ⊔ E₂, IntermediateField.finiteDimensional_sup _ _, h01.trans le_sup_left, fun P' hP' E hE => ?_⟩
    rcases Finset.mem_insert.1 hP' with rfl | hP'
    · intro j hj a ha; exact hE ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) (hL2 j hj a ha))
    · exact hL P' hP' E (le_sup_left.trans hE)

theorem reps_ex (p : ℕ) [Fact p.Prime] (F : Fld) (hF : FiniteDimensional ℚ F) : ∃ V, ArtinGalois.Sel.Reps p F V := by
  obtain ⟨κ, _, vp, hc, hd, hcov, -⟩ := ArtinGaloisProofs.TamePoitouTateOrthogonality.exists_reps p F hF ∅ ⟨by simp, by simp⟩
  refine ⟨Finset.univ.image fun k => (vp k).ideal, ⟨⟨fun P hP => ?_, fun P hP P' hP' hS => ?_⟩, fun P hP hpP => ?_⟩⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hP
    exact ⟨(vp k).isMaximal, hc k ▸ ArtinSoluble.QPlace.char_mem (vp k)⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨g, hg, e⟩ := hS
    have : g • vp k = vp k' := ArtinSoluble.QPlace.ext e.symm
    rw [hd k k' g hg this]
  · have hw : (⟨P, hP⟩ : ArtinSoluble.QPlace).char = p := ArtinSoluble.QPlace.char_eq_of_mem (Fact.out) hpP
    obtain ⟨k, g, hg, e⟩ := hcov _ hw
    refine ⟨(vp k).ideal, Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩, g⁻¹, inv_mem hg, ?_⟩
    have := congrArg ArtinSoluble.QPlace.ideal e
    simp only [ArtinSoluble.QPlace.smul_ideal] at this
    rw [← this, inv_smul_smul]

theorem main (hR0 : ArtinGalois.Sel.R0Crys) : ArtinGalois.Sel.S_zero2 := by
  unfold ArtinGalois.Sel.S_zero2 ArtinGalois.Sel.ContinuousSelmerVanishingOfCount ArtinGaloisProofs.SelmerVanishingRigidity.AdjointSelmerVanishes
  intro hX hLD hCC hH0 hCL hSC hRQ hCB hJC hDB hPF hSS h82 hCl C hIL p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hEmb
  obtain ⟨E₀, hE₀, hI⟩ := hIL p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hEmb
  by_cases hFfin : FiniteDimensional ℚ d9.F
  swap
  · refine ⟨E₀, hE₀, fun d10 S x₀ x₁ r₀ r₁ hE hAt => ?_⟩
    exact absurd (hAt.F ▸ S.mod.ok.tr.1) hFfin
  obtain ⟨V, hV⟩ := reps_ex p d9.F hFfin
  obtain ⟨E₁, hE₁, h01, hLg⟩ := large_fin d9.F hFfin V E₀ hE₀
  refine ⟨E₁, hE₁, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hQP auxDataAdmissible hFull ρ hG hcont hfst hunr hcrys
  obtain ⟨Gm, hImp, -⟩ := hI d10 S x₀ x₁ r₀ r₁ (h01.trans hE) hAt d11 Q hQP auxDataAdmissible
  have hSF : S.F = d9.F := hAt.F
  have ok : Ok S.δ S.s d9.F := hSF ▸ S.mod.ok
  have p7 : 7 ≤ p := S.mod.p7
  have hl0 : IsLift S.δ S.s d9.F r₀ := hSF ▸ hAt.l0
  have hu0 : UnrOff S.δ d9.F (fun P => (p : Zb) ∈ P) r₀ := unr_of_fst hunr hfst
  have hLocalGroupFactor : ∀ P ∈ V, loc d9.F P ≤ Gal (kF S.δ d9.F) := fun P hP =>
    loc_le_gal_kF d3 hAt.δ d9.F (hV.1.1 P hP).1 (hV.1.1 P hP).2
  have hQφ := frobenius_fixes_delta_moves_sqrt d11 hAt.δ hAt.s Q hQP auxDataAdmissible
  have hjet : ∀ i : d11.gs, ∃ (c : ℕ) (z₀ : G → Matrix (Fin p) (Fin p) (OE S.E)),
      (∀ P ∈ V, IsContinuousIntegralCocycle S.E S.δ r₀ (loc d9.F P) z₀ ∧ IsCrystallineCocycle S.E r₀ d9.F P z₀) ∧
      ∀ m, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∃ z e, Z1 (Gal d9.F) (fun g => am S.E S.δ r₀ m g) z ∧
        C1S d9.F (fun P => (p : Zb) ∈ P ∨ Same d9.F P ((Q n).P i)) z ∧
        IsProj (push (Ideal.Quotient.mk _) r₀ ((Q n).φ i)) e ∧
        z ((Q n).τ i) = (p : IntegersModPrimePow₃ S.E m) ^ c • e ∧ ∀ P ∈ V, ∀ g ∈ loc d9.F P, z g = red S.E m z₀ g := by
    intro i
    obtain ⟨π, hπs, hπ⟩ := jet_exists S.E Gm i
    obtain ⟨ρi, hTD, -⟩ := h82 p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQP auxDataAdmissible Gm hImp
      (DualNumber S.E) (jet_dual S.E) π hπs
    simp only [hπ] at hTD
    exact hJC p S.δ S.s d9.F S.E r₀ d11.gs Q i V ρi p7 ok hFfin S.fd hl0 hu0 hV.1 hLocalGroupFactor
      (fun n => ⟨auxDataAdmissible n, hQφ n⟩) hTD
  obtain ⟨k, z, hzρ, hzcut, hzcoc, hzc1s, hzcrys⟩ := hX p S.δ S.s d9.F S.E r₀ ρ S.fd hFfin ok hl0 hG hcont hfst
    hunr hcrys
  obtain ⟨ν, hν⟩ := hH0 p S x₀ x₁ r₀ r₁ hAt.pts
  rw [hSF] at hν
  have hp2 : p ≠ 2 := by omega
  have hOm : ∀ m, Finite (IntegersModPrimePow₃ S.E m) := fun m => ArtinGaloisProofs.LiftingIterationStep.finite_integers_quotient_prime_pow S m
  have hCBV : ∀ P, ∃ (d : ℕ) (w : Fin d → G → Matrix (Fin p) (Fin p) (OE S.E)), P ∈ V →
      d ≤ p ^ 2 + (Gal d9.F).relIndex (Dec P) * (p * (p - 1) / 2) ∧
      ((∀ i, IsContinuousIntegralCocycle S.E S.δ r₀ (loc d9.F P) (w i) ∧ cut (loc d9.F P) (w i) = w i) ∧
        ∀ x, cut (loc d9.F P) (fun g => aO S.E S.δ r₀ g x - x) ∈ Submodule.span (OE S.E) (Set.range w)) ∧
      ∀ z, IsContinuousIntegralCocycle S.E S.δ r₀ (loc d9.F P) z → IsCrystallineCocycle S.E r₀ d9.F P z →
        cut (loc d9.F P) z ∈ Submodule.span (OE S.E) (Set.range w) := by
    intro P
    by_cases hP : P ∈ V
    · have hPm := hV.1.1 P hP
      have hδP : ∀ g ∈ loc d9.F P, g S.δ = S.δ := fun g hg =>
        gal_mem_of (hLocalGroupFactor P hP hg) (ArtinGaloisProofs.AdjointCocycleLevel.generator_mem_adjoinField S.δ d9.F)
      obtain ⟨hcr, hht⟩ := hR0 p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt P hPm.1 hPm.2
      obtain ⟨d, w, h1, h2, h3, h4⟩ := hCB p S.δ d9.F S.E r₀ P d3.b d4.κ ⟨hFfin, hPm.1, hPm.2⟩ S.fd
        (hLg P hP S.E hE) hδP (fun a ha b hb => ArtinGaloisProofs.FiniteOrderAnnihilation.mul_fix hl0.hom (Subgroup.mem_inf.1 ha).2
          (Subgroup.mem_inf.1 hb).2 (hδP a ha))
        (fun m => smoothCochain_reduction_mod_pow S.E S.δ S.s d9.F r₀ m S.fd (hOm m) ok hl0 hu0 inf_le_right) d3.hb.symm d4.pos hcr hht
      exact ⟨d, w, fun _ => ⟨h1, ⟨h2, h3⟩, h4⟩⟩
    · exact ⟨0, Fin.elim0, fun h => absurd h hP⟩
  choose d w hdw using hCBV
  have hd : ∀ P ∈ V, d P ≤ p ^ 2 + (Gal d9.F).relIndex (Dec P) * (p * (p - 1) / 2) := fun P hP => (hdw P hP).1
  have hw := fun P (hP : P ∈ V) => (hdw P hP).2.1
  have hCB' := fun P (hP : P ∈ V) => (hdw P hP).2.2
  choose cz z₀ hz₀ hlev using hjet
  set c := ∑ i, cz i with hc
  have hcc : ∀ i, cz i ≤ c := fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (cz j)) (Finset.mem_univ i)
  obtain ⟨Cd, hCd⟩ := hDB p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt c
  have hhyp : (Filter.hyperfilter ℕ : Filter ℕ) ≤ Filter.atTop :=
    Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  have key : ∀ m, ν + 1 ≤ m → ∃ j, 1 ≤ j ∧ j ≤ Cd * Nat.card (Mx S.E ν) ∧
      j • red S.E m z ∈ LocalCoboundaries (fun g => am S.E S.δ r₀ m g) (Gal d9.F) := by
    intro m hm
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hZf, -, hZD⟩ := count_upper hSC hLD hCC S.E S.δ S.s d9.F r₀ V m hm1 S.fd (hOm m) hp2 ok hl0 hu0 hV
      d w hd hw
    obtain ⟨n, hn1, hn2, hn3⟩ := ((Filter.eventually_all.2 fun i => hlev i m).and
      (((Filter.eventually_ge_atTop m).filter_mono hhyp).and (hFull.filter_mono hhyp))).exists
    choose zz ee hzz using hn1
    let DB := {y : G → Mx S.E m →+ ZMod (p ^ m) | Z1d p m (Gal d9.F) (fun g => am S.E S.δ r₀ m g) y ∧
      C1S d9.F (fun P => (p : Zb) ∈ P) y ∧ cut (Gal d9.F) y = y ∧
      ∀ i e, IsProj (push (Ideal.Quotient.mk _) r₀ ((Q n).φ i)) e →
        ∀ x : IntegersModPrimePow₃ S.E m, y ((Q n).φ i) (((p : IntegersModPrimePow₃ S.E m) ^ c * x) • e) = 0}
    have hsub : TorsionDualSelmerCocycles p m d9.F (fun g => am S.E S.δ r₀ m g) V (fun P => ReducedSpan S.E m (w P)) ⊆ DB :=
      fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1, fun i e he x => selmerDifferential_sub hRQ hPF S.E S.δ S.s d9.F r₀ V m hm1 S.fd
        (hOm m) p7 ok hl0 hu0 hV (Q n) n hn2 (auxDataAdmissible n) (hQφ n) d w hCB' c cz hcc z₀ hz₀ zz ee hzz y hy i e he x⟩
    have hDBfin : DB.Finite := (selmerDifferential_all_finite hSC hCC S.E S.δ S.s d9.F r₀ V m hm1 S.fd (hOm m) hp2 ok hl0 hu0
      hV).subset fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩
    have hDle : DB.ncard ≤ Cd * Nat.card (Mx S.E m) :=
      hCd m d11.gs (Q n).φ (fun i => phi_cyc (Q n) m n hn2 (auxDataAdmissible n) i) hn3
    have hSD := (Set.ncard_le_ncard hsub hDBfin).trans hDle
    have ⟨_, _, _, _, ha1, hmul, hac⟩ := modAm S.E S.δ S.s d9.F r₀ m hm1 S.fd (hOm m) hp2 ok hl0 hu0
    have := hOm m
    have := hOm ν
    exact lower_step S.E S.δ d9.F r₀ m ν Cd (by omega) (hν m) _ hZf (hZD.trans hSD) (red S.E m z)
      (mem_selmerCocycles S.E S.δ d9.F r₀ V m ha1 hmul hac d w hw hCB' z hzcut hzcoc (hzc1s m)
        (fun P hP => hzcrys P (hV.1.1 P hP).1 (hV.1.1 P hP).2))
  set M := Cd * Nat.card (Mx S.E ν)
  have hNz : ∀ m, ∃ x : Mx S.E m, ∀ g ∈ Gal d9.F,
      red S.E m (M.factorial • z) g = am S.E S.δ r₀ m g x - x := by
    intro m
    obtain ⟨j, hj1, hjM, hj⟩ := key (m + ν + 1) (by omega)
    obtain ⟨t, ht⟩ := Nat.dvd_factorial hj1 hjM
    have hmem : M.factorial • red S.E (m + ν + 1) z ∈ LocalCoboundaries (fun g => am S.E S.δ r₀ (m + ν + 1) g) (Gal d9.F) := by
      rw [ht, mul_comm, ← smul_smul]; exact AddSubgroup.nsmul_mem _ hj t
    obtain ⟨x', hx'⟩ := hmem
    obtain ⟨y, rfl⟩ := lift_ex S.E (m + ν + 1) x'
    refine ⟨y.map (Ideal.Quotient.mk _), red_level S.E S.δ r₀ d9.F m (m + ν + 1) (by omega) (M.factorial • z) y
      (fun g hg => ?_)⟩
    have := congrFun hx' g
    simp only [AddMonoidHom.mk'_apply, cut, if_pos hg] at this
    rw [this]
    refine Matrix.ext fun i j => ?_
    simp only [ArtinGalois.Sel.red, Pi.smul_apply, Matrix.map_apply, Matrix.smul_apply]
    exact map_nsmul _ _ _
  obtain ⟨x, hx⟩ := hCL p S.δ d9.F S.E r₀ (M.factorial • z) S.fd hNz
  exact conj_of_cob S.E S.δ d9.F r₀ ρ hfst k M.factorial (Nat.factorial_ne_zero M) z hzρ x
    (fun g hg => by simpa using hx g hg)
end ArtinGaloisProofs.AdjointSelmerVanishing
