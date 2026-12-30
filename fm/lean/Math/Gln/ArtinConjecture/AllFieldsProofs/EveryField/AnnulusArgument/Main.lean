import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.FrameChange
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.OrderSubalgebra
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.MarkedCharts
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.Continuity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.ConjugateInertia
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.Specialisations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal IsLocalRing

theorem charP_of_eq_zero {k : Type} [Field k] {p : ℕ} [hp : Fact p.Prime] (h : (p : k) = 0) : CharP k p := by
  have h1 : ringChar k ∣ p := (ringChar.spec k p).1 h
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp.out _ h1) with h2 | h2
  · exact absurd h2 CharP.ringChar_ne_one
  · exact ringChar.eq_iff.1 h2

theorem res1_ps {p : ℕ} [Fact p.Prime] {n : ℕ} (M : Mat n (PowerSeries (ZMod p))) :
    IsResiduallyTrivial M ↔ M.map PowerSeries.constantCoeff = 1 := by
  constructor
  · intro h; ext i k
    have := h i k
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at this
    rw [Matrix.map_apply, Matrix.one_apply]
    rw [Matrix.sub_apply, map_sub, Matrix.one_apply] at this
    split_ifs at this ⊢ <;> simp_all [sub_eq_zero]
  · intro h i k
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
    have := congrFun (congrFun h i) k
    rw [Matrix.map_apply] at this
    simp only [Matrix.sub_apply, map_sub, this, Matrix.one_apply]
    split_ifs <;> simp

theorem cong_bot {R : Type} [CommRing R] {n : ℕ} {a b : Mat n R} (h : Cong (⊥ : Submodule R (Mat n R)) a b) :
    a = b := by
  obtain ⟨e, he, rfl⟩ := h
  rw [Submodule.mem_bot] at he
  rw [he, add_zero, one_mul]

theorem cong_bot' {R : Type} [CommRing R] {n : ℕ} {a b : Mat n R}
    (h : Cong ((⊥ : Ideal R) • (⊤ : Submodule R (Mat n R))) a b) : a = b := by
  rw [Submodule.bot_smul] at h; exact cong_bot h

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n j : ℕ} {A : D.Cls}

theorem near_main (hN : ¬ p ∣ n + 1) {S₀ S : A.Level} (le : S₀ ≤ S) (full : Full n D S.1.set) (hj : 0 < j)
    {y : Fin ((n + 1) ^ 2 + 1) → Arc p n} (hy : ∀ i, IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ (y i)) (hi : Indep D y)
    {z : Sol D.K n (PadicAlgCl p)} (hz : IsParPt D S.1 z) : ∃ i, Near S.1 (y i) z := by
  classical
  obtain ⟨E, P₀, ρ, hfd, hsol, hmap, hρx, hlift, polarization_condition⟩ := hz.int
  haveI := hfd
  haveI : CharP (ResidueField (IntegerSubring₂ E)) p :=
    charP_of_eq_zero ((map_natCast (residue (IntegerSubring₂ E)) p).symm.trans ((residue_eq_zero_iff _).2 (p_mem_max E)))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (IntegerSubring₂ E)
  have hpO := p_mem_max E
  have hϖm : ϖ ∈ maximalIdeal (IntegerSubring₂ E) := (mem_maximalIdeal _).2 hϖ.not_isUnit
  have hspan' : Submodule.span (PadicAlgCl p)
      ((fun x : Mat n (IntegerSubring₂ E) => x.map Subtype.val) '' (ρ '' (D.Γ : Set (𝔾 p)))) = ⊤ := by
    rw [← hz.span]
    congr 1
    ext M
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨⟨g, D.Γ_le_K hg⟩, hg, ?_⟩
      rw [← hmap, Sol.map_x, ← hρx ⟨g, D.Γ_le_K hg⟩]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨ρ g, ⟨g, hg, rfl⟩, ?_⟩
      rw [← hmap]; simp [hρx]
  obtain ⟨ν, hν⟩ := exists_index hspan'
  set c : IntegerSubring₂ E := (p : IntegerSubring₂ E) ^ (ν + 1) with hcdef
  have hc0 : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hcm : c ∈ maximalIdeal (IntegerSubring₂ E) := Ideal.pow_mem_of_mem _ hpO _ (Nat.succ_pos ν)
  have hδ : ∀ Z : Mat n (IntegerSubring₂ E), c ^ 2 • Z ∈ Submodule.span (IntegerSubring₂ E) (ρ '' (D.Γ : Set (𝔾 p))) := fun Z => by
    rw [show c ^ 2 = (p : IntegerSubring₂ E) ^ ν * (p : IntegerSubring₂ E) ^ (ν + 2) by rw [hcdef]; ring, mul_smul]
    exact hν _
  haveI hdomB : IsDomain (Ann ϖ c) := isDomain hϖ hc0
  haveI hcnlB : CA.IsCNL (Ann ϖ c) := isCompleteNoetherianLocal_annulusRing hϖ hc0
  haveI hfinB : Finite (ResidueField (Ann ϖ c)) := finite_residue hϖ hc0
  have halg : ∀ a : IntegerSubring₂ E, algebraMap (IntegerSubring₂ E) (Ann ϖ c) a = AdjoinRoot.of (gPoly ϖ c) (PowerSeries.C a) :=
    fun a => rfl
  haveI hlocB : IsLocalHom (algebraMap (IntegerSubring₂ E) (Ann ϖ c)) := ⟨fun a ha => by
    rw [halg, isUnit_iff_chi hϖ, chi_of, PowerSeries.constantCoeff_C] at ha
    exact (residue_ne_zero_iff_isUnit a).1 ha⟩
  have hinj : Function.Injective (algebraMap (IntegerSubring₂ E) (Ann ϖ c)) := fun a b h => by
    rw [halg, halg] at h
    exact PowerSeries.C_injective (of_injective ϖ c h)
  haveI hcharB : CharZero (Ann ϖ c) := charZero_of_injective_algebraMap hinj
  let Bd : Dom E := @Dom.mk p _ E (Ann ϖ c) _ hdomB hcharB hcnlB _ hlocB hfinB hfd
  set β := bX ϖ c with hβdef
  set eB := bE ϖ c with heBdef
  have hβ : β ∈ maximalIdeal (Ann ϖ c) := (mem_max_iff hϖ hc0 β).2 (chi_annulusFirstGenerator hϖ hcm)
  have heB : eB ∈ maximalIdeal (Ann ϖ c) := (mem_max_iff hϖ hc0 eB).2 (chi_annulusSecondGenerator hϖ)
  have hrel : eB * (β + algebraMap (IntegerSubring₂ E) (Ann ϖ c) (c ^ 2)) = algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ * β := by
    rw [halg, halg]; exact annulusRing_bE_mul_relation
  have hϖB : algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ ∈ maximalIdeal (Ann ϖ c) :=
    (mem_maximalIdeal _).2 fun h => hϖ.not_isUnit (isUnit_of_map_unit _ _ h)
  have hpB : ((p : ℕ) : Ann ϖ c) ∈ Ideal.span {algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ} := by
    have hm : maximalIdeal (IntegerSubring₂ E) = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hm ▸ hpO)
    rw [Ideal.mem_span_singleton']
    exact ⟨algebraMap _ _ r, by rw [← map_mul, hr, map_natCast]⟩
  haveI hcharpB : CharP (Ann ϖ c ⧸ Ideal.span {((p : ℕ) : Ann ϖ c)}) p :=
    CharP.quotient _ p (mem_nonunits_iff.2 fun h => by
      have := (mem_maximalIdeal _).1 (show ((p : ℕ) : Ann ϖ c) ∈ maximalIdeal (Ann ϖ c) from by
        rw [← map_natCast (algebraMap (IntegerSubring₂ E) (Ann ϖ c))]
        exact (mem_maximalIdeal _).2 fun h' => (mem_maximalIdeal _).1 hpO (isUnit_of_map_unit _ _ h'))
      exact this h)
  letI : Algebra (ZMod p) (ResidueField (IntegerSubring₂ E)) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  haveI : Algebra.IsAlgebraic (ZMod p) (ResidueField (IntegerSubring₂ E)) := Algebra.IsAlgebraic.of_finite _ _
  set ι : ResidueField (IntegerSubring₂ E) →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  set ψ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p) := ι.toRingHom.comp (residue (IntegerSubring₂ E))
  have hψ : ∀ a ∈ maximalIdeal (IntegerSubring₂ E), ψ a = 0 := fun a ha => by
    simp [ψ, (residue_eq_zero_iff a).2 ha]
  set fB := fMap ϖ c ψ hψ hϖ
  haveI hfB : IsLocalHom fB := fMap_isLocalHom ψ hψ hϖ
  set bO := bMap ϖ c hϖ hcm
  have hbO : ∀ a : IntegerSubring₂ E, bO (algebraMap (IntegerSubring₂ E) (Ann ϖ c) a) = a := fun a => by
    rw [halg, bMap_of, evAt_C]
  obtain ⟨bpt, hbpt⟩ := Dom.exists_pt Bd ((IntegerSubring₂ E).subtype.comp bO) (fun a => by
    show ((bO (algebraMap (IntegerSubring₂ E) (Ann ϖ c) a) : IntegerSubring₂ E) : PadicAlgCl p) = a
    rw [hbO])
  have hm : maximalIdeal (IntegerSubring₂ E) = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hmulρ : ∀ g ∈ D.k, ∀ h ∈ D.k, ρ (g * h) = ρ g * ρ h := fun g hg h hh => hlift.mul ⟨g, hg⟩ ⟨h, hh⟩
  have hresρ : ∀ g ∈ D.k, (ρ g).map (residue (IntegerSubring₂ E)) = 1 := fun g hg => (res1_iff _).1 (hlift.res ⟨g, hg⟩)
  have hρ1 : ρ 1 = 1 := one_of_idem (hresρ 1 (one_mem _)) (by rw [← hmulρ 1 (one_mem _) 1 (one_mem _), mul_one])
  have hρϖ : ∀ g ∈ D.k, EntIn (Ideal.span {ϖ}) (ρ g - 1) := fun g hg => hm ▸ (entIn_max_iff _).2 (hresρ g hg)
  have hΓk : ∀ g ∈ D.Γ, g ∈ D.k := fun g hg => D.K_le_k (D.Γ_le_K hg)
  have hresY : ∀ i, ∀ g ∈ D.k, (y i g).map PowerSeries.constantCoeff = 1 :=
    fun i g hg => (res1_ps _).1 ((hy i).res g hg)
  have hmulY : ∀ i, ∀ g ∈ D.k, ∀ h ∈ D.k, y i (g * h) = y i g * y i h :=
    fun i g hg h hh => cong_bot' ((hy i).mul g hg h hh)
  obtain ⟨i, hspan⟩ := span_x (O := IntegerSubring₂ E) (B := Ann ϖ c) hβ D.Γ ρ (fun i g => y i g)
    (fun i g hg => hresY i g (hΓk g hg)) hi hρ1 hN
  refine ⟨i, ?_⟩
  set yy := y i with hyy
  set ρB : 𝔾 p → Mat n (Ann ϖ c) := fun g => (ρ g).map (algebraMap (IntegerSubring₂ E) (Ann ϖ c)) with hρBdef
  set xB : 𝔾 p → Mat n (Ann ϖ c) := fun g => xM hβ (ρ g) (yy g) with hxBdef
  have hmulΓ : ∀ g ∈ D.Γ, ∀ h ∈ D.Γ, ρ (g * h) = ρ g * ρ h := fun g hg h hh => hmulρ g (hΓk g hg) h (hΓk h hh)
  set 𝒜 := OrderSubalgebra D.Γ ρ β hmulΓ hρ1
  set 𝔟 : Ideal (Ann ϖ c) := Ideal.span {eB}
  set yUnr : Place p → Prop := fun w => ∀ h ∈ D.F, ∀ σ ∈ (h • w).I, σ ∈ D.k → yy σ = 1
  set 𝔠 : Place p → Ideal (Ann ϖ c) := fun w =>
    if yUnr w then Ideal.span {algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ, eB} else maximalIdeal (Ann ϖ c)
  have hspanle : Ideal.span {algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ, eB} ≤ maximalIdeal (Ann ϖ c) := by
    rw [Ideal.span_le]; rintro _ (rfl | rfl); exacts [hϖB, heB]
  have h𝔠 : ∀ w, 𝔟 ≤ 𝔠 w ∧ 𝔠 w ≠ ⊤ ∧ ∀ g ∈ D.F, 𝔠 (g • w) = 𝔠 w := by
    intro w
    refine ⟨?_, ?_, fun g hg => ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      by_cases hw : yUnr w
      · simp only [𝔠, if_pos hw]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      · simp only [𝔠, if_neg hw]; exact heB
    · by_cases hw : yUnr w
      · simp only [𝔠, if_pos hw]; exact ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hspanle
      · simp only [𝔠, if_neg hw]; exact (maximalIdeal.isMaximal _).ne_top
    · have hiff : yUnr (g • w) ↔ yUnr w := by
        constructor
        · intro h h' hh' σ hσ hσk
          have := h (h' * g⁻¹) (D.F.toSubgroup.mul_mem hh' (D.F.toSubgroup.inv_mem hg)) σ
            (by rwa [smul_smul, inv_mul_cancel_right]) hσk
          exact this
        · intro h h' hh' σ hσ hσk
          exact h (h' * g) (D.F.toSubgroup.mul_mem hh' hg) σ (by rwa [← smul_smul]) hσk
      simp only [𝔠, hiff]
  have hcc : complexConjugation p * complexConjugation p = 1 := complexConjugation_sq₂
  have hcF : complexConjugation p ∈ D.F := D.c_mem
  have hΓconj : ∀ g ∈ D.F, ∀ h ∈ D.Γ, g * h * g⁻¹ ∈ D.Γ := fun g hg h hh => D.galois_Γ.conj_mem g hg h hh
  have hkF : ∀ g ∈ D.k, g ∈ D.F := fun g hg => D.k_le_F hg
  have hρinv : ∀ g ∈ D.k, ρ g * ρ g⁻¹ = 1 := fun g hg => by
    rw [← hmulρ g hg _ (inv_mem hg), mul_inv_cancel, hρ1]
  have hρinv' : ∀ g ∈ D.k, ρ g⁻¹ * ρ g = 1 := fun g hg => by
    rw [← hmulρ _ (inv_mem hg) g hg, inv_mul_cancel, hρ1]
  have hρBinv : ∀ g ∈ D.k, (ρB g)⁻¹ = ρB g⁻¹ := fun g hg => by
    apply Matrix.inv_eq_right_inv
    simp only [ρB]; rw [← Matrix.map_mul, hρinv g hg, Matrix.map_one _ (map_zero _) (map_one _)]
  have hmemA : ∀ a, a ∈ 𝒜 ↔ a ∈ OrderSubmodule (D.Γ : Set (𝔾 p)) ρ β := fun a => Iff.rfl
  have hOrder : IsOrder D 𝒜 ρB xB := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨s, hs, hsp⟩ := exists_span_eq_orderSubmodule (O := IntegerSubring₂ E) (B := Ann ϖ c) (D.Γ : Set (𝔾 p)) ρ β
      exact ⟨s, hs, by rw [hsp, orderSubalgebra_toSubmodule]⟩
    · intro a ha
      rw [hmemA] at ha ⊢
      refine transpose_mem_orderSubmodule _ ρ β (fun g hg => ?_) ha
      have hgk := hΓk g hg
      have hcgc : complexConjugation p * g * complexConjugation p ∈ D.Γ := by
        have := hΓconj _ hcF g hg
        rwa [show (complexConjugation p)⁻¹ = complexConjugation p from inv_eq_of_mul_eq_one_right hcc] at this
      refine ⟨(complexConjugation p * g * complexConjugation p)⁻¹, inv_mem hcgc, ?_⟩
      have hk' := hΓk _ hcgc
      calc (ρ g).transpose = (ρ (complexConjugation p * g * complexConjugation p)⁻¹ * ρ (complexConjugation p * g * complexConjugation p)) * (ρ g).transpose := by
            rw [hρinv' _ hk', one_mul]
        _ = ρ (complexConjugation p * g * complexConjugation p)⁻¹ := by rw [mul_assoc, polarization_condition g hgk, mul_one]
    · intro g hg a ha
      rw [hmemA] at ha ⊢
      refine conj_mem_orderSubmodule _ ρ β _ _ (fun h hh => ⟨g * h * g⁻¹, hΓconj g (hkF g hg) h hh, ?_⟩) ha
      simp only [ρB]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hmulρ _ (mul_mem hg (hΓk h hh)) _ (inv_mem hg), hmulρ g hg h (hΓk h hh)]
    · intro g hg
      rw [hmemA]
      have e : xB g * ρB g⁻¹ = 1 + (yB hβ (yy g) - 1) * ρB g⁻¹ := by
        simp only [xB, xM, ρB]
        rw [add_sub_assoc, add_mul, ← Matrix.map_mul, hρinv g hg, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [e]
      exact Submodule.add_mem _ (one_mem_orderSubmodule _ ρ β hρ1)
        (Submodule.mem_sup_right (mem_beta_top ((matrixLift_sub_one_mem hβ (hresY i g hg)).mul_right _)))
    · rw [orderSubalgebra_toSubmodule]; exact hspan
    · intro w hw g hgw hgk
      simp only [xB, xM, ρB]
      rw [show yy g = 1 from (hy i).wild w hw g hgw hgk, matrixLift_one, add_sub_cancel_right]
  have hϖ𝔠 : ∀ w, algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ ∈ 𝔠 w := fun w => by
    by_cases hw : yUnr w
    · simp only [𝔠, if_pos hw]; exact Ideal.subset_span (Set.mem_insert _ _)
    · simp only [𝔠, if_neg hw]; exact hϖB
  have hmap𝔠 : ∀ w (a : IntegerSubring₂ E), a ∈ maximalIdeal (IntegerSubring₂ E) → algebraMap (IntegerSubring₂ E) (Ann ϖ c) a ∈ 𝔠 w := by
    intro w a ha
    rw [hm] at ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]; exact Ideal.mul_mem_left _ _ (hϖ𝔠 w)
  have hliftB := IsLift.map hlift (algebraMap (IntegerSubring₂ E) (Ann ϖ c)) hlocB
  have hpS : pPlaces p ⊆ S.1.set := S.1.isLevel.pPlaces_subset
  have hunrρ : ∀ w ∉ S.1.set, ∀ g ∈ w.I, g ∈ D.k → ρ g = 1 := by
    intro w hw g hg hgk
    refine unr_k ρ hmulρ hρ1 hresρ (fun h => hw (hpS h)) (fun g' hg' hg'K => ?_) hg hgk
    rw [hρx ⟨g', hg'K⟩]
    exact hsol.unr ⟨g', hg'K⟩ ⟨w, hw, hg'⟩
  have hchartρ : ∀ q : Marked p, q.w ∈ S.1.set → q.IsOver D.k →
      ∃ Q : Polynomial (IntegerSubring₂ E), (∀ l, Q.coeff l ∈ maximalIdeal (IntegerSubring₂ E)) ∧
        ρ q.τ - 1 = Polynomial.aeval (ρ q.φ) Q := fun q hq ho =>
    (mem_smul_adjoin_iff _ _ _).1 (rho_chart S P₀ hsol ρ hρx hlift q hq ho)
  have hParC : IsPar D S.1.set 𝔠 ⊥ ρB := by
    refine ⟨hliftB.cont, fun g hg => hliftB.res ⟨g, hg⟩, fun g hg h hh => ⟨0, Submodule.zero_mem _, ?_⟩,
      fun g hg => ⟨0, Submodule.zero_mem _, ?_⟩, fun w hw g hg hgk => ⟨0, Submodule.zero_mem _, ?_⟩,
      fun q hq ho => ?_⟩
    · simp only [ρB, add_zero, one_mul]; rw [hmulρ g hg h hh, Matrix.map_mul]
    · simp only [ρB, add_zero, one_mul]
      rw [← Matrix.transpose_map, ← Matrix.map_mul, polarization_condition g hg, Matrix.map_one _ (map_zero _) (map_one _)]
    · simp only [ρB, add_zero, one_mul]
      rw [hunrρ w hw g hg hgk, Matrix.map_one _ (map_zero _) (map_one _)]
    · obtain ⟨Q, hQ, eQ⟩ := hchartρ q hq ho
      refine ⟨Polynomial.aeval (ρB q.φ) (Q.map (algebraMap (IntegerSubring₂ E) (Ann ϖ c))), ?_, 0, Submodule.zero_mem _, ?_⟩
      · exact (mem_smul_adjoin_iff _ _ _).2 ⟨_, fun l => by rw [Polynomial.coeff_map]; exact hmap𝔠 _ _ (hQ l), rfl⟩
      · rw [add_zero, one_mul]
        simp only [ρB]
        rw [← map_aeval_mat, ← eQ]
        ext a b; simp [Matrix.one_apply]
  have hJ : ∀ M' : Mat n (Ann ϖ c), EntIn (Ideal.span {algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ * β}) M' →
      M' ∈ 𝔟 • 𝒜.toSubmodule := fun M' h => by
    rw [orderSubalgebra_toSubmodule]; exact ent_mem_J (D.Γ : Set (𝔾 p)) ρ hrel hδ h
  have hϖβm : Ideal.span {algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ * β} ≤ maximalIdeal (Ann ϖ c) := by
    rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.mul_mem_right _ _ hϖB
  have hβm : Ideal.span {β} ≤ maximalIdeal (Ann ϖ c) := by
    rw [Ideal.span_singleton_le_iff_mem]; exact hβ
  have hϖm' : Ideal.span {algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ} ≤ maximalIdeal (Ann ϖ c) := by
    rw [Ideal.span_singleton_le_iff_mem]; exact hϖB
  have hρBm : ∀ g ∈ D.k, EntIn (Ideal.span {algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ}) (ρB g - 1) := fun g hg => by
    have := EntIn.map (B := Ann ϖ c) (hρϖ g hg)
    rw [span_map] at this
    intro a b; have h := this a b
    simpa [ρB, Matrix.one_apply, apply_ite (algebraMap (IntegerSubring₂ E) (Ann ϖ c))] using h
  have hxres : ∀ g ∈ D.k, (xB g).map (residue (Ann ϖ c)) = 1 := fun g hg => by
    rw [← entIn_max_iff]
    have e : xB g - 1 = (ρB g - 1) + (yB hβ (yy g) - 1) := by simp only [xB, xM, ρB]; abel
    rw [e]
    exact ((hρBm g hg).mono hϖm').add ((matrixLift_sub_one_mem hβ (hresY i g hg)).mono hβm)
  have hdet : ∀ M' : Mat n (Ann ϖ c), M'.map (residue (Ann ϖ c)) = 1 → IsUnit M'.det := fun M' h =>
    isUnit_det_of_map (c := 1) one_ne_zero (by rw [h, one_smul])
  have hckF : ∀ g ∈ D.k, complexConjugation p * g * complexConjugation p ∈ D.k := fun g hg => by
    have := D.galois_k.conj_mem _ hcF g hg
    rwa [show (complexConjugation p)⁻¹ = complexConjugation p from inv_eq_of_mul_eq_one_right hcc] at this
  have hS₀S : ∀ w, w ∈ S₀.1.set → w ∈ S.1.set := fun w hw => le hw
  have hIsDworkParameterAnyRank : IsPar D S.1.set 𝔠 (𝔟 • 𝒜.toSubmodule) xB := by
    refine ⟨?_, fun g hg => (res1_iff _).2 (hxres g hg), fun g hg h hh => ?_, fun g hg => ?_,
      fun w hw g hg hgk => ?_, fun q hq ho => ?_⟩
    · have h1 := (hliftB.cont.add (isCont_lift (p := p) hβ (hy i).cont)).add
        (IsCont.const (T := D.k.toSubgroup) (A := Ann ϖ c) (-(1 : Mat n (Ann ϖ c))))
      convert h1 using 2 with g
      simp only [xB, xM, ρB, yB, sub_eq_add_neg]
      rfl
    · refine cong_of_ent hJ ?_ ?_
      · have := approximate_solution_mul_sub_entries_mem (p := p) hβ hpB (hρϖ g hg) (hρϖ h hh) (hmulY i g hg h hh) (hresY i g hg) (hresY i h hh)
          (hresY i _ (mul_mem hg hh))
        simpa only [xB, ← hmulρ g hg h hh] using this
      · rw [Matrix.det_mul]
        exact (hdet _ (hxres g hg)).mul (hdet _ (hxres h hh))
    · refine cong_of_ent hJ ?_ (by simp)
      have hk' := hckF g hg
      have := approxSolution_mul_transpose_mod (p := p) hβ hpB (hρϖ _ hk') (hρϖ g hg) (polarization_condition g hg) (cong_bot' ((hy i).pol g hg))
        (hresY i _ hk') (hresY i g hg)
      simpa only [xB] using this
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      have h1 : ρ g = 1 := hunrρ w hw g hg hgk
      have h2 : yy g = 1 := cong_bot' ((hy i).unr w (fun h => hw (hS₀S w h)) g hg hgk)
      simp only [xB, xM, h1, h2, matrixLift_one, Matrix.map_one _ (map_zero _) (map_one _), add_zero, one_mul,
        add_sub_cancel_right]
    · have hτk : q.τ ∈ D.k := ho.isTau.1.2
      have hφk : q.φ ∈ D.k := ho.isFrob.mem
      obtain ⟨Qr, hQr, er⟩ := hchartρ q hq ho
      have hQr' : ∀ l, Qr.coeff l ∈ Ideal.span {ϖ} := fun l => hm ▸ hQr l
      have hlift0 : liftPowerSeriesCoeffwise (0 : PowerSeries (ZMod p)) = (0 : PowerSeries (Ann ϖ c)) := by
        ext m; simp [coeff_coeffLift]
      obtain ⟨Qy, hQy0, ey, hQyI⟩ : ∃ Qy : Polynomial (PowerSeries (ZMod p)),
          (∀ l, PowerSeries.constantCoeff (Qy.coeff l) = 0) ∧ yy q.τ - 1 = Polynomial.aeval (yy q.φ) Qy ∧
          ∀ l, evAt β hβ (liftPowerSeriesCoeffwise (Qy.coeff l)) ∈ 𝔠 q.w := by
        have hzero : yy q.τ = 1 → ∃ Qy : Polynomial (PowerSeries (ZMod p)),
            (∀ l, PowerSeries.constantCoeff (Qy.coeff l) = 0) ∧ yy q.τ - 1 = Polynomial.aeval (yy q.φ) Qy ∧
            ∀ l, evAt β hβ (liftPowerSeriesCoeffwise (Qy.coeff l)) ∈ 𝔠 q.w := fun h1 =>
          ⟨0, fun l => by simp, by rw [h1, sub_self, map_zero],
            fun l => by rw [Polynomial.coeff_zero, hlift0, map_zero]; exact Submodule.zero_mem _⟩
        by_cases hu : yUnr q.w
        · exact hzero (hu 1 (one_mem _) q.τ (by rw [one_smul]; exact ho.isTau.1.1) hτk)
        · by_cases h0 : q.w ∈ S₀.1.set
          · obtain ⟨e, he, hce⟩ := (hy i).chart q h0 ho
            have hτe := cong_bot' hce
            obtain ⟨Qy, hQy, rfl⟩ := (mem_smul_adjoin_iff _ _ _).1 he
            have hcc0 : ∀ l, PowerSeries.constantCoeff (Qy.coeff l) = 0 := fun l => by
              rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
              exact PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (hQy l)) 0 hj
            refine ⟨Qy, hcc0, sub_eq_iff_eq_add'.2 hτe, fun l => ?_⟩
            simp only [𝔠, if_neg hu]
            have h1 := evAt_sub_const_mem hβ (liftPowerSeriesCoeffwise (B := Ann ϖ c) (Qy.coeff l))
            rw [constantCoeff_coeffLift, hcc0, ZMod.val_zero, Nat.cast_zero, sub_zero] at h1
            exact hβm h1
          · exact hzero (cong_bot' ((hy i).unr q.w h0 q.τ ho.isTau.1.1 hτk))
      obtain ⟨Q, hQ, hent⟩ := approxSolution_polynomial_chart (p := p) hβ hpB (I := 𝔠 q.w) (hϖ𝔠 _) Qr hQr' er (hρϖ q.φ hφk) Qy hQy0
        ey hQyI (hresY i _ hτk) (hresY i _ hφk)
      refine ⟨Polynomial.aeval (xB q.φ) Q, (mem_smul_adjoin_iff _ _ _).2 ⟨Q, hQ, rfl⟩, cong_of_ent hJ hent ?_⟩
      apply hdet
      rw [← entIn_max_iff]
      have e2 : (1 + Polynomial.aeval (xB q.φ) Q) - 1 =
          (xB q.τ - 1) - (xB q.τ - (1 + Polynomial.aeval (xB q.φ) Q)) := by abel
      rw [e2]
      exact ((entIn_max_iff _).2 (hxres _ hτk)).sub (hent.mono hϖβm)
  have hpunit : ¬ IsUnit ((p : ℕ) : Ann ϖ c) := fun h => by
    rw [← map_natCast (algebraMap (IntegerSubring₂ E) (Ann ϖ c))] at h
    exact (mem_maximalIdeal _).1 hpO (isUnit_of_map_unit _ _ h)
  obtain ⟨x', hx'par, hx'cong, hx'frame⟩ := full (Ann ϖ c) hpunit 𝒜 𝔟 𝔠 ρB xB h𝔠 hOrder hParC hIsDworkParameterAnyRank
  have hx'mul : ∀ g ∈ D.k, ∀ h ∈ D.k, x' (g * h) = x' g * x' h := fun g hg h hh => cong_bot (hx'par.mul g hg h hh)
  have hx'res : ∀ g ∈ D.k, (x' g).map (residue (Ann ϖ c)) = 1 := fun g hg => (res1_iff _).1 (hx'par.res g hg)
  have hx'1 : x' 1 = 1 := one_of_idem (hx'res 1 (one_mem _)) (by rw [← hx'mul 1 (one_mem _) 1 (one_mem _), mul_one])
  have hJf : ∀ M' ∈ 𝔟 • 𝒜.toSubmodule, M'.map fB = 0 := fun M' hM' => map_kill fB (fMap_annulusSecondGenerator ψ hψ hϖ) _ hM'
  have hJb : ∀ M' ∈ 𝔟 • 𝒜.toSubmodule, M'.map bO = 0 := fun M' hM' => map_kill bO (bMap_annulusSecondGenerator hϖ hcm) _ hM'
  have hρf : ∀ g ∈ D.k, (ρB g).map fB = 1 := fun g hg => by
    refine Matrix.ext fun a b => ?_
    have h1 := congrFun (congrFun (hresρ g hg) a) b
    simp only [Matrix.map_apply] at h1
    simp only [Matrix.map_apply, ρB, halg, fB, fMap_of, PowerSeries.map_C]
    rw [show ψ (ρ g a b) = ι (residue (IntegerSubring₂ E) (ρ g a b)) from rfl, h1, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hyf : ∀ g ∈ D.k, (yB hβ (yy g)).map fB =
      (yy g).map (PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) := fun g hg => by
    refine Matrix.ext fun a b => ?_
    simp only [yB, Matrix.map_apply]
    exact fMap_liftedPowerSeries hϖ hc0 hcm ψ hψ _ hβ
  have hx'f : ∀ g ∈ D.k, (x' g).map fB =
      (yy g).map (PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) := fun g hg => by
    obtain ⟨e, he, hxe⟩ := hx'cong g hg
    rw [hxe]
    change fB.mapMatrix ((1 + e) * xB g) = _
    rw [map_mul, map_add, map_one, RingHom.mapMatrix_apply, hJf e he, add_zero, one_mul, RingHom.mapMatrix_apply]
    simp only [xB, xM]
    rw [show (ρB g + yB hβ (yy g) - 1).map fB = (ρB g).map fB + (yB hβ (yy g)).map fB - 1 by
      change fB.mapMatrix _ = _; rw [map_sub, map_add, map_one]; rfl, hρf g hg, hyf g hg, add_sub_cancel_left]
  have hρb : ∀ g, (ρB g).map bO = ρ g := fun g => by
    refine Matrix.ext fun a b => ?_; simp only [Matrix.map_apply, ρB, hbO]
  have hyb : ∀ g ∈ D.k, (yB hβ (yy g)).map bO = 1 := fun g hg => by
    refine Matrix.ext fun a b => ?_
    have h0 := congrFun (congrFun (hresY i g hg) a) b
    simp only [Matrix.map_apply, Matrix.one_apply] at h0
    simp only [yB, Matrix.map_apply]
    rw [bMap_evAt hϖ hc0 hcm _ hβ, constantCoeff_coeffLift, h0, Matrix.one_apply]
    split_ifs <;> simp [ZMod.val_one, ← halg, hbO]
  have hx'b : ∀ g ∈ D.k, (x' g).map bO = ρ g := fun g hg => by
    obtain ⟨e, he, hxe⟩ := hx'cong g hg
    rw [hxe]
    change bO.mapMatrix ((1 + e) * xB g) = _
    rw [map_mul, map_add, map_one, RingHom.mapMatrix_apply, hJb e he, add_zero, one_mul, RingHom.mapMatrix_apply]
    simp only [xB, xM]
    rw [show (ρB g + yB hβ (yy g) - 1).map bO = (ρB g).map bO + (yB hβ (yy g)).map bO - 1 by
      change bO.mapMatrix _ = _; rw [map_sub, map_add, map_one]; rfl, hρb g, hyb g hg, add_sub_cancel_right]
  have hx'inv : ∀ g ∈ D.k, x' g⁻¹ * x' g = 1 := fun g hg => by
    rw [← hx'mul _ (inv_mem hg) g hg, inv_mul_cancel, hx'1]
  have hρBinv' : ∀ g ∈ D.k, ρB g⁻¹ * ρB g = 1 := fun g hg => by
    simp only [ρB]; rw [← Matrix.map_mul, hρinv' g hg, Matrix.map_one _ (map_zero _) (map_one _)]
  have hρBres : ∀ g ∈ D.k, (ρB g).map (residue (Ann ϖ c)) = 1 := fun g hg => (res1_iff _).1 (hliftB.res ⟨g, hg⟩)
  have hJres : ∀ M' ∈ 𝔟 • 𝒜.toSubmodule, M'.map (residue (Ann ϖ c)) = 0 := fun M' hM' =>
    map_kill _ ((residue_eq_zero_iff _).2 heB) _ hM'
  have hmark : ∀ v : RankInduction₂.TamePrime D.K, v.1 ∈ S.1.primes →
      Marked.IsOver ⟨v.1.place, (tau v.1 : 𝔾 p), (frob v.1 : 𝔾 p)⟩ D.k ∧ v.1.place ∈ A.set := by
    intro v hv
    have hvS : v.1.place ∈ S.1 := (Fld.Lev.mem_primes _).1 hv
    have hwA : v.1.place ∈ A.set := (S.2.mem _ hvS).resolve_left v.2
    have huD : v.1.place.D ≤ D.Γ := A.split _ hwA
    have huK : v.1.place.D ≤ D.K.G := huD.trans D.Γ_le_K
    have hdeep : Deep v.1 := ⟨A.moving _ hwA, fun x hx => MonoidHom.mem_ker.2 (D.mem_Γ.1 (huD hx.1)).2⟩
    have hmk := (Deep.marked hdeep).toIsOver
    have hsplit : v.1.place.Split D.k D.K.G := fun x hx => huK hx.1
    refine ⟨⟨hmk.moving, ⟨⟨hmk.isTau.1.1, D.K_le_k hmk.isTau.1.2⟩, fun σ hσ =>
      hmk.isTau.2 σ ⟨hσ.1, huK (v.1.place.I_le_D hσ.1)⟩⟩, (hsplit.isFrob_iff D.K_le_k).1 hmk.isFrob⟩, hwA⟩
  have hηex : ∀ v : RankInduction₂.TamePrime D.K, v.1 ∈ S.1.primes → ∃ η : Fin (n + 1) → Ann ϖ c, (∀ k, η k ∈ 𝔠 v.1.place) ∧
      x' (tau v.1) = 1 + ∑ k, η k • (x' (frob v.1) - 1) ^ k.1 := by
    intro v hv
    obtain ⟨ho, -⟩ := hmark v hv
    obtain ⟨e, he, hce⟩ := hx'par.chart _ ((Fld.Lev.mem_primes _).1 hv) ho
    have h1 := cong_bot hce
    obtain ⟨Q, hQ, rfl⟩ := (mem_smul_adjoin_iff _ _ _).1 he
    obtain ⟨η, hη, eη⟩ := exists_chart _ (x' (frob v.1)) Q hQ
    exact ⟨η, hη, by rw [show x' (tau v.1) = _ from h1, eη]⟩
  have hjex : ∀ v : RankInduction₂.WildPrime D.K, ∃ J : Mat n (Ann ϖ c), J.map (residue (Ann ϖ c)) = 1 ∧ J.map bO = 1 ∧
      ∀ g : Dec v.1, x' g * J = J * ρB g := by
    intro v
    obtain ⟨γ, hγ, e, he, hfr⟩ := hx'frame v.1.place v.2
    have hxi := hx'inv γ hγ
    have hρi := hρBinv' γ hγ
    refine ⟨x' γ⁻¹ * (1 + e) * ρB γ, ?_, ?_, fun g => ?_⟩
    · change (residue (Ann ϖ c)).mapMatrix _ = 1
      rw [map_mul, map_mul, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, hx'res _ (inv_mem hγ), hJres e he, hρBres γ hγ]; simp
    · change bO.mapMatrix _ = 1
      rw [map_mul, map_mul, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, hx'b _ (inv_mem hγ), hJb e he, hρb, add_zero, mul_one, hρinv' γ hγ]
    · have hg1 : (g : 𝔾 p) ∈ v.1.place.D := g.2
      have hgk : (g : 𝔾 p) ∈ D.k := D.K_le_k g.1.2
      have h1 : γ * g * γ⁻¹ ∈ (γ • v.1.place).D := by
        rw [Place.mem_D_smul]; simpa [mul_assoc] using hg1
      have h2 : γ * g * γ⁻¹ ∈ D.k := mul_mem (mul_mem hγ hgk) (inv_mem hγ)
      have hf := hfr _ h1 h2
      rw [hx'mul _ (mul_mem hγ hgk) _ (inv_mem hγ), hx'mul _ hγ _ hgk] at hf
      rw [show ρB (γ * g * γ⁻¹) = ρB γ * ρB g * ρB γ⁻¹ by
        simp only [ρB]; rw [hmulρ _ (mul_mem hγ hgk) _ (inv_mem hγ), hmulρ _ hγ _ hgk, Matrix.map_mul,
          Matrix.map_mul]] at hf
      calc x' g * (x' γ⁻¹ * (1 + e) * ρB γ)
          = (x' γ⁻¹ * x' γ) * x' g * x' γ⁻¹ * (1 + e) * ρB γ := by rw [hxi]; noncomm_ring
        _ = x' γ⁻¹ * (x' γ * x' g * x' γ⁻¹ * (1 + e)) * ρB γ := by noncomm_ring
        _ = x' γ⁻¹ * ((1 + e) * (ρB γ * ρB g * ρB γ⁻¹)) * ρB γ := by rw [hf]
        _ = x' γ⁻¹ * (1 + e) * ρB γ * ρB g * (ρB γ⁻¹ * ρB γ) := by noncomm_ring
        _ = x' γ⁻¹ * (1 + e) * ρB γ * ρB g := by rw [hρi, mul_one]
  choose J hJr hJbo hJfr using hjex
  let ηf : RankInduction₂.TamePrime D.K → Fin (n + 1) → Ann ϖ c := fun v => if h : v.1 ∈ S.1.primes then (hηex v h).choose else 0
  let P : Sol D.K n (Ann ϖ c) := ⟨fun g => x' g, ηf, J, fun v g => ρB g⟩
  have hKk : ∀ g : D.K.G, (g : 𝔾 p) ∈ D.k := fun g => D.K_le_k g.2
  have hincl : Continuous fun g : D.K.G => (⟨g, hKk g⟩ : D.k.toSubgroup) :=
    continuous_subtype_val.subtype_mk _
  have hηm : ∀ v : RankInduction₂.TamePrime D.K, ∀ k, ηf v k ∈ maximalIdeal (Ann ϖ c) := by
    intro v k
    by_cases hv : v.1 ∈ S.1.primes
    · simp only [ηf, dif_pos hv]
      have := (hηex v hv).choose_spec.1 k
      by_cases hu : yUnr v.1.place
      · simp only [𝔠, if_pos hu] at this; exact hspanle this
      · simp only [𝔠, if_neg hu] at this; exact this
    · simp only [ηf, dif_neg hv]; exact Submodule.zero_mem _
  have hsolP : IsSol S.1 P := by
    refine ⟨⟨fun g h => hx'mul _ (hKk g) _ (hKk h), ?_, fun g => hx'par.res _ (hKk g)⟩,
      fun v => ⟨fun g h => ?_, ?_, fun g => hliftB.res ⟨_, hKk g.1⟩⟩, fun g hg => ?_, fun v => ?_,
      fun v k => (mem_maximalIdeal _).1 (hηm v k), fun v hv => ?_, fun v => (res1_iff _).2 (hJr v),
      fun v g => hJfr v g⟩
    · exact isCont_comp hx'par.cont hincl
    · simp only [P, ρB]
      rw [show ((g * h : Dec v.1) : 𝔾 p) = (g : 𝔾 p) * h from rfl, hmulρ _ (hKk g.1) _ (hKk h.1), Matrix.map_mul]
    · exact isCont_comp hliftB.cont (φ := fun g : Dec v.1 => (⟨(g : 𝔾 p), hKk g.1⟩ : D.k.toSubgroup))
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    · obtain ⟨w, hw, hgw⟩ := hg
      exact cong_bot (hx'par.unr w hw _ hgw (hKk g))
    · by_cases hv : v.1 ∈ S.1.primes
      · simp only [P, ηf, dif_pos hv]; exact (hηex v hv).choose_spec.2
      · simp only [P, ηf, dif_neg hv, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
        have hτI : ((tau v.1 : D.K.G) : 𝔾 p) ∈ v.1.place.I := (isTau_tau v.2).1.1.1
        have hvS : v.1.place ∉ S.1.set := fun h => hv ((Fld.Lev.mem_primes _).2 h)
        exact cong_bot (hx'par.unr _ hvS _ hτI (hKk _))
    · exact dif_neg hv
  set Q := P.map bpt.f with hQdef
  have hbf : ∀ a : Ann ϖ c, bpt.f a = ((bO a : IntegerSubring₂ E) : PadicAlgCl p) := fun a => by rw [hbpt]; rfl
  have hmapb : ∀ M' : Mat n (Ann ϖ c), M'.map bpt.f = (M'.map bO).map Subtype.val := fun M' => by
    refine Matrix.ext fun a b => ?_; simp only [Matrix.map_apply, hbf]
  have hnear : Near S.1 yy Q := by
    refine ⟨E, Bd, P, bpt, hsolP, rfl, fun v g a b => ⟨ρ g a b, rfl⟩, fB, hfB, fun g => hx'f g (hKk g), ?_⟩
    intro v hτ k
    by_cases hv : v.1 ∈ S.1.primes
    · show fB (ηf v k) = 0
      simp only [ηf, dif_pos hv]
      have hmem := (hηex v hv).choose_spec.1 k
      obtain ⟨ho, hwA⟩ := hmark v hv
      have huD : v.1.place.D ≤ D.Γ := A.split _ hwA
      have hu : yUnr v.1.place := y_orbit (hy i) ho.moving huD (isTau_tau v.2).1.1.1
        ((isTau_tau v.2).2 (v.1.place.I_le_D.trans (huD.trans D.Γ_le_K))) hτ
      simp only [𝔠, if_pos hu] at hmem
      have hker : Ideal.span {algebraMap (IntegerSubring₂ E) (Ann ϖ c) ϖ, eB} ≤ RingHom.ker fB := by
        rw [Ideal.span_le]; rintro _ (rfl | rfl)
        · rw [SetLike.mem_coe, RingHom.mem_ker, halg]
          simp only [fB, fMap_of, PowerSeries.map_C, hψ ϖ hϖm, map_zero]
        · exact fMap_annulusSecondGenerator ψ hψ hϖ
      exact hker hmem
    · show fB (ηf v k) = 0
      simp only [ηf, dif_neg hv, Pi.zero_apply, map_zero]
  have hzx : ∀ g : D.K.G, z.x g = (ρ g).map Subtype.val := fun g => by rw [← hmap, Sol.map_x, hρx g]
  have hQx : Q.x = z.x := funext fun g => by
    show (x' g).map bpt.f = z.x g
    rw [hmapb, hx'b _ (hKk g), hzx]
  have hQj : ∀ v, Q.j v = 1 := fun v => by
    show (J v).map bpt.f = 1
    rw [hmapb, hJbo v]
    refine Matrix.ext fun a b => ?_; simp [Matrix.one_apply]; split_ifs <;> simp
  have hQη : Q.η = z.η := by
    funext v
    by_cases hv : v.1 ∈ S.1.primes
    · have hA : z.x (tau v.1) = 1 + ∑ k, bpt.f (ηf v k) • (z.x (frob v.1) - 1) ^ k.1 := by
        have h1 := congrArg (fun M' => M'.map bpt.f) (hηex v hv).choose_spec.2
        rw [map_chart] at h1
        rw [← hQx]
        simp only [ηf, dif_pos hv]
        exact h1
      have hB : z.x (tau v.1) = 1 + ∑ k, z.η v k • (z.x (frob v.1) - 1) ^ k.1 := by
        have h1 := congrArg (fun M' => M'.map (IntegerSubring₂ E).subtype) (hsol.chart v)
        rw [map_chart] at h1
        rw [← hmap]
        exact h1
      have := chart_unique (z.x (frob v.1)) (hz.sep v.1 hv v.2) _ _ (add_left_cancel (hA.symm.trans hB))
      exact this
    · have h0 : z.η v = 0 := by
        rw [← hmap]; funext k; simp [Sol.map_η, hsol.η_zero v hv]
      rw [h0]
      show (fun k => bpt.f (ηf v k)) = 0
      funext k; simp [ηf, dif_neg hv]
  have hγ : ∀ (v : RankInduction₂.WildPrime D.K) (a b : Fin (n + 1)), ‖(z.j v - 1) a b‖ < 1 := by
    intro v a b
    have h1 := hsol.j_res v a b
    rw [IntegerSubring₂.not_isUnit] at h1
    have e1 : ((P₀.map Subtype.val).j v - 1) a b = (((P₀.j v - 1) a b : IntegerSubring₂ E) : PadicAlgCl p) := by
      simp only [Sol.map_j, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [← hmap, e1]
    exact h1
  have hce : ∀ (v : RankInduction₂.WildPrime D.K) (g : Dec v.1), Q.c v g * z.j v = z.j v * z.c v g := by
    intro v g
    have h1 := congrArg (fun M' => M'.map (IntegerSubring₂ E).subtype) (hsol.frame v g)
    simp only [Matrix.map_mul] at h1
    have hc : Q.c v g = z.x g := by
      show (ρB g).map bpt.f = z.x g
      rw [hmapb, hρb, hzx]
    rw [hc, ← hmap]
    simpa [hρx] using h1
  have hfin := Near.conj hnear (c := z.c) (γ := z.j) hγ hce
  convert hfin using 1
  refine Sol.ext hQx.symm hQη.symm (funext fun v => ?_) rfl
  show z.j v = Q.j v * z.j v
  rw [hQj v, one_mul]

end ArtinAllFieldsProofs.CoefficientLiftEvaluation
