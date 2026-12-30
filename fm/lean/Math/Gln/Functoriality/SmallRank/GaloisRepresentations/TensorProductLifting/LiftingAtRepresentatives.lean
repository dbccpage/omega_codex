import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
set_option linter.unusedSectionVars false

namespace PolarisedDeformation
open th3

theorem l2r (hPA : GaloisPatchingTheorem) (hS2 : IharaAvoidanceSystems) (hCI : C.CopIrr) (hCF : C.CopFlat) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing)
    (hFL : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi) (hIA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) (hTG : TameTaylorWilesSystems.T.TameGal)
    (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe) (hDE : PerfectRingCohomology.T.DimEq) : L2r := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hS2 a
  obtain ⟨C₂, hC₂⟩ := hFL a (a - 1)
  refine ⟨C₁ + C₂ + a, fun l _ K _ ι π' R' D Y T₁ hk hTwo hLrg hY hB hDiv hR₁ hT₁ hC₁' => ?_⟩
  have hl1 : C₁ < l := by have := hLrg.1; omega
  have hl2 : C₂ < l := by have := hLrg.1; omega
  have hla : a < l := by have := hLrg.1; omega
  have ha : 0 < a := by have := hk.one; omega
  have fK : FiniteDimensional ℚ K := hk.fd.1.fd
  classical
  have dU := union_isSplitPlaceSetAwayFromEll hk.dv hY.dv
  have ne1 : ∀ P ∈ Y.T, (l : Zb) ∉ P := fun P hP => hY.dv.ne P (T_U hP)
  have dis : ∀ P ∈ Y.T ∪ T₁, ∀ P' ∈ Y.T ∪ T₁, Same (kp K) P P' → P = P' := fun P hP P' hP' s => by
    rcases Finset.mem_union.1 hP with h | h <;> rcases Finset.mem_union.1 hP' with h' | h'
    · exact hY.reps.2 P h P' h' s
    · exact (ne1 P h ((s.symm).nat (hT₁ P' h'))).elim
    · exact (ne1 P' h' (s.nat (hT₁ P h))).elim
    · exact hR₁.2 P h P' h' s
  obtain ⟨T, hYT, hTr, hCov, hTm⟩ := th2.exists_representatives_cover_ell fK dU (Y.T ∪ T₁)
    (fun P hP => by
      rcases Finset.mem_union.1 hP with h | h
      · exact ⟨hY.reps.1 P h, .inl (.inr (T_U h))⟩
      · exact ⟨hR₁.1 P h, .inr (hT₁ P h)⟩) dis
  have hne : T.Nonempty := by
    obtain ⟨P, hP, -⟩ := hTwo
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have := ((hCov P (hk.dv.max P hP)).1 fun P' hP' => by simp [h0] at hP').1
    exact this (.inl hP)
  have sub1 : ∀ P ∈ Y.T, P ∈ T := fun P h => hYT (Finset.mem_union_left _ h)
  have sub2 : ∀ P ∈ T₁, P ∈ T := fun P h => hYT (Finset.mem_union_right _ h)
  have hT1 : ∀ P ∈ T, (l : Zb) ∈ P → P ∈ T₁ := fun P hP hl => by
    obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (hC₁' _ (hTm _ hP).1 hl)
    rwa [hTr.2 _ hP Q (sub2 Q hQ) ⟨g⁻¹, inv_mem hg, by simp⟩]
  obtain ⟨E₀, fE₀, hE₀⟩ := hC₁ l K ι π' R' D Y T hk hTwo ⟨hl1, hLrg.2⟩ hY sub1 hCov
  have hsh : ∀ P, ∃ (k' : Fld) (X : GL (Fin a) (kl l)) (ψ : Fin a → G → (kl l)ˣ),
      P ∈ D → ShD K P (red R') k' X ψ := fun P => by
    by_cases hP : P ∈ D
    · obtain ⟨k', ⟨s1, s2, s3, s4, X, ψ, s5, s6, s7⟩, hq, -⟩ := hDiv P hP
      exact ⟨k', X, ψ, fun _ => ⟨s1, s2, s3, s4, s5, s6, s7, hq trivial⟩⟩
    · exact ⟨K, 1, fun _ _ => 1, fun h => (hP h).elim⟩
  choose sh Xs ψs hsh using hsh
  obtain ⟨E₀', hle, fE₀', hmem⟩ := exists_finiteDimensional_ge_mem E₀ fE₀ (Y.T.biUnion fun P => Finset.univ.image (Y.c P))
  obtain ⟨E₁, hle1, fE₁, hE₁⟩ := exists_adequate_large_coeffField hk hB hY.dv hTr hCov hTm hne E₀' fE₀' Xs
  have hFLi : FLi l a := fun E k P ρb R ρ Z => hC₂ l E k P ρb R ρ Z hl2
  have key : ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∃ (d : ℕ)
      (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), (∀ b x, ∃ π, Out ι π' π ((M₀ b).r x) D (Y.U K) ∅ ∧
        Y.Lev ι b π) ∧
      (∀ b σ, GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) σ → (∀ P ∈ T, Y.S K b P σ) →
        (b = true → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val) →
          ∃ z, Iso (Gal K) (gen σ) (gen ((M₀ b).r z))) ∧
      ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift (kp K) K T (red R') (TaylorWilesData₂.nil E) A r →
        (∀ P ∈ T, ((l : Zb) ∈ P ∨ P ∈ Y.T) → Lim (loc K P) (red R') A r (Y.S K false P)) →
        ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i) := fun E hE fE => by
    obtain ⟨hRes, hAdq, hLar, hXr⟩ := hE₁ E hE fE
    obtain ⟨d, M₀, hSys, hOut⟩ := hE₀ E (hle.trans (hle1.trans hE)) hRes
    exact ⟨d, M₀, hOut, core hPA hCI hCF hRw hTD hChi hIA hTG hBR hDL hDE hFLi fK hY hla ha hLrg.2
      hk.ell hTr sub1 hTm sh Xs ψs hsh fE hRes hAdq hLar hXr (fun P hP j => hle1.trans hE
        (hmem _ (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))) hSys⟩
  have sS : ∀ (b : Bool) (R : Rep a (Ol l)), (∀ P, (P ∈ T₁ ∨ P ∈ Y.T) → Y.S K b P R) →
      ∀ P ∈ T, Y.S K b P R := fun b R h P hP => by
    by_cases hl : (l : Zb) ∈ P
    · exact h P (.inl (hT1 P hP hl))
    · by_cases hY' : P ∈ Y.T
      · exact h P (.inr hY')
      · exact ⟨fun x => (hl x).elim, fun x => (hY' x).elim⟩
  refine ⟨fun b R hT hS hE => ?_, E₁, fE₁, fun E hE fE A r hl polarization_condition hunr hLim => ?_⟩
  · obtain ⟨d, M₀, hOut, hA, -⟩ := key E₁ le_rfl fE₁
    obtain ⟨γ, hγ⟩ := lift_iso hT.iso
    have hG := gpt_cj_of_red_eq hT hCov hγ
    obtain ⟨z, hz⟩ := hA b (cj γ R) hG (fun P hP => S_iso hY b fK (hTm P hP).1
      (hT.rep.mono inf_le_right) (isRep_conjRep₂ (hT.rep.mono inf_le_right) γ) (Iso.gen (iso_conjRep₂ γ R))
      (sS b R hS P hP)) fun hb P hP => by
        have := exact_conj_matrix (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) γ) (hE hb P hP)
        simpa [gen, cj, map_mul, map_inv] using this
    obtain ⟨π, hπ, hL⟩ := hOut b z
    exact ⟨π, out_iso hπ hT.rep ((Iso.gen (iso_conjRep₂ γ R)).trans hz).symm, hL⟩
  · obtain ⟨d, M₀, -, -, hB'⟩ := key E hE fE
    refine hB' A r ⟨hl, polarization_condition, fun P hP hO _ g hg => hunr P hP (fun h => ((hCov P hP).1 hO).1 h)
      ((hCov P hP).1 hO).2 g hg, fun i => i.elim0⟩ fun P hP h => hLim P
        (h.imp_left fun x => hT1 P hP x)
end PolarisedDeformation
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n c : ℕ}

lemma small_mem (fE : FiniteDimensional ℚ_[l] E) (N : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ o : OE E, ‖(o : Ql l)‖ < ε →
    o ∈ maximalIdeal (OE E) ^ N := by
  obtain ⟨ϖ, h0, h1, -⟩ := unif fE
  refine ⟨‖(ϖ : Ql l)‖ ^ N, pow_pos (norm_pos_iff.2 h0) N, fun o ho => ?_⟩
  obtain ⟨c, hc⟩ := dvd_of_norm (a := ϖ ^ N) (b := o) (by push_cast; exact pow_ne_zero _ h0) (by simpa using ho.le)
  rw [hc]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (mem_lam.2 h1) N)

theorem exists_lift_of_entries_mem (fE : FiniteDimensional ℚ_[l] E) {H : Subgroup G} {W : Rep c (Ol l)} {ρb : Rep c (kl l)}
    (hW : W ∈ Lifts H ρb) (hE : ∀ g ∈ H, ∀ i j, (gen W g).val i j ∈ E) :
    ∃ W' : Rep c (OE E), IsLift E H ρb (maximalIdeal (OE E)) W' ∧
      ∀ g ∈ H, ∀ i j, (((W' g).val i j : OE E) : Ql l) = (gen W g).val i j := by
  have mem : ∀ g ∈ H, ∀ i j, (gen W g).val i j ∈ OE E := fun g hg i j => ⟨hE g hg i j, ((W g).val i j).2⟩
  let Mt : G → Matrix (Fin c) (Fin c) (OE E) := fun g => if h : g ∈ H then fun i j => ⟨_, mem g h i j⟩ else 1
  have hM : ∀ g (h : g ∈ H) i j, ((Mt g i j : OE E) : Ql l) = (gen W g).val i j := fun g h i j => by
    have e : Mt g = (fun i j => ⟨_, mem g h i j⟩ : Matrix (Fin c) (Fin c) (OE E)) := dif_pos h
    rw [e]
  have w1 : W 1 = 1 := by
    have := hW.1.1 1 (one_mem _) 1 (one_mem _)
    simpa using this
  let ι : OE E →+* Ql l := (OE E).subtype
  have ιi : Function.Injective ι := Subtype.val_injective
  have mul : ∀ g, Mt g * Mt g⁻¹ = 1 := fun g => by
    by_cases h : g ∈ H
    · have hi := inv_mem h
      have e : (Mt g * Mt g⁻¹).map ι = (1 : Matrix (Fin c) (Fin c) (OE E)).map ι := by
        have a : (Mt g).map ι = (gen W g).val := by ext i j; exact hM g h i j
        have b : (Mt g⁻¹).map ι = (gen W g⁻¹).val := by ext i j; exact hM _ hi i j
        rw [Matrix.map_mul, a, b, ← Units.val_mul]
        have : gen W g * gen W g⁻¹ = 1 := by
          simp only [gen, ← map_mul]
          rw [← hW.1.1 g h _ hi, mul_inv_cancel, w1, map_one]
        rw [this]
        ext i j
        simp [Matrix.one_apply, apply_ite ι]
      exact Matrix.map_injective ιi e
    · have hi : g⁻¹ ∉ H := fun z => h (by simpa using inv_mem z)
      simp [Mt, h, hi]
  let W' : Rep c (OE E) := fun g => ⟨Mt g, Mt g⁻¹, mul g, by simpa using mul g⁻¹⟩
  have ent : ∀ g ∈ H, ∀ i j, (((W' g).val i j : OE E) : Ql l) = (gen W g).val i j := hM
  refine ⟨W', ⟨fun a ha b hb => ?_, fun N => ?_, fun g hg i j => ?_⟩, ent⟩
  · apply Units.ext
    have va : ∀ g ∈ H, ((W' g).val).map ι = (gen W g).val := fun g hg => by
      ext i j; exact ent g hg i j
    have e : ((W' (a * b)).val).map ι = ((W' a * W' b).val).map ι := by
      rw [Units.val_mul, Matrix.map_mul, va _ (mul_mem ha hb), va _ ha, va _ hb, ← Units.val_mul]
      simp only [gen, ← map_mul]
      rw [hW.1.1 a ha b hb]
    exact Matrix.map_injective ιi e
  · obtain ⟨ε, e0, hε⟩ := small_mem fE N
    have ct := hW.1.2 1 (one_mem _)
    have ev : ∀ i j, ∀ᶠ g in nhdsWithin (1 : G) H, ‖(gen W g).val i j - (1 : Matrix (Fin c) (Fin c) (Ql l)) i j‖ < ε := fun i j => by
      have c1 : ContinuousWithinAt (fun g => (gen W g).val i j) H 1 :=
        (continuous_apply_apply i j).continuousAt.comp_continuousWithinAt ct
      have e1 : (gen W 1).val i j = (1 : Matrix (Fin c) (Fin c) (Ql l)) i j := by
        simp [gen, w1]
      rw [← e1]
      have := Metric.tendsto_nhds.1 c1 ε e0
      simpa [dist_eq_norm] using this
    have ev2 : ∀ᶠ g in nhdsWithin (1 : G) H, ∀ i j, ‖(gen W g).val i j - (1 : Matrix (Fin c) (Fin c) (Ql l)) i j‖ < ε :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ev i j
    obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ev2
    refine ⟨U, hU, fun g hg hH i j => hε _ ?_⟩
    have := hs ⟨hg, hH⟩ i j
    rw [← ent g hH i j] at this
    have e2 : (((W' g).val - 1) i j : Ql l) = (((W' g).val i j : OE E) : Ql l) - (1 : Matrix (Fin c) (Fin c) (Ql l)) i j := by
      simp [Matrix.sub_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [e2]; exact this
  · refine ⟨(W' g).val i j, by simp, ?_⟩
    rw [← hW.2 g hg]
    change residue (Ol l) (coefficientRingInclusion₂ E _) = residue (Ol l) _
    congr 1
    exact Subtype.ext (ent g hg i j)

lemma val_tw {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = (θ g : A) • (r g).val := by
  ext i j
  simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul, Units.val_mul]

structure Chr (H : Subgroup G) (u : G → (OE E)ˣ) : Prop where
  hom : IsHom H u
  cont : ∀ N : ℕ, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → ((u g : OE E) - 1) ∈ maximalIdeal (OE E) ^ N

lemma Chr.inv {H : Subgroup G} {u : G → (OE E)ˣ} (h : Chr H u) : Chr H fun g => (u g)⁻¹ := by
  refine ⟨fun a ha b hb => ?_, fun N => ?_⟩
  · simp only [h.hom a ha b hb, mul_inv]
  · obtain ⟨U, hU, h1⟩ := h.cont N
    refine ⟨U, hU, fun g hg hg' => ?_⟩
    have e : (((u g)⁻¹ : (OE E)ˣ) : OE E) - 1 = -(((u g)⁻¹ : (OE E)ˣ) : OE E) * ((u g : OE E) - 1) := by
      rw [neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [e]
    exact Ideal.mul_mem_left _ _ (h1 g hg hg')

section tw
variable {A : Type} [CommRing A] [Algebra (OE E) A]
def uA (A : Type) [CommRing A] [Algebra (OE E) A] (u : G → (OE E)ˣ) (g : G) : Aˣ :=
  Units.map (algebraMap (OE E) A).toMonoidHom (u g)
def uB (u : G → (OE E)ˣ) (g : G) : (kl l)ˣ := Units.map (rs E).toMonoidHom (u g)

theorem lift_tw {H : Subgroup G} {ρb : Rep n (kl l)} {𝔞 : Ideal A} {σ : Rep n A} {u : G → (OE E)ˣ}
    (hu : Chr H u) (ha : ∀ o : OE E, o ∈ maximalIdeal (OE E) → algebraMap _ A o ∈ 𝔞) (h : IsLift E H ρb 𝔞 σ) :
    IsLift E H (TensorProductLifting.tw ρb (uB u)) 𝔞 (TensorProductLifting.tw σ (uA A u)) := by
  refine ⟨fun a ha' b hb => ?_, fun N => ?_, fun g hg i j => ?_⟩
  · apply Units.ext
    rw [Units.val_mul, val_tw, val_tw, val_tw, h.hom a ha' b hb, Units.val_mul]
    simp only [uA, hu.hom a ha' b hb, map_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    exact mul_comm _ _
  · obtain ⟨U, hU, h1⟩ := h.cont N
    obtain ⟨U', hU', h2⟩ := hu.cont N
    refine ⟨U ∩ U', Filter.inter_mem hU hU', fun g hg hH i j => ?_⟩
    have e : ((TensorProductLifting.tw σ (uA A u) g).val - 1) i j = (uA A u g : A) * ((σ g).val - 1) i j +
        algebraMap _ A ((u g : OE E) - 1) * (1 : Matrix (Fin n) (Fin n) A) i j := by
      rw [val_tw]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_one, uA]
      simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      ring
    rw [e]
    refine add_mem (Ideal.mul_mem_left _ _ (h1 g hg.1 hH i j)) (Ideal.mul_mem_right _ _ ?_)
    have := Ideal.le_comap_pow (algebraMap (OE E) A) N
      (Ideal.pow_right_mono (I := maximalIdeal (OE E)) (J := 𝔞.comap (algebraMap (OE E) A)) (fun o ho => ha o ho) N (h2 g hg.2 hH))
    exact this
  · obtain ⟨o, h1, h2⟩ := h.red g hg i j
    refine ⟨(u g : OE E) * o, ?_, ?_⟩
    · rw [val_tw, Matrix.smul_apply, smul_eq_mul, map_mul]
      have : (uA A u g : A) = algebraMap _ A (u g : OE E) := rfl
      rw [this, ← mul_sub]
      exact Ideal.mul_mem_left _ _ h1
    · rw [val_tw, Matrix.smul_apply, smul_eq_mul, map_mul, h2]
      rfl

lemma tw_tw_inv (σ : Rep n A) (u : G → (OE E)ˣ) (g : G) :
    TensorProductLifting.tw (TensorProductLifting.tw σ (uA A u)) (uA A fun g => (u g)⁻¹) g = σ g := by
  apply Units.ext
  rw [val_tw, val_tw, smul_smul]
  have : ((uA A (fun g => (u g)⁻¹) g : Aˣ) : A) * (uA A u g : A) = 1 := by
    simp only [uA, map_inv, Units.inv_mul]
  rw [this, one_smul]
lemma tw_inv_tw (σ : Rep n A) (u : G → (OE E)ˣ) (g : G) :
    TensorProductLifting.tw (TensorProductLifting.tw σ (uA A fun g => (u g)⁻¹)) (uA A u) g = σ g := by
  apply Units.ext
  rw [val_tw, val_tw, smul_smul]
  have : ((uA A u g : Aˣ) : A) * (uA A (fun g => (u g)⁻¹) g : A) = 1 := by
    simp only [uA, map_inv, Units.mul_inv]
  rw [this, one_smul]
end tw

lemma IsLift.congr' {A : Type} [CommRing A] [Algebra (OE E) A] {H : Subgroup G} {ρb ρb' : Rep n (kl l)} {𝔞 : Ideal A} {σ : Rep n A}
    (h : IsLift E H ρb 𝔞 σ) (e : ∀ g ∈ H, ρb' g = ρb g) : IsLift E H ρb' 𝔞 σ :=
  ⟨h.hom, h.cont, fun g hg i j => by rw [e g hg]; exact h.red g hg i j⟩

lemma push_tw {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (σ : Rep n A.R) (u : G → (OE E)ˣ) (g : G) :
    push (f : A.R →+* B.R) (TensorProductLifting.tw σ (uA A.R u)) g = TensorProductLifting.tw (push (f : A.R →+* B.R) σ) (uA B.R u) g := by
  apply Units.ext
  ext i j
  rw [val_tw, Matrix.smul_apply, smul_eq_mul]
  change f (((TensorProductLifting.tw σ (uA A.R u)) g).val i j) = _
  rw [val_tw, Matrix.smul_apply, smul_eq_mul, map_mul]
  have : (uA A.R u g : A.R) = algebraMap _ _ (u g : OE E) := rfl
  rw [this, f.commutes]
  rfl

theorem univ_tw {H : Subgroup G} {ρb : Rep n (kl l)} {u : G → (OE E)ˣ} (hu : Chr H u) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
    (h : IsUniv E H (TensorProductLifting.tw ρb (uB u)) R ρ) : IsUniv E H ρb R (TensorProductLifting.tw ρ (uA R.R fun g => (u g)⁻¹)) := by
  have am : ∀ (A : CompleteNoetherianLocalAlgebra E) (o : OE E), o ∈ maximalIdeal (OE E) → algebraMap _ A.R o ∈ maximalIdeal A.R :=
    fun A o ho => A.lam o (mem_lam.1 ho)
  have rb : ∀ g, ρb g = TensorProductLifting.tw (TensorProductLifting.tw ρb (uB u)) (uB fun g => (u g)⁻¹) g := fun g => by
    apply Units.ext
    rw [val_tw, val_tw, smul_smul]
    have : ((uB (fun g => (u g)⁻¹) g : (kl l)ˣ) : kl l) * (uB u g : kl l) = 1 := by
      simp only [uB, map_inv, Units.inv_mul]
    rw [this, one_smul]
  refine ⟨IsLift.congr' (lift_tw hu.inv (am R) h.1) fun g _ => rb g, fun A σ hσ => ?_⟩
  obtain ⟨f, hf, un⟩ := h.2 A _ (lift_tw hu (am A) hσ)
  refine ⟨f, fun g hg => ?_, fun f' hf' => un f' fun g hg => ?_⟩
  · rw [push_tw]
    have : push (f : R.R →+* A.R) ρ g = TensorProductLifting.tw σ (uA A.R u) g := hf g hg
    apply Units.ext
    rw [val_tw, this, ← val_tw]
    exact congrArg Units.val (tw_tw_inv σ u g)
  · have := hf' g hg
    rw [push_tw] at this
    have e : TensorProductLifting.tw σ (uA A.R u) g = push (f' : R.R →+* A.R) ρ g := by
      apply Units.ext
      rw [val_tw, ← this, ← val_tw]
      exact congrArg Units.val (tw_inv_tw _ u g)
    exact e.symm

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n c : ℕ}

theorem tw_of {k : Fld} {P : Ideal Zb} (c : ℤ) {θ : G → (Ol l)ˣ}
    (e : ∀ g, eps l g ^ (-c) * ((θ g : Ol l) : Ql l) = 1) (σ : Rep n (Ol l)) :
    (PadicHodge.D.cris n l k P σ → PadicHodge.D.cris n l k P (TensorProductLifting.tw σ θ)) ∧ ∀ M, PadicHodge.D.dR n l k P σ M →
      PadicHodge.D.dR n l k P (TensorProductLifting.tw σ θ) fun j => (M j).map (· - c) := by
  have hL := PadicHodge.local_admissibility_laws l
  have e' : ∀ j : Qb →+* Ql l, ∀ g ∈ PadicHodge.localGaloisComap j k P, (PadicHodge.localPullbackRep j (TensorProductLifting.tw σ θ) g).val =
      ((PadicHodge.epsL g ^ c : (PadicHodge.Qp l)ˣ) : PadicHodge.Qp l) • (PadicHodge.localPullbackRep j σ g).val := fun j g _ => by
    have := e (PadicHodge.res j g)
    rw [PadicHodge.eps_res] at this
    ext x y
    simp only [PadicHodge.localPullbackRep, gen, TensorProductLifting.tw, TensorProductLifting.dg, map_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_map_apply]
    rw [Matrix.diagonal_map (map_zero _)]
    have h2 : (((θ (PadicHodge.res j g) : Ol l) : Ql l)) = (PadicHodge.epsL g : PadicHodge.Qp l) ^ c := by
      rw [eq_inv_of_mul_eq_one_right this, zpow_neg, inv_inv]
    simp [h2]
  have t := fun j => hL.twist n _ _ _ _ (e' j)
  exact ⟨fun x => PadicHodge.cris_mk x.1.at fun j hj => (t j).1 (x.2 j hj),
    fun M x => PadicHodge.dR_of_forall_deR_hasHT x.1.at fun j hj => ⟨(t j).2.2.1 (x.2 j hj).1,
      PadicHodge.hasHT_of_epsL_zpow_twist hL _ (e' j) (x.2 j hj).2⟩⟩

lemma map_val {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} {y : Pt R} {H : Subgroup G} {σ : Rep n (Ol l)}
    (p : IsPt H ρ (y : R.R →+* Ql l) σ) {g : G} (hg : g ∈ H) : (ρ g).val.map y = (gen σ g).val := by
  have := congrArg Units.val (p g hg)
  exact this

lemma tr_map {R : CompleteNoetherianLocalAlgebra E} (M : Matrix (Fin n) (Fin n) R.R) (y : Pt R) : y M.trace = (M.map y).trace := by
  simp [Matrix.trace, map_sum]

theorem loc_away (hKW : TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily) (fE : FiniteDimensional ℚ_[l] E) {K : Fld} (fK : FiniteDimensional ℚ K)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (hl : (l : Zb) ∉ Q) {ρb : Rep n (kl l)} (ov : Over E (loc K Q) ρb)
    {ρ₀ : Rep n (Ol l)} (hρ : ρ₀ ∈ Lifts (loc K Q) ρb) {e : ℕ} (he : 0 < e)
    (i : ∀ g ∈ Ine Q ⊓ Gal K, ρ₀ g ^ e = 1) (tE : ∀ g ∈ Ine Q ⊓ Gal K, (gen ρ₀ g).val.trace ∈ E) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep n Rv.R) (Z : Set (Pt Rv)), IsUniv E (loc K Q) ρb Rv ρv ∧ IsGeometricallyIrreducibleSet Rv Z ∧
      (n ^ 2 + 1 : ℕ) ≤ quotientKrullDim Rv (van Rv Z) ∧ ∀ y ∈ V Rv (van Rv Z), ∀ σ, IsPt (loc K Q) ρv (y : Rv.R →+* Ql l) σ →
        ∀ g ∈ Ine Q ⊓ Gal K, gen σ g ^ e = 1 ∧ (gen σ g).val.trace = (gen ρ₀ g).val.trace := by
  have Q' := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q'.a.univEx l n E (loc K Q) ρb fE (Q'.good fK hQ) ov
  obtain ⟨y, py, -⟩ := (regIff Q'.a l n E (loc K Q) ρb Rv ρv fE (Q'.good fK hQ) u).1 ρ₀ hρ
  have t1 : ∀ g ∈ Ine Q ⊓ Gal K, (ρv g ^ e).val.map y = 1 := fun g hg => th2.map_pow_one le_rfl i py hg
  have t2 : ∀ g ∈ Ine Q ⊓ Gal K, ∃ o : OE E, y (ρv g).val.trace = (o : Ql l) := fun g hg => by
    have e1 : y (ρv g).val.trace = (gen ρ₀ g).val.trace := by
      rw [tr_map, map_val py (th3.mem_loc_of_mem_inertia₂ hg)]
    refine ⟨⟨_, tE g hg, ?_⟩, e1⟩
    rw [th2.trace_gen]
    exact (ρ₀ g).val.trace.2
  obtain ⟨Z, hy, G1, G2, G3⟩ := hKW l n e E K Q ρb Rv ρv y ⟨fK, hQ, hl⟩ fE he u t1 t2
  refine ⟨Rv, ρv, Z, u, G1, G2, fun y' hy' σ p g hg => ?_⟩
  obtain ⟨a, b⟩ := G3 y' hy' g hg
  have hgl := th3.mem_loc_of_mem_inertia₂ hg
  refine ⟨?_, ?_⟩
  · apply Units.ext
    rw [← p g hgl]
    have h1 : (Matrix.GeneralLinearGroup.map (y' : Rv.R →+* Ql l) (ρv g ^ e)).val = (ρv g ^ e).val.map y' := rfl
    change ((Matrix.GeneralLinearGroup.map (y' : Rv.R →+* Ql l) (ρv g)) ^ e).val = 1
    rw [← map_pow, h1, a]
  · rw [← map_val p hgl, ← tr_map, b, tr_map, map_val py hgl]

lemma chr_of (fE : FiniteDimensional ℚ_[l] E) {H : Subgroup G} {θ : G → (Ol l)ˣ} {c : ℤ}
    (e : ∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) (r : IsRep H (c1 θ)) :
    ∃ u : G → (OE E)ˣ, Chr H u ∧ ∀ g ∈ H, ((u g : OE E) : Ql l) = ((θ g : Ol l) : Ql l) := by
  have v : ∀ g i j, (gen (c1 θ) g).val i j = ((θ g : Ol l) : Ql l) := fun g i j => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [gen, TensorProductLifting.diagonalCharacters_val₂]
  have hE : ∀ g, ((θ g : Ol l) : Ql l) ∈ E := fun g => by
    rw [eq_inv_of_mul_eq_one_right (e g)]
    exact inv_mem (zpow_mem (E.algebraMap_mem _) c)
  obtain ⟨W, hW, ent⟩ := exists_lift_of_entries_mem fE (H := H) (W := c1 θ) (ρb := red (c1 θ)) ⟨r, fun _ _ => rfl⟩
    fun g _ i j => by rw [v]; exact hE g
  have dv : ∀ g, ((Matrix.GeneralLinearGroup.det (W g) : (OE E)ˣ) : OE E) = (W g).val 0 0 := fun g => by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  refine ⟨fun g => Matrix.GeneralLinearGroup.det (W g), ⟨fun a ha b hb => ?_, fun N => ?_⟩, fun g hg => ?_⟩
  · simp only [hW.hom a ha b hb, map_mul]
  · obtain ⟨U, hU, h⟩ := hW.cont N
    refine ⟨U, hU, fun g hg hH => ?_⟩
    rw [dv]
    simpa using h g hg hH 0 0
  · rw [dv, ent g hg, v]

lemma map_prod' {α β γ δ : Type} (f : α → γ) (g : β → δ) (s : Multiset α) (t : Multiset β) :
    (s.map f) ×ˢ (t.map g) = (s ×ˢ t).map (Prod.map f g) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.cons_product, ih, Multiset.map_add, Multiset.map_map]
    rfl

lemma inv_ap (n : ℕ) {u : ℕ} (hu : 0 < u) (b : ℤ) :
    PerfectRingCohomology.inv ((Multiset.range n).map fun j : ℕ => ((u * j : ℕ) : ℤ) + b) = n * (n - 1) / 2 := by
  have inj : Function.Injective fun j : ℕ => ((u * j : ℕ) : ℤ) + b := fun x y h => by
    have : ((u * x : ℕ) : ℤ) = ((u * y : ℕ) : ℤ) := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hu (by exact_mod_cast this)
  have mono : ∀ x y : ℕ, (((u * x : ℕ) : ℤ) + b < ((u * y : ℕ) : ℤ) + b) ↔ x < y := fun x y => by
    rw [add_lt_add_iff_right, Nat.cast_lt]
    exact Nat.mul_lt_mul_left hu
  have e1 : ((Finset.range n ×ˢ Finset.range n).filter fun x : ℕ × ℕ => x.1 < x.2).card = ∑ j ∈ Finset.range n, j := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.card_filter]
    have : (Finset.range n).filter (fun i => i < j) = Finset.range j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    simp [this]
  rw [← Finset.sum_range_id, ← e1]
  unfold PerfectRingCohomology.inv
  rw [map_prod', Multiset.filter_map, Multiset.card_map, Finset.card, Finset.filter_val, Finset.product_val]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  exact mono x.1 x.2

theorem loc_ell (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDE : PerfectRingCohomology.T.DimEq) {u b : ℕ} (hu : 0 < u)
    (hFL : ∀ (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R)
      (Z : Set (Pt R)), At l k P → Dec P ≤ Gal k → FiniteDimensional ℚ_[l] E →
      IsUniv E (loc k P) ρb R ρ →
      Z = {y : Pt R | ∃ σ, IsPt (loc k P) ρ (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box n (u * (n - 1)) k P σ} →
      Z.Nonempty → IsGeometricallyIrreducibleSet R Z ∧ ∃ μ : Fin n → ℕ, (∀ i, μ i ≤ u * (n - 1)) ∧ ∀ σ ∈ Lifts (loc k P) ρb,
        TameTaylorWilesSystems.Box n (u * (n - 1)) k P σ → PadicHodge.D.dR n l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ))
    (fE : FiniteDimensional ℚ_[l] E) {K : Fld} (fK : FiniteDimensional ℚ K)
    {Q : Ideal Zb} (t : At l K Q) (hD : Dec Q ≤ Gal K) (lar : Large E K Q) {ρb : Rep n (kl l)}
    (ov : Over E (loc K Q) ρb) {ρ₀ : Rep n (Ol l)} (hρ : ρ₀ ∈ Lifts (loc K Q) ρb) (cr : PadicHodge.D.cris n l K Q ρ₀)
    (dr : PadicHodge.D.dR n l K Q ρ₀ fun _ => (Multiset.range n).map fun j : ℕ => ((u * j : ℕ) : ℤ) - b)
    (hs : ∀ (c : ℤ) (θ : G → (Ol l)ˣ), (∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) → IsRep (loc K Q) (c1 θ)) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep n Rv.R) (Z : Set (Pt Rv)), IsUniv E (loc K Q) ρb Rv ρv ∧ IsGeometricallyIrreducibleSet Rv Z ∧
      (n ^ 2 + PerfectRingCohomology.deg l K Q * (n * (n - 1) / 2) + 1 : ℕ) ≤ quotientKrullDim Rv (van Rv Z) ∧
      ∀ y ∈ V Rv (van Rv Z), ∀ σ, IsPt (loc K Q) ρv (y : Rv.R →+* Ql l) σ → PadicHodge.D.cris n l K Q σ ∧
        PadicHodge.D.dR n l K Q σ fun _ => (Multiset.range n).map fun j : ℕ => ((u * j : ℕ) : ℤ) - b := by
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨θ, hθ⟩ := mh1.exists_eps (l := l) (b : ℤ)
  obtain ⟨θ', hθ'⟩ : ∃ θ' : G → (Ol l)ˣ, ∀ g, θ' g = (θ g)⁻¹ := ⟨_, fun _ => rfl⟩
  have ti : ∀ g, ((θ' g : Ol l) : Ql l) * ((θ g : Ol l) : Ql l) = 1 := fun g => by
    rw [hθ']
    exact congrArg Subtype.val ((θ g).inv_mul)
  have hθ2 : ∀ g, eps l g ^ (-(b : ℤ)) * ((θ' g : Ol l) : Ql l) = 1 := fun g => by
    have e0 := left_ne_zero_of_mul_eq_one (hθ g)
    have t2 := ti g
    rw [eq_inv_of_mul_eq_one_right (hθ g)] at t2
    rw [zpow_neg, inv_mul_eq_iff_eq_mul₀ e0, mul_one]
    field_simp at t2
    exact t2
  have r1 := hs _ θ hθ
  have ch := (TensorProductLifting.isRep_diagonalCharacters_iff.1 r1) 0
  obtain ⟨v, hv, ev⟩ := chr_of fE hθ r1
  obtain ⟨R₀, ρ₁, u₀⟩ := Kt.a.univEx l n E (loc K Q) ρb fE (Kt.good fK t.2.1) ov
  have ov' : Over E (loc K Q) (TensorProductLifting.tw ρb (uB v)) :=
    (lift_tw hv (fun o ho => R₀.lam o (mem_lam.1 ho)) u₀.1).over
  obtain ⟨Rv, ρ', u'⟩ := Kt.a.univEx l n E (loc K Q) _ fE (Kt.good fK t.2.1) ov'
  have uv := univ_tw hv u'
  have rT : IsRep (loc K Q) (TensorProductLifting.tw ρ₀ θ) := AutomorphicRepresentationsGL.rep_tw hρ.1 ch
  have vb : ∀ g ∈ loc K Q, (uB v g : kl l) = residue (Ol l) (θ g : Ol l) := fun g hg => by
    have : coefficientRingInclusion₂ E (v g : OE E) = (θ g : Ol l) := Subtype.ext (ev g hg)
    change rs E (v g : OE E) = _
    rw [coefficientResidue_eq_residue_inclusion, this]
  have lT : TensorProductLifting.tw ρ₀ θ ∈ Lifts (loc K Q) (TensorProductLifting.tw ρb (uB v)) := ⟨rT, fun g hg => by
    apply Units.ext
    ext i j
    rw [val_tw, Matrix.smul_apply, smul_eq_mul, vb g hg, ← hρ.2 g hg]
    change residue (Ol l) ((TensorProductLifting.tw ρ₀ θ g).val i j) = _
    rw [val_tw, Matrix.smul_apply, smul_eq_mul, map_mul]
    rfl⟩
  let M₁ : HodgeTateWeightFamily l := fun _ => (Multiset.range n).map fun j : ℕ => ((u * j : ℕ) : ℤ)
  have t1 := tw_of (k := K) (P := Q) (-(b : ℤ)) (θ := θ) (by simpa using hθ) ρ₀
  have crT := t1.1 cr
  have drT : PadicHodge.D.dR n l K Q (TensorProductLifting.tw ρ₀ θ) M₁ := by
    have := t1.2 _ dr
    convert this using 1
    funext j
    simp [M₁, Multiset.map_map, Function.comp_def]
  have boxT : TameTaylorWilesSystems.Box n (u * (n - 1)) K Q (TensorProductLifting.tw ρ₀ θ) := ⟨crT, M₁, drT, fun j _ a ha => by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
    have := Multiset.mem_range.1 hi
    refine ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mul_le_mul_left u (by omega)⟩⟩
  have sit : PerfectRingCohomology.UniversalLiftingRingData K Q E (TensorProductLifting.tw ρb (uB v)) Rv ρ' := ⟨t, fE, lar, u'⟩
  obtain ⟨J, qJ, -⟩ := hBR n l K Q E _ Rv ρ' (u * (n - 1)) sit
  have hpt : ∀ (x : Pt Rv) σ, IsPt (loc K Q) ρ' (x : Rv.R →+* Ql l) σ →
      (x ∈ V Rv J ↔ TameTaylorWilesSystems.Box n (u * (n - 1)) K Q σ) := fun x σ hx => qJ.pts x σ hx
  have hex : ∀ x : Pt Rv, ∃ σ, IsPt (loc K Q) ρ' (x : Rv.R →+* Ql l) σ := fun x =>
    ((Kt.a.ptInt l E Rv x fE).2.2 n _ _ ρ' u'.1).1
  have hlift : ∀ (x : Pt Rv) σ, IsPt (loc K Q) ρ' (x : Rv.R →+* Ql l) σ → σ ∈ Lifts (loc K Q) (TensorProductLifting.tw ρb (uB v)) :=
    fun x σ hx => ((Kt.a.ptInt l E Rv x fE).2.2 n _ _ ρ' u'.1).2 σ hx
  obtain ⟨y₀, py₀, -⟩ := (regIff Kt.a l n E (loc K Q) _ Rv ρ' fE (Kt.good fK t.2.1) u').1 _ lT
  have hZ : (V Rv J).Nonempty := ⟨y₀, (hpt y₀ _ py₀).2 boxT⟩
  have hV : V Rv (van Rv (V Rv J)) = V Rv J := th3.V_van J
  have hZe : V Rv J = {y : Pt Rv | ∃ σ, IsPt (loc K Q) ρ' (y : Rv.R →+* Ql l) σ ∧
      TameTaylorWilesSystems.Box n (u * (n - 1)) K Q σ} := by
    ext x; obtain ⟨σ, hσ⟩ := hex x
    exact ⟨fun h => ⟨σ, hσ, (hpt x σ hσ).1 h⟩, fun ⟨σ', h1, h2⟩ => (hpt x σ' h1).2 h2⟩
  obtain ⟨hG, μ, hμ, hdR⟩ := hFL E K Q _ Rv ρ' _ t hD fE u' hZe hZ
  have qD : IsQuot (loc K Q) Rv ρ'
      (PadicHodge.D.S K K Q fun _ => Finset.univ.val.map fun i => (μ i : ℤ)) (van Rv (V Rv J)) := by
    refine ⟨(Ideal.isRadical_iff_quotient_reduced _).1 fun r ⟨n, hn⟩ => ca1.mem_van.2 fun y hy =>
      eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact ca1.mem_van.1 hn y hy), th3.quotientEllTorsionFree_van _, fun x σ hx => ?_⟩
    change x ∈ V Rv (van Rv (V Rv J)) ↔ _
    rw [hV, hpt x σ hx]
    refine ⟨fun hb => ⟨hdR σ (hlift x σ hx) hb, hb.1⟩, fun hs => ⟨hs.2, _, hs.1, fun j _ z hz => ?_⟩⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hμ i⟩
  have hPr : (van Rv (V Rv J)).IsPrime := ca1.van_prime hG
  have hK := hDE n l K Q E _ Rv ρ' _ _ sit qD _ ⟨⟨hPr, le_rfl⟩, fun _ h _ => h.2⟩
  obtain ⟨j₀, hj₀⟩ := LarsenPink.exists_ind t.2.1 t.2.2
  have hM : (Finset.univ.val.map fun i => (μ i : ℤ)) = M₁ j₀ :=
    mt1.deRham_hodgeTate_unique (hdR _ lT boxT) drT hj₀
  have : NumberField K := ⟨⟩
  have hfin : (PerfectRingCohomology.Emb l K Q).Finite := Set.toFinite _
  have hdm : PerfectRingCohomology.dm n K Q (fun _ : Qb →+* Ql l => Finset.univ.val.map fun i => (μ i : ℤ)) =
      n ^ 2 + PerfectRingCohomology.deg l K Q * (n * (n - 1) / 2) := by
    have hI : PerfectRingCohomology.inv (Finset.univ.val.map fun i => (μ i : ℤ)) = n * (n - 1) / 2 := by
      rw [hM]
      simpa [M₁] using inv_ap n hu 0
    simp only [PerfectRingCohomology.dm, hI, PerfectRingCohomology.deg]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, smul_eq_mul,
      Set.ncard_eq_toFinset_card _ hfin]
  have hEq : (fun _ : Qb →+* Ql l => Finset.univ.val.map fun i => (μ i : ℤ)) = M₁ := funext fun _ => hM
  refine ⟨Rv, _, V Rv J, uv, hG, by rw [hK, hdm], fun y hy σ p => ?_⟩
  rw [hV] at hy
  have tσ : IsPt (loc K Q) ρ' (y : Rv.R →+* Ql l) (TensorProductLifting.tw σ θ) := fun g hg => by
    apply Units.ext
    have e1 := map_val p hg
    rw [val_tw] at e1
    have e2 : ((uA Rv.R (fun g => (v g)⁻¹) g : Rv.Rˣ) : Rv.R) = algebraMap _ _ (((v g)⁻¹ : (OE E)ˣ) : OE E) := rfl
    have e4 : ((θ g : Ol l) : Ql l) * y (algebraMap _ _ (((v g)⁻¹ : (OE E)ˣ) : OE E)) = 1 := by
      rw [y.commutes, ← ev g hg]
      exact congrArg Subtype.val (v g).mul_inv
    ext i j
    rw [AutomorphicRepresentationsGL.gen_tw, Matrix.smul_apply, smul_eq_mul, ← e1, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, e2, map_mul,
      ← mul_assoc, e4, one_mul]
    rfl
  have bx := (hpt y _ tσ).1 hy
  have d1 := hdR _ (hlift y _ tσ) bx
  rw [hEq] at d1
  have e3 : TensorProductLifting.tw (TensorProductLifting.tw σ θ) θ' = σ := funext fun g => by
    apply Units.ext
    rw [val_tw, val_tw, smul_smul]
    have : ((θ' g : Ol l)) * (θ g : Ol l) = 1 := by rw [hθ']; exact (θ g).inv_mul
    rw [this, one_smul]
  have t2 := tw_of (k := K) (P := Q) (b : ℤ) (θ := θ') hθ2 (TensorProductLifting.tw σ θ)
  rw [e3] at t2
  refine ⟨t2.1 bx.1, ?_⟩
  have := t2.2 _ d1
  convert this using 1
  funext j
  simp [M₁, Multiset.map_map]

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n c : ℕ}
open Matrix.GeneralLinearGroup (map)

lemma lift_iff (A : CompleteNoetherianLocalAlgebra E) {H : Subgroup G} {ρb : Rep n (kl l)} {σ : Rep n A.R} :
    IsLift E H ρb (maximalIdeal A.R) σ ↔ IsHom H σ ∧ Cont H (maximalIdeal A.R) σ ∧
      ∀ g ∈ H, map (LocalLiftingRing.A.rr A) (σ g) = ρb g :=
  ⟨fun h => ⟨h.hom, h.cont, fun g hg => (LocalLiftingRing.A.red_iff A _ _).1 (h.red g hg)⟩,
    fun h => ⟨h.1, h.2.1, fun g hg => (LocalLiftingRing.A.red_iff A _ _).2 (h.2.2 g hg)⟩⟩

section cont
variable {R : Type} [CommRing R] {𝔞 : Ideal R} {H H₀ : Subgroup G}

lemma tensor_val_apply₂ {m : ℕ} (r : Rep m R) (w : Rep n R) (g : G) (i j : Fin (m * n)) :
    (tn r w g).val i j = (r g).val (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      (w g).val (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
  simp [mt1.tensor_val_eq_reindex_kronecker, Matrix.coe_reindexAlgEquiv, Matrix.kroneckerMap_apply]

theorem cont_tensor₂ {m : ℕ} {r : Rep m R} {w : Rep n R} (a : Cont H 𝔞 r) (b : Cont H 𝔞 w) : Cont H 𝔞 (tn r w) := fun N => by
  obtain ⟨U, hU, h1⟩ := a N
  obtain ⟨U', hU', h2⟩ := b N
  refine ⟨U ∩ U', Filter.inter_mem hU hU', fun g hg hH i j => ?_⟩
  set i' := finProdFinEquiv.symm i
  set j' := finProdFinEquiv.symm j
  have e1 : (1 : Matrix (Fin (m * n)) (Fin (m * n)) R) i j =
      (1 : Matrix (Fin m) (Fin m) R) i'.1 j'.1 * (1 : Matrix (Fin n) (Fin n) R) i'.2 j'.2 := by
    have := tensor_val_apply₂ (fun _ => (1 : GL (Fin m) R)) (fun _ => (1 : GL (Fin n) R)) 1 i j
    rw [mt1.tensor_eq_one_of_eq_one₂ _ _ _ rfl rfl] at this
    exact this
  have e : ((tn r w g).val - 1) i j = ((r g).val - 1) i'.1 j'.1 * (w g).val i'.2 j'.2 +
      (1 : Matrix (Fin m) (Fin m) R) i'.1 j'.1 * ((w g).val - 1) i'.2 j'.2 := by
    rw [Matrix.sub_apply, tensor_val_apply₂, e1, Matrix.sub_apply, Matrix.sub_apply]
    ring
  rw [e]
  exact add_mem (Ideal.mul_mem_right _ _ (h1 g hg.1 hH _ _)) (Ideal.mul_mem_left _ _ (h2 g hg.2 hH _ _))

theorem cont_conj₂ {σ : Rep n R} (X : GL (Fin n) R) (h : Cont H 𝔞 σ) : Cont H 𝔞 (cj X σ) := fun N => by
  obtain ⟨U, hU, h1⟩ := h N
  refine ⟨U, hU, fun g hg hg' i j => ?_⟩
  have e : (cj X σ g).val - 1 = X.val * ((σ g).val - 1) * X⁻¹.val := by
    simp only [cj, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
  rw [e]
  simp only [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _
    (Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (h1 g hg hg' m k))

def cs (s : G) (σ : Rep n R) : Rep n R := fun x => σ (s⁻¹ * x * s)

theorem cont_cs {σ : Rep n R} {s : G} (hc : ∀ x ∈ H, s⁻¹ * x * s ∈ H₀) (h : Cont H₀ 𝔞 σ) : Cont H 𝔞 (cs s σ) := fun N => by
  obtain ⟨U, hU, h1⟩ := h N
  have ct : Continuous fun x : G => s⁻¹ * x * s := (continuous_const.mul continuous_id).mul continuous_const
  have hp : (fun x : G => s⁻¹ * x * s) ⁻¹' U ∈ nhds (1 : G) :=
    ct.continuousAt.preimage_mem_nhds (by simpa using hU)
  exact ⟨_, hp, fun g hg hg' i j => h1 _ hg (hc g hg') i j⟩

theorem hom_cs {σ : Rep n R} {s : G} (hc : ∀ x ∈ H, s⁻¹ * x * s ∈ H₀) (h : IsHom H₀ σ) : IsHom H (cs s σ) := fun a ha b hb => by
  have := h _ (hc a ha) _ (hc b hb)
  simp only [cs]
  rw [← this]
  congr 1
  group
end cont

theorem isLift_tensor {m : ℕ} {A : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ₁ : Rep m (kl l)} {ρ₂ : Rep n (kl l)} {r : Rep m A.R} {w : Rep n A.R}
    (a : IsLift E H ρ₁ (maximalIdeal A.R) r) (b : IsLift E H ρ₂ (maximalIdeal A.R) w) :
    IsLift E H (tn ρ₁ ρ₂) (maximalIdeal A.R) (tn r w) := by
  refine (lift_iff A).2 ⟨fun x hx y hy => ?_, cont_tensor₂ a.cont b.cont, fun g hg => ?_⟩
  · apply Units.ext
    rw [Units.val_mul, mt1.tensor_val_eq_reindex_kronecker, mt1.tensor_val_eq_reindex_kronecker, mt1.tensor_val_eq_reindex_kronecker, a.hom x hx y hy, b.hom x hx y hy, Units.val_mul, Units.val_mul,
      Matrix.mul_kronecker_mul, map_mul]
  · rw [mt1.map_tensor_rep]
    apply Units.ext
    rw [mt1.tensor_val_eq_reindex_kronecker, mt1.tensor_val_eq_reindex_kronecker, (lift_iff A).1 a |>.2.2 g hg, (lift_iff A).1 b |>.2.2 g hg]

abbrev aM (A : Type) [CommRing A] [Algebra (OE E) A] : OE E →+* A := algebraMap (OE E) A

lemma push_tensor₂ {m : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (r : Rep m A) (w : Rep n A) (g : G) :
    push f (tn r w) g = tn (push f r) (push f w) g := mt1.map_tensor_rep f r w g

lemma tensor_cj_left {m : ℕ} {A : Type} [CommRing A] (β : GL (Fin m) A) (r : Rep m A) (w : Rep n A) (g : G) :
    tn (cj β r) w g = cj (tn (fun _ => β) (fun _ => 1) 1) (tn r w) g := by
  have e : (tn (fun _ => β) (fun _ => 1) 1)⁻¹ = tn (fun _ => β⁻¹) (fun _ => (1 : GL (Fin n) A)) 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [mt1.tensor_mul_tensor]
    simp only [mul_inv_cancel, mul_one]
    exact mt1.tensor_eq_one_of_eq_one₂ _ _ _ rfl rfl
  have e1 : tn (fun _ => β) (fun _ => (1 : GL (Fin n) A)) 1 = tn (fun _ => β) (fun _ => (1 : GL (Fin n) A)) g := by
    apply Units.ext; rw [mt1.tensor_val_eq_reindex_kronecker, mt1.tensor_val_eq_reindex_kronecker]
  have e2 : tn (fun _ => β⁻¹) (fun _ => (1 : GL (Fin n) A)) 1 = tn (fun _ => β⁻¹) (fun _ => (1 : GL (Fin n) A)) g := by
    apply Units.ext; rw [mt1.tensor_val_eq_reindex_kronecker, mt1.tensor_val_eq_reindex_kronecker]
  simp only [cj]
  rw [e, e1, e2, mt1.tensor_mul_tensor, mt1.tensor_mul_tensor]
  simp only [mul_one, one_mul]
  rfl

lemma hom_conj {M : Type} [Group M] {H : Subgroup G} {φ : G → M} (h : IsHom H φ) {s x : G} (hs : s ∈ H) (hx : x ∈ H) :
    φ (s⁻¹ * x * s) = (φ s)⁻¹ * φ x * φ s := by
  have a := h s hs _ (mul_mem (mul_mem (inv_mem hs) hx) hs)
  have b := h x hx s hs
  have e : s * (s⁻¹ * x * s) = x * s := by group
  rw [e, b] at a
  rw [mul_assoc ((φ s)⁻¹), a, inv_mul_cancel_left]

lemma tensor_congr_apply {m : ℕ} {A : Type} [CommRing A] {r r' : Rep m A} {w w' : Rep n A} {g : G} (a : r g = r' g)
    (b : w g = w' g) : tn r w g = tn r' w' g := by
  apply Units.ext; rw [mt1.tensor_val_eq_reindex_kronecker, mt1.tensor_val_eq_reindex_kronecker, a, b]

theorem lim_of {A B : CompleteNoetherianLocalAlgebra E} {K : Fld} {H H₀ : Subgroup G} {ρb : Rep n (kl l)} {wb : Rep c (kl l)} {ρB : Rep n B.R}
    {rA : Rep n A.R} {WE : Rep c (OE E)} {f : B.R →ₐ[OE E] A.R} {γ : GL (Fin n) A.R} {s : G}
    {X : GL (Fin n) (OE E)} {Z : Set (Pt B)} {S : Rep (n * c) (Ol l) → Prop} (hs : s ∈ Gal K) (hH : H ≤ Gal K)
    (hc : ∀ x ∈ H, s⁻¹ * x * s ∈ H₀) (lB : IsLift E H₀ ρb (maximalIdeal B.R) ρB)
    (lA : IsLift E (Gal K) ρb (maximalIdeal A.R) rA) (lW : IsLift E H wb (maximalIdeal (OE E)) WE)
    (hγ : One A γ) (hX : map (rs E) X = ρb s) (hb : IsHom (Gal K) ρb)
    (cl : ∀ h ∈ H₀, push (f : B.R →+* A.R) ρB h = cj γ rA h) (hv : van B Z ≤ RingHom.ker f)
    (hS : ∀ y ∈ Z, ∀ σ', IsPt H (tn (cj (map (aM B.R) X) (cs s ρB)) (push (aM B.R) WE)) (y : B.R →+* Ql l) σ' → S σ') :
    Lim H (tn ρb wb) A (tn rA (push (aM A.R) WE)) S := by
  have lW' : ∀ C : CompleteNoetherianLocalAlgebra E, IsLift E H wb (maximalIdeal C.R) (push (aM C.R) WE) := fun C =>
    LocalLiftingRing.A.lift_push (f := Algebra.ofId _ _) lW fun o ho => C.lam o (mem_lam.1 ho)
  have rX : ∀ C : CompleteNoetherianLocalAlgebra E, map (LocalLiftingRing.A.rr C) (map (aM C.R) X) = ρb s := fun C => by
    rw [← hX]
    apply Units.ext
    ext i j
    exact LocalLiftingRing.A.residueMap_algebraMap₃ C _
  let β : GL (Fin n) A.R := map (aM A.R) X * γ * (rA s)⁻¹
  have hβ : map (LocalLiftingRing.A.rr A) β = 1 := by
    simp only [β, map_mul, map_inv, rX, th1.one_iff.1 hγ, ((lift_iff A).1 lA).2.2 s hs]
    group
  refine ⟨B, _, f, tn (fun _ => β) (fun _ => 1) 1, Z, ?_, ?_, fun g hg => ?_, hv, hS⟩
  · refine isLift_tensor ((lift_iff B).2 ⟨fun a ha b hb' => ?_, cont_conj₂ _ (cont_cs hc lB.cont), fun x hx => ?_⟩) (lW' B)
    · simp only [cj]
      have := hom_cs hc lB.hom a ha b hb'
      rw [this]
      group
    · have e1 := ((lift_iff B).1 lB).2.2 _ (hc x hx)
      simp only [cj, cs, map_mul, map_inv, rX, e1]
      rw [hom_conj hb hs (hH hx)]
      group
  · refine th1.one_iff.2 ?_
    rw [mt1.map_tensor_rep]
    exact mt1.tensor_eq_one_of_eq_one₂ _ _ _ hβ (map_one _)
  · rw [push_tensor₂, ← tensor_cj_left]
    refine tensor_congr_apply ?_ ?_
    · rw [th1.push_conjRep]
      have e1 : map (f : B.R →+* A.R) (map (aM B.R) X) = map (aM A.R) X := by
        apply Units.ext
        ext i j
        exact f.commutes _
      rw [e1]
      have e2 : push (f : B.R →+* A.R) (cs s ρB) g = cj γ rA (s⁻¹ * g * s) := cl _ (hc g hg)
      simp only [cj, e2, β, hom_conj lA.hom hs (hH hg)]
      group
    · apply Units.ext
      ext i j
      exact f.commutes _

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n c : ℕ}
open Matrix.GeneralLinearGroup (map)

section kron
variable {A : Type} [CommRing A]

lemma kron_pow (M : Matrix (Fin n) (Fin n) A) (D : Matrix (Fin c) (Fin c) A) (k : ℕ) :
    (M ⊗ₖ D) ^ k = (M ^ k) ⊗ₖ (D ^ k) := by
  induction k with
  | zero => simp [Matrix.one_kronecker_one]
  | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]

lemma kron_block (M : Matrix (Fin n) (Fin n) A) (a : Fin c → A) (p : A[X]) (j : Fin c) (i i' : Fin n) :
    (aeval (M ⊗ₖ Matrix.diagonal a) p) (i, j) (i', j) = aeval (a j • M) p i i' := by
  simp only [aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply, kron_pow, Matrix.diagonal_pow,
    Matrix.kroneckerMap_apply, _root_.smul_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

lemma aeval_smul_charpoly_tensor_eq_zero (r : Rep n A) (w : Rep c A) (g : G) (a : Fin c → A) (h : (w g).val = Matrix.diagonal a) (j : Fin c) :
    aeval (a j • (r g).val) (tn r w g).val.charpoly = 0 := by
  have e : aeval ((r g).val ⊗ₖ Matrix.diagonal a) (tn r w g).val.charpoly = 0 := by
    generalize hp : (tn r w g).val.charpoly = p
    have h1 : aeval (tn r w g).val p = 0 := hp ▸ Matrix.aeval_self_charpoly (tn r w g).val
    rw [mt1.tensor_val_eq_reindex_kronecker, h] at h1
    let φ := Matrix.reindexAlgEquiv A A (finProdFinEquiv (m := n) (n := c))
    have h2 : aeval (φ ((r g).val ⊗ₖ Matrix.diagonal a)) p = φ (aeval ((r g).val ⊗ₖ Matrix.diagonal a) p) :=
      Polynomial.aeval_algHom_apply φ.toAlgHom ((r g).val ⊗ₖ Matrix.diagonal a) p
    apply φ.injective
    rw [map_zero, ← h2]
    exact h1
  ext i i'
  rw [← kron_block, e]
  rfl

lemma trace_tensor_val (r : Rep n A) (w : Rep c A) (g : G) :
    (tn r w g).val.trace = (r g).val.trace * (w g).val.trace := by
  rw [mt1.tensor_val_eq_reindex_kronecker, Matrix.coe_reindexAlgEquiv, ← Matrix.trace_kronecker]
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp finProdFinEquiv.symm (fun i => ((r g).val ⊗ₖ (w g).val) i i)
end kron

lemma pow_hom {M : Type} [Monoid M] {H : Subgroup G} {φ : G → M} (h : IsHom H φ) {g : G} (hg : g ∈ H) (k : ℕ) :
    φ (g ^ (k + 1)) = φ g ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, h _ (pow_mem hg _) _ hg, ih, ← pow_succ]

lemma exists_pow_Gal {N : Fld} (fN : FiniteDimensional ℚ N) (g : G) : ∃ k : ℕ, g ^ (k + 1) ∈ Gal N := by
  have hi : (Gal N).index ≠ 0 := by
    have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
    exact Subgroup.index_ne_zero_of_finite
  obtain ⟨k, k0, hk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi g
  exact ⟨k - 1, by rw [Nat.sub_add_cancel (by omega)]; exact hk.2⟩

theorem fin_core {K L Mt : Fld} {T : Finset (Ideal Zb)} {ρb : Rep n (kl l)} {wb : Rep c (kl l)} {WE : Rep c (OE E)}
    {D' : Set (Ideal Zb)} {Ps : Ideal Zb → Prop} {S : Ideal Zb → Rep (n * c) (Ol l) → Prop} {b' : ℕ}
    (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep n (Rv P).R) (Z : ∀ P, Set (Pt (Rv P))) (lv : AreUniversalLocalLifts K ρb Rv ρv)
    (hI : ∀ (A : CompleteNoetherianLocalAlgebra E) (R : Rep (n * c) A.R), IsLift E (Gal L) (tn ρb wb) (maximalIdeal A.R) R →
      Pol (kp L) L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) R →
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D' → (l : Zb) ∉ P → Unram L P R) →
      (∀ P, Ps P → Lim (loc L P) (tn ρb wb) A R (S P)) →
      ∀ g ∈ Gal L, ∀ i, IsIntegral (OE E) ((R g).val.charpoly.coeff i))
    (fK : Fd K) (fL : Fd L) (KL : K ≤ L) (lW : IsLift E (Gal L) wb (maximalIdeal (OE E)) WE)
    (pW : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
      integralCyclotomicChar E g ^ b' * (WE (s * g * s⁻¹)).val.trace = (WE g⁻¹).val.trace) (hb : n - 1 + b' = n * c - 1)
    (uW : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D' → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal L, WE g = 1)
    (uT : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D' → (l : Zb) ∉ P → GreenbergWilesCohomology.Out (kp K) T P)
    (hLoc : ∀ P, Ps P → ∃ (Q : T) (s : G) (X : GL (Fin n) (OE E)), s ∈ Gal K ∧ map (rs E) X = ρb s ∧
      (∀ x ∈ loc L P, s⁻¹ * x * s ∈ loc K Q.1) ∧ ∀ y ∈ Z Q, ∀ σ',
        IsPt (loc L P) (tn (cj (map (aM (Rv Q).R) X) (cs s (ρv Q))) (push (aM (Rv Q).R) WE))
          (y : (Rv Q).R →+* Ql l) σ' → S P σ')
    (dW : ∀ h ∈ Gal Mt, ∃ a : Fin c → (OE E)ˣ, (WE h).val = Matrix.diagonal fun j => (a j : OE E))
    (fMt : FiniteDimensional ℚ Mt) (leMt : Gal Mt ≤ Gal L) (c0 : 0 < c) (hbK : IsHom (Gal K) ρb) :
    ∀ (A : CompleteNoetherianLocalAlgebra E) (rA : Rep n A.R) (γ : T → GL (Fin n) A.R) f, PolarisedTaylorWilesLift (kp K) K T ρb (TaylorWilesData₂.nil E) A rA →
      (∀ P, One A (γ P)) → Cls K ρv rA γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
      ∀ g ∈ Gal K, IsIntegral (OE E) (rA g).val.trace := by
  intro A rA γ f gl hγ hcl hv g hg
  have LK : Gal L ≤ Gal K := Gal_anti KL
  have lA := gl.lift
  set WA : Rep c A.R := push (aM A.R) WE with hWA
  have lWA : IsLift E (Gal L) wb (maximalIdeal A.R) WA :=
    LocalLiftingRing.A.lift_push (f := Algebra.ofId _ _) lW fun o ho => A.lam o (mem_lam.1 ho)
  have trW : ∀ x, (WA x).val.trace = aM A.R (WE x).val.trace := fun x => by
    simp [WA, push, Matrix.trace, map_sum]
  have lR : IsLift E (Gal L) (tn ρb wb) (maximalIdeal A.R) (tn rA WA) :=
    isLift_tensor ⟨fun x hx y hy => lA.hom x (LK hx) y (LK hy), fun N => by
      obtain ⟨U, hU, h⟩ := lA.cont N
      exact ⟨U, hU, fun x hx hx' => h x hx (LK hx')⟩, fun x hx => lA.red x (LK hx)⟩ lWA
  have pR : Pol (kp L) L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) (tn rA WA) := fun s hs hn x hx => by
    have e1 := gl.pol s (Gal_anti (mh1.maximalReal_mono KL) hs) (mh1.not_gal fK.1 fL.1 KL hs hn) x (LK hx)
    have e2 := congrArg (aM A.R) (pW s hs hn x hx)
    rw [map_mul, map_pow] at e2
    rw [trace_tensor_val, trace_tensor_val, trW, trW, ← e1, ← e2, ← hb, pow_add]
    ring
  have uR : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D' → (l : Zb) ∉ P → Unram L P (tn rA WA) := fun P hP hD hl x hx => by
    have h1 := gl.unr P hP (uT P hP hD hl) (fun i => i.elim0) x ⟨hx.1, LK hx.2⟩
    have h2 : WA x = 1 := by
      simp [WA, push, uW P hP hD hl x hx]
    exact mt1.tensor_eq_one_of_eq_one₂ _ _ _ h1 h2
  have lim : ∀ P, Ps P → Lim (loc L P) (tn ρb wb) A (tn rA WA) (S P) := fun P hP => by
    obtain ⟨Q, s, X, hs, hX, hc, hS⟩ := hLoc P hP
    exact lim_of hs (inf_le_right.trans LK) hc (lv Q).1 lA
      ⟨fun a ha b hb => lW.hom a ha.2 b hb.2, fun N => by
        obtain ⟨U, hU, h⟩ := lW.cont N
        exact ⟨U, hU, fun x hx hx' => h x hx hx'.2⟩, fun x hx => lW.red x hx.2⟩ (hγ Q) hX hbK (hcl Q) (hv Q) hS
  have int := hI A _ lR pR uR lim
  obtain ⟨k, hk⟩ := exists_pow_Gal fMt g
  have hL : g ^ (k + 1) ∈ Gal L := leMt hk
  obtain ⟨a, ha⟩ := dW _ hk
  let j₀ : Fin c := ⟨0, c0⟩
  have hWd : (WA (g ^ (k + 1))).val = Matrix.diagonal fun j => aM A.R (a j : OE E) := by
    ext i j
    simp only [WA, push, Matrix.GeneralLinearGroup.map_apply, ha, Matrix.diagonal_apply]
    split_ifs <;> simp
  have kil := aeval_smul_charpoly_tensor_eq_zero rA WA _ _ hWd j₀
  have rp : (rA (g ^ (k + 1))).val = (rA g).val ^ (k + 1) := by
    rw [pow_hom lA.hom hg, Units.val_pow_eq_pow_val]
  rw [rp] at kil
  refine tr_int (rA g).val _ (Matrix.charpoly_monic _) (int _ hL) _ (algebraMap (OE E) A.R (((a j₀)⁻¹ : (OE E)ˣ) : OE E)) ?_ ?_ (k + 1) (by omega) kil
  · rw [← map_mul, Units.inv_mul, map_one]
  · exact isIntegral_algebraMap

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n c : ℕ}
open Matrix.GeneralLinearGroup (map)

section ty
variable {F : Type} [Field F]

lemma aeval_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → F) (p : F[X]) :
    aeval (Matrix.diagonal d) p = Matrix.diagonal fun i => p.eval (d i) := by
  have h1 : aeval (Matrix.diagonal d) p = Matrix.diagonalAlgHom F (aeval d p) :=
    aeval_algHom_apply (Matrix.diagonalAlgHom F) d p
  rw [h1]
  change Matrix.diagonal _ = _
  congr 1
  funext i
  have := aeval_algHom_apply (Pi.evalAlgHom F (fun _ : ι => F) i) d p
  simpa [aeval_def, eval₂_eq_eval_map] using this.symm

lemma jordanTypeEquations_diag (a : Fin n → F) (ai : Function.Injective a) :
    TameTaylorWilesSystems.JordanTypeEquations (fun _ : Fin n => c) a (mt1.rx (Matrix.diagonal a ⊗ₖ (1 : Matrix (Fin c) (Fin c) F))) := by
  have e : mt1.rx (Matrix.diagonal a ⊗ₖ (1 : Matrix (Fin c) (Fin c) F)) =
      Matrix.diagonal fun i : Fin (n * c) => a (finProdFinEquiv.symm i).1 := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    change Matrix.reindex _ _ _ = _
    rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext i
    simp
  rw [e]
  refine ⟨?_, fun I => ?_⟩
  · rw [Matrix.charpoly_diagonal, ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp
  · rw [TameTaylorWilesSystems.TameRingJordanTypes.rkLe_iff]
    have e2 : aeval (Matrix.diagonal fun i : Fin (n * c) => a (finProdFinEquiv.symm i).1) (∏ j ∈ I, (Polynomial.X - C (a j))) =
        Matrix.diagonal fun i : Fin (n * c) => ∏ j ∈ I, (a (finProdFinEquiv.symm i).1 - a j) := by
      rw [aeval_diag]
      congr 1
      funext i
      simp [eval_prod]
    rw [e2, Matrix.rank_diagonal]
    have e3 : Fintype.card {i : Fin (n * c) // ∏ j ∈ I, (a (finProdFinEquiv.symm i).1 - a j) ≠ 0} =
        Fintype.card {p : Fin n × Fin c // p.1 ∉ I} := by
      refine Fintype.card_congr (finProdFinEquiv.symm.subtypeEquiv fun i => ?_)
      rw [Finset.prod_ne_zero_iff]
      constructor
      · intro h z
        exact h _ z (sub_self _)
      · intro h j hj z
        exact h (ai (sub_eq_zero.1 z) ▸ hj)
    rw [e3, Fintype.card_subtype]
    have e4 : (Finset.univ.filter fun p : Fin n × Fin c => p.1 ∉ I) = Iᶜ ×ˢ Finset.univ := by
      ext p; simp
    rw [e4, Finset.card_product, Finset.card_compl, Finset.card_univ]
    simp only [Fintype.card_fin, Finset.sum_const, smul_eq_mul, Nat.sub_mul, le_refl]
end ty

lemma jordanTypeEquations_kronecker_one {F : Type} [Field F] (Xg Z : GL (Fin n) F) (a : Fin n → F) (ai : Function.Injective a)
    (hZ : (Z * Xg * Z⁻¹).val = Matrix.diagonal a) :
    TameTaylorWilesSystems.JordanTypeEquations (fun _ : Fin n => c) a (mt1.rx (Xg.val ⊗ₖ (1 : Matrix (Fin c) (Fin c) F))) := by
  set Dm := Z * Xg * Z⁻¹ with hD
  let r : Rep n F := fun _ => Dm
  let w : Rep c F := fun _ => 1
  have h0 : TameTaylorWilesSystems.JordanTypeEquations (fun _ : Fin n => c) a (tn r w 1).val := by
    have := jordanTypeEquations_diag (c := c) a ai
    rw [mt1.tensor_val_eq_reindex_kronecker]
    change TameTaylorWilesSystems.JordanTypeEquations _ _ (mt1.rx (Dm.val ⊗ₖ (1 : Matrix (Fin c) (Fin c) F)))
    rw [hZ]
    exact this
  have h1 := th3.jordanTypeEquations_conj (tn (fun _ => Z⁻¹) (fun _ => (1 : GL (Fin c) F)) 1) h0
  have e := tensor_cj_left Z⁻¹ r w 1
  have e2 : (tn (cj Z⁻¹ r) w 1).val = mt1.rx (Xg.val ⊗ₖ (1 : Matrix (Fin c) (Fin c) F)) := by
    rw [mt1.tensor_val_eq_reindex_kronecker]
    have : cj Z⁻¹ r 1 = Xg := by simp [cj, r, hD]; group
    rw [this]
    rfl
  rw [← e2, e]
  exact h1

theorem S_type {τy : Rep n (Ol l)} {W : Rep c (Ol l)} {X : GL (Fin n) (Ol l)} {s τP : G} (hW : W τP = 1)
    (a : Fin n → Ql l) (ai : Function.Injective a) (n1 : 1 ≤ n) {e : ℕ} (e0 : 0 < e) (aN : ∀ j, a j ^ e = 1)
    (hX : gen τy (s⁻¹ * τP * s) ^ e = 1) (ht : ∀ t : ℕ, ((gen τy (s⁻¹ * τP * s) ^ t).val).trace = ∑ j, a j ^ t) :
    TameTaylorWilesSystems.JordanTypeEquations (fun _ : Fin n => c) a (gen (tn (cj X (cs s τy)) W) τP).val := by
  obtain ⟨Z, hZ⟩ := diag_of_tr n1 e0 _ a ai aN hX ht
  rw [mt1.gen_tensor_val_of_eq_one hW]
  let X' : GL (Fin n) (Ql l) := map (algebraMap (Ol l) (Ql l)) X
  have e1 : gen (cj X (cs s τy)) τP = X' * gen τy (s⁻¹ * τP * s) * X'⁻¹ := by
    simp only [gen, cj, cs, map_mul, map_inv, X']
  refine jordanTypeEquations_kronecker_one _ (Z * X'⁻¹) a ai ?_
  rw [e1, ← hZ]
  congr 1
  group

theorem box_tensor_conj (hS : K.Sim) {L K : Fld} {Q : Ideal Zb} {s : G} {τ : Rep n (Ol l)} {W : Rep c (Ol l)}
    {X : GL (Fin n) (Ol l)} {M₀ Mw : Multiset ℤ} (t : At l L (s • Q))
    (le : ∀ g ∈ loc L (s • Q), s⁻¹ * g * s ∈ loc K Q) (cτ : PadicHodge.D.cris n l K Q τ)
    (dτ : PadicHodge.D.dR n l K Q τ fun _ => M₀) (cW : PadicHodge.D.cris c l L (s • Q) W) (dW : PadicHodge.D.dR c l L (s • Q) W fun _ => Mw)
    (bd : ∀ z ∈ multisetSumset M₀ Mw, 0 ≤ z ∧ z ≤ ((n * c - 1 : ℕ) : ℤ)) :
    TameTaylorWilesSystems.Box (n * c) (n * c - 1) L (s • Q) (tn (cj X (cs s τ)) W) := by
  have mv := PadicHodge.move (PadicHodge.local_admissibility_laws l) t le τ
  have c1 : PadicHodge.D.cris n l L (s • Q) (cs s τ) := mv.1 cτ
  have d1 : PadicHodge.D.dR n l L (s • Q) (cs s τ) fun _ => M₀ := mv.2 _ dτ
  have r1 : IsRep (loc L (s • Q)) (cs s τ) := c1.1.2.2.2
  have rW : IsRep (loc L (s • Q)) W := cW.1.2.2.2
  have rX := isRep_conjRep₂ r1 X
  have L1 := BreuilKisin.deformationRing_hypotheses_holds.L.res n l L L _ _ (cj X (cs s τ)) t t le_rfl r1 rX (iso_conjRep₂ X _).gen
  have sim := hS l n c L (s • Q) (cj X (cs s τ)) W t rX rW
  exact ⟨sim.1 (L1.1 c1) cW, _, sim.2.1 _ _ (L1.2 _ d1) dW, fun _ _ z hz =>
    ⟨(bd z hz).1, (bd z hz).2⟩⟩

lemma pt_eq {B : CompleteNoetherianLocalAlgebra E} {ρB : Rep n B.R} {X : GL (Fin n) (OE E)} {WE : Rep c (OE E)} {W : Rep c (Ol l)}
    {H H₀ : Subgroup G} {s : G} {y : Pt B} {σ' : Rep (n * c) (Ol l)} {τy : Rep n (Ol l)}
    (hc : ∀ x ∈ H, s⁻¹ * x * s ∈ H₀) (hWE : ∀ g ∈ H, map (coefficientRingInclusion₂ E) (WE g) = W g)
    (p : IsPt H (tn (cj (map (aM B.R) X) (cs s ρB)) (push (aM B.R) WE)) (y : B.R →+* Ql l) σ')
    (q : IsPt H₀ ρB (y : B.R →+* Ql l) τy) :
    ∀ g ∈ H, σ' g = tn (cj (map (coefficientRingInclusion₂ E) X) (cs s τy)) W g := fun g hg => by
  apply gen_inj
  change gen σ' g = gen (tn _ W) g
  rw [← p g hg, mt1.gen_tensor₂, push_tensor₂]
  refine tensor_congr_apply ?_ ?_
  · rw [th1.push_conjRep]
    have e1 : map (y : B.R →+* Ql l) (map (aM B.R) X) = map (algebraMap (Ol l) (Ql l)) (map (coefficientRingInclusion₂ E) X) := by
      apply Units.ext
      ext i j
      exact y.commutes _
    have e2 : push (y : B.R →+* Ql l) (cs s ρB) g = gen τy (s⁻¹ * g * s) := q _ (hc g hg)
    simp only [cj, e1, e2, gen, cs, map_mul, map_inv]
  · change _ = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (W g)
    rw [← hWE g hg]
    apply Units.ext
    ext i j
    exact y.commutes _

end mk1
end PolarisedDeformation
end
end
