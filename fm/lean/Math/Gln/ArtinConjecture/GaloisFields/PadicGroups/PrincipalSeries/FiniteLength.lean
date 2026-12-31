import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.JacquetImage
import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.GeneralisedEigenspace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.PrincipalSeriesStability
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesFiniteLength₂
open ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev TT (x : LocalCorrespondence.LF) (n : ℕ) := MM (F := x.F) x.v n

theorem diag_mul (a : TT x n) (b : GL (Fin n) x.K) (k : Fin n) :
    (a.1 * b).val k k = a.1.val k k * b.val k k := by
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)
  rw [LocalHarmonicAnalysis.Jac.mem_weightLeviGL.1 a.2 k j (fun e => hj (mu_inj e).symm), zero_mul]

theorem diag_ne (a : TT x n) (k : Fin n) : a.1.val k k ≠ 0 := fun h => by
  have e := diag_mul a (a⁻¹ : TT x n).1 k
  rw [h, zero_mul, ← Subgroup.coe_mul, mul_inv_cancel] at e
  simp at e

def normalizedBorelCharacter (C : Fin n → (x.Kˣ →* ℂˣ)) (b : GL (Fin n) x.K) : ℂ :=
  ∏ k : Fin n, cK (C k) (b.val k k) * (‖b.val k k‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2)

def psi (C : Fin n → (x.Kˣ →* ℂˣ)) : TT x n →* ℂ where
  toFun m := normalizedBorelCharacter C m.1
  map_one' := Finset.prod_eq_one fun k _ => by simp [cK]
  map_mul' a b := by
    rw [normalizedBorelCharacter, normalizedBorelCharacter, normalizedBorelCharacter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have ha := diag_ne a k
    have hb := diag_ne b k
    have e : (a * b : TT x n).1.val k k = a.1.val k k * b.1.val k k := diag_mul a b.1 k
    rw [e, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
    simp only [cK, dif_pos ha, dif_pos hb, dif_pos (mul_ne_zero ha hb), Units.mk0_mul, map_mul, Units.val_mul]
    ring

def torusCharacterRep (C : Fin n → (x.Kˣ →* ℂˣ)) : Representation ℂ (TT x n) ℂ where
  toFun m := psi C m • (1 : Module.End ℂ ℂ)
  map_one' := by simp
  map_mul' a b := LinearMap.ext fun z => by simp; ring

def sig (C : Fin n → (x.Kˣ →* ℂˣ)) : Representation ℂ (TT x n) ℂ :=
  LocalHarmonicAnalysis.Jac.tw (torusCharacterRep C) (LocalHarmonicAnalysis.Jac.dl (PrincipalLeviDatum x.v n) 0 (mu n))

theorem nS_sig_eq_psi_mul (C : Fin n → (x.Kˣ →* ℂˣ)) (m : TT x n) (z : ℂ) :
    LocalHarmonicAnalysis.Jac.nS (PrincipalLeviDatum x.v n) 0 (mu n) (sig C) m z = psi C m * z := by
  simp [sig, torusCharacterRep]

theorem sig_smooth (C : Fin n → (x.Kˣ →* ℂˣ)) (h : ∀ᶠ m in 𝓝 (1 : TT x n), psi C m = 1) :
    SymplecticTransfer.Smooth (sig C) :=
  (PrincipalLeviDatum x.v n).smooth_tw (fun _ => LocalHarmonicAnalysis.Jac.dl_eq_one_of_mem_G0)
    (LocalHarmonicAnalysis.Jac.smooth_iff.2 fun z => h.mono fun m e => by simp [torusCharacterRep, e])

theorem gen_or_smooth (C : Fin n → (x.Kˣ →* ℂˣ)) :
    PS C = ⊥ ∨ ∀ᶠ m in 𝓝 (1 : TT x n), psi C m = 1 := by
  by_contra h
  rw [not_or] at h
  refine h.1 (Submodule.span_eq_bot.2 fun f hf => funext fun g => by_contra fun hg => h.2 ?_)
  obtain ⟨hK, he⟩ := hf
  have hc : Continuous fun m : TT x n => g⁻¹ * m.1 * g :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  have h1 := (hK.preimage hc).mem_nhds (x := (1 : TT x n)) (by simp)
  filter_upwards [h1] with m hm
  have e1 : f (m.1 * g) = f g := by
    have := hm g
    simpa [mul_assoc] using this
  have e2 := he m.1 g fun a b hab => LocalHarmonicAnalysis.Jac.mem_weightLeviGL.1 m.2 a b fun e => (ne_of_gt hab) (mu_inj e)
  rw [e1] at e2
  exact (mul_right_cancel₀ hg ((one_mul (f g)).trans e2)).symm

theorem ps_le (C : Fin n → (x.Kˣ →* ℂˣ)) : PS C ≤ NormalizedInductionSpace (sig C) := by
  refine Submodule.span_le.2 fun f hf => ⟨?_, fun m u hu g => ?_⟩
  · refine (congrArg IsOpen (Set.ext fun k => ?_)).mp hf.1
    exact funext_iff.symm
  · have hp : m.1 * u ∈ LocalHarmonicAnalysis.Jac.weightParabolicGL x.v (mu n) := mul_mem m.2.1 (LocalHarmonicAnalysis.Jac.rad_le_par hu)
    have hb : (m.1 * u).val.BlockTriangular id := fun a b hab =>
      hp a b (by simpa [mu] using hab)
    rw [nS_sig_eq_psi_mul]
    refine (hf.2 (m.1 * u) g hb).trans (congrArg (· * f g) (Finset.prod_congr rfl fun k _ => ?_))
    rw [diag_mul m u k, SymplecticTransfer.mem_unipotentRadicalGL.1 hu k k le_rfl, Matrix.one_apply_eq, mul_one]

def Cov (W1 W2 : Submodule ℂ (GL (Fin n) x.K → ℂ)) : Prop :=
  ∀ W, Stab W → W1 ≤ W → W ≤ W2 → W = W1 ∨ W = W2

theorem exists_factor {W1 W2 : Submodule ℂ (GL (Fin n) x.K → ℂ)} (h1 : Stab W1) (h2 : Stab W2) (hlt : W1 < W2)
    (hsm : ∀ f ∈ W2, IsOpen {g | rr g f = f}) (hc : Cov W1 W2) : ∃ τ : LocalCorrespondence.Irr x n, IsFac W1 W2 τ := by
  let B : Submodule ℂ W2 := W1.comap W2.subtype
  let ρ := restrictedRightTranslation W2 h2
  have hB : LocalHarmonicAnalysis.Jac.Inv ρ B := fun g (f : W2) hf => h1 g f.1 hf
  have hs : SymplecticTransfer.Smooth ρ := fun f => (congrArg IsOpen (Set.ext fun g => Subtype.ext_iff.symm)).mp (hsm f.1 f.2)
  have hn : Nontrivial (W2 ⧸ B) := by
    refine Submodule.Quotient.nontrivial_iff.2 fun e => hlt.not_ge fun f hf => ?_
    exact e.ge (Submodule.mem_top (x := (⟨f, hf⟩ : W2)))
  have hi : ∀ A : Submodule ℂ (W2 ⧸ B), (∀ g, ∀ a ∈ A, LocalHarmonicAnalysis.Jac.quo ρ B hB g a ∈ A) → A = ⊥ ∨ A = ⊤ := fun A hA => by
    have hst : Stab ((A.comap B.mkQ).map W2.subtype) := by
      rintro g _ ⟨f, hf, rfl⟩
      exact ⟨ρ g f, hA g _ hf, rfl⟩
    have hz : W1 ≤ (A.comap B.mkQ).map W2.subtype := fun f hf => ⟨⟨f, hlt.le hf⟩, by
      show B.mkQ ⟨f, hlt.le hf⟩ ∈ A
      simp [show B.mkQ ⟨f, hlt.le hf⟩ = 0 from (Submodule.Quotient.mk_eq_zero _).2 hf], rfl⟩
    rcases hc _ hst hz (Submodule.map_subtype_le _ _) with e | e
    · refine .inl ((Submodule.eq_bot_iff _).2 fun a ha => ?_)
      obtain ⟨f, rfl⟩ := B.mkQ_surjective a
      exact (Submodule.Quotient.mk_eq_zero _).2 (e.le ⟨f, ha, rfl⟩)
    · refine .inr (Submodule.eq_top_iff'.2 fun a => ?_)
      obtain ⟨f, rfl⟩ := B.mkQ_surjective a
      obtain ⟨f', hf', e'⟩ := e.ge f.2
      exact Subtype.ext e' ▸ hf'
  obtain ⟨r, hr⟩ := W2.subtype.exists_leftInverse_of_injective W2.ker_subtype
  have hr : ∀ f (hf : f ∈ W2), r f = ⟨f, hf⟩ := fun f hf => LinearMap.congr_fun hr ⟨f, hf⟩
  refine ⟨{ V := W2 ⧸ B, π := LocalHarmonicAnalysis.Jac.quo ρ B hB, smooth := LocalHarmonicAnalysis.Jac.smooth_quo hs hB,
            irr := ?_ }, hlt.le, h1, h2, B.mkQ ∘ₗ r, ?_, ?_, ?_⟩
  · have : Nontrivial (Subrepresentation (LocalHarmonicAnalysis.Jac.quo ρ B hB)) :=
      ⟨⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule ℂ (W2 ⧸ B)) (congrArg Subrepresentation.toSubmodule e)⟩⟩
    exact ⟨fun A => (hi A.toSubmodule fun g a ha => A.apply_mem_toSubmodule g ha).imp
      (fun e => Subrepresentation.toSubmodule_injective e) (fun e => Subrepresentation.toSubmodule_injective e)⟩
  · refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨f, rfl⟩ := B.mkQ_surjective a
    exact ⟨f.1, f.2, by simp [hr f.1 f.2]⟩
  · intro f hf
    simp only [LinearMap.comp_apply, hr f hf]
    exact Submodule.Quotient.mk_eq_zero _
  · intro g f hf
    simp only [LinearMap.comp_apply, hr f hf, hr _ (h2 g f hf)]
    rfl

theorem exists_series (top : Submodule ℂ (GL (Fin n) x.K → ℂ)) (_htop : Stab top)
    (hsm : ∀ f ∈ top, IsOpen {g | rr g f = f}) (r : Submodule ℂ (GL (Fin n) x.K → ℂ) → ℕ)
    (bd : ℕ) (hbd : ∀ W, r W ≤ bd)
    (hr : ∀ W1 W2, Stab W1 → Stab W2 → W1 < W2 → W2 ≤ top → r W1 < r W2) :
    ∀ W, Stab W → W ≤ top → ∃ (m : ℕ) (τ : Fin m → LocalCorrespondence.Irr x n) (S : Fin (m + 1) → Submodule ℂ (GL (Fin n) x.K → ℂ)),
      S 0 = ⊥ ∧ S (Fin.last m) = W ∧ ∀ k : Fin m, IsFac (S k.castSucc) (S k.succ) (τ k) := by
  intro W
  induction hW : r W using Nat.strong_induction_on generalizing W with
  | _ d ih =>
    intro hst hle
    rcases eq_or_ne W ⊥ with rfl | hne
    · exact ⟨0, Fin.elim0, fun _ => ⊥, rfl, rfl, fun k => k.elim0⟩
    let Q : ℕ → Prop := fun j => ∃ W', Stab W' ∧ W' < W ∧ r W' = j
    have hb : Q (r ⊥) := ⟨⊥, fun g f hf => by rw [(Submodule.mem_bot ℂ).1 hf, map_zero]; exact zero_mem _, bot_lt_iff_ne_bot.2 hne, rfl⟩
    obtain ⟨W', hs', hlt', he'⟩ := Nat.findGreatest_spec (P := Q) (hbd ⊥) hb
    obtain ⟨m, τ, S, h0, hl, hS⟩ := ih (r W') (hW ▸ hr W' W hs' hst hlt' hle) W' rfl hs' (hlt'.le.trans hle)
    obtain ⟨t, ht⟩ := exists_factor hs' hst hlt' (fun f hf => hsm f (hle hf)) fun W'' hs'' h1 h2 => by
      by_contra h
      rw [not_or] at h
      have a : W' < W'' := lt_of_le_of_ne h1 (Ne.symm h.1)
      have b : W'' < W := lt_of_le_of_ne h2 h.2
      have := Nat.le_findGreatest (P := Q) (hbd W'') ⟨W'', hs'', b, rfl⟩
      have := hr W' W'' hs' hs'' a (h2.trans hle)
      omega
    refine ⟨m + 1, Fin.snoc τ t, Fin.snoc S W, ?_, by simp, fun k => ?_⟩
    · rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, Fin.snoc_castSucc, h0]
    · induction k using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_last, hl]
        exact ht
      | cast i =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hS i

end ArtinGaloisProofs.PrincipalSeriesFiniteLength₂

open ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.PrincipalSeriesFiniteLength₂ in
theorem ArtinGalois.PrincipalSeriesJacquet.principalSeriesFiniteLength_holds : ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesFiniteLength := by
  unfold ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesFiniteLength
  intro x n C
  have hst : Stab (PS C) := ArtinGalois.PrincipalSeriesJacquet.pSStab_holds x n C
  rcases gen_or_smooth C with h | h
  · exact ⟨0, Fin.elim0, fun _ => ⊥, rfl, h.symm, fun k => k.elim0⟩
  have hs := sig_smooth C h
  have := fd hs
  obtain ⟨m, τ, S, a, b, c⟩ := exists_series (PS C) hst
    (fun f hf => (ps_le C hf).1) (fun W => Module.finrank ℂ (Phi (sig C) W))
    _ (fun W => Submodule.finrank_le _)
    (fun W1 W2 h1 h2 hlt hle => Submodule.finrank_lt_finrank_of_lt
      (phi_lt hs hlt (hle.trans (ps_le C)) (fun g f hf => h1 g f hf) fun g f hf => h2 g f hf))
    (PS C) hst le_rfl
  exact ⟨m, τ, S, a, b, c⟩
