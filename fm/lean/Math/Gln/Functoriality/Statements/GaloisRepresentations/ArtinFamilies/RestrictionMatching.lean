import Gln.Functoriality.Statements.Statements.Cuspidality.ArtinMackeyStatements
import Gln.Functoriality.Statements.NumberFields.Places.Fibres
import Gln.Functoriality.Statements.NumberFields.Places.GaloisAction
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality.MatchingFamilyInduction
section base
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

def Fr (σ : Gal(L/F)) (w : Pl L) (m : ℕ) : Prop := ∀ x : 𝓞 L, σ • x - x ^ m ∈ w.asIdeal

theorem fr_mk {σ : Gal(L/F)} {w : Pl L} {m : ℕ} (h : Fr σ w m) (x : 𝓞 L) :
    Ideal.Quotient.mk w.asIdeal (σ • x) = Ideal.Quotient.mk w.asIdeal x ^ m := by
  rw [← map_pow]; exact Ideal.Quotient.eq.2 (h x)

theorem fr_of_mk {σ : Gal(L/F)} {w : Pl L} {m : ℕ}
    (h : ∀ x : 𝓞 L, Ideal.Quotient.mk w.asIdeal (σ • x) = Ideal.Quotient.mk w.asIdeal x ^ m) : Fr σ w m :=
  fun x => Ideal.Quotient.eq.1 (by rw [map_pow]; exact h x)

theorem fr_pow {σ : Gal(L/F)} {w : Pl L} {m : ℕ} (h : Fr σ w m) (n : ℕ) : Fr (σ ^ n) w (m ^ n) := by
  refine fr_of_mk fun x => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, fr_mk h, ih, ← pow_mul, pow_succ]

theorem fr_conj {σ : Gal(L/F)} {w : Pl L} {m : ℕ} (h : Fr σ w m) (x : Gal(L/F)) :
    Fr (x * σ * x⁻¹) (InducedFamilyMackeyFormula.act x w) m := by
  intro y
  rw [InducedFamilyMackeyFormula.act_asIdeal, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have := h (x⁻¹ • y)
  simpa [smul_sub, mul_smul, smul_pow'] using this

theorem fr_inertia {σ τ : Gal(L/F)} {w : Pl L} {m : ℕ} (hσ : Fr σ w m) (hτ : Fr τ w m) :
    σ * τ⁻¹ ∈ w.asIdeal.inertia Gal(L/F) := by
  intro x
  simpa [mul_smul] using sub_mem (hσ (τ⁻¹ • x)) (hτ (τ⁻¹ • x))

theorem fr_uniq [IsGalois F L] {w : Pl L} (hw : w.asIdeal.ramificationIdx (𝓞 F) = 1) {σ τ : Gal(L/F)} {m : ℕ}
    (hσ : Fr σ w m) (hτ : Fr τ w m) : σ = τ := by
  have := InducedFamilyMackeyFormula.smulComm (F := F) (K := L)
  have := ArtinSatoTate.ProfiniteGaloisAction.inv F L
  let p := (w.under (𝓞 F)).asIdeal
  have := w.isMaximal
  have : p.IsMaximal := (w.under (𝓞 F)).isMaximal
  have : w.asIdeal.LiesOver p := ⟨rfl⟩
  let _ : Field (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.field _
  let _ : Field (𝓞 F ⧸ p) := Ideal.Quotient.field _
  have : Finite (𝓞 F ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot _ (w.under (𝓞 F)).ne_bot
  let _ := Fintype.ofFinite (𝓞 F ⧸ p)
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have hI : w.asIdeal.inertia Gal(L/F) = ⊥ := by
    rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn p,
      Ideal.ramificationIdxIn_eq_ramificationIdx p w.asIdeal Gal(L/F), hw]
  have h3 := fr_inertia hσ hτ
  rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at h3
  exact h3

theorem cardEq (w : Pl L) :
    Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) = Ideal.absNorm (w.under (𝓞 F)).asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

theorem fr_ex [IsGalois F L] (w : Pl L) : ∃ σ : Gal(L/F), Fr σ w (Ideal.absNorm (w.under (𝓞 F)).asIdeal) := by
  have := InducedFamilyMackeyFormula.smulComm (F := F) (K := L)
  have := ArtinSatoTate.ProfiniteGaloisAction.inv F L
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(L/F) w.asIdeal
  refine ⟨σ, fun x => ?_⟩
  have := hσ x
  rw [cardEq] at this
  exact this

theorem frobOver_iff (v : Pl F) (σ : Gal(L/F)) :
    FrobOver L v σ ↔ ∃ w : Pl L, w.under (𝓞 F) = v ∧ Fr σ w (Ideal.absNorm v.asIdeal) := Iff.rfl
end base
section tower
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

theorem under_under (w : Pl L) : (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) :=
  HeightOneSpectrum.ext (Ideal.under_under _)

theorem actsAsPowerModulo_restrictScalars_iff {σ : Gal(L/K)} {w : Pl L} {m : ℕ} : Fr σ w m ↔ Fr (σ.restrictScalars F) w m := Iff.rfl

theorem restrictScalars_pow₂ (σ : Gal(L/K)) (k : ℕ) : (σ ^ k).restrictScalars F = (σ.restrictScalars F) ^ k := by
  exact map_pow (AlgEquiv.restrictScalarsHom F : Gal(L/K) →* Gal(L/F)) σ k

theorem norm_tower (w : Pl L) : Ideal.absNorm (w.under (𝓞 K)).asIdeal =
    Ideal.absNorm (w.under (𝓞 F)).asIdeal ^ (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) := by
  have h := ((extension_family_identities F K).deg (w.under (𝓞 K))).2.2
  rw [under_under] at h
  unfold q at h
  exact_mod_cast h

theorem restrictScalars_eq_pow_inertiaDeg [IsGalois F L] {w : Pl L} (hw : w.asIdeal.ramificationIdx (𝓞 F) = 1) {σ : Gal(L/K)} {φ : Gal(L/F)}
    (hσ : Fr σ w (Ideal.absNorm (w.under (𝓞 K)).asIdeal)) (hφ : Fr φ w (Ideal.absNorm (w.under (𝓞 F)).asIdeal)) :
    σ.restrictScalars F = φ ^ (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) := by
  refine fr_uniq hw (actsAsPowerModulo_restrictScalars_iff.1 hσ) ?_
  rw [norm_tower (F := F)]
  exact fr_pow hφ _

theorem clause1 [IsGalois F L] (θ : Gal(L/F) → ℂ) (a : Fam F) (h : MatchesFrobeniusPowers θ a) :
    MatchesFrobeniusPowers (fun g : Gal(L/K) => θ (g.restrictScalars F)) (bc K a) := by
  have hu := (extension_family_identities F K).up _ (h.and (extension_family_identities F L).unr)
  refine hu.mono fun u hvr σ hσ k => ?_
  obtain ⟨hv, hr⟩ := hvr
  obtain ⟨w, hwu, hσw⟩ := hσ
  subst hwu
  obtain ⟨φ, hφ⟩ := fr_ex (F := F) w
  have e := restrictScalars_eq_pow_inertiaDeg (hr w (under_under (K := K) w).symm) hσw hφ
  have hφv : FrobOver L ((w.under (𝓞 K)).under (𝓞 F)) φ := ⟨w, (under_under (K := K) w).symm, by rw [under_under (K := K)]; exact hφ⟩
  show θ ((σ ^ k).restrictScalars F) = (((a ((w.under (𝓞 K)).under (𝓞 F))).map
    (· ^ (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F))).map (· ^ k)).sum
  rw [restrictScalars_pow₂, e, ← pow_mul, hv φ hφv, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [pow_mul]
end tower
end TransferCuspidality.MatchingFamilyInduction
