import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.ArchimedeanDimensions
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalParameterResInd
open ArtinGalois.Par
open LocalCorrespondence (lf WD)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem pl : Nonempty (RamanujanSelberg.Pl F) := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩

theorem cast_par {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) : par (h ▸ V : WD x m) = par V := by
  subst h; rfl
theorem cast_unr {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) {V : WD x n} (hV : V.Unr) : (h ▸ V : WD x m).Unr := by
  subst h; exact hV

theorem family_iso_iff {φ ψ : Fam F} :
    IsLocallyIsomorphicFamily φ ψ ↔ InfEq φ ψ ∧ φ.n = ψ.n ∧ ∀ v, par (φ.fin v) = par (ψ.fin v) := by
  constructor
  · rintro ⟨hi, h, hv⟩
    exact ⟨hi, h, fun v => (cast_par h _).symm.trans ((iso_iff _ _).1 (hv v))⟩
  · rintro ⟨hi, h, hv⟩
    exact ⟨hi, h, fun v => (iso_iff _ _).2 ((cast_par h _).trans (hv v))⟩

theorem family_iso_symm {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) : IsLocallyIsomorphicFamily ψ φ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := family_iso_iff.1 h
  exact family_iso_iff.2 ⟨⟨h1.symm, h2.symm⟩, h3.symm, fun v => (h4 v).symm⟩

theorem sameSemisimplification_of_family_iso {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) : SameSemisimplification φ ψ := by
  obtain ⟨n, fin, re, co, dR, dC, u⟩ := φ
  obtain ⟨n', fin', re', co', dR', dC', u'⟩ := ψ
  obtain ⟨hi, h3, hv⟩ := h
  change n = n' at h3
  subst h3
  exact ⟨fun v => funext fun w => iso_tr (hv v) w, hi⟩

theorem infinite_eq_of_real_of_complex {φ ψ : Fam F} (hr : ∀ w hw, φ.re w hw = ψ.re w hw) (hc : ∀ w hw, φ.co w hw = ψ.co w hw) :
    InfEq φ ψ := ⟨funext fun w => funext (hr w), funext fun w => funext (hc w)⟩

theorem ofForm_of_family_iso {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) (hf : OfForm r f φ) :
    OfForm r f ψ := by
  obtain ⟨n, fin, re, co, dR, dC, u⟩ := φ
  obtain ⟨n', fin', re', co', dR', dC', u'⟩ := ψ
  obtain ⟨⟨h1, h2⟩, h3, hv⟩ := h
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  obtain ⟨h, π, χ, hπ, hr, hx, hR, hC⟩ := hf
  exact ⟨h, π, χ, hπ, hr, fun v => (iso_iff _ _).2 (((iso_iff _ _).1 (hv v)).symm.trans ((iso_iff _ _).1 (hx v))), hR, hC⟩

theorem ofSum_of_family_iso {r : LocalCorrespondence.Rec} {S : RamanujanSelberg.RealIsobaricSum F} {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) (hS : OfSum r S φ) :
    OfSum r S ψ := by
  obtain ⟨⟨h1, h2⟩, -, hv⟩ := family_iso_iff.1 h
  obtain ⟨θ, hθ, hs, hR, hC⟩ := hS
  refine ⟨θ, hθ, fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [sum_iff, ← hv v]; exact (sum_iff _ _ _).1 (hs v)
  · rw [← h1]; exact hR w hw
  · rw [← h2]; exact hC w hw

theorem single_iff {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {φ : Fam F} : OfSum r (single f) φ ↔ OfForm r f φ := by
  constructor
  · rintro ⟨θ, hθ, hs, hR, hC⟩
    refine ofForm_of_family_iso (family_iso_iff.2 ⟨infinite_eq_of_real_of_complex (fun w hw => ?_) (fun w hw => ?_), ?_, fun v => ?_⟩) (hθ (0 : Fin 1))
    · refine Eq.symm ((hR w hw).trans ?_)
      show (∑ i : Fin 1, _) = _
      simp [single]
    · refine Eq.symm ((hC w hw).trans ?_)
      show (∑ i : Fin 1, _) = _
      simp [single]
    · obtain ⟨v⟩ := pl (F := F)
      exact ((hs v).1.trans (Fin.sum_univ_one _)).symm
    · refine Eq.symm (((sum_iff _ _ _).1 (hs v)).trans ?_)
      show (∑ i : Fin 1, _) = _
      simp [single]
  · intro h
    refine ⟨fun _ => φ, fun _ => h, fun v => (sum_iff _ _ _).2 ?_, fun w hw => ?_, fun w hw => ?_⟩
    · show _ = ∑ i : Fin 1, _
      simp [single]
    · show _ = ∑ i : Fin 1, _
      simp [single]
    · show _ = ∑ i : Fin 1, _
      simp [single]

theorem exists_local_ext_over {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (h : w.under (𝓞 F) = v) :
    ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over := by
  subst h; exact (WeilDeligneDictionary.gExt F K).1 w

theorem over_f {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} {e e' : LocalCorrespondence.Ext (lf v) (lf w)} (he : e.Over) (he' : e'.Over) :
    e.f = e'.f :=
  RingHom.ext (congrFun (ArtinGaloisProofs.e_deg.eq_on e.cont e'.cont fun a => (he a).trans (he' a).symm))

theorem deg_v {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (h : w.under (𝓞 F) = v) {e : LocalCorrespondence.Ext (lf v) (lf w)} (he : e.Over) :
    e.deg = w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) ∧
      (lf w).q = (lf v).q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  subst h; exact ArtinGaloisProofs.e_deg.deg_eq w e he

theorem q_gt (v : RamanujanSelberg.Pl F) : 1 < (lf v).q := NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem fib_fin (v : RamanujanSelberg.Pl F) : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}.Finite := RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v

theorem sum_deg (v : RamanujanSelberg.Pl F) [Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}]
    (e : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, LocalCorrespondence.Ext (lf v) (lf w.1)) (he : ∀ w, (e w).Over) :
    ∑ w, (e w).deg = Module.finrank F K := by
  rw [← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (K := K) v, Finset.sum_subtype (p := fun w : RamanujanSelberg.Pl K => w.under (𝓞 F) = v) _
    (fun w => Set.Finite.mem_toFinset _)]
  exact Finset.sum_congr rfl fun w _ => (deg_v w.2 (he w)).1

theorem ae_over {P : RamanujanSelberg.Pl K → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → P w := by
  rw [eventually_cofinite] at h ⊢
  refine (h.image fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨w, hw, hP⟩ := hv
  exact ⟨w, hP, hw⟩

theorem ram_ae : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  have hf := Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))
  filter_upwards [hf.compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)

theorem ae_under {P : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, P (w.under (𝓞 F)) := by
  rw [eventually_cofinite] at h ⊢
  exact h.preimage' fun v _ => fib_fin v

end ArtinGaloisProofs.LocalParameterResInd
