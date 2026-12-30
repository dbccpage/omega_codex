import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantEqualityAllPlaces
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (nrm)

theorem det_one {m : ℕ} (hm : m = 1) (B : Matrix (Fin m) (Fin m) ℂ) : B.charpoly.roots = {B.det} := by
  subst hm
  simp [Matrix.charpoly]

theorem det_eq_mul_det_of_intertwine_size_one {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) (J : Matrix (Fin n) (Fin m) ℂ)
    (c : ℂ) (hn : n = m) (hm : m = 1) (hr : LinearMap.range J.mulVecLin = ⊤) (h : A * J = c • (J * B)) :
    A.det = c * B.det := by
  subst hn hm
  have hJ : J 0 0 ≠ 0 := by
    intro e
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 hr (fun _ => 1)
    have := congrFun hy 0
    simp [Matrix.mulVec, dotProduct, e] at this
  rw [Matrix.det_fin_one, Matrix.det_fin_one]
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply] at this
  exact mul_right_cancel₀ hJ (by linear_combination this)

theorem det_conj {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (g : GL (Fin n) ℂ) (h : A * g.val = g.val * B) :
    A.det = B.det := by
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at this
  exact mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero this

theorem det_tr {x : LocalCorrespondence.LF} (hW : ArtinGalois.EL.WDa) {n m : ℕ} (V : WD x n) (U : WD x m) (h : V.tr = U.tr) (w : x.W) :
    (V.ρ w).det = (U.ρ w).det := by
  obtain ⟨rfl, g, hg⟩ := (hW x).1 n m V U h
  exact det_conj _ _ g (hg w)

theorem norm_unif {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) (ϖ : (lf v).Kˣ) (h : RamanujanSelberg.Unif v ϖ) :
    ‖(ϖ : (lf v).K)‖ = ((lf v).q : ℝ) ^ (-1 : ℤ) := by
  rw [FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  erw [h]
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp only [LocalCorrespondence.LF.q]
  erw [WithZero.unzero_coe]
  simp

theorem exists_phi {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (v : RamanujanSelberg.Pl F) :
    ∃ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 := by
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  obtain ⟨Φ, hΦ⟩ := (ha (lf v)).1 ϖ
  refine ⟨Φ, ?_⟩
  have h := (ha (lf v)).2.1 Φ
  rw [hΦ, norm_unif v ϖ hϖ] at h
  have hq : (1 : ℝ) < (lf v).q := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  exact (zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne' h).symm

theorem q_gt {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) : (1 : ℝ) < (lf v).q := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm v

theorem nrm_ne {x : LocalCorrespondence.LF} (s : ℂ) (w : x.W) : nrm s w ≠ 0 := fun e => by
  have hq : (1 : ℕ) < x.q := HeightOneSpectrum.one_lt_absNorm x.v
  unfold LocalCorrespondence.LF.nrm at e
  rw [Complex.cpow_eq_zero_iff, Nat.cast_eq_zero] at e
  omega

theorem rank_one {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec} {S : RamanujanSelberg.RealIsobaricSum F} {ω : Fam F}
    (h1 : S.rank = 1) (hS : OfSum r S ω) : ∃ (f : RamanujanSelberg.Form F) (t : ℝ) (θ : Fam F), f.n = 1 ∧ θ.n = 1 ∧ OfForm r f θ ∧
      ∀ v w, ((ω.fin v).ρ w).det = nrm (t : ℂ) w * ((θ.fin v).ρ w).det := by
  obtain ⟨k, f, t⟩ := S
  obtain ⟨θ, hθ, hsum, -, -⟩ := hS
  change ∑ i, (f i).n = 1 at h1
  have hk : k = 1 := by
    refine le_antisymm ?_ ?_
    · calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i, (f i).n := Finset.sum_le_sum fun i _ => (f i).pos
        _ = 1 := h1
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h1
      · exact hk
  subst hk
  have hn : (f 0).n = 1 := by simpa using h1
  obtain ⟨hd, -⟩ := hθ 0
  have hθn : (θ 0).n = 1 := hd.symm.trans hn
  refine ⟨f 0, t 0, θ 0, hn, hθn, hθ 0, fun v w => ?_⟩
  obtain ⟨hd', j, hj, hw⟩ := hsum v
  refine det_eq_mul_det_of_intertwine_size_one _ _ (j 0) _ (by simpa using hd') hθn ?_ ((hw 0).2 w)
  rw [eq_top_iff, ← hj]
  exact iSup_le fun i => by rw [Fin.eq_zero i]

theorem sph_of {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {θ : Fam F} (h : OfForm r f θ) :
    Sph f.φ := by
  obtain ⟨-, π, ψ, hπ, -⟩ := h
  exact hπ.2.2.mono fun v ⟨b, hb, _⟩ => ⟨b, hb⟩

theorem norm_det {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {f : RamanujanSelberg.Form F} {θ : Fam F} (hk : HeckeCharacterRankOneForm)
    (hn : f.n = 1) (h : ∀ v (w : (lf v).W) g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal f.n (a (lf v) w))) = ((θ.fin v).ρ w).det * f.φ g)
    (v : RamanujanSelberg.Pl F) (w : (lf v).W) : f.φ 1 ≠ 0 ∧ ‖((θ.fin v).ρ w).det‖ = 1 := by
  obtain ⟨n, pos, φ, hc⟩ := f
  change n = 1 at hn
  subst hn
  obtain ⟨χ, -, e⟩ := (hk F).2 φ hc
  have h0 : φ 1 ≠ 0 := fun z => hc.ne (funext fun g => by rw [e g, z, zero_mul]; rfl)
  refine ⟨h0, ?_⟩
  have := congrArg (‖·‖) (h v w 1)
  simp only [one_mul] at this
  rw [e, norm_mul, Circle.norm_coe, mul_one, norm_mul] at this
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 h0)).1 this.symm

theorem sat_det {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {θ : Fam F}
    (hN : ∀ v a, RamanujanSelberg.Sat v f.φ a → (θ.fin v).Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ((θ.fin v).ρ Φ).charpoly.roots = a)
    (hθ : θ.n = 1) (h : OfForm r f θ) : ∀ᶠ v in cofinite, ∀ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 →
      sat f.φ v = {((θ.fin v).ρ Φ).det} := by
  filter_upwards [sph_of h] with v hv Φ hΦ
  rw [sat, dif_pos hv, ← (hN v _ hv.choose_spec).2 Φ hΦ]
  exact det_one hθ _

end ArtinGaloisProofs.DeterminantEqualityAllPlaces

open ArtinGaloisProofs.DeterminantEqualityAllPlaces ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate in
theorem ArtinGalois.EN.nDetEq_holds : ArtinGalois.EN.NDetEq := by
  intro hM hB a ε r hr F _ _ φ ψ hnear hφ hψ v₀ w₀
  have hW : ArtinGalois.EL.WDa := ArtinGalois.EL.weilRepFirstReduction_holds hM.llc
  obtain ⟨S, ω, h1, hS, hdφ, -, -⟩ := hφ
  obtain ⟨S', ω', h1', hS', hdψ, -, -⟩ := hψ
  obtain ⟨f, t, θ, hn, hθn, hf, hω⟩ := rank_one h1 hS
  obtain ⟨f', t', θ', hn', hθn', hf', hω'⟩ := rank_one h1' hS'
  have hc := (hM.compOne a ε r hr F f θ hn hf).1
  have hc' := (hM.compOne a ε r hr F f' θ' hn' hf').1
  have ha : LocalCorrespondence.IsArt a := hr.1
  have hev : ∀ᶠ v in cofinite, ∀ w, LocalCorrespondence.LF.nrm (t : ℂ) w * ((θ.fin v).ρ w).det =
      LocalCorrespondence.LF.nrm (t' : ℂ) w * ((θ'.fin v).ρ w).det := by
    filter_upwards [hnear] with v hv w
    rw [← hω, ← hω', ← hdφ, ← hdψ]
    exact det_tr hW _ _ hv w
  have ht : t = t' := by
    have : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨v, hv⟩ := hev.exists
    obtain ⟨Φ, hΦ⟩ := exists_phi ha v
    have e := congrArg (‖·‖) (hv Φ)
    have hq := q_gt v
    simp only [norm_mul, (norm_det hB.hk hn hc v Φ).2, (norm_det hB.hk hn' hc' v Φ).2, mul_one, LocalCorrespondence.LF.nrm, hΦ] at e
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast zero_lt_one.trans hq),
      Complex.norm_natCast_cpow_of_pos (by exact_mod_cast zero_lt_one.trans hq)] at e
    have e' := (Real.strictMono_rpow_of_base_gt_one hq).injective e
    simpa using e'
  subst ht
  have hNf := hB.nearPar a ε r hr F f θ hf
  have hNf' := hB.nearPar a ε r hr F f' θ' hf'
  have hff : ArtinGalois.Pair.Near f f' := by
    filter_upwards [hev, sat_det hNf.2.1 hθn hf, sat_det hNf'.2.1 hθn' hf'] with v hv hs hs' m _
    obtain ⟨Φ, hΦ⟩ := exists_phi ha v
    have e := mul_left_cancel₀ (ArtinGaloisProofs.DeterminantEqualityAllPlaces.nrm_ne _ Φ) (hv Φ)
    simp only [cuspFormDatum, hs Φ hΦ, hs' Φ hΦ, e]
  have hfθ : OfForm r f' θ := hNf.1 f' (sph_of hf') hff
  have hx := (hM.compOne a ε r hr F f' θ hn' hfθ).1 v₀ w₀ 1
  rw [hc' v₀ w₀ 1] at hx
  rw [hdφ, hdψ, hω, hω', mul_right_cancel₀ (norm_det hB.hk hn' hc' v₀ w₀).1 hx]
