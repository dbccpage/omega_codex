import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.GaloisConjugates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFibres
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Par ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

section chars
variable {F : Type} [Field F] [NumberField F]

theorem char_norm (χ : RamanujanSelberg.Form F) (h1 : χ.n = 1) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v χ.φ a) (m : ℕ) :
    ‖cuspFormDatum χ v m‖ = 1 := by
  obtain ⟨n, pn, φ, hc⟩ := χ
  dsimp only at h1 ha
  subst h1
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 ha.1
  show ‖ps (sat φ v) m‖ = 1
  rw [ArtinGaloisProofs.e_tw.sat_eq hc.ne ha]
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  have h := ha.2.2 ϖ hϖ 1 le_rfl 1
  rw [ArtinGaloisProofs.e_tw.hecke_one ha.2.1, one_mul] at h
  have e := ArtinGaloisProofs.e_tw.chr_norm hc (Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 ϖ)))
  rw [ArtinGaloisProofs.e_tw.chr_det, h] at e
  simp [ArtinGaloisProofs.e_tw.chi_one hc, Multiset.esymm, Multiset.powersetCard_one] at e
  simp [ps, e]

theorem char_inv (χ : RamanujanSelberg.Form F) (h1 : χ.n = 1) (hs : Sph χ.φ) :
    ∀ᶠ v in cofinite, ∀ m, star (cuspFormDatum χ v m) * cuspFormDatum χ v m = 1 := by
  filter_upwards [hs] with v hv m
  obtain ⟨a, ha⟩ := hv
  rw [Complex.star_def, Complex.conj_mul', char_norm χ h1 ha m]
  simp

theorem mul_cancel_char {χ : RamanujanSelberg.Form F} (h1 : χ.n = 1) (hs : Sph χ.φ) {a b : Dat F}
    (h : EqAtAlmostAllPlaces (a * cuspFormDatum χ) (b * cuspFormDatum χ)) : EqAtAlmostAllPlaces a b := by
  filter_upwards [h, char_inv χ h1 hs] with v hv hi m hm
  have e := hv m hm
  simp only [Pi.mul_apply] at e
  exact mul_right_cancel₀ (fun h0 => by simpa [h0] using hi m) e

theorem rank_eq_of_ae_eq_conjugate_datum {t : F ≃ₐ[ℚ] F} {f g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hg : Sph g.φ)
    (h : EqAtAlmostAllPlaces (cuspFormDatum g) (conjugateDatum t (cuspFormDatum f))) : g.n = f.n := by
  obtain ⟨w, ⟨a, ha⟩, ⟨b, hb⟩, hw⟩ := (hg.and ((eventually_cofinite_conjugate_place (t := t) hf).and h)).exists
  have e : sat g.φ w = sat f.φ (cj t w) := by
    rw [ArtinGaloisProofs.e_tw.sat_eq g.cusp.ne ha, ArtinGaloisProofs.e_tw.sat_eq f.cusp.ne hb]
    refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne ha) (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne hb) fun m hm => ?_
    have := hw m hm
    simpa [cuspFormDatum, conjugateDatum, ArtinGaloisProofs.e_tw.sat_eq g.cusp.ne ha, ArtinGaloisProofs.e_tw.sat_eq f.cusp.ne hb] using this
  rw [ArtinGaloisProofs.e_tw.sat_eq g.cusp.ne ha, ArtinGaloisProofs.e_tw.sat_eq f.cusp.ne hb] at e
  rw [← ha.1, e, hb.1]

theorem char_quot (hone : One) (hd : WeakTransferIffDataEq) (htw : InducedDatumApproximation.Tw) (t : F ≃ₐ[ℚ] F) (ξ₀ : RamanujanSelberg.Form F) (h1 : ξ₀.n = 1)
    (hs : Sph ξ₀.φ) : ∃ ξ : RamanujanSelberg.Form F, ξ.n = 1 ∧ Sph ξ.φ ∧ EqAtAlmostAllPlaces (conjugateDatum t (cuspFormDatum ξ₀)) (cuspFormDatum ξ₀ * cuspFormDatum ξ) := by
  obtain ⟨c, hc, hce⟩ := conj_form hone hd t ξ₀ hs
  obtain ⟨htw1, htw2, -⟩ := htw F
  obtain ⟨s, hs', hsn, hse⟩ := htw2 ξ₀ hs
  obtain ⟨ξ, hξ, hξn, hξe⟩ := htw1 c s hc hs' (hsn.trans h1)
  refine ⟨ξ, hξn.trans ((rank_eq_of_ae_eq_conjugate_datum hs hc hce).trans h1), hξ, ?_⟩
  filter_upwards [hce, hse, hξe, char_inv ξ₀ h1 hs] with w h₁ h₂ h₃ h₄ m hm
  simp only [Pi.mul_apply]
  rw [h₃ m hm]
  simp only [Pi.mul_apply]
  rw [h₂ m hm, ← h₁ m hm, Pi.star_apply, Pi.star_apply]
  linear_combination (-(cuspFormDatum c w m)) * h₄ m

end chars

section local'
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F]

theorem par_exists (hco : Comp) (hox : OpsEx) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (f : RamanujanSelberg.Form F) (hf : Sph f.φ) :
    ∃ φ : Fam F, OfForm r f φ := by
  obtain ⟨φ, hφ⟩ := (hco a ε r hL F (single f) fun _ => hf).1
  exact ⟨φ, ((hox a ε r hL F F).2.2.2.2.2 f φ).1 hφ⟩

theorem unramified_of_tensor_unramified_of_dim_eq_one {x : LocalCorrespondence.LF} {n m l : ℕ} (hm : m = 1) {V : WD x n} {V' : WD x m} {U : WD x l} (hn : 0 < n)
    (hV : V.Unr) (hU : U.Unr) (h : WD.IsTensorProductWD V V' U) : V'.Unr := by
  subst hm
  exact character_unramified_of_tensor_unramified hn hV hU h

theorem xi_unr (hco : Comp) (hox : OpsEx) (hct : CompTw) (hnp : NearPar) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {T P ξ : RamanujanSelberg.Form F}
    (hT : Sph T.φ) (hP : Sph P.φ) (hξ : Sph ξ.φ) (hn : ξ.n = 1) (he : EqAtAlmostAllPlaces (cuspFormDatum P) (cuspFormDatum T * cuspFormDatum ξ))
    {w : RamanujanSelberg.Pl F} {b b' : Multiset ℂ} (hb : RamanujanSelberg.Sat w T.φ b) (hb' : RamanujanSelberg.Sat w P.φ b') : Unr w ξ.φ := by
  obtain ⟨φ, hφ⟩ := par_exists hco hox hL T hT
  obtain ⟨c, hc⟩ := par_exists hco hox hL ξ hξ
  obtain ⟨η, hη⟩ := ((hox a ε r hL F F).1 φ c).1
  have hPη : OfForm r P η := (hct a ε r hL F T P φ η hφ hP).2 ξ c hn hc hη he
  refine ((hnp a ε r hL F ξ c hc).2.2.1 w).1 ?_
  have h1 : φ.n = T.n := hφ.1.symm
  exact unramified_of_tensor_unramified_of_dim_eq_one (hc.1.symm.trans hn) (h1 ▸ T.pos) (((hnp a ε r hL F T φ hφ).2.1 w b hb).1)
    (((hnp a ε r hL F P η hPη).2.1 w b' hb').1) (hη.1 w)

theorem near_le_one (hnp : NearPar) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {π : RamanujanSelberg.Form F} (hπ : Sph π.φ) {φ X : Fam F}
    (hn : φ.n = π.n) {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) (hX : OfSum r S X) {u : RamanujanSelberg.Pl F} {b : Multiset ℂ}
    (hb : RamanujanSelberg.Sat u π.φ b) {Φ : (lf u).W} (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (hm : ∀ μ : (lf u).W →* ℂˣ, (∀ w, LocalCorrespondence.LF.deg w = 0 → μ w = 1) → mult (X.fin u) μ = mult (φ.fin u) μ) :
    (Finset.univ.filter fun i => Pair.Near (S.f i) π).card ≤ 1 := by
  obtain ⟨θ, hθ, hsum, -⟩ := hX
  refine Finset.card_le_one.2 fun i hi k hk => ?_
  by_contra hne
  have hfull : ∀ i, Pair.Near (S.f i) π →
      (θ i).n = π.n ∧ ∃ s : Finset ℂˣ, (θ i).n ≤ ∑ z ∈ s, mult ((θ i).fin u) (unramifiedCharacter z) := by
    intro i hi
    have h := (hnp a ε r hL F (S.f i) (θ i) (hθ i)).1 π hπ hi
    exact ⟨h.1.symm, unr_full _ (((hnp a ε r hL F π (θ i) h).2.1 u b hb).1) hΦ⟩
  obtain ⟨hni, si, hsi⟩ := hfull i (Finset.mem_filter.1 hi).2
  obtain ⟨hnk, sk, hsk⟩ := hfull k (Finset.mem_filter.1 hk).2
  have h1 : ∀ z : ℂˣ, mult ((θ i).fin u) (unramifiedCharacter z) + mult ((θ k).fin u) (unramifiedCharacter z) ≤ mult (φ.fin u) (unramifiedCharacter z) := by
    intro z
    rw [← hm _ (unramifiedCharacter_zero z), ← Finset.sum_pair (f := fun j => mult ((θ j).fin u) (unramifiedCharacter z)) hne]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
      (sum_mult_le (fun j => by simp [hS.1 j]) (hsum u) (unramifiedCharacter z))
  have h2 : ∑ z ∈ si, mult ((θ i).fin u) (unramifiedCharacter z) + ∑ z ∈ sk, mult ((θ k).fin u) (unramifiedCharacter z) ≤ φ.n := by
    refine le_trans ?_ (sum_unramifiedCharacter_le (φ.fin u) hΦ (si ∪ sk))
    refine le_trans (Nat.add_le_add (Finset.sum_le_sum_of_subset (Finset.subset_union_left (s₂ := sk)))
      (Finset.sum_le_sum_of_subset (Finset.subset_union_right (s₁ := si)))) ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => h1 z
  have := π.pos
  omega

end local'

theorem ind_id_n {K : Type} [Field K] [NumberField K] [inst : Algebra K K] (hid : ∀ x : K, algebraMap K K x = x)
    {φ' φ : Fam K} (h : Ind φ' φ) : φ.n = φ'.n := by
  obtain rfl : inst = Algebra.id K := Algebra.algebra_ext _ _ hid
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hc : ∀ w : InfinitePlace K, w.comap (algebraMap K K) = w := fun w => InfinitePlace.ext _ _ fun x => rfl
  haveI : Unique {w : InfinitePlace K // w.comap (algebraMap K K) = v} :=
    ⟨⟨⟨v, hc v⟩⟩, fun w => Subtype.ext ((hc w.1).symm.trans w.2)⟩
  rcases v.isReal_or_isComplex with hv | hv
  · have e := h.2.1 v hv
    rw [Fintype.sum_unique] at e
    have hd : (default : {w : InfinitePlace K // w.comap (algebraMap K K) = v}).1 = v :=
      (hc _).symm.trans (default : {w : InfinitePlace K // w.comap (algebraMap K K) = v}).2
    rw [dif_pos (hd.symm ▸ hv)] at e
    have e' : ∀ w hw, w = v → φ'.re w hw = φ'.re v hv := by rintro w hw rfl; rfl
    rw [← φ.dimR v hv, ← φ'.dimR v hv, e, e' _ _ hd]
  · have e := h.2.2 v hv
    rw [Fintype.sum_unique] at e
    have hd : (default : {w : InfinitePlace K // w.comap (algebraMap K K) = v}).1 = v :=
      (hc _).symm.trans (default : {w : InfinitePlace K // w.comap (algebraMap K K) = v}).2
    rw [dif_pos (hd.symm ▸ hv)] at e
    have e' : ∀ w hw, w = v → φ'.co w hw = φ'.co v hv := by rintro w hw rfl; rfl
    rw [← φ.dimC v hv, ← φ'.dimC v hv, e, e' _ _ hd]
    unfold orient
    split_ifs <;> simp

end ArtinGaloisProofs.BaseChangeFibres
