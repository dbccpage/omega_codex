import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Ordinarity
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.EmbeddingCount
import Gln.ArtinConjecture.GaloisFields.Families.HidaTowers.DatumOverExtension
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Complements
noncomputable section
namespace ArtinSoluble.X.ZV.Fm
open NumberField IsDedekindDomain Filter ArtinGalois.Fam ArtinGaloisProofs.F8f_ord
open scoped Classical
open DworkFamily.St (Fld Ql)
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.F13_zero (cval)
open ArtinGaloisProofs.ReachedChainDatum (mk)

theorem exists_sum {x n} (V : WD x n) (b : Prop) {P : (Fin n → WD x 1) → Prop} (h : ∀ V', (b → V' = V) → (¬ b → V.IsDual V') → ∃ U, WD.IsSum U 0 V' ∧ P U) :
    ∃ U U' : Fin n → WD x 1, WD.IsSum U 0 V ∧ P U' ∧ ∀ j g, cval (U' j) g = 1 → cval (U j) g = 1 := by
  by_cases hb : b
  · obtain ⟨U, s, p⟩ := h V (fun _ => rfl) (absurd hb)
    exact ⟨U, U, s, p, fun _ _ => id⟩
  obtain ⟨V', d⟩ := (WeilDeligneDictionary.ops x).2.2.2.1 n V
  replace d := (d V').2 ⟨1, by simp, by simp⟩
  obtain ⟨U, s, p⟩ := h V' (absurd · hb) fun _ => d
  exact ⟨_, U, ArtinGaloisProofs.F13_zero.sum_dual (sum_N s) s (dual_symm' d), p, fun j g e => by rw [ArtinGaloisProofs.F13_zero.cval_inverseCharacter, e, inv_one]⟩

variable {B : ArtinGalois.Fam.Base} {D : Datum B} {K : Fld} [NumberField K] (hK : D.K ≤ K) {S : Finset (RamanujanSelberg.Pl D.F)} (sub : D.S0 ⊆ S) {nn : Ideal (𝓞 D.F)} (hnn : nn ≠ ⊥)

def char (χ : Arith D) : Arith (mk D K hK S sub nn hnn) := ⟨χ.μ, 1, χ.cμ, continuous_const, .one, χ.χ, χ.fχ, χ.m, χ.m0, χ.eq⟩

set_option maxHeartbeats 1600000 in
theorem ord (hI : AutomorphicInputs) (hT : BaseChangeTowerProperties) (reach : Reach D.K K) {n} {χ : Arith D} (hm : ∀ τ, χ.m τ = 0) {φ} {φ' : RamanujanSelberg.G K D.N → ℂ} (hF : IsForm n χ φ) (hbc : IsCuspidalBaseChange₃ φ φ')
    {v} (hvP : v ∈ D.P) {w' : RamanujanSelberg.Pl K} (hw' : PlaceLiesAbove w' v) : ArtinGalois.Fam.Ord (lamOf (char hK sub hnn χ)) v (χ.χ ⟨v, hvP⟩) w' φ' := by
  have := ArtinGaloisProofs.F8T_form.tcK D
  have hLLC := hI.llc
  have hC := ArtinGalois.Fam.F8f_ord.embCount_holds
  have hww := ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow hK w'
  have hwv : PlaceLiesAbove (AutomorphicTensorProduct.und hK w') v := hw'.imp fun P h => ⟨h.1, AutomorphicTensorProduct.under_eq_placeUnder_of_under h.2.1, h.2.2⟩
  have hOrd := hF.2.2.2.2.2.1 ⟨v, hvP⟩ _ hwv
  have htor : Toral (AutomorphicTensorProduct.und hK w') φ := fun a ε r L V p => (exists_sum V _ (hOrd a ε r L V · p)).imp fun _ h => h.choose_spec.1
  intro a ε r hL V0 V1' hV0 hAb hNAb
  obtain ⟨e, he⟩ := ArtinGaloisProofs.F8R_T.ext_exists hK _ w' hww
  have hex : ∀ g' : (lf w').W, ∃ g, e.Im g' g := fun g' => (ArtinGaloisProofs.F8R_T.local_data_consistent.2.1 _ _ e g').exists
  have hn0 : 0 < D.N := ArtinGaloisProofs.F8T_form.n_pos B
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hF.1, hbc.2.2.1⟩
  have hCu' : IsAlmostSphericalCuspForm φ' := ⟨hbc.2.1, hbc.2.2.2.1⟩
  obtain ⟨V, hV⟩ := ((hI.smo D.K D.N φ hn0 hCu).1 a ε r hL (AutomorphicTensorProduct.und hK w')).1
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex e V
  have hRpar : ArtinGalois.Aut.HasFiniteLocalParameter r w' φ' R :=
    ((hT B D.K K D.N hn0 reach φ φ' hbc).2.2.1 hK w' _ hww htor).2 a ε r hL e V R he hV hR
  have hiso : V0.Iso R := ((hI.smo K D.N φ' hn0 hCu').1 a ε r hL w').2.1 V0 R hV0 hRpar
  obtain ⟨U0, hU0⟩ := htor a ε r hL V hV
  have hVN : V.N = 0 := sum_N hU0
  obtain ⟨V1, hV1⟩ : ∃ V1 : WD (lf (AutomorphicTensorProduct.und hK w')) D.N,
      (D.AbP (AutomorphicTensorProduct.und hK w') → V1 = V) ∧ (¬ D.AbP (AutomorphicTensorProduct.und hK w') → V.IsDual V1) := by
    by_cases hb : D.AbP (AutomorphicTensorProduct.und hK w')
    · exact ⟨V, fun _ => rfl, fun h => absurd hb h⟩
    · obtain ⟨V1, h1⟩ := ArtinGaloisProofs.F13_zero.ex_dual hVN
      exact ⟨V1, fun h => absurd h hb, fun _ => h1⟩
  obtain ⟨U, hUs, hUunr, hUneb, hUval⟩ := hOrd a ε r hL V V1 hV hV1.1 hV1.2
  have hAbP := aboveResiduePrime_iff_placeBelow (D' := mk D K hK S sub nn hnn) hK w'
  obtain ⟨U', hU's, hU'c⟩ := transport hex ((mk D K hK S sub nn hnn).AbP w') hR hiso
    ⟨fun h => hV1.1 (hAbP.1 h), fun h => hV1.2 fun h' => h (hAbP.2 h')⟩ ⟨hAb, hNAb⟩ hUs
  obtain ⟨e0, he0⟩ := ArtinGaloisProofs.F8R_T.ext_exists D.hFK v _ hwv
  have hker : ∀ g, a (lf (AutomorphicTensorProduct.und hK w')) g = 1 → cval (U (lastIndex₂ D)) g = 1 := by
    intro g hg
    have h1 := hUneb e0 he0 1 1 (by simp [LocalCorrespondence.Ext.nm]) g hg
    show (U (lastIndex₂ D)).ρ g 0 0 = 1
    rw [h1, map_one, Units.val_one, map_one]
  refine ⟨U', hU's, ?_, ?_, ?_⟩
  · intro i hi
    refine ArtinGaloisProofs.F13_zero.unr_of (n1_zero _) fun g' hg' => ?_
    obtain ⟨g, hg⟩ := hex g'
    have hdeg := ArtinGaloisProofs.DegreeOneTowerBaseChange.im_deg0 hLLC e hg hg'
    apply rho_eq_one_of_characterValue_eq_one
    rw [hU'c i g' g hg]
    show (U i).ρ g 0 0 = 1
    rw [ArtinGaloisProofs.F13_zero.rho_one (hUunr i hi) hdeg]
    rfl
  · intro e' he' x' u' hu' g' hg'
    obtain ⟨g, hg⟩ := hex g'
    have hcomp : e.f.comp e0.f = e'.f := hom_ext_dense v _ _ (e.cont.comp e0.cont) e'.cont fun c => ((congrArg e.f (he0 c)).trans (he _)).trans (he' c).symm
    refine (hU'c _ g' g hg).trans (hUneb e0 he0 x' _ ?_ g rfl)
    rw [((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ e).1 g' g hg, hg', localNorm_comp, hcomp]; exact hu'
  · intro x0 z hx0 hz
    obtain ⟨g', hg'⟩ := (hL.1 (lf w')).1 x0
    obtain ⟨g, hg⟩ := hex g'
    have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ e).1 g' g hg
    have hpK : (B.p : (lf (AutomorphicTensorProduct.und hK w')).K) ≠ 0 := by
      rw [← map_natCast (algebraMap D.K (lf (AutomorphicTensorProduct.und hK w')).K)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn0.ne')
    obtain ⟨g0, hg0⟩ := (hL.1 (lf (AutomorphicTensorProduct.und hK w'))).1 (Units.mk0 _ hpK)
    have exists_place_above₆ : a (lf (AutomorphicTensorProduct.und hK w')) g = a (lf (AutomorphicTensorProduct.und hK w')) (g0 ^ e.deg) := by
      apply Units.ext
      rw [hnat, hg', hx0, map_pow, hg0, Units.val_pow_eq_pow_val, Units.val_mk0, localNorm_natCast]
    have hz' : z = cval (U (lastIndex₂ D)) g0 ^ e.deg := by
      rw [← hz g' hg']
      show cval (U' (lastIndex₂ D)) g' = _
      rw [hU'c _ g' g hg, cval_eq_of_artin_eq a hker exists_place_above₆, map_pow]
    have hval0 := hUval (Units.mk0 _ hpK) (cval (U (lastIndex₂ D)) g0) rfl
      (fun g1 hg1 => cval_eq_of_artin_eq a hker (hg1.trans hg0.symm))
    have hcnt := hC hLLC B.p D.K K hK _ w' e hww he
    rw [hz', map_pow, norm_pow, hval0]
    simp only [a_last χ hm, a_last (char hK sub hnn χ) hm, fs_const]
    rw [hcnt, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring

end ArtinSoluble.X.ZV.Fm
