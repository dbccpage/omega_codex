import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.BaseMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F9_germ
open ArtinGalois.Fam IsDedekindDomain
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (lf)

set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} {φ : RamanujanSelberg.G D.K D.N → ℂ}

structure DatumChange (D : Datum B) where
  kk : Fld
  hkk : kk ≤ B.E ⊔ D.F
  vv : RamanujanSelberg.Pl kk
  hvv : (B.p : 𝓞 kk) ∈ vv.asIdeal
  nn : Ideal (𝓞 D.F)
  hnn : nn ≠ ⊥
  le : nn ≤ D.nn
  supp : ∀ v : RamanujanSelberg.Pl D.F, nn ≤ v.asIdeal → v ∈ D.S0

abbrev d2 (D : Datum B) (e : DatumChange D) : Datum B := D.chg e.kk e.hkk e.vv e.hvv false e.nn e.hnn

theorem d2_P (e : DatumChange D) : (d2 D e).P = ∅ := by
  unfold Datum.P
  exact if_neg (by simp [Datum.chg])

theorem wg2 (e : DatumChange D) : Subsingleton (WeightGroup (d2 D e)) := by
  have : IsEmpty ↥(d2 D e).P := ⟨fun v => Set.eq_empty_iff_forall_notMem.1 (d2_P e) v.1 v.2⟩
  exact Quotient.instSubsingletonQuotient _

theorem admissibility_aux (e : DatumChange D) (h : D.SatisfiesStandingConditions) : (d2 D e).SatisfiesStandingConditions := by
  refine ⟨fun v hv => ⟨e.supp v hv, by rw [d2_P]; exact Set.notMem_empty v⟩, ?_⟩
  obtain ⟨w, ⟨v, ⟨hv, -⟩, hw⟩, hk⟩ := h.2
  refine ⟨w, ⟨v, ⟨hv, by rw [d2_P]; exact Set.notMem_empty v⟩, hw⟩, fun k hk' => hk k ⟨hk'.1, hk'.2.1, fun i j => ?_⟩⟩
  obtain ⟨x, hx, hx'⟩ := hk'.2.2 i j
  exact ⟨x, e.le hx, hx'⟩

theorem origin_m (hS : WeightRingProperties) (c : Coef B) {χ : Arith D} (hμ : χ.μ = 1) :
    (∀ τ, χ.m τ = 0) ∧ ∀ v x, χ.χ v x = 1 := by
  obtain ⟨χ', h1, h2, hm, -⟩ := (hS B D c).2.2.2.1 1 χ.δ IsOfFinOrder.one χ.fδ
  obtain rfl : χ' = χ := (hS B D c).2.2.2.2.1 _ _ (h1.trans hμ.symm) h2
  refine ⟨hm, fun v x => Units.ext ?_⟩
  have h := χ'.eq v x
  simp [h1, hm] at h
  simpa using h.symm

section loc
variable {x : LocalCorrespondence.LF}

theorem sum_diag {N : ℕ} {U : Fin N → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x N} (h : LocalCorrespondence.WD.IsSum U 0 V) :
    ∃ P : Matrix (Fin N) (Fin N) ℂ, IsUnit P ∧ ∀ w, V.ρ w * P = P * Matrix.diagonal fun k => (U k).ρ w 0 0 := by
  obtain ⟨-, j, htop, hj⟩ := h
  let P : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a k => j k a 0
  refine ⟨P, Matrix.mulVec_surjective_iff_isUnit.1 ((LinearMap.range_eq_top (f := P.mulVecLin)).1 ?_), fun w => ?_⟩
  · rw [eq_top_iff, ← htop]
    refine iSup_le fun k => ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨Pi.single k (y 0), funext fun a => ?_⟩
    simp [P, Matrix.mulVec, dotProduct, Pi.single_apply]
  · ext a k
    have := congrFun (congrFun ((hj k).2 w) a) 0
    simpa [P, Matrix.mul_apply, Matrix.diagonal_apply, LocalCorrespondence.LF.nrm] using this

theorem sum_one {N : ℕ} {U : Fin N → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x N} (h : LocalCorrespondence.WD.IsSum U 0 V) {w : x.W}
    (hU : ∀ k, (U k).ρ w 0 0 = 1) : V.ρ w = 1 := by
  obtain ⟨P, hP, hd⟩ := sum_diag h
  have := hd w
  rw [show (Matrix.diagonal fun k => (U k).ρ w 0 0) = 1 by simp [hU], mul_one] at this
  exact hP.mul_right_cancel (this.trans (one_mul P).symm)

theorem one_sum {N : ℕ} {U : Fin N → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x N} (h : LocalCorrespondence.WD.IsSum U 0 V) {w : x.W}
    (hV : V.ρ w = 1) (k : Fin N) : (U k).ρ w 0 0 = 1 := by
  obtain ⟨P, hP, hd⟩ := sum_diag h
  have := hd w
  rw [hV, one_mul] at this
  have e := hP.mul_left_cancel ((mul_one P).trans this)
  simpa using (congrFun (congrFun e k) k).symm

theorem dual_one {N : ℕ} {V V' : LocalCorrespondence.WD x N} (h : LocalCorrespondence.WD.IsDual V V') {w : x.W} (hV : V'.ρ w = 1) : V.ρ w = 1 := by
  obtain ⟨M, -, hM⟩ := h
  have := hM w
  rw [hV, mul_one] at this
  have e : (V.ρ w : Matrix (Fin N) (Fin N) ℂ).transpose = 1 := by
    exact M.isUnit.mul_right_cancel (this.trans (one_mul _).symm)
  simpa using congrArg Matrix.transpose e

end loc

theorem under_eq_of_liesOver₂ {v : RamanujanSelberg.Pl D.F} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w v) : w.under (𝓞 D.F) = v := by
  obtain ⟨P, -, hw, hv⟩ := h
  refine HeightOneSpectrum.ext ?_
  show Ideal.comap (algebraMap (𝓞 D.F) (𝓞 D.K)) w.asIdeal = v.asIdeal
  rw [← hw, ← hv]
  rfl

theorem ord_one (hI : AutomorphicInputs) (hc : IsAlmostSphericalCuspForm φ) {χ : Arith D} {lam : RegularWeightTuple D} {v : D.P} {w : RamanujanSelberg.Pl D.K} (hv : PlaceLiesAbove w v.1)
    (hχ : ∀ x, χ.χ v x = 1) (ho : Ord lam v.1 (χ.χ v) w φ)
    {ar ε r} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {V : LocalCorrespondence.WD (lf w) D.N} (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) {g : (lf w).W}
    (hg : LocalCorrespondence.LF.deg g = 0) : V.ρ g = 1 := by
  have key : ∀ V' : LocalCorrespondence.WD (lf w) D.N, (D.AbP w → V' = V) → (¬ D.AbP w → LocalCorrespondence.WD.IsDual V V') → V'.ρ g = 1 := by
    intro V' h1 h2
    obtain ⟨U, hU, hu, hch, -⟩ := ho ar ε r hL V V' hV h1 h2
    refine sum_one hU fun k => ?_
    by_cases hk : k = lastIndex₂ D
    · subst hk
      obtain ⟨e, he⟩ : ∃ e : LocalCorrespondence.Ext (lf v.1) (lf w), e.Over := under_eq_of_liesOver₂ hv ▸ hI.llc.2.1.2.2 D.F D.K w
      have hn : ‖((ar (lf w) g : (lf w).Kˣ) : (lf w).K)‖ = 1 := by
        rw [(hL.1 (lf w)).2.1 g, hg, zpow_zero]
      have hm := ArtinGaloisProofs.DegreeOneTowerBaseChange.norm_extension_norm_eq_one e hn
      let z : v.1.adicCompletion D.F := e.nm ((ar (lf w) g : (lf w).Kˣ) : (lf w).K)
      have hz : z ≠ 0 := fun h0 => by
        have : ‖z‖ = 1 := hm
        simp [h0] at this
      have hz1 : Valued.v z = 1 := by
        refine le_antisymm (Valued.toNormedField.norm_le_one_iff.1 hm.le) (Valued.toNormedField.one_le_norm_iff.1 hm.ge)
      let y : (v.1.adicCompletionIntegers D.F)ˣ :=
        { val := ⟨z, hz1.le⟩
          inv := ⟨z⁻¹, show Valued.v z⁻¹ ≤ 1 by rw [map_inv₀, hz1, inv_one]⟩
          val_inv := Subtype.ext (mul_inv_cancel₀ hz)
          inv_val := Subtype.ext (inv_mul_cancel₀ hz) }
      rw [hch e he y (ar (lf w) g) rfl g rfl, hχ, Units.val_one, map_one]
    · simp [ArtinGaloisProofs.DegreeOneTowerBaseChange.rho_one (hu k hk).2 hg]
  by_cases hP : D.AbP w
  · exact key V (fun _ => rfl) (fun h => absurd hP h)
  · obtain ⟨-, -, ⟨φ', hφ', hdu⟩, -, hd, -⟩ := hI.tw D.K D.N φ hc
    obtain ⟨V', -, hVV⟩ := (hd φ' hφ' hdu).2 ar ε r hL w V hV
    exact dual_one hVV (key V' (fun h => absurd h hP) fun _ => hVV)

theorem lev_d2 (hI : AutomorphicInputs) (hS : WeightRingProperties) (c : Coef B) (e : DatumChange D) (hOK : D.SatisfiesStandingConditions) {n : ℕ} {χ : Arith D}
    {χ2 : Arith (d2 D e)} (hμ : χ.μ = 1) (hμ2 : χ2.μ = 1) (hδ : χ2.δ = χ.δ) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hφ : IsForm n χ φ) (hs : ArtinGalois.Aut.Sph φ) (ht : ∀ w, Toral w φ) : IsForm n χ2 φ := by
  obtain ⟨hcu, hlev, hwt, hunr, hfix, hord, hblk⟩ := hφ
  obtain ⟨hm, hχv⟩ := origin_m hS c hμ
  obtain ⟨hm2, -⟩ := origin_m hS c hμ2
  refine ⟨hcu, fun x => ?_, ?_, hunr, ?_, fun v => absurd v.2 (Set.eq_empty_iff_forall_notMem.1 (d2_P e) v.1), fun i w hn hw => ?_⟩
  · rw [hδ]; exact hlev x
  · intro w hw τ
    have hl : parOf (lamOf χ2) τ = parOf (lamOf χ) τ := by
      simp only [parOf, RegularWeightTuple.a, lamOf, hm, hm2]
      rfl
    rw [hl]
    exact hwt w hw τ
  · refine (hI.lev B (d2 D e) φ ⟨hcu, hs⟩ (admissibility_aux e hOK).1 ht).2 fun ar ε r hL w hw V U hV hU u j hx hd => ?_
    obtain ⟨v, ⟨hv, -⟩, hwv⟩ := hw
    by_cases hP : v ∈ D.P
    · exact one_sum hU (ord_one (D := D) hI ⟨hcu, hs⟩ (v := (⟨v, hP⟩ : D.P)) hwv (hχv _) (hord ⟨v, hP⟩ w hwv) hL hV hd) j
    · obtain ⟨x, hx, hx'⟩ := hx
      exact (hI.lev B D φ ⟨hcu, hs⟩ hOK.1 ht).1 hfix ar ε r hL w ⟨v, ⟨hv, hP⟩, hwv⟩ V U hV hU u j ⟨x, e.le hx, hx'⟩ hd
  · have hdl : ∀ m, χ2.dl i n m = χ.dl i n m := fun m => by simp [Arith.dl, hδ]
    intro a ε r hL V V' hV h1 h2
    obtain ⟨U, hU, hb⟩ := hblk i w hn hw a ε r hL V V' hV h1 h2
    refine ⟨U, hU, fun e' he' j => ⟨(hb e' he' j).1, fun hj => ⟨fun u y t hu hy hy' => ?_, ((hb e' he' j).2 hj).2⟩⟩⟩
    rw [hdl]
    exact ((hb e' he' j).2 hj).1 u y t hu hy hy'

end ArtinGaloisProofs.F9_germ
