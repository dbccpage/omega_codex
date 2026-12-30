import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.Chart
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam ArtinGaloisProofs.F9_germ Iwasawa Filter
open DworkFamily.St (Ql)
open Fam.Partner (moreF)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {B : ArtinGalois.Fam.Base} {D D' : Datum B} {c : Coef B} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

theorem evSr_push {χ : Arith D'} {f : WeightDiamondIwasawaAlgebra D' c →+* Ql B.p} (fin : IsOfFinOrder χ.μ) (h : EvSr χ f) (ν : WeightGroup D × Dg D →ₜ* WeightGroup D' × Dg D')
    {g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (e : ∀ s, g s = f (push c.O ν s)) : ∃ ψ : Arith D, IsOfFinOrder ψ.μ ∧ EvSr ψ g := by
  have key {A A' G G' U : Type} [CommGroup A] [CommGroup A'] [CommGroup G] [CommGroup G'] [CommGroup U] (ν : A × G →* A' × G') (μ : A' →* U) (δ : G' →* U)
      (a : IsOfFinOrder μ) (b : IsOfFinOrder δ) : ∃ (μ' : A →* U) (δ' : G →* U), IsOfFinOrder μ' ∧ IsOfFinOrder δ' ∧ ∀ g, μ (ν g).1 * δ (ν g).2 = μ' g.1 * δ' g.2 :=
    have f := ν.compHom'.isOfFinOrder (((MonoidHom.fst A' G').compHom'.isOfFinOrder a).mul ((MonoidHom.snd A' G').compHom'.isOfFinOrder b))
    ⟨_, _, (MonoidHom.inl A G).compHom'.isOfFinOrder f, (MonoidHom.inr A G).compHom'.isOfFinOrder f,
      DFunLike.congr_fun ((μ.coprod δ).comp ν).coprod_unique.symm⟩
  obtain ⟨μ, δ, a, b, k⟩ := key ν.toMonoidHom χ.μ χ.δ fin χ.fδ
  obtain ⟨ψ, rfl, rfl, -⟩ := (moreF.weights B D c).2.2.2.1 μ δ a b
  exact ⟨ψ, a, fun o => ((e _).trans (congrArg f (AlgHom.commutes _ o))).trans (h.1 o),
    fun x => ((e _).trans (congrArg f (push_of ν x))).trans ((h.2.1 _).trans (congrArg Units.val (k x))),
    fun n => (h.2.2 n).elim fun U h => (push_zero (A := c.O) ν U).imp fun V k x z => (congrArg norm (e x)).trans_le (h _ (k x z))⟩

variable (hF : Main.FamilyTheorems)
include hF

theorem hecke_finite_and_exists_approximant_ne_zero : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ ∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0 := by
  obtain ⟨H, C, rfl, h, -⟩ := hF.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, a, -, -, -, b, -⟩ := (moreF.fake B D c H C 𝓕.can h).2 φ0 𝓕
  exact ⟨a, b⟩

theorem data : ArtinGaloisProofs.F9_germ.Data 𝓕 := data_of 𝓕 hF.up moreF.rings moreF.weights moreF.fake

theorem chart_d2 (ho : 𝓕.χ0.IsOrigin) (e : DatumChange D) : ∃ (𝔊₂ : Loci (d2 D e) c) (𝓕₂ : FamilyThroughAnchor 𝔊₂ φ0) (q : 𝓕.TT →+* 𝓕₂.TT) (h : 𝓕.A), 𝓕.x0 h ≠ 0 ∧
    IsChart (S := WeightDiamondIwasawaAlgebra D c) (S₂ := WeightDiamondIwasawaAlgebra (d2 D e) c) (push c.O (pG e)).toRingHom q (algebraMap _ _ h) ∧
    ∀ χ (x : 𝓕₂.TT →+* Ql B.p) Fs, 𝓕.Appr χ (x.comp q) Fs → x (q (algebraMap _ _ h)) ≠ 0 → (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n)) → ∃ ψ, 𝓕₂.Appr ψ x Fs := by
  obtain ⟨hI, hO, hS, hA, -⟩ := moreF
  have := coefficientRing_padicComplete hO c
  have := zW hS D c
  have := zW hS (d2 D e) c
  have := wg2 e
  obtain ⟨𝔊₂, 𝓕₂, ho₂⟩ := exists_family_d2_isOrigin hF.up hI hS hA 𝓕 ho e
  obtain ⟨r, rπ, rx, rS⟩ := exists_onto hF.up hI hO hS (densityImplication_holds hO) hA (recognitionImplication_holds hF.up hS hA) 𝓕 e ho 𝓕₂ ho₂
  obtain ⟨d, nd, good⟩ := exists_good hF.up hA 𝓕₂
  have inv : Function.LeftInverse (pG e) (iG e) := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
  obtain ⟨q, h, n, dvd, qA, is⟩ : ∃ (q : 𝓕.TT →+* 𝓕₂.TT) (h : 𝓕.A), 𝓕.x0 h ≠ 0 ∧ d ∣ r h ∧ (∀ a, q (algebraMap _ _ a) = algebraMap _ _ (r a)) ∧
      IsChart (S := WeightDiamondIwasawaAlgebra D c) (S₂ := WeightDiamondIwasawaAlgebra (d2 D e) c) (push c.O (pG e)).toRingHom q (algebraMap _ _ h) := by
    obtain ⟨⟨_, _, -⟩, -⟩ := hO B c
    have f := RingHom.finite_algebraMap.2 (hecke_finite_and_exists_approximant_ne_zero 𝓕 hF).1
    have f₂ := RingHom.finite_algebraMap.2 (hecke_finite_and_exists_approximant_ne_zero 𝓕₂ hF).1
    have := exists_chart (S := WeightDiamondIwasawaAlgebra D c) (S₂ := WeightDiamondIwasawaAlgebra (d2 D e) c) (A := 𝓕.A) (A₂ := 𝓕₂.A) (σ := (push c.O (pG e)).toRingHom) inferInstance 𝓕.fin
      (RingHom.finite_algebraMap.1 f) (RingHom.finite_algebraMap.1 f₂)
      (push_surjective inv.surjective) (q := r) (𝓕₂.surj.forall.2 fun t => ⟨_, rπ t⟩) rS rx (data 𝓕 hF).inv (data 𝓕₂ hF).inv nd
    obtain ⟨q, h, a, b, c, d⟩ := this
    exact ⟨q, h, a, b, c, d.1, d.2, d.3⟩
  refine ⟨𝔊₂, 𝓕₂, q, h, n, is, fun χ x Fs a ne sp => ?_⟩
  let f := x.comp (algebraMap (WeightDiamondIwasawaAlgebra (d2 D e) c) 𝓕₂.TT)
  have cm (s) : (x.comp q).comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) s = f (push c.O (pG e) s) := congrArg x (is.comm s)
  obtain ⟨ψ, fin, ev⟩ := evSr_push a.1.2.1 a.1.2.2 (iG e) (g := f) fun s => by
    rw [cm, push_push, show (pG e).comp (iG e) = .id _ from ContinuousMonoidHom.ext inv, push_id]
  rw [qA] at ne
  refine ⟨ψ, ⟨good (x.comp (algebraMap _ _)) (ne_zero_of_dvd_ne_zero ne (map_dvd (x.comp (algebraMap _ _)) dvd)), fin, ev⟩, ?_, a.2.2⟩
  rw [show x.comp 𝓕₂.πT = ((x.comp q).comp 𝓕.πT).comp (iBT e c) from RingHom.ext fun t => congrArg x ((qA _).trans (congrArg _ (rπ t))).symm]
  refine lim_d2 (e := e) (χ := χ) (χ2 := ψ) hI hS 𝓕.ok.1 ((mu_one a.1.2.2).2 fun w => ?_) 
    ((mu_one ev).2 fun w => by rw [Subsingleton.elim w 1]; exact (congrArg f (of c.O).map_one).trans f.map_one)
    (MonoidHom.ext fun d => Units.ext ?_) ((exists_approximants_and_eventually_spherical_toral hF.up hA 𝓕 (x := (x.comp q).comp (algebraMap _ _)) a.1).2 Fs ⟨a.2.1, sp.and a.2.2⟩) a.2.1
  · rw [cm, push_of]; exact (congrArg f (of c.O).map_one).trans f.map_one
  · refine (delta_eq ev d).trans (.trans ?_ (delta_eq a.1.2.2 d).symm)
    rw [cm, push_of]; rfl

theorem exists_moved (ho : 𝓕.χ0.IsOrigin) (unr : ∀ w, UnrAt w φ0) (a : Alt D) (ok : a.datum.SatisfiesStandingConditions) :
    ∃ (𝔊₁ : Loci a.datum c) (𝓕₁ : FamilyThroughAnchor 𝔊₁ φ0) (f : _), 𝓕₁.χ0.IsOrigin ∧ IsFamilyBaseChangeMap 𝓕₁ 𝓕 a.lies f ∧ Function.Bijective f := by
  have cu : IsAlmostSphericalCuspForm φ0 := ⟨𝓕.anc.2.1.1.1, sph_anchor 𝓕.anc⟩
  have bc : IsCuspidalBaseChange₃ φ0 φ0 := ⟨cu.1, cu.1, cu.2, cu.2, .of_forall fun _ _ _ _ h s => by obtain ⟨rfl, rfl⟩ := ovDeg_self.1 h; simpa using s⟩
  have le : ContainsBadPlacesAbove D a.datum := fun _ _ o h => liesOver_iff_eq.1 o ▸ a.sub h
  have hU := (moreF.ins.lev B a.datum φ0 cu ok.1 𝓕.anc.2.2.2.2.2).2 fun ar ε r L w _ V U par sum u j _ d => one_sum sum (by
    obtain ⟨s, h⟩ := unr w
    have := ((((moreF.ins.smo D.K _ φ0 B.fp.out.pos cu).1 ar ε r L w).2.2 V s par).1 h).1
    exact Fam.Tr.exp_unr this u d) j
  obtain ⟨𝔊₁, can⟩ := hF.complexes B _ c ok
  obtain ⟨⟨𝓕₁, e⟩, k⟩ := (hF.f9_1 B D c _ _ 𝓕 _ a.lies le ok 𝓕.ok.2 φ0 bc hU
    (fun w _ => let ⟨s, ψ, m, n, h⟩ := unr w; ⟨cu.2, ψ, m, n, s, h⟩) 𝓕.anc.2.2.2.2.1).2 𝔊₁ can
  obtain ⟨f, h, -⟩ := k 𝓕₁ e
  exact ⟨𝔊₁, 𝓕₁, f, ⟨MonoidHom.ext fun g => (e g).trans (DFunLike.congr_fun ho.1 _), 𝓕₁.anc.2.2.2.1⟩, h,
    (hF.f9_2a B D c _ _ 𝓕).1 _ a.lies 𝔊₁ φ0 𝓕₁ f rfl rfl le bc h⟩

theorem nonempty_chart (ho : 𝓕.χ0.IsOrigin) (unr : ∀ w, UnrAt w φ0) : Nonempty (Chart 𝓕) := by
  obtain ⟨a, ok, max⟩ := exists_alt D
  obtain ⟨𝔊₁, 𝓕₁, f, ho₁, ⟨lin, fA, at0, h₀, n₀, bc⟩, bij⟩ := exists_moved 𝓕 hF ho unr a ok
  let e : DatumChange a.datum := ⟨D.kk, D.hkk, D.vv, D.hvv, a.nn, a.hnn, le_rfl, fun v h => (ok.1 v h).1⟩
  have := wg2 e
  obtain ⟨𝔊₂, 𝓕₂, q, h, n, is, ap⟩ := chart_d2 𝓕₁ hF ho₁ e
  obtain ⟨h₁, e₁⟩ := fA h
  obtain ⟨h₂, n₂, good⟩ := exists_good hF.up moreF.fake 𝓕
  obtain ⟨x, hx, -⟩ := (data 𝓕 hF).uniq
  have n₁ : 𝓕.x0 h₁ ≠ 0 := by rwa [← at0 x hx, RingHom.comp_apply, RingHom.comp_apply, e₁, ← RingHom.comp_apply, hx] at n
  let _ : Algebra (WeightDiamondIwasawaAlgebra a.datum c) 𝓕.TT := 𝓕.instAlgebraTwistedAdjointStarRingT
  obtain ⟨r, rfl, is'⟩ := is.move bij fun s => (lin.1 s).trans (congrArg (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)
    ((push_id (G := WeightGroup D × Dg D) _).trans (by simp : mapCoeff _ (.id c.O) s = s)))
  rw [e₁] at is'
  have split (x : 𝓕.TT →+* Ql B.p) (n : x (algebraMap _ _ (h₁ * (h₀ * h₂))) ≠ 0) :
      x (f (algebraMap _ _ h)) ≠ 0 ∧ x (algebraMap _ _ h₀) ≠ 0 ∧ x (algebraMap _ _ h₂) ≠ 0 := by simpa only [e₁, map_mul, mul_ne_zero_iff] using n
  refine ⟨d2 _ e, 𝔊₂, φ0, 𝓕₂, rfl, ⟨d2_P e, max⟩, unr, pG e, fun g => ⟨(1, g.2), Prod.ext (Subsingleton.elim _ _) rfl⟩,
    fun g => ⟨congrArg Prod.snd, fun h => (congrArg (Prod.mk (1 : WeightGroup (d2 a.datum e))) h :)⟩, r, h₁ * (h₀ * h₂), by simp [n₀, n₁, n₂], is'.mono (map_dvd (algebraMap 𝓕.A 𝓕.TT) (dvd_mul_right ..)),
    fun x n => good (x.comp (algebraMap _ _)) (split x n).2.2, fun χ x Fs k n => ?_⟩
  obtain ⟨ψ, Gs, k, b⟩ := bc _ _ _ k (split _ n).2.1
  exact (ap ψ x Gs k (split _ n).1 (b.mono fun _ h => h.2.2.2.1)).imp fun _ k => ⟨Gs, k, b⟩

end ArtinSoluble.L.Multivectors.Germ
