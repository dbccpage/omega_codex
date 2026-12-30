import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.CharacterRamifiedAtConjugates
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k L : Fld}
def cjH (g : GalOver k L) (ψ : Gal L →* ℂˣ) {r : G} (hr : r ∈ Gal k) : Gal L →* ℂˣ where
  toFun a := ψ ⟨r⁻¹ * a * r, by simpa using g.2 _ (inv_mem hr) _ a.2⟩
  map_one' := by
    rw [← map_one ψ]
    congr 1
    exact Subtype.ext (by simp)
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (by simp [mul_assoc])
theorem conjCharacter_apply₂ (g : GalOver k L) (ψ : Gal L →* ℂˣ) {r : G} (hr : r ∈ Gal k) (a : Gal L) (m) :
    cjH g ψ hr a = ψ ⟨r⁻¹ * a * r, m⟩ := rfl
theorem finiteLevel_conjCharacter (g : GalOver k L) {ψ : Gal L →* ℂˣ} {r : G} (hr : r ∈ Gal k) (f : SolubleTowers.HasFiniteLevel₅ ψ) : SolubleTowers.HasFiniteLevel₅ (cjH g ψ hr) := by
  obtain ⟨N, fN, hN⟩ := f
  refine ⟨N.map (r : Qb →ₐ[ℚ] Qb), inferInstance, fun a ha => hN _ (CharactersWithLocalConditions.mem_Gal.2 fun y hy => ?_)⟩
  have e : (a : G) (r y) = r y := CharactersWithLocalConditions.mem_Gal.1 ha _ ⟨y, hy, rfl⟩
  show (r⁻¹ * a * r) y = y
  simp [AlgEquiv.mul_apply, e]
theorem finiteLevel_prod {ι : Type} (s : Finset ι) (f : ι → Gal L →* ℂˣ) (h : ∀ i ∈ s, SolubleTowers.HasFiniteLevel₅ (f i)) : SolubleTowers.HasFiniteLevel₅ (∏ i ∈ s, f i) :=
  Finset.prod_induction f (fun c => SolubleTowers.HasFiniteLevel₅ c) (fun _ _ a b => ClassFieldsTheory.D.HasFiniteLevel₄.mul a b) ⟨⊥, inferInstance, fun _ _ => rfl⟩ h
theorem pt_under (h : k ≤ L) [NumberField k] [NumberField L] {P P' : Ideal Zb} (hP hP') (e : P'.under (𝓞 k) = P.under (𝓞 k)) :
    und h (PolarisedDeformation.pt L P' hP').v = und h (PolarisedDeformation.pt L P hP).v := by
  rw [PolarisedDeformation.ke.under_place_point_of_le k L P' hP' h, PolarisedDeformation.ke.under_place_point_of_le k L P hP h]
  exact IsDedekindDomain.HeightOneSpectrum.ext e
theorem place_ne {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L) {P : Ideal Zb} (hP : P.IsMaximal)
    (sp : Dec P ⊓ Gal k ≤ Gal L) {t : G} (ht : t ∈ Gal k) (tL : t ∉ Gal L) (hQ : (t • P).IsMaximal) :
    (PolarisedDeformation.pt L (t • P) hQ).v ≠ (PolarisedDeformation.pt L P hP).v := fun ev => by
  obtain ⟨m1, m2⟩ := weil.mv (PolarisedDeformation.pt L (t • P) hQ) (PolarisedDeformation.pt L P hP) le_rfl (ev ▸ (PolarisedDeformation.pt L P hP).ov)
  generalize mv (PolarisedDeformation.pt L (t • P) hQ) (PolarisedDeformation.pt L P hP) = s at m1 m2
  change s ∈ Gal L at m1
  change P = s • t • P at m2
  have m3 : s * t ∈ Dec P ⊓ Gal k := ⟨by
    show (s * t) • P = P
    rw [mul_smul]
    exact m2.symm, mul_mem (Gal_anti h m1) ht⟩
  exact tL ((mul_mem_cancel_left m1).1 (sp m3))
theorem dec_one {L : Fld} [NumberField L] {ψ : Gal L →* ℂˣ} (f : SolubleTowers.HasFiniteLevel₅ ψ) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (hw : ∀ z : G, z ∈ WW L Q → ∀ m : z ∈ Gal L, ψ ⟨z, m⟩ = 1) (a : Gal L) (ha : (a : G) ∈ Dec Q) : ψ a = 1 := by
  obtain ⟨N, fN, hN⟩ := f
  have hd : (a : G) ∈ loc L Q := Subgroup.mem_inf.2 ⟨ha, a.2⟩
  obtain ⟨z, hz, hd⟩ := weil.dense (PolarisedDeformation.pt L Q hQ) N fN a hd
  have hz' : z ∈ WW L Q := hz
  have zD : z ∈ loc L Q := (weil.le (PolarisedDeformation.pt L Q hQ)).2 hz
  have zL : z ∈ Gal L := (Subgroup.mem_inf.1 zD).2
  have e3 : a = (⟨z, zL⟩ : Gal L) * (⟨z⁻¹ * a, mul_mem (inv_mem zL) a.2⟩ : Gal L) := Subtype.ext (by simp)
  rw [e3, map_mul, hw z hz' zL, one_mul]
  exact hN _ hd
theorem glob (H : Prerequisites₂) {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L) (P : Ideal Zb) (hP : P.IsMaximal) (n : ℕ)
    (sp : Dec P ⊓ Gal k ≤ Gal L) : ∃ (ψ : Gal L →* ℂˣ) (u : Gal L) (ζ : ℂˣ), SolubleTowers.HasFiniteLevel₅ ψ ∧ (u : G) ∈ Ine P ∧ (u : G) ∈ Dec P ∧
      n < orderOf ζ ∧ ψ u = ζ ∧ ∀ t ∈ Gal k, t ∉ Gal L → ∀ a : Gal L, (a : G) ∈ Dec (t • P) → ψ a = 1 := by
  let x := PolarisedDeformation.pt L P hP
  obtain ⟨τ, c, o, b, hb, ob⟩ := SolubleTowers.ImaginaryQuadraticFields.ram_ex (ptV L x.v) n
  obtain ⟨η, e0, -, e⟩ := H.xH L (BaseChangeAndInduction.ov h (und h x.v)) (Function.update (fun _ => 1) x.v τ) fun w _ => by
    by_cases hw : w = x.v
    · subst hw; rw [Function.update_self]; exact ⟨c, o⟩
    · rw [Function.update_of_ne hw]; exact ⟨continuous_const, IsOfFinOrder.one⟩
  obtain ⟨ψ, f, ar⟩ := (H.art L).2.1 η e0.1
  have kk := ((H.art L).2.2 ψ η f ar).2
  obtain ⟨w, hw⟩ := LocalCoefficients.wlf.rc.surj x b
  have wI : (w : G) ∈ LocalInertiaGroup L P := LocalCoefficients.Lift.mem_inertia_of_norm_recL_eq_one x (by rw [hw]; exact hb)
  have uL : (w : G) ∈ Gal L := ((weil.le x).2 w.2).2
  have ex := e x.v (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
  rw [Function.update_self] at ex
  refine ⟨ψ, ⟨w, uL⟩, τ b, f, wI.1, ((weil.le x).2 w.2).1, ob, ?_, fun t ht tL a ha => ?_⟩
  · rw [kk P hP ⟨w, uL⟩ w rfl, hw, ← ex]
    rfl
  have hQ := WeilDeligneTheory.A.max_smul hP t
  have ey := e (PolarisedDeformation.pt L (t • P) hQ).v (AutomorphicTensorProduct.mem_placesOver₅.2 (pt_under h hP hQ (BaseChangeAndInduction.Q.under_smul ht P)))
  rw [Function.update_of_ne (place_ne h hP sp ht tL hQ)] at ey
  refine dec_one f hQ (fun z hz zL => ?_) a ha
  exact (kk (t • P) hQ ⟨z, zL⟩ ⟨z, hz⟩ rfl).trans (DFunLike.congr_fun ey (weilReciprocityMap (PolarisedDeformation.pt L (t • P) hQ) ⟨z, hz⟩))
end AdmissibleField.CharacterRamifiedAtConjugates
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open CharacterRamifiedAtConjugates in
theorem prescribedCharacterExists_of_prerequisites (H : Prerequisites₂) : AdmissibleField.In.PrescribedCharacterExists := fun k L _ _ h P hP n g hs => by
  have sp : Dec P ⊓ Gal k ≤ Gal L := (BaseChangeAndInduction.Q.splitIn_iff h _).1 hs P hP (by
    rw [PolarisedDeformation.ke.under_place_point_of_le k L P hP h]
    exact (PolarisedDeformation.pt k P hP).ov)
  obtain ⟨ψ, u, ζ, f, uI, uD, oz, pu, far⟩ := glob H h P hP n sp
  have fi : ((Gal L).subgroupOf (Gal k)).FiniteIndex :=
    ⟨fun e => (relfinrank_eq h).2 ((relfinrank_eq h).1.trans e)⟩
  let Q := Gal k ⧸ (Gal L).subgroupOf (Gal k)
  let _ : Fintype Q := Fintype.ofFinite _
  let r : Q → G := fun q => (q.out : Gal k)
  have rk : ∀ q, r q ∈ Gal k := fun q => q.out.2
  have cf : ∀ (q : Q) (s : G), s ∈ Gal k → (r q)⁻¹ * s ∉ Gal L → ∀ a : Gal L, s⁻¹ * a * s ∈ Dec P →
      cjH g ψ (rk q) a = 1 := fun q s hs' hn a ha =>
    far _ (mul_mem (inv_mem (rk q)) hs') hn _ (mem_Dec_smul.2 (by simpa [mul_assoc] using ha))
  have nl : ∀ (q : Q) (s : G) (hs' : s ∈ Gal k), (r q)⁻¹ * s ∈ Gal L → q = ((⟨s, hs'⟩ : Gal k) : Q) := fun q s hs' e =>
    q.out_eq'.symm.trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 e))
  let q₁ : Q := ((⟨1, one_mem _⟩ : Gal k) : Q)
  refine ⟨∏ q ∈ Finset.univ.erase q₁, cjH g ψ (rk q), u, ζ, finiteLevel_prod _ _ fun q _ => finiteLevel_conjCharacter g (rk q) f, uI, oz,
    fun a ha => ?_, fun t ht tL a ha => ?_⟩
  · rw [MonoidHom.finsetProd_apply]
    refine Finset.prod_eq_one fun q hq => cf q 1 (one_mem _) (fun e => (Finset.mem_erase.1 hq).1 ?_) a (by simpa using ha)
    exact (nl q 1 (one_mem _) e)
  · let q₀ : Q := ((⟨t, ht⟩ : Gal k) : Q)
    have n₀ : q₀ ≠ q₁ := fun e => tL (by
      have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)
      simpa using this)
    have et : t⁻¹ * a * t = u := by rw [ha]; group
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single_of_mem q₀ (Finset.mem_erase.2 ⟨n₀, Finset.mem_univ _⟩)
      fun q _ ne => cf q t ht (fun e => ne (nl q t ht e)) a (by rw [et]; exact uD)]
    obtain ⟨c, ec⟩ := QuotientGroup.mk_out_eq_mul ((Gal L).subgroupOf (Gal k)) (⟨t, ht⟩ : Gal k)
    let c' : Gal L := ⟨c.1.1, c.2⟩
    have hr : r q₀ = t * c' := congrArg Subtype.val ec
    have e5 : cjH g ψ (rk q₀) a = ψ (c'⁻¹ * u * c') := by
      show ψ ⟨_, _⟩ = _
      congr 1
      apply Subtype.ext
      show (r q₀)⁻¹ * a * r q₀ = (c' : G)⁻¹ * u * c'
      rw [hr, ha]
      group
    rw [e5, map_mul, map_mul, map_inv, mul_comm _ (ψ c'), ← mul_assoc, mul_comm (ψ c')]
    simp [pu]
end AdmissibleField
