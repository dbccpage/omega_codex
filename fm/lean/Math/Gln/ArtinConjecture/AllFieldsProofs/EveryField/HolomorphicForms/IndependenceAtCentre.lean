import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.CentreTaylor
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.PresentationMinor
import Gln.ArtinConjecture.AllFields.EveryField.Companions.PositionLimit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

theorem isPoint_centre (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) : IsPoint (ctr (γ.tay pt)) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have e : ctr (γ.tay pt) = pt.evHom γ.χ := by
    ext a
    show PowerSeries.constantCoeff (γ.jet (ev ι a)) = _
    rw [Path.jet_zero γ (Torus.holOn_ev pt a)]
    rfl
  rw [e]; exact pt.isPoint_evHom γ.χ

theorem indep_core {σ : Type} [Fintype σ] [DecidableEq σ] (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι)
    {r : MatRep K.fixingSubgroup (Fin N) Λ} {w : Fin N → ℤ} (cont : r.Cont Λ)
    (o : IsOrd (r.map ι) w) (hi : High t m w) (c : σ → Form K.fixingSubgroup (Fin N) C⟦X⟧)
    (y : σ → K.fixingSubgroup → Fin N → C) (hy : ∀ k, y k ∈ Blk.cocycles (tw (𝒯 := 𝒯) (r.map ι) γ.χ))
    (det : (Matrix.of fun i k => ((c i).map PowerSeries.constantCoeff).val (y k)).det ≠ 0) :
    ∃ z : σ → contCocycles (Iwasawa Λ 𝒯.G) (locTw 𝒯.π r).lin ∅,
      IsUnit (Matrix.of fun i k => Form.on (γ.tay pt) (locTw 𝒯.π r) (c i) (z k)).det := by
  set e := ctr (γ.tay pt) with he
  have hp : (p : Iwasawa Λ 𝒯.G) ∈ maximalIdeal (Iwasawa Λ 𝒯.G) := PComplete.mem_maximalIdeal p _
  have cont' : (locTw 𝒯.π r).Cont (Iwasawa Λ 𝒯.G) := by
    have c0 : IsCont (Iwasawa Λ 𝒯.G) fun g => Iwasawa.of Λ (𝒯.π g) := by
      refine ((isCont_char_iff (χ := Iwasawa.univChar Λ 𝒯.G)).2 fun j => ?_).comp 𝒯.π.continuous
      obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar 𝒯.G _ (PComplete.mem_maximalIdeal p Λ) j
      rw [Iwasawa.maximalIdeal_eq]; exact eventually_of_mem U.mem_nhds_one hU
    intro i k
    have hl : (fun g => locTw 𝒯.π r g i k) = fun g => Iwasawa.of Λ (𝒯.π g) * algebraMap Λ (Iwasawa Λ 𝒯.G) (r g i k) := by
      funext g
      simp [locTw]
    show IsCont _ (fun g => locTw 𝒯.π r g i k)
    rw [hl]; exact c0.mul (cont.localHom (algebraMap Λ (Iwasawa Λ 𝒯.G)) i k)
  have two : ∀ v : Fin N → C, (∀ g, v ᵥ* (locTw 𝒯.π r g).map e = e (ArtinAllFields.padicIntHom p (Iwasawa Λ 𝒯.G) (fixingCyclotomicCharacter g)) • v) → v = 0 := by
    intro v hv
    have R := (Path.regular γ pt o hi).two (fun i => PowerSeries.C (v i)) (fun g i => by
      rw [mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
      have := congrFun (hv g) i
      simp only [he, ctr, RingHom.comp_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
        PowerSeries.constantCoeff_C]
      rw [sub_eq_zero]; exact this)
    funext i
    have := R i
    rw [mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C, isUnit_iff_ne_zero, not_not] at this
    exact this
  obtain ⟨mm, n, D, u, X, Δ, P, hX, hΔ⟩ := exists_unit_minor (locTw 𝒯.π r) hp cont' (ArtinAllFields.padicIntHom p _) e two
  obtain ⟨Y, L, H⟩ := span_at e (isPoint_centre γ pt) (locTw 𝒯.π r) P hX
  have hmap : (fun g => (locTw 𝒯.π r g).map e) = tw (𝒯 := 𝒯) (r.map ι) γ.χ := by
    funext g; ext i j
    rw [Matrix.map_apply, he, (centre_taylor_localTwist_and_mem_cocycles γ pt r cont).1 g i j]
    simp [tw]
  have hy' : ∀ k, y k ∈ Blk.cocycles fun g => (locTw 𝒯.π r g).map e := fun k => by rw [hmap]; exact hy k
  have hyl : ∀ k g i, y k g i = ∑ l, ((e Δ)⁻¹ * ((L l).map e).val (y k)) * e ((Y l).1 g i) := by
    intro k g i
    rw [← inv_mul_cancel_left₀ hΔ (y k g i), H (y k) (hy' k) g i, Finset.mul_sum]
    simp only [mul_assoc]
  have hon : ∀ i l, PowerSeries.constantCoeff (Form.on (γ.tay pt) (locTw 𝒯.π r) (c i) (Y l)) =
      (c i).sum fun a x => PowerSeries.constantCoeff x * e ((Y l).1 a.1 a.2) := by
    intro i l
    simp only [Form.on, Form.val, map_finsuppSum, map_mul, Function.comp, he, ctr, RingHom.comp_apply]
  let Q : Matrix σ (Fin n) C := Matrix.of fun i l => PowerSeries.constantCoeff (Form.on (γ.tay pt) (locTw 𝒯.π r) (c i) (Y l))
  let A : Matrix (Fin n) σ C := Matrix.of fun l k => (e Δ)⁻¹ * ((L l).map e).val (y k)
  have key : ∀ (i : σ) (a : Fin n → C) (z : K.fixingSubgroup → Fin N → C), (∀ g j, z g j = ∑ l, a l * e ((Y l).1 g j)) →
      ((c i).map PowerSeries.constantCoeff).val z = ∑ l, ((c i).sum fun b x => PowerSeries.constantCoeff x * e ((Y l).1 b.1 b.2)) * a l := by
    intro i a z hz
    rw [val_map]
    simp only [hz]
    simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by ring
  have hM : (Matrix.of fun i k => ((c i).map PowerSeries.constantCoeff).val (y k)) = Q * A := by
    ext i k
    rw [Matrix.of_apply, Matrix.mul_apply, key i (fun l => (e Δ)⁻¹ * ((L l).map e).val (y k)) (y k) (hyl k)]
    exact Finset.sum_congr rfl fun l _ => by simp only [Q, A, Matrix.of_apply, hon]
  have hQ : ∀ v : σ → C, v ᵥ* Q = 0 → v = 0 := fun v hv =>
    Matrix.eq_zero_of_vecMul_eq_zero det (by rw [hM, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul])
  obtain ⟨s, hs⟩ := ArtinAllFields.EF.MC.Det.exists_minor hQ
  refine ⟨fun k => Y (s k), ?_⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, isUnit_iff_ne_zero]
  convert hs using 2
  ext i k
  rfl

end ArtinAllFieldsProofs.CochainLinearForms
