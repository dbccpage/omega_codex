import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.UniversalTwist
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.MatrixLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
namespace ArtinSoluble.R.Nine
open Polynomial IsLocalRing Lines Density Matrix

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {W : Set (Place p)} {Λ κ ν : Type} [CommRing Λ] [Field κ] [Algebra Λ κ]
  [Fintype ν] [DecidableEq ν] {ρ ρ' : MatRep D.GK ν Λ} {E : ImagQuad p}

variable (κ) in
def Spans (ρ : MatRep D.GK ν Λ) : Prop := Submodule.span κ (Set.range fun g => (ρ g).map (algebraMap Λ κ)) = ⊤

theorem localInv_eq_bot {V : MatRep D.GK ν κ} {v : Place p} {g : D.GK} (hg : g • v = v) (h : (1 - V g).det ≠ 0) :
    localInv V.lin v = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun x hx => eq_zero_of_mulVec_eq_zero h (by
    rw [sub_mulVec, one_mulVec, sub_eq_zero]; exact (hx g hg).symm)

namespace Point
variable (P : Point D Λ κ D.pR W)

abbrev A : Type := Iwasawa Λ (Cl D.K.toSubgroup P.S)

noncomputable instance : Algebra P.A κ := P.f.toRingHom.toAlgebra
instance : IsFiniteZpModule p (Cl D.K.toSubgroup P.S) := System.zpFinite P.good.toIsLevel

theorem spec_eq (g : D.GK) : spec ρ P.f g = P.χ g • (ρ g).map (algebraMap Λ κ) := spec_apply _ _

theorem χ_ne_zero (g : D.GK) : P.χ g ≠ 0 := ((Group.isUnit g).map P.χ).ne_zero

theorem det_ne_zero {g : D.GK} (h : P.a (toCl _ P.S g) ≠ 1) (M : Matrix ν ν Λ) :
    (1 - P.χ g • M.map (algebraMap Λ κ)).det ≠ 0 := by
  rw [← Amitsur.eval₂_charpolyRev]; exact P.gen _ h _ (charpolyRev_coeff_zero M)

theorem χ_z_ne : P.χ P.z ≠ (P.χ P.z)⁻¹ := fun h =>
  P.gen _ P.a_z (1 - X * X) (by simp) (by
    rw [← χ_apply, map_sub, map_one, map_mul, aeval_X, sub_eq_zero]
    nth_rw 2 [h]; exact (mul_inv_cancel₀ (P.χ_ne_zero _)).symm)

noncomputable def H : Subgroup D.GK := (ramKer D.K D.pR).subgroupOf D.K ⊓ (toCl _ P.S).toMonoidHom.ker

theorem mem_H {g : D.GK} : g ∈ P.H ↔ ↑g ∈ ramKer D.K D.pR ∧ toCl _ P.S g = 1 := .rfl

instance : P.H.Normal := by unfold H; infer_instance

theorem eps_H {g : D.GK} (h : g ∈ P.H) : eps p g = 1 :=
  (ramKer_le_iff (L := epsKer p) D.isGoodModulus_basePlaces.stable (isClosed_singleton.preimage (eps p).continuous)).mpr
    (fun _ hw _ hx => Place.eps_eq_one_of_mem_I (fun h => hw (.inl h)) hx.1) h.1

theorem deepCoset {g : D.GK} (hg : eps p g = 1) : IsDeepCoset P.S P.H g :=
  ⟨fun x hx => ⟨ramKer_mono le_rfl P.le hx, (cl_coe x).symm.trans (cl_eq_one_of_mem_ramKer hx)⟩, fun _ => P.eps_H, hg⟩

theorem z_central (g : D.GK) : P.z * g * P.z⁻¹ * g⁻¹ ∈ P.H := by
  obtain ⟨w, hw, hz⟩ := P.z_mem
  have h : ↑P.z ∈ ramKer D.K D.pR := I_le_ramKer _ hw ⟨hz, P.z.2⟩
  exact P.mem_H.mpr ⟨by simpa [mul_assoc] using mul_mem h (conj_mem_ramKer g.2 (inv_mem h)), by simp⟩

theorem good_lines {g : D.GK} (hg : D.toΓ g ≠ 1) {n : ℕ} {Q : Fin n → Marked p} (hQ : ∀ i, Q i ∈ coset P.H g)
    (hd : ∀ i, (Q i).IsDeep D.K) : D.IsGoodModulus (P.S ∪ primes D.K Q) := by
  refine goodModulus_union P.good (System.isPrimeSet_iUnion _) fun w hw => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
  obtain ⟨γ, hγ, e⟩ := hQ i
  refine good_prime ⟨(hd i).moving.not_mem_pPlaces, (γ * g : D.GK), e ▸ (hd i).isFrob.mem_D, (γ * g).2, ?_⟩ (hd i).deep w hi
  exact (toΓ_eq_of_toCl P.good.pPlaces_subset (g := γ * g) (by rw [map_mul, (P.mem_H.mp hγ).2, one_mul])).trans_ne hg

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]

instance : CA.IsCNL P.A := {}

theorem isRep (hρ : ρ.IsRep Λ D.pR) : (spec ρ P.f).IsRep P.A P.S :=
  (isRep_twistBy (hρ.mono P.le) P.good.toIsLevel).base κ

theorem spec_z (hρ : ρ.IsRep Λ D.pR) : spec ρ P.f P.z = P.χ P.z • 1 := by simp [spec_eq, hρ.unr _ P.z_mem]

theorem tate_z (hρ : ρ.IsRep Λ D.pR) : (spec ρ P.f).tate P.A P.z = (P.χ P.z)⁻¹ • 1 := by
  have : ρ P.z⁻¹ = 1 := (MonoidHom.ker ρ).inv_mem (hρ.unr _ P.z_mem)
  simp [MatRep.tate_apply, spec_eq, this, epsChar_eq_one P.eps_z]

theorem spec_H (hρ : ρ.IsRep Λ D.pR) {g : D.GK} (h : g ∈ P.H) : spec ρ P.f g = 1 := by
  simp [spec_apply, (P.mem_H.mp h).2, hρ.ramKer D.isGoodModulus_basePlaces.stable h.1]

theorem sah_of_span_eq_top_of_scalar {V : MatRep D.GK ν κ} (hs : Submodule.span κ (Set.range V) = ⊤) (hH : ∀ g ∈ P.H, V g = 1) {ζ : κ}
    (hζ : ζ ≠ 1) (hz : V P.z = ζ • 1) : SahLemmaHypotheses V.lin P.H := by
  have e : ∀ g, V.lin g = toLin' (V g) := fun _ => rfl
  refine ⟨inferInstance, fun g hg => by rw [e, hH g hg, toLin'_one]; rfl,
    span_of_smul toLin' hs fun g => ⟨g, 1, one_ne_zero, by rw [e, one_smul]⟩, P.z, P.z_central, ?_⟩
  have := (sub_ne_zero.mpr hζ).isUnit.map (algebraMap κ (Module.End κ (ν → κ)))
  rw [map_sub, map_one] at this
  rw [e, hz, map_smul, toLin'_one]; exact this

theorem span_spec (hs : Spans κ ρ) : Submodule.span κ (Set.range (spec ρ P.f)) = ⊤ :=
  span_of_smul (.refl κ _) hs fun g => ⟨g, _, P.χ_ne_zero g, P.spec_eq g⟩

theorem sah_spec (hρ : ρ.IsRep Λ D.pR) (hs : Spans κ ρ) : SahLemmaHypotheses (spec ρ P.f).lin P.H :=
  P.sah_of_span_eq_top_of_scalar (P.span_spec hs) (fun _ => P.spec_H hρ) (fun h => P.χ_z_ne (by rw [h, inv_one])) (P.spec_z hρ)

theorem sah_tate_spec (hρ : ρ.IsRep Λ D.pR) (hs : Spans κ ρ) : SahLemmaHypotheses ((spec ρ P.f).tate P.A).lin P.H :=
  P.sah_of_span_eq_top_of_scalar (span_of_smul (transposeLinearEquiv ν ν κ κ) (P.span_spec hs)
      fun g => ⟨g⁻¹, _, (epsChar _ P.A κ g⁻¹).ne_zero, by rw [MatRep.tate_apply, inv_inv]; rfl⟩)
    (fun g hg => by simp [MatRep.tate_apply, P.spec_H hρ (inv_mem hg), epsChar_eq_one (P.eps_H hg)])
    (fun h => P.χ_z_ne (by rw [h, inv_eq_one.mp h])) (P.tate_z hρ)

variable (ρ) in
theorem localInv_spec {v : Place p} (hv : v ∈ P.S) (hW : v ∉ W) : localInv (spec ρ P.f).lin v = ⊥ := by
  obtain ⟨g, hg, h⟩ := P.reg v hv hW
  exact localInv_eq_bot hg (P.spec_eq (ρ := ρ) g ▸ P.det_ne_zero h _)

variable (ρ) in
theorem localInv_tate {v : Place p} (hv : v ∈ P.S) (hW : v ∉ W) : localInv ((spec ρ P.f).tate P.A).lin v = ⊥ := by
  obtain ⟨g, hg, h⟩ := P.reg v hv hW
  obtain ⟨j⟩ := padicHom_nonempty (PComplete.mem_maximalIdeal p Λ)
  obtain ⟨e, he⟩ : ∃ e, (epsChar _ P.A κ g⁻¹ : κ) = algebraMap Λ κ e :=
    ⟨_, (epsChar_eq (PComplete.mem_maximalIdeal p P.A) ((algebraMap Λ P.A).comp j) _).trans (P.f.commutes _)⟩
  refine localInv_eq_bot (g := g⁻¹) (inv_smul_eq_iff.mpr hg.symm) ?_
  rw [MatRep.tate_apply, inv_inv, spec_eq, he]
  convert P.det_ne_zero h (e • (ρ g)ᵀ) using 3
  ext i k; simp [mul_left_comm]

theorem trace_eq [CharZero κ] [Nonempty ν] (hW : ∀ v, v ∉ W) (hE : D.K ≤ E.E) (hρ : ρ.IsRep Λ D.pR) (hρ' : ρ'.IsRep Λ D.pR)
    (hs : Spans κ ρ) (hs' : Spans κ ρ') {g : D.GK} (hg : eps p g = 1) (hΓ : D.toΓ g ≠ 1) {ℓ ℓ' : ν → κ}
    (hℓ : IsLineMat 1 (spec ρ P.f g) ℓ 0 0) (hℓ' : IsLineMat 1 (spec ρ' P.f g) ℓ' 0 0)
    (hmain : ∀ T, D.IsGoodModulus T → Associated (xi ρ E T) (xi ρ' E T)) (x : D.GK) :
    algebraMap Λ κ (ρ x).trace = algebraMap Λ κ (ρ' x).trace := by
  by_contra hx
  replace hx : (spec ρ P.f x).trace ≠ (spec ρ' P.f x).trace := by
    simpa [spec_eq, P.χ_ne_zero, AddMonoidHom.map_trace] using hx
  have tr : ∀ (V V' : MatRep D.GK ν κ) (f : (ν → κ) ≃ₗ[κ] ν → κ), (∀ g v, f (V.lin g v) = V'.lin g (f v)) →
      ∀ g, (V g).trace = (V' g).trace := fun V V' f hf g => by
    rw [← trace_toLin'_eq, ← trace_toLin'_eq, ← LinearMap.trace_conj' _ f]
    congr 1
    exact LinearMap.ext fun v => (hf g (f.symm v)).trans (by rw [f.apply_symm_apply]; rfl)
  obtain ⟨n, Q, hQ, hl, hl', hn⟩ := MatRep.exists_not_proportional (odd D) (.xi hE P.good.toIsLevel) (P.deepCoset hg)
    (P.isRep hρ) (P.isRep hρ') (fun v hv => ⟨P.localInv_spec _ hv.1 (hW v), P.localInv_spec _ hv.1 (hW v)⟩)
    (fun v hv => ⟨P.localInv_tate _ hv.1 (hW v), P.localInv_tate _ hv.1 (hW v)⟩)
    (fun i => by fin_cases i; exacts [P.sah_spec hρ hs, P.sah_tate_spec hρ hs, P.sah_spec hρ' hs', P.sah_tate_spec hρ' hs'])
    (fun i j f hf => by
      have h := tr _ _ f hf
      have h3 := And.intro (h P.z) (And.intro (h x) (h x⁻¹))
      clear h hf f
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | simp [P.spec_z hρ, P.spec_z hρ', P.tate_z hρ, P.tate_z hρ', P.χ_z_ne, P.χ_z_ne.symm, hx, hx.symm,
            MatRep.tate_apply (g := x⁻¹)] at h3)
    (.of_charZero _) hℓ hℓ'
  have hT := P.good_lines hΓ hQ hl.new.deep
  obtain ⟨Q₁, hQ₁, hg₁, -, ho, hr⟩ := exists_aux P.a P.eps_z P.a_z hT.toIsLevel Set.subset_union_left
  have hU := goodModulus_union hT hQ₁ hg₁
  obtain ⟨u, hu⟩ := (isFree_of_onto ho hl.new.deep (fun i => .inr (Set.mem_iUnion.mpr ⟨i, Place.mem_prime_self _ _⟩))
    hl.new.inj hU.stable).galVec_eq_galVec (f := P.f.toRingHom) (W := spec ρ P.f) (W' := spec ρ' P.f)
    hU.toIsLevel Set.subset_union_left (hρ.mono P.le) (hρ'.mono P.le) rfl rfl (RingHom.id P.A) (fun _ => rfl) hl hl'
    (fun w hw => by
      have hφ := D.isFrob_someFrob D.K le_rfl w
      have := P.det_ne_zero (ν := ν) (hr w (hw.1.resolve_left hw.2) _ hφ)
      exact ⟨_, hφ, by simp only [spec_eq]; exact ⟨(this _).isUnit, (this _).isUnit⟩⟩) (hmain _ hU)
  exact hn ⟨u, hu⟩

end Point
end ArtinSoluble.R.Nine
