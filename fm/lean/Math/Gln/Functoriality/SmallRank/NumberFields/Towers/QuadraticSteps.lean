import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Topology
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hu

structure IsIndexTwoNormalSubgroup (H H₁ : Subgroup G) : Prop where
  le : H₁ ≤ H
  ex : ∃ s ∈ H, s ∉ H₁
  two : ∀ g ∈ H, ∀ h ∈ H, g ∉ H₁ → h ∉ H₁ → g⁻¹ * h ∈ H₁
  nor : ∀ g ∈ H, ∀ h ∈ H₁, g * h * g⁻¹ ∈ H₁
  sq : ∀ g ∈ H, g * g ∈ H₁

theorem isIndexTwoNormalSubgroup_of_step {K K₁ : Fld} (h : Step 2 K K₁) : IsIndexTwoNormalSubgroup (Gal K) (Gal K₁) := by
  obtain ⟨-, -, -, le, ⟨ξ, hξ, hk, s, hs, e⟩, -⟩ := h
  have one_or : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  have sq1 : ∀ x : Multiplicative (ZMod 2), x * x = 1 := by decide
  have inK : ∀ g ∈ Gal K, g ∉ Gal K₁ → ξ g = Multiplicative.ofAdd 1 := fun g hg hn =>
    (one_or _).resolve_left fun h1 => hn ((hk g hg).1 h1)
  have hinv : ∀ g ∈ Gal K, ξ g⁻¹ = ξ g := fun g hg => by
    have := hξ g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel] at this
    have h1 : ξ 1 = 1 := by
      have := hξ 1 (one_mem _) 1 (one_mem _); simp only [mul_one] at this
      exact (mul_eq_left.1 this.symm)
    rw [h1] at this
    calc ξ g⁻¹ = ξ g * ξ g * ξ g⁻¹ := by rw [sq1, one_mul]
      _ = ξ g := by rw [mul_assoc, ← this, mul_one]
  have le' : Gal K₁ ≤ Gal K := Gal_anti le
  refine ⟨le', ⟨s, hs, fun m => ?_⟩, fun g hg h hh gn hn => ?_, fun g hg h hh => ?_, fun g hg => ?_⟩
  · have := (hk s hs).2 m; rw [e] at this; exact absurd this (by decide)
  · refine (hk _ (mul_mem (inv_mem hg) hh)).1 ?_
    rw [hξ _ (inv_mem hg) _ hh, hinv g hg, inK g hg gn, inK h hh hn]; decide
  · refine (hk _ (mul_mem (mul_mem hg (le' hh)) (inv_mem hg))).1 ?_
    rw [hξ _ (mul_mem hg (le' hh)) _ (inv_mem hg), hξ _ hg _ (le' hh), (hk h (le' hh)).2 hh, mul_one,
      hinv g hg, sq1]
  · exact (hk _ (mul_mem hg hg)).1 (by rw [hξ _ hg _ hg, sq1])

theorem quad_ex (hQd : AutomorphicTensorProduct.Quad) (l : ℕ) [Fact l.Prime] {K : Fld} [NumberField K] (hK : Fd K)
    (Q : Finset (Ideal Zb)) (hQm : ∀ P ∈ Q, P.IsMaximal) (X : Fld) (fX : FiniteDimensional ℚ X)
    (gX : GalOver K X) : ∃ K₁ : Fld, Step 2 K K₁ ∧ LinearlyDisjointFromGalois K K₁ X ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K₁ P) ∧ ∀ P ∈ Q, loc K P ≤ Gal K₁ := by
  obtain ⟨cm, unr⟩ := fd_cm K hK
  let B : Finset (AutomorphicTensorProduct.Pl K) := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.finite_over l Fact.out).toFinset ∪
    Q.attach.image fun P => (pt K P.1 (hQm P.1 P.2)).v
  obtain ⟨k', _, _, s, σ, ξ, C, ok, dj, hB, -⟩ := hQd K X B ∅ unr fX gX
  have st : Step 2 K k' := step_of_cyc C Nat.prime_two ok hK
  have hK' : Fd k' := st.2.1
  refine ⟨k', st, dj, fun P hP hl => ?_, fun P hPQ => ?_⟩
  · have hv : (pt K P hP).v ∈ B := Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2
      ((CharactersWithLocalConditions.nat_mem_under K P l).2 hl))
    have e := ((ke.split_iff_split_place K P hP hK).2 k' C.le).2
    exact (ke.split_iff_split_place k' P hP hK').1.2 ((hB _ hv).2 _ e)
  · have hv : (pt K P (hQm P hPQ)).v ∈ B := Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨P, hPQ⟩, Finset.mem_attach _ _, rfl⟩)
    have := (((ke.split_iff_split_place K P (hQm P hPQ) hK).2 k' C.le).1.1 (hB _ hv).1) 1 (one_mem _)
    rwa [one_smul] at this

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem far_symm {P P' : Ideal Zb} (h : Far P P') : Far P' P := fun p hp h1 h2 => h p hp h2 h1

theorem gal_at (hGAL : GaloisRepresentationAtSplitPlace) (hAt : K.At) (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hGt : K.InertialTypeCompatibility) (hTy : K.TypeIrreducibleModEll)
    {K K₁ : Fld} [NumberField K] [NumberField K₁] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {P₁ P₂ : Ideal Zb}
    {e : ℕ} {ϑ : G → ℂˣ} (hr : Rg π) (hs1 : Spl K P₁) (hc1 : IsSupercuspidalAt₂ π P₁) (hn1 : (l : Zb) ∉ P₁)
    (hfar : Far P₁ P₂) (hP₂ : P₂.IsMaximal) (hn2 : (l : Zb) ∉ P₂) (hty : IsDepthZeroSupercuspidalType π P₂ e ϑ) (hT : FieldTower₃ K K₁)
    (hK₁ : Fd K₁) (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K₁ P) (hsp1 : loc K P₁ ≤ Gal K₁)
    (hsp2 : loc K P₂ ≤ Gal K₁) : ∃ (π₁ : Cusp K₁ (Fin n)) (R₁ : Rep n (Ol l)), π₁.Unitary ∧ IsWeakBaseChangeOf π π₁ ∧
      Rg π₁ ∧ IsAttachedIntegerExponent π₁ ι (hf n) R₁ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K₁) (gen R₁) ∧ Cmp π₁ ι R₁ ∧ Irr (loc K P₂) (gen R₁) := by
  have hpos : 0 < n := by have := hr.one; omega
  obtain ⟨π₁, hu₁, hbc⟩ := hBc n K K₁ π P₁ hpos hr.fd hT hr.conjSelfDual₂.1 hc1 hsp1
  have U := hUp n K K₁ π π₁ hr.fd hT hr.conjSelfDual₂.1 hu₁ hbc
  have hrg₁ := U.2.2.2.2.1 hr
  have s1 := (U.2.2.2.2.2.2 P₁).1 hs1
  have c1 := ((U.2.2.2.2.2.2 P₁).2.2.2.2.2.2.2.2 hsp1).2.1 hc1
  obtain ⟨R₁, ha, hss, hcmp⟩ := hGAL l n K₁ ι π₁ P₁ hrg₁ (.inr hell) s1 c1 hn1
  have fK : FiniteDimensional ℚ K := hr.fd.1.fd
  have fK₁ : FiniteDimensional ℚ K₁ := hK₁.1.fd
  have hle := le_of_fieldTower₂ hT
  have eL := loc_eq hle hsp2
  have eI : Ine P₂ ⊓ Gal K₁ = Ine P₂ ⊓ Gal K :=
    le_antisymm (inf_le_inf_left _ (Gal_anti hle)) fun x hx => ⟨hx.1, hsp2 (LocalLiftingRing.B.mem_loc_of_mem_inertia hx)⟩
  have eq : GaloisComparison.qq K₁ P₂ = GaloisComparison.qq K P₂ := (ke.residueCard_eq_of_decomposition_eq fK fK₁ hP₂ eL.symm).symm
  have tm : Tm K₁ P₂ e ϑ := by unfold Tm; rw [eI]; exact hty.1
  have ord : orderOf (GaloisComparison.qq K₁ P₂ : ZMod e) = n := by rw [eq]; exact hty.2.2.1
  have ty₁ := ((U.2.2.2.2.2.2 P₂).2.2.2.2.2.2.2.1 e ϑ hty).1 tm ord
  have hin := ((hGt l n K₁ ι π₁ R₁ P₂ P₁ hrg₁ ha s1 c1 hn1 (far_symm hfar) hss hP₂ hn2).1 _ ty₁.2.2.2).1
  have irr := (hTy l n e K₁ ι R₁ P₂ ϑ fK₁ hP₂ (isRep_mono inf_le_right ha.1) tm ty₁.2.1 ty₁.2.2.1 hin).1
  exact ⟨π₁, R₁, hu₁, hbc, hrg₁, ha, hss, hcmp, eL ▸ irr⟩

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem dense_sub (hc : Chebotarev) {k k' : Fld} (hk : k ≤ k') [fd : FiniteDimensional ℚ k']
    {X : Type} [TopologicalSpace X] [T2Space X] {f f' : G → X} (h : ContinuousOn f (Gal k'))
    (h' : ContinuousOn f' (Gal k')) (e : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ φ, IsFrob k P φ → φ ∈ Gal k' → f φ⁻¹ = f' φ⁻¹)
    {g} (hg : g ∈ Gal k') : f g = f' g := by
  by_contra ne
  obtain ⟨B, e⟩ := e
  have o := (isOpen_Gal k').mem_nhds hg
  have := ((h g hg).continuousAt o).ne_iff_eventually_ne ((h' g hg).continuousAt o) |>.1 ne
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  have := c.tendsto (by rwa [one_mul])
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fd hN)
  obtain ⟨P, p1, p2, -, φ, p3, p4⟩ := hc k M c1 (c3.over (hk.trans (le_sup_left.trans c2))) g⁻¹
    (inv_mem (Gal_anti hk hg)) (B.filter Nat.Prime) (by simp)
  have hφ : φ ∈ Gal k' := by
    have := mul_mem (Gal_anti (le_sup_left.trans c2) p4) hg
    simpa using inv_mem this
  have := hs (Gal_anti (le_sup_right.trans c2) p4)
  simp only [Set.mem_preimage, inv_mul_cancel_right, Set.mem_setOf_eq] at this
  exact this (e P p1 (fun p a b => p2 p (by simp [a, b])) φ p3 hφ)

theorem frob_up {K K' : Fld} [FiniteDimensional ℚ K] [FiniteDimensional ℚ K'] (h : K ≤ K') {P : Ideal Zb}
    (hP : P.IsMaximal) (hs : loc K P ≤ Gal K') {φ : G} (hφ : IsFrob K P φ) : IsFrob K' P φ := by
  refine ⟨hs (LocalLiftingRing.B.frob_loc inferInstance hP hφ), ?_⟩
  have e := ke.residueCard_eq_of_decomposition_eq (inferInstance : FiniteDimensional ℚ K) (inferInstance : FiniteDimensional ℚ K') hP
    (loc_eq h hs).symm
  have h2 := hφ.2
  simp only [GaloisComparison.qq] at e
  rwa [e] at h2

def CompatibleAtSplitPlaces (ι : Ql l ≃+* ℂ) {K : Fld} [NumberField K] (π : Cusp K (Fin n)) (K' : Fld) (R : Rep n (Ol l)) : Prop :=
  IsRep (Gal K') R ∧ AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, loc K P ≤ Gal K' → ∀ φ, IsFrob K P φ →
    (gen R φ⁻¹).val.charpoly.map ι.toRingHom = hp π (hf n) P hP

theorem compatibleAtSplitPlaces_of_baseChange (hUp : K.Up) (hSat : SatakeBaseChangeSplit) {K K₁ : Fld} [NumberField K] [NumberField K₁] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {π₁ : Cusp K₁ (Fin n)} {R₁ : Rep n (Ol l)} (hr : Rg π) (hT : FieldTower₃ K K₁)
    (hu₁ : π₁.Unitary) (hbc : IsWeakBaseChangeOf π π₁) (ha : IsAttachedIntegerExponent π₁ ι (hf n) R₁) : CompatibleAtSplitPlaces ι π K₁ R₁ := by
  have U := hUp n K K₁ π π₁ hr.fd hT hr.conjSelfDual₂.1 hu₁ hbc
  have fK : FiniteDimensional ℚ K := hr.fd.1.fd
  have fK₁ : FiniteDimensional ℚ K₁ := (U.1).1.fd
  obtain ⟨hR, B, hB⟩ := ha
  refine ⟨hR, B, fun P hP hoff _ hs φ hφ => ?_⟩
  obtain ⟨hsph, hF⟩ := hB P hP hoff
  have hsph0 := ((U.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 hs).1 hsph
  rw [← hSat n K K₁ π π₁ P hP (hf n) hr.fd hT hr.conjSelfDual₂.1 hu₁ hbc hs hsph0]
  exact hF.2 φ (frob_up (le_of_fieldTower₂ hT) hP hs hφ)

theorem iso_on_compositum_of_compatibleAtSplitPlaces (hc : Chebotarev) {K Ka Kb : Fld} [NumberField K] [FiniteDimensional ℚ Ka] [FiniteDimensional ℚ Kb]
    {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {Ra Rb : Rep n (Ol l)} (hKa : K ≤ Ka) (hKb : K ≤ Kb)
    (sa : CompatibleAtSplitPlaces ι π Ka Ra) (sb : CompatibleAtSplitPlaces ι π Kb Rb) (ia : Irr (Gal (Ka ⊔ Kb)) (gen Ra))
    (ib : Irr (Gal (Ka ⊔ Kb)) (gen Rb)) : Iso (Gal (Ka ⊔ Kb)) (gen Ra) (gen Rb) := by
  have hle : K ≤ Ka ⊔ Kb := hKa.trans le_sup_left
  have ca : ContinuousOn (fun g => (gen Ra g).val) (Gal (Ka ⊔ Kb)) := sa.1.2.mono fun _ h => Gal_sup_le_left h
  have cb : ContinuousOn (fun g => (gen Rb g).val) (Gal (Ka ⊔ Kb)) := sb.1.2.mono fun _ h => Gal_sup_le_right h
  have tr : ∀ g ∈ Gal (Ka ⊔ Kb), (gen Ra g).val.trace = (gen Rb g).val.trace := fun g hg => by
    refine dense_sub hc hle (f := fun g => (gen Ra g).val.trace) (f' := fun g => (gen Rb g).val.trace)
      (continuous_id.matrix_trace.comp_continuousOn ca) (continuous_id.matrix_trace.comp_continuousOn cb)
      (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and sa.2 sb.2) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram (Ka ⊔ Kb) inferInstance))
        fun P hP h φ hφ hφM => ?_) hg
    have := hP
    have hs : loc K P ≤ Gal (Ka ⊔ Kb) := ClassFieldsTheory.R.loc_le_Gal hle hφ hφM fun x hx => h.2 hx.1
    have e1 := h.1.1 hP (hs.trans Gal_sup_le_left) φ hφ
    have e2 := h.1.2 hP (hs.trans Gal_sup_le_right) φ hφ
    have := Polynomial.map_injective _ ι.toRingHom.injective (e1.trans e2.symm)
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, this]
  have hmA : IsHom (Gal (Ka ⊔ Kb)) (gen Ra) := fun a ha b hb =>
    hom_gen sa.1.1 a (Gal_sup_le_left ha) b (Gal_sup_le_left hb)
  have hmB : IsHom (Gal (Ka ⊔ Kb)) (gen Rb) := fun a ha b hb =>
    hom_gen sb.1.1 a (Gal_sup_le_right ha) b (Gal_sup_le_right hb)
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (ρ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hmA) (ρ' := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hmB)
    (fun U hU => (semisimple_of_irreducible₁₀ ia U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun U hU => (semisimple_of_irreducible₁₀ ib U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (funext fun g => tr g g.2)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem iso_refl (H : Subgroup G) (r : Rep n (Ql l)) : Iso H r r := ⟨1, fun _ _ => by simp⟩

theorem iso_symm {H : Subgroup G} {r r' : Rep n (Ql l)} (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

theorem iso_trans {H : Subgroup G} {r r' r'' : Rep n (Ql l)} (h : Iso H r r') (h' : Iso H r' r'') :
    Iso H r r'' := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := h'
  exact ⟨Y * X, fun g hg => by rw [hY g hg, hX g hg]; group⟩

theorem iso_mono {H H' : Subgroup G} (hle : H' ≤ H) {r r' : Rep n (Ql l)} (h : Iso H r r') : Iso H' r r' := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X, fun g hg => hX g (hle hg)⟩

theorem iso_congr {H : Subgroup G} {r r' s : Rep n (Ql l)} (h : Iso H r s) (e : ∀ g ∈ H, r g = r' g) :
    Iso H r' s := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X, fun g hg => by rw [hX g hg, e g hg]⟩

theorem irr_iso {H : Subgroup G} {r r' : Rep n (Ql l)} (h : Iso H r r') (hi : Irr H r) : Irr H r' := by
  obtain ⟨X, hX⟩ := h
  intro V hV
  let W := V.comap (Matrix.toLin' X.val)
  have hW : ∀ g ∈ H, ∀ v ∈ W, (r g).val *ᵥ v ∈ W := fun g hg v hv => by
    simp only [W, Submodule.mem_comap, Matrix.toLin'_apply] at hv ⊢
    have := hV g hg _ hv
    rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
      ← Matrix.mulVec_mulVec] at this
    exact this
  have key : ∀ v, v ∈ V ↔ (X⁻¹).val *ᵥ v ∈ W := fun v => by
    simp only [W, Submodule.mem_comap, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rcases hi W hW with h0 | h1
  · left; ext v; rw [key, h0, Submodule.mem_bot, Submodule.mem_bot]
    constructor
    · intro e; have := congrArg (fun w => X.val *ᵥ w) e
      simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
    · intro e; rw [e, Matrix.mulVec_zero]
  · right; ext v; rw [key, h1]; simp

theorem iso_prod {H A B : Subgroup G} {r r' : Rep n (Ql l)} (hA : A ≤ H) (hB : B ≤ H) (hr : IsHom H r)
    (hr' : IsHom H r') {X : GL (Fin n) (Ql l)} (hXA : ∀ a ∈ A, r' a = X * r a * X⁻¹)
    (hXB : ∀ b ∈ B, r' b = X * r b * X⁻¹) (hcov : ∀ g ∈ H, g ∈ A ∨ ∃ b ∈ B, b⁻¹ * g ∈ A) : Iso H r r' := by
  refine ⟨X, fun g hg => ?_⟩
  rcases hcov g hg with h | ⟨b, hb, hbg⟩
  · exact hXA g h
  · have e : g = b * (b⁻¹ * g) := by group
    rw [e, hr' _ (hB hb) _ (hA hbg), hr _ (hB hb) _ (hA hbg), hXA _ hbg, hXB _ hb]
    group

theorem pick {H₁ H₂ H₃ : Subgroup G} {x : G} (hx1 : x ∈ H₁) (hx2 : x ∉ H₂)
    (d : ∃ h ∈ H₃, h⁻¹ * x ∈ H₁ ⊓ H₂) : ∃ h ∈ H₃, h ∈ H₁ ∧ h ∉ H₂ := by
  obtain ⟨h, h3, hm⟩ := d
  obtain ⟨m1, m2⟩ := Subgroup.mem_inf.1 hm
  refine ⟨h, h3, by simpa using mul_mem hx1 (inv_mem m1), fun m => hx2 (by simpa using mul_mem m m2)⟩

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem cheb : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂

structure GaloisAttachmentInputs : Prop where
  at' : K.At
  up : K.Up
  bc : K.BaseChangeSupercuspidalSplit
  gt : K.InertialTypeCompatibility
  tyI : K.TypeIrreducibleModEll
  fl : K.Fl
  lo : K.Lo
  gal : GaloisRepresentationAtSplitPlace
  sat : SatakeBaseChangeSplit
  quad : AutomorphicTensorProduct.Quad

structure C2 (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] (π : Cusp K (Fin n))
    (P₁ P₂ : Ideal Zb) (e : ℕ) (ϑ : G → ℂˣ) : Prop where
  rg : Rg π
  s1 : Spl K P₁
  c1 : IsSupercuspidalAt₂ π P₁
  n1 : (l : Zb) ∉ P₁
  far : Far P₁ P₂
  s2 : Spl K P₂
  n2 : (l : Zb) ∉ P₂
  ty : IsDepthZeroSupercuspidalType π P₂ e ϑ

theorem gen_eq_one {m : ℕ} {R : Rep m (Ol l)} {g : G} (h : gen R g = 1) : R g = 1 := by
  ext i j
  have := congrArg (fun x : GL (Fin m) (Ql l) => x.val i j) h
  simp only [gen, Matrix.GeneralLinearGroup.map_apply, Units.val_one] at this
  rw [Units.val_one]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.one_apply_eq] at this ⊢; exact_mod_cast (show ((R g).val i i : Ql l) = 1 from this)
  · simp only [Matrix.one_apply_ne hij] at this ⊢; exact_mod_cast (show ((R g).val i j : Ql l) = 0 from this)

theorem frobeniusPolynomial_of_iso₂ {K' : Fld} {P : Ideal Zb} {ι : Ql l ≃+* ℂ} {R R' : Rep n (Ol l)} {Hp : ℂ[X]}
    (hi : Iso (Gal K') (gen R) (gen R')) (hF : UnramifiedWithFrobeniusCharpoly ι K' P R Hp) : UnramifiedWithFrobeniusCharpoly ι K' P R' Hp := by
  obtain ⟨X, hX⟩ := hi
  refine ⟨fun g hg => gen_eq_one ?_, fun φ hφ => ?_⟩
  · rw [hX g hg.2, show gen R g = 1 by rw [gen, hF.1 g hg, map_one]]; group
  · rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    exact hF.2 φ hφ

theorem fieldTower_of_quadratic_step {K K₁ : Fld} (h : Step 2 K K₁) : FieldTower₃ K K₁ := Relation.ReflTransGen.single ⟨2, h⟩

theorem galOver_step {K K₁ : Fld} (h : Step 2 K K₁) : GalOver K K₁ := ⟨step_le h, (isIndexTwoNormalSubgroup_of_step h).nor⟩

theorem gal_sup (K₁ K₂ : Fld) : Gal (K₁ ⊔ K₂) = Gal K₁ ⊓ Gal K₂ := by ext g; exact mem_Gal_sup

theorem isMaximal_of_depthZeroSupercuspidalType {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ}
    (h : IsDepthZeroSupercuspidalType π P e ϑ) : P.IsMaximal := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hP, -⟩ := h.2.2.2
  exact hP

theorem field_data (T : GaloisAttachmentInputs) {ι : Ql l ≃+* ℂ} {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {P₁ P₂ : Ideal Zb}
    {e : ℕ} {ϑ : G → ℂˣ} (C : C2 l n ι K π P₁ P₂ e ϑ) (X : Fld) (fX : FiniteDimensional ℚ X) (gX : GalOver K X)
    (Q : Finset (Ideal Zb)) (hQ : ∀ P ∈ Q, P.IsMaximal) : ∃ (K₁ : Fld) (_ : NumberField K₁), Step 2 K K₁ ∧
      LinearlyDisjointFromGalois K K₁ X ∧ (∀ P ∈ Q, loc K P ≤ Gal K₁) ∧ loc K P₁ ≤ Gal K₁ ∧ loc K P₂ ≤ Gal K₁ ∧
      ∃ (π₁ : Cusp K₁ (Fin n)) (R₁ : Rep n (Ol l)), π₁.Unitary ∧ IsWeakBaseChangeOf π π₁ ∧ Rg π₁ ∧ IsAttachedIntegerExponent π₁ ι (hf n) R₁ ∧
        Cmp π₁ ι R₁ ∧ Irr (loc K P₂) (gen R₁) ∧ CompatibleAtSplitPlaces ι π K₁ R₁ := by
  have hP₁ : P₁.IsMaximal := C.c1.1
  have hP₂ : P₂.IsMaximal := isMaximal_of_depthZeroSupercuspidalType C.ty
  obtain ⟨K₁, st, dj, hell, hsp⟩ := quad_ex T.quad l C.rg.fd (insert P₁ (insert P₂ Q)) (fun P hP => by
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact hP₁
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact hP₂
    exact hQ P hP) X fX gX
  have : NumberField K₁ := nf st.2.1
  have s1 := hsp P₁ (by simp)
  have s2 := hsp P₂ (by simp)
  obtain ⟨π₁, R₁, hu, hbc, hrg, ha, -, hcmp, hirr⟩ := gal_at T.gal T.at' T.up T.bc T.gt T.tyI C.rg C.s1 C.c1
    C.n1 C.far hP₂ C.n2 C.ty (fieldTower_of_quadratic_step st) st.2.1 hell s1 s2
  exact ⟨K₁, inferInstance, st, dj, fun P hP => hsp P (by simp [hP]), s1, s2, π₁, R₁, hu, hbc, hrg, ha, hcmp,
    hirr, compatibleAtSplitPlaces_of_baseChange T.up T.sat C.rg (fieldTower_of_quadratic_step st) hu hbc ha⟩

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem gen_inv {H : Subgroup G} {r : Rep n (Ql l)} (hr : IsHom H r) {s : G} (hs : s ∈ H)
    (h1 : r 1 = 1) : r s⁻¹ = (r s)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hr _ (inv_mem hs) _ hs, inv_mul_cancel, h1]

theorem hom_one {H : Subgroup G} {r : Rep n (Ql l)} (hr : IsHom H r) : r 1 = 1 := by
  have := hr 1 (one_mem H) 1 (one_mem H); rw [one_mul] at this; exact (mul_eq_left.1 this.symm)

theorem conj_iso {A H' : Subgroup G} (hA : A ≤ H') {s : G} (hs : s ∈ H') (hn : ∀ g ∈ A, s * g * s⁻¹ ∈ A)
    {r r₂ : Rep n (Ql l)} (hr₂ : IsHom H' r₂) (h : Iso A r r₂) : Iso A r fun g => r (s * g * s⁻¹) := by
  obtain ⟨X, hX⟩ := h
  have h1 := hom_one hr₂
  refine ⟨X⁻¹ * r₂ s * X, fun g hg => ?_⟩
  have e : r (s * g * s⁻¹) = X⁻¹ * r₂ (s * g * s⁻¹) * X := by rw [hX _ (hn g hg)]; group
  show r (s * g * s⁻¹) = _
  rw [e, hr₂ _ (mul_mem hs (hA hg)) _ (inv_mem hs), hr₂ _ hs _ (hA hg), gen_inv hr₂ hs h1, hX g hg]
  group

theorem conjs_hom {H₁ : Subgroup G} {s : G} (hn : ∀ g ∈ H₁, s * g * s⁻¹ ∈ H₁) {r : Rep n (Ql l)}
    (hr : IsHom H₁ r) : IsHom H₁ fun g => r (s * g * s⁻¹) := fun a ha b hb => by
  simp only
  rw [← hr _ (hn a ha) _ (hn b hb)]; congr 1; group

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem ext_rho (T : GaloisAttachmentInputs) {ι : Ql l ≃+* ℂ} {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {P₁ P₂ : Ideal Zb}
    {e : ℕ} {ϑ : G → ℂˣ} (C : C2 l n ι K π P₁ P₂ e ϑ) :
    ∃ (K₁ K₂ : Fld) (_ : NumberField K₁) (_ : NumberField K₂) (ρ R₁ R₂ : Rep n (Ol l)),
      Step 2 K K₁ ∧ Step 2 K K₂ ∧ (∃ a ∈ Gal K₁, a ∉ Gal K₂) ∧ IsRep (Gal K) ρ ∧
      Iso (Gal K₁) (gen R₁) (gen ρ) ∧ Iso (Gal K₂) (gen R₂) (gen ρ) ∧ CompatibleAtSplitPlaces ι π K₁ R₁ ∧ CompatibleAtSplitPlaces ι π K₂ R₂ ∧
      Irr (loc K P₂) (gen R₁) ∧ Irr (loc K P₂) (gen R₂) ∧ loc K P₂ ≤ Gal K₁ ∧ loc K P₂ ≤ Gal K₂ := by
  have fK : FiniteDimensional ℚ K := C.rg.fd.1.fd
  obtain ⟨K₁, _, st1, -, -, -, s21, -, R₁, -, -, -, -, -, irr1, sp1⟩ :=
    field_data T C K fK ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ ∅ (by simp)
  obtain ⟨K₂, _, st2, dj2, -, -, s22, -, R₂, -, -, -, -, -, irr2, sp2⟩ :=
    field_data T C K₁ inferInstance (galOver_step st1) ∅ (by simp)
  have i1 := isIndexTwoNormalSubgroup_of_step st1
  have i2 := isIndexTwoNormalSubgroup_of_step st2
  have g12 : GalOver K (K₁ ⊔ K₂) := ⟨(step_le st1).trans le_sup_left, fun g hg h hh => by
    rw [gal_sup] at hh ⊢; exact Subgroup.mem_inf.2 ⟨i1.nor g hg h hh.1, i2.nor g hg h hh.2⟩⟩
  obtain ⟨K₃, _, st3, dj3, -, -, s23, -, R₃, -, -, -, -, -, irr3, sp3⟩ :=
    field_data T C (K₁ ⊔ K₂) inferInstance g12 ∅ (by simp)
  have i3 := isIndexTwoNormalSubgroup_of_step st3
  simp only [LinearlyDisjointFromGalois, gal_sup] at dj3
  obtain ⟨s₁, hs₁, hs₁n⟩ := i1.ex
  obtain ⟨s₂, hs₂, hs₂n⟩ := i2.ex
  obtain ⟨b₀, hb₀2, hb₀1⟩ : ∃ b ∈ Gal K₂, b ∉ Gal K₁ := by
    obtain ⟨h, hh, hm⟩ := dj2 s₁ hs₁
    exact ⟨h, hh, fun m => hs₁n (by simpa using mul_mem m hm)⟩
  obtain ⟨a₀, ha₀1, ha₀2⟩ : ∃ a ∈ Gal K₁, a ∉ Gal K₂ := by
    obtain ⟨h, hh, hm⟩ := dj2 s₂ hs₂
    exact ⟨h⁻¹ * s₂, hm, fun m => hs₂n (by simpa using mul_mem hh m)⟩
  obtain ⟨a, ha3, ha1, ha2⟩ := pick (H₃ := Gal K₃) ha₀1 ha₀2 (dj3 a₀ (i1.le ha₀1))
  obtain ⟨s, hs3, hs2, hs1⟩ := pick (H₃ := Gal K₃) hb₀2 hb₀1 (by
    obtain ⟨h, hh, hm⟩ := dj3 b₀ (i2.le hb₀2)
    exact ⟨h, hh, Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hm).2, (Subgroup.mem_inf.1 hm).1⟩⟩)
  have l12 : loc K P₂ ≤ Gal (K₁ ⊔ K₂) := by rw [gal_sup]; exact le_inf s21 s22
  have l13 : loc K P₂ ≤ Gal (K₁ ⊔ K₃) := by rw [gal_sup]; exact le_inf s21 s23
  have I12 := iso_on_compositum_of_compatibleAtSplitPlaces cheb (step_le st1) (step_le st2) sp1 sp2 (irr_mono l12 irr1) (irr_mono l12 irr2)
  have I13 := iso_on_compositum_of_compatibleAtSplitPlaces cheb (step_le st1) (step_le st3) sp1 sp3 (irr_mono l13 irr1) (irr_mono l13 irr3)
  have hsK : s ∈ Gal K := i2.le hs2
  have nA : ∀ g ∈ Gal (K₁ ⊔ K₂), s * g * s⁻¹ ∈ Gal (K₁ ⊔ K₂) := fun g hg => by
    rw [gal_sup] at hg ⊢; exact Subgroup.mem_inf.2 ⟨i1.nor s hsK g hg.1, i2.nor s hsK g hg.2⟩
  have nB : ∀ g ∈ Gal (K₁ ⊔ K₃), s * g * s⁻¹ ∈ Gal (K₁ ⊔ K₃) := fun g hg => by
    rw [gal_sup] at hg ⊢; exact Subgroup.mem_inf.2 ⟨i1.nor s hsK g hg.1, i3.nor s hsK g hg.2⟩
  have IA := conj_iso (A := Gal (K₁ ⊔ K₂)) (H' := Gal K₂) Gal_sup_le_right hs2 nA (hom_gen sp2.1.1) I12
  have IB := conj_iso (A := Gal (K₁ ⊔ K₃)) (H' := Gal K₃) Gal_sup_le_right hs3 nB (hom_gen sp3.1.1) I13
  obtain ⟨X, hXA, hXB⟩ := glue (C := Gal (K₁ ⊔ K₂) ⊓ Gal (K₁ ⊔ K₃)) le_rfl
    (irr_mono (le_inf l12 l13) irr1) IA IB
  have n1 : ∀ g ∈ Gal K₁, s * g * s⁻¹ ∈ Gal K₁ := fun g hg => i1.nor s hsK g hg
  have hr1 : IsHom (Gal K₁) (gen R₁) := hom_gen sp1.1.1
  obtain ⟨Xi, hXi⟩ := iso_prod (A := Gal (K₁ ⊔ K₂)) (B := Gal (K₁ ⊔ K₃)) Gal_sup_le_left Gal_sup_le_left hr1
    (conjs_hom n1 hr1) hXA hXB fun g hg => by
      by_cases h2 : g ∈ Gal K₂
      · left; rw [gal_sup]; exact Subgroup.mem_inf.2 ⟨hg, h2⟩
      · right; refine ⟨a, by rw [gal_sup]; exact Subgroup.mem_inf.2 ⟨ha1, ha3⟩, ?_⟩
        rw [gal_sup]; exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem ha1) hg, i2.two a (i1.le ha1) g (i1.le hg) ha2 h2⟩
  have hle1 : Gal K₁ ≤ Gal K := i1.le
  have hcos : ∀ g ∈ Gal K, g ∉ Gal K₁ → s⁻¹ * g ∈ Gal K₁ := fun g hg hn => i1.two s hsK g hg hs1 hn
  have hnorm' : ∀ g ∈ Gal K₁, s⁻¹ * g * s ∈ Gal K₁ := fun g hg => by
    simpa using i1.nor s⁻¹ (inv_mem hsK) g hg
  have hs2' := i1.sq s hsK
  obtain ⟨Y, hY⟩ := isIndexTwoExtension_ex hle1 hsK hs1 hcos n1 hnorm' hs2' hr1 (irr_mono s21 irr1) (fun g hg => hXi g hg)
  have hcos2 : ∀ g ∈ Gal K₂, g ∉ Gal (K₁ ⊔ K₂) → b₀⁻¹ * g ∈ Gal (K₁ ⊔ K₂) := fun g hg hn => by
    rw [gal_sup] at hn ⊢
    have g1 : g ∉ Gal K₁ := fun m => hn (Subgroup.mem_inf.2 ⟨m, hg⟩)
    exact Subgroup.mem_inf.2 ⟨i1.two b₀ (i2.le hb₀2) g (i2.le hg) hb₀1 g1, mul_mem (inv_mem hb₀2) hg⟩
  have hnorm2 : ∀ g ∈ Gal (K₁ ⊔ K₂), b₀ * g * b₀⁻¹ ∈ Gal (K₁ ⊔ K₂) := fun g hg => by
    rw [gal_sup] at hg ⊢
    exact Subgroup.mem_inf.2 ⟨i1.nor _ (i2.le hb₀2) g hg.1, i2.nor _ (i2.le hb₀2) g hg.2⟩
  have hb2 : b₀ * b₀ ∈ Gal (K₁ ⊔ K₂) := by
    rw [gal_sup]; exact Subgroup.mem_inf.2 ⟨i1.sq _ (i2.le hb₀2), mul_mem hb₀2 hb₀2⟩
  have homK : ∀ Y', IsIndexTwoExtension (Gal K₁) s Y' (gen R₁) → IsHom (Gal K) (indexTwoExtensionRep (Gal K₁) s Y' (gen R₁)) :=
    fun Y' h => indexTwoExtensionRep_isHom hle1 hsK hs1 hcos n1 hnorm' hs2' hr1 h
  have eq1 : ∀ Y', ∀ g ∈ Gal K₁, gen R₁ g = indexTwoExtensionRep (Gal K₁) s Y' (gen R₁) g := fun Y' g hg => (if_pos hg).symm
  have I1e : Iso (Gal (K₁ ⊔ K₂)) (gen R₁) (indexTwoExtensionRep (Gal K₁) s Y (gen R₁)) :=
    iso_symm (iso_congr (iso_refl _ _) fun g hg => eq1 Y g (Gal_sup_le_left hg))
  have sg := sgn (H₂ := Gal K₂) (H₁₂ := Gal (K₁ ⊔ K₂)) Gal_sup_le_right hb₀2 hcos2 hnorm2 hb2
    (fun x hx y hy => homK Y hY x (i2.le hx) y (i2.le hy)) (hom_gen sp2.1.1)
    (irr_iso I1e (irr_mono l12 irr1)) (iso_trans (iso_symm I1e) I12)
  obtain ⟨Y', hY', I2⟩ : ∃ Y', IsIndexTwoExtension (Gal K₁) s Y' (gen R₁) ∧
      Iso (Gal K₂) (indexTwoExtensionRep (Gal K₁) s Y' (gen R₁)) (gen R₂) := by
    rcases sg with h | h
    · exact ⟨Y, hY, h⟩
    · refine ⟨-Y, isIndexTwoExtension_neg hY, iso_congr h fun g hg => ?_⟩
      simp only [sgnTw, indexTwoExtensionRep]
      by_cases g1 : g ∈ Gal K₁
      · have : g ∈ Gal (K₁ ⊔ K₂) := by rw [gal_sup]; exact Subgroup.mem_inf.2 ⟨g1, hg⟩
        rw [if_pos this, if_pos g1, if_pos g1]
      · have : g ∉ Gal (K₁ ⊔ K₂) := fun m => g1 (Gal_sup_le_left m)
        rw [if_neg this, if_neg g1, if_neg g1, neg_mul]
  have hq : AutomorphicRepresentationsGL.IsRepQ (Gal K) (indexTwoExtensionRep (Gal K₁) s Y' (gen R₁)) :=
    ⟨homK Y' hY', indexTwoExtensionRep_continuousOn hle1 hsK hs1 hcos n1 hnorm' hs2' hr1 (isOpen_Gal K₁) sp1.1.2 Y'⟩
  obtain ⟨ρ, hρ, Iρ⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat n l K fK).1 _ hq
  exact ⟨K₁, K₂, inferInstance, inferInstance, ρ, R₁, R₂, st1, st2, ⟨a₀, ha₀1, ha₀2⟩, hρ,
    iso_trans (iso_symm (iso_congr (iso_refl _ _) fun g hg => eq1 Y' g hg)) (iso_mono i1.le Iρ),
    iso_trans (iso_symm I2) (iso_mono i2.le Iρ), sp1, sp2, irr1, irr2, s21, s22⟩

end hu
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace hu
variable {l n : ℕ} [Fact l.Prime]

theorem clause2 (T : GaloisAttachmentInputs) {ι : Ql l ≃+* ℂ} {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {P₁ P₂ : Ideal Zb}
    {e : ℕ} {ϑ : G → ℂˣ} (C : C2 l n ι K π P₁ P₂ e ϑ) :
    ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ Irr (loc K P₂) (gen R) := by
  obtain ⟨K₁, K₂, _, _, ρ, R₁, R₂, st1, st2, ⟨a₀, ha₀1, ha₀2⟩, hρ, I1, I2, sp1, sp2, irr1, irr2, s21, s22⟩ :=
    ext_rho T C
  have i1 := isIndexTwoNormalSubgroup_of_step st1
  have i2 := isIndexTwoNormalSubgroup_of_step st2
  have fK : FiniteDimensional ℚ K := C.rg.fd.1.fd
  have hpos : 0 < n := by have := C.rg.one; omega
  have L := T.lo n K π P₁ hpos C.rg.fd C.rg.conjSelfDual₂.1
  obtain ⟨B, hB⟩ := L.2.2.1
  have sc2 : IsSupercuspidalAt₂ π P₂ := (T.lo n K π P₂ hpos C.rg.fd C.rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ C.ty
  have g12 : GalOver K (K₁ ⊔ K₂) := ⟨(step_le st1).trans le_sup_left, fun g hg h hh => by
    rw [gal_sup] at hh ⊢; exact Subgroup.mem_inf.2 ⟨i1.nor g hg h hh.1, i2.nor g hg h hh.2⟩⟩
  refine ⟨ρ, ⟨hρ, insert l B, fun P hP hoff => ?_⟩, irr_iso (iso_mono s21 I1) irr1⟩
  have hl : (l : Zb) ∉ P := hoff l (Finset.mem_insert_self _ _) Fact.out
  have hsph : Sph π P := hB P hP fun p hp => hoff p (Finset.mem_insert_of_mem hp)
  refine ⟨hsph, ?_⟩
  obtain ⟨K₄, _, st4, dj4, hsP, s14, s24, π₄, R₄, hu4, hbc4, hrg4, ha4, hcmp4, irr4, sp4⟩ :=
    field_data T C (K₁ ⊔ K₂) inferInstance g12 {P} (by simp [hP])
  have sP := hsP P (by simp)
  have i4 := isIndexTwoNormalSubgroup_of_step st4
  simp only [LinearlyDisjointFromGalois, gal_sup] at dj4
  obtain ⟨a, ha4', ha1, ha2⟩ := pick (H₃ := Gal K₄) ha₀1 ha₀2 (dj4 a₀ (i1.le ha₀1))
  have hT4 := fieldTower_of_quadratic_step st4
  have U := T.up n K K₄ π π₄ C.rg.fd hT4 C.rg.conjSelfDual₂.1 hu4 hbc4
  have l41 : loc K P₂ ≤ Gal (K₄ ⊔ K₁) := by rw [gal_sup]; exact le_inf s24 s21
  have l42 : loc K P₂ ≤ Gal (K₄ ⊔ K₂) := by rw [gal_sup]; exact le_inf s24 s22
  have IA : Iso (Gal (K₄ ⊔ K₁)) (gen R₄) (gen ρ) := iso_trans
    (iso_on_compositum_of_compatibleAtSplitPlaces cheb (step_le st4) (step_le st1) sp4 sp1 (irr_mono l41 irr4) (irr_mono l41 irr1))
    (iso_mono Gal_sup_le_right I1)
  have IB : Iso (Gal (K₄ ⊔ K₂)) (gen R₄) (gen ρ) := iso_trans
    (iso_on_compositum_of_compatibleAtSplitPlaces cheb (step_le st4) (step_le st2) sp4 sp2 (irr_mono l42 irr4) (irr_mono l42 irr2))
    (iso_mono Gal_sup_le_right I2)
  obtain ⟨X, hXA, hXB⟩ := glue (C := Gal (K₄ ⊔ K₁) ⊓ Gal (K₄ ⊔ K₂)) le_rfl (irr_mono (le_inf l41 l42) irr4) IA IB
  have I4 : Iso (Gal K₄) (gen R₄) (gen ρ) := iso_prod (A := Gal (K₄ ⊔ K₂)) (B := Gal (K₄ ⊔ K₁))
    Gal_sup_le_left Gal_sup_le_left (hom_gen sp4.1.1)
    (fun x hx y hy => hom_gen hρ.1 x (i4.le hx) y (i4.le hy)) hXB hXA fun g hg => by
      by_cases h2 : g ∈ Gal K₂
      · left; rw [gal_sup]; exact Subgroup.mem_inf.2 ⟨hg, h2⟩
      · right; refine ⟨a, by rw [gal_sup]; exact Subgroup.mem_inf.2 ⟨ha4', ha1⟩, ?_⟩
        rw [gal_sup]
        exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem ha4') hg, i2.two a (i1.le ha1) g (i4.le hg) ha2 h2⟩
  have fK₄ : FiniteDimensional ℚ K₄ := inferInstance
  have jumpPattern_of_ne : HasOtherSupercuspidalPlace l π₄ P := by
    rcases far_or hP C.far with f | f
    · exact ⟨P₁, (U.2.2.2.2.2.2 P₁).1 C.s1, ((U.2.2.2.2.2.2 P₁).2.2.2.2.2.2.2.2 s14).2.1 C.c1, C.n1, f⟩
    · exact ⟨P₂, (U.2.2.2.2.2.2 P₂).1 C.s2, ((U.2.2.2.2.2.2 P₂).2.2.2.2.2.2.2.2 s24).2.1 sc2, C.n2, f⟩
  have f4 := ((hcmp4.2 P hP jumpPattern_of_ne).1 hl).1 ((U.2.2.2.2.2.2 P).2.1 hsph)
  rw [T.sat n K K₄ π π₄ P hP (hf n) C.rg.fd hT4 C.rg.conjSelfDual₂.1 hu4 hbc4 sP hsph] at f4
  exact frobeniusPolynomial_descend_of_local_le (step_le st4) hP sP (frobeniusPolynomial_of_iso₂ I4 f4)

end hu

theorem K.gal2 (hAt : K.At) (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hGt : K.InertialTypeCompatibility) (hTy : K.TypeIrreducibleModEll) (hFl : K.Fl)
    (hLo : K.Lo) (hGAL : GaloisRepresentationAtSplitPlace) (hSat : hu.SatakeBaseChangeSplit) (hQd : AutomorphicTensorProduct.Quad) : K.GaloisCompatibilityAwayFromEll := by
  intro l n _ K _ ι π P₁ hr hs1 hc1 hn1
  refine ⟨fun R ha hss => hu.compatible_of_isAttached_of_semisimple hAt hUp hBc hSat hFl hu.cheb hr hs1 hc1 hn1 R ha hss,
    fun P₂ e ϑ hfar hs2 hn2 hty => ?_⟩
  exact hu.clause2 ⟨hAt, hUp, hBc, hGt, hTy, hFl, hLo, hGAL, hSat, hQd⟩ ⟨hr, hs1, hc1, hn1, hfar, hs2, hn2, hty⟩

end PolarisedDeformation
end
end
