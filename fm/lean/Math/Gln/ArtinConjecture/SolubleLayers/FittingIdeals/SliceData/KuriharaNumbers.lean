import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Congruences
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenMatrix
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinSoluble.R.Slice
open Iwasawa IsLocalRing System
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {t b : Bool} {S : Set (Place p)}
  {A B C ι G : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [CommRing B]
  [CommRing C] [Algebra A B] [Fintype ι] [DecidableEq ι] [CommGroup G] [TopologicalSpace G]
  {f : Iwasawa X.Λ (Cl D.K.toSubgroup S) →+* C} {W : MatRep D.GK (ZMod p) B}

instance KuriharaSlice.isAdicComplete_Λbar {d : ℕ} (Y : SliceRing p d) : IsAdicComplete (maximalIdeal Y.Λbar) Y.Λbar :=
  (CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk Y.𝔓) Ideal.Quotient.mk_surjective).isAdicComplete

variable (X b) in
theorem KuriharaSlice.isRep_branch (hS : pPlaces p ⊆ S) : (X.V.twist (D.branch _ b)).IsRep X.Λbar S := by
  have : IsLocalHom (aug X.Λbar D.Γ).toRingHom := ⟨(isLocalHom_aug (A := X.Λbar) (G := D.Γ)).1⟩
  have h : X.V.IsRep X.Λbar S := by
    convert (Setting.VΓ_isRep (X := X.toSliceRing) hS).localHom (aug X.Λbar D.Γ).toRingHom using 1
    refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
    by_cases h : i = D.act g j <;> simp [Setting.Vtw, Setting.V_apply, Setting.θtw, h]
  refine h.twist (isCont_char_iff.2 fun n => ?_) fun g ⟨w, _, hg⟩ => D.branch_Kω b (D.inertia_mem_Kω hg)
  filter_upwards [(D.Kω.isOpen.preimage continuous_subtype_val).mem_nhds (x := (1 : D.GK)) (one_mem D.Kω)] with g hg
  simp [D.branch_Kω b hg]

variable (X b) in
theorem KuriharaSlice.univ_map_push (γ : Cl D.K.toSubgroup S →ₜ* G) (γ' : D.GK →ₜ* G) (h : ∀ g, γ (toCl _ S g) = γ' g) :
    (D.univ X.V b S).map (push X.Λbar γ).toRingHom = (X.V.twist (D.branch _ b)).twistBy γ' := by
  refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
  rw [MatRep.map_apply, Matrix.map_apply, MatRep.twistBy_apply, MatRep.twistBy_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, push_of, h, AlgHom.commutes]

theorem KuriharaSlice.isLocalHom_push (hS : IsLevel D.K S) (γ : Cl D.K.toSubgroup S →ₜ* G) :
    IsLocalHom (push X.Λbar γ).toRingHom :=
  have := zpFinite hS
  ⟨(Iwasawa.isLocalHom_push (A := X.Λbar) γ).1⟩

namespace Laws
variable (hX : X.Laws) (hS : D.IsModulus S) (π : C →+* B) (j : Iwasawa X.Λbar (Cl D.K.toSubgroup S) →+* A) [IsLocalHom j]
  (hf : ∀ r, π (f r) = algebraMap A B (j (mapCoeff _ (Ideal.Quotient.mk X.𝔓) r)))
  (hW : ((D.univ X.V b S).map j).base B = W)
include hX hS hf hW

theorem lined_of_through {Q : ι → D.Probe} (th : (X.sys t b).Through S (fun i => (Q i).toMarked) f)
    (h1 : ∀ i, f (of X.Λ (cl D.K S (Q i).φ)) = 1) :
    W.Lined A (D.side t) S (S \ (D.side t).P) (fun i => (Q i).toMarked) fun _ => Pi.single 0 1 := by
  have := zpFinite hS.toIsLevel
  refine ⟨D.p_ne_two, Selmer.balanced_xi (by simpa using D.K_le_E) hS.toIsLevel,
    hW ▸ ((isRep_univRep (KuriharaSlice.isRep_branch X b hS.pPlaces_subset) hS.toIsLevel).localHom j).base B,
    ⟨th.deep, th.notMem, th.inj⟩, fun i => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : X.Λbar →+* B, ∀ a, algebraMap A B (j (algebraMap X.Λbar _ a)) = k a :=
    ⟨(algebraMap A B).comp (j.comp (algebraMap X.Λbar _)), fun _ => rfl⟩
  have e1 : algebraMap A B (j (of X.Λbar (toCl _ S (Q i).φK))) = 1 := by
    rw [← cl_coe, ← mapCoeff_of (Ideal.Quotient.mk X.𝔓), ← hf, Setting.Probe.coe_φK, h1, map_one]
  have e : W (Q i).φK = .diagonal fun a => k (X.θ (D.ξ a (Q i).φ)) := by
    ext x y
    rw [← hW, MatRep.map_apply, MatRep.map_apply, Matrix.map_apply, Matrix.map_apply, MatRep.twistBy_apply, map_mul, map_mul,
      e1, hk, one_mul, MatRep.twist_apply, D.branch_Kω b (g := (Q i).φK) (D.K1_le_Kω (Q i).φ_mem_K1), V_eq,
      D.V_K1 _ (g := (Q i).φK) (Q i).φ_mem_K1]
    by_cases h : x = y <;> simp [h]
  obtain ⟨H', h2, h3⟩ := hX.auxiliaryPrime_eulerPolynomial_factorisation (Q i)
  have u := (th.simple i).map π
  rw [(of_factor ((X.sys_H_eq_at_probe t b (Q i)).trans h2) (by simp [h1])).2, Polynomial.aeval_def, Polynomial.hom_eval₂, h1,
    Polynomial.eval₂_at_one, RingHom.comp_apply, hf, mapCoeff_algebraMap, hk, h3, map_prod, IsUnit.prod_iff] at u
  rw [← (Q i).coe_φK, Lines.inK_coe, e, ← Matrix.diagonal_one]
  exact .of_diagonal 0 (by simp) (by simp) fun a ha => by simpa using (u a (by simpa)).neg

variable [IsLocalRing B] {Q : ι → Marked p} {ℓ : ι → ZMod p → B} (th : (X.sys t b).Through S Q f)
  (hl : W.Lined A (D.side t) S (S \ (D.side t).P) Q ℓ)
include th hl

theorem kurihara_truth : ∃ u : Bˣ, ∀ J,
    π ((X.sys t b).kurihara S Q f J) = u * W.galVec A S (S \ (D.side t).P) Q ℓ (Charts.sel J) := by
  have e : π.comp f = ((algebraMap A B).comp j).comp (mapCoeff _ (Ideal.Quotient.mk X.𝔓)) := RingHom.ext hf
  have t1 := th.map π
  rw [e] at t1
  simp only [← th.kurihara_map, e, ← t1.kurihara_mapCoeff]
  exact t1.mapCoeff.kurihara_eq_galVec (KuriharaSlice.isRep_branch X b hS.pPlaces_subset) hW j (fun _ => rfl) hl
    (fun w hw _ φ hφ => hX.sys_H_axis t b (fun h => hw (Set.union_subset hS.pPlaces_subset hS.R_subset h)) hφ)
    fun T hT k => hX.truth t b T ⟨hT, hS.R_subset.trans k⟩

theorem kurihara_green (hu : IsUnit (π (f (X.Θ t b S)))) : IsUnit (W.SelmerDeterminant A (D.side t) S) ∧ ∀ J,
    π ((X.sys t b).kurihara S Q f J) = π (f (X.Θ t b S)) * Charts.pminor (W.green A S (S \ (D.side t).P) Q ℓ) J := by
  obtain ⟨u, h⟩ := hX.kurihara_truth hS π j hf hW th hl
  have h0 := h ∅
  rw [th.kurihara_empty, sys_meas, show Charts.sel (∅ : Finset ι) = Sum.inl by ext; simp [Charts.sel]] at h0
  have : IsUnit (W.SelmerDeterminant A (D.side t) S) := by
    rw [← Ideal.span_singleton_eq_top, hl.rep.span_selDet hl.bal, hl.selIdeal_eq, Ideal.span_singleton_eq_top]
    exact isUnit_of_mul_isUnit_right (h0 ▸ hu)
  exact ⟨this, fun J => by rw [h, hl.galVec_eq_mul_principalMinor this, h0, mul_assoc]⟩

end Laws
end ArtinSoluble.R.Slice
