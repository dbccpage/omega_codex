import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.HodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TameCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1
section
variable {m n : ℕ} {A : Type} [CommRing A]

lemma tensorRep_val_finProdFinEquiv (r : Rep m A) (w : Rep n A) (g : G) (i i' : Fin m) (j j' : Fin n) :
    (tn r w g).val (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = (r g).val i i' * (w g).val j j' := by
  rw [mt1.tensor_val_eq_reindex_kronecker]
  simp [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

lemma tensor_mulVec_eq_sum_right (r : Rep m A) (w : Rep n A) (g : G) (v : Fin (m * n) → A) (i : Fin m) (j : Fin n) :
    ((tn r w g).val *ᵥ v) (finProdFinEquiv (i, j)) =
      ∑ j', (w g).val j j' * ((r g).val *ᵥ fun i' => v (finProdFinEquiv (i', j'))) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [tensorRep_val_finProdFinEquiv]
  ring

lemma tensor_mulVec_eq_sum_left (r : Rep m A) (w : Rep n A) (g : G) (v : Fin (m * n) → A) (i : Fin m) (j : Fin n) :
    ((tn r w g).val *ᵥ v) (finProdFinEquiv (i, j)) =
      ∑ i', (r g).val i i' * ((w g).val *ᵥ fun j' => v (finProdFinEquiv (i', j'))) j := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [tensorRep_val_finProdFinEquiv]
  ring
end

section
variable {m n : ℕ} {A : Type} [Field A] {H : Subgroup G} {r : Rep m A} {w : Rep n A}

theorem irr_left (h : Irr H (tn r w)) (n0 : 0 < n) : Irr H r := fun V hV => by
  let V' : Submodule A (Fin (m * n) → A) :=
    { carrier := {v | ∀ j, (fun i => v (finProdFinEquiv (i, j))) ∈ V}
      add_mem' := fun a b j => V.add_mem (a j) (b j)
      zero_mem' := fun _ => V.zero_mem
      smul_mem' := fun c _ a j => V.smul_mem c (a j) }
  have st : ∀ g ∈ H, ∀ v ∈ V', (tn r w g).val *ᵥ v ∈ V' := fun g hg v hv j => by
    have : (fun i => ((tn r w g).val *ᵥ v) (finProdFinEquiv (i, j))) =
        ∑ j', (w g).val j j' • ((r g).val *ᵥ fun i' => v (finProdFinEquiv (i', j'))) := by
      ext i
      rw [tensor_mulVec_eq_sum_right]
      simp [Finset.sum_apply]
    show (fun i => ((tn r w g).val *ᵥ v) (finProdFinEquiv (i, j))) ∈ V
    rw [this]
    exact V.sum_mem fun j' _ => V.smul_mem _ (hV g hg _ (hv j'))
  let em (u : Fin m → A) : Fin (m * n) → A := fun x =>
    if (finProdFinEquiv.symm x).2 = ⟨0, n0⟩ then u (finProdFinEquiv.symm x).1 else 0
  have ea : ∀ u i j, em u (finProdFinEquiv (i, j)) = if j = ⟨0, n0⟩ then u i else 0 := fun u i j => by
    simp only [em, Equiv.symm_apply_apply]
  have emV : ∀ u ∈ V, em u ∈ V' := fun u hu j => by
    show (fun i => em u (finProdFinEquiv (i, j))) ∈ V
    simp only [ea]
    by_cases c : j = ⟨0, n0⟩
    · simpa only [c, if_true] using hu
    · simp only [c, if_false]; exact V.zero_mem
  rcases h V' st with z | z
  · left
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    have := emV u hu
    rw [z, Submodule.mem_bot] at this
    ext i
    have e := congrFun this (finProdFinEquiv (i, ⟨0, n0⟩))
    rw [ea, if_pos rfl] at e
    exact e
  · right
    refine (Submodule.eq_top_iff').2 fun u => ?_
    have : em u ∈ V' := z ▸ Submodule.mem_top
    have e := this ⟨0, n0⟩
    simp only [ea, if_true] at e
    exact e

theorem irr_right (h : Irr H (tn r w)) (m0 : 0 < m) : Irr H w := fun V hV => by
  let V' : Submodule A (Fin (m * n) → A) :=
    { carrier := {v | ∀ i, (fun j => v (finProdFinEquiv (i, j))) ∈ V}
      add_mem' := fun a b j => V.add_mem (a j) (b j)
      zero_mem' := fun _ => V.zero_mem
      smul_mem' := fun c _ a j => V.smul_mem c (a j) }
  have st : ∀ g ∈ H, ∀ v ∈ V', (tn r w g).val *ᵥ v ∈ V' := fun g hg v hv i => by
    have : (fun j => ((tn r w g).val *ᵥ v) (finProdFinEquiv (i, j))) =
        ∑ i', (r g).val i i' • ((w g).val *ᵥ fun j' => v (finProdFinEquiv (i', j'))) := by
      ext j
      rw [tensor_mulVec_eq_sum_left]
      simp [Finset.sum_apply]
    show (fun j => ((tn r w g).val *ᵥ v) (finProdFinEquiv (i, j))) ∈ V
    rw [this]
    exact V.sum_mem fun j' _ => V.smul_mem _ (hV g hg _ (hv j'))
  let em (u : Fin n → A) : Fin (m * n) → A := fun x =>
    if (finProdFinEquiv.symm x).1 = ⟨0, m0⟩ then u (finProdFinEquiv.symm x).2 else 0
  have ea : ∀ u i j, em u (finProdFinEquiv (i, j)) = if i = ⟨0, m0⟩ then u j else 0 := fun u i j => by
    simp only [em, Equiv.symm_apply_apply]
  have emV : ∀ u ∈ V, em u ∈ V' := fun u hu j => by
    show (fun i => em u (finProdFinEquiv (j, i))) ∈ V
    simp only [ea]
    by_cases c : j = ⟨0, m0⟩
    · simpa only [c, if_true] using hu
    · simp only [c, if_false]; exact V.zero_mem
  rcases h V' st with z | z
  · left
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    have := emV u hu
    rw [z, Submodule.mem_bot] at this
    ext i
    have e := congrFun this (finProdFinEquiv (⟨0, m0⟩, i))
    rw [ea, if_pos rfl] at e
    exact e
  · right
    refine (Submodule.eq_top_iff').2 fun u => ?_
    have : em u ∈ V' := z ▸ Submodule.mem_top
    have e := this ⟨0, m0⟩
    simp only [ea, if_true] at e
    exact e
end

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq)

theorem enlargeN (hFl : K.Fl) {K X : Fld} (hK : Fd K) (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X)
    {S : Set (Ideal Zb)} {B : Finset ℕ} (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P)
    (Nf : Ideal Zb → Fld) (hN : ∀ P ∈ S, FiniteDimensional ℚ (Nf P) ∧ GalOver ⊥ (Nf P))
    (hNi : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S ∧ Nf (g • P) = Nf P) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois (kp K) (kp K₁) X ∧ LinearlyDisjointFromGalois K K₁ X ∧
      ∀ P ∈ S, Spl K₁ P ∧ loc K₁ P = loc K P ⊓ Gal (Nf P) := by
  obtain ⟨T, r, t, c⟩ := reps_of hFl hK.1.tr.1 hS
  obtain ⟨K₁, h1, h2, h3, h4, h5⟩ := hFl.1 K X T Nf hK fX gX r
    (fun P hP => ⟨(hN P (t P hP)).1, fun g _ h hh => (hN P (t P hP)).2.2 g (Gal_bot _) h hh.2⟩)
  refine ⟨K₁, h1, h2, h3, h4, fun P hP => ?_⟩
  obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out (c P hP)
  obtain ⟨a, b⟩ := h5 Q hQ g hg
  refine ⟨a, Subgroup.ext fun x => ?_⟩
  have := b (g⁻¹ * x * g)
  simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
  rw [this, Subgroup.mem_inf, Subgroup.mem_inf, loc_smul hK.1 hg, (hNi Q (t Q hQ) g hg).2]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · simpa [mul_assoc] using (hN Q (t Q hQ)).2.2 g (Gal_bot _) _ h
  · simpa [mul_assoc] using (hN Q (t Q hQ)).2.2 g⁻¹ (Gal_bot _) _ h

variable {l : ℕ} [Fact l.Prime]

theorem baseChange_trans₂ (hAt : K.At) {n : ℕ} {K K₁ L : Fld} [NumberField K] [NumberField K₁] [NumberField L]
    {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} {π : Cusp K (Fin n)} {π₁ : Cusp K₁ (Fin n)} {π₂ : Cusp L (Fin n)}
    (n0 : 0 < n) (u : π.Unitary) (u₁ : π₁.Unitary) (att : IsAttachedIntegerExponent π ι e R) (h1 : K ≤ K₁) (h2 : K₁ ≤ L)
    (b1 : IsWeakBaseChangeOf π π₁) (b2 : IsWeakBaseChangeOf π₁ π₂) : IsWeakBaseChangeOf π π₂ := by
  have a1 := ((hAt l n K ι π e R n0 u att).1 K₁ π₁ h1).1 b1
  have a2 := ((hAt l n K₁ ι π₁ e R n0 u₁ a1).1 L π₂ h2).1 b2
  exact ((hAt l n K ι π e R n0 u att).1 L π₂ (h1.trans h2)).2 a2

theorem att_baseChange (hAt : K.At) {n : ℕ} {K K₁ : Fld} [NumberField K] [NumberField K₁]
    {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} {π : Cusp K (Fin n)} {π₁ : Cusp K₁ (Fin n)}
    (n0 : 0 < n) (u : π.Unitary) (att : IsAttachedIntegerExponent π ι e R) (h1 : K ≤ K₁) (b1 : IsWeakBaseChangeOf π π₁) : IsAttachedIntegerExponent π₁ ι e R :=
  ((hAt l n K ι π e R n0 u att).1 K₁ π₁ h1).1 b1

theorem ty1_up (hUp : K.Up) {n : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {l₀ : ℕ}
    {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} {P : Ideal Zb} (fd : Fd K) (twr : FieldTower₃ K K') (u : π.Unitary)
    (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') (hP : P.IsMaximal) (lo : loc K P ≤ Gal K') (t : HasLargePrimeOrderType π l₀ P) :
    HasLargePrimeOrderType π' l₀ P := by
  obtain ⟨e, ϑ, pe, je, ne, it⟩ := t
  have kL := le_of_fieldTower₃ twr
  have hq : GaloisComparison.qq K' P = GaloisComparison.qq K P := residueCard_eq_of_split₂ kL hP lo
  have ie := inertia_inf_gal_eq_of_decomposition_le kL lo
  have tm : Tm K' P e ϑ := by
    have := it.1
    unfold Tm at this ⊢
    rw [ie]
    exact this
  have hty := ((hUp n K K' π π' fd twr u u' bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e ϑ it
  exact ⟨e, ϑ, pe, je, ne, hty.1 tm (by rw [hq]; exact it.2.2.1)⟩

theorem inertialType_of_potentiallyPrincipalSeries (hGt : K.InertialTypeCompatibility) {n : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb} {X : Multiset (G → ℂ)} (rg : Rg π) (att : IsAttachedIntegerExponent π ι (hf n) R)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P)
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (it : IsPotentiallyPrincipalSeries π P X) : InT ι K P R X := by
  obtain ⟨P', h', -, f⟩ := two_far two hP
  exact ((hGt l n K ι π R P P' rg att (dv.spl _ h') (sc _ h') (dv.ne _ h') f ss hP hl).1 _ it).1

theorem not_sph (hLo : K.Lo) (hGt : K.InertialTypeCompatibility) {n : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (rg : Rg π) (att : IsAttachedIntegerExponent π ι (hf n) R)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P)
    (hl : (l : Zb) ∉ P) (it : IsDepthZeroSupercuspidalType π P e ϑ) (e1 : e ≠ 1) (sp : Sph π P) : False := by
  have n0 : 0 < n := by have := rg.one; omega
  have hP : P.IsMaximal := sp.1
  have lo := hLo n K π P n0 rg.fd rg.conjSelfDual₂.1
  have auxiliary_property := lo.2.2.2.1.1 sp
  have pot := (lo.2.2.2.2.2.2.2.1 _ auxiliary_property).1
  obtain ⟨χ₁, Y₁, a₁, b₁⟩ := inertialType_of_potentiallyPrincipalSeries hGt rg att ss dv two sc hP hl pot
  obtain ⟨χ₂, Y₂, a₂, b₂⟩ := inertialType_of_potentiallyPrincipalSeries hGt rg att ss dv two sc hP hl it.2.2.2
  have one : ∀ g ∈ Ine P ⊓ Gal K, gen R g = 1 := fun g hg => by
    have h := b₁ g hg
    have c1 : ∀ j, χ₁ j = 1 := fun j => by
      have : χ₁ j ∈ Multiset.replicate n (1 : G → ℂ) := a₁ ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
      exact Multiset.eq_of_mem_replicate this
    have d : (Y₁ * gen R g * Y₁⁻¹).val = 1 := by
      apply Matrix.map_injective ι.injective
      show (Y₁ * gen R g * Y₁⁻¹).val.map ι = Matrix.map 1 ι
      rw [h]
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply, c1]
    have : Y₁ * gen R g * Y₁⁻¹ = 1 := Units.ext d
    simpa [mul_inv_eq_one] using this
  obtain ⟨j, hj⟩ : ∃ j, χ₂ j = fun g => ((ϑ g ^ GaloisComparison.qq K P ^ 0 : ℂˣ) : ℂ) := by
    have : (fun g => ((ϑ g ^ GaloisComparison.qq K P ^ 0 : ℂˣ) : ℂ)) ∈ charPowerOrbit n (GaloisComparison.qq K P) ϑ :=
      Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 n0, rfl⟩
    rw [← a₂] at this
    obtain ⟨j, -, h⟩ := Multiset.mem_map.1 this
    exact ⟨j, h⟩
  obtain ⟨g, hg, o⟩ := it.1.2.2.2
  have h := b₂ g hg
  rw [one g hg, mul_one, mul_inv_cancel] at h
  have := congrFun (congrFun h j) j
  simp [hj] at this
  have : ϑ g = 1 := Units.ext this.symm
  rw [this, orderOf_one] at o
  exact e1 o.symm

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType)

lemma galOver_sup {A B : Fld} (a : GalOver ⊥ A) (b : GalOver ⊥ B) : GalOver ⊥ (A ⊔ B) :=
  ⟨bot_le, fun g hg h hh => mem_Gal_sup.2 ⟨a.2 g hg h (Gal_sup_le_left hh), b.2 g hg h (Gal_sup_le_right hh)⟩⟩

lemma galOver_bot : GalOver ⊥ (⊥ : Fld) := ⟨le_rfl, fun _ _ _ _ => Gal_bot _⟩

variable {l : ℕ} [Fact l.Prime]

theorem irreducible_reduction_tensorRep_of_iso {m n : ℕ} {H : Subgroup G} {a b : Rep m (Ol l)} {a' b' : Rep n (Ol l)}
    (h : Irr H (red (tn a a'))) (e : Iso H (red a) (red b)) (e' : Iso H (red a') (red b')) :
    Irr H (red (tn b b')) := by
  obtain ⟨X, hX⟩ := e
  obtain ⟨Y, hY⟩ := e'
  refine AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso ⟨tn (fun _ => X) (fun _ => Y) 1, fun g hg => ?_⟩ h
  have hZ : (tn (fun _ => X) (fun _ => Y) 1)⁻¹ = tn (fun _ => X⁻¹) (fun _ => Y⁻¹) 1 := by
    rw [inv_eq_iff_mul_eq_one, mt1.tensor_mul_tensor]
    simp only [mul_inv_cancel]
    exact mt1.tensor_eq_one_of_eq_one₂ _ _ _ rfl rfl
  rw [hZ, mt1.red_tensor, mt1.red_tensor]
  have e1 : tn (red b) (red b') g = tn (fun _ => red b g) (fun _ => red b' g) g := rfl
  rw [e1, hX g hg, hY g hg]
  show _ = tn (fun _ => X) (fun _ => Y) g * _ * tn (fun _ => X⁻¹) (fun _ => Y⁻¹) g
  rw [mt1.tensor_mul_tensor, mt1.tensor_mul_tensor]
  rfl

theorem isTypedIwahoriForm_of_baseChange_spherical (hUp : K.Up) {n u l₀ : ℕ} {K K₁ : Fld} [NumberField K] [NumberField K₁] {π : Cusp K (Fin n)}
    {π₁ : Cusp K₁ (Fin n)} {D Da : Set (Ideal Zb)} (fm : IsTypedIwahoriForm π u l₀ (D ∪ Da) ∅) (ty : ∀ P ∈ D, HasLargePrimeOrderType π l P)
    (twr : FieldTower₃ K K₁) (u₁ : π₁.Unitary) (bc : IsWeakBaseChangeOf π π₁) (mx : ∀ P ∈ D, P.IsMaximal)
    (lo : ∀ P ∈ D, loc K P ≤ Gal K₁) (kill : ∀ P ∈ Da, Sph π₁ P) : IsTypedIwahoriForm π₁ u l D ∅ :=
  have up := hUp n K K₁ π π₁ fm.rg.fd twr fm.rg.conjSelfDual₂.1 u₁ bc
  ⟨up.2.2.2.2.1 fm.rg, (up.2.2.2.2.2.1 u).1 fm.ap,
    fun P h => ty1_up hUp fm.rg.fd twr fm.rg.conjSelfDual₂.1 u₁ bc (mx P h) (lo P h) (ty P h), fun P hP h _ => by
      by_cases c : P ∈ Da
      · exact kill P c
      · exact (up.2.2.2.2.2.2 P).2.1 (fm.sph P hP (by simp [h, c]) (by simp)), fun P h => h.elim⟩

theorem semisimple_of_decomposition_le_gal (hLo : K.Lo) (hGt : K.InertialTypeCompatibility) (hTy : K.TypeIrreducibleModEll) {n : ℕ} {K K₁ : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {R : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (rg : Rg π)
    (att : IsAttachedIntegerExponent π ι (hf n) R) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅)
    (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P) (hP : P ∈ D) (it : IsDepthZeroSupercuspidalType π P e ϑ) (lo : loc K P ≤ Gal K₁) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K₁) (gen R) := by
  have h := inertialType_of_potentiallyPrincipalSeries hGt rg att ss dv two sc (dv.max _ hP) (dv.ne _ hP) it.2.2.2
  exact AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (Irr.mono (hTy l n e K ι R P ϑ inferInstance (dv.max _ hP) (att.1.mono loc_le) it.1 it.2.1
    it.2.2.1 h).1 lo)

theorem exists_typedIwahoriForm_attached_semisimple (hUp : K.Up) (hAt : K.At) (hBc : K.BaseChangeSupercuspidalSplit) (hLo : K.Lo) (hGt : K.InertialTypeCompatibility) (hTy : K.TypeIrreducibleModEll) {n u l₀ : ℕ}
    {K K₁ : Fld} [NumberField K] [NumberField K₁] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {R : Rep n (Ol l)}
    {D Da : Set (Ideal Zb)} (N : Fld) (fm : IsTypedIwahoriForm π u l₀ (D ∪ Da) ∅) (ty : ∀ P ∈ D, HasLargePrimeOrderType π l P) (att : IsAttachedIntegerExponent π ι (hf n) R)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (twr : FieldTower₃ K K₁)
    (lo : ∀ P ∈ D, loc K P ≤ Gal K₁) (lN : ∀ P ∈ Da, loc K₁ P ≤ Gal N)
    (kl : ∀ (π' : Cusp K₁ (Fin n)), π'.Unitary → IsWeakBaseChangeOf π π' → ∀ P ∈ Da, loc K₁ P ≤ Gal N →
      (∃ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ) → IsTemperedSpherical π' P) :
    ∃ π₁ : Cusp K₁ (Fin n), π₁.Unitary ∧ IsWeakBaseChangeOf π π₁ ∧ IsTypedIwahoriForm π₁ u l D ∅ ∧ IsAttachedIntegerExponent π₁ ι (hf n) R ∧
      AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K₁) (gen R) ∧ ∀ P, Sph π₁ P → Sph π P ∨ IsTemperedSpherical π₁ P := by
  have rg := fm.rg
  have n0 : 0 < n := by have := rg.one; omega
  have U := rg.conjSelfDual₂.1
  have sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo n0 rg.fd U t
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨π₁, u₁, bc⟩ := hBc n K K₁ π P₀ n0 rg.fd twr U (sc _ h0) (lo _ h0)
  have le := le_of_fieldTower₃ twr
  have tmp : ∀ P ∈ Da, IsTemperedSpherical π₁ P := fun P h => kl π₁ u₁ bc P h (lN P h) (by
    obtain ⟨e, ϑ, _, _, _, t⟩ := fm.ty P (.inr h)
    exact ⟨e, ϑ, t⟩)
  obtain ⟨_, _, _, _, _, t0⟩ := ty P₀ h0
  refine ⟨π₁, u₁, bc, isTypedIwahoriForm_of_baseChange_spherical hUp fm ty twr u₁ bc dv.max lo fun P h => (tmp P h).1, att_baseChange hAt n0 U att le bc,
    semisimple_of_decomposition_le_gal hLo hGt hTy rg att ss dv two sc h0 t0 (lo _ h0), fun P s => ?_⟩
  by_cases c : P ∈ Da
  · exact .inr (tmp P c)
  by_cases d : P ∈ D
  · exact .inl ((((hUp n K K₁ π π₁ rg.fd twr U u₁ bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (lo P d)).1 s)
  · exact .inl (fm.sph P s.1 (by simp [c, d]) (by simp))

theorem exists_galoisType_of_attached (hLo : K.Lo) (hGt : K.InertialTypeCompatibility) {n u : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {R : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb} (fm : IsTypedIwahoriForm π u l D ∅)
    (att : IsAttachedIntegerExponent π ι (hf n) R) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (hP : P ∈ D) :
    ∃ e, TyG ι K P R e := by
  have rg := fm.rg
  have n0 : 0 < n := by have := rg.one; omega
  have sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := fm.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo n0 rg.fd rg.conjSelfDual₂.1 t
  obtain ⟨e, ϑ, pe, je, ne, it⟩ := fm.ty P hP
  exact ⟨e, pe, je, ne, dv.max _ hP, dv.ne _ hP, ϑ, it.1, it.2.1, it.2.2.1,
    inertialType_of_potentiallyPrincipalSeries hGt rg att ss dv two sc (dv.max _ hP) (dv.ne _ hP) it.2.2.2⟩

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType)

theorem _root_.PolarisedDeformation.M.move (hFl : K.Fl) (hKill : K.Kill) (hUp : K.Up) (hAt : K.At) (hBc : K.BaseChangeSupercuspidalSplit) (hLo : K.Lo)
    (hGt : K.InertialTypeCompatibility) (hTy : K.TypeIrreducibleModEll) (hHtw : M.Htw) (hP92 : H.ResidualImageDichotomy) (hIrrT : H.IrreducibleOverCyclotomic) (hPbc : M.Pbc) (hTrn : M.Trn)
    (hPde : M.Pde) : M.Move := by
  intro m m' k pm
  obtain ⟨C₀, hC⟩ := hTrn m m' k pm
  refine ⟨max C₀ (m'.factorial * (m' * (m ^ 2 * k) + 1) + 1 + m ^ 2 * k), ?_⟩
  intro l _ K _ ι πa πb πa' πb' ra rb ra' rb' D Da Db Da' Db' lrg dg kD ql dvZ dis fa fb fa' fb' ty aa ab aa' ab'
    sa sb sa' sb' ia ia' pt
  obtain ⟨dv, two, hq⟩ := dg
  have hm := pm.pm
  have hm' := pm.pm'
  have m2 := pm.m2
  have m'2 : m' ≠ 2 := by have := hm.two_le; have := pm.lt; omega
  have lp : l.Prime := Fact.out
  have fdK := fa.rg.fd
  have m0 : 0 < m := hm.pos
  have m'0 : 0 < m' := hm'.pos
  have lbig := lrg.1
  obtain ⟨B₀, hB₀⟩ := dv.fin
  obtain ⟨B₁, hB₁⟩ := dvZ.fin
  set Z : Set (Ideal Zb) := Da ∪ Db ∪ Da' ∪ Db' with hZ
  obtain ⟨N₁, f1, g1, k1⟩ := hKill m K πa Z B₁ fdK fa.rg.conjSelfDual₂.1 hB₁
  obtain ⟨N₂, f2, g2, k2⟩ := hKill m K πb Z B₁ fdK fb.rg.conjSelfDual₂.1 hB₁
  obtain ⟨N₃, f3, g3, k3⟩ := hKill m' K πa' Z B₁ fdK fa'.rg.conjSelfDual₂.1 hB₁
  obtain ⟨N₄, f4, g4, k4⟩ := hKill m' K πb' Z B₁ fdK fb'.rg.conjSelfDual₂.1 hB₁
  set N : Fld := N₁ ⊔ N₂ ⊔ N₃ ⊔ N₄ with hN
  have fN : FiniteDimensional ℚ N := fd_sup (fd_sup (fd_sup f1 f2) f3) f4
  have gN : GalOver ⊥ N := galOver_sup (galOver_sup (galOver_sup g1 g2) g3) g4
  set S : Set (Ideal Zb) := D ∪ Z ∪ {P | P.IsMaximal ∧ (l : Zb) ∈ P} with hS
  have hSm : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off (insert l (B₀ ∪ B₁)) P := by
    rintro P ((h | h) | ⟨h, h'⟩)
    · exact ⟨dv.max P h, fun o => hB₀ P h fun p hp => o p (by simp [hp])⟩
    · exact ⟨dvZ.max P h, fun o => hB₁ P h fun p hp => o p (by simp [hp])⟩
    · exact ⟨h, fun o => o l (Finset.mem_insert_self _ _) lp h'⟩
  have zinv : ∀ (P : Ideal Zb) (g : G), g ∈ Gal (kp K) → (g • P ∈ Z ↔ P ∈ Z) := fun P g hg =>
    ⟨fun h => by simpa using dvZ.inv _ h g⁻¹ (inv_mem hg), fun h => dvZ.inv _ h g hg⟩
  obtain ⟨K₁, t1, fd1, -, -, s1⟩ := enlargeN hFl fdK (inferInstance : FiniteDimensional ℚ K)
    ⟨inf_le_left, fun g hg h hh => conj_mem_gal_of_cm_kp fdK.1 hg hh⟩ hSm (fun P => if P ∈ Z then N else ⊥)
    (fun P _ => by
      by_cases c : P ∈ Z
      · rw [if_pos c]; exact ⟨fN, gN⟩
      · rw [if_neg c]; exact ⟨inferInstance, galOver_bot⟩)
    (fun P hP g hg => ⟨by
      rcases hP with (h | h) | ⟨h, h'⟩
      · exact .inl (.inl (dv.inv P h g hg))
      · exact .inl (.inr (dvZ.inv P h g hg))
      · exact .inr ⟨smul_max g h, nat_mem_smul.2 h'⟩, by simp only [zinv P g hg]⟩)
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := fd1.1.fd
  have : NumberField K₁ := nf K₁
  have locD : ∀ P ∈ S, P ∉ Z → loc K₁ P = loc K P := fun P hP c => by
    rw [(s1 P hP).2, if_neg c]
    exact inf_eq_left.2 fun x _ => Gal_bot x
  have nZD : ∀ P ∈ D, P ∉ Z := fun P h c => Set.disjoint_left.1 dis h c
  have nZl : ∀ P : Ideal Zb, (l : Zb) ∈ P → P ∉ Z := fun P h c => dvZ.ne P c h
  have loD : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P h => locD P (.inl (.inl h)) (nZD P h) ▸ loc_le
  have lol : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁ := fun P h h' =>
    locD P (.inr ⟨h, h'⟩) (nZl P h') ▸ loc_le
  have lZ : ∀ P ∈ Z, loc K₁ P ≤ Gal N := fun P h => by
    have := (s1 P (.inl (.inr h))).2
    rw [if_pos h] at this
    rw [this]
    exact inf_le_right
  have hN1 : Gal N ≤ Gal N₁ := Gal_anti (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hN2 : Gal N ≤ Gal N₂ := Gal_anti (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have hN3 : Gal N ≤ Gal N₃ := Gal_anti (le_sup_right.trans le_sup_left)
  have hN4 : Gal N ≤ Gal N₄ := Gal_anti le_sup_right
  obtain ⟨π₁, u₁, bc₁, fm₁, at₁, ss₁, sp₁⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Da) (K₁ := K₁) hUp hAt hBc hLo hGt hTy N fa
    (fun P h => (ty P h).1) aa sa dv two t1 loD (fun P h => lZ P (by simp [hZ, h]))
    fun π' u b P h s i => (k1 K₁ π' t1 u b P (by simp [hZ, h]) (s.trans hN1)).2 i
  obtain ⟨π₂, u₂, bc₂, fm₂, at₂, ss₂, sp₂⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Db) (K₁ := K₁) hUp hAt hBc hLo hGt hTy N fb
    (fun P h => (ty P h).2.1) ab sb dv two t1 loD (fun P h => lZ P (by simp [hZ, h]))
    fun π' u b P h s i => (k2 K₁ π' t1 u b P (by simp [hZ, h]) (s.trans hN2)).2 i
  obtain ⟨π₃, u₃, bc₃, fm₃, at₃, ss₃, sp₃⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Da') (K₁ := K₁) hUp hAt hBc hLo hGt hTy N fa'
    (fun P h => (ty P h).2.2.1) aa' sa' dv two t1 loD (fun P h => lZ P (by simp [hZ, h]))
    fun π' u b P h s i => (k3 K₁ π' t1 u b P (by simp [hZ, h]) (s.trans hN3)).2 i
  obtain ⟨π₄, u₄, bc₄, fm₄, at₄, ss₄, sp₄⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Db') (K₁ := K₁) hUp hAt hBc hLo hGt hTy N fb'
    (fun P h => (ty P h).2.2.2) ab' sb' dv two t1 loD (fun P h => lZ P (by simp [hZ, h]))
    fun π' u b P h s i => (k4 K₁ π' t1 u b P (by simp [hZ, h]) (s.trans hN4)).2 i
  have dv1 : IsSplitPlaceSetAwayFromEll l K₁ D := mt1.isSplitPlaceSetAwayFromEll_of_le fdK fd1 le1 dv
  have qD : ∀ P ∈ D, GaloisComparison.qq K₁ P = GaloisComparison.qq K P := fun P h => residueCard_eq_of_split₂ le1 (dv.max P h) (loD P h)
  have dg1 : IsDivisionPlaceSet l m K₁ D := ⟨dv1, two, fun P h => by rw [qD P h]; exact hq P h⟩
  have lrg1 : Lrg C₀ l K₁ := mt1.lrg_of_loc_le ⟨lt_of_le_of_lt (le_max_left _ _) lbig, lrg.2⟩ lol
  have unr : UnramIn l K₁ := fun P hP hl => (Ine_le_Dec P).trans (lrg1.2 P hP hl)
  have big : m'.factorial * (m' * (m ^ 2 * k) + 1) + 1 + m ^ 2 * k < l := lt_of_le_of_lt (le_max_right _ _) lbig
  have nd : ¬ l ∣ m ^ 2 * k := fun z => by
    have := Nat.le_of_dvd (Nat.mul_pos (pow_pos m0 2) pm.pk.pos) z
    omega
  have mle : m ≤ m' * (m ^ 2 * k) := by
    have a1 : 1 ≤ m ^ 2 * k := Nat.mul_pos (pow_pos m0 2) pm.pk.pos
    have := pm.lt
    nlinarith
  have b1 : m.factorial * (m * (m ^ 0 * 1) + 1) + 1 < l := by
    have : m.factorial * (m + 1) ≤ m'.factorial * (m' * (m ^ 2 * k) + 1) :=
      Nat.mul_le_mul (Nat.factorial_le pm.lt.le) (by omega)
    simp only [pow_zero, mul_one]
    omega
  have b2 : m'.factorial * (m' * (m ^ 2 * k) + 1) + 1 < l := by omega
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨e₁, te₁⟩ := exists_galoisType_of_attached hLo hGt fm₁ at₁ ss₁ dv1 two h0
  obtain ⟨e₃, te₃⟩ := exists_galoisType_of_attached hLo hGt fm₃ at₃ ss₃ dv1 two h0
  have im1 : Im K₁ (red ra) := (hP92 l m (m * (m ^ 0 * 1)) K₁ ι ra P₀ e₁ hm m2 inferInstance at₁.1 te₁).1 b1 unr
    fun P hP hl => (hHtw l m m 1 0 K₁ ι π₁ ra D hm hm m2 le_rfl (.inl rfl) odd_one hm.ne_one.symm hm.ne_one.symm
      (by omega) (by simp) (fun z => absurd (by simpa using z) lp.ne_one) dg1 (fun P h z => (dv.max P h).ne_top (Ideal.eq_top_of_isUnit_mem _ (x := 1) (by simpa using z) isUnit_one))
      (by simpa using fm₁) at₁ ss₁ P hP hl).1
  have im3 : Im K₁ (red ra') := (hP92 l m' (m' * (m ^ 2 * k)) K₁ ι ra' P₀ e₃ hm' m'2 inferInstance at₃.1 te₃).1 b2 unr
    fun P hP hl => (hHtw l m' m k 2 K₁ ι π₃ ra' D hm' hm m2 pm.lt.le (.inr pm.pk) (pm.pk.odd_of_ne_two pm.k2) pm.km
      pm.km' (by omega) (fun _ => pm.lt.ne') (fun z => absurd z nd) dg1 kD fm₃ at₃ ss₃ P hP hl).1
  obtain ⟨i1, -, i2⟩ := hIrrT l m K₁ ι ra P₀ e₁ hm m2 inferInstance at₁.1 te₁ im1
  obtain ⟨i3, -, -⟩ := hIrrT l m' K₁ ι ra' P₀ e₃ hm' m'2 inferInstance at₃.1 te₃ im3
  have it := i2 m' e₃ ra' hm' m'2 pm.lt.ne at₃.1 te₃ im3
  have ims : Ims 1 K₁ ra ra' := ⟨i1, i3, it, fun z => absurd (Nat.dvd_one.1 z) lp.ne_one⟩
  have ib : Irr (Gal K₁) (gen (tn rb rb')) := TensorProductLifting.irr_gen (Irr.mono
    (irreducible_reduction_tensorRep_of_iso it ((ia.mono (Gal_anti le1)).mono inf_le_left) ((ia'.mono (Gal_anti le1)).mono inf_le_left)) inf_le_left)
  have pt₁ : PT π₂ π₄ := (hPbc l m m' K K₁ ι πb πb' π₂ π₄ _ _ rb rb' fdK t1 fb.rg.conjSelfDual₂.1 fb'.rg.conjSelfDual₂.1 u₂ u₄ bc₂ bc₄ ab
    ab' ib).2 pt fun P s s' => by
      rcases sp₂ P s with a | a
      · rcases sp₄ P s' with b | b
        · exact .inl ⟨a, b⟩
        · exact .inr (.inr b)
      · exact .inr (.inl a)
  obtain ⟨L, _, ρ₁, ρ₃, A₁, tL, hL, v₁, v₃, c₁, c₃, pta, hs⟩ := hC l 1 K₁ ι π₁ π₂ π₃ π₄ ra rb ra' rb' D ∅ (.inl rfl) lrg1 dg1 kD
    (fun P h => by rw [qD P h]; exact ql P h) ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩ (by simp) fm₁ fm₂ fm₃ fm₄
    at₁ at₂ at₃ at₄ ss₁ ss₂ ss₃ ss₄ (ia.mono (Gal_anti le1)) (ia'.mono (Gal_anti le1)) ims pt₁
  have leL := le_of_fieldTower₃ tL
  have bcL : IsWeakBaseChangeOf πa ρ₁ := baseChange_trans₂ hAt m0 fa.rg.conjSelfDual₂.1 u₁ aa le1 leL bc₁ c₁
  have bcL' : IsWeakBaseChangeOf πa' ρ₃ := baseChange_trans₂ hAt m'0 fa'.rg.conjSelfDual₂.1 u₃ aa' le1 leL bc₃ c₃
  have tKL : FieldTower₃ K L := t1.trans tL
  have lKL : ∀ P ∈ D, loc K P ≤ Gal L := fun P h => by
    have := hL P h
    rwa [locD P (.inl (.inl h)) (nZD P h)] at this
  obtain ⟨a, ha, b, hb, far, -, -⟩ := id two
  have ok : ∀ P ∈ D, Spl K P ∧ loc K P ≤ Gal L ∧ HasLargePrimeOrderType πa 1 P ∧ HasLargePrimeOrderType πa' 1 P := fun P h =>
    ⟨dv.spl P h, lKL P h, fa.ty P (.inl h), fa'.ty P (.inl h)⟩
  refine (hPde m m' 1 (m ^ 2 * k) K L πa πa' ρ₁ ρ₃ ![a, b] hm hm' pm.lt.ne tKL fa.rg fa'.rg fa.ap fa'.ap one_pos
    (by nlinarith [Nat.mul_pos (pow_pos m0 2) pm.pk.pos, pm.pk.pos, hm.two_le, Nat.le_mul_of_pos_right (m ^ 2) pm.pk.pos]) v₁ v₃ bcL bcL' (by simpa using far)
    (Fin.forall_fin_two.2 ⟨by simpa using ok a ha, by simpa using ok b hb⟩)).2 ⟨A₁, pta, fun P s s' => ?_⟩
  by_cases c : P ∈ D
  · exfalso
    obtain ⟨e, ϑ, pe, _, _, t⟩ := (ty P c).1
    have sc : ∀ P ∈ D, IsSupercuspidalAt₂ πa P := fun P h => by
      obtain ⟨_, _, _, _, _, t⟩ := (ty P h).1
      exact isSupercuspidalAt_of_depthZeroType hLo m0 fdK fa.rg.conjSelfDual₂.1 t
    exact not_sph hLo hGt fa.rg aa sa dv two sc (dv.ne _ c) t pe.ne_one
      ((((hUp m K L πa ρ₁ fdK tKL fa.rg.conjSelfDual₂.1 v₁ bcL).2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (lKL P c)).1 s)
  · exact (hs P s.1 c).1 (by simp)

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2

def rt (a b q : ℕ) : Fld := IntermediateField.adjoin ℚ {z : Qb | z ^ a = q ∨ z ^ b = q}

lemma mem_gal_radicalField_iff {a b q : ℕ} {g : G} : g ∈ Gal (rt a b q) ↔ ∀ z : Qb, (z ^ a = q ∨ z ^ b = q) → g z = z := by
  constructor
  · intro h z hz; exact mem_Gal.1 h z (IntermediateField.subset_adjoin _ _ hz)
  · intro h
    rw [mem_Gal]
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap x => exact g.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

lemma galOver_radicalField {a b q : ℕ} : GalOver ⊥ (rt a b q) := ⟨bot_le, fun g _ h hh => mem_gal_radicalField_iff.2 fun z hz => by
  have h1 : (g⁻¹ z) ^ a = q ∨ (g⁻¹ z) ^ b = q := by
    rcases hz with e | e
    · exact .inl (by rw [← map_pow, e]; simp)
    · exact .inr (by rw [← map_pow, e]; simp)
  have := mem_gal_radicalField_iff.1 hh _ h1
  show g (h (g⁻¹ z)) = z
  rw [this]
  simp⟩

lemma finiteDimensional_radicalField {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) : FiniteDimensional ℚ (rt a b q) := by
  have fin : ∀ c : ℕ, 0 < c → {z : Qb | z ^ c = q}.Finite := fun c hc => by
    have ne : (X ^ c - C (q : Qb)) ≠ 0 := X_pow_sub_C_ne_zero hc _
    refine ((X ^ c - C (q : Qb)).roots.toFinset.finite_toSet).subset fun z hz => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots ne, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
    rw [show z ^ c = q from hz, sub_self]
  have fin2 : {z : Qb | z ^ a = q ∨ z ^ b = q}.Finite := (fin a ha).union (fin b hb)
  have : Finite {z : Qb | z ^ a = q ∨ z ^ b = q} := fin2
  exact IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z

lemma no_root {k : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal] {q r : ℕ} {z : Zb} (hq : q.Prime)
    (hz : z ^ r = q) (r2 : 2 ≤ r) (qP : (q : Zb) ∈ P) (zk : (z : Qb) ∈ k) : ¬ Ine P ≤ Gal k := fun h => by
  have h1 := (unramAt_iff k P).1 h
  set Pk := P.under (𝓞 k) with hPk
  set p₀ := Pk.under (𝓞 ℚ) with hp₀
  have h0 : p₀ ≠ ⊥ := fun e => by
    have : ((q : 𝓞 ℚ)) ∈ p₀ := by
      show algebraMap (𝓞 ℚ) (𝓞 k) _ ∈ Pk
      show algebraMap (𝓞 k) Zb _ ∈ P
      simpa using qP
    rw [e, Ideal.mem_bot] at this
    exact hq.ne_zero (by exact_mod_cast this)
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p₀ _ h0] at h1
  have l : p₀.map (algebraMap (𝓞 ℚ) (𝓞 k)) ≤ Pk := Ideal.map_le_iff_le_comap.2 fun a ha => ha
  refine (Ideal.ramificationIdx'_ne_one_iff l).2 ?_ h1
  obtain ⟨b, rfl⟩ := exists_alg (k := k) z zk
  have bq : b ^ r = (q : 𝓞 k) := FaithfulSMul.algebraMap_injective (𝓞 k) Zb (by simpa using hz)
  have bP : b ∈ Pk := by
    have : algebraMap (𝓞 k) Zb b ^ r ∈ P := hz ▸ qP
    exact hP.isPrime.mem_of_pow_mem _ this
  refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, x = n := ⟨Rat.ringOfIntegersEquiv x, by
    apply Rat.ringOfIntegersEquiv.injective
    simp⟩
  have nP : (n : Zb) ∈ P := by
    have : algebraMap (𝓞 k) Zb (algebraMap (𝓞 ℚ) (𝓞 k) (n : 𝓞 ℚ)) ∈ P := hx
    simpa using this
  have dv : (q : ℤ) ∣ n := by
    by_contra c
    have cop : IsCoprime (q : ℤ) n := (Nat.prime_iff_prime_int.1 hq).coprime_iff_not_dvd.2 c
    obtain ⟨u, v, e⟩ := cop
    have : (1 : Zb) ∈ P := by
      have e' := congrArg (Int.cast : ℤ → Zb) e
      push_cast at e'
      rw [← e']
      exact P.add_mem (P.mul_mem_left _ qP) (P.mul_mem_left _ nP)
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨c, rfl⟩ := dv
  show algebraMap (𝓞 ℚ) (𝓞 k) ((((q : ℤ) * c : ℤ)) : 𝓞 ℚ) ∈ Pk ^ 2
  have e : algebraMap (𝓞 ℚ) (𝓞 k) ((((q : ℤ) * c : ℤ)) : 𝓞 ℚ) = b ^ r * (c : 𝓞 k) := by
    rw [bq]; simp
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right r2 (Ideal.pow_mem_pow bP r))

theorem qq_modEq_one_of_rootsOfUnity_mem {k F : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal] {M : ℕ} (M0 : 0 < M) (hM : (M : Zb) ∉ P)
    (lo : loc k P ≤ Gal F) (fx : ∀ z : Qb, z ^ M = 1 → z ∈ F) : GaloisComparison.qq k P ≡ 1 [MOD M] := by
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have hl : φ ∈ loc k P := ⟨frob_Dec hφ, hφ.1⟩
  set z : Zb := hζ.toInteger with hz
  have pz : IsPrimitiveRoot z M := hζ.toInteger_isPrimitiveRoot
  have fz : φ • z = z := by
    apply RingOfIntegers.ext
    exact mem_Gal.1 (lo hl) ζ (fx ζ hζ.pow_eq_one)
  have a := hφ.2 z
  rw [fz] at a
  have q1 : 1 ≤ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) := Nat.one_le_iff_ne_zero.2 (by
    have := TensorProductLifting.ST.two_le_residueCard_of_isMaximal (k := k) inferInstance hP
    rw [GaloisComparison.qq] at this
    omega)
  have zP : z ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 (pz.pow_eq_one ▸ P.pow_mem_of_mem h M M0))
  have e : z ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = z := by
    refine kummer_eq hM zP ?_ (by simpa using neg_mem a)
    rw [← pow_mul, mul_comm, pow_mul, pz.pow_eq_one, one_pow]
  have e2 : z ^ (Nat.card (𝓞 k ⧸ P.under (𝓞 k)) - 1) = 1 := by
    have z0 : z ≠ 0 := fun h => zP (h ▸ P.zero_mem)
    apply mul_right_cancel₀ z0
    rw [← pow_succ, Nat.sub_add_cancel q1, e, one_mul]
  have := (pz.pow_eq_one_iff_dvd _).1 e2
  exact ((Nat.modEq_iff_dvd' q1).2 this).symm

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1
section
variable {N N' : ℕ} {A : Type} [CommRing A]

def repReindex (e : Fin N ≃ Fin N') (ρ : Rep N A) : Rep N' A := fun g =>
  Units.map (Matrix.reindexAlgEquiv A A e).toMulEquiv.toMonoidHom (ρ g)

lemma repReindex_val_apply (e : Fin N ≃ Fin N') (ρ : Rep N A) (g : G) (x y : Fin N') :
    (repReindex e ρ g).val x y = (ρ g).val (e.symm x) (e.symm y) := rfl

lemma iso_repReindex {H : Subgroup G} (e : Equiv.Perm (Fin N)) (ρ : Rep N A) : Iso H ρ (repReindex e ρ) := by
  let M : Matrix (Fin N) (Fin N) A := (1 : Matrix (Fin N) (Fin N) A).submatrix e.symm id
  let M' : Matrix (Fin N) (Fin N) A := (1 : Matrix (Fin N) (Fin N) A).submatrix id e.symm
  have hM : ∀ (B : Matrix (Fin N) (Fin N) A) x y, (M * B) x y = B (e.symm x) y := fun B x y => by
    simp [M, Matrix.mul_apply, Matrix.one_apply]
  have hM' : ∀ (B : Matrix (Fin N) (Fin N) A) x y, (B * M') x y = B x (e.symm y) := fun B x y => by
    simp [M', Matrix.mul_apply, Matrix.one_apply]
  have h1 : M * M' = 1 := by
    ext x y
    rw [hM]
    simp [M', Matrix.one_apply, e.symm.injective.eq_iff]
  refine ⟨⟨M, M', h1, mul_eq_one_comm.1 h1⟩, fun g _ => Units.ext ?_⟩
  show (repReindex e ρ g).val = M * (ρ g).val * M'
  ext x y
  rw [hM', hM, repReindex_val_apply]

lemma repReindex_dg (e : Fin N ≃ Fin N') (f : Fin N → G → Aˣ) (g : G) : repReindex e (TensorProductLifting.dg f) g = TensorProductLifting.dg (fun x => f (e.symm x)) g := by
  apply Units.ext
  ext x y
  rw [repReindex_val_apply, TensorProductLifting.diagonalCharacters_val₂, TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp [e.symm.injective.eq_iff]
end

section
variable {l : ℕ} [Fact l.Prime] {n n₁ n₂ n₃ : ℕ} {k : Fld} {P : Ideal Zb}

lemma connects_repReindex {N N' : ℕ} (e : Fin N ≃ Fin N') {ρ ρ' : Rep N (Ol l)} (h : simB PadicHodge.D N l k P ρ ρ') :
    simB PadicHodge.D N' l k P (repReindex e ρ) (repReindex e ρ') := by
  obtain rfl : N = N' := by simpa using Fintype.card_congr e
  exact BreuilKisin.deformationRing_hypotheses_holds.res h.1 le_rfl (iso_repReindex e ρ) (iso_repReindex e ρ') h

lemma tensor_dg_dg {A : Type} [CommRing A] {m c : ℕ} (a : Fin m → G → Aˣ) (b : Fin c → G → Aˣ) (g : G) :
    tn (TensorProductLifting.dg a) (TensorProductLifting.dg b) g = TensorProductLifting.dg (fun t g => a (finProdFinEquiv.symm t).1 g * b (finProdFinEquiv.symm t).2 g) g := by
  apply Units.ext
  ext x y
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [tensorRep_val_finProdFinEquiv, TensorProductLifting.diagonalCharacters_val₂, TensorProductLifting.diagonalCharacters_val₂, TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = i' <;> by_cases h' : j = j' <;> simp [h, h', finProdFinEquiv.injective.eq_iff]

def finProdSwapLast (n₁ n₂ n₃ : ℕ) : Fin (n₁ * n₃ * n₂) ≃ Fin (n₁ * n₂ * n₃) :=
  (finProdFinEquiv.symm.trans ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm)))).trans ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

lemma repReindex_finProdSwapLast_tensorRep {A : Type} [CommRing A] (a : Rep n₁ A) (b : Rep n₂ A) (c : Rep n₃ A) (g : G) :
    repReindex (finProdSwapLast n₁ n₂ n₃) (tn (tn a c) b) g = tn (tn a b) c g := by
  apply Units.ext
  ext x y
  obtain ⟨⟨x', i₃⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective x'
  obtain ⟨⟨y', j₃⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective y'
  rw [repReindex_val_apply, tensorRep_val_finProdFinEquiv, tensorRep_val_finProdFinEquiv]
  have e : ∀ (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃), (finProdSwapLast n₁ n₂ n₃).symm
      (finProdFinEquiv (finProdFinEquiv (i₁, i₂), i₃)) = finProdFinEquiv (finProdFinEquiv (i₁, i₃), i₂) := by
    intro i₁ i₂ i₃
    simp [finProdSwapLast, Equiv.prodCongr]
  rw [e, e, tensorRep_val_finProdFinEquiv, tensorRep_val_finProdFinEquiv]
  ring
end

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1

lemma reduction_tensorRep_eq_one {l m c : ℕ} [Fact l.Prime] {a : Rep m (Ol l)} {b : Rep c (Ol l)} {g : G}
    (h : red a g = 1) (h' : red b g = 1) : red (tn a b) g = 1 := by
  rw [mt1.red_tensor]
  exact mt1.tensor_eq_one_of_eq_one₂ _ _ _ h h'

lemma reduction_diagonal {l n : ℕ} [Fact l.Prime] (a : Fin n → G → (Ol l)ˣ) (g : G) :
    red (TensorProductLifting.dg a) g = TensorProductLifting.dg (fun j g => Units.map (residue (Ol l)).toMonoidHom (a j g)) g :=
  TensorProductLifting.map_diagonalCharacters _ a g

theorem sim_at (hSim : K.Sim) {l m m' c : ℕ} [Fact l.Prime] {L : Fld} {Q : Ideal Zb}
    (t : LocalLiftingRing.At l L Q) {ra rb : Rep m (Ol l)} {r' : Rep m' (Ol l)} {Wt Wf : Rep c (Ol l)}
    {x y : Fin m → G → (Ol l)ˣ} {α α' : Fin c → G → (Ol l)ˣ}
    (ira : IsRep (loc L Q) ra) (irb : IsRep (loc L Q) rb) (ir' : IsRep (loc L Q) r')
    (iwt : IsRep (loc L Q) Wt) (iwf : IsRep (loc L Q) Wf)
    (sa : simB PadicHodge.D m l L Q ra (TensorProductLifting.dg x)) (sb : simB PadicHodge.D m l L Q rb (TensorProductLifting.dg y))
    (cx : PadicHodge.D.cris m l L Q (TensorProductLifting.dg x)) (c' : PadicHodge.D.cris m' l L Q r')
    (cWt : PadicHodge.D.cris c l L Q Wt) (cWf : PadicHodge.D.cris c l L Q Wf)
    (dt : ∀ g ∈ loc L Q, Wt g = TensorProductLifting.dg α g) (df : ∀ g ∈ loc L Q, Wf g = TensorProductLifting.dg α' g)
    (rt : ∀ g ∈ loc L Q, red Wt g = 1) (rf : ∀ g ∈ loc L Q, red Wf g = 1)
    (rx : ∀ g ∈ loc L Q, red (TensorProductLifting.dg x) g = 1) (ry : ∀ g ∈ loc L Q, red (TensorProductLifting.dg y) g = 1)
    (Φ : Equiv.Perm (Fin (m * c)))
    (he : ∀ u, ∀ g ∈ Ine Q ⊓ Gal L, x (finProdFinEquiv.symm u).1 g * α (finProdFinEquiv.symm u).2 g =
      y (finProdFinEquiv.symm (Φ u)).1 g * α' (finProdFinEquiv.symm (Φ u)).2 g) :
    simB PadicHodge.D (m * m' * c) l L Q (tn (tn ra r') Wt) (tn (tn rb r') Wf) := by
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  have fd := t.1
  have hP := t.2.1
  have hl := t.2.2
  have sα : simB PadicHodge.D c l L Q Wt (TensorProductLifting.dg α) :=
    Kt.res fd le_rfl (.refl _ _) (TensorProductLifting.Iso.of_eq dt) (Kt.refl t iwt cWt)
  have sα' : simB PadicHodge.D c l L Q Wf (TensorProductLifting.dg α') :=
    Kt.res fd le_rfl (.refl _ _) (TensorProductLifting.Iso.of_eq df) (Kt.refl t iwf cWf)
  have s1 := (hSim l m c L Q ra Wt t ira iwt).2.2.2.1 _ _ sa sα
  have s2 := (hSim l m c L Q rb Wf t irb iwf).2.2.2.1 _ _ sb sα'
  have e1 := funext (tensor_dg_dg x α)
  have e2 := funext (tensor_dg_dg y α')
  obtain ⟨A, hA⟩ : ∃ A, A = fun (u : Fin (m * c)) g => x (finProdFinEquiv.symm u).1 g * α (finProdFinEquiv.symm u).2 g := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = fun (u : Fin (m * c)) g => y (finProdFinEquiv.symm u).1 g * α' (finProdFinEquiv.symm u).2 g := ⟨_, rfl⟩
  rw [← hA] at e1
  rw [← hB] at e2
  rw [e1] at s1
  rw [e2] at s2
  have rA := s1.2.2.2.1
  have rB := s2.2.2.2.1
  have rB' : IsRep (loc L Q) (TensorProductLifting.dg fun u => B (Φ u)) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun u => TensorProductLifting.isRep_diagonalCharacters_iff.1 rB (Φ u)
  have redA : ∀ g ∈ loc L Q, red (TensorProductLifting.dg A) g = 1 := fun g hg => by
    rw [← e1]
    exact reduction_tensorRep_eq_one (rx g hg) (by
      have := rt g hg
      simpa only [red, dt g hg] using this)
  have redB : ∀ g ∈ loc L Q, red (TensorProductLifting.dg fun u => B (Φ u)) g = 1 := fun g hg => by
    have : red (TensorProductLifting.dg B) g = 1 := by
      rw [← e2]
      exact reduction_tensorRep_eq_one (ry g hg) (by
        have := rf g hg
        simpa only [red, df g hg] using this)
    rw [reduction_diagonal, TensorProductLifting.diagonalCharacters_eq_one_iff] at this ⊢
    exact fun j => this (Φ j)
  have cA : PadicHodge.D.cris (m * c) l L Q (TensorProductLifting.dg A) := by
    rw [← e1]
    exact (hSim l m c L Q _ _ t sa.2.2.2.1 sα.2.2.2.1).1 cx ((Kt.L.res c l L L Q _ _ t t le_rfl iwt sα.2.2.2.1
      (TensorProductLifting.Iso.of_eq dt).gen).1 cWt)
  have sD := Kt.dg A (fun u => B (Φ u)) fd hP rA rB' (fun u g hg => by rw [hA, hB]; exact he u g hg)
    (fun g hg => by rw [redA g hg, redB g hg]) fun _ => cA
  have iB : Iso (loc L Q) (TensorProductLifting.dg B) (TensorProductLifting.dg fun u => B (Φ u)) :=
    (iso_repReindex Φ.symm (TensorProductLifting.dg B)).trans (TensorProductLifting.Iso.of_eq fun g _ => repReindex_dg Φ.symm B g)
  have s3 := Kt.trans hl (Kt.trans hl s1 (Kt.res fd le_rfl (.refl _ _) iB.symm sD)) (Kt.symm s2)
  have s4 := (hSim l (m * c) m' L Q _ r' t s3.2.2.1 ir').2.2.2.1 _ _ s3 (Kt.refl t ir' c')
  have s5 := connects_repReindex (finProdSwapLast m m' c) s4
  rwa [funext (repReindex_finProdSwapLast_tensorRep ra r' Wt), funext (repReindex_finProdSwapLast_tensorRep rb r' Wf)] at s5

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1
variable {l : ℕ} [Fact l.Prime]

theorem exists_connects_crystalline_diagonal (hFl : K.Fl) {n : ℕ} {K : Fld} (fd : FiniteDimensional ℚ K) {ρ : Rep n (Ol l)} (r : IsRep (Gal K) ρ)
    (c : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P ρ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N ∧ K ≤ N ∧ ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q →
      ∃ χ : Fin n → G → (Ol l)ˣ, IsRep (loc N Q) (TensorProductLifting.dg χ) ∧ PadicHodge.D.cris n l N Q (TensorProductLifting.dg χ) ∧
        simB PadicHodge.D n l N Q ρ (TensorProductLifting.dg χ) := by
  have lp : l.Prime := Fact.out
  obtain ⟨T, -, tT, cT⟩ := reps_of hFl fd (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  have ex : ∀ P : Ideal Zb, ∃ k' : Fld, (P.IsMaximal ∧ (l : Zb) ∈ P) → K ≤ k' ∧ FiniteDimensional ℚ k' ∧ IsDiagonalizableLift PadicHodge.D k' P ρ := fun P => by
    by_cases h : P.IsMaximal ∧ (l : Zb) ∈ P
    · obtain ⟨k', a, b, d⟩ := BreuilKisin.potentiallyDiagonalisable_of_potentiallyCrystalline n l K P ρ fd h.1 h.2 (r.mono loc_le) ⟨K, le_rfl, fd, c P h.1 h.2⟩
      exact ⟨k', fun _ => ⟨a, b, d⟩⟩
    · exact ⟨⊥, fun z => (h z).elim⟩
  choose k hk using ex
  obtain ⟨N, f, nN, le, b⟩ := TensorProductLifting.big_normal T k (fun P h => (hk P (tT P h)).2.1) fd
  refine ⟨N, f, nN, le, fun Q hQ hl => ?_⟩
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Q₂, h2, s, hs, rfl⟩ := not_out (cT Q ⟨hQ, hl⟩)
  obtain ⟨m2, l2⟩ := tT Q₂ h2
  obtain ⟨a1, a2, a3⟩ := hk Q₂ ⟨m2, l2⟩
  have t : LocalLiftingRing.At l (k Q₂) Q₂ := ⟨a2, m2, l2⟩
  obtain ⟨-, χ, x, y, z⟩ := Kt.dgl_of_le t f (b Q₂ h2) (r.mono (loc_le.trans (Gal_anti a1))) a3
  obtain ⟨θ, θ1, θ2⟩ := exists_theta (l := l) 0
  obtain ⟨⟨χ', u, v, w⟩, -⟩ := Kt.dgl_transport_data ⟨f, m2, l2⟩ nN s θ1 θ2 ⟨χ, x, y, z⟩
  refine ⟨χ', u, v, Kt.res f le_rfl ?_ (.refl _ _) w⟩
  refine ⟨ρ s, fun g hg => ?_⟩
  have hg' : g ∈ Gal K := Gal_anti le hg.2
  have e1 := r.1 s hs (s⁻¹ * g * s) (mul_mem (mul_mem (inv_mem hs) hg') hs)
  have e2 := r.1 g hg' s hs
  rw [show s * (s⁻¹ * g * s) = g * s by group, e2] at e1
  rw [eq_mul_inv_iff_mul_eq]
  exact e1

theorem enlarge2 (hFl : K.Fl) {K X N₀ : Fld} {D : Set (Ideal Zb)} (hK : Fd K) (fX : FiniteDimensional ℚ X)
    (gX : GalOver (kp K) X) (fN : FiniteDimensional ℚ N₀) (nN : IsGaloisOverRat₂ N₀) (dv : IsSplitPlaceSetAwayFromEll l K D) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois K K₁ X ∧ (∀ P ∈ D, Spl K₁ P ∧ loc K₁ P = loc K P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K₁ P ∧ loc K₁ P ≤ Gal N₀ := by
  have lp : l.Prime := Fact.out
  obtain ⟨B₀, hB₀⟩ := dv.fin
  obtain ⟨T, r, t, c⟩ := reps_of hFl hK.1.tr.1 (S := D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := insert l B₀) (by
      rintro P (h | ⟨h, h'⟩)
      · exact ⟨dv.max P h, fun o => hB₀ P h fun p hp => o p (Finset.mem_insert_of_mem hp)⟩
      · exact ⟨h, fun o => o l (Finset.mem_insert_self _ _) lp h'⟩)
  obtain ⟨N, hN⟩ : ∃ N : Ideal Zb → Fld, ∀ Q, ((l : Zb) ∈ Q → N Q = N₀) ∧ ((l : Zb) ∉ Q → N Q = ⊥) :=
    ⟨fun Q => if (l : Zb) ∈ Q then N₀ else ⊥, fun Q => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
  obtain ⟨K₁, h1, h2, -, h4, h5⟩ := hFl.1 K X T N hK fX gX r
    (fun P _ => by
      by_cases h : (l : Zb) ∈ P
      · rw [(hN P).1 h]; exact ⟨fN, fun g _ h hh => nN g h hh.2⟩
      · rw [(hN P).2 h]; exact ⟨inferInstance, fun g _ h _ => Gal_bot _⟩)
  refine ⟨K₁, h1, h2, h4, fun P hP => ?_, fun P hm hl => ?_⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out (c _ (.inl hP))
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    have hQl : (l : Zb) ∉ Q := fun z => dv.ne _ hP (nat_mem_smul.2 z)
    rw [(hN Q).2 hQl] at b
    refine ⟨a, Subgroup.ext fun x => ?_⟩
    rw [loc_smul hK.1 hg]
    have := b (g⁻¹ * x * g)
    simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
    exact this.trans ⟨fun h => h.1, fun h => ⟨h, Gal_bot _⟩⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out (c _ (.inr ⟨hm, hl⟩))
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    have hQl : (l : Zb) ∈ Q := nat_mem_smul.1 hl
    rw [(hN Q).1 hQl] at b
    refine ⟨a, fun x hx => ?_⟩
    have := (b (g⁻¹ * x * g)).1 (by simpa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] using hx)
    simpa [mul_assoc] using nN g _ this.2

lemma char_wt (hSim : K.Sim) {k : Fld} {P : Ideal Zb} {θ : G → (Ol l)ˣ} (t : LocalLiftingRing.At l k P)
    (r : IsRep (loc k P) (c1 θ)) (c : PadicHodge.D.cris 1 l k P (c1 θ)) :
    ∃ a : (Qb →+* Ql l) → ℤ, PadicHodge.D.dR 1 l k P (c1 θ) fun τ => {a τ} := by
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  obtain ⟨h, dh⟩ := Lw.ex 1 l k P _ t r c
  have card := (hSim l 1 1 k P _ _ t r r).2.2.2.2.2.2 h dh
  have ex : ∀ τ, ∃ a : ℤ, Induces τ P → h τ = {a} := fun τ => by
    by_cases hτ : Induces τ P
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 (card τ hτ)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun z => (hτ z).elim⟩
  choose a ha using ex
  exact ⟨a, (Lw.uniq 1 l k P _ h _ t r dh).2 ha⟩

lemma c1_mul (hSim : K.Sim) {k : Fld} {P : Ideal Zb} {a b : G → (Ol l)ˣ} {x y : (Qb →+* Ql l) → ℤ} (t : LocalLiftingRing.At l k P)
    (ra : IsRep (loc k P) (c1 a)) (rb : IsRep (loc k P) (c1 b)) (ca : PadicHodge.D.cris 1 l k P (c1 a))
    (cb : PadicHodge.D.cris 1 l k P (c1 b)) (da : PadicHodge.D.dR 1 l k P (c1 a) fun τ => {x τ})
    (db : PadicHodge.D.dR 1 l k P (c1 b) fun τ => {y τ}) :
    IsRep (loc k P) (c1 fun g => a g * b g) ∧ PadicHodge.D.cris 1 l k P (c1 fun g => a g * b g) ∧
      PadicHodge.D.dR 1 l k P (c1 fun g => a g * b g) fun τ => {x τ + y τ} := by
  have e : (tn (c1 a) (c1 b) : Rep 1 (Ol l)) = c1 fun g => a g * b g := funext fun g => tensor_dg_dg _ _ g
  have s := hSim l 1 1 k P _ _ t ra rb
  have r1 : IsRep (loc k P) (tn (c1 a) (c1 b)) := mt1.isRep_tensor₂ ra rb
  have c2 := s.1 ca cb
  have d2 := s.2.1 _ _ da db
  have d3 : (fun τ => multisetSumset ({x τ} : Multiset ℤ) {y τ}) = fun τ => {x τ + y τ} := funext fun τ => by
    simp [multisetSumset]
  rw [d3] at d2
  exact ⟨e ▸ r1, e ▸ c2, e ▸ d2⟩

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1

def pf (m k : ℕ) : Fin (m ^ 1 * k) ≃ Fin m × Fin k :=
  (finCongr (by rw [pow_one])).trans finProdFinEquiv.symm

def centredTensorWeight (m k u e' : ℕ) (j : Fin (m ^ 1 * k)) : ℤ :=
  (e' : ℤ) + u * (((pf m k j).1 : ℕ) - hf m) + m * (((pf m k j).2 : ℕ) - hf k)

lemma map_add_prod_eq_sumset {R : Type} [AddCommMonoid R] {m k : ℕ} (a : Fin m → R) (b : Fin k → R) :
    (Finset.univ.val.map fun j => a (pf m k j).1 + b (pf m k j).2) =
      multisetSumset (Finset.univ.val.map a) (Finset.univ.val.map b) := by
  rw [← Multiset.map_univ_val_equiv (pf m k).symm, Multiset.map_map]
  simp only [Function.comp, Equiv.apply_symm_apply, multisetSumset, Multiset.bind_map]
  rw [← Finset.univ_product_univ, Finset.product_val]
  simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp]

lemma wf_sym {m k u e' : ℕ} (om : Odd m) (ok : Odd k) :
    (Finset.univ.val.map fun j => 2 * (e' : ℤ) - centredTensorWeight m k u e' j) = Finset.univ.val.map (centredTensorWeight m k u e') := by
  let ρ : Equiv.Perm (Fin (m ^ 1 * k)) := (pf m k).trans
    ((Equiv.prodCongr Fin.revPerm Fin.revPerm).trans (pf m k).symm)
  conv_rhs => rw [← Multiset.map_univ_val_equiv ρ, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have h1 := hf2 om
  have h2 := hf2 ok
  have a1 := (pf m k j).1.2
  have a2 := (pf m k j).2.2
  simp only [Function.comp, centredTensorWeight, ρ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Prod.map, Fin.revPerm_apply, Fin.val_rev]
  generalize hf m = x at *
  generalize hf k = y at *
  push_cast [Nat.cast_sub (show (pf m k j).1.val + 1 ≤ m by omega), Nat.cast_sub (show (pf m k j).2.val + 1 ≤ k by omega)]
  have e1 : (m : ℤ) = 2 * x + 1 := by linarith
  have e2 : (k : ℤ) = 2 * y + 1 := by linarith
  rw [e1, e2]
  ring

lemma map_neg_eq_arithProgression {n : ℕ} (on : Odd n) (u : ℕ) :
    (Finset.univ.val.map fun i : Fin n => -((u : ℂ) * (((i : ℕ) : ℂ) - (hf n : ℤ)))) = apM n u := by
  rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map, apM, ← fin_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have h2 := hf2 on
  have := j.2
  simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev]
  generalize hf n = h at *
  have h3 : (2 : ℂ) * h = (n : ℂ) - 1 := by exact_mod_cast h2
  push_cast [Nat.cast_sub (show j.val + 1 ≤ n by omega)]
  linear_combination ((u : ℂ) / 2) * h3

lemma wf_tile {m k u e' : ℕ} (om : Odd m) (ok : Odd k) :
    (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k u e' j : ℤ) : ℂ)) = multisetSumset (apM m u) (apM k m) := by
  rw [← map_neg_eq_arithProgression om, ← map_neg_eq_arithProgression ok, ← map_add_prod_eq_sumset]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [centredTensorWeight]
  push_cast
  ring

lemma tile_all (m m' k : ℕ) : multisetSumset (multisetSumset (apM m (m * k)) (apM m' (m ^ 2 * k))) (multisetSumset (apM m 1) (apM k m)) =
    apM (m * m' * (m ^ 1 * k)) 1 := by
  have a := ke.sumset_arithProgression_mul m k 1
  have b := ke.sumset_arithProgression_mul (m * k) m 1
  have c := ke.sumset_arithProgression_mul (m * k * m) m' 1
  simp only [one_mul] at a b c
  rw [show m * m' * (m ^ 1 * k) = m * k * m * m' by ring, ← c, ← b, ← a,
    show m * k * m = m ^ 2 * k by ring, ke.multisetSumset_comm₃ (apM m (m * k)) (apM m' _),
    ke.multisetSumset_assoc, ke.multisetSumset_comm₃ (apM m' _), ke.multisetSumset_comm₃ _ (apM m (m * k)), ke.multisetSumset_comm₃ (multisetSumset _ _)]

lemma wf_ht {l : ℕ} [Fact l.Prime] {m k u e' : ℕ} {a : Fin m → ℤ} {τ : Qb →+* Ql l}
    (h : Finset.univ.val.map a = hodgeTateArithProgression l m u τ) :
    (Finset.univ.val.map fun j => a (pf m k j).1 + (((e' : ℤ) - hf m) + m * (((pf m k j).2 : ℕ) - hf k))) =
      Finset.univ.val.map (centredTensorWeight m k u e') := by
  have h' : Finset.univ.val.map a = Finset.univ.val.map fun i : Fin m => (hf m - u * hf m) + u * (i : ℕ) := by
    rw [h, hodgeTateArithProgression, ← fin_map]
  have e : (Finset.univ.val.map (centredTensorWeight m k u e')) = Finset.univ.val.map fun j =>
      (fun i : Fin m => (hf m - u * hf m) + u * (i : ℕ)) (pf m k j).1 +
        (fun i : Fin k => ((e' : ℤ) - hf m) + m * ((i : ℕ) - hf k)) (pf m k j).2 := by
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [centredTensorWeight]
    ring
  rw [e]
  refine (map_add_prod_eq_sumset a fun i : Fin k => ((e' : ℤ) - hf m) + m * ((i : ℕ) - hf k)).trans ?_
  rw [h']
  exact (map_add_prod_eq_sumset _ _).symm

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1
variable {l m : ℕ} [Fact l.Prime]

lemma reduction_eq_one_of_conj_eq_one {r : Rep m (Ol l)} {X : GL (Fin m) (Ol l)} {g : G} (h : red (cj X r) g = 1) : red r g = 1 := by
  have e : red (cj X r) g = Matrix.GeneralLinearGroup.map (residue (Ol l)) X * red r g *
      (Matrix.GeneralLinearGroup.map (residue (Ol l)) X)⁻¹ := by
    simp [red, cj, map_mul, map_inv]
  rw [e] at h
  have := congrArg (fun y => (Matrix.GeneralLinearGroup.map (residue (Ol l)) X)⁻¹ * y *
    Matrix.GeneralLinearGroup.map (residue (Ol l)) X) h
  simpa [mul_assoc] using this

lemma red_char {a : Fin m → G → (Ol l)ˣ} {g : G} (h : red (TensorProductLifting.dg a) g = 1) (i : Fin m) :
    Units.map (residue (Ol l)).toMonoidHom (a i g) = 1 := by
  rw [reduction_diagonal, TensorProductLifting.diagonalCharacters_eq_one_iff] at h
  exact h i

lemma red_c1_mul {a b : G → (Ol l)ˣ} {g : G} (h : Units.map (residue (Ol l)).toMonoidHom (a g) = 1) :
    red (c1 fun g => a g * b g) g = red (c1 b) g := by
  rw [reduction_diagonal, reduction_diagonal, TensorProductLifting.diagonalCharacters_eq_iff]
  intro _
  rw [map_mul, h, one_mul]

theorem chars (hSim : K.Sim) {K K₁ N : Fld} {Q : Ideal Zb} {r : Rep m (Ol l)} {u : ℕ} (le1 : K ≤ K₁)
    (fK : FiniteDimensional ℚ K) (f1 : FiniteDimensional ℚ K₁) (fN : FiniteDimensional ℚ N) (hQ : Q.IsMaximal)
    (hl : (l : Zb) ∈ Q)
    (ch : ∃ χ : Fin m → G → (Ol l)ˣ, IsRep (loc N Q) (TensorProductLifting.dg χ) ∧ PadicHodge.D.cris m l N Q (TensorProductLifting.dg χ) ∧
      simB PadicHodge.D m l N Q r (TensorProductLifting.dg χ)) (sub : loc K₁ Q ≤ Gal N) (rr : IsRep (Gal K) r)
    (dH : PadicHodge.D.dR m l K Q r (hodgeTateArithProgression l m u)) (kill : ∀ g ∈ loc K₁ Q, red r g = 1) :
    ∃ (χ : Fin m → G → (Ol l)ˣ) (a : Fin m → (Qb →+* Ql l) → ℤ), IsRep (loc K₁ Q) (TensorProductLifting.dg χ) ∧
      PadicHodge.D.cris m l K₁ Q (TensorProductLifting.dg χ) ∧ simB PadicHodge.D m l K₁ Q r (TensorProductLifting.dg χ) ∧
      (∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg χ) g = 1) ∧
      (∀ i, IsRep (loc K₁ Q) (c1 (χ i)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (χ i)) ∧
        PadicHodge.D.dR 1 l K₁ Q (c1 (χ i)) fun τ => {a i τ}) ∧
      ∀ τ, Induces τ Q → (Finset.univ.val.map fun i => a i τ) = hodgeTateArithProgression l m u τ := by
  obtain ⟨χ, x, y, z⟩ := ch
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  have Lw := Kt.L
  have t1 : LocalLiftingRing.At l K₁ Q := ⟨f1, hQ, hl⟩
  have tN : LocalLiftingRing.At l N Q := ⟨fN, hQ, hl⟩
  have tK : LocalLiftingRing.At l K Q := ⟨fK, hQ, hl⟩
  have lo : loc K₁ Q ≤ loc N Q := fun g hg => ⟨hg.1, sub hg⟩
  have r1 := x.mono lo
  have c1' := (Lw.res m l N K₁ Q _ _ tN t1 lo x r1 (.refl _ _)).1 y
  have s1 : simB PadicHodge.D m l K₁ Q r (TensorProductLifting.dg χ) := Kt.res f1 lo (.refl _ _) (.refl _ _) z
  have rK : IsRep (loc K₁ Q) r := rr.mono (loc_le.trans (Gal_anti le1))
  obtain ⟨h5a, h5b⟩ := (hSim l m m K₁ Q _ _ t1 r1 r1).2.2.2.2.1 χ rfl
  have ci := h5a.1 c1'
  have ri : ∀ i, IsRep (loc K₁ Q) (c1 (χ i)) := fun i => TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => TensorProductLifting.isRep_diagonalCharacters_iff.1 r1 i
  choose a ha using fun i => char_wt hSim t1 (ri i) (ci i)
  have dD := h5b a ha
  obtain ⟨-, -, -, -, -, h2⟩ := id s1
  obtain ⟨X, e, -, -, h, d1, d2, -⟩ := h2 hl
  have u1 := (Lw.uniq m l K₁ Q _ h _ t1 r1 d2).1 dD
  have dK := (Lw.res m l K K₁ Q r r tK t1 (loc_mono le1) (rr.mono loc_le) rK (.refl _ _)).2 _ dH
  have u2 := (Lw.uniq m l K₁ Q r h _ t1 rK d1).1 dK
  exact ⟨χ, a, r1, c1', s1, fun g hg => reduction_eq_one_of_conj_eq_one ((e g hg).trans (kill g hg)), fun i => ⟨ri i, ci i, ha i⟩,
    fun τ hτ => (u1 τ hτ).symm.trans (u2 τ hτ)⟩

theorem sim_conj {K K₁ L : Fld} {Q : Ideal Zb} {r : Rep m (Ol l)} {χ : Fin m → G → (Ol l)ˣ} {s : G}
    (le1 : K ≤ K₁) (le2 : K₁ ≤ L) (f1 : FiniteDimensional ℚ K₁) (fL : FiniteDimensional ℚ L) (hQ : Q.IsMaximal)
    (hl : (l : Zb) ∈ Q) (hs : s ∈ Gal K₁) (rr : IsRep (Gal K) r) (r1 : IsRep (loc K₁ Q) (TensorProductLifting.dg χ))
    (c1' : PadicHodge.D.cris m l K₁ Q (TensorProductLifting.dg χ)) (s1 : simB PadicHodge.D m l K₁ Q r (TensorProductLifting.dg χ))
    (rd : ∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg χ) g = 1) :
    simB PadicHodge.D m l L (s • Q) r (TensorProductLifting.dg fun i g => χ i (s⁻¹ * g * s)) ∧
      PadicHodge.D.cris m l L (s • Q) (TensorProductLifting.dg fun i g => χ i (s⁻¹ * g * s)) ∧
      ∀ g ∈ loc L (s • Q), red (TensorProductLifting.dg fun i g => χ i (s⁻¹ * g * s)) g = 1 := by
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  have hs' : ∀ g ∈ loc L (s • Q), s⁻¹ * g * s ∈ loc K₁ Q := fun g hg =>
    ⟨mem_Dec_smul.1 hg.1, (Gal K₁).mul_mem ((Gal K₁).mul_mem ((Gal K₁).inv_mem hs) (Gal_anti le2 hg.2)) hs⟩
  have t : LocalLiftingRing.At l K₁ Q := ⟨f1, hQ, hl⟩
  have t' : LocalLiftingRing.At l L (s • Q) := ⟨fL, smul_max s hQ, nat_mem_smul.2 hl⟩
  have s2 := Kt.connects_transport_of_structure s fL hs' s1
  have sK := Gal_anti le1 hs
  have i1 : Iso (loc L (s • Q)) (fun g => r (s⁻¹ * g * s)) r := by
    refine ⟨r s, fun g hg => ?_⟩
    have hg' : g ∈ Gal K := Gal_anti (le1.trans le2) hg.2
    have e1 := rr.1 s sK (s⁻¹ * g * s) (mul_mem (mul_mem (inv_mem sK) hg') sK)
    have e2 := rr.1 g hg' s sK
    rw [show s * (s⁻¹ * g * s) = g * s by group, e2] at e1
    rw [eq_mul_inv_iff_mul_eq]
    exact e1
  have e : (fun g => TensorProductLifting.dg χ (s⁻¹ * g * s)) = TensorProductLifting.dg fun i g => χ i (s⁻¹ * g * s) :=
    funext fun g => TensorProductLifting.diagonalCharacters_eq_iff.2 fun _ => rfl
  rw [e] at s2
  refine ⟨Kt.res fL le_rfl i1 (.refl _ _) s2, ?_, fun g hg => ?_⟩
  · have := (Kt.L.move m l K₁ L Q s t t' hs').1 _ r1 c1'
    rwa [e] at this
  · have := rd _ (hs' g hg)
    rw [reduction_diagonal, TensorProductLifting.diagonalCharacters_eq_one_iff] at this ⊢
    exact this

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1

def phi {m c k : ℕ} (e : Fin c ≃ Fin m × Fin k) (π π' : Equiv.Perm (Fin c)) : Equiv.Perm (Fin (m * c)) :=
  finProdFinEquiv.symm.trans (((Equiv.prodCongr (Equiv.refl _) (π.trans e)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _)))).trans
    ((Equiv.prodCongr (Equiv.refl _) (π'.trans e)).symm.trans finProdFinEquiv))

lemma phi_fst {m c k : ℕ} (e : Fin c ≃ Fin m × Fin k) (π π' : Equiv.Perm (Fin c)) (u : Fin (m * c)) :
    (finProdFinEquiv.symm (phi e π π' u)).1 = (e (π (finProdFinEquiv.symm u).2)).1 := by
  simp [phi, Equiv.prodCongr]

lemma phi_snd {m c k : ℕ} (e : Fin c ≃ Fin m × Fin k) (π π' : Equiv.Perm (Fin c)) (u : Fin (m * c)) :
    e (π' (finProdFinEquiv.symm (phi e π π' u)).2) =
      ((finProdFinEquiv.symm u).1, (e (π (finProdFinEquiv.symm u).2)).2) := by
  simp [phi, Equiv.prodCongr]

theorem hsA (hFl : K.Fl) (hSim : K.Sim) (hFill : H.Fill) {l m m' k e' : ℕ} [Fact l.Prime] {uB : Bool → ℕ}
    {K X : Fld} {D : Set (Ideal Zb)} (ι : Ql l ≃+* ℂ) {rB : Bool → Rep m (Ol l)} (pm : PrimeRankParameters m m' k)
    (fdK : Fd K) (dv : IsSplitPlaceSetAwayFromEll l K D) (ne : D.Nonempty) (hq : ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m])
    (kD : ∀ P ∈ D, (k : Zb) ∉ P) (rr : ∀ b, IsRep (Gal K) (rB b))
    (cb : ∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P (rB b) ∧
      PadicHodge.D.dR m l K P (rB b) (hodgeTateArithProgression l m (uB b)))
    (fX : FiniteDimensional ℚ X) (gX : GalOver ⊥ X) (KX : K ≤ X)
    (kill : ∀ b, ∀ g ∈ Gal X, red (rB b) g = 1) :
    ∃ (L M Mt L₂ : Fld) (_ : NumberField M) (σ : Fin (m ^ 1 * k) → G) (θ : Bool → G → (Ol l)ˣ)
      (W : Bool → Rep (m ^ 1 * k) (Ol l)) (χ : Bool → Cusp M (Fin 1)) (T₁ : Finset (Ideal Zb)),
      FieldTower₃ K L ∧ LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K Mt X ∧ HarrisFields _ L M Mt L₂ σ ∧ (∀ P ∈ D, loc K P ≤ Gal L) ∧
      (∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal Mt, θ true g = θ false g) ∧
      (∃ P ∈ D, ∃ g ∈ Gal (kp K), ¬ Same (kp L) P (g • P)) ∧
      (∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq K P ^ k ∧ (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal K) = m) ∧
      (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧
      (∀ b, Fil L M Mt L₂ σ ι e' (centredTensorWeight m k (uB b) e') D (θ b) (W b) (χ b) ∧ ImW L (red (W b))) ∧
      GreenbergWilesCohomology.Reps (kp L) T₁ ∧ (∀ P ∈ T₁, (l : Zb) ∈ P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) ∧
      ∀ r' : Rep m' (Ol l), IsRep (Gal K) r' → ∀ Q ∈ T₁, PadicHodge.D.cris m' l L Q r' →
        simB PadicHodge.D (m * m' * (m ^ 1 * k)) l L Q (tn (tn (rB false) r') (W true)) (tn (tn (rB true) r') (W false)) := by
  have lp : l.Prime := Fact.out
  have om : Odd m := pm.pm.odd_of_ne_two pm.m2
  have ok : Odd k := pm.pk.odd_of_ne_two pm.k2
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have : NumberField K := nf K
  choose N fN _ leN pN using fun b => exists_connects_crystalline_diagonal hFl fK (rr b) fun P h h' => (cb b P h h').1
  obtain ⟨N₀, f0, l0, n0, -⟩ := exists_normal' (fd_sup (fd_sup (fN false) (fN true)) fX)
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨K₁, t1, f1, dj1, sD, sL⟩ := enlarge2 hFl fdK fX gX' f0 n0 dv
  have le1 := le_of_fieldTower₃ t1
  have fK₁ : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  have lN : ∀ b, N b ≤ N₀ := fun b => by
    cases b
    · exact le_sup_left.trans (le_sup_left.trans l0)
    · exact le_sup_right.trans (le_sup_left.trans l0)
  have subN : ∀ b Q, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal (N b) := fun b Q h h' =>
    (sL Q h h').2.trans (Gal_anti (lN b))
  have subX : ∀ Q, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal X := fun Q h h' =>
    (sL Q h h').2.trans (Gal_anti (le_sup_right.trans l0))
  have ch : ∀ (b : Bool) (Q : Ideal Zb), ∃ (χ : Fin m → G → (Ol l)ˣ) (a : Fin m → (Qb →+* Ql l) → ℤ),
      (Q.IsMaximal ∧ (l : Zb) ∈ Q) → IsRep (loc K₁ Q) (TensorProductLifting.dg χ) ∧
      PadicHodge.D.cris m l K₁ Q (TensorProductLifting.dg χ) ∧ simB PadicHodge.D m l K₁ Q (rB b) (TensorProductLifting.dg χ) ∧
      (∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg χ) g = 1) ∧
      (∀ i, IsRep (loc K₁ Q) (c1 (χ i)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (χ i)) ∧
        PadicHodge.D.dR 1 l K₁ Q (c1 (χ i)) fun τ => {a i τ}) ∧
      ∀ τ, Induces τ Q → (Finset.univ.val.map fun i => a i τ) = hodgeTateArithProgression l m (uB b) τ := fun b Q => by
    by_cases h : Q.IsMaximal ∧ (l : Zb) ∈ Q
    · obtain ⟨χ, a, p⟩ := chars hSim le1 fK fK₁ (fN b) h.1 h.2 (pN b Q h.1 h.2) (subN b Q h.1 h.2) (rr b)
        (cb b Q h.1 h.2).2 fun g hg => kill b g (subX Q h.1 h.2 hg)
      exact ⟨χ, a, fun _ => p⟩
    · exact ⟨fun _ _ => 1, fun _ _ => 0, fun z => (h z).elim⟩
  choose x a hx using ch
  obtain ⟨T, rT, tT, cT⟩ := reps_of hFl f1.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K₁) T Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  obtain ⟨Bz, hBz⟩ : ∃ Bz : Fin k → ℤ, ∀ u, Bz u = ((e' : ℤ) - hf m) + m * ((u : ℕ) - hf k) := ⟨_, fun _ => rfl⟩
  have dv1 : IsSplitPlaceSetAwayFromEll l K₁ D := ⟨dv.max, fun P h => (sD P h).1, dv.ne, dv.fin, fun P h g hg =>
    dv.inv P h g (Gal_anti (maximalReal_mono le1) hg)⟩
  have lk1 : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P h => (sD P h).2 ▸ loc_le
  have q1 : ∀ P ∈ D, GaloisComparison.qq K₁ P = GaloisComparison.qq K P := fun P h => residueCard_eq_of_split₂ le1 (dv.max P h) (lk1 P h)
  have sim0 : ∀ Q ∈ T, ∀ b : ℤ, IsRep (loc K₁ Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K₁ Q (c1 (θe b)) (fun _ => {b}) := fun Q h b => by
    have rq : IsRep (loc K₁ Q) (rB true) := (rr true).mono (loc_le.trans (Gal_anti le1))
    exact (hSim l m m K₁ Q _ _ ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ rq rq).2.2.2.2.2.1 b (θe b) (hθ b)
  obtain ⟨L, M, Mt, L₂, _, σ, θ, W, χ, tL, -, dj2, dj3, har, sLL, hW1, hθ1, -, rich, hD, hred, hb⟩ :=
    hFill l m k 1 e' true K₁ (X ⊔ K₁) ι D ∅ T (fun b => centredTensorWeight m k (uB b) e')
      (fun b Q j τ => a b Q (pf m k j).1 τ + Bz (pf m k j).2)
      (fun b Q j g => x b Q (pf m k j).1 g * θe (Bz (pf m k j).2) g) pm.pm pm.m2 (.inr pm.pk) ok pm.km
      (by norm_num) (fun _ => rfl) f1 (fd_sup fX inferInstance)
      (galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right)) dv1
      (fun Q h => by rw [q1 Q h]; exact hq Q h) kD ne ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
      (by simp) rT hout (fun Q h => (sL Q (tT Q h).1 (tT Q h).2).1) (fun b => wf_sym om ok)
      (fun b Q h τ hτ => by
        simp only [hBz]
        exact wf_ht ((hx b Q (tT Q h)).2.2.2.2.2 τ hτ))
      (fun b Q h j => by
        obtain ⟨-, -, -, rd, ci, -⟩ := hx b Q (tT Q h)
        obtain ⟨-, -, -, rd', -, -⟩ := hx true Q (tT Q h)
        obtain ⟨c1, c2, c3⟩ := ci (pf m k j).1
        obtain ⟨d1, d2, d3⟩ := sim0 Q h (Bz (pf m k j).2)
        obtain ⟨e1, e2, e3⟩ := c1_mul hSim ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ c1 d1 c2 d2 c3 d3
        refine ⟨e1, e2, e3, fun g hg => ?_⟩
        have hg' : g ∈ loc K₁ Q := ⟨Ine_le_Dec Q hg.1, hg.2⟩
        rw [red_c1_mul (red_char (rd g hg') _), red_c1_mul (red_char (rd' g hg') _)])
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have le2 := le_of_fieldTower₃ tL
  have leL := le1.trans le2
  obtain ⟨T₁, r₁, t₁, c₁⟩ := reps_of hFl har.fdL.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  refine ⟨L, M, Mt, L₂, ‹_›, σ, θ, W, χ, T₁, t1.trans tL, disj_trans dj1 (disj_mono dj2 le_sup_left),
    disj_trans dj1 (disj_mono dj3 le_sup_left), har, fun P h => (sD P h).2 ▸ sLL P (.inl h), hθ1, ?_, ?_, hred,
    fun b => ⟨(hb b).1, (hb b).2.1⟩, r₁, fun P h => (t₁ P h).2.1, ?_,
    fun P h h' => spl_mono f1.1 har.fdL.1 le2 (sL P h h').1, ?_⟩
  · obtain ⟨P, h, g, hg, n⟩ := rich
    exact ⟨P, h, g, Gal_anti (maximalReal_mono le1) hg, n⟩
  · intro P h
    obtain ⟨a', b⟩ := hD P h
    rw [q1 P h] at a'
    rw [inertia_inf_gal_eq_of_decomposition_le le1 (lk1 P h)] at b
    simpa using And.intro a' b
  · intro P hm hl
    obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out (cT P ⟨hm, hl⟩)
    by_cases hgK : g ∈ Gal K₁
    · obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ ⟨hm, hl, Q, hQ, g, hgK, rfl⟩)
      exact ⟨P', h', t, ht, e⟩
    · obtain ⟨c, hc⟩ := exists_conj
      have cL : c ∈ Gal (kp L) := kb.conj_mem hc
      have cg : c * g ∈ Gal K₁ := f1.1.two c (kb.conj_mem hc) g hg (f1.1.cx c hc) hgK
      have hS : (c * g) • Q ∈ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q} :=
        ⟨smul_max _ (tT Q hQ).1, nat_mem_smul.2 (tT Q hQ).2, Q, hQ, _, cg, rfl⟩
      obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ hS)
      refine ⟨P', h', c⁻¹ * t, mul_mem (inv_mem cL) ht, ?_⟩
      rw [mul_smul, ← e, ← mul_smul]
      simp
  · intro r' rr' Q₁ hQ₁ cr'
    obtain ⟨mQ, lQ, Q, hQ, s, hs, rfl⟩ := t₁ Q₁ hQ₁
    obtain ⟨mQ₀, lQ₀⟩ := tT Q hQ
    obtain ⟨α, π₁, d1, e1⟩ := (hb true).2.2 Q hQ s hs
    obtain ⟨α', π₂, d2, e2⟩ := (hb false).2.2 Q hQ s hs
    obtain ⟨r0, c0, s0, rd0, -, -⟩ := hx false Q ⟨mQ₀, lQ₀⟩
    obtain ⟨r1, c1, s1, rd1, -, -⟩ := hx true Q ⟨mQ₀, lQ₀⟩
    obtain ⟨sa, ca, ra'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr false) r0 c0 s0 rd0
    obtain ⟨sb, -, rb'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr true) r1 c1 s1 rd1
    have iL : ∀ {n : ℕ} {ρ : Rep n (Ol l)}, IsRep (Gal K) ρ → IsRep (loc L (s • Q)) ρ := fun h =>
      h.mono (loc_le.trans (Gal_anti leL))
    refine sim_at hSim ⟨fLd, mQ, lQ⟩ (iL (rr false)) (iL (rr true)) (iL rr') ((hb true).1.rep.mono loc_le)
      ((hb false).1.rep.mono loc_le) sa sb ca cr' ((hb true).1.ell _ mQ lQ).2.1 ((hb false).1.ell _ mQ lQ).2.1
      d1 d2 (hW1 rfl _ mQ lQ true) (hW1 rfl _ mQ lQ false) ra' rb' (phi (pf m k) π₁ π₂) fun u g hg => ?_
    rw [e1 _ g hg, e2 _ g hg]
    simp only [phi_fst, phi_snd]
    exact mul_left_comm _ _ _

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

def SplitsCompletelyPrime (N : Fld) (t : ℕ) : Prop := t.Prime ∧ ∀ P : Ideal Zb, P.IsMaximal → (t : Zb) ∈ P → Dec P ≤ Gal N

theorem exists_lt_splitsCompletelyPrime {N : Fld} (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N) (b : ℕ) :
    ∃ t, b < t ∧ SplitsCompletelyPrime N t ∧ ∃ P : Ideal Zb, P.IsMaximal ∧ (t : Zb) ∈ P := by
  obtain ⟨P, hP, hB, hI, φ, hφ, hφN⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ N fN gN 1 (Gal_bot 1)
    ((Finset.range (b + 1)).filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  haveI := hP
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have hb : b < p := by
    by_contra h
    exact hB p (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩) hpP
  have hI' : Ine P ≤ Gal N := fun g hg => hI ⟨hg, Gal_bot g⟩
  have φN : φ ∈ Gal N := by simpa using inv_mem hφN
  have hD := AutomorphyLiftingStatement.dec_le fN hP hI' hφ φN
  refine ⟨p, hb, ⟨hp, fun P' hP' hpP' x hx => ?_⟩, P, hP, hpP⟩
  obtain ⟨g, rfl⟩ := AutomorphyLiftingStatement.same_bot hp hP hP' hpP hpP'
  have := hD (mem_Dec_smul.1 hx)
  simpa [mul_assoc] using gN.2 g (Gal_bot g) _ this

theorem qq_modEq_one_of_loc_le_gal_cyc {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) {n : ℕ} (hn : (n : Zb) ∉ P)
    (h : loc F P ≤ Gal (cyc n)) : GaloisComparison.qq F P ≡ 1 [MOD n] := by
  haveI := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have φc : φ ∈ Gal (cyc n) := h ⟨frob_Dec hφ, hφ.1⟩
  have n0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  haveI : NeZero n := ⟨n0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  let y : Zb := ⟨ζ, hζ.isIntegral (Nat.pos_of_ne_zero n0)⟩
  have yn : y ^ n = 1 := RingOfIntegers.ext (by exact hζ.pow_eq_one)
  have yP : y ∉ P := fun a => hP.ne_top (by
    rw [Ideal.eq_top_iff_one, ← yn]; exact P.pow_mem_of_mem a _ (Nat.pos_of_ne_zero n0))
  have fy : φ • y = y := RingOfIntegers.ext (mem_Gal_cyc.1 φc ζ hζ.pow_eq_one)
  have q2 := GaloisComparison.two_le_residueCard₄ (k := F) inferInstance hP
  have hd := hφ.2 y
  rw [fy] at hd
  have key : y ^ GaloisComparison.qq F P = y := kummer_eq hn yP
    (by rw [← pow_mul, mul_comm, pow_mul, yn, one_pow]) (by
      have := P.neg_mem_iff.2 hd
      simpa [GaloisComparison.qq] using this)
  have e1 : ζ ^ GaloisComparison.qq F P = ζ := congrArg (fun x : Zb => (x : Qb)) key
  have e2 : ζ ^ (GaloisComparison.qq F P - 1) = 1 := by
    have z0 : ζ ≠ 0 := hζ.ne_zero n0
    have : ζ ^ (GaloisComparison.qq F P - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, e1]
    exact mul_right_cancel₀ z0 this
  exact ((Nat.modEq_iff_dvd' (by omega)).2 (hζ.dvd_of_pow_eq_one _ e2)).symm

theorem qq_eq_of_dec_le_gal {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) {q : ℕ} (hq : q.Prime)
    (hqP : (q : Zb) ∈ P) (h : Dec P ≤ Gal F) : GaloisComparison.qq F P = q := by
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  rw [mh1.residueCard_eq_of_split₂ bot_le hP (fun g hg => h hg.1)]
  exact AutomorphyLiftingStatement.card_bot hq hP hqP

theorem residueCard_smul₂ {K : Fld} (hK : CM (kp K) K) {g : G} (hg : g ∈ Gal (kp K)) (P : Ideal Zb) :
    GaloisComparison.qq K (g • P) = GaloisComparison.qq K P :=
  AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq (fun x => ⟨fun h => mh1.conj_mem_gal_of_cm_kp hK hg h, fun h => by
    simpa [mul_assoc] using mh1.conj_mem_gal_of_cm_kp hK (inv_mem hg) h⟩) P

theorem modEq_one_of_splitsCompletelyPrime {N : Fld} {t n : ℕ} (hs : SplitsCompletelyPrime N t) {P : Ideal Zb} (hP : P.IsMaximal) (htP : (t : Zb) ∈ P)
    (hc : AutomorphyLiftingStatement.cyc n ≤ N) (hn : (n : Zb) ∉ P) : t ≡ 1 [MOD n] := by
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have := qq_modEq_one_of_loc_le_gal_cyc (F := ⊥) hP hn fun g hg => Gal_anti hc (hs.2 P hP htP hg.1)
  rwa [qq_eq_of_dec_le_gal hP hs.1 htP (fun g _ => Gal_bot g)] at this

theorem tameType_of_tame {K : Fld} {P : Ideal Zb} {t : ℕ} {θ : G → ℂˣ} (hK : Dec P ≤ Gal K) (ht : t.Prime)
    (h : Tame P t θ) : Tm K P t θ := by
  haveI := Fact.mk ht
  obtain ⟨h1, h2, ⟨g, hg, hne⟩, N, fN, hN⟩ := h
  exact ⟨fun a ha b hb => h1 a ha.1 b hb.1, ⟨N, fN, fun x hx hxN => hN x ⟨hx.1, hxN⟩⟩,
    fun x _ => h2 x, g, ⟨hg, hK (Ine_le_Dec P hg)⟩, orderOf_eq_prime (h2 g) hne⟩

section irr
variable {A : Type} [Field A] {n : ℕ} {H H' : Subgroup G} {r r' r'' : Rep n A}

theorem irr_mono (h : H ≤ H') (hr : Irr H r) : Irr H' r :=
  fun V hV => hr V fun g hg v hv => hV g (h hg) v hv

theorem iso_symm {B : Type} [CommRing B] {r r' : Rep n B} (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

theorem iso_trans {B : Type} [CommRing B] {r r' r'' : Rep n B} (h : Iso H r r') (h' : Iso H r' r'') :
    Iso H r r'' := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := h'
  exact ⟨Y * X, fun g hg => by rw [hY g hg, hX g hg]; group⟩

theorem irr_iso (hi : Iso H r r') (hr : Irr H r) : Irr H r' := by
  obtain ⟨X, hX⟩ := hi
  have XXi : X.val * (X⁻¹ : GL (Fin n) A).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have key : ∀ v, X.val *ᵥ ((X⁻¹ : GL (Fin n) A).val *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, XXi, Matrix.one_mulVec]
  intro V hV
  rcases hr (V.comap (Matrix.mulVecLin X.val)) (fun g hg v hv => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
    have e : X.val *ᵥ ((r g).val *ᵥ v) = (r' g).val *ᵥ (X.val *ᵥ v) := by
      rw [hX g hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.val_mul, Units.val_mul,
        Matrix.mul_assoc, Matrix.mul_assoc,
        show (X⁻¹ : GL (Fin n) A).val * X.val = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one],
        Matrix.mul_one]
    rw [e]; exact hV g hg _ hv) with h | h
  · left
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have : (X⁻¹ : GL (Fin n) A).val *ᵥ v ∈ V.comap (Matrix.mulVecLin X.val) := by
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, key]; exact hv
    rw [h, Submodule.mem_bot] at this
    rw [← key v, this, Matrix.mulVec_zero]
  · right
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have : (X⁻¹ : GL (Fin n) A).val *ᵥ v ∈ V.comap (Matrix.mulVecLin X.val) := by rw [h]; trivial
    simpa [Submodule.mem_comap, Matrix.mulVecLin_apply, key] using this
end irr

variable {l : ℕ} [Fact l.Prime]

theorem reduction_conj₃ (X : GL (Fin n) (Ol l)) (r : Rep n (Ol l)) (g : G) :
    red (cj X r) g = Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) X * red r g *
      (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) X)⁻¹ := by
  simp [red, cj, map_mul, map_inv]

def CongruentForms {K : Fld} [NumberField K] {n : ℕ} (ι : Ql l ≃+* ℂ) (π π' : Cusp K (Fin n)) : Prop :=
  ∃ r r' : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) r ∧ IsAttachedIntegerExponent π' ι (hf n) r' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) ∧
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r') ∧ Iso (Gal K) (red r) (red r')

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

structure Hy : Prop where
  up : K.Up
  lo : K.Lo
  fl : K.Fl
  att : K.At
  baseChangeSupercuspidal : K.BaseChangeSupercuspidalSplit
  gt : K.InertialTypeCompatibility
  lg : K.WeakTensorLocalConsequences
  tyirr : K.TypeIrreducibleModEll
  gal : GaloisRepresentationAtSplitPlace
  p92 : H.ResidualImageDichotomy
  irreducibilityInput : H.IrreducibleOverCyclotomic
  elt : H.FrobeniusPlaceWithCharpoly
  htw : M.Htw
  kw : M.Kw
  move : M.Move
  pbc : M.Pbc
  firstAuxHypothesis : M.TensorPropertyAutInvariant
  secondAuxHypothesis : M.Pde
  link : M.Link
  cor : PrimeRankTameTypeExistence

variable {l : ℕ} [Fact l.Prime]

theorem sc_D {K : Fld} [NumberField K] {n u l₀ : ℕ} {π : Cusp K (Fin n)} {D : Set (Ideal Zb)} (hy : Hy)
    (fm : IsTypedIwahoriForm π u l₀ D ∅) (n0 : 0 < n) : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P h => by
  obtain ⟨e, ϑ, -, -, -, t⟩ := fm.ty P h
  exact mh1.isSupercuspidalAt_of_depthZeroType hy.lo n0 fm.rg.fd fm.rg.conjSelfDual₂.1 t

theorem not_dvd {e : ℕ} (he : e.Prime) (el : e ≠ l) : ¬ l ∣ e := fun h =>
  el ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) he).1 h).symm

theorem localData_at_large_split_prime (hy : Hy) {n mm kk a : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {D : Set (Ideal Zb)}
    (hn : n.Prime) (hm : mm.Prime) (hm2 : mm ≠ 2) (hmn : mm ≤ n) (hk : kk = 1 ∨ kk.Prime) (ok : Odd kk)
    (km : kk ≠ mm) (kn : kk ≠ n) (ha : a ≤ 2) (ha2 : a = 2 → n ≠ mm) (hlk : ¬ l ∣ mm ^ a * kk) (l2 : l ≠ 2)
    (big : n.factorial * (n * (mm ^ a * kk) + 1) + 1 < l)
    (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (dg : IsDivisionPlaceSet l mm K D) (kD : ∀ P ∈ D, (kk : Zb) ∉ P) (fm : IsTypedIwahoriForm π (mm ^ a * kk) l D ∅) (att : IsAttachedIntegerExponent π ι (hf n) r)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) {P : Ideal Zb} (hPD : P ∈ D) {e : ℕ} {ϑ : G → ℂˣ} (he : e.Prime)
    (je : PrimeOrderBound n < e) (el : e ≠ l) (it : IsDepthZeroSupercuspidalType π P e ϑ) :
    TyG ι K P r e ∧ Im K (red r) ∧ ImageBigOrPrimeToEll K (red r) ∧ Irr (Gal K ⊓ Gal (cyc l)) (red r) ∧
      ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' →
        IsCrystallineWeightsInInterval (n * (mm ^ a * kk)) K P' r ∧ PadicHodge.D.dR n l K P' r (hodgeTateArithProgression l n (mm ^ a * kk)) := by
  have n0 : 0 < n := hn.pos
  have n2 : n ≠ 2 := by have := hm.two_le; have : mm ≠ 2 := hm2; omega
  have rg := fm.rg
  have hP : P.IsMaximal := dg.1.max P hPD
  have hl : (l : Zb) ∉ P := dg.1.ne P hPD
  have tyg : TyG ι K P r e := ⟨he, je, el, hP, hl, ϑ, it.1, it.2.1, it.2.2.1,
    mt2.inertialType_of_potentiallyPrincipalSeries hy.gt rg att ss dg.1 dg.2.1 (sc_D hy fm n0) hP hl it.2.2.2⟩
  have unr : UnramIn l K := fun P hP hl => (Ine_le_Dec P).trans (spl P hP hl)
  have H := hy.htw l n mm kk a K ι π r D hn hm hm2 hmn hk ok km kn ha ha2 (fun h => absurd h hlk) dg kD fm att ss
  have im : Im K (red r) := (hy.p92 l n (n * (mm ^ a * kk)) K ι r P e hn n2 inferInstance att.1 tyg).1 big unr
    fun P' hP' hl' => (H P' hP' hl').1
  obtain ⟨im0, irr, -⟩ := hy.irreducibilityInput l n K ι r P e hn n2 inferInstance att.1 tyg im
  exact ⟨tyg, im, im0, irr, fun P' hP' hl' => ⟨(H P' hP' hl').1,
    (H P' hP' hl').2 (fun h => absurd h l2) im0 irr (fun h => absurd h hlk)⟩⟩

theorem congruentForms_symm {K : Fld} [NumberField K] {n : ℕ} {ι : Ql l ≃+* ℂ} {π π' : Cusp K (Fin n)}
    (h : CongruentForms ι π π') : CongruentForms ι π' π := by
  obtain ⟨r, r', a, a', s, s', i⟩ := h
  exact ⟨r', r, a', a, s', s, iso_symm i⟩

theorem gal1 (hy : Hy) {K : Fld} [NumberField K] {n : ℕ} (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin n)}
    (rg : Rg π) (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K) {P₁ : Ideal Zb}
    (s1 : Spl K P₁) (c1 : IsSupercuspidalAt₂ π P₁) (l1 : (l : Zb) ∉ P₁) :
    ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) ∧ Cmp π ι R :=
  hy.gal l n K ι π P₁ rg (.inr fun P hP hl g hg => spl P hP hl hg.1) s1 c1 l1

theorem congruentForms_refl (hy : Hy) {K : Fld} [NumberField K] {n : ℕ} (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin n)}
    (rg : Rg π) (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K) {P₁ : Ideal Zb}
    (s1 : Spl K P₁) (c1 : IsSupercuspidalAt₂ π P₁) (l1 : (l : Zb) ∉ P₁) : CongruentForms ι π π := by
  obtain ⟨R, a, s, -⟩ := gal1 hy ι rg spl s1 c1 l1
  exact ⟨R, R, a, a, s, s, ⟨1, fun g _ => by simp⟩⟩

def KwC (hy : Hy) (n mm kk a : ℕ) : ℕ := Classical.choose (hy.kw n mm kk a)
def MvC (hy : Hy) {m m' k : ℕ} (pm : PrimeRankParameters m m' k) : ℕ := Classical.choose (hy.move m m' k pm)
def AuxiliaryPlaceConstant (hy : Hy) (m m' h : ℕ) : ℕ := Classical.choose (hy.elt m m' h)

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

section kw
variable {l : ℕ} [Fact l.Prime]

theorem kw1 (hy : Hy) {n mm kk a : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {r : Rep n (Ol l)} {D₁ : Set (Ideal Zb)} {w : Ideal Zb} {φ : G} {c : kl l} {θ : G → ℂˣ}
    (hn : n.Prime) (hm : mm.Prime) (hm2 : mm ≠ 2) (hmn : mm ≤ n) (hk : kk = 1 ∨ kk.Prime) (ok : Odd kk)
    (km : kk ≠ mm) (kn : kk ≠ n) (ha : a ≤ 2) (ha2 : a = 2 → n ≠ mm)
    (hC : KwC hy n mm kk a < l) (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (dg : IsDivisionPlaceSet l mm K D₁) (kD : ∀ P ∈ D₁, (kk : Zb) ∉ P)
    (qD : ∀ P ∈ D₁, ¬ GaloisComparison.qq K P ^ (n * mm * kk) ≡ 1 [MOD l])
    (fm : IsTypedIwahoriForm π (mm ^ a * kk) l D₁ ∅) (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (im0 : ImageBigOrPrimeToEll K (red r)) (irr : Irr (Gal K ⊓ Gal (cyc l)) (red r))
    (wm : w.IsMaximal) (wD : w ∉ D₁) (lw : (l : Zb) ∉ w) (dw : Dec w ≤ Gal K) (fr : IsFrob K w φ)
    (ow : orderOf (GaloisComparison.qq K w : ZMod l) = n) (cp : (red r φ).val.charpoly = X ^ n - Polynomial.C c)
    (tm : Tm K w l θ) :
    ∃ (π'' : Cusp K (Fin n)) (r₂ : Rep n (Ol l)), Rg π'' ∧ HasArithmeticProgressionWeights π'' (mm ^ a * kk) ∧ IsAttachedIntegerExponent π'' ι (hf n) r₂ ∧
      AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r₂) ∧ Iso (Gal K) (red r) (red r₂) ∧ IsDepthZeroSupercuspidalType π'' w l θ ∧
      (∀ P ∈ D₁, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ) ∧
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D₁ → ¬ Same (kp K) w P → Sph π'' P := by
  obtain ⟨π'', r'', rg, ap, at'', iso, ty, kp, sph⟩ := Classical.choose_spec (hy.kw n mm kk a) l K ι π r D₁ w φ c θ
    hn hm hm2 hmn hk ok km kn ha ha2 ⟨hC, spl⟩ dg kD qD fm att ss im0 irr wm wD lw dw fr ow cp tm
  obtain ⟨P₁, h₁, -⟩ := dg.1.2 |> fun _ => dg.2.1
  obtain ⟨e, ϑ, pe, -, ne, it⟩ := fm.ty P₁ h₁
  have sc := mh1.isSupercuspidalAt_of_depthZeroType hy.lo hn.pos rg.fd rg.conjSelfDual₂.1 (kp P₁ h₁ e ϑ (not_dvd pe ne) it)
  obtain ⟨R₂, a₂, s₂, -⟩ := gal1 hy ι rg spl (dg.1.spl P₁ h₁) sc (dg.1.ne P₁ h₁)
  have irr'' : Irr (Gal K) (red r'') := irr_iso (iso_symm iso) (irr_mono inf_le_left irr)
  obtain ⟨X, hX⟩ := ((hy.att l n K ι π'' (hf n) r'' hn.pos rg.conjSelfDual₂.1 at'').2.2.2.1 R₂ a₂).2.2 irr''
  have iso2 : Iso (Gal K) (red r'') (red R₂) := ⟨_, fun g hg => by
    have := reduction_conj₃ X r'' g
    simp only [red] at this ⊢
    rw [hX g hg]; exact this⟩
  exact ⟨π'', R₂, rg, ap, a₂, s₂, iso_trans (iso_symm iso) iso2, ty, kp, sph⟩

theorem mv (hy : Hy) {m m' k : ℕ} (pm : PrimeRankParameters m m' k) {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')} {D Da Db Da' Db' : Set (Ideal Zb)}
    (hC : MvC hy pm < l) (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (dg : IsDivisionPlaceSet l m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P) (qD : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * m' * k) ≡ 1 [MOD l])
    (dv : IsSplitPlaceSetAwayFromEll l K (Da ∪ Db ∪ Da' ∪ Db')) (dj : Disjoint D (Da ∪ Db ∪ Da' ∪ Db'))
    (fa : IsTypedIwahoriForm πa 1 1 (D ∪ Da) ∅) (fb : IsTypedIwahoriForm πb 1 1 (D ∪ Db) ∅) (fa' : IsTypedIwahoriForm πa' (m ^ 2 * k) 1 (D ∪ Da') ∅)
    (fb' : IsTypedIwahoriForm πb' (m ^ 2 * k) 1 (D ∪ Db') ∅)
    (ty : ∀ P ∈ D, HasLargePrimeOrderType πa l P ∧ HasLargePrimeOrderType πb l P ∧ HasLargePrimeOrderType πa' l P ∧ HasLargePrimeOrderType πb' l P)
    (c : CongruentForms ι πa πb) (c' : CongruentForms ι πa' πb') : PT πb πb' → PT πa πa' := by
  obtain ⟨ra, rb, a, b, sa, sb, i⟩ := c
  obtain ⟨ra', rb', a', b', sa', sb', i'⟩ := c'
  exact Classical.choose_spec (hy.move m m' k pm) l K ι πa πb πa' πb' ra rb ra' rb' D Da Db Da' Db' ⟨hC, spl⟩
    dg kD qD dv dj fa fb fa' fb' ty a b a' b' sa sb sa' sb' i i'

theorem unr_sph {K : Fld} [NumberField K] {n : ℕ} {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {R : Rep n (Ol l)}
    {D : Set (Ideal Zb)} (cmp : Cmp π ι R) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P)
    {P : Ideal Zb} (sp : Sph π P) (hl : (l : Zb) ∉ P) : Unram K P R := by
  obtain ⟨P', h', -, f⟩ := mh1.two_far two sp.1
  exact ((cmp.2 P sp.1 ⟨P', dv.spl _ h', sc _ h', dv.ne _ h', f⟩).1 hl).1 sp |>.1

theorem pow_eq_one_on_inertia_of_depthZeroType (hy : Hy) {K : Fld} [NumberField K] {n : ℕ} {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} {D : Set (Ideal Zb)} (rg : Rg π) (att : IsAttachedIntegerExponent π ι (hf n) R) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R))
    (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) {e : ℕ} {ϑ : G → ℂˣ} (it : IsDepthZeroSupercuspidalType π P e ϑ) (le : ¬ l ∣ e) :
    ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1 := by
  obtain ⟨-, k', -, -, -, h⟩ := ((hy.tyirr l n e K ι R P ϑ inferInstance hP (att.1.mono inf_le_right) it.1 it.2.1 it.2.2.1
    (mt2.inertialType_of_potentiallyPrincipalSeries hy.gt rg att ss dv two sc hP hl it.2.2.2)).2 le)
  exact h

end kw

def PrimesUpTo₂ (Z : ℕ) : Finset ℕ := (Finset.range (Z + 1)).filter Nat.Prime
def hh (m m' k : ℕ) : ℕ := m' * (m ^ 2 * k)
def TypeTrivialOver (E : Fld) (P : Ideal Zb) (e : ℕ) (ϑ : G → ℂˣ) : Prop :=
  GaloisComparison.qq E P ≡ 1 [MOD e] ∧ ∀ g ∈ Ine P ⊓ Gal E, ϑ g = 1

theorem off_sz {Z : ℕ} {P : Ideal Zb} (hP : P.IsMaximal) : Off (PrimesUpTo₂ Z) P ↔ ∀ p : ℕ, p.Prime → (p : Zb) ∈ P → Z < p := by
  refine ⟨fun h p hp hpP => ?_, fun h p hp hp' hpP => ?_⟩
  · by_contra z
    exact h p (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩) hp hpP
  · have := h p hp' hpP
    have := Finset.mem_range.1 (Finset.mem_filter.1 hp).1
    omega

structure Cx where
  E : Fld
  nE : NumberField E
  N : Fld
  Z : ℕ
  P0 : Ideal Zb
  s : ℕ
  s' : ℕ

attribute [instance] Cx.nE

def CongruenceChainConstant (hy : Hy) {m : ℕ} (E : Fld) [NumberField E] (h1 : m.Prime) (h2 : m ≠ 2) (h3 : Fd E) : ℕ :=
  Classical.choose (hy.cor m E h1 h2 h3)

end mk2
end PolarisedDeformation
end
end
