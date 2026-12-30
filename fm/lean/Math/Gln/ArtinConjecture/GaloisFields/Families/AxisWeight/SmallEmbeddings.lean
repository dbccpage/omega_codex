import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.Statements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.CoordinateImage
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.InfiniteOrderQuotients

set_option autoImplicit false
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.EmbeddingWeightRotation

open ArtinGaloisProofs.F10_two (mem_sup gal_anti cc_one omega_one complexConj_notMem_gal E_two)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem complexConj_mem_gal_Mt {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal A.Mt :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 (A.real c hc)

theorem mem_gal_kF_iff_mem_and_mem {g : AbsGaloisRat} : g ∈ Gal D.kF ↔ g ∈ Gal B.E ∧ g ∈ Gal D.F := mem_sup

theorem mem_G {g : AbsGaloisRat} : g ∈ Gal (D.kF ⊔ A.M) ↔ g ∈ Gal B.E ∧ g ∈ Gal D.F ∧ A.cc g = 0 := by
  rw [mem_sup, mem_gal_kF_iff_mem_and_mem, A.hM g]
  tauto

theorem cc_mul_inv {c g : AbsGaloisRat} (hc : c ∈ Gal D.F) (hg : g ∈ Gal D.F) (c0 : A.cc c = 0) (g0 : A.cc g = 0) :
    A.cc (c * g * c⁻¹) = 0 := by
  have h1 := A.cocyc c hc c⁻¹ (inv_mem hc)
  rw [mul_inv_cancel, cc_one A, c0, zero_add] at h1
  rw [A.cocyc _ (mul_mem hc hg) _ (inv_mem hc), A.cocyc _ hc _ hg, c0, g0, A.ωmul _ hc _ hg]
  push_cast
  linear_combination -(A.ω g : ZMod B.p) * h1

theorem conj_E {c g : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hg : g ∈ Gal B.E) : c * g * c⁻¹ ∈ Gal B.E := by
  rcases E_two hc (c * g * c⁻¹) with h | h
  · exact h
  · refine absurd ?_ (complexConj_notMem_gal (B := B) hc)
    have := mul_mem ((Gal B.E).inv_mem h) hg
    rwa [show (c⁻¹ * (c * g * c⁻¹))⁻¹ * g = c by group] at this

theorem conj_G {c g : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hg : g ∈ Gal (D.kF ⊔ A.M)) : c * g * c⁻¹ ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨hcF, hcc, -⟩ := (A.hMt c).1 (complexConj_mem_gal_Mt A hc)
  obtain ⟨hE, hF, h0⟩ := (mem_G A).1 hg
  exact (mem_G A).2 ⟨conj_E hc hE, mul_mem (mul_mem hcF hF) (inv_mem hcF), cc_mul_inv A hcF hF hcc h0⟩

theorem cc_inv_mul {s g : AbsGaloisRat} (hs : s ∈ Gal D.F) (hg : g ∈ Gal D.F) (e : A.cc s = A.cc g) :
    A.cc (s⁻¹ * g) = 0 := by
  have h1 := A.cocyc s⁻¹ (inv_mem hs) s hs
  rw [inv_mul_cancel, cc_one A] at h1
  rw [A.cocyc _ (inv_mem hs) _ hg, ← e]
  exact h1.symm

theorem cc_quot {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : A.c0⁻¹ * c ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨hcF, hcc, -⟩ := (A.hMt c).1 (complexConj_mem_gal_Mt A hc)
  obtain ⟨h0F, h0c, -⟩ := (A.hMt A.c0).1 (complexConj_mem_gal_Mt A A.hc0)
  refine (mem_G A).2 ⟨?_, mul_mem (inv_mem h0F) hcF, cc_inv_mul A h0F hcF (h0c.trans hcc.symm)⟩
  rcases E_two (B := B) A.hc0 c with h | h
  · exact absurd h (complexConj_notMem_gal (B := B) hc)
  · exact h

theorem a_conj {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) :
    A.a (c * g * c⁻¹) = -A.a g := by
  have hh := cc_quot A hc
  set h := A.c0⁻¹ * c with hdef
  have hhg := mul_mem hh hg
  rw [show c * g * c⁻¹ = A.c0 * (h * g * h⁻¹) * A.c0⁻¹ by rw [hdef]; group,
    A.isW.inv _ (mul_mem hhg (inv_mem hh)), A.isW.hom _ hhg _ (inv_mem hh), A.isW.hom _ hh _ hg]
  have h1 := A.isW.hom _ hh _ (inv_mem hh)
  have h2 := A.isW.hom _ (one_mem _) _ (one_mem (Gal (D.kF ⊔ A.M)))
  rw [one_mul] at h2
  rw [mul_inv_cancel] at h1
  have h3 : A.a 1 = 0 := left_eq_add.1 h2
  rw [h3] at h1
  rw [show A.a h + A.a g + A.a h⁻¹ = A.a g + (A.a h + A.a h⁻¹) by abel, ← h1, add_zero]

theorem w_comp {j : Qb →+* Ql B.p} (hj : ∀ x ∈ B.E, j x = B.jp x) {h : AbsGaloisRat} (hh : h ∈ Gal (D.kF ⊔ A.M)) :
    A.w (j.comp (h : Qb →+* Qb)) = A.w j := by
  have := ArtinGaloisProofs.InertiaFiniteIndex.fd_G A
  have hw : ∀ s ∈ Gal B.E, ArtinGaloisProofs.F8E_8a.HasHodgeTateWeight₂ (fun γ => (A.ψ (s⁻¹ * DworkFamily.St.res j γ * s)).val 0 0)
      (-(A.w (j.comp (s : Qb →+* Qb)))) := fun s hs => by
    refine ArtinGaloisProofs.F8E_8a.wt_conj (k := D.kF ⊔ A.M) (ψ := A.ψ) j s fun P hP hi => ⟨(A.crys P hP _ hi).1, ?_⟩
    exact A.ht P hP _ hi (fun x hx => by
      show j (s x) = B.jp x
      rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hs x hx, hj x hx]) 1
  refine neg_inj.1 (ArtinGaloisProofs.F8E_8a.HasHodgeTateWeight₂.unique (hw h ((mem_G A).1 hh).1) (hw 1 (one_mem _))
    (ArtinGaloisProofs.F8E_8a.res_open j (D.kF ⊔ A.M)) (fun γ hγ => ?_) fun γ _ => ArtinGaloisProofs.F8E_8a.ps_ne A _)
  have hu : DworkFamily.St.res j γ ∈ Gal (D.kF ⊔ A.M) := hγ
  have hi := inv_mem hh
  show ArtinGaloisProofs.F8E_8a.ps A _ = ArtinGaloisProofs.F8E_8a.ps A _
  rw [ArtinGaloisProofs.F8E_8a.ps_mul A (mul_mem hi hu) hh, ArtinGaloisProofs.F8E_8a.ps_mul A hi hu, inv_one, one_mul, mul_one,
    mul_right_comm, ← ArtinGaloisProofs.F8E_8a.ps_mul A hi hh, inv_mul_cancel]
  have h1 := ArtinGaloisProofs.F8E_8a.ps_mul A (one_mem (Gal (D.kF ⊔ A.M))) (one_mem (Gal (D.kF ⊔ A.M)))
  rw [one_mul] at h1
  rw [mul_left_cancel₀ (ArtinGaloisProofs.F8E_8a.ps_ne A 1) ((mul_one _).trans h1).symm, one_mul]

def Small (τ : Qb →+* Ql B.p) : Prop := ∃ P, DworkFamily.St.Ind τ P ∧ LieOverSamePlace A.Gv P A.Pv

theorem ind_smul {σ : Qb →+* Ql B.p} {P : Ideal Zb} (hi : DworkFamily.St.Ind σ P) (s : AbsGaloisRat) :
    DworkFamily.St.Ind (σ.comp (s : Qb →+* Qb)) (s⁻¹ • P) := fun x => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  exact hi (s • x)

theorem small_comp {τ : Qb →+* Ql B.p} {h : AbsGaloisRat} (hh : h ∈ Gal (D.kF ⊔ A.M)) :
    Small A (τ.comp (h : Qb →+* Qb)) ↔ Small A τ := by
  have key : ∀ (σ : Qb →+* Ql B.p) (s : AbsGaloisRat), s ∈ Gal (D.kF ⊔ A.M) → Small A σ →
      Small A (σ.comp (s : Qb →+* Qb)) := fun σ s hs ⟨P, hi, hP⟩ =>
    ⟨s⁻¹ • P, ind_smul hi s, (ArtinGaloisProofs.F10_two.smul_same (gal_anti A.hGv.2 (inv_mem hs)) P).trans hP⟩
  refine ⟨fun H => ?_, key τ h hh⟩
  have e : (τ.comp (h : Qb →+* Qb)).comp ((h⁻¹ : AbsGaloisRat) : Qb →+* Qb) = τ :=
    RingHom.ext fun x => congrArg τ (h.apply_symm_apply x)
  exact e ▸ key _ _ (inv_mem hh) H

def cw (m : (D.F →+* Ql B.p) → ℕ) (τ : Qb →+* Ql B.p) : ℤ :=
  A.w τ - (if Small A τ then (m (τ.comp (algebraMap D.F Qb)) : ℤ) else 0)

theorem cw_comp_eq_of_mem_gal (m : (D.F →+* Ql B.p) → ℕ) {j : Qb →+* Ql B.p} (hj : ∀ x ∈ B.E, j x = B.jp x) {h : AbsGaloisRat}
    (hh : h ∈ Gal (D.kF ⊔ A.M)) : cw A m (j.comp (h : Qb →+* Qb)) = cw A m j := by
  have eF : (j.comp (h : Qb →+* Qb)).comp (algebraMap D.F Qb) = j.comp (algebraMap D.F Qb) :=
    RingHom.ext fun x => congrArg j ((IntermediateField.mem_fixingSubgroup_iff _ _).1 ((mem_G A).1 hh).2.1 _ x.2)
  unfold cw
  rw [w_comp A hj hh, eF, if_congr (small_comp A hh) rfl rfl]

theorem t_E (a : Fin B.p) (x : Qb) (hx : x ∈ B.E) : B.jp (A.t a x) = B.jp x :=
  congrArg B.jp ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (A.cos.1 a) x (D.hEK hx))

theorem cw_comp_t_injective (m : (D.F →+* Ql B.p) → ℕ) :
    Function.Injective fun a : Fin B.p => cw A m (B.jp.comp (A.t a : Qb →+* Qb)) := by
  set W := fun a : Fin B.p => A.w (B.jp.comp (A.t a : Qb →+* Qb)) with hW
  have hκ : (B.κ : ℤ) ≠ 0 := by have := B.hκ; omega
  have nd : (ArtinGalois.Data.stepWeights B.b B.κ).Nodup :=
    Multiset.Nodup.map (fun a b e => mul_right_cancel₀ hκ e) (Finset.nodup _)
  rw [← A.dist B.jp fun _ _ => rfl] at nd
  have inj : ∀ a a', W a = W a' → a = a' := fun a a' e =>
    Multiset.inj_on_of_nodup_map nd a (Finset.mem_univ_val _) a' (Finset.mem_univ_val _) e
  have low : ∀ a, -(B.b * B.κ : ℤ) ≤ W a := fun a => by
    have h : W a ∈ ArtinGalois.Data.stepWeights B.b B.κ := by
      rw [← A.dist B.jp fun _ _ => rfl]
      exact Multiset.mem_map.2 ⟨a, Finset.mem_univ_val _, rfl⟩
    obtain ⟨i, hi, e⟩ := Multiset.mem_map.1 h
    have := (Finset.mem_Icc.1 (show i ∈ Finset.Icc (-(B.b : ℤ)) B.b from hi)).1
    rw [← e]
    nlinarith
  have least : ∀ a, Small A (B.jp.comp (A.t a : Qb →+* Qb)) → W a = -(B.b * B.κ : ℤ) :=
    fun a ⟨P, hi, hP⟩ => A.least _ P hi hP
  intro a a' e
  simp only [cw] at e
  change W a - _ = W a' - _ at e
  apply inj
  by_cases ha : Small A (B.jp.comp (A.t a : Qb →+* Qb)) <;>
    by_cases ha' : Small A (B.jp.comp (A.t a' : Qb →+* Qb))
  · rw [least a ha, least a' ha']
  all_goals simp only [ha, ha', if_true, if_false] at e
  · have := least a ha; have := low a'; omega
  · have := least a' ha'; have := low a; omega
  · omega

theorem exists_rep {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) : ∃ a, A.cc (A.t a) = A.cc g ∧ (A.t a)⁻¹ * g ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨k, hk, hkc, -⟩ := A.onto (A.cc g) 1 (Or.inl rfl)
  obtain ⟨a, ha⟩ := A.cos.2.2 k hk
  have htF := gal_anti D.hFK (A.cos.1 a)
  obtain ⟨hkF, h0⟩ := (A.hM _).1 (mem_sup.1 ha).2
  have hc : A.cc (A.t a) = A.cc g := by
    rw [← hkc]
    conv_rhs => rw [show k = A.t a * ((A.t a)⁻¹ * k) by group, A.cocyc _ htF _ hkF, h0, mul_zero, add_zero]
  obtain ⟨hgE, hgF⟩ := mem_gal_kF_iff_mem_and_mem.1 hg
  exact ⟨a, hc, (mem_G A).2 ⟨mul_mem (inv_mem (gal_anti D.hEK (A.cos.1 a))) hgE,
    mul_mem (inv_mem htF) hgF, cc_inv_mul A htF hgF hc⟩⟩

theorem rot (m : (D.F →+* Ql B.p) → ℕ) {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hne : A.cc g ≠ 0) :
    cw A m (B.jp.comp (g : Qb →+* Qb)) ≠ cw A m B.jp := by
  obtain ⟨a, ha, hh⟩ := exists_rep A hg
  obtain ⟨b, hb, hk⟩ := exists_rep A (one_mem (Gal D.kF))
  have key : ∀ (a : Fin B.p) (g : AbsGaloisRat), (A.t a)⁻¹ * g ∈ Gal (D.kF ⊔ A.M) →
      cw A m (B.jp.comp (g : Qb →+* Qb)) = cw A m (B.jp.comp (A.t a : Qb →+* Qb)) := fun a g h => by
    have e : B.jp.comp (g : Qb →+* Qb) =
        (B.jp.comp (A.t a : Qb →+* Qb)).comp (((A.t a)⁻¹ * g : AbsGaloisRat) : Qb →+* Qb) :=
      RingHom.ext fun x => congrArg B.jp ((A.t a).apply_symm_apply (g x)).symm
    rw [e, cw_comp_eq_of_mem_gal A m (fun x hx => t_E A a x hx) h]
  intro e
  have e1 : B.jp.comp ((1 : AbsGaloisRat) : Qb →+* Qb) = B.jp := RingHom.ext fun _ => rfl
  rw [key a g hh] at e
  replace e := e.trans (((congrArg (cw A m) e1).symm.trans (key b 1 hk)))
  apply hne
  rw [← ha, cw_comp_t_injective A m e, hb, cc_one A]

end ArtinGaloisProofs.EmbeddingWeightRotation

theorem ArtinGalois.Fam.CharacterHodgeTateWeights.complexConjInvertsXi_holds : ArtinGalois.Fam.CharacterHodgeTateWeights.ComplexConjInvertsXi := by
  unfold ArtinGalois.Fam.CharacterHodgeTateWeights.ComplexConjInvertsXi
  intro B D A c hc g hg
  exact ⟨ArtinGaloisProofs.EmbeddingWeightRotation.conj_G A hc hg, ArtinGaloisProofs.EmbeddingWeightRotation.a_conj A hc hg⟩

theorem ArtinGalois.Fam.CharacterHodgeTateWeights.rotationMovesCorrectedWeights_holds : ArtinGalois.Fam.CharacterHodgeTateWeights.RotationMovesCorrectedWeights := by
  unfold ArtinGalois.Fam.CharacterHodgeTateWeights.RotationMovesCorrectedWeights
  intro B D A m g hg _ hne
  exact ⟨B.jp, fun _ _ => rfl, ArtinGaloisProofs.EmbeddingWeightRotation.rot A m hg hne⟩
