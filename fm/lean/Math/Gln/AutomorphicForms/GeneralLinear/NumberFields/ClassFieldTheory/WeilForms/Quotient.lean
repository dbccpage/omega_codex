import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open scoped IntermediateField

noncomputable section
namespace GeneralLinearForms.WeilForms
open Pre

namespace KernelIntersectionQuotient
variable {F : Pre} (B : F.Basic) {E : Type} [Field E] [NumberField E] {i : E →+* Qbar} {w : F.W}

def J : Subgroup F.W := ⨅ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* Qbar), F.J i
theorem mem_J : w ∈ J ↔ ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), w ∈ F.J i := by simp only [J, Subgroup.mem_iInf]
instance : IsClosed ((J : Subgroup F.W) : Set F.W) := by
  simp only [J, Subgroup.coe_iInf]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => Subgroup.isClosed_topologicalClosure _
include B
theorem normal : (J : Subgroup F.W).Normal := ⟨fun w h y => mem_J.2 fun E _ _ i => by
  simpa only [← act_mul, mul_inv_cancel, act_one, (B.2 E _).mem_J] using B.kills_conj y ((B.2 E _).mem_J.1 (mem_J.1 h E (F.act y⁻¹ i)))⟩
theorem gal_eq (h : w ∈ J) : F.gal w = 1 := AlgEquiv.ext fun x => by
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField ℚ⟮x⟯ := {}
  exact mem_H.1 ((B.2 _ _).mem_J.1 (mem_J.1 h ℚ⟮x⟯ (algebraMap _ _))).1 ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩

def quot : Pre :=
  have := normal B
  { W := F.W ⧸ J
    gal := ⟨QuotientGroup.lift _ F.gal.toMonoidHom fun _ => gal_eq B, F.gal.continuous.quotient_lift _⟩
    a i q := F.a i q.out }
def mk : F.W →ₜ* (quot B).W := have := normal B; ⟨QuotientGroup.mk' J, QuotientGroup.continuous_mk⟩
theorem onto : Function.Surjective (mk B) := QuotientGroup.mk_surjective
theorem eq {w'} : mk B w = mk B w' ↔ w⁻¹ * w' ∈ J := QuotientGroup.eq
theorem mem : mk B w ∈ (quot B).H i ↔ w ∈ F.H i := Iff.rfl
theorem a_mk (h : w ∈ F.H i) : (quot B).a i (mk B w) = F.a i w :=
  have e : mk B (Quotient.out (mk B w)) = mk B w := Quotient.out_eq _
  ((B.2 E i).eq_iff ((mem B).1 (e.symm ▸ h)) h).2 (mem_J.1 ((eq B).1 e) E i)
theorem kills : (quot B).Kills i (mk B w) ↔ w ∈ F.J i := by
  rw [(B.2 E i).mem_J]
  exact and_congr_right fun h => by rw [a_mk B h]

theorem ab : (quot B).Ab i := by
  have A := B.2 E i
  have o := onto B
  refine ⟨o.forall.2 fun w h => o.forall.2 fun w' h' => ?_, ?_, fun c => ?_, o.forall.2 fun w => ?_, o.forall.2 fun y => o.forall.2 fun w h => ?_⟩
  · rw [← map_mul, a_mk B (mul_mem h h'), a_mk B h, a_mk B h', A.mul _ h _ h']
  · let f : F.H i → (quot B).H i := ((quot B).H i : Set (quot B).W).restrictPreimage (mk B)
    have q : IsOpenQuotientMap f := (QuotientGroup.isOpenQuotientMap_mk (N := J)).restrictPreimage _
    have e : (fun w : (quot B).H i => (quot B).a i w) ∘ f = fun w : F.H i => F.a i w := funext fun w => a_mk B w.2
    exact isProperMap_of_comp_of_surj q.continuous (q.continuous_comp_iff.1 (e ▸ A.proper.continuous)) (e ▸ A.proper) q.surjective
  · obtain ⟨w, h, rfl⟩ := A.onto c
    exact ⟨_, (mem B).2 h, a_mk B h⟩
  · have : (quot B).H i = (F.H i).map (mk B).toMonoidHom := (Subgroup.map_comap_eq_self_of_surjective o _).symm
    rw [kills, this, ← Subgroup.map_commutator]
    refine ⟨fun h => image_closure_subset_closure_image (mk B).continuous ⟨w, h, rfl⟩, fun h => ?_⟩
    obtain ⟨u, hu, e⟩ := closure_minimal (Set.image_mono (Subgroup.le_topologicalClosure _)) (A.isCompact_J.image (mk B).continuous).isClosed h
    simpa [Pre.J] using mul_mem hu (mem_J.1 ((eq B).1 e) E i)
  · rw [← map_inv, ← map_mul, ← map_mul, a_mk B h]
    exact (a_mk B ((conj_mem_H y).2 h)).trans (A.conj y w h)
end KernelIntersectionQuotient
open KernelIntersectionQuotient

theorem s_quot : St_quot := fun F ⟨B, ar, tr⟩ => by
  have o := onto B
  refine ⟨quot B, ⟨⟨fun σ => (B.1 σ).elim fun w e => ⟨mk B w, e⟩, fun _ _ _ _ => ab B⟩, fun K N _ _ _ _ _ _ i c => (ar K N i c).mono fun Q h => o.forall.2 fun w σ ov e => h w σ ov ?_,
    fun E N _ _ _ _ f i y hy => o.forall.2 fun w h => ?_⟩, o.forall.2 fun w h => ?_⟩
  · rw [← e, a_mk B (Over.mem (F := F) ov)]
  · obtain ⟨y, rfl⟩ := o.comp_left y
    rw [a_mk B h, tr E N f i y hy w h]
    refine Finset.prod_congr rfl fun j _ => (a_mk B ?_).symm
    rw [mul_assoc, ← act_eq_iff, act_mul]
    exact (hy _).trans (congrArg _ (hy j).symm)
  · rw [← map_one (mk B), eq_comm, eq]
    simpa using mem_J.2 fun E _ _ i => (kills B).1 (h E i)

end GeneralLinearForms.WeilForms
