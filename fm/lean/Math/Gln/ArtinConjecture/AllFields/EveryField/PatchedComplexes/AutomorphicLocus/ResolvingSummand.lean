import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.KoszulComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open CategoryTheory TensorProduct
open ArtinAllFields.OperatorCalculus (tens RankAt)
open RankInduction₂ (Vec)
variable {A B ι : Type} {E : Type*} [CommRing A] [CommRing B] [Fintype ι] {Y P : ArtinAllFields.OperatorCalculus.Cx A} {Y' : ArtinAllFields.OperatorCalculus.Cx B} {i j : ℤ} {e f : Y ⟶ Y} {I : Ideal A}
  {a : E → (Y ⟶ Y)} {b : E → (Y' ⟶ Y')} {φ : A →+* B}

def Kills (f : Y ⟶ Y) (j : ℤ) : Prop := ∀ x, (Y.d j (j + 1)).hom x = 0 → ∃ y, (Y.d (j - 1) j).hom y = (f.f j).hom x

variable (φ a b) in
def Ext : Prop := ∃ e : (tens φ).cx.obj Y ≅ Y', ∀ T, (tens φ).cx.map (a T) ≫ e.hom = e.hom ≫ b T

theorem d_comm (f : Y ⟶ P) (i j x) : (P.d i j).hom ((f.f i).hom x) = (f.f j).hom ((Y.d i j).hom x) := congrArg (·.hom x) (f.comm i j)

theorem sum_f (c : ι → A) (T : ι → (Y ⟶ Y)) (j) : ((∑ l, c l • T l).f j).hom = ∑ l, c l • ((T l).f j).hom :=
  map_sum (AddMonoidHom.mk' (fun f : Y ⟶ Y => (f.f j).hom) fun _ _ => rfl) _ _

theorem of_htpy (h : ArtinAllFields.OperatorCalculus.Htpy f e) (j) : ∃ (α : Y.X j →ₗ[A] Y.X (j - 1)) (β : Y.X (j + 1) →ₗ[A] Y.X j),
    ∀ x, (e.f j).hom x = (f.f j).hom x + (Y.d _ _).hom (α x) + β ((Y.d _ _).hom x) := by
  have H := h.some.symm
  have := H.comm j
  rw [dNext_eq (i' := j + 1) _ rfl, prevD_eq (j' := j - 1) _ (by simp)] at this
  exact ⟨(H.hom _ _).hom, (H.hom _ _).hom, fun x => by rw [this]; simp; abel⟩

theorem rank_zero : RankAt (.id A) f j 0 ↔ ∃ (α : Y.X j →ₗ[A] Y.X (j - 1)) (β : Y.X (j + 1) →ₗ[A] Y.X j), ∀ x, (f.f j).hom x = (Y.d _ _).hom (α x) + β ((Y.d _ _).hom x) := by
  simp only [RankAt, show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, RingHom.id_apply]
  refine ⟨?_, fun ⟨α, β, h⟩ => ⟨1, isUnit_one, ModuleCat.ofHom α, ModuleCat.ofHom β, 0, 0, by ext; simp [h]⟩⟩
  rintro ⟨_, ⟨u, rfl⟩, α, β, s, t, h⟩
  obtain rfl : s = 0 := ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → A) _ _)
  exact ⟨u⁻¹.1 • α.hom, u⁻¹.1 • β.hom, fun x => by simpa [smul_sub, smul_smul, sub_sub, sub_eq_zero] using congrArg (u⁻¹.1 • ·.hom x) h⟩

theorem Ext.equiv (h : Ext a b φ) : letI := φ.toAlgebra; ∃ e : ∀ i, B ⊗[A] Y.X i ≃ₗ[B] Y'.X i, (∀ i k x, (Y'.d i k).hom (e i x) = e k ((Y.d i k).hom.baseChange B x)) ∧
    ∀ T i x, ((b T).f i).hom (e i x) = e i (((a T).f i).hom.baseChange B x) :=
  h.elim fun e h => ⟨fun i => ((HomologicalComplex.eval _ _ i).mapIso e).toLinearEquiv, d_comm e.hom, fun T i x => congrArg (fun f => (f.f i).hom x) (h T).symm⟩

theorem Kills.left (h : Kills f j) (e) : Kills (e ≫ f) j := fun x z => h ((e.f j).hom x) (by rw [d_comm, z, map_zero])
theorem Kills.right (h : Kills f j) (e) : Kills (f ≫ e) j := fun x z => (h x z).elim fun y k => ⟨(e.f _).hom y, by rw [d_comm, k]; rfl⟩

theorem Kills.flat {T} (h : Kills (a T) j) (ex : Ext a b φ) (fl : φ.Flat) : Kills (b T) j := fun x z => by
  algebraize [φ]
  obtain ⟨e, d, o⟩ := ex.equiv
  obtain ⟨x, rfl⟩ := (e j).surjective x
  rw [d, LinearEquiv.map_eq_zero_iff] at z
  obtain ⟨x, rfl⟩ := (Module.Flat.lTensor_exact B (Y.d j (j + 1)).hom.exact_subtype_ker_map x).1 z
  clear z
  induction x with
  | zero => exact ⟨0, by simp⟩
  | add _ _ u v => simp only [map_add]; exact (LinearMap.range _).add_mem u v
  | tmul c x => exact (h x.1 x.2).elim fun y k => ⟨e _ (c ⊗ₜ y), by simp [d, o, k]⟩

theorem Kills.homology (h : Kills f j) : HomologicalComplex.homologyMap f j = 0 := by
  rw [← cancel_epi (Y.homologyπ j), ← cancel_mono (Y.homologyι j)]
  suffices Y.iCycles j ≫ f.f j ≫ Y.pOpcycles j = 0 by simpa
  ext x
  obtain ⟨y, k⟩ := h ((Y.iCycles j).hom x) (congrArg (·.hom x) (Y.iCycles_d j (j + 1)))
  exact (congrArg (Y.pOpcycles j).hom k).symm.trans (congrArg (·.hom y) (Y.d_pOpcycles _ j))

variable (e j I) in
structure Split where
  v : Y.X j
  ℓ : Y.X j →ₗ[A] A
  cyc : (Y.d j (j + 1)).hom v = 0
  cocyc : ∀ x, ℓ ((Y.d (j - 1) j).hom x) ∈ I
  one : ℓ v - 1 ∈ I
  ann : ∀ r ∈ I, ∃ x, (Y.d (j - 1) j).hom x = r • v
  eq : ∃ (α : Y.X j →ₗ[A] Y.X (j - 1)) (β : Y.X (j + 1) →ₗ[A] Y.X j), (e.f j).hom = ℓ.smulRight v + (Y.d _ _).hom ∘ₗ α + β ∘ₗ (Y.d _ _).hom
  above : ∀ i > j, RankAt (.id A) e i 0
  kills : ∀ i ≠ j, Kills e i

open Limits CochainComplex in
theorem kos_terms : ∀ (l : List A) i, Projective ((ScalarKoszulComplex.kosList j l).X i) ∧ (j < i → IsZero ((ScalarKoszulComplex.kosList j l).X i))
  | [], i => by
    refine ⟨?_, fun h => HomologicalComplex.isZero_single_obj_X _ _ _ _ h.ne'⟩
    obtain rfl | h := eq_or_ne i j
    · exact .of_iso (HomologicalComplex.singleObjXSelf _ i (ModuleCat.of A A)).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ h).projective
  | r :: l, i => have := fun i => (kos_terms l i).1
    ⟨.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod (r • 𝟙 (ScalarKoszulComplex.kosList j l)) i (i + 1) rfl).symm inferInstance,
      fun h => (mappingCone.isZero_X_iff _ _).2 ⟨(kos_terms l _).2 (by omega), (kos_terms l _).2 h⟩⟩

attribute [local instance] HasDerivedCategory.standard in
theorem split_of_kos {l : List A} (reg : RingTheory.Sequence.IsWeaklyRegular A l.reverse) (hP : P = ScalarKoszulComplex.kosList j l) {u : P ⟶ Y} {π}
    (h₁ : ArtinAllFields.OperatorCalculus.Htpy (u ≫ π) (𝟙 _)) (h₂ : ArtinAllFields.OperatorCalculus.Htpy (π ≫ u) e) : Nonempty (Split j e (Ideal.ofList l)) := by
  obtain ⟨q⟩ := ScalarKoszulComplex.kos_res j l reg
  have tm := kos_terms (j := j) l
  rw [← hP] at q tm
  generalize Ideal.ofList l = I at q ⊢
  have H (i) : P.homology i ≅ ((HomologicalComplex.single _ (.up ℤ) j).obj (ModuleCat.of A (A ⧸ I))).homology i :=
    ((DerivedCategory.homologyFunctorFactors _ i).app P).symm ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso q ≪≫ (DerivedCategory.homologyFunctorFactors _ i).app _
  have z : P.d j (j + 1) = 0 := ((tm _).2 (by omega)).eq_of_tgt _ _
  obtain ⟨ε, su, ex⟩ : ∃ ε : P.X j →ₗ[A] A ⧸ I, Function.Surjective ε ∧ Function.Exact (P.d (j - 1) j).hom ε := by
    obtain ⟨c, su, ex, -⟩ := OperatorProjectors.exists_cls j P z
    have k : P.homology j ≃ₗ[A] A ⧸ I := (H j ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _).toLinearEquiv
    exact ⟨k ∘ₗ c, k.surjective.comp su, fun x => k.map_eq_zero_iff.trans (ex x)⟩
  have := (tm j).1
  obtain ⟨ℓ, hℓ⟩ := Module.projective_lifting_property I.mkQ ε I.mkQ_surjective
  replace hℓ (x) : Ideal.Quotient.mk I (ℓ x) = ε x := LinearMap.congr_fun hℓ x
  obtain ⟨v, hv⟩ := su 1
  have sm (r : A) : ε (r • v) = Ideal.Quotient.mk I r := by simp [hv, Algebra.smul_def]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (P.d (j - 1) j).hom.rangeRestrict
    ((LinearMap.id - ℓ.smulRight v).codRestrict _ fun x => (ex _).1 (by simp [-map_smul, sm, hℓ])) (LinearMap.surjective_rangeRestrict _)
  replace hs (x) : (P.d (j - 1) j).hom (s x) = x - ℓ x • v := congrArg Subtype.val (LinearMap.congr_fun hs x)
  refine ⟨(u.f j).hom v, ℓ ∘ₗ (π.f j).hom, by simp [d_comm, z], fun x => ?_, ?_, fun r m => ?_, ?_, fun i lt => ?_, fun i ne x c => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, LinearMap.comp_apply, hℓ, ← d_comm, ex.apply_apply_eq_zero]
  · obtain ⟨α, β, k⟩ := of_htpy h₁ j
    simpa [← Ideal.Quotient.eq, hℓ, z, ex.apply_apply_eq_zero, hv] using congrArg ε (k v).symm
  · obtain ⟨x, k⟩ := (ex _).1 ((sm r).trans (Ideal.Quotient.eq_zero_iff_mem.2 m))
    exact ⟨(u.f _).hom x, by rw [d_comm, k, map_smul]⟩
  · obtain ⟨α, β, k⟩ := of_htpy h₂ j
    exact ⟨α + (u.f _).hom ∘ₗ s ∘ₗ (π.f j).hom, β, LinearMap.ext fun x => by simp [k, d_comm, hs]; abel⟩
  · simpa [rank_zero, ((tm i).2 lt).eq_of_tgt (π.f i) 0] using of_htpy h₂ i
  · have := (P.exactAt_iff_isZero_homology i).2 ((HomologicalComplex.isZero_single_obj_homology _ j _ i ne).of_iso (H i))
    rw [P.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff] at this
    obtain ⟨y, hy⟩ : ∃ y, (P.d (i - 1) i).hom y = (π.f i).hom x := this _ ((d_comm π i (i + 1) x).trans (by rw [c, map_zero]; rfl))
    obtain ⟨α, β, k⟩ := of_htpy h₂ i
    exact ⟨(u.f _).hom y + α x, by simp [k, d_comm, hy, c]⟩

namespace Split

theorem bounds (s : Split j e I) {x} (c : (Y.d j (j + 1)).hom x = 0) (m : s.ℓ x ∈ I) : ∃ y, (Y.d (j - 1) j).hom y = (e.f j).hom x := by
  obtain ⟨α, β, k⟩ := s.eq
  exact (s.ann _ m).elim fun y h => ⟨y + α x, by simp [k, h, c]⟩

theorem eigen [IsDomain B] {c : ι → A} {T : ι → E} (s : Split j (∑ l, c l • a (T l)) I) (ex : Ext a b φ) (v : Vec Y' j) {θ : E → B}
    (eig : ∀ T y, (Y'.d j (j + 1)).hom y = 0 → v.ℓ (((b T).f j).hom y) = θ T * v.ℓ y) (ne : ∑ l, φ (c l) * θ (T l) ≠ 0) :
    I ≤ RingHom.ker φ ∧ ∀ T y, (Y.d j (j + 1)).hom y = 0 → φ (s.ℓ (((a T).f j).hom y)) = θ T * φ (s.ℓ y) := by
  let := φ.toAlgebra
  obtain ⟨e, d, o⟩ := ex.equiv
  obtain ⟨α, β, k⟩ := s.eq
  have ann := s.ann
  generalize s.v = w, s.ℓ = ℓ at k ann ⊢
  obtain ⟨m, hm⟩ : ∃ m : B ⊗[A] Y.X j →ₗ[B] B, ∀ x, m (1 ⊗ₜ x) = algebraMap A B (ℓ x) := ⟨(Algebra.linearMap A B ∘ₗ ℓ).liftBaseChange B, by simp⟩
  have co (x) : v.ℓ (e j ((Y.d (j - 1) j).hom.baseChange B x)) = 0 := d .. ▸ LinearMap.congr_fun v.cocyc _
  have : ∑ l, algebraMap A B (c l) • ((a (T l)).f j).hom.baseChange B =
      m.smulRight (1 ⊗ₜ w) + (Y.d _ _).hom.baseChange B ∘ₗ α.baseChange B + β.baseChange B ∘ₗ (Y.d _ _).hom.baseChange B := by
    ext x; simpa [hm, sum_f, tmul_sum, tmul_add] using congrArg ((1 : B) ⊗ₜ[A] · x) k
  have key (x) (z : (Y'.d j (j + 1)).hom (e j x) = 0) : (∑ l, φ (c l) * θ (T l)) * v.ℓ (e j x) = m x * v.ℓ (e j (1 ⊗ₜ w)) := by
    simpa [co, (e _).map_eq_zero_iff.1 ((d ..).symm.trans z), ← o, eig _ _ z, Finset.sum_mul, mul_assoc, RingHom.algebraMap_toAlgebra] using congrArg (fun f => v.ℓ (e j (f x))) this
  have nz : v.ℓ (e j (1 ⊗ₜ w)) ≠ 0 := fun z => ne (by simpa [z, v.one] using key ((e j).symm v.v) (by simpa using v.cyc))
  refine ⟨fun r h => ?_, fun U y z => mul_right_cancel₀ nz ?_⟩
  · obtain ⟨x, h⟩ := ann r h
    have := co (1 ⊗ₜ x)
    rw [LinearMap.baseChange_tmul, h, tmul_smul, ← algebraMap_smul B, map_smul, map_smul] at this
    exact (mul_eq_zero.1 this).resolve_right nz
  · have z' : (Y'.d j (j + 1)).hom (e j (1 ⊗ₜ y)) = 0 := by simp [d, z]
    have k₁ := key _ z'
    have k₂ := key (1 ⊗ₜ ((a U).f j).hom y) (by simp [d, d_comm, z])
    have k₃ := eig U _ z'
    simp only [hm, o, LinearMap.baseChange_tmul, RingHom.algebraMap_toAlgebra] at k₁ k₂ k₃
    rw [← k₂, k₃, mul_assoc, ← k₁, mul_left_comm]

theorem vec_tens (s : Split j e I) (le : I ≤ RingHom.ker φ) : ∃ c : Vec ((tens φ).cx.obj Y) j, c.IsProj ((tens φ).cx.map e) ∧
    ∀ f, c.val ((tens φ).cx.map f) = φ (s.ℓ ((f.f j).hom s.v)) := by
  let := φ.toAlgebra
  obtain ⟨l, hl⟩ : ∃ l : B ⊗[A] Y.X j →ₗ[B] B, ∀ x, l (1 ⊗ₜ x) = algebraMap A B (s.ℓ x) := ⟨(Algebra.linearMap A B ∘ₗ s.ℓ).liftBaseChange B, by simp⟩
  have a : (Y.d j (j + 1)).hom.baseChange B (1 ⊗ₜ s.v) = 0 := by simp [s.cyc]
  have b : l ∘ₗ (Y.d (j - 1) j).hom.baseChange B = 0 := by ext x; exact (hl _).trans (le (s.cocyc x))
  have d : (s.ℓ.smulRight s.v).baseChange B = l.smulRight (1 ⊗ₜ s.v) := by ext; simp [hl]
  obtain ⟨α, β, k⟩ := s.eq
  refine ⟨⟨(1 : B) ⊗ₜ[A] s.v, l, a, b, (hl _).trans (((RingHom.sub_mem_ker_iff φ).1 (le s.one)).trans φ.map_one)⟩,
    ⟨fun i l => (tens φ).rankAt ?_, (tens φ).F.map (ModuleCat.ofHom α), (tens φ).F.map (ModuleCat.ofHom β), ModuleCat.hom_ext ?_⟩, fun f => hl _⟩
  · obtain ⟨h, u, a, b, s, t, k⟩ := s.above i l
    exact ⟨h, u.map φ, a, b, s, t, Submodule.smul_mono_left (bot_le (α := Ideal A)) k⟩
  · have := congrArg (·.baseChange B) k
    simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, d] at this
    exact this

theorem vec {c : ι → A} {T : ι → E} (s : Split j (∑ l, c l • a (T l)) I) (ex : Ext a b φ) (le : I ≤ RingHom.ker φ) :
    ∃ v : Vec Y' j, v.IsProj (∑ l, φ (c l) • b (T l)) ∧ ∀ T, v.val (b T) = φ (s.ℓ (((a T).f j).hom s.v)) := by
  obtain ⟨e, h⟩ := ex
  obtain ⟨v, pr, val⟩ := s.vec_tens le
  obtain ⟨v', k⟩ := RankInduction₂.InductionComplexes.vec_iso v e
  refine ⟨v', (k _ _ ?_).2 pr, fun T => (k _ _ (h T)).1.trans (val _)⟩
  simp only [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, ArtinAllFields.OperatorCalculus.Coeff.coeffComplex_map_smul, Linear.smul_comp, Linear.comp_smul, h]

end ArtinAllFields.EF.Sh.AutomorphicLocus.Split
