import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Continuity

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentLocalParameters
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalParameters
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

def prm (g : AbsGaloisRat) (a : Fin B.p) : Fin B.p :=
  if h : ∃ b, (A.t b)⁻¹ * g * A.t a ∈ Gal (D.kF ⊔ A.M) then h.choose else a

theorem inv_t_prm_mul_mul_t_mem_gal {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (a : Fin B.p) : (A.t (prm A g a))⁻¹ * g * A.t a ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨h1, -, h3⟩ := ArtinGaloisProofs.DescentMatchAlmostAll.cos' A
  have h : ∃ b, (A.t b)⁻¹ * g * A.t a ∈ Gal (D.kF ⊔ A.M) := by
    obtain ⟨b, hb⟩ := h3 (g * A.t a) (mul_mem hg (h1 a))
    exact ⟨b, by rwa [mul_assoc]⟩
  unfold prm; rw [dif_pos h]; exact h.choose_spec

theorem prm_eq_of_mem_gal {g : AbsGaloisRat} (hg : g ∈ Gal D.K) {a b : Fin B.p} (h : (A.t b)⁻¹ * g * A.t a ∈ Gal (D.kF ⊔ A.M)) :
    prm A g a = b := by
  refine (ArtinGaloisProofs.DescentMatchAlmostAll.cos' A).2.1 _ _ ?_
  have e : (A.t (prm A g a))⁻¹ * A.t b = ((A.t (prm A g a))⁻¹ * g * A.t a) * ((A.t b)⁻¹ * g * A.t a)⁻¹ := by group
  rw [e]; exact mul_mem (inv_t_prm_mul_mul_t_mem_gal A hg a) (inv_mem h)

theorem cosetPermutation_mul {g h : AbsGaloisRat} (hg : g ∈ Gal D.K) (hh : h ∈ Gal D.K) : prm A (g * h) = prm A g ∘ prm A h := by
  funext a
  refine prm_eq_of_mem_gal A (mul_mem hg hh) ?_
  have e : (A.t (prm A g (prm A h a)))⁻¹ * (g * h) * A.t a =
      ((A.t (prm A g (prm A h a)))⁻¹ * g * A.t (prm A h a)) * ((A.t (prm A h a))⁻¹ * h * A.t a) := by group
  simp only [Function.comp_apply]
  rw [e]; exact mul_mem (inv_t_prm_mul_mul_t_mem_gal A hg _) (inv_t_prm_mul_mul_t_mem_gal A hh a)

theorem cosetPermutation_one : prm A 1 = id := by
  funext a
  refine prm_eq_of_mem_gal A (one_mem _) ?_
  have e : (A.t a)⁻¹ * 1 * A.t a = 1 := by group
  simp only [id]
  rw [e]; exact one_mem _

theorem mat_apply {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (a b : Fin B.p) :
    mat A η g a b = if prm A g b = a then ent A η ((A.t a)⁻¹ * g * A.t b) else 0 := by
  unfold mat
  by_cases h : (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M)
  · rw [if_pos h, if_pos (prm_eq_of_mem_gal A hg h)]
  · rw [if_neg h, if_neg]
    rintro rfl; exact h (inv_t_prm_mul_mul_t_mem_gal A hg b)

def NN : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal D.K ∧ prm A g = id}
  mul_mem' := by
    rintro x y ⟨hx, px⟩ ⟨hy, py⟩
    exact ⟨mul_mem hx hy, by rw [cosetPermutation_mul A hx hy, px, py]; rfl⟩
  one_mem' := ⟨one_mem _, cosetPermutation_one A⟩
  inv_mem' := by
    rintro x ⟨hx, px⟩
    refine ⟨inv_mem hx, ?_⟩
    have h := cosetPermutation_mul A (inv_mem hx) hx
    rw [inv_mul_cancel, cosetPermutation_one, px] at h
    exact h.symm

theorem conj_mem_gal_of_mem_kernel {g : AbsGaloisRat} (hg : g ∈ NN A) (a : Fin B.p) : (A.t a)⁻¹ * g * A.t a ∈ Gal (D.kF ⊔ A.M) := by
  have h := inv_t_prm_mul_mul_t_mem_gal A hg.1 a
  rwa [hg.2] at h

def chi (a : Fin B.p) : NN A →* Ql B.p where
  toFun g := ent A η ((A.t a)⁻¹ * g.1 * A.t a)
  map_one' := by
    have e : (A.t a)⁻¹ * (1 : NN A).1 * A.t a = 1 := by simp
    rw [e, ent_one]
  map_mul' x y := by
    have e : (A.t a)⁻¹ * (x * y).1 * A.t a = ((A.t a)⁻¹ * x.1 * A.t a) * ((A.t a)⁻¹ * y.1 * A.t a) := by
      simp only [Subgroup.coe_mul]; group
    rw [e, ent_mul A η (conj_mem_gal_of_mem_kernel A x.2 a) (conj_mem_gal_of_mem_kernel A y.2 a)]

theorem mat_kernel_eq_diagonal (g : NN A) : mat A η g.1 = Matrix.diagonal fun a => chi A η a g := by
  ext a b
  rw [mat_apply A η g.2.1, g.2.2, Matrix.diagonal_apply]
  simp only [id]
  by_cases h : b = a
  · subst h; simp [chi]
  · rw [if_neg h, if_neg (Ne.symm h)]

end ArtinGaloisProofs.DescentLocalParameters

namespace ArtinGaloisProofs.DescentLocalParameters
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalParameters
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

theorem sep (c : NN A →* Ql B.p) (hc : ∃ a, chi A η a = c) : ∃ w : NN A →₀ Ql B.p,
    ∀ a, (w.sum fun n x => x * chi A η a n) = if chi A η a = c then 1 else 0 := by
  let C : Finset (NN A →* Ql B.p) := Finset.univ.image (chi A η)
  let ev : NN A → (C → Ql B.p) := fun n c => c.1 n
  have hL : Submodule.span (Ql B.p) (Set.range ev) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    have hz : ∀ n, f (ev n) = 0 := fun n => by
      have h : f (ev n) ∈ (Submodule.span (Ql B.p) (Set.range ev)).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨n, rfl⟩)
      rw [hf] at h; exact (Submodule.mem_bot (Ql B.p)).mp h
    let lam : C → Ql B.p := fun c => f (fun j => if c = j then 1 else 0)
    have hrep : ∀ x : C → Ql B.p, f x = ∑ c, x c * lam c := fun x => by
      conv_lhs => rw [pi_eq_sum_univ x]
      simp [map_sum, lam]
    have hli : LinearIndependent (Ql B.p) (fun c : C => (c.1 : NN A → Ql B.p)) :=
      (linearIndependent_monoidHom (NN A) (Ql B.p)).comp _ Subtype.val_injective
    have h0 : ∀ c, lam c = 0 := by
      refine Fintype.linearIndependent_iff.mp hli lam ?_
      funext n
      have h := hz n
      rw [hrep] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    exact hf0 (LinearMap.ext fun x => by rw [hrep]; simp [h0])
  obtain ⟨a0, rfl⟩ := hc
  have hmem : chi A η a0 ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hx : (Pi.single (⟨chi A η a0, hmem⟩ : C) (1 : Ql B.p)) ∈ Submodule.span (Ql B.p) (Set.range ev) := by
    rw [hL]; trivial
  obtain ⟨w, hw⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx
  refine ⟨w, fun a => ?_⟩
  have ha : chi A η a ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h := congrFun hw ⟨chi A η a, ha⟩
  unfold Finsupp.sum at h ⊢
  rw [Finset.sum_apply] at h
  simp only [Pi.smul_apply, smul_eq_mul, ev] at h
  rw [h, Pi.single_apply]
  simp only [Subtype.mk.injEq]

end ArtinGaloisProofs.DescentLocalParameters

namespace ArtinGaloisProofs.DescentLocalParameters
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalParameters
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

def CharacterProjection (c : NN A →* Ql B.p) : (Fin B.p → Ql B.p) →ₗ[Ql B.p] (Fin B.p → Ql B.p) :=
  Matrix.toLin' (Matrix.diagonal fun a => if chi A η a = c then 1 else 0)

theorem characterProjection_apply₂ (c : NN A →* Ql B.p) (x : Fin B.p → Ql B.p) (a : Fin B.p) :
    CharacterProjection A η c x a = if chi A η a = c then x a else 0 := by
  simp [CharacterProjection, Matrix.mulVec_diagonal]

theorem mat_kernel_mulVec_apply (n : NN A) (x : Fin B.p → Ql B.p) (a : Fin B.p) : (mat A η n.1 *ᵥ x) a = chi A η a n * x a := by
  rw [mat_kernel_eq_diagonal, Matrix.mulVec_diagonal]

theorem Pc_mat_mulVec_eq_smul (c : NN A →* Ql B.p) (n : NN A) (x : Fin B.p → Ql B.p) :
    CharacterProjection A η c (mat A η n.1 *ᵥ x) = c n • CharacterProjection A η c x := by
  funext a
  rw [characterProjection_apply₂, Pi.smul_apply, characterProjection_apply₂, mat_kernel_mulVec_apply]
  split_ifs with h
  · rw [h, smul_eq_mul]
  · simp

theorem mat_mulVec_characterProjection (c : NN A →* Ql B.p) (n : NN A) (x : Fin B.p → Ql B.p) :
    mat A η n.1 *ᵥ CharacterProjection A η c x = c n • CharacterProjection A η c x := by
  funext a
  rw [mat_kernel_mulVec_apply, Pi.smul_apply, characterProjection_apply₂]
  split_ifs with h
  · rw [h, smul_eq_mul]
  · simp

theorem characterProjection_mem_of_stable (V : Submodule (Ql B.p) (Fin B.p → Ql B.p)) (hV : ∀ g ∈ Gal D.K, ∀ v ∈ V, mat A η g *ᵥ v ∈ V)
    (c : NN A →* Ql B.p) (hc : ∃ a, chi A η a = c) {v : Fin B.p → Ql B.p} (hv : v ∈ V) : CharacterProjection A η c v ∈ V := by
  obtain ⟨w, hw⟩ := sep A η c hc
  have e : CharacterProjection A η c v = w.sum fun n x => x • (mat A η n.1 *ᵥ v) := by
    funext a
    have h2 : (w.sum fun n x => x • (mat A η n.1 *ᵥ v)) a = (w.sum fun n x => x * chi A η a n) * v a := by
      unfold Finsupp.sum
      rw [Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Pi.smul_apply, mat_kernel_mulVec_apply, smul_eq_mul, mul_assoc]
    rw [h2, hw a, characterProjection_apply₂]
    split_ifs <;> simp
  rw [e]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (hV n.1 n.2.1 v hv)

theorem sum_characterProjection (x : Fin B.p → Ql B.p) : ∑ c ∈ Finset.univ.image (chi A η), CharacterProjection A η c x = x := by
  funext a
  rw [Finset.sum_apply]
  simp only [characterProjection_apply₂]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ a))]

theorem exists_pi0 (V : Submodule (Ql B.p) (Fin B.p → Ql B.p)) (hV : ∀ g ∈ Gal D.K, ∀ v ∈ V, mat A η g *ᵥ v ∈ V) :
    ∃ π : (Fin B.p → Ql B.p) →ₗ[Ql B.p] (Fin B.p → Ql B.p), (∀ x, π x ∈ V) ∧ (∀ v ∈ V, π v = v) ∧
      ∀ (n : NN A) x, π (mat A η n.1 *ᵥ x) = mat A η n.1 *ᵥ π x := by
  obtain ⟨W0, hW⟩ := Submodule.exists_isCompl V
  let q : (Fin B.p → Ql B.p) →ₗ[Ql B.p] (Fin B.p → Ql B.p) := V.subtype ∘ₗ Submodule.linearProjOfIsCompl V W0 hW
  have hq : ∀ x, q x ∈ V := fun x => (Submodule.linearProjOfIsCompl V W0 hW x).2
  have hqv : ∀ v ∈ V, q v = v := fun v hv =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hW ⟨v, hv⟩)
  let C := Finset.univ.image (chi A η)
  have hC : ∀ c ∈ C, ∃ a, chi A η a = c := fun c hc => by
    obtain ⟨a, -, h⟩ := Finset.mem_image.mp hc; exact ⟨a, h⟩
  refine ⟨∑ c ∈ C, CharacterProjection A η c ∘ₗ q ∘ₗ CharacterProjection A η c, fun x => ?_, fun v hv => ?_, fun n x => ?_⟩
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun c hc => characterProjection_mem_of_stable A η V hV c (hC c hc) (hq _)
  · rw [LinearMap.sum_apply]
    conv_rhs => rw [← sum_characterProjection A η v]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [hqv _ (characterProjection_mem_of_stable A η V hV c (hC c hc) hv)]
    funext a
    simp only [characterProjection_apply₂]
    split_ifs <;> rfl
  · rw [LinearMap.sum_apply, LinearMap.sum_apply, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [Pc_mat_mulVec_eq_smul, map_smul, map_smul, mat_mulVec_characterProjection]

end ArtinGaloisProofs.DescentLocalParameters
