import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Norm.Pushforward
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Degree

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
variable {X Z : Cv k}

theorem ps_con_over {k' : Type} [Field k'] [IsAlgClosed k'] {Y : Cv k'} {a : X.F →+* Y.F} (E : Dv k X.F)
    {W : Place k' Y.F} {V : Place k X.F} (h : W.1.comap a = V.1) {t : X.F} (ht : IsUnif V t) :
    divisorConorm₂ a E W = ord W (a t) * E V := (((pull_iff_eq_divisorConorm a E _).2 rfl) W).1 V t h ht

theorem ps_con_iso {σ : X.F ≃+* Z.F} (h : MapsConstantsToConstants (X := X) (Z := Z) σ.toRingHom) (E : Dv k X.F) (W : Place k Z.F) :
    divisorConorm₂ (X := X) (Z := Z) σ.toRingHom E W = E (ps_cm σ h W) := by
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm (ps_cm σ h W)
  have e : W.1.comap σ.toRingHom = (ps_cm σ h W).1 := rfl
  have h1 : ord W (σ.toRingHom t) = 1 := (ps_ord_iso e t).trans (ord_unif _ ht)
  rw [ps_con_over E e ht, h1, one_mul]

theorem ps_map_iso {σ : X.F ≃+* Z.F} (h : MapsConstantsToConstants (X := X) (Z := Z) σ.toRingHom)
    (h' : MapsConstantsToConstants (X := Z) (Z := X) σ.symm.toRingHom) (E : Dv k X.F) (W : Place k Z.F) :
    Finsupp.mapDomain (ps_cm σ.symm h') E W = E (ps_cm σ h W) := by
  rw [ps_map_sum _ E W {ps_cm σ h W} fun V => ?_, Finset.sum_singleton]
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    refine Subtype.ext (SetLike.ext fun y => ?_)
    change σ (σ.symm y) ∈ W.1 ↔ _
    rw [RingEquiv.apply_symm_apply]
  · rintro rfl
    refine Subtype.ext (SetLike.ext fun y => ?_)
    change _ ↔ σ.symm (σ y) ∈ V.1
    rw [RingEquiv.symm_apply_apply]

theorem ps_rep_iso {σ : X.F ≃+* Z.F} (h : MapsConstantsToConstants (X := X) (Z := Z) σ.toRingHom)
    (h' : MapsConstantsToConstants (X := Z) (Z := X) σ.symm.toRingHom) {x : J X} {E : Dv k X.F} (hx : Rep x E) :
    Rep (pull (X := X) (Z := Z) σ.toRingHom x) (Finsupp.mapDomain (ps_cm σ.symm h') E) := by
  have e : Finsupp.mapDomain (ps_cm σ.symm h') E = divisorConorm₂ (X := X) (Z := Z) σ.toRingHom E :=
    Finsupp.ext fun W => by rw [ps_map_iso h h', ps_con_iso h]
  rw [e]
  exact rep_pull_divisorConorm h hx

omit [IsAlgClosed k] in
theorem ps_cst (a : X.F →ₐ[k] Z.F) : MapsConstantsToConstants (X := X) (Z := Z) a.toRingHom := fun c => ⟨c, a.commutes c⟩

omit [IsAlgClosed k] in
theorem ps_cst_symm {σ : X.F ≃+* Z.F} {τ : k → k} (hτ : Function.Surjective τ) (h : Semi (X := X) (Y := Z) τ σ) :
    MapsConstantsToConstants (X := Z) (Z := X) σ.symm.toRingHom := fun d => by
  obtain ⟨c, rfl⟩ := hτ d
  exact ⟨c, by rw [← h c]; exact σ.symm_apply_apply _⟩

theorem ps_push_pull (a : X.F →ₐ[k] Z.F) (x : J X) :
    push a.toRingHom (pull a.toRingHom x) = Module.finrank a.fieldRange Z.F • x := by
  obtain ⟨E, hE⟩ := exists_divisorClass_rep x
  rw [← natCast_zsmul]
  refine ps_rep_eq (ps_rep_push a (rep_pull_divisorConorm (ps_cst a) hE)) (rep_zsmul hE _) (Finsupp.ext fun V => ?_)
  obtain ⟨S, hS, hf⟩ := ps_fib a V
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm V
  rw [ps_map_sum _ _ V S hS, Finset.sum_congr rfl fun W hW => ps_con_over E (ps_b_iff.2 ((hS W).1 hW)) ht,
    ← Finset.sum_mul, Finsupp.smul_apply, smul_eq_mul]
  have := hf t
  rw [ord_unif V ht, mul_one] at this
  exact congrArg (· * E V) this

theorem ps_push_comp (a : X.F →ₐ[k] Z.F) (U : Cv k) (b : Z.F →ₐ[k] U.F) :
    push (b.comp a).toRingHom = (push a.toRingHom).comp (push b.toRingHom) := by
  ext x
  obtain ⟨D, hD⟩ := exists_divisorClass_rep x
  exact ps_rep_eq (ps_rep_push (b.comp a) hD) (ps_rep_push a (ps_rep_push b hD))
    (by rw [← Finsupp.mapDomain_comp]; rfl)

theorem ps_push_semi (a : X.F →ₐ[k] Z.F) (X' Z' : Cv k) (a' : X'.F →ₐ[k] Z'.F) (τ : k ≃+* k) (σ : X.F ≃+* X'.F)
    (σ' : Z.F ≃+* Z'.F) (h : Semi (X := X) (Y := X') τ σ) (hc : ∀ f : X.F, σ' (a f) = a' (σ f)) :
    (pull σ.toRingHom).comp (push a.toRingHom) = (push a'.toRingHom).comp (pull σ'.toRingHom) := by
  have h' : Semi (X := Z) (Y := Z') τ σ' := fun c => by rw [← a.commutes, hc, h c, a'.commutes]
  ext x
  obtain ⟨D, hD⟩ := exists_divisorClass_rep x
  refine ps_rep_eq (ps_rep_iso (fun c => ⟨τ c, h c⟩) (ps_cst_symm τ.surjective h) (ps_rep_push a hD))
    (ps_rep_push a' (ps_rep_iso (fun c => ⟨τ c, h' c⟩) (ps_cst_symm τ.surjective h') hD)) ?_
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext W
  refine Subtype.ext (SetLike.ext fun y => ?_)
  change a (σ.symm y) ∈ W.1 ↔ σ'.symm (a' y) ∈ W.1
  have : σ'.symm (a' y) = a (σ.symm y) := by rw [RingEquiv.symm_apply_eq, hc, RingEquiv.apply_symm_apply]
  rw [this]

theorem ps_rep_sum {ι : Type} (s : Finset ι) (x : ι → J X) (D : ι → Dv k X.F) (h : ∀ i : ι, Rep (x i) (D i)) :
    Rep (∑ i ∈ s, x i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, rfl⟩
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact divisorClass_rep_add (h i) ih

theorem ps_ord_prod {ι : Type} (s : Finset ι) (f : ι → X.F) (hf : ∀ i : ι, f i ≠ 0) (V : Place k X.F) :
    ord V (∏ i ∈ s, f i) = ∑ i ∈ s, ord V (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ord_one]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ord_mul V (hf i) (Finset.prod_ne_zero_iff.2 fun j _ => hf j), ih]

theorem ps_pull_push (a : X.F →ₐ[k] Z.F) (H : Type) [Group H] [Fintype H] (s : H →* RingAut Z.F)
    (hs : Function.Injective s) (hfix : ∀ z : Z.F, (∀ h : H, s h z = z) ↔ z ∈ Set.range a) :
    (pull a.toRingHom).comp (push a.toRingHom) = ∑ h : H, aJ (s h) := by
  have hf : ∀ (h : H) (y : X.F), s h (a y) = a y := fun h y => (hfix _).2 ⟨y, rfl⟩ h
  have hc : ∀ h : H, MapsConstantsToConstants (X := Z) (Z := Z) (s h : Z.F ≃+* Z.F).toRingHom := fun h c =>
    ⟨c, by rw [← a.commutes]; exact hf h _⟩
  ext x
  obtain ⟨D, hD⟩ := exists_divisorClass_rep x
  rw [AddMonoidHom.finset_sum_apply]
  refine ps_rep_eq (rep_pull_divisorConorm (ps_cst a) (ps_rep_push a hD))
    (ps_rep_sum Finset.univ _ _ fun h => rep_pull_divisorConorm (hc h) hD) (Finsupp.ext fun W => ?_)
  obtain ⟨S, hS, -⟩ := ps_fib a (ps_b a W)
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm (ps_b a W)
  obtain ⟨f, hfS⟩ := approx S (fun _ => (0 : Z.F)) D
  simp only [sub_zero] at hfS
  have hf0 : f ≠ 0 := (hfS W ((hS W).2 rfl)).1
  obtain ⟨g, -, hg, hgal⟩ := ps_norm a hf0
  have h1 : ord W (a.toRingHom g) = ∑ h : H, ord W (s h f) := by
    rw [← ps_ord_prod _ _ (fun h => (map_ne_zero _).2 hf0), ← hgal H s hs hfix]; rfl
  rw [ps_con_over _ (ps_b_spec a W) ht, ps_map_sum _ _ _ S hS, ← Finset.sum_congr rfl fun W hW => (hfS W hW).2,
    ← hg _ S hS, ← ps_ord (ps_b_spec a W) ht, h1, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hm : ps_cm (s h) (hc h) W ∈ S := (hS _).2 (Subtype.ext (SetLike.ext fun y => by
    change s h (a y) ∈ W.1 ↔ a y ∈ W.1
    rw [hf]))
  rw [ps_con_iso (hc h), ← (hfS _ hm).2]
  exact ps_ord_iso (σ := s h) rfl f

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
