import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.MackeyInductionAcyclic

open CategoryTheory Limits TensorProduct Representation

section sums

variable {k G : Type} [CommRing k] [Group G] {M : Rep.{0} k G}

theorem isZero_of_decomp {ι : Type} (X : ι → Rep.{0} k G)
    (p : ∀ j, M ⟶ X j) (i : ∀ j, X j ⟶ M)
    (hsum : ∀ m : M.V, ∃ s : Finset ι, ∀ t, s ⊆ t → ∑ j ∈ t, (p j ≫ i j).hom m = m)
    (n : ℕ) (hX : ∀ j, IsZero (groupHomology (X j) n)) : IsZero (groupHomology M n) := by
  classical
  choose s hs using hsum
  have h0 : ∀ (j : ι) (y : groupHomology M n),
      groupHomology.map (MonoidHom.id G) (p j ≫ i j) n y = 0 := by
    intro j y
    rw [groupHomology.map_id_comp, (hX j).eq_of_tgt (groupHomology.map (MonoidHom.id G) (p j) n) 0,
      zero_comp]
    rfl
  have hall : ∀ x : groupHomology M n, x = 0 := by
    intro x
    induction x using groupHomology_induction_on with
    | h z =>
      set c : (Fin n → G) →₀ M.V := groupHomology.iCycles M n z with hc
      let t := c.support.biUnion fun v => s (c v)
      have key : z = ∑ j ∈ t, groupHomology.cyclesMap (MonoidHom.id G) (p j ≫ i j) n z := by
        apply (ModuleCat.mono_iff_injective (groupHomology.iCycles M n)).1 inferInstance
        rw [map_sum]
        have hj : ∀ j, groupHomology.iCycles M n
            (groupHomology.cyclesMap (MonoidHom.id G) (p j ≫ i j) n z) =
            Finsupp.mapRange.linearMap (p j ≫ i j).hom.toLinearMap c := by
          intro j
          rw [← groupHomology.chainsMap_id_f_hom_eq_mapRange]
          exact congrArg (fun f => f.hom z)
            (HomologicalComplex.cyclesMap_i (groupHomology.chainsMap (MonoidHom.id G) (p j ≫ i j)) n)
        simp only [hj]
        refine Finsupp.ext fun v => ?_
        rw [Finsupp.finsetSum_apply]
        by_cases hv : c v = 0
        · simp [← hc, hv]
        · exact (hs (c v) t (Finset.subset_biUnion_of_mem (fun v => s (c v))
            (Finsupp.mem_support_iff.mpr hv))).symm
      rw [key, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← groupHomology.π_map_apply]
      exact h0 j _
  have : Subsingleton (groupHomology M n) := ⟨fun a b => by rw [hall a, hall b]⟩
  exact ModuleCat.isZero_of_subsingleton _

end sums

section ind

variable {k G H A B : Type} [CommRing k] [Group G] [Group H] (φ : G →* H)
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (ρ : Representation k G A)

theorem mk_mul (s : G) (h : H) (a : A) :
    IndV.mk φ ρ (φ s * h) (ρ s a) = IndV.mk φ ρ h a := by
  have := Coinvariants.mk_self_apply (Representation.tprod ((leftRegular k H).comp φ) ρ) s
    (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a)
  simpa [IndV.mk] using! this

def indLift (f : H → A →ₗ[k] B) (hf : ∀ s h a, f (φ s * h) (ρ s a) = f h a) :
    IndV φ ρ →ₗ[k] B :=
  Coinvariants.lift _
    (TensorProduct.lift ((Finsupp.lift _ _ _ f) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))
    fun s => by
      ext h a
      simpa using hf s h a

theorem indLift_mk (f : H → A →ₗ[k] B) (hf : ∀ s h a, f (φ s * h) (ρ s a) = f h a)
    (h : H) (a : A) : indLift φ ρ f hf (IndV.mk φ ρ h a) = f h a := by
  simp [indLift, IndV.mk]

theorem indV_induction {P : IndV φ ρ → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmk : ∀ h a, P (IndV.mk φ ρ h a))
    (x : IndV φ ρ) : P x := by
  induction x using Coinvariants.induction_on with
  | _ v =>
    induction v using TensorProduct.induction_on with
    | zero => simpa using h0
    | add u w hu hw => rw [map_add]; exact hadd _ _ hu hw
    | tmul u a =>
      induction u using MonoidAlgebra.induction_linear with
      | zero => simpa using h0
      | add u w hu hw => rw [add_tmul, map_add]; exact hadd _ _ hu hw
      | single h r =>
        have e : MonoidAlgebra.single h r ⊗ₜ[k] a =
            MonoidAlgebra.single h (1 : k) ⊗ₜ[k] (r • a) := by
          rw [← TensorProduct.smul_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [e]
        exact hmk h (r • a)

end ind

section mackey

variable {k Γ A : Type} [CommRing k] [Group Γ] (S : Subgroup Γ) [AddCommGroup A] [Module k A]
  (ρ : Representation k S A) (F : Subgroup Γ)

def ConjugatedIntoSubgroup (g : Γ) : Subgroup F := S.comap ((MulAut.conj g).toMonoidHom.comp F.subtype)

def cg (g : Γ) : ConjugatedIntoSubgroup S F g →* S :=
  (((MulAut.conj g).toMonoidHom.comp F.subtype).comp (ConjugatedIntoSubgroup S F g).subtype).codRestrict S
    fun x => x.2

theorem cg_coe (g : Γ) (u : ConjugatedIntoSubgroup S F g) : (cg S F g u : Γ) = g * (u : F) * g⁻¹ := rfl

theorem cg_injective (g : Γ) : Function.Injective (cg S F g) := by
  intro u v h
  have h' := congrArg Subtype.val h
  simp only [cg_coe, mul_left_inj, mul_right_inj] at h'
  exact Subtype.ext (Subtype.ext h')

abbrev X (g : Γ) : Rep.{0} k F :=
  Rep.ind (ConjugatedIntoSubgroup S F g).subtype (Rep.of (ρ.comp (cg S F g)))

abbrev M : Rep.{0} k F := Rep.of ((ρ.ind S.subtype).comp F.subtype)

theorem phi_eq (g : Γ) {s s' : S} {f f' : F} (h : (s : Γ) * g * f = s' * g * f') (a : A) :
    IndV.mk (ConjugatedIntoSubgroup S F g).subtype (ρ.comp (cg S F g)) f' (ρ s'⁻¹ a) =
      IndV.mk (ConjugatedIntoSubgroup S F g).subtype (ρ.comp (cg S F g)) f (ρ s⁻¹ a) := by
  have e : g * ((f' * f⁻¹ : F) : Γ) * g⁻¹ = ((s'⁻¹ * s : S) : Γ) := by
    push_cast
    calc g * (f' * (f : Γ)⁻¹) * g⁻¹ = (s' : Γ)⁻¹ * ((s' : Γ) * g * f') * (f : Γ)⁻¹ * g⁻¹ := by
          group
      _ = (s' : Γ)⁻¹ * s := by rw [← h]; group
  have hu : f' * f⁻¹ ∈ ConjugatedIntoSubgroup S F g := by
    change g * ((f' * f⁻¹ : F) : Γ) * g⁻¹ ∈ S
    rw [e]
    exact SetLike.coe_mem _
  have hc : cg S F g ⟨_, hu⟩ = s'⁻¹ * s := Subtype.ext e
  have := mk_mul (ConjugatedIntoSubgroup S F g).subtype (ρ.comp (cg S F g)) ⟨_, hu⟩ f (ρ s⁻¹ a)
  rw [MonoidHom.comp_apply, hc, ← Module.End.mul_apply, ← map_mul] at this
  simpa [mul_assoc] using this

open Classical in
def pFun (g h : Γ) : A →ₗ[k] IndV (ConjugatedIntoSubgroup S F g).subtype (ρ.comp (cg S F g)) :=
  if e : ∃ x : S × F, (x.1 : Γ) * g * x.2 = h then
    IndV.mk (ConjugatedIntoSubgroup S F g).subtype (ρ.comp (cg S F g)) e.choose.2 ∘ₗ ρ e.choose.1⁻¹
  else 0

theorem pFun_eq {g h : Γ} (s : S) (f : F) (e : (s : Γ) * g * f = h) (a : A) :
    pFun S ρ F g h a = IndV.mk (ConjugatedIntoSubgroup S F g).subtype (ρ.comp (cg S F g)) f (ρ s⁻¹ a) := by
  have he : ∃ x : S × F, (x.1 : Γ) * g * x.2 = h := ⟨(s, f), e⟩
  rw [pFun, dif_pos he, LinearMap.comp_apply]
  exact phi_eq S ρ F g (e.trans he.choose_spec.symm) a

theorem pFun_zero {g h : Γ} (e : ¬ ∃ x : S × F, (x.1 : Γ) * g * x.2 = h) :
    pFun S ρ F g h = 0 := by rw [pFun, dif_neg e]

theorem pFun_subtype_mul (g : Γ) (t : S) (h : Γ) (a : A) :
    pFun S ρ F g (S.subtype t * h) (ρ t a) = pFun S ρ F g h a := by
  by_cases e : ∃ x : S × F, (x.1 : Γ) * g * x.2 = h
  · obtain ⟨⟨s, f⟩, e⟩ := e
    rw [pFun_eq S ρ F s f e, pFun_eq S ρ F (t * s) f (by simp [← e, mul_assoc]),
      ← Module.End.mul_apply, ← map_mul]
    congr 3
    group
  · rw [pFun_zero S ρ F e, pFun_zero S ρ F]
    · rfl
    rintro ⟨⟨s, f⟩, e'⟩
    exact e ⟨(t⁻¹ * s, f), by simpa [mul_assoc, inv_mul_eq_iff_eq_mul] using e'⟩

def pr (g : Γ) : M S ρ F ⟶ X S ρ F g :=
  Rep.ofHom ⟨indLift S.subtype ρ (pFun S ρ F g) (pFun_subtype_mul S ρ F g), fun φ => by
    refine IndV.hom_ext _ _ fun h => LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply]
    erw [ind_mk, indLift_mk, indLift_mk]
    by_cases e : ∃ x : S × F, (x.1 : Γ) * g * x.2 = h
    · obtain ⟨⟨s, f⟩, e⟩ := e
      rw [pFun_eq S ρ F s f e, pFun_eq S ρ F s (f * φ⁻¹) (by simp [← e, mul_assoc])]
      erw [ind_mk]
    · rw [pFun_zero S ρ F e, pFun_zero S ρ F]
      · simp
      rintro ⟨⟨s, f⟩, e'⟩
      exact e ⟨(s, f * φ), by simp [← mul_assoc, e']⟩⟩

theorem indV_mk_mul_cg (g : Γ) (u : ConjugatedIntoSubgroup S F g) (f : F) (a : A) :
    IndV.mk S.subtype ρ (g * ((ConjugatedIntoSubgroup S F g).subtype u * f : F)) ((ρ.comp (cg S F g)) u a) =
      IndV.mk S.subtype ρ (g * f) a := by
  rw [← mk_mul S.subtype ρ (cg S F g u) (g * f) a]
  simp [cg_coe, mul_assoc]

def inc (g : Γ) : X S ρ F g ⟶ M S ρ F :=
  Rep.ofHom ⟨indLift (ConjugatedIntoSubgroup S F g).subtype (ρ.comp (cg S F g))
      (fun f : F => IndV.mk S.subtype ρ (g * f)) (indV_mk_mul_cg S ρ F g), fun φ => by
    refine IndV.hom_ext _ _ fun f => LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply]
    erw [ind_mk, indLift_mk, indLift_mk, ind_mk]
    simp [mul_assoc]⟩

theorem pr_comp_inc_apply_mk (g h : Γ) (a : A) [Decidable (∃ x : S × F, (x.1 : Γ) * g * x.2 = h)] :
    (pr S ρ F g ≫ inc S ρ F g).hom (IndV.mk S.subtype ρ h a) =
      if ∃ x : S × F, (x.1 : Γ) * g * x.2 = h then IndV.mk S.subtype ρ h a else 0 := by
  change indLift (ConjugatedIntoSubgroup S F g).subtype (ρ.comp (cg S F g))
    (fun f : F => IndV.mk S.subtype ρ (g * f)) (indV_mk_mul_cg S ρ F g)
    (indLift S.subtype ρ (pFun S ρ F g) (pFun_subtype_mul S ρ F g) (IndV.mk S.subtype ρ h a)) = _
  rw [indLift_mk]
  split_ifs with e
  · obtain ⟨⟨s, f⟩, e⟩ := e
    rw [pFun_eq S ρ F s f e, indLift_mk, ← mk_mul S.subtype ρ s (g * f) (ρ s⁻¹ a)]
    simp [← e, mul_assoc]
  · simp [pFun_zero S ρ F e]

theorem exists_sum_doubleCoset_pr_inc (m : IndV S.subtype ρ) :
    ∃ s : Finset (DoubleCoset.Quotient (S : Set Γ) F), ∀ t, s ⊆ t →
      ∑ q ∈ t, (pr S ρ F q.out ≫ inc S ρ F q.out).hom m = m := by
  classical
  induction m using indV_induction with
  | h0 => exact ⟨∅, fun t _ => Finset.sum_eq_zero fun q _ => map_zero _⟩
  | hadd x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    refine ⟨s ∪ s', fun t ht => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hs t (Finset.union_subset_left ht), hs' t (Finset.union_subset_right ht)]
  | hmk h a =>
    refine ⟨{DoubleCoset.mk S F h}, fun t ht => ?_⟩
    rw [Finset.sum_eq_single_of_mem (DoubleCoset.mk S F h) (ht (Finset.mem_singleton_self _))]
    · rw [pr_comp_inc_apply_mk, if_pos]
      obtain ⟨s, hs, f, hf, e⟩ := (DoubleCoset.eq (H := S) (K := F) (b := h)).1
        (DoubleCoset.out_eq' (H := S) (K := F) (DoubleCoset.mk S F h))
      exact ⟨(⟨s, hs⟩, ⟨f, hf⟩), e.symm⟩
    · intro q _ hq
      rw [pr_comp_inc_apply_mk, if_neg]
      rintro ⟨⟨s, f⟩, e⟩
      apply hq
      rw [← DoubleCoset.out_eq' (H := S) (K := F) q]
      exact (DoubleCoset.eq (H := S) (K := F) (b := h)).2 ⟨s, s.2, f, f.2, e.symm⟩

theorem isZero_X [Finite F] (g : Γ) (n : ℕ)
    (hS : ∀ R : Subgroup S, Finite R → IsZero (groupHomology (Rep.of (ρ.comp R.subtype)) n)) :
    IsZero (groupHomology (X S ρ F g) n) := by
  classical
  have hR := hS (cg S F g).range
    (Finite.of_surjective _ (cg S F g).rangeRestrict_surjective)
  exact hR.of_iso (groupHomology.indIso _ _ n ≪≫
    groupHomology.mapIso (B := Rep.of (ρ.comp (cg S F g).range.subtype))
      (MonoidHom.ofInjective (cg_injective S F g)) (LinearEquiv.refl k A) (fun u => rfl) n)

theorem isZero_res [Finite F] (n : ℕ)
    (hS : ∀ R : Subgroup S, Finite R → IsZero (groupHomology (Rep.of (ρ.comp R.subtype)) n)) :
    IsZero (groupHomology (M S ρ F) n) :=
  isZero_of_decomp (fun q : DoubleCoset.Quotient (S : Set Γ) F => X S ρ F q.out)
    (fun q => pr S ρ F q.out) (fun q => inc S ρ F q.out) (exists_sum_doubleCoset_pr_inc S ρ F) n
    fun q => isZero_X S ρ F q.out n hS

end mackey

end ArtinAllFieldsLemmas.MackeyInductionAcyclic

theorem ArtinAllFieldsProofs.Dim.mackeyInd_holds : ArtinAllFieldsProofs.Dim.MackeyInd := by
  unfold ArtinAllFieldsProofs.Dim.MackeyInd ArtinAllFieldsProofs.Dim.Vanishes
  intro Γ _ S A _ ρ hA F hF i hi
  exact ArtinAllFieldsLemmas.MackeyInductionAcyclic.isZero_res S ρ F i fun R hR => hA R hR i hi
