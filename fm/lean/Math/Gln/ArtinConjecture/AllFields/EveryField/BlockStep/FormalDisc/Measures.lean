import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasures
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Idempotent
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CoefficientDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace Dv
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields.CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {O G A B κ : Type} [CommRing O] [CA.IsCNL O] [CommRing A] [CommRing B] [Field κ]

section
variable [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G] {l l' : G → O} (μ : Iwasawa O G)
include hG

theorem letter_lev (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup → O) : IsLetter fun g : G => c g :=
  fun _ => ⟨U, fun g u m => by simp [(QuotientGroup.eq_one_iff (N := U.toSubgroup) u).2 m]⟩

theorem integ_lev (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup → O) : integ μ (fun g : G => c g) = (proj U μ).coeff.sum fun g a => a * c g :=
  eq_of_forall_mk_eq (maximalIdeal O) fun n => Ideal.Quotient.eq.2 ((letter_lev U c).integ_spec μ n U c (by simp))

theorem letter_int (φ : LocallyConstant G ℤ) : IsLetter (fun g => (φ g : O)) ∧ ∀ μ : Iwasawa O G, integ μ (fun g => (φ g : O)) = integral μ φ := by
  obtain ⟨U, h⟩ := Integral.exists_inv φ
  have e : (fun g => (φ g : O)) = fun g : G => (φ (g : G ⧸ U.toSubgroup).out : O) := funext fun g => congrArg _ (h _ _ (by simp))
  rw [e]
  refine ⟨letter_lev U fun g => (φ g.out : O), fun μ => (integ_lev μ U fun g => (φ g.out : O)).trans ?_⟩
  rw [integral_eq h, Integral.lev_apply]
  exact @Finsupp.sum_fintype _ _ _ _ _ (_) _ _ (by simp) |>.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)

theorem ext_integ {μ ν : Iwasawa O G} (h : ∀ l, IsLetter l → integ μ l = integ ν l) : μ = ν :=
  integral_bijective.1 (AddMonoidHom.ext fun φ => by simpa only [(letter_int φ).2] using h _ (letter_int φ).1)

theorem exists_comb {ι : Type} [Finite ι] (μ : ι → Iwasawa O G) (h : IsLetter l) :
    ∃ (s : Finset (LocallyConstant G ℤ)) (c : _ → O), ∀ i, integ (μ i) l = ∑ φ ∈ s, c φ * integral (μ i) φ := by
  classical
  have := Fintype.ofFinite ι
  let N := Submodule.span O (Set.range fun φ i => integral (μ i) φ)
  suffices (fun i => integ (μ i) l) ∈ N by
    obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
    exact ⟨c.support, c, fun i => by simpa [Finsupp.sum] using congr($e i).symm⟩
  refine (Submodule.Quotient.mk_eq_zero N).1 (((maximalIdeal O).iInf_pow_smul_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top').le ((Submodule.mem_iInf _).2 fun n => ?_))
  obtain ⟨U, H⟩ := CyclicPatchedModules.LetterLinearForms.exists_openSubgroup_sub_mem_pow h n
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  let v := ∑ g : G ⧸ U.toSubgroup, l g.out • fun i => integral (μ i) (Integral.ind U g)
  have z : N.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero N).2 (N.sum_mem fun g _ => N.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
  suffices (fun i => integ (μ i) l) - v ∈ maximalIdeal O ^ n • (⊤ : Submodule O (ι → O)) by
    have := Submodule.smul_top_le_comap_smul_top _ N.mkQ this
    rwa [Submodule.mem_comap, map_sub, z, sub_zero] at this
  rw [pi_eq_sum_univ (_ - v)]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (by simpa [v, integral_ind, Finsupp.sum_fintype, mul_comm] using h.integ_spec (μ i) n U _ H) trivial

theorem integ_mul {r : ℕ} (a b : Fin r → G → O) (h : IsLetter l) (ha : ∀ i, IsLetter (a i)) (hb : ∀ i, IsLetter (b i)) (e : ∀ g k, l (g * k) = ∑ i, b i g * a i k) (ν) :
    integ (μ * ν) l = ∑ i, integ μ (a i) * integ ν (b i) := by
  have k (μ : Iwasawa O G) (c : Fin r → O) {a : Fin r → G → O} (h : ∀ i, IsLetter (a i)) : integ μ (fun g => ∑ i, c i * a i g) = ∑ i, c i * integ μ (a i) := by
    simpa [CyclicPatchedModules.conv] using CyclicPatchedModules.LetterLinearForms.conv_sum μ .univ c h 1
  rw [← h.integ_conv]; unfold CyclicPatchedModules.conv; simp only [e, k _ _ ha]; simp only [mul_comm (b _ _), k _ _ hb]

omit [Fact p.Prime] in
theorem integral_coeff (f : A →+* B) (μ : Iwasawa A G) (φ) : integral (mapCoeff G f μ) φ = f (integral μ φ) := integral_map f.toAddMonoidHom (by simp) φ

variable [PComplete p O]

scoped instance instIsCNLIwasawa : CA.IsCNL (Iwasawa O G) := {}

theorem integ_one : integ μ 1 = aug O G μ :=
  (CyclicPatchedModules.LetterLinearForms.cont (isLetter_const (1 : O))).eq (CyclicPatchedModules.LetterLinearForms.cont_pt (aug O G : Iwasawa O G →+* O)) (by simp [CyclicPatchedModules.LetterLinearForms.dirac (isLetter_const (1 : O))]) μ

variable (l) in
def wt : Iwasawa O G := integ (mapCoeff G (algebraMap O _) μ) fun g => algebraMap O _ (l g) * of O g

theorem letter_wt (h : IsLetter l) : IsLetter fun g => algebraMap O _ (l g) * of O g := (h.map (algebraMap O (Iwasawa O G))).mul isLetter_of

theorem integ_wt (h : IsLetter l) (h' : IsLetter l') : integ (wt l μ) l' = integ μ (l * l') := by
  have L := letter_wt h
  have lin := h'.integ_linear
  refine CyclicPatchedModules.LetterLinearForms.Cont.eq (F := fun μ => integ (wt l μ) l') ⟨fun _ _ => by simp only [wt, map_add, L.integ_linear.1, lin.1], fun n => ?_⟩ (CyclicPatchedModules.LetterLinearForms.cont (h.mul h')) (fun a g => ?_) μ
  · obtain ⟨U, a⟩ := h n
    obtain ⟨V, b⟩ := (CyclicPatchedModules.LetterLinearForms.cont h').2 n
    let I : Ideal (Iwasawa O G) := ⟨⟨⟨{ν | ∀ x, integ (x * ν) l' ∈ maximalIdeal O ^ n}, fun a b x => by simp only [mul_add, lin.1]; exact add_mem (a x) (b x)⟩,
      fun x => b _ (by simp)⟩, fun c _ m x => by simpa [mul_assoc] using m (x * c)⟩
    refine ⟨U ⊓ V, fun μ z => ?_⟩
    let c (g : G ⧸ (U ⊓ V).toSubgroup) := algebraMap O _ (l g.out) * of O g.out
    have := L.integ_congr_mod (𝔟 := I) (mapCoeff G (algebraMap O _) μ) (letter_lev _ c) fun g => by
      obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (U ⊓ V).toSubgroup g
      simp only [c, e]
      refine I.mul_sub_mul_mem (fun x => ?_) fun x => b _ (by simp [(QuotientGroup.eq_one_iff (N := V.toSubgroup) u.1).2 u.2.2])
      rw [← map_sub, mul_comm, ← Algebra.smul_def, lin.2]
      exact Ideal.mul_mem_right _ _ (sub_mem_comm_iff.1 (a g u u.2.1))
    rw [integ_lev, proj_mapCoeff, z] at this
    simpa [wt] using this 1
  · rw [wt, map_mul, mapCoeff_algebraMap, mapCoeff_of, CyclicPatchedModules.LetterLinearForms.dirac L, ← mul_assoc, ← map_mul, CyclicPatchedModules.LetterLinearForms.dirac h', CyclicPatchedModules.LetterLinearForms.dirac (h.mul h'), mul_assoc]; rfl

theorem aug_wt (h : IsLetter l) : aug O G (wt l μ) = integ μ l := by rw [← integ_one (p := p), integ_wt (l' := 1) μ h (isLetter_const 1), mul_one]

structure IsDisc (f : A →+* B) (X : Iwasawa A G →+* DiscRing₂ B) : Prop where
  const : ∀ a, X (algebraMap A _ a) = .C (f a)
  origin : ∀ μ, (X μ).constantCoeff = f (aug A G μ)
end

open MvPowerSeries in
theorem exists_series {E : ImagQuad p} {F : Fld E} (S : F.Lev) (A : Type) [CommRing A] [PComplete p A] : ∃ (r : ℕ) (e : MvPowerSeries (Fin r) A ≃ₐ[A] Iwasawa A (ClassGroupModTorsion S)),
    (∀ μ, constantCoeff (e.symm μ) = aug A _ μ) ∧ ∀ (κ : Type) [Field κ] (f : A →+* κ) Y Z, IsDisc f Y → IsDisc f Z → (∀ i, Y (e (X i)) = Z (e (X i))) → Y = Z := by
  obtain ⟨r, -, c, h⟩ := exists_coords S
  obtain ⟨e, h⟩ := h A
  refine ⟨r, e.symm, RingHom.congr_fun (ringHom_ext_basis (F := constantCoeff.comp e.toRingHom) (F' := (aug A _).toRingHom) c ⊥ (by simp [h]) (by simp [MvPowerSeries.algebraMap_apply]) (by simp [h])),
    fun κ _ f Y Z a b k => ringHom_ext_basis c (maximalIdeal _) (by simp [isUnit_iff_constantCoeff, a.origin]) (by simp [a.const, b.const]) fun i => ?_⟩
  simp [e.eq_symm_apply.2 (h i), k]

variable {E : ImagQuad p} {F : Fld E} {S : F.Lev}

open MvPowerSeries in
theorem IsDisc.lift [PComplete p A] {g : A →+* B} {π : B →+* κ} (su : Function.Surjective π) {Y : Iwasawa A (ClassGroupModTorsion S) →+* DiscRing₂ κ} (h : IsDisc (π.comp g) Y) :
    ∃ Z, IsDisc g Z ∧ (MvPowerSeries.map π).comp Z = Y := by
  obtain ⟨r, e, au, ext⟩ := exists_series S A
  have ex (i) : ∃ u : DiscRing₂ B, constantCoeff u = 0 ∧ MvPowerSeries.map π u = Y (e (X i)) := by
    obtain ⟨u, k⟩ : ∃ u : DiscRing₂ B, MvPowerSeries.map π u = Y (e (X i)) := su.comp_left _
    exact ⟨u - C (constantCoeff u), by simp, by rw [map_sub, map_C, ← constantCoeff_map, k, h.origin, ← au]; simp⟩
  choose u z hu using ex
  have s := hasSubst_of_constantCoeff_zero z
  have d : IsDisc g ((substAlgHom s).toRingHom.comp ((MvPowerSeries.map g).comp e.symm.toRingHom)) := by
    refine ⟨by simp [MvPowerSeries.algebraMap_apply], fun μ => ?_⟩
    have := constantCoeff_subst_eq_zero s z (f := MvPowerSeries.map g (e.symm μ) - C (g (aug A _ μ))) (by simp [au])
    simpa [subst_sub s, sub_eq_zero] using this
  exact ⟨_, d, ext κ (π.comp g) _ _ ⟨fun a => by rw [RingHom.comp_apply, d.const, map_C]; rfl, fun μ => congrArg π (d.origin μ)⟩ h (by simp [subst_X s, hu])⟩

open MvPowerSeries in
theorem exists_disc [PComplete p O] {m : ℕ} (J : O →+* κ) (L : Fin m → Iwasawa O (ClassGroupModTorsion S)) (z : ∀ i, aug O _ (L i) = 0) (k : Fin m → Fin 2)
    (ind : ∀ c : Fin m → κ, (∀ η : ClassGroupModTorsion S → O, IsLetter η → (∀ g h, η (g * h) = η g + η h) → ∑ i, c i * J (integ (L i) η) = 0) → ∀ i, c i = 0) :
    ∃ Y, IsDisc J Y ∧ ∀ i, Y (L i) = X (k i) := by
  obtain ⟨r, e, au, -⟩ := exists_series S O
  choose a ha using fun i => Ideal.mem_span_range_iff_exists_fun.1 (CA.ker_constantCoeff.le ((au _).trans (z i)))
  have co (i s) : coeff (.single s 1) (e.symm (L i)) = constantCoeff (a i s) := by
    rw [← ha, map_sum, Finset.sum_eq_single s] <;> simp +contextual [X_def, coeff_mul_monomial]
  obtain ⟨φ, h⟩ := exists_subst (L := fun i => MvPowerSeries.map J (e.symm (L i))) (c := fun i => X (k i)) (by simp [au, z])
    (Fintype.linearIndependent_iff.2 fun c h => ind c fun η l ad => by
      have one : IsLetter (1 : ClassGroupModTorsion S → O) := isLetter_const 1
      have d (i) : integ (L i) η = ∑ s, constantCoeff (a i s) * integ (e (X s)) η := by
        rw [← e.eq_symm_apply.1 (ha i), map_sum]
        refine (map_sum l.integ_linear.mk' ..).trans (Finset.sum_congr rfl fun s _ => ?_)
        simpa [integ_one (p := p), ← au] using integ_mul (e (a i s)) ![1, η] ![η, 1] l (by simp [l, one]) (by simp [l, one]) (by simp [ad]) (e (X s))
      have h (s) : ∑ i, c i * J (constantCoeff (a i s)) = 0 := by simpa [co] using congrFun h s
      simp only [d, map_sum, Finset.mul_sum, map_mul, ← mul_assoc]
      rw [Finset.sum_comm]; simp [← Finset.sum_mul, h]) (by simp)
  have hC (c) : φ (C c) = C c := φ.commutes c
  have loc (f) : constantCoeff (φ f) = constantCoeff f := by
    by_contra ne
    have : IsUnit (C (constantCoeff (φ f)) - f) := by simpa [isUnit_iff_constantCoeff, sub_eq_zero]
    simpa [isUnit_iff_constantCoeff, hC] using this.map φ
  exact ⟨φ.toRingHom.comp ((MvPowerSeries.map J).comp e.symm.toRingHom), ⟨by simp [MvPowerSeries.algebraMap_apply, hC], by simp [loc, au]⟩, h⟩

end Dv

end ArtinAllFields.EF.BlockStep₂
