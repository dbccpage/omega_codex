import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.PowerSeriesFramings
section

open scoped Classical
open ArithmeticGroupCohomology MvPolynomial
noncomputable section
namespace DerivedPatching.IwahoriInclusionTrace
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)}
  {I : Set (AdelicSymplecticBasics.Pl F)} {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
theorem psi_one (w : AdelicSymplecticBasics.Pl F) : psi w ((1 : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S) w) = 1 :=
  funext fun g => by rw [IwahoriCharacterSystem.psi_eq]; simp
theorem chi_one (Y : PGL2IwahoriSystem S D 1 I ϖ) (k : Y.L.K) : (Y.L.χ k : S) = 1 := by
  obtain ⟨k, hk⟩ := k
  have h1 := hk
  rw [Y.hK] at h1
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 h1
  rw [Y.hχ g hg hk]
  exact Finset.prod_eq_one fun w _ => by rw [psi_one]; rfl
section
variable {N : Type} [AddCommGroup N] [Module S N] (Y : PGL2IwahoriSystem S D 1 I ϖ)
theorem fn_inv (f : Fn Y.a N) {k : PGa F} (hk : k ∈ Y.L.K) (x : PGa F) : f.val (x * k) = f.val x := by
  have := f.2 ⟨k, hk⟩ x
  rwa [chi_one, one_smul] at this
theorem mem_sub_of {f : PGa F → N} (h : ∀ k ∈ Y.L.K, ∀ x, f (x * k) = f x) : f ∈ Y.L.sub N :=
  fun k g => by rw [chi_one, one_smul]; exact h _ k.2 _
theorem loc_K {w : AdelicSymplecticBasics.Pl F} {y : TameTaylorWilesSystems.Gv w 2} (hy : y ∈ IwahoriLevelOn D w) : localToAdelicPGL w y ∈ Y.L.K := by
  rw [Y.hK]; exact ⟨_, IwahoriCharacterSystem.loc_mem hy, rfl⟩
theorem X_val (w : I) (f : Fn Y.a N) : ((X w : MvPolynomial I S) • f).val =
    transl N (hkE w.1 (IwahoriLevelOn D w.1) (1 : TameTaylorWilesSystems.Gv w.1 2 → S) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1))) f.val := by
  have e := Y.hop w
  have e2 : (if w.1 ∈ D then psi w.1 ((1 : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S) w.1) else 1) = 1 := by
    split_ifs
    · exact psi_one _
    · rfl
  rw [e2] at e
  exact Level.Act.congr N e f.2
end
variable {𝔟 : Ideal S}
theorem translation_hecke_element_eq_hecke_operator {w : AdelicSymplecticBasics.Pl F} {J : Subgroup (TameTaylorWilesSystems.Gv w 2)} {δ : TameTaylorWilesSystems.Gv w 2} (hf : Finite (J ⧸ TameTaylorWilesSystems.cap J J δ))
    (f : PGa F → S ⧸ 𝔟) : transl (S ⧸ 𝔟) (hkE w J (1 : TameTaylorWilesSystems.Gv w 2 → S) δ) f = TameTaylorWilesSystems.hkR (localRightTranslation w (S ⧸ 𝔟)) J J 1 δ f := by
  let := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  funext x
  rw [hecke_operator_apply_eq_sum]
  simp only [hkE, finsum_eq_sum_of_fintype, map_sum, LinearMap.sum_apply, Finset.sum_apply, transl_single,
    Pi.one_apply, one_smul]
theorem UV (Y : PGL2IwahoriSystem S D 1 I ϖ) (w : I) (f : Fn Y.a (S ⧸ 𝔟)) : ((X w : MvPolynomial I S) • f).val =
    TameTaylorWilesSystems.hkR (localRightTranslation w.1 (S ⧸ 𝔟)) (IwahoriLevelOn D w.1) (IwahoriLevelOn D w.1) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) f.val :=
  (X_val Y w f).trans (translation_hecke_element_eq_hecke_operator (PrimaryPartComplex.fin_J D w.1 _) f.val)
theorem iwahoriLevelOn_insert_of_ne {v w : AdelicSymplecticBasics.Pl F} (h : w ≠ v) : IwahoriLevelOn (insert v D) w = IwahoriLevelOn D w := by
  simp [IwahoriLevelOn, Finset.mem_insert, h]
theorem Jw_insert_self_eq_iwahori (v : AdelicSymplecticBasics.Pl F) : IwahoriLevelOn (insert v D) v = TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 := if_pos (Finset.mem_insert_self _ _)
theorem iwahoriLevelOn_of_not_mem {v : AdelicSymplecticBasics.Pl F} (hv : v ∉ D) : IwahoriLevelOn D v = TameTaylorWilesSystems.Kx v 2 := if_neg hv
variable {v : I} (hv : v.1 ∉ D) (Y₀ : PGL2IwahoriSystem S D 1 I ϖ) (Y₁ : PGL2IwahoriSystem S (insert v.1 D) 1 I ϖ)
include hv
theorem K_le : Y₁.L.K ≤ Y₀.L.K := by
  rw [Y₁.hK, Y₀.hK]
  refine Subgroup.map_mono fun g hg => IwahoriCharacterSystem.mem_prod.2 fun w => ?_
  have h := IwahoriCharacterSystem.mem_prod.1 hg w
  by_cases e : w = v.1
  · subst e; rw [Jw_insert_self_eq_iwahori] at h; rw [iwahoriLevelOn_of_not_mem hv]; exact iwahori_le_integralGL_two h
  · rwa [iwahoriLevelOn_insert_of_ne e] at h
theorem dec {g : GLa F 2} (hg : g ∈ prodGL (IwahoriLevelOn D)) : ∃ y ∈ TameTaylorWilesSystems.Kx v.1 2, ∃ h ∈ Y₁.L.K,
    Matrix.ProjGenLinGroup.mk g = localToAdelicPGL v.1 y * h ∧ ∀ z, Commute h (localToAdelicPGL v.1 z) := by
  have hy := IwahoriCharacterSystem.mem_prod.1 hg v.1
  rw [iwahoriLevelOn_of_not_mem hv] at hy
  refine ⟨localComponentGL v.1 g, hy, Matrix.ProjGenLinGroup.mk ((localToAdelicGL v.1 (localComponentGL v.1 g))⁻¹ * g), ?_, ?_, fun z => ?_⟩
  · rw [Y₁.hK]
    refine ⟨_, IwahoriCharacterSystem.mem_prod.2 fun w => ?_, rfl⟩
    by_cases e : w = v.1
    · subst e
      rw [map_mul, map_inv, IwahoriCharacterSystem.cmp_loc, inv_mul_cancel]; exact one_mem _
    · rw [map_mul, map_inv, IwahoriCharacterSystem.cmp_loc_ne e, inv_one, one_mul, iwahoriLevelOn_insert_of_ne e]; exact IwahoriCharacterSystem.mem_prod.1 hg w
  · show Matrix.ProjGenLinGroup.mk g = Matrix.ProjGenLinGroup.mk _ * Matrix.ProjGenLinGroup.mk _
    rw [← map_mul]; simp
  · refine Commute.map (IwahoriCharacterSystem.comm_of fun u => ?_) Matrix.ProjGenLinGroup.mk
    by_cases e : u = v.1
    · subst e
      rw [map_mul, map_inv, IwahoriCharacterSystem.cmp_loc, inv_mul_cancel]; exact Commute.one_left _
    · rw [IwahoriCharacterSystem.cmp_loc_ne e]; exact Commute.one_right _
def inc (𝔟 : Ideal S) : Fn Y₀.a (S ⧸ 𝔟) →+ Fn Y₁.a (S ⧸ 𝔟) where
  toFun f := ⟨f.val, mem_sub_of Y₁ fun _ hk x => fn_inv Y₀ f (K_le hv Y₀ Y₁ hk) x⟩
  map_zero' := rfl
  map_add' _ _ := rfl
omit hv in
theorem mem_iwahori_invariants (m : Fn Y₁.a (S ⧸ 𝔟)) : m.val ∈ TameTaylorWilesSystems.Iso (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 :=
  TameTaylorWilesSystems.ParahoricHeckeTheory.iso_iff.2 fun u hu => funext fun x => fn_inv Y₁ m (loc_K Y₁ (by rw [Jw_insert_self_eq_iwahori]; exact hu)) x
theorem mem_maximal_compact_invariants (y : Fn Y₀.a (S ⧸ 𝔟)) : y.val ∈ TameTaylorWilesSystems.Iso (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.Kx v.1 2) 1 :=
  TameTaylorWilesSystems.ParahoricHeckeTheory.iso_iff.2 fun u hu => funext fun x => fn_inv Y₀ y (loc_K Y₀ (by rw [iwahoriLevelOn_of_not_mem hv]; exact hu)) x
theorem iwahori_trace_mem_level_submodule (m : Fn Y₁.a (S ⧸ 𝔟)) :
    TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.Kx v.1 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 1 m.val ∈ Y₀.L.sub (S ⧸ 𝔟) := by
  refine mem_sub_of Y₀ fun k hk x => ?_
  rw [Y₀.hK] at hk
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hk
  obtain ⟨y, hy, h, hh, e, hc⟩ := dec hv Y₁ hg
  rw [e, ← mul_assoc, hecke_operator_apply_mul_right (TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ _) h hc]
  have e2 : (fun z => m.val (z * h)) = m.val := funext fun z => fn_inv Y₁ m hh z
  rw [e2]
  exact congrFun (TameTaylorWilesSystems.ParahoricHeckeTheory.iso_iff.1 (hk_mem (TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ _) (mem_iwahori_invariants Y₁ m)) y hy) x
def trc (𝔟 : Ideal S) : Fn Y₁.a (S ⧸ 𝔟) →+ Fn Y₀.a (S ⧸ 𝔟) where
  toFun m := ⟨_, iwahori_trace_mem_level_submodule hv Y₀ Y₁ m⟩
  map_zero' := Subtype.ext (map_zero (TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.Kx v.1 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 1))
  map_add' m m' := Subtype.ext (map_add (TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.Kx v.1 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 1) m.val m'.val)
omit hv in
theorem U_val (m : Fn Y₁.a (S ⧸ 𝔟)) : ((X v : MvPolynomial I S) • m).val =
    TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ v) (TameTaylorWilesSystems.firstS 2 1)) m.val := by
  rw [UV Y₁ v m, Jw_insert_self_eq_iwahori]
theorem T_val (y : Fn Y₀.a (S ⧸ 𝔟)) : ((X v : MvPolynomial I S) • y).val =
    TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.Kx v.1 2) (TameTaylorWilesSystems.Kx v.1 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ v) (TameTaylorWilesSystems.firstS 2 1)) y.val := by
  rw [UV Y₀ v y, iwahoriLevelOn_of_not_mem hv]
variable (hab : (Ideal.absNorm v.1.asIdeal : S ⧸ 𝔟) = 1) (hϖ : TameTaylorWilesSystems.Unif (ϖ v))
include hab hϖ
theorem s_val (m : Fn Y₁.a (S ⧸ 𝔟)) : (sO (inc hv Y₀ Y₁ 𝔟) (trc hv Y₀ Y₁ 𝔟) m).val =
    TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 (localSwapMatrix v.1) m.val := by
  show TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.Kx v.1 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 1 m.val - m.val = _
  rw [tr_eq hab hϖ (mem_iwahori_invariants Y₁ m), add_sub_cancel_left]
theorem mA (m : Fn Y₁.a (S ⧸ 𝔟)) : (X v : MvPolynomial I S) • sO (inc hv Y₀ Y₁ 𝔟) (trc hv Y₀ Y₁ 𝔟)
    ((X v : MvPolynomial I S) • sO (inc hv Y₀ Y₁ 𝔟) (trc hv Y₀ Y₁ 𝔟) m) = m := by
  refine Subtype.ext ?_
  show Fn.val _ = m.val
  rw [U_val, s_val hv Y₀ Y₁ hab hϖ, U_val, s_val hv Y₀ Y₁ hab hϖ]
  exact rel_A hab (mem_iwahori_invariants Y₁ m)
theorem mI (y : Fn Y₀.a (S ⧸ 𝔟)) : inc hv Y₀ Y₁ 𝔟 ((X v : MvPolynomial I S) • y) =
    (X v : MvPolynomial I S) • inc hv Y₀ Y₁ 𝔟 y +
      sO (inc hv Y₀ Y₁ 𝔟) (trc hv Y₀ Y₁ 𝔟) ((X v : MvPolynomial I S) • inc hv Y₀ Y₁ 𝔟 y) := by
  refine Subtype.ext ?_
  have e : (inc hv Y₀ Y₁ 𝔟 ((X v : MvPolynomial I S) • y)).val = ((X v : MvPolynomial I S) • y).val := rfl
  show Fn.val _ = Fn.val _ + Fn.val _
  rw [e, T_val hv Y₀, s_val hv Y₀ Y₁ hab hϖ, U_val]
  exact iwahoriHecke_relation_swap_diagonalPower hab hϖ (mem_maximal_compact_invariants hv Y₀ y)
theorem mT (y : Fn Y₀.a (S ⧸ 𝔟)) : trc hv Y₀ Y₁ 𝔟 (inc hv Y₀ Y₁ 𝔟 y) = y + y := by
  refine Subtype.ext ?_
  show TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.Kx v.1 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 1 y.val = y.val + y.val
  rw [tr_eq hab hϖ (iso_le (mem_maximal_compact_invariants hv Y₀ y)), iwahoriHecke_swap_eq_self_of_spherical hab (mem_maximal_compact_invariants hv Y₀ y)]
omit hab hϖ
variable {Γ : Type} [Group Γ] (ι : Γ →* PGa F)
theorem inc_eqv (γ : Γ) (f : Fn Y₀.a (S ⧸ 𝔟)) : inc hv Y₀ Y₁ 𝔟 ((coef Y₀.a (S ⧸ 𝔟) ι).ρ γ f) =
    (coef Y₁.a (S ⧸ 𝔟) ι).ρ γ (inc hv Y₀ Y₁ 𝔟 f) := rfl
theorem iwahori_trace_equivariant (γ : Γ) (m : Fn Y₁.a (S ⧸ 𝔟)) : trc hv Y₀ Y₁ 𝔟 ((coef Y₁.a (S ⧸ 𝔟) ι).ρ γ m) =
    (coef Y₀.a (S ⧸ 𝔟) ι).ρ γ (trc hv Y₀ Y₁ 𝔟 m) :=
  Subtype.ext (funext fun g => (hecke_operator_apply_mul_left (TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ _) _ m.val g).symm)
omit hv in
theorem lin_gen {M M' : Type} [AddCommGroup M] [Module (MvPolynomial I S) M] [AddCommGroup M']
    [Module (MvPolynomial I S) M'] (φ : M →+ M') (hC : ∀ s x, φ ((C s : MvPolynomial I S) • x) = (C s : MvPolynomial I S) • φ x)
    (hX : ∀ w : I, w ≠ v → ∀ x, φ ((X w : MvPolynomial I S) • x) = (X w : MvPolynomial I S) • φ x)
    {f : MvPolynomial I S} (hf : f ∈ supported S ({v}ᶜ : Set I)) : ∀ x, φ (f • x) = f • φ x := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem p hp => obtain ⟨w, hw, rfl⟩ := hp; exact hX w hw
  | algebraMap s => exact hC s
  | add a b _ _ ha hb => intro x; rw [add_smul, map_add, ha, hb, add_smul]
  | mul a b _ _ ha hb => intro x; rw [mul_smul, ha, hb, mul_smul]
theorem inc_f {f : MvPolynomial I S} (hf : f ∈ supported S ({v}ᶜ : Set I)) (y : Fn Y₀.a (S ⧸ 𝔟)) :
    inc hv Y₀ Y₁ 𝔟 (f • y) = f • inc hv Y₀ Y₁ 𝔟 y := by
  refine lin_gen (inc hv Y₀ Y₁ 𝔟) (fun s x => ?_) (fun w hw x => ?_) hf y
  · have e1 : (C s : MvPolynomial I S) • x = s • x := algebraMap_smul _ s x
    have e2 : (C s : MvPolynomial I S) • inc hv Y₀ Y₁ 𝔟 x = s • inc hv Y₀ Y₁ 𝔟 x := algebraMap_smul _ s _
    rw [e1, e2]; rfl
  · refine Subtype.ext ?_
    have e : (inc hv Y₀ Y₁ 𝔟 ((X w : MvPolynomial I S) • x)).val = ((X w : MvPolynomial I S) • x).val := rfl
    show Fn.val _ = Fn.val _
    rw [e, X_val Y₀, X_val Y₁, iwahoriLevelOn_insert_of_ne fun e => hw (Subtype.ext e)]
    rfl
theorem levelTrace_smul_supported {f : MvPolynomial I S} (hf : f ∈ supported S ({v}ᶜ : Set I)) (m : Fn Y₁.a (S ⧸ 𝔟)) :
    trc hv Y₀ Y₁ 𝔟 (f • m) = f • trc hv Y₀ Y₁ 𝔟 m := by
  refine lin_gen (trc hv Y₀ Y₁ 𝔟) (fun s x => ?_) (fun w hw x => ?_) hf m
  · have e1 : (C s : MvPolynomial I S) • x = s • x := algebraMap_smul _ s x
    have e2 : (C s : MvPolynomial I S) • trc hv Y₀ Y₁ 𝔟 x = s • trc hv Y₀ Y₁ 𝔟 x := algebraMap_smul _ s _
    rw [e1, e2]
    exact Subtype.ext (LinearMap.map_smul_of_tower
      (TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.Kx v.1 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 1) s x.val)
  · have hw' : w.1 ≠ v.1 := fun e => hw (Subtype.ext e)
    refine Subtype.ext ?_
    show TameTaylorWilesSystems.hkR (localRightTranslation v.1 (S ⧸ 𝔟)) (TameTaylorWilesSystems.Kx v.1 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2) 1 1 (Fn.val _) = Fn.val _
    rw [UV Y₁, UV Y₀, iwahoriLevelOn_insert_of_ne hw']
    exact hecke_operator_comm_of_ne_places hw' (TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ _) (PrimaryPartComplex.fin_J D w.1 _) x.val
end DerivedPatching.IwahoriInclusionTrace
end
end
section

open scoped Classical
open ArithmeticGroupCohomology MvPolynomial LocalLiftingRing
noncomputable section
namespace DerivedPatching.IwahoriInclusionTrace
section mx
variable {R k I : Type} [CommRing R] [CommRing k]
theorem maximal_ideal_eq_away_sup_span_X_sub_C (κ : R →+* k) (a : I → R) (v : I) : RingHom.ker (κ.comp (eval₂Hom (RingHom.id R) a)) =
    Ideal.span {f | f ∈ supported R ({v}ᶜ : Set I) ∧ f ∈ RingHom.ker (κ.comp (eval₂Hom (RingHom.id R) a))} ⊔
      Ideal.span {X v - C (a v)} := by
  let σ : MvPolynomial I R →ₐ[R] MvPolynomial I R := aeval fun w => if w = v then C (a v) else X w
  have hC : ∀ r, σ (C r) = C r := fun r => σ.commutes r
  have hX : ∀ w, σ (X w) = if w = v then C (a v) else X w := fun w => aeval_X _ w
  have hs : ∀ f, σ f ∈ supported R ({v}ᶜ : Set I) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C r => rw [hC]; exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p w hp =>
      rw [map_mul, hX]
      refine mul_mem hp ?_
      split_ifs with e
      · exact Subalgebra.algebraMap_mem _ _
      · rw [supported_eq_adjoin_X]; exact Algebra.subset_adjoin ⟨w, e, rfl⟩
  have he : (eval₂Hom (RingHom.id R) a).comp σ.toRingHom = eval₂Hom (RingHom.id R) a := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun w => ?_
    · show eval₂Hom (RingHom.id R) a (σ (C r)) = _
      rw [hC]
    · show eval₂Hom (RingHom.id R) a (σ (X w)) = _
      rw [hX]; split_ifs with e
      · subst e; simp
      · simp
  have hq : ∀ f, f - σ f ∈ Ideal.span {(X v - C (a v) : MvPolynomial I R)} := fun f => by
    induction f using MvPolynomial.induction_on with
    | C r => rw [hC, sub_self]; exact zero_mem _
    | add p q hp hq => rw [map_add, add_sub_add_comm]; exact add_mem hp hq
    | mul_X p w hp =>
      rw [map_mul, hX, show p * X w - σ p * (if w = v then C (a v) else X w) =
        (p - σ p) * X w + σ p * (X w - if w = v then C (a v) else X w) by ring]
      refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
      split_ifs with e
      · subst e; exact Ideal.subset_span rfl
      · rw [sub_self]; exact zero_mem _
  refine le_antisymm (fun f hf => ?_) (sup_le (Ideal.span_le.2 fun f hf => hf.2) ?_)
  · rw [show f = σ f + (f - σ f) by ring]
    refine Submodule.add_mem_sup (Ideal.subset_span ⟨hs f, ?_⟩) (hq f)
    rw [RingHom.mem_ker, RingHom.comp_apply] at hf ⊢
    rw [← hf]; exact congrArg κ (RingHom.congr_fun he f)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp
theorem eval_off (a a' : I → R) (v : I) (h : ∀ w, w ≠ v → a w = a' w) {f : MvPolynomial I R}
    (hf : f ∈ supported R ({v}ᶜ : Set I)) : eval₂Hom (RingHom.id R) a f = eval₂Hom (RingHom.id R) a' f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem p hp => obtain ⟨w, hw, rfl⟩ := hp; simp [h w hw]
  | algebraMap s => simp [MvPolynomial.algebraMap_eq]
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq]
  | mul p q _ _ hp hq => rw [map_mul, map_mul, hp, hq]
end mx
theorem exists_primary_addEquiv_of_linearEquiv {T M M' : Type} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M']
    (𝔪 : Ideal T) (e : M ≃ₗ[T] M') : ∃ e' : PrimaryPart 𝔪 M ≃+ PrimaryPart 𝔪 M', ∀ (t : T) x, e' (t • x) = t • e' x := by
  have h : ∀ {P Q : Type} [AddCommGroup P] [Module T P] [AddCommGroup Q] [Module T Q] (g : P ≃ₗ[T] Q) {x : P},
      x ∈ PrimaryPart 𝔪 P → g x ∈ PrimaryPart 𝔪 Q := fun g x hx => PrimaryPartComplex.mem_Prm.2 fun f hf => by
    obtain ⟨n, e⟩ := PrimaryPartComplex.mem_Prm.1 hx f hf
    exact ⟨n, by rw [← map_smul, e, map_zero]⟩
  exact ⟨{ toFun := fun x => ⟨e x.1, h e x.2⟩
           invFun := fun x => ⟨e.symm x.1, h e.symm x.2⟩
           left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
           right_inv := fun x => Subtype.ext (e.apply_symm_apply _)
           map_add' := fun x y => Subtype.ext (map_add e _ _) }, fun t x => Subtype.ext (map_smul e _ _)⟩
theorem exists_primary_addEquiv_trans {T M₁ M₂ M₃ M₄ : Type} [CommRing T] [AddCommGroup M₁] [Module T M₁] [AddCommGroup M₂] [Module T M₂]
    [AddCommGroup M₃] [Module T M₃] [AddCommGroup M₄] [Module T M₄] {𝔪 𝔪' : Ideal T} {P : Set T}
    (e₁ : M₁ ≃ₗ[T] M₂) (e₀ : M₃ ≃ₗ[T] M₄) (E' : PrimaryPart 𝔪 M₂ ≃+ PrimaryPart 𝔪' M₃) (h : ∀ f ∈ P, ∀ x, E' (f • x) = f • E' x) :
    ∃ e : PrimaryPart 𝔪 M₁ ≃+ PrimaryPart 𝔪' M₄, ∀ f ∈ P, ∀ x, e (f • x) = f • e x := by
  obtain ⟨A₁, hA₁⟩ := exists_primary_addEquiv_of_linearEquiv 𝔪 e₁
  obtain ⟨A₀, hA₀⟩ := exists_primary_addEquiv_of_linearEquiv 𝔪' e₀
  refine ⟨(A₁.trans E').trans A₀, fun f hf x => ?_⟩
  show A₀ (E' (A₁ (f • x))) = _
  rw [hA₁, h f hf, hA₀]
  rfl
section oe
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem isUnit_of_residue_ne_zero₅ {x : OE E} (h : rs E x ≠ 0) : IsUnit x := unit_iff.2 (mt residue_eq_zero_iff_norm_lt_one₃.2 h)
theorem residue_natCast_prime_eq_zero : rs E (l : OE E) = 0 := residue_eq_zero_iff_norm_lt_one₃.2 norm_natCast_coefficientRing_lt_one
theorem two_unit (h : 5 < l) : IsUnit (2 : OE E) := by
  refine isUnit_of_residue_ne_zero₅ fun h2 => ?_
  obtain ⟨k, hk⟩ := ((Fact.out : l.Prime).eq_two_or_odd').resolve_left (by omega)
  have e : (1 : OE E) = (l : OE E) - 2 * k := by
    have : (l : OE E) = ((2 * k + 1 : ℕ) : OE E) := congrArg Nat.cast hk
    rw [this]; push_cast; ring
  have := congrArg (rs E) e
  rw [map_sub, map_mul, residue_natCast_prime_eq_zero, h2, zero_mul, sub_zero, map_one] at this
  exact one_ne_zero this
theorem l_nil {𝔟 : Ideal (OE E)} (hfin : Finite (OE E ⧸ 𝔟)) : ∃ r : ℕ, ∀ x : OE E ⧸ 𝔟, l ^ r • x = 0 := by
  obtain ⟨n, m, hnm, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (Ideal.Quotient.mk 𝔟 (l : OE E)) ^ n)
  wlog hlt : n < m generalizing n m
  · exact this m n hnm.symm e.symm (by omega)
  have h1 : (l : OE E) ^ n * (1 - (l : OE E) ^ (m - n)) ∈ 𝔟 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, mul_sub, mul_one, ← pow_add, map_sub, map_pow, map_pow,
      Nat.add_sub_cancel' hlt.le]
    exact sub_eq_zero.2 e
  have hu : IsUnit (1 - (l : OE E) ^ (m - n)) := isUnit_of_residue_ne_zero₅ (by
    rw [map_sub, map_one, map_pow, residue_natCast_prime_eq_zero, zero_pow (by omega), sub_zero]; exact one_ne_zero)
  have h2 : (l : OE E) ^ n ∈ 𝔟 := by
    rw [mul_comm] at h1; exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h1
  refine ⟨n, fun x => ?_⟩
  rw [nsmul_eq_mul, Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk 𝔟), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem.2 h2, zero_mul]
end oe
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {D : Finset (AdelicSymplecticBasics.Pl F)}
  {I : Set (AdelicSymplecticBasics.Pl F)} {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {v : I} {𝔟 : Ideal S}
variable (hv : v.1 ∉ D) (Y₀ : PGL2IwahoriSystem S D 1 I ϖ) (Y₁ : PGL2IwahoriSystem S (insert v.1 D) 1 I ϖ) (j : ℕ)
def iH (𝔟 : Ideal S) : (InhomogeneousCochainComplex₂ (coef Y₀.a (S ⧸ 𝔟) (rationalToAdelicPGL F))).H ⊥ j →+ (InhomogeneousCochainComplex₂ (coef Y₁.a (S ⧸ 𝔟) (rationalToAdelicPGL F))).H ⊥ j :=
  GroupCohomologyMap₂ (inc hv Y₀ Y₁ 𝔟) (inc_eqv hv Y₀ Y₁ (rationalToAdelicPGL F)) j
def tH (𝔟 : Ideal S) : (InhomogeneousCochainComplex₂ (coef Y₁.a (S ⧸ 𝔟) (rationalToAdelicPGL F))).H ⊥ j →+ (InhomogeneousCochainComplex₂ (coef Y₀.a (S ⧸ 𝔟) (rationalToAdelicPGL F))).H ⊥ j :=
  GroupCohomologyMap₂ (trc hv Y₀ Y₁ 𝔟) (iwahori_trace_equivariant hv Y₀ Y₁ (rationalToAdelicPGL F)) j
theorem iH_f {f : MvPolynomial I S} (hf : f ∈ supported S ({v}ᶜ : Set I)) (y) :
    iH hv Y₀ Y₁ j 𝔟 (f • y) = f • iH hv Y₀ Y₁ j 𝔟 y := lin_H _ (inc_f hv Y₀ Y₁ hf) j y
theorem tH_f {f : MvPolynomial I S} (hf : f ∈ supported S ({v}ᶜ : Set I)) (x) :
    tH hv Y₀ Y₁ j 𝔟 (f • x) = f • tH hv Y₀ Y₁ j 𝔟 x := lin_H _ (levelTrace_smul_supported hv Y₀ Y₁ hf) j x
variable (hab : (Ideal.absNorm v.1.asIdeal : S ⧸ 𝔟) = 1) (hϖ : TameTaylorWilesSystems.Unif (ϖ v))
include hab hϖ
theorem tiH (y) : tH hv Y₀ Y₁ j 𝔟 (iH hv Y₀ Y₁ j 𝔟 y) = y + y := HC_HC_eq_add_self _ _ (mT hv Y₀ Y₁ hab hϖ) j y
theorem hAH (x) : (X v : MvPolynomial I S) • sO (iH hv Y₀ Y₁ j 𝔟) (tH hv Y₀ Y₁ j 𝔟)
    ((X v : MvPolynomial I S) • sO (iH hv Y₀ Y₁ j 𝔟) (tH hv Y₀ Y₁ j 𝔟) x) = x :=
  smul_incl_trace_sub_id_involutive_cohomology _ _ (mA hv Y₀ Y₁ hab hϖ) j x
theorem iuH (y) : iH hv Y₀ Y₁ j 𝔟 ((X v : MvPolynomial I S) • y) = (X v : MvPolynomial I S) • iH hv Y₀ Y₁ j 𝔟 y +
    sO (iH hv Y₀ Y₁ j 𝔟) (tH hv Y₀ Y₁ j 𝔟) ((X v : MvPolynomial I S) • iH hv Y₀ Y₁ j 𝔟 y) :=
  HC_smul_eq_smul_add_sO (R := coef Y₀.a (S ⧸ 𝔟) (rationalToAdelicPGL F)) (R' := coef Y₁.a (S ⧸ 𝔟) (rationalToAdelicPGL F)) (a := inc hv Y₀ Y₁ 𝔟)
    (b := trc hv Y₀ Y₁ 𝔟) _ _ (mI hv Y₀ Y₁ hab hϖ) j y
omit hab hϖ
include hv in
theorem core (hab : (Ideal.absNorm v.1.asIdeal : S ⧸ 𝔟) = 1) (hϖ : TameTaylorWilesSystems.Unif (ϖ v)) {G : Set (MvPolynomial I S)}
    (hG : G ⊆ supported S ({v}ᶜ : Set I)) {α β τ d c : S} (ab : (C α * C β - 1 : MvPolynomial I S) ∈ Ideal.span G)
    (sm : (C α + C β - C τ : MvPolynomial I S) ∈ Ideal.span G) (dif : (C d * (C α - C β) : MvPolynomial I S) = 1)
    (two : (C c * 2 : MvPolynomial I S) = 1)
    [Finite ((InhomogeneousCochainComplex₂ (coef Y₁.a (S ⧸ 𝔟) (rationalToAdelicPGL F))).H ⊥ j)] :
    ∃ e : PrimaryPart (Ideal.span G ⊔ Ideal.span {X v - C α}) ((InhomogeneousCochainComplex₂ (coef Y₁.a (S ⧸ 𝔟) (rationalToAdelicPGL F))).H ⊥ j) ≃+
      PrimaryPart (Ideal.span G ⊔ Ideal.span {X v - C τ}) ((InhomogeneousCochainComplex₂ (coef Y₀.a (S ⧸ 𝔟) (rationalToAdelicPGL F))).H ⊥ j),
      ∀ f ∈ supported S ({v}ᶜ : Set I), ∀ x, e (f • x) = f • e x := by
  have hCt : ∀ x : S, (C x : MvPolynomial I S) ∈ (supported S ({v}ᶜ : Set I)).toSubring :=
    fun x => Subalgebra.algebraMap_mem _ x
  obtain ⟨u', Dt⟩ := dat_of (Tp := (supported S ({v}ᶜ : Set I)).toSubring) (G := G)
    (u := (X v : MvPolynomial I S)) (α := C α) (β := C β) (τ := C τ) (d := C d)
    (i := iH hv Y₀ Y₁ j 𝔟) (t := tH hv Y₀ Y₁ j 𝔟) hG (hCt _) (hCt _) (hCt _)
    (fun f hf y => iH_f hv Y₀ Y₁ j hf y) (fun f hf x => tH_f hv Y₀ Y₁ j hf x)
    (tiH hv Y₀ Y₁ j hab hϖ)
    (fun y hy => by
      rw [← one_smul (MvPolynomial I S) y, ← two, mul_smul, two_smul, hy, smul_zero])
    (hAH hv Y₀ Y₁ j hab hϖ) (iuH hv Y₀ Y₁ j hab hϖ) ab sm dif
  exact exists_primary_addEquiv_span_sup Dt
end DerivedPatching.IwahoriInclusionTrace
end
end
section

open scoped Classical
open ArithmeticGroupCohomology MvPolynomial LocalLiftingRing
noncomputable section
open DerivedPatching.IwahoriInclusionTrace in
theorem DerivedPatching.iwahori_to_spherical_level (hf : DerivedPatching.A1f) : DerivedPatching.A1l := by
  intro l _ E F _ D I ϖ v Y₀ Y₁ a₀ a₁ β 𝔟 j _ hB hL hϖ hv hfin hq hoff hne hab hsum
  have hfH := (hf l F (OE E) _ _ _ _ Y₁ (OE E ⧸ 𝔟) j Fact.out hB hL hfin (l_nil hfin)).1
  have habN : (Ideal.absNorm v.1.asIdeal : OE E ⧸ 𝔟) = 1 := by
    have := Ideal.Quotient.eq.2 hq
    simpa using this
  obtain ⟨e₀⟩ := DerivedPatching.PrimaryPartComplex.hEq Y₀.a (OE E ⧸ 𝔟) (rationalToAdelicPGL F) j
  obtain ⟨e₁⟩ := DerivedPatching.PrimaryPartComplex.hEq Y₁.a (OE E ⧸ 𝔟) (rationalToAdelicPGL F) j
  let G : Set (MvPolynomial I (OE E)) := {f | f ∈ supported (OE E) ({v}ᶜ : Set I) ∧ f ∈ DerivedPatching.residualSystemMaximalIdeal (RingHom.id _) a₁}
  have h1 : DerivedPatching.residualSystemMaximalIdeal (RingHom.id _) a₁ = Ideal.span G ⊔ Ideal.span {X v - C (a₁ v)} := maximal_ideal_eq_away_sup_span_X_sub_C (rs E) a₁ v
  have h0 : DerivedPatching.residualSystemMaximalIdeal (RingHom.id _) a₀ = Ideal.span G ⊔ Ideal.span {X v - C (a₀ v)} := by
    refine (maximal_ideal_eq_away_sup_span_X_sub_C (rs E) a₀ v).trans ?_
    congr 2
    ext f
    refine and_congr_right fun hs => ?_
    show rs E (eval₂Hom (RingHom.id _) a₀ f) = 0 ↔ rs E (eval₂Hom (RingHom.id _) a₁ f) = 0
    rw [eval_off a₀ a₁ v hoff hs]
  have hCm : ∀ x : OE E, rs E x = 0 → (C x : MvPolynomial I (OE E)) ∈ Ideal.span G := fun x hx =>
    Ideal.subset_span ⟨Subalgebra.algebraMap_mem _ x, by
      show rs E (eval₂Hom (RingHom.id _) a₁ (C x)) = 0
      simpa using hx⟩
  obtain ⟨d, hd⟩ := (isUnit_of_residue_ne_zero₅ (x := a₁ v - β) (by
    rw [map_sub]; exact sub_ne_zero.2 hne)).exists_left_inv
  obtain ⟨c, hc⟩ := (two_unit (E := E) hL.1).exists_left_inv
  have : Finite ((InhomogeneousCochainComplex₂ (coef Y₁.a (OE E ⧸ 𝔟) (rationalToAdelicPGL F))).H ⊥ j) := Finite.of_equiv _ e₁.toEquiv
  obtain ⟨E', hE'⟩ := core hv Y₀ Y₁ j habN (hϖ _) (G := G) (fun _ hf => hf.1) (α := a₁ v) (β := β) (τ := a₀ v)
    (d := d) (c := c)
    (by
      rw [show (C (a₁ v) * C β - 1 : MvPolynomial I (OE E)) = C (a₁ v * β - 1) by simp]
      exact hCm _ (by rw [map_sub, hab, map_one, sub_self]))
    (by
      rw [show (C (a₁ v) + C β - C (a₀ v) : MvPolynomial I (OE E)) = C (a₁ v + β - a₀ v) by simp]
      exact hCm _ (by rw [map_sub, hsum, sub_self]))
    (by rw [← C_sub, ← C_mul, hd, C_1])
    (by rw [show (2 : MvPolynomial I (OE E)) = C 2 from (map_ofNat C 2).symm, ← C_mul, hc, C_1])
  rw [h1, h0]
  exact exists_primary_addEquiv_trans e₁ e₀.symm E' hE'
end
end
