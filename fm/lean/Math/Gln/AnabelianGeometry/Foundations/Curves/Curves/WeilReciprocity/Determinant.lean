import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Basic
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.NonspecialDivisor

universe u

namespace PadicSections
namespace K

open B V

section Mk

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

noncomputable def LinearSystemSumMap (X Y Z : HDiv k F) (φ γ : F) (h1 : ∀ a, InL X a → InL Z (φ * a))
    (h2 : ∀ b, InL Y b → InL Z (γ * b)) : (LSp X × LSp Y) →ₗ[k] LSp Z :=
  LinearMap.codRestrict (LSp Z)
    ((LinearMap.mulLeft k φ).comp ((LSp X).subtype.comp (LinearMap.fst k (LSp X) (LSp Y))) +
      (LinearMap.mulLeft k γ).comp ((LSp Y).subtype.comp (LinearMap.snd k (LSp X) (LSp Y))))
    (fun x => (LSp Z).add_mem ((mem_riemannRochSpace_iff_inL₇ Z _).2 (h1 _ ((mem_riemannRochSpace_iff_inL₇ X _).1 x.1.2)))
        ((mem_riemannRochSpace_iff_inL₇ Z _).2 (h2 _ ((mem_riemannRochSpace_iff_inL₇ Y _).1 x.2.2))))

theorem linearSystemSumMap_apply (X Y Z : HDiv k F) (φ γ : F) (h1 : ∀ a, InL X a → InL Z (φ * a))
    (h2 : ∀ b, InL Y b → InL Z (γ * b)) (x : LSp X × LSp Y) :
    ((LinearSystemSumMap X Y Z φ γ h1 h2 x : LSp Z) : F) = φ * (x.1 : F) + γ * (x.2 : F) := rfl

end Mk

section LA

variable {K V W V' W' : Type u} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

theorem det_comp_eq_det_comp_equiv_mul (S : W →ₗ[K] V) (e : V ≃ₗ[K] W) (T : V →ₗ[K] W) :
    LinearMap.det (S ∘ₗ T) =
      LinearMap.det (S ∘ₗ e.toLinearMap) * LinearMap.det (e.symm.toLinearMap ∘ₗ T) := by
  rw [← LinearMap.det_comp]
  congr 1
  ext x
  simp

theorem det_comp_conj_equiv_comp (S : W →ₗ[K] V) (T : V →ₗ[K] W) (σ : W ≃ₗ[K] W') (τ : V' ≃ₗ[K] V) :
    LinearMap.det ((τ.symm.toLinearMap ∘ₗ S ∘ₗ σ.symm.toLinearMap) ∘ₗ
      (σ.toLinearMap ∘ₗ T ∘ₗ τ.toLinearMap)) = LinearMap.det (S ∘ₗ T) := by
  rw [← LinearMap.det_conj (S ∘ₗ T) τ.symm]
  congr 1
  ext x
  simp

end LA

section Div

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

noncomputable def PoleDivisor₃ (D : HDiv k F) : HDiv k F :=
  Finsupp.mapRange (fun n => max (-n) 0) (by simp) D

theorem poleDivisor₃_apply (D : HDiv k F) (V : HPlace k F) : PoleDivisor₃ D V = max (-(D V)) 0 :=
  Finsupp.mapRange_apply (hf := by simp)

theorem poleDivisor₃_nonneg (D : HDiv k F) : 0 ≤ PoleDivisor₃ D :=
  Finsupp.le_def.2 fun V => by rw [poleDivisor₃_apply]; exact le_max_right _ _

theorem add_poleDivisor_nonneg (D : HDiv k F) : 0 ≤ D + PoleDivisor₃ D :=
  Finsupp.le_def.2 fun V => by
    rw [Finsupp.add_apply, poleDivisor₃_apply]
    have := le_max_left (-(D V)) 0
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

theorem poleDivisor₃_supp (D : HDiv k F) (V : HPlace k F) (h : D V = 0) : PoleDivisor₃ D V = 0 := by
  rw [poleDivisor₃_apply, h]; simp

theorem zero_supp (D : HDiv k F) (V : HPlace k F) (h : V ∈ (D + PoleDivisor₃ D).support) :
    V ∈ D.support := by
  rw [Finsupp.mem_support_iff] at h ⊢
  intro h0
  apply h
  rw [Finsupp.add_apply, h0, poleDivisor₃_supp D V h0, add_zero]

theorem poleDivisor₃_supp' (D : HDiv k F) (V : HPlace k F) (h : V ∈ (PoleDivisor₃ D).support) :
    V ∈ D.support := by
  rw [Finsupp.mem_support_iff] at h ⊢
  exact fun h0 => h (poleDivisor₃_supp D V h0)

theorem poleDivisor₃_inL {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) : InL (PoleDivisor₃ D) f := by
  intro V t ht
  rw [hD V t ht, poleDivisor₃_apply]
  have h0 := Voc_unif_ne_zero V ht
  apply zpow_le_zpow_right_of_le_one₀ (pos_iff_ne_zero.2 h0) (le_of_lt ht.1)
  have := le_max_left (-(D V)) 0
  have := le_max_right (-(D V)) 0
  omega

theorem inL_one_of_nonneg₃ {X : HDiv k F} (hX : 0 ≤ X) : InL X (1 : F) := by
  intro V t ht
  rw [map_one]
  have h0 := Voc_unif_ne_zero V ht
  exact one_le_zpow_of_nonpos₀ (pos_iff_ne_zero.2 h0) (le_of_lt ht.1)
    (neg_nonpos.2 (by simpa using hX V))

theorem isDivOf_one₃ : IsDivOf k F (1 : F) 0 := fun V t _ => by simp

end Div

theorem weil_reciprocity_of_determinant (hTri : DeterminantEqValueOnDivisor.{0}) : WeilReciprocity₂.{0} := by
  intro k F _ _ _ _ hF f h D E hf hh hD hE hdisj a b ha hb
  classical
  obtain ⟨D0, hD0⟩ := exists_divisor_dim_add_eq_degree k F hF
  set Fd := PoleDivisor₃ D with hFd
  set Gd := PoleDivisor₃ E with hGd
  have hFd0 := poleDivisor₃_nonneg D
  have hGd0 := poleDivisor₃_nonneg E
  have hfF : InL Fd f := poleDivisor₃_inL hD
  have hhG : InL Gd h := poleDivisor₃_inL hE
  have h1F : InL Fd (1 : F) := inL_one_of_nonneg₃ hFd0
  have h1G : InL Gd (1 : F) := inL_one_of_nonneg₃ hGd0
  have hA : ∀ φ : F, InL Fd φ → ∀ x, InL (D0 + Gd) x → InL (D0 + Fd + Gd) (φ * x) := by
    intro φ hφ x hx
    have e : Fd + (D0 + Gd) = D0 + Fd + Gd := by abel
    rw [← e]; exact inL_add_divisor_mul _ _ _ _ hφ hx
  have hB : ∀ γ : F, InL Gd γ → ∀ x, InL (D0 + Fd) x → InL (D0 + Fd + Gd) (γ * x) := by
    intro γ hγ x hx
    have e : Gd + (D0 + Fd) = D0 + Fd + Gd := by abel
    rw [← e]; exact inL_add_divisor_mul _ _ _ _ hγ hx
  have hA' : ∀ γ : F, InL Gd γ → ∀ x, InL (D0 + Fd) x → InL (D0 + Gd + Fd) (γ * x) := by
    intro γ hγ x hx
    have e : Gd + (D0 + Fd) = D0 + Gd + Fd := by abel
    rw [← e]; exact inL_add_divisor_mul _ _ _ _ hγ hx
  have hB' : ∀ φ : F, InL Fd φ → ∀ x, InL (D0 + Gd) x → InL (D0 + Gd + Fd) (φ * x) := by
    intro φ hφ x hx
    have e : Fd + (D0 + Gd) = D0 + Gd + Fd := by abel
    rw [← e]; exact inL_add_divisor_mul _ _ _ _ hφ hx
  let M := fun (φ γ : F) (hφ : InL Fd φ) (hγ : InL Gd γ) =>
    LinearSystemSumMap (D0 + Gd) (D0 + Fd) (D0 + Fd + Gd) φ γ (hA φ hφ) (hB γ hγ)
  let M' := fun (γ φ : F) (hγ : InL Gd γ) (hφ : InL Fd φ) =>
    LinearSystemSumMap (D0 + Fd) (D0 + Gd) (D0 + Gd + Fd) γ φ (hA' γ hγ) (hB' φ hφ)
  have hvE := exists_value_ne_zero_of_valueOnDivisor ha
  have hvD := exists_value_ne_zero_of_valueOnDivisor hb
  have evZg : IsValueOnDivisor f (E + Gd) (ValueProdOnDivisor f (E + Gd)) :=
    valueOnDivisor_of_exists_value_ne_zero fun V hV => hvE V (zero_supp E V hV)
  have evGd : IsValueOnDivisor f Gd (ValueProdOnDivisor f Gd) :=
    valueOnDivisor_of_exists_value_ne_zero fun V hV => hvE V (poleDivisor₃_supp' E V hV)
  have evZf : IsValueOnDivisor h (D + Fd) (ValueProdOnDivisor h (D + Fd)) :=
    valueOnDivisor_of_exists_value_ne_zero fun V hV => hvD V (zero_supp D V hV)
  have evFd : IsValueOnDivisor h Fd (ValueProdOnDivisor h Fd) :=
    valueOnDivisor_of_exists_value_ne_zero fun V hV => hvD V (poleDivisor₃_supp' D V hV)
  have offE : ∀ V ∈ E.support, Fd V = 0 := fun V hV =>
    poleDivisor₃_supp D V (Finsupp.notMem_support_iff.1 (Finset.disjoint_right.1 hdisj hV))
  have offD : ∀ V ∈ D.support, Gd V = 0 := fun V hV =>
    poleDivisor₃_supp E V (Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hdisj hV))
  have divZg : IsDivOf k F h (E + Gd - Gd) := by rw [add_sub_cancel_right]; exact hE
  have divZf : IsDivOf k F f (D + Fd - Fd) := by rw [add_sub_cancel_right]; exact hD
  have divG1 : IsDivOf k F (1 : F) (Gd - Gd) := by rw [sub_self]; exact isDivOf_one₃
  have divF1 : IsDivOf k F (1 : F) (Fd - Fd) := by rw [sub_self]; exact isDivOf_one₃
  obtain ⟨eg, heg, hdg⟩ := hTri k F hF D0 Fd Gd (E + Gd) f h _ hD0 hFd0 hGd0
    (add_poleDivisor_nonneg E) hfF hh divZg (fun V hV => offE V (zero_supp E V hV)) evZg
    (M f h hfF hhG) (M 1 h h1F hhG) (fun _ _ => rfl)
    (fun x y => by simp only [M, linearSystemSumMap_apply, one_mul])
  obtain ⟨e1, he1, hd1⟩ := hTri k F hF D0 Fd Gd Gd f 1 _ hD0 hFd0 hGd0 hGd0 hfF one_ne_zero
    divG1 (fun V hV => offE V (poleDivisor₃_supp' E V hV)) evGd
    (M f 1 hfF h1G) (M 1 1 h1F h1G) (fun _ _ => rfl)
    (fun x y => by simp only [M, linearSystemSumMap_apply, one_mul])
  obtain ⟨ef', hef', hdf'⟩ := hTri k F hF D0 Gd Fd (D + Fd) h f _ hD0 hGd0 hFd0
    (add_poleDivisor_nonneg D) hhG hf divZf (fun V hV => offD V (zero_supp D V hV)) evZf
    (M' h f hhG hfF) (M' 1 f h1G hfF) (fun _ _ => rfl)
    (fun x y => by simp only [M', linearSystemSumMap_apply, one_mul])
  obtain ⟨e1', he1', hd1'⟩ := hTri k F hF D0 Gd Fd Fd h 1 _ hD0 hGd0 hFd0 hFd0 hhG one_ne_zero
    divF1 (fun V hV => offD V (poleDivisor₃_supp' D V hV)) evFd
    (M' h 1 hhG h1F) (M' 1 1 h1G h1F) (fun _ _ => rfl)
    (fun x y => by simp only [M', linearSystemSumMap_apply, one_mul])
  obtain ⟨S, hS⟩ : ∃ S : LSp (D0 + Fd + Gd) →ₗ[k] (LSp (D0 + Gd) × LSp (D0 + Fd)),
      S = e1.symm.toLinearMap := ⟨_, rfl⟩
  let τ := LinearEquiv.prodComm k (LSp (D0 + Fd)) (LSp (D0 + Gd))
  let σ := LinearEquiv.ofEq (LSp (D0 + Fd + Gd)) (LSp (D0 + Gd + Fd)) (by rw [add_right_comm])
  have hsw : ∀ (φ γ : F) (hφ : InL Fd φ) (hγ : InL Gd γ),
      M' γ φ hγ hφ = σ.toLinearMap ∘ₗ M φ γ hφ hγ ∘ₗ τ.toLinearMap := by
    intro φ γ hφ hγ
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [M, M', σ, τ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofEq_apply,
      LinearEquiv.prodComm_apply, linearSystemSumMap_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  have hid : LinearMap.det (S ∘ₗ e1.toLinearMap) = 1 := by
    have e : S ∘ₗ e1.toLinearMap = LinearMap.id := LinearMap.ext fun x => by rw [hS]; exact e1.symm_apply_apply x
    rw [e, LinearMap.det_id]
  have E1 := det_comp_eq_det_comp_equiv_mul S eg (M f h hfF hhG)
  rw [hdg, heg] at E1
  have E2 := det_comp_eq_det_comp_equiv_mul S e1 (M f 1 hfF h1G)
  rw [hd1, hid, one_mul] at E2
  have E3 := det_comp_eq_det_comp_equiv_mul (τ.symm.toLinearMap ∘ₗ S ∘ₗ σ.symm.toLinearMap) ef' (M' h f hhG hfF)
  rw [hdf', hef', hsw f h hfF hhG, hsw f 1 hfF h1G, det_comp_conj_equiv_comp, det_comp_conj_equiv_comp] at E3
  have E4 := det_comp_eq_det_comp_equiv_mul (τ.symm.toLinearMap ∘ₗ S ∘ₗ σ.symm.toLinearMap) e1' (M' h 1 hhG h1F)
  rw [hd1', he1', hsw 1 h h1F hhG, hsw 1 1 h1F h1G, det_comp_conj_equiv_comp, det_comp_conj_equiv_comp, ← he1, hid, one_mul] at E4
  rw [eq_valueProdOnDivisor_of_evalOnDivisor ha, eq_valueProdOnDivisor_of_evalOnDivisor hb]
  rw [valueProdOnDivisor_add] at E1 E3
  have key := E1.symm.trans E3
  rw [E4, E2] at key
  exact mul_right_cancel₀ (mul_ne_zero (valueProdOnDivisor_ne_zero h Fd) (valueProdOnDivisor_ne_zero f Gd))
    (by linear_combination key)

end K
end PadicSections
