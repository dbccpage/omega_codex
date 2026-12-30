import Gln.ArtinConjecture.AllFields.Chains.BarComparison
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution.FiniteHomologyOfFactor
open ArtinAllFields.Ch

section HC
variable {R : Type} [CommRing R] {ι : Type} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{0} R) c)

theorem class_eq_zero {i j : ι} (z : K.cycles j) (y : K.X i) (h : K.d i j y = K.iCycles j z) : K.homologyπ j z = 0 := by
  obtain rfl : K.toCycles i j y = z := (ModuleCat.mono_iff_injective (K.iCycles j)).1 inferInstance (by
    rw [← h, ← ConcreteCategory.comp_apply, K.toCycles_i])
  rw [← ConcreteCategory.comp_apply, K.toCycles_comp_homologyπ]; rfl

theorem π_surj (j : ι) (x : K.homology j) : ∃ z, K.homologyπ j z = x :=
  (ModuleCat.epi_iff_surjective (K.homologyπ j)).1 inferInstance x

theorem d_cycle (i j : ι) (z : K.cycles i) : K.d i j (K.iCycles i z) = 0 := by
  rw [← ConcreteCategory.comp_apply, K.iCycles_d]; rfl

end HC

theorem finite_of_factor {R Z F H : Type} [CommRing R] [AddCommGroup Z] [Module R Z] [AddCommGroup F] [Module R F]
    [AddCommGroup H] [Module R H] [Module.Finite R F] (q : Z →ₗ[R] F) (hq : Function.Surjective q) (φ : Z →ₗ[R] H)
    (hφ : Function.Surjective φ) (le : ∀ z, q z = 0 → φ z = 0) : Module.Finite R H := by
  let g : F →ₗ[R] H := (LinearMap.ker q).liftQ φ (fun z hz => le z hz) ∘ₗ (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  refine Module.Finite.of_surjective g fun x => ?_
  obtain ⟨z, rfl⟩ := hφ x
  refine ⟨q z, ?_⟩
  have e : (q.quotKerEquivOfSurjective hq).symm (q z) = Submodule.Quotient.mk z := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, e]
  rfl

variable {R Γ I A V : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

theorem finite_homology {Φ Ψ : Sys R Γ I A} (v : Φ.Valid) {ρ : Representation R Γ V} {e : V →ₗ[R] A} {fr : I → Γ}
    (hc : Bar.IsConst Ψ ρ e fr) (i₀ : I) (M : Ψ.Ch →ₗ[R] Φ.Ch) (B : Φ.Ch →ₗ[R] Ψ.Ch) (hM : IsHom 0 M) (hB : IsHom 0 B)
    (hMB : ∀ x, M (B x) = x) (fin : ∀ n : ℕ, Module.Finite R (groupHomology (Rep.of ρ) n)) (i : ℤ) :
    Module.Finite R (v.isDifferentialGraded₂.cx.homology i) := by
  set h := v.isDifferentialGraded₂ with hh
  rcases lt_or_ge 0 i with pos | nonpos
  · have sub : Subsingleton (h.cx.X i) := by
      refine ⟨fun a b => h.val_injective ?_⟩
      have ha := h.val_mem (i := i) a
      have hb := h.val_mem (i := i) b
      rw [h.neg (-i) (by omega)] at ha hb
      rw [AddSubgroup.mem_bot.1 ha, AddSubgroup.mem_bot.1 hb]
    have : Subsingleton (h.cx.cycles i) :=
      ⟨fun a b => (ModuleCat.mono_iff_injective (h.cx.iCycles i)).1 inferInstance (Subsingleton.elim _ _)⟩
    have : Subsingleton (h.cx.homology i) := ⟨fun a b => by
      obtain ⟨a, rfl⟩ := π_surj h.cx i a
      obtain ⟨b, rfl⟩ := π_surj h.cx i b
      rw [Subsingleton.elim a b]⟩
    infer_instance
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨i.natAbs, by omega⟩
  have k := hc.valid.isDifferentialGraded₂
  let bar := groupHomology.inhomogeneousChains (Rep.of ρ)
  have finn : Module.Finite R (bar.homology n) := fin n
  let T (m : ℕ) : ((Fin m → Γ) →₀ V) →ₗ[R] h.cx.X (-(m : ℤ)) :=
    LinearMap.codRestrict (h.term _) (M ∘ₗ hc.ofBar i₀ m) (fun c => by
      show _ ∈ DifferentialGrading.X (-(-(m : ℤ)))
      rw [neg_neg]; simpa using hM.deg (hc.ofBar_mem i₀ c))
  have valT (m : ℕ) (c) : h.val _ (T m c) = M (hc.ofBar i₀ m c) := rfl
  let kk : bar.cycles n ⟶ h.cx.X (-(n : ℤ)) := bar.iCycles n ≫ ModuleCat.ofHom (T n)
  have hk : kk ≫ h.cx.d (-(n : ℤ)) (-(n : ℤ) + 1) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => h.val_injective ?_)
    change h.val _ ((h.cx.d (-(n : ℤ)) (-(n : ℤ) + 1)).hom (T n (bar.iCycles n z))) = h.val _ 0
    rw [h.val_d rfl, valT, hM.comm, map_zero]
    rcases n with _ | m
    · have m0 := k.d_mem (hc.ofBar_mem i₀ (n := 0) (bar.iCycles 0 z))
      rw [k.neg _ (by norm_num)] at m0
      rw [AddSubgroup.mem_bot.1 m0, map_zero]
    · rw [hc.d_ofBar]
      have : ArtinAllFields.Top.HomotopyCayleyHamilton.dd ρ (m + 1) m (bar.iCycles (m + 1) z) = 0 := d_cycle bar (m + 1) m z
      rw [this, map_zero, map_zero]
  let φ : bar.cycles n →ₗ[R] h.cx.homology (-(n : ℤ)) :=
    (h.cx.homologyπ (-(n : ℤ))).hom ∘ₗ (h.cx.liftCycles kk (-(n : ℤ) + 1) (by simp) hk).hom
  have φz (z) : h.cx.iCycles _ (h.cx.liftCycles kk (-(n : ℤ) + 1) (by simp) hk z) = T n (bar.iCycles n z) := by
    rw [← ConcreteCategory.comp_apply, h.cx.liftCycles_i]; rfl
  refine finite_of_factor (bar.homologyπ n).hom (π_surj bar n) φ (fun x => ?_) (fun z hz => ?_)
  · obtain ⟨c, rfl⟩ := π_surj h.cx _ x
    set y := h.val _ (h.cx.iCycles _ c) with hy
    have ym : y ∈ DifferentialGrading.X (n : ℤ) := by simpa using h.val_mem (h.cx.iCycles _ c)
    have yd : d y = 0 := by
      rw [hy, ← h.val_d (j := -(n : ℤ) + 1) rfl, d_cycle h.cx, map_zero]
    have xm : B y ∈ DifferentialGrading.X (n : ℤ) := by simpa using hB.deg ym
    have xd : d (B y) = 0 := by rw [hB.comm, yd, map_zero]
    obtain ⟨H, dH, eH⟩ := hc.exists_htpy i₀
    have eq := eH n (B y) xm
    rw [xd, map_zero, add_zero] at eq
    set z0 := Bar.toBar ρ Ψ e fr n (B y) with hz0
    have zc : bar.d n (n - 1) z0 = 0 := by
      rcases n with _ | m
      · rw [bar.shape _ _ (by simp)]; rfl
      · have := hc.toBar_d (n := m) xm
        rw [xd, map_zero] at this
        exact this.symm
    obtain ⟨z, hz⟩ := ArtinAllFields.Top.HomotopyCayleyHamilton.exists_cycle (X := bar) (k := n) z0 zc
    refine ⟨z, (sub_eq_zero.1 ?_).symm⟩
    rw [LinearMap.comp_apply]
    change h.cx.homologyπ _ c - h.cx.homologyπ _ _ = 0
    rw [← map_sub]
    have wm : M (H (B y)) ∈ h.term (-((n + 1 : ℕ) : ℤ)) := by
      show _ ∈ DifferentialGrading.X (-(-((n + 1 : ℕ) : ℤ)))
      rw [neg_neg]; simpa using hM.deg (dH xm)
    refine class_eq_zero h.cx (i := -((n + 1 : ℕ) : ℤ)) _ ⟨_, wm⟩ (h.val_injective ?_)
    refine (h.val_d (i := -((n + 1 : ℕ) : ℤ)) (j := -(n : ℤ)) (by push_cast; ring) _).trans ?_
    rw [map_sub, map_sub, φz, valT, ← hy, hz]
    change d (M (H (B y))) = y - M (hc.ofBar i₀ n z0)
    rw [hM.comm]
    conv_rhs => rw [← hMB y, eq, map_add]
    abel
  · obtain ⟨w, hw⟩ := ArtinAllFields.Top.HomotopyCayleyHamilton.exists_boundary z hz
    change h.cx.homologyπ _ _ = 0
    refine class_eq_zero h.cx (i := -((n + 1 : ℕ) : ℤ)) _ (T (n + 1) w) (h.val_injective ?_)
    refine (h.val_d (i := -((n + 1 : ℕ) : ℤ)) (j := -(n : ℤ)) (by push_cast; ring) _).trans ?_
    rw [φz, valT, valT, hM.comm, hc.d_ofBar]
    change M (hc.ofBar i₀ n (bar.d (n + 1) n w)) = _
    rw [hw]

end ArtinAllFieldsProofs.NeatLevelResolution.FiniteHomologyOfFactor
