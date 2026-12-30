import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.WideTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GoodPrimes
noncomputable section
namespace ArtinSoluble.L.Rep.Polar
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ k : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Field k] {S T : Lev D.K}
  {x : 𝔸 D.B Λ S →+* k} {γ : D.GK}
set_option linter.unusedSectionVars false

theorem map_conj_conj_eq {G : Type} [CommGroup G] (f : D.GK →* G) (g : D.GK) : f (D.cK (D.cK g)) = f g := by
  let n : D.GK := ⟨_, D.N_le_K D.c_sq⟩
  have : D.cK (D.cK g) = n * g * n⁻¹ := by ext; simp [n, mul_assoc]
  simp [this]

theorem cyclotomic_conj (g : D.GK) : eps p (D.cK g) = eps p g := by simp

theorem ell_conj_eq_zero_iff (g : D.GK) : D.B.ell (D.cK g) = 0 ↔ D.B.ell g = 0 := by
  rw [D.coe_conj_complexConjugation, D.B.ell_conj, smul_eq_zero_iff_eq]

theorem c_mem_iff {S} (h : D.CStable S) (hS : D.IsGoodModulus S) (w : Place p) : D.c • w ∈ S ↔ w ∈ S :=
  ⟨h.mem_of_c_smul hS.stable w, h w⟩

theorem coe_chi (g : D.GK) : (chi x g : k) = x (univ D.B Λ S g) := rfl
theorem lower_univ (h : S.S ⊆ T.S) (g : D.GK) : lower D.B h (univ D.B Λ T g).1 = (univ D.B Λ S g).1 := Fix.push_univ ..
theorem lower_alg (h : S.S ⊆ T.S) (a : Λ) : lower D.B h (algebraMap Λ (𝔸 D.B Λ T) a) = algebraMap _ _ a := Fix.push_algebraMap ..

theorem injective [IsDomain Λ] (h : IsWide x γ) : Function.Injective (x.comp (algebraMap Λ _)) := by
  obtain ⟨_, _, g, _, hg⟩ := h.ram
  exact (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun n => h.at_ne_zero hg (C_ne_zero.2 n) (by rwa [at', aeval_C])

theorem exists_factor {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* C) {i : B →+* C} (hi : Function.Injective i)
    (h : ∀ a, ∃ b, f a = i b) : ∃ j : A →+* B, ∀ a, f a = i (j a) := by
  choose j hj using h
  exact ⟨⟨⟨⟨j, hi (by simp [← hj])⟩, fun _ _ => hi (by simp [← hj])⟩, hi (by simp [← hj]), fun _ _ => hi (by simp [← hj])⟩, hj⟩

theorem of_sub_one {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (g : G) :
    Iwasawa.of Λ g - 1 ∈ maximalIdeal (Iwasawa Λ G) := by
  rw [Iwasawa.maximalIdeal_eq]; exact Iwasawa.of_sub_one_mem_adicIdeal _ _

variable [Algebra ℤ_[p] Λ]

structure IsFlip (F : 𝔸 D.B Λ S ≃ₐ[Λ] 𝔸 D.B Λ S) : Prop where
  int : ∀ a : Iwasawa Λ (Torus D.K.toSubgroup S.S), ∃ a' : Iwasawa Λ (Torus D.K.toSubgroup S.S), F (algebraMap _ _ a) = algebraMap _ _ a'
  val : ∀ g : D.GK, F (univ D.B Λ S g) = algebraMap ℤ_[p] Λ (eps p g) • (univ D.B Λ S (D.cK g)⁻¹).1

def flip (x : 𝔸 D.B Λ S →+* k) (F : 𝔸 D.B Λ S ≃ₐ[Λ] 𝔸 D.B Λ S) : 𝔸 D.B Λ S →+* k := x.comp F.toAlgHom.toRingHom

variable {F : 𝔸 D.B Λ S ≃ₐ[Λ] 𝔸 D.B Λ S}
theorem flip_apply (a) : flip x F a = x (F a) := rfl
theorem flip_comp : (flip x F).comp (algebraMap Λ _) = x.comp (algebraMap Λ _) := RingHom.ext fun a => congrArg x (F.commutes a)

namespace IsFlip
variable (hF : IsFlip F)
include hF

theorem lower_eq {G : 𝔸 D.B Λ T ≃ₐ[Λ] 𝔸 D.B Λ T} (hG : IsFlip G) (h : S.S ⊆ T.S) (y) : F (lower D.B h y) = lower D.B h (G y) := by
  obtain ⟨j, -, hj⟩ := Fix.push_iwasawa (B := D.B) le_rfl h (.id Λ)
  have inj := (S.edge D.B).algebraMap_injective (Λ := Λ)
  obtain ⟨a, (ha : ∀ z, F (lower D.B h (algebraMap _ _ z)) = algebraMap _ _ (a z))⟩ :=
    exists_factor ((F.toAlgHom.toRingHom.comp (lower D.B h)).comp (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup T.S)) _)) inj
      fun z => (hF.int (j z)).imp fun _ e => (congrArg F (hj z)).trans e
  obtain ⟨b, (hb : ∀ z, lower D.B h (G (algebraMap _ _ z)) = algebraMap _ _ (b z))⟩ :=
    exists_factor (((lower D.B h).comp G.toAlgHom.toRingHom).comp (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup T.S)) _)) inj
      fun z => (hG.int z).elim fun _ e => ⟨_, (congrArg (lower D.B h) e).trans (hj _)⟩
  have hp := PComplete.mem_maximalIdeal p (Iwasawa Λ (Torus D.K.toSubgroup S.S))
  obtain rfl : a = b := by
    refine Iwasawa.ringHom_ext' (p := p) (maximalIdeal _) hp (toTorus_surjective.forall.2 fun g => ?_) (fun c => inj ?_)
      (toTorus_surjective.forall.2 fun g => inj ?_)
    · have : a (Iwasawa.of Λ (toTorus _ _ g)) = algebraMap Λ _ (algebraMap ℤ_[p] Λ (eps p g)) * Iwasawa.of Λ (toTorus _ _ (D.cK g)⁻¹) :=
        inj ((ha _).symm.trans ((congrArg F (lower_univ h g)).trans (by
          rw [hF.val, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply Λ]; rfl)))
      obtain ⟨c, hc⟩ : (p : ℤ_[p]) ∣ eps p g - 1 := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
        simp [D.eps_K g g.2]
      rw [this, sub_eq_iff_eq_add.1 hc]
      simp only [map_add, map_mul, map_one, map_natCast, add_mul, one_mul, add_sub_assoc]
      exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hp)) (of_sub_one (p := p) _)
    · rw [← ha, ← hb, ← IsScalarTower.algebraMap_apply, G.commutes, lower_alg, F.commutes]
    · rw [← ha, ← hb]
      change F (lower D.B h (univ D.B Λ T g).1) = lower D.B h (G (univ D.B Λ T g).1)
      rw [hG.val, lower_univ, hF.val, Algebra.smul_def, Algebra.smul_def, map_mul, lower_alg, lower_univ]
  have : IsHausdorff (Ideal.jacobson (⊥ : Ideal (𝔸 D.B Λ S))) (𝔸 D.B Λ S) := .of_le_jacobson _ _ le_rfl
  refine RingHom.congr_fun (Bdry.hom_ext (Ideal.jacobson ⊥) (F := F.toAlgHom.toRingHom.comp (lower D.B h))
    (F' := (lower D.B h).comp G.toAlgHom.toRingHom) (fun z hz => ?_) fun z => (ha z).trans (hb z).symm) y
  have : lower D.B h (algebraMap _ _ z) ∈ (S.edge D.B).𝕀 Λ := by
    rw [Fix.lower, Fix.push, Edge.map_algebraMap]
    exact Ideal.mem_map_of_mem _ ((Fix.isHom D.B le_rfl h).I_le (.id Λ) hz)
  exact Ideal.mem_sInf.2 fun J ⟨_, hJ⟩ => Ideal.mem_sInf.1 (IsAdicComplete.le_jacobson_bot _ this)
    ⟨bot_le, Ideal.comap_isMaximal_of_surjective (K := J) F F.surjective⟩

theorem flip_univ_conj_eq_inv {g : D.GK} (h : eps p g = 1) : F (univ D.B Λ S (D.cK g)) = ↑(univ D.B Λ S g)⁻¹ := by
  rw [hF.val, cyclotomic_conj, h, map_inv, map_conj_conj_eq, Units.val_one, map_one, one_smul]

theorem chi_mul (g : D.GK) : (chi (flip x F) g : k) * chi x (D.cK g) = x (algebraMap Λ _ (algebraMap ℤ_[p] Λ (eps p g))) := by
  rw [coe_chi, coe_chi, flip_apply, hF.val, ← map_mul, Algebra.smul_def, map_inv, Units.inv_mul_cancel_right]

variable [IsDomain Λ] (h : IsWide x γ)
include h

theorem chi_eq_one {g : D.GK} : chi (flip x F) g = 1 ↔ chi x (D.cK g) = 1 := by
  have := hF.chi_mul (x := x) g
  refine ⟨fun e => by_contra fun n => h.at_ne_zero n (X_sub_C_ne_zero (algebraMap ℤ_[p] Λ (eps p g))) ?_, fun e => ?_⟩
  · rw [at', map_sub, aeval_X, aeval_C, map_sub, ← this, e, Units.val_one, one_mul, coe_chi, sub_self]
  · rw [← cyclotomic_conj, h.eps _ e, e] at this
    simpa using this

theorem chi_flip_conj_eq_one_iff {g : D.GK} : chi (flip x F) (D.cK g) = 1 ↔ chi x g = 1 := by rw [hF.chi_eq_one h, map_conj_conj_eq]

theorem isWide (hc : D.CStable S.S) : IsWide (flip x F) (D.cK γ) where
  good := h.good
  ker := by
    refine le_antisymm (fun a ha => ?_) (Ideal.span_le.2 ?_)
    · rw [← F.symm_apply_apply a, ← Ideal.mem_comap]
      refine (h.ker.le.trans (Ideal.span_le.2 ?_)) ha
      rintro _ ⟨g, (hg : _ = _), rfl⟩
      have hg : chi x g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
      refine Ideal.mem_comap.2 (Ideal.subset_span ⟨D.cK g⁻¹, (hF.chi_flip_conj_eq_one_iff h).2 hg, F.injective ?_⟩)
      rw [F.apply_symm_apply, map_sub, hF.flip_univ_conj_eq_inv (h.eps _ hg), map_inv, inv_inv, map_one]
    · rintro _ ⟨g, (hg : _ = _), rfl⟩
      exact RingHom.mem_ker.2 (by rw [map_sub, ← coe_chi, hg]; simp)
  ell g e := (ell_conj_eq_zero_iff g).1 (h.ell _ ((hF.chi_eq_one h).1 e))
  eps g e := cyclotomic_conj g ▸ h.eps _ ((hF.chi_eq_one h).1 e)
  dec w hw := by
    obtain ⟨w, rfl⟩ := MulAction.surjective D.c w
    obtain ⟨g, a, b⟩ := h.dec w ((c_mem_iff hc h.good w).1 hw)
    exact ⟨D.cK g, Place.conj_mem_D_smul.2 a, mt (hF.chi_flip_conj_eq_one_iff h).1 b⟩
  ram := by
    obtain ⟨v, hv, g, a, b⟩ := h.ram
    exact ⟨D.c • v, ⟨hc _ hv.1, mt (c_mem_iff D.conjStable_basePlaces D.isGoodModulus_basePlaces v).1 hv.2⟩, D.cK g, Place.conj_mem_I_smul.2 a,
      mt (hF.chi_flip_conj_eq_one_iff h).1 b⟩
  through := (hF.chi_flip_conj_eq_one_iff h).2 h.through

end IsFlip
end ArtinSoluble.L.Rep.Polar
