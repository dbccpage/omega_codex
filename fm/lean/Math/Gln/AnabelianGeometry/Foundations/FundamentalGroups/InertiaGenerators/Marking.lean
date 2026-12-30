import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.Conjugates

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorsUnderMarking

open B FrattiniFrame CyclicSubgroupClosure ConjugacyStableCyclicCoset CanonicalGeneratorsOverPlace
open Pointwise

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem marking_image_zc (al : towerGaloisGroup₂ k L A l S ≃ₜ* F) (x : towerGaloisGroup₂ k L A l S) :
    (al : towerGaloisGroup₂ k L A l S → F) '' (zc x : Set (towerGaloisGroup₂ k L A l S)) = (zc (al x) : Set F) := by
  have := image_cyclicClosure (al : towerGaloisGroup₂ k L A l S →* F) al.continuous al.toHomeomorph.isClosedMap x
  simpa using this

theorem stab_iff (al : towerGaloisGroup₂ k L A l S ≃ₜ* F) (c f₀ : F) (W₀ : towerPlace k L A l S)
    (hmk : (twStab W₀).map al.toMulEquiv.toMonoidHom =
      MulAut.conj f₀ • (Subgroup.zpowers c).topologicalClosure) (y : F) :
    al.symm y ∈ twStab W₀ ↔ f₀⁻¹ * y * f₀ ∈ zc c := by
  have h1 : y ∈ (twStab W₀).map al.toMulEquiv.toMonoidHom ↔ al.symm y ∈ twStab W₀ :=
    Subgroup.mem_map_equiv
  rw [← h1, hmk, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def, MulAut.conj_apply, zc]

def canonicalGeneratorsOver (l b : ℕ) (z : ℕ → k) (V : HPlace k L) : Set (towerGaloisGroup₂ k L A l S) :=
  {si | ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L _) = V.1 ∧ IsCanonicalGeneratorAtLevel l b (z b) W si}

variable (hT : twTowHyp k L A l S) {b : ℕ} (hY : HasY k L A l b S) {z : ℕ → k} (hz : twRoots k l z)
  (al : towerGaloisGroup₂ k L A l S ≃ₜ* F) (c f₀ : F) (V : HPlace k L) (hVS : V ∈ S) (W₀ : towerPlace k L A l S)
  (hW₀ : W₀.1.comap (algebraMap L _) = V.1)
  (hmk : (twStab W₀).map al.toMulEquiv.toMonoidHom =
      MulAut.conj f₀ • (Subgroup.zpowers c).topologicalClosure)
include hT hY hz hVS hW₀ hmk

theorem form : ∃ v : ℕ, v < l ^ b ∧ (al : towerGaloisGroup₂ k L A l S → F) '' canonicalGeneratorsOver l b z V = conjugateCosetSet c (l ^ b) v := by
  have hb := base_of hT
  have hN : 0 < l ^ b := pow_pos hT.2.2.2.2.2.1.pos b
  set cw₀ := CanonicalInertiaGenerator.cw z W₀ with hcw₀
  have hst : twStab W₀ = zc cw₀ := (canonical_inertia_generators k L A l S hb z hz W₀).2 _ (CanonicalInertiaGenerator.twCan_cw hb hz W₀)
  set h := al cw₀ with hh
  have e1 : (al : towerGaloisGroup₂ k L A l S → F) '' canonicalGeneratorsOver l b z V =
      {x | ∃ f : F, ∃ w ∈ zc (h ^ (l ^ b)), x = f * (h * w) * f⁻¹} := by
    unfold canonicalGeneratorsOver
    rw [canSet_orbit hT hY hz V hVS W₀ hW₀]
    ext x
    constructor
    · rintro ⟨si, ⟨τ, w, hw, rfl⟩, rfl⟩
      refine ⟨al τ, al w, ?_, by simp [map_mul, map_inv, hh, hcw₀]⟩
      rw [hh, ← map_pow]
      show al w ∈ (zc (al (cw₀ ^ (l ^ b))) : Set F)
      rw [← marking_image_zc]; exact ⟨w, hw, rfl⟩
    · rintro ⟨f, w, hw, rfl⟩
      have hw' : w ∈ (zc (al (cw₀ ^ (l ^ b))) : Set F) := by rw [map_pow]; exact hw
      rw [← marking_image_zc] at hw'
      obtain ⟨w', hw'', rfl⟩ := hw'
      refine ⟨al.symm f * (cw₀ * w') * (al.symm f)⁻¹, ⟨al.symm f, w', hw'', rfl⟩, ?_⟩
      simp [map_mul, map_inv, hh, hcw₀]
  set g := f₀⁻¹ * h * f₀ with hg
  have hgc : g ∈ zc c := (stab_iff al c f₀ W₀ hmk h).1 (by
    rw [hh, ContinuousMulEquiv.symm_apply_apply, hst]; exact mem_cyclicClosure_self cw₀)
  have hcg : c ∈ zc g := by
    have h2 : al.symm (f₀ * c * f₀⁻¹) ∈ twStab W₀ :=
      (stab_iff al c f₀ W₀ hmk _).2 (by rw [show f₀⁻¹ * (f₀ * c * f₀⁻¹) * f₀ = c by group]; exact mem_cyclicClosure_self c)
    rw [hst] at h2
    have h3 : f₀ * c * f₀⁻¹ ∈ (zc h : Set F) := by
      rw [hh, ← marking_image_zc]; exact ⟨_, h2, by simp⟩
    have h4 : c ∈ (fun x => f₀⁻¹ * x * f₀⁻¹⁻¹) '' (zc h : Set F) := ⟨_, h3, by group⟩
    rw [conj_image_cyclicClosure] at h4
    rw [hg]; simpa using h4
  obtain ⟨v, hv, e2⟩ := orbit_eq hN hgc hcg (f₀ := f₀)
  refine ⟨v, hv, ?_⟩
  rw [e1, ← e2, show f₀ * g * f₀⁻¹ = h by rw [hg]; group]

omit hT hY hz hVS hW₀ hmk in
theorem mul_comm_of_mem_cyclicClosure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {c a b : G}
    (ha : a ∈ zc c) (hb : b ∈ zc c) : a * b = b * a := by
  letI : CommGroup (zc c) := Subgroup.commGroupTopologicalClosure (Subgroup.zpowers c) (fun x y =>
    Subtype.ext (by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 x.2
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 y.2
      show (x : G) * y = y * x
      rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]))
  have := mul_comm (⟨a, ha⟩ : zc c) ⟨b, hb⟩
  exact congrArg Subtype.val this

theorem t2F : T2Space F := by
  have : Algebra.IsIntegral L (twT k L A l S) :=
    ⟨fun y => (IntermediateField.isIntegral_iff).2 ((hT.2.2.2.2.1.isAlgebraic (y : A)).isIntegral)⟩
  have : T2Space (towerGaloisGroup₂ k L A l S) := krullTopology_t2
  exact al.toHomeomorph.t2Space

theorem ord (j : ℤ) (hj : c ^ j ∈ zc (c ^ (l ^ b))) : ((l ^ b : ℕ) : ℤ) ∣ j := by
  have := t2F hT hY hz al c f₀ V hVS W₀ hW₀ hmk
  have hb := base_of hT
  have hN : 0 < l ^ b := pow_pos hT.2.2.2.2.2.1.pos b
  set N := l ^ b with hNdef
  set cw₀ := CanonicalInertiaGenerator.cw z W₀ with hcw₀
  have hc := CanonicalInertiaGenerator.twCan_cw hb hz W₀
  have hst : twStab W₀ = zc cw₀ := (canonical_inertia_generators k L A l S hb z hz W₀).2 _ hc
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hT.2.2.1 V
  obtain ⟨y, hy0, hy⟩ := hY W₀ ⟨V, hVS, hW₀⟩ V hW₀ t ht
  have hpd := fun {m : ℕ} => CanonicalInertiaGenerators.pow_dvd hT.2.2.2.2.1 (hz b).1 hT.2.2.2.2.2.1.pos
    (CanonicalGeneratorUniqueness.isCanonicalGeneratorAtLevel_of_canonical hc b) hst hW₀ ht hy0 hy (j := m)
  set h := al cw₀ with hh
  set g := f₀⁻¹ * h * f₀ with hg
  have hgc : g ∈ zc c := (stab_iff al c f₀ W₀ hmk h).1 (by
    rw [hh, ContinuousMulEquiv.symm_apply_apply, hst]; exact mem_cyclicClosure_self cw₀)
  have hcg : c ∈ zc g := by
    have h2 : al.symm (f₀ * c * f₀⁻¹) ∈ twStab W₀ :=
      (stab_iff al c f₀ W₀ hmk _).2 (by rw [show f₀⁻¹ * (f₀ * c * f₀⁻¹) * f₀ = c by group]; exact mem_cyclicClosure_self c)
    rw [hst] at h2
    have h3 : f₀ * c * f₀⁻¹ ∈ (zc h : Set F) := by
      rw [hh, ← marking_image_zc]; exact ⟨_, h2, by simp⟩
    have h4 : c ∈ (fun x => f₀⁻¹ * x * f₀⁻¹⁻¹) '' (zc h : Set F) := ⟨_, h3, by group⟩
    rw [conj_image_cyclicClosure] at h4
    rw [hg]; simpa using h4
  have hZ : zc (g ^ N) = zc (c ^ N) := cyclicClosure_pow_eq_of_mem N hgc hcg
  have ha : ∀ m : ℕ, g ^ m ∈ zc (g ^ N) → (N : ℤ) ∣ m := by
    intro m hm
    have h1 : f₀ * g ^ m * f₀⁻¹ ∈ (zc (f₀ * g ^ N * f₀⁻¹) : Set F) := by
      rw [← conj_image_cyclicClosure]; exact ⟨_, hm, rfl⟩
    rw [← conj_pow, ← conj_pow, show f₀ * g * f₀⁻¹ = h by rw [hg]; group, hh, ← map_pow, ← map_pow,
      ← marking_image_zc] at h1
    obtain ⟨w, hw, hw'⟩ := h1
    have : w = cw₀ ^ m := al.injective hw'
    rw [this] at hw
    exact_mod_cast hpd hw
  have ha' : ∀ m : ℤ, g ^ m ∈ zc (g ^ (N : ℕ)) → (N : ℤ) ∣ m := by
    intro m hm
    rcases le_or_gt 0 m with h0 | h0
    · have e : g ^ m.toNat = g ^ m := by rw [← zpow_natCast, Int.toNat_of_nonneg h0]
      have := ha m.toNat (by rw [e]; exact hm)
      rwa [Int.toNat_of_nonneg h0] at this
    · have e : g ^ (-m).toNat = (g ^ m)⁻¹ := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
      have h1 : g ^ (-m).toNat ∈ zc (g ^ N) := by rw [e]; exact (zc _).inv_mem hm
      have := ha _ h1
      rw [Int.toNat_of_nonneg (by omega)] at this
      exact (Int.dvd_neg).1 this
  obtain ⟨w, -, z₁, hz₁, ec⟩ := cover hN g hcg
  obtain ⟨v, -, z₀, hz₀, eg⟩ := cover hN c hgc
  have hzc : zc (g ^ N) ≤ zc c := fun x hx => zc_le_of_isClosed_of_mem (isClosed_zc c) (Subgroup.pow_mem _ hgc N) hx
  have hz₁c : z₁ ∈ zc c := hzc hz₁
  have hgwc : g ^ w ∈ zc c := Subgroup.pow_mem _ hgc w
  have hcm : Commute (g ^ w) z₁ := mul_comm_of_mem_cyclicClosure hgwc hz₁c
  have hd1 : (N : ℤ) ∣ 1 - w * v := by
    apply ha'
    have e3 : g = g ^ (w * v) * (z₁ ^ v * z₀) := by
      conv_lhs => rw [eg, ec]
      rw [hcm.mul_pow, pow_mul, mul_assoc]
    have e4 : g ^ ((1 : ℤ) - (w * v : ℕ)) = z₁ ^ v * z₀ := by
      have hc2 : Commute (g ^ (w * v)) (z₁ ^ v * z₀) :=
        mul_comm_of_mem_cyclicClosure (Subgroup.pow_mem _ hgc _) ((zc c).mul_mem ((zc c).pow_mem hz₁c v) (by
          rw [← hZ] at hz₀; exact hzc hz₀))
      rw [zpow_sub, zpow_one, zpow_natCast]
      calc g * (g ^ (w * v))⁻¹ = (g ^ (w * v) * (z₁ ^ v * z₀)) * (g ^ (w * v))⁻¹ := by rw [← e3]
        _ = z₁ ^ v * z₀ := by rw [hc2.eq]; group
    push_cast at e4
    rw [e4]
    exact (zc _).mul_mem ((zc _).pow_mem hz₁ v) (by rw [hZ]; exact hz₀)
  have hd2 : (N : ℤ) ∣ w * j := by
    apply ha'
    have hcj : c ^ j = g ^ ((w : ℤ) * j) * z₁ ^ j := by
      rw [ec, hcm.mul_zpow, zpow_mul, zpow_natCast]
    have : g ^ ((w : ℤ) * j) = c ^ j * (z₁ ^ j)⁻¹ := by rw [hcj]; group
    rw [this]
    exact (zc _).mul_mem (by rw [hZ]; exact hj) ((zc _).inv_mem ((zc _).zpow_mem hz₁ j))
  have : j = j * (1 - w * v) + v * (w * j) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)

theorem pin (hsep : InertiaGroupsSeparated) (hb1 : 1 < l ^ b) {v u : ℤ}
    (hform : (al : towerGaloisGroup₂ k L A l S → F) '' canonicalGeneratorsOver l b z V = conjugateCosetSet c (l ^ b) v) {f w : F}
    (hw : w ∈ zc (c ^ (l ^ b))) (hmem : f * (c ^ u * w) * f⁻¹ ∈ conjugateCosetSet c (l ^ b) v) :
    c ^ (u - v) ∈ zc (c ^ (l ^ b)) := by
  have := t2F hT hY hz al c f₀ V hVS W₀ hW₀ hmk
  obtain ⟨g, z₁, hz₁, e⟩ := id hmem
  have hNc : zc (c ^ (l ^ b)) ≤ zc c := zc_le_of_isClosed_of_mem (isClosed_zc c) ((zc c).pow_mem (mem_cyclicClosure_self c) _)
  have ha : c ^ u * w ∈ zc c := (zc c).mul_mem ((zc c).zpow_mem (mem_cyclicClosure_self c) u) (hNc hw)
  have ha' : c ^ v * z₁ ∈ zc c := (zc c).mul_mem ((zc c).zpow_mem (mem_cyclicClosure_self c) v) (hNc hz₁)
  have ek : (g⁻¹ * f) * (c ^ u * w) * (g⁻¹ * f)⁻¹ = c ^ v * z₁ := by
    rw [show (g⁻¹ * f) * (c ^ u * w) * (g⁻¹ * f)⁻¹ = g⁻¹ * (f * (c ^ u * w) * f⁻¹) * g by group, e]
    group
  have hne' : c ^ v * z₁ ≠ 1 := by
    intro h1
    have hm : g * (c ^ v * z₁) * g⁻¹ ∈ conjugateCosetSet c (l ^ b) v := ⟨g, z₁, hz₁, rfl⟩
    rw [← hform] at hm
    obtain ⟨si, ⟨W, hW, hsi⟩, hsi'⟩ := hm
    apply canonicalGenerator_ne_one hT hY hz hb1 W ⟨V, hVS, hW⟩ hsi
    apply al.injective
    rw [hsi', h1, map_one]; group
  have hne : c ^ u * w ≠ 1 := by
    intro h1; apply hne'; rw [← ek, h1]; group
  have hX : al.symm (f₀ * (c ^ u * w) * f₀⁻¹) ∈ twStab W₀ :=
    (stab_iff al c f₀ W₀ hmk _).2 (by rw [show f₀⁻¹ * (f₀ * (c ^ u * w) * f₀⁻¹) * f₀ = c ^ u * w by group]; exact ha)
  have hX1 : al.symm (f₀ * (c ^ u * w) * f₀⁻¹) ≠ 1 := by
    intro h1
    apply hne
    have : f₀ * (c ^ u * w) * f₀⁻¹ = 1 := by
      have := congrArg al h1; simpa using this
    calc c ^ u * w = f₀⁻¹ * (f₀ * (c ^ u * w) * f₀⁻¹) * f₀ := by group
      _ = 1 := by rw [this]; group
  have hκ : al.symm (f₀ * (g⁻¹ * f) * f₀⁻¹) * al.symm (f₀ * (c ^ u * w) * f₀⁻¹) *
      (al.symm (f₀ * (g⁻¹ * f) * f₀⁻¹))⁻¹ ∈ twStab W₀ := by
    rw [← map_inv, ← map_mul, ← map_mul]
    refine (stab_iff al c f₀ W₀ hmk _).2 ?_
    rw [show f₀⁻¹ * (f₀ * (g⁻¹ * f) * f₀⁻¹ * (f₀ * (c ^ u * w) * f₀⁻¹) * (f₀ * (g⁻¹ * f) * f₀⁻¹)⁻¹) * f₀ =
      (g⁻¹ * f) * (c ^ u * w) * (g⁻¹ * f)⁻¹ by group, ek]
    exact ha'
  have hk := sep_norm hT hsep W₀ ⟨V, hVS, hW₀⟩ hX hX1 hκ
  have hk' : g⁻¹ * f ∈ zc c := by
    have := (stab_iff al c f₀ W₀ hmk _).1 hk
    rwa [show f₀⁻¹ * (f₀ * (g⁻¹ * f) * f₀⁻¹) * f₀ = g⁻¹ * f by group] at this
  have hc := mul_comm_of_mem_cyclicClosure hk' ha
  have hEq : c ^ u * w = c ^ v * z₁ := by
    rw [← ek, hc]; group
  have hcu : c ^ u = c ^ v * z₁ * w⁻¹ := eq_mul_inv_of_mul_eq hEq
  rw [show u - v = -v + u by ring, zpow_add, zpow_neg, hcu,
    show (c ^ v)⁻¹ * (c ^ v * z₁ * w⁻¹) = z₁ * w⁻¹ by group]
  exact (zc _).mul_mem hz₁ ((zc _).inv_mem hw)

end CanonicalGeneratorsUnderMarking
end G
end PadicSections

end
