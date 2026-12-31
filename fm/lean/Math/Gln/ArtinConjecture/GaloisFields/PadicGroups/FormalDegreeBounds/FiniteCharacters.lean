import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.UnramifiedTwists
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Mathlib.RingTheory.RootsOfUnity.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass

section ch
variable {x : LocalCorrespondence.LF}

def U0 (x : LocalCorrespondence.LF) : Subgroup x.Kˣ where
  carrier := {z | Valued.v (z : x.K) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul, map_mul] at ha hb ⊢
    rw [ha, hb, one_mul]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val, map_inv₀] at ha ⊢
    rw [ha, inv_one]

def H0 (x : LocalCorrespondence.LF) (r : WithZero (Multiplicative ℤ)) (hr : r ≤ 1) : Subgroup (U0 x) where
  carrier := {z | Valued.v (((z : x.Kˣ) : x.K) - 1) ≤ r}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Subgroup.coe_mul, Units.val_mul] at ha hb ⊢
    have e : ((a : x.Kˣ) : x.K) * ((b : x.Kˣ) : x.K) - 1 = ((a : x.Kˣ) : x.K) * (((b : x.Kˣ) : x.K) - 1) +
        (((a : x.Kˣ) : x.K) - 1) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ha)
    rw [map_mul, a.2, one_mul]; exact hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Subgroup.coe_inv, Units.val_inv_eq_inv_val] at ha ⊢
    have hne : ((a : x.Kˣ) : x.K) ≠ 0 := Units.ne_zero _
    have e : ((a : x.Kˣ) : x.K)⁻¹ - 1 = -((((a : x.Kˣ) : x.K) - 1) * ((a : x.Kˣ) : x.K)⁻¹) := by
      field_simp; ring
    rw [e, Valuation.map_neg, map_mul, map_inv₀, a.2, inv_one, mul_one]
    exact ha

theorem valuation_uniformizer_pow_le_one (D : LocalCorrespondence.Ms x) (e : ℕ) : Valued.v ((D.ϖ : x.K) ^ e) ≤ 1 := by
  rw [map_pow]
  refine pow_le_one₀ zero_le ?_
  have h : Valued.v (D.ϖ : x.K) = WithZero.exp (-1 : ℤ) := D.unif
  rw [h, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp.2 (by norm_num)

theorem quot_finite (D : LocalCorrespondence.Ms x) (e : ℕ) :
    Finite (U0 x ⧸ H0 x (Valued.v ((D.ϖ : x.K) ^ e)) (valuation_uniformizer_pow_le_one D e)) := by
  set r := Valued.v ((D.ϖ : x.K) ^ e)
  have hr : r ≤ 1 := valuation_uniformizer_pow_le_one D e
  obtain ⟨t, -, ht⟩ := (SymplecticTransfer.isCompact_int x.v).elim_nhds_subcover
    (fun c => {y : x.K | Valued.v (y - c) ≤ Valued.v (((D.ϖ ^ e : x.Kˣ)) : x.K)})
    (fun c _ => ArtinGaloisProofs.FamilyCount.ball_nhds (D.ϖ ^ e) c)
  have hr' : Valued.v (((D.ϖ ^ e : x.Kˣ)) : x.K) = r := by rw [Units.val_pow_eq_pow_val]
  let f : t → U0 x ⧸ H0 x r hr := fun c =>
    if h : ∃ u : U0 x, Valued.v (((u : x.Kˣ) : x.K) - c.1) ≤ r then QuotientGroup.mk h.choose else 1
  refine Finite.of_surjective f fun q => ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hu1 : ‖((u : x.Kˣ) : x.K)‖ ≤ 1 := by
    rw [← SymplecticTransfer.mem_int_iff, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    exact le_of_eq u.2
  have hmem := ht hu1
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨c, hc, hcu⟩ := hmem
  rw [hr'] at hcu
  have hex : ∃ u' : U0 x, Valued.v (((u' : x.Kˣ) : x.K) - c) ≤ r := ⟨u, hcu⟩
  refine ⟨⟨c, hc⟩, ?_⟩
  simp only [f, dif_pos hex]
  rw [QuotientGroup.eq]
  have h2 := hex.choose_spec
  set u' := hex.choose
  show Valued.v ((((u'⁻¹ * u : U0 x) : x.Kˣ) : x.K) - 1) ≤ r
  have hne : ((u' : x.Kˣ) : x.K) ≠ 0 := Units.ne_zero _
  have e1 : (((u'⁻¹ * u : U0 x) : x.Kˣ) : x.K) - 1 =
      ((((u : x.Kˣ) : x.K) - c) - (((u' : x.Kˣ) : x.K) - c)) * ((u' : x.Kˣ) : x.K)⁻¹ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp; ring
  rw [e1, map_mul, map_inv₀, u'.2, inv_one, mul_one, sub_eq_add_neg]
  exact le_trans (Valuation.map_add _ _ _) (max_le hcu (by rw [Valuation.map_neg]; exact h2))

theorem decomp (D : LocalCorrespondence.Ms x) (z : x.Kˣ) : ∃ (m : ℤ) (u : U0 x), z = D.ϖ ^ m * u := by
  have hz : Valued.v (z : x.K) ≠ 0 := by simp
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (z : x.K) = WithZero.exp m :=
    ⟨WithZero.log (Valued.v (z : x.K)), (WithZero.exp_log hz).symm⟩
  have hϖ : Valued.v (((D.ϖ ^ (-m) : x.Kˣ)) : x.K) = WithZero.exp m := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, D.unif, ← WithZero.exp_zsmul]
    simp
  refine ⟨-m, ⟨D.ϖ ^ m * z, ?_⟩, ?_⟩
  · show Valued.v (((D.ϖ ^ m * z : x.Kˣ)) : x.K) = 1
    rw [Units.val_mul, map_mul, hm, Units.val_zpow_eq_zpow_val, map_zpow₀, D.unif, ← WithZero.exp_zsmul,
      ← WithZero.exp_add]
    simp
  · simp only [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]

theorem chars_finite (D : LocalCorrespondence.Ms x) (e : ℕ) :
    Set.Finite {ω : x.Kˣ →* ℂˣ | ω D.ϖ = 1 ∧
      ∀ z : x.Kˣ, Valued.v ((z : x.K) - 1) ≤ Valued.v ((D.ϖ : x.K) ^ e) → ω z = 1} := by
  have hr : Valued.v ((D.ϖ : x.K) ^ e) ≤ 1 := valuation_uniformizer_pow_le_one D e
  have := quot_finite D e
  haveI : (H0 x (Valued.v ((D.ϖ : x.K) ^ e)) hr).Normal := Subgroup.normal_of_comm _
  haveI : Finite (U0 x ⧸ H0 x (Valued.v ((D.ϖ : x.K) ^ e)) hr →* ℂˣ) := inferInstance
  let Φ : (x.Kˣ →* ℂˣ) → (U0 x ⧸ H0 x (Valued.v ((D.ϖ : x.K) ^ e)) hr →* ℂˣ) := fun ω =>
    if h : H0 x (Valued.v ((D.ϖ : x.K) ^ e)) hr ≤ (ω.comp (U0 x).subtype).ker then QuotientGroup.lift _ _ h else 1
  refine Set.Finite.of_injOn (f := Φ) (t := Set.univ) (fun _ _ => trivial) ?_ Set.finite_univ
  intro ω hω ω' hω' he
  have hle : ∀ ψ : x.Kˣ →* ℂˣ, (∀ z : x.Kˣ, Valued.v ((z : x.K) - 1) ≤ Valued.v ((D.ϖ : x.K) ^ e) → ψ z = 1) →
      H0 x (Valued.v ((D.ϖ : x.K) ^ e)) hr ≤ (ψ.comp (U0 x).subtype).ker := fun ψ h u hu => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact h _ (show Valued.v ((((u : x.Kˣ)) : x.K) - 1) ≤ _ from hu)
  have hU : ∀ u : U0 x, ω u = ω' u := by
    intro u
    have := congrArg (fun φ : U0 x ⧸ H0 x (Valued.v ((D.ϖ : x.K) ^ e)) hr →* ℂˣ => φ (QuotientGroup.mk u)) he
    simp only [Φ, dif_pos (hle ω hω.2), dif_pos (hle ω' hω'.2), QuotientGroup.lift_mk, MonoidHom.comp_apply,
      Subgroup.coe_subtype] at this
    exact this
  ext1 z
  obtain ⟨m, u, rfl⟩ := decomp D z
  rw [map_mul, map_mul, map_zpow, map_zpow, hω.1, hω'.1, hU u]

end ch
end ArtinGaloisProofs.SplitPlacesMass
