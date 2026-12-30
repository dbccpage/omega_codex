import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.CosetVector
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ContragredientWhittakerVector
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

def UnipotentInterConjugate (t : x.G n) : Subgroup (Uni x n) :=
  (ZKs x n).comap ((MulAut.conj t⁻¹).toMonoidHom.comp (Uni x n).subtype)

theorem mem_Ht {t : x.G n} {u : Uni x n} : u ∈ UnipotentInterConjugate t ↔ t⁻¹ * (u : x.G n) * t ∈ CenterMulIntegralPoints x n := by
  simp [UnipotentInterConjugate, Subgroup.mem_comap, mem_centreCompactSubgroup_iff]

theorem unipotentChar_eq_apply_superdiagonal (ψ : AddChar x.K Circle) (u : x.G n) : superdiagonalCharacter ψ u = ((ψ (sd u) : Circle) : ℂ) := rfl

def ContragredientSummand (ψ : AddChar x.K Circle) (L : Lam x n) (t : x.G n) (a : L.V) (f : x.G n → Module.Dual ℂ L.V) (u : Uni x n) : ℂ :=
  superdiagonalCharacter ψ (u : x.G n) * f (t⁻¹ * (u : x.G n)) a

def ContragredientCosetSum (ψ : AddChar x.K Circle) (L : Lam x n) (t : x.G n) (a : L.V) (f : x.G n → Module.Dual ℂ L.V) : ℂ :=
  ∑ᶠ q : Quotient (QuotientGroup.rightRel (UnipotentInterConjugate t)), ContragredientSummand ψ L t a f q.out

def Eig (ψ : AddChar x.K Circle) (L : Lam x n) (t : x.G n) (a : L.V) : Prop :=
  ∀ u : Uni x n, u ∈ UnipotentInterConjugate t → L.ρ (t⁻¹ * (u : x.G n) * t) a = superdiagonalCharacter ψ (u : x.G n) • a

variable {ψ : AddChar x.K Circle} {L : Lam x n} {t : x.G n} {a : L.V}

theorem Fs_inv (ha : Eig ψ L t a) {f : x.G n → Module.Dual ℂ L.V} (hf : f ∈ cIndDSet L) {w : Uni x n}
    (hw : w ∈ UnipotentInterConjugate t) (u : Uni x n) : ContragredientSummand ψ L t a f (w * u) = ContragredientSummand ψ L t a f u := by
  have e1 : t⁻¹ * ((w : x.G n) * (u : x.G n)) = (t⁻¹ * (w : x.G n) * t) * (t⁻¹ * (u : x.G n)) := by group
  have e2 : (t⁻¹ * (w : x.G n) * t)⁻¹ = t⁻¹ * ((w⁻¹ : Uni x n) : x.G n) * t := by
    rw [Subgroup.coe_inv]; group
  unfold ContragredientSummand
  rw [Subgroup.coe_mul, e1, hf.1 _ (mem_Ht.1 hw), LinearMap.comp_apply, e2, ha _ (inv_mem hw), map_smul,
    smul_eq_mul, unipotentChar_eq_apply_superdiagonal, unipotentChar_eq_apply_superdiagonal, unipotentChar_eq_apply_superdiagonal, sd_mul w.2 u.2, AddChar.map_add_eq_mul, Circle.coe_mul]
  have e3 : ((ψ (sd (w : x.G n)) : Circle) : ℂ) * ((ψ (sd ((w⁻¹ : Uni x n) : x.G n)) : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← sd_mul w.2 (w⁻¹).2, ← Subgroup.coe_mul, mul_inv_cancel,
      Subgroup.coe_one, sd_one, AddChar.map_zero_eq_one, Circle.coe_one]
  linear_combination (((ψ (sd (u : x.G n)) : Circle) : ℂ) * f (t⁻¹ * (u : x.G n)) a) * e3

theorem Fs_out (ha : Eig ψ L t a) {f : x.G n → Module.Dual ℂ L.V} (hf : f ∈ cIndDSet L) (u : Uni x n) :
    ContragredientSummand ψ L t a f (Quotient.mk (QuotientGroup.rightRel (UnipotentInterConjugate t)) u).out = ContragredientSummand ψ L t a f u := by
  have h1 := QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel (UnipotentInterConjugate t)) u)
  have h2 := Fs_inv ha hf h1 (Quotient.mk (QuotientGroup.rightRel (UnipotentInterConjugate t)) u).out
  rw [inv_mul_cancel_right] at h2
  exact h2.symm

theorem Fs_fin {f : x.G n → Module.Dual ℂ L.V} (hf : f ∈ cIndDSet L) :
    (Function.support fun q : Quotient (QuotientGroup.rightRel (UnipotentInterConjugate t)) => ContragredientSummand ψ L t a f q.out).Finite := by
  obtain ⟨C, hC⟩ := hf.2.1
  refine Set.Finite.subset (C.finite_toSet.biUnion (t := fun c =>
    {q : Quotient (QuotientGroup.rightRel (UnipotentInterConjugate t)) | ∃ k ∈ CenterMulIntegralPoints x n, t⁻¹ * (q.out : x.G n) = k * c})
    (fun c _ => ?_)) fun q hq => ?_
  · refine Set.Subsingleton.finite fun q hq r hr => ?_
    obtain ⟨k, hk, he⟩ := hq
    obtain ⟨l, hl, hf'⟩ := hr
    have : (r.out * q.out⁻¹ : Uni x n) ∈ UnipotentInterConjugate t := by
      rw [mem_Ht, Subgroup.coe_mul, Subgroup.coe_inv]
      have e1 : t⁻¹ * ((r.out : x.G n) * (q.out : x.G n)⁻¹) * t =
          (t⁻¹ * (r.out : x.G n)) * (t⁻¹ * (q.out : x.G n))⁻¹ := by group
      rw [e1, hf', he, show l * c * (k * c)⁻¹ = l * k⁻¹ by group]
      exact centreCompact_mul_mem hl (centreCompact_inv_mem hk)
    rw [← Quotient.out_eq q, ← Quotient.out_eq r]
    exact Quotient.sound (QuotientGroup.rightRel_apply.2 this)
  · have h0 : f (t⁻¹ * (q.out : x.G n)) ≠ 0 := fun h0 => hq (by simp [ContragredientSummand, h0])
    obtain ⟨c, hc, hk⟩ := hC _ h0
    exact Set.mem_biUnion (Finset.mem_coe.2 hc) hk

theorem contragredientCosetSum_add {f g : x.G n → Module.Dual ℂ L.V} (hf : f ∈ cIndDSet L) (hg : g ∈ cIndDSet L) :
    ContragredientCosetSum ψ L t a (f + g) = ContragredientCosetSum ψ L t a f + ContragredientCosetSum ψ L t a g := by
  unfold ContragredientCosetSum
  rw [← finsum_add_distrib (Fs_fin hf) (Fs_fin hg)]
  refine finsum_congr fun q => ?_
  simp [ContragredientSummand, mul_add]

theorem Ls_map_smul (r : ℂ) {f : x.G n → Module.Dual ℂ L.V} (hf : f ∈ cIndDSet L) : ContragredientCosetSum ψ L t a (r • f) = r * ContragredientCosetSum ψ L t a f := by
  unfold ContragredientCosetSum
  rw [mul_finsum' _ _ (Fs_fin hf)]
  refine finsum_congr fun q => ?_
  simp [ContragredientSummand]
  ring

theorem Ls_unipotent_translate (ha : Eig ψ L t a) {f f' : x.G n → Module.Dual ℂ L.V} (hf : f ∈ cIndDSet L) (w : Uni x n)
    (hff : ∀ g, f' g = f (g * (w : x.G n))) : ContragredientCosetSum ψ L t a f' = ((ψ⁻¹ (sd (w : x.G n)) : Circle) : ℂ) * ContragredientCosetSum ψ L t a f := by
  let e : Quotient (QuotientGroup.rightRel (UnipotentInterConjugate t)) ≃ Quotient (QuotientGroup.rightRel (UnipotentInterConjugate t)) :=
    Quotient.congr (Equiv.mulRight w) (fun u v => by
      show QuotientGroup.rightRel (UnipotentInterConjugate t) u v ↔ QuotientGroup.rightRel (UnipotentInterConjugate t) (u * w) (v * w)
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, show v * w * (u * w)⁻¹ = v * u⁻¹ by group])
  unfold ContragredientCosetSum
  rw [mul_finsum' _ _ (Fs_fin hf), ← finsum_comp_equiv e
    (f := fun q => ((ψ⁻¹ (sd (w : x.G n)) : Circle) : ℂ) * ContragredientSummand ψ L t a f q.out)]
  refine finsum_congr fun q => ?_
  have he : e q = Quotient.mk (QuotientGroup.rightRel (UnipotentInterConjugate t)) (q.out * w) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  rw [he, Fs_out ha hf]
  unfold ContragredientSummand
  rw [hff, Subgroup.coe_mul, unipotentChar_eq_apply_superdiagonal, unipotentChar_eq_apply_superdiagonal, sd_mul q.out.2 w.2, AddChar.map_add_eq_mul, Circle.coe_mul,
    AddChar.inv_apply, mul_assoc]
  have e3 : ((ψ (-sd (w : x.G n)) : Circle) : ℂ) * ((ψ (sd (w : x.G n)) : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one]
  linear_combination (-(((ψ (sd (q.out : x.G n)) : Circle) : ℂ) * f (t⁻¹ * ((q.out : x.G n) * (w : x.G n))) a)) * e3

theorem Ls_F2_eq_one (ha : Eig ψ L t a) {P : Module.Dual ℂ L.V} (hP : P a = 1) : ContragredientCosetSum ψ L t a (F2 L t P) = 1 := by
  unfold ContragredientCosetSum
  rw [finsum_eq_single _ (Quotient.mk (QuotientGroup.rightRel (UnipotentInterConjugate t)) 1)]
  · rw [Fs_out ha (F2_mem L t P)]
    have h1 : (1 : x.G n) ∈ CenterMulIntegralPoints x n := one_mem (ZKs x n)
    simp [ContragredientSummand, F2, unipotentChar_eq_apply_superdiagonal, sd_one, h1, L.one, hP]
  · intro q hq
    by_contra h0
    have h2 : F2 L t P (t⁻¹ * (q.out : x.G n)) ≠ 0 := fun h => h0 (by simp [ContragredientSummand, h])
    have h3 : q.out ∈ UnipotentInterConjugate t := mem_Ht.2 (F2_ne L t P h2)
    refine hq ?_
    rw [← Quotient.out_eq q]
    exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using h3))

end ArtinGaloisProofs.ContragredientWhittakerVector

open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.ContragredientWhittakerVector in
theorem ArtinGalois.EllipticWhittakerLocal.d3Dual_holds : ArtinGalois.EllipticWhittakerLocal.D3Dual := by
  unfold ArtinGalois.EllipticWhittakerLocal.D3Dual ArtinGalois.EllipticWhittakerLocal.DualCompactInductionWhittakerVector
  intro x D n e ϖ ψ₀ β L σ₂ T₂ t a P hn he h _ hβ hL _ hinj hrange hT hP huv
  have hmem : ∀ b, T₂ b ∈ cIndDSet L := fun b => hrange ▸ Set.mem_range_self b
  have ha : Eig D.ψ L t a := fun u hu => (huv _ u.2 (conj_int hn u.2 (mem_Ht.1 hu))).1
  obtain ⟨v₂, hv₂⟩ : F2 L t P ∈ Set.range T₂ := hrange ▸ F2_mem L t P
  refine ⟨{ toFun := fun b => ContragredientCosetSum D.ψ L t a (T₂ b)
            map_add' := fun b c => by rw [map_add, contragredientCosetSum_add (hmem b) (hmem c)]
            map_smul' := fun r b => by rw [map_smul, Ls_map_smul r (hmem b), RingHom.id_apply, smul_eq_mul] },
    v₂, 1, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu1 hu2 b
    exact Ls_unipotent_translate ha (hmem b) (⟨u, hu1, hu2⟩ : Uni x n) (fun g => hT u b g)
  · show ContragredientCosetSum D.ψ L t a (T₂ v₂) = 1
    rw [hv₂, Ls_F2_eq_one ha hP]
  · intro g hg
    rw [hv₂] at hg
    exact ⟨g * t, F2_ne L t P hg, by group⟩
  · rw [hv₂]
    have h1 : (1 : x.G n) ∈ CenterMulIntegralPoints x n := one_mem (ArtinGaloisProofs.a5_e1b.ZKs x n)
    simp [F2, h1, L.one]
  · intro X g hX hg
    refine hinj (funext fun y => ?_)
    rw [hT, hv₂]
    let Y : IntegralLocalMatrix x n := fun i j => ⟨X i j, Valued.toNormedField.norm_le_one_iff.1 (hX i j)⟩
    have hY : InCongruenceSubgroup₂ ϖ e Y (t⁻¹ * g * t) := by
      show (t⁻¹ * g * t).val = 1 + ((ϖ : x.K) ^ e) • X
      rw [Units.val_mul, Units.val_mul, hg]
      simp only [Matrix.mul_assoc]
      rw [Units.inv_mul, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact F2_right L t P (ArtinGaloisProofs.a5_e1b.mem_ZK_of_inKm h (by omega) hY) (levelSubgroup_acts_trivially L h he ψ₀ hβ hL hY) y
