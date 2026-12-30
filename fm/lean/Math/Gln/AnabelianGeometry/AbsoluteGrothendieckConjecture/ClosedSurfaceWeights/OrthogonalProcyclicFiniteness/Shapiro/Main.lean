import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem quotient_mk_eq_mk_one_iff_mem {U : Subgroup F} {t : F} :
    ((t : F) : F ⧸ U) = ((1 : F) : F ⧸ U) ↔ t ∈ U := by
  rw [QuotientGroup.eq]; simp

theorem cosetCrossedMap_one {U : Subgroup F} {u : F → F ⧸ U → ZMod p} (hu : isCosetCrossedMap p U u) :
    u 1 = 0 := by
  funext q
  have := congrFun (hu.2 1 1) q
  simp only [mul_one, inv_one, one_smul, Pi.add_apply] at this
  simp only [Pi.zero_apply]
  linear_combination -this

theorem cosetCrossedMap_apply_coset {U : Subgroup F} {u : F → F ⧸ U → ZMod p} (hu : isCosetCrossedMap p U u) (g t : F) :
    u g (t : F ⧸ U) = u (t⁻¹ * g) ((1 : F) : F ⧸ U) - u t⁻¹ ((1 : F) : F ⧸ U) := by
  have h := congrFun (hu.2 t⁻¹ g) ((1 : F) : F ⧸ U)
  simp only [Pi.add_apply, inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h
  rw [h]; ring

theorem cosetCrossedMap_mul_of_mem {U : Subgroup F} {u : F → F ⧸ U → ZMod p} (hu : isCosetCrossedMap p U u) (x y : F)
    (hx : x ∈ U) :
    u (x * y) ((1 : F) : F ⧸ U) = u x ((1 : F) : F ⧸ U) + u y ((1 : F) : F ⧸ U) := by
  have h := congrFun (hu.2 x y) ((1 : F) : F ⧸ U)
  simp only [Pi.add_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h
  rw [h, quotient_mk_eq_mk_one_iff_mem.2 (inv_mem hx)]

theorem cosetCrossedMap_inv_of_mem {U : Subgroup F} {u : F → F ⧸ U → ZMod p} (hu : isCosetCrossedMap p U u) (w : F)
    (hw : w ∈ U) : u w⁻¹ ((1 : F) : F ⧸ U) = - u w ((1 : F) : F ⧸ U) := by
  have h := cosetCrossedMap_mul_of_mem hu w w⁻¹ hw
  rw [mul_inv_cancel, cosetCrossedMap_one hu, Pi.zero_apply] at h
  linear_combination -h

theorem cosetCrossedMap_inv_mul_of_mem {U : Subgroup F} {u : F → F ⧸ U → ZMod p} (hu : isCosetCrossedMap p U u) (s w : F)
    (hw : w ∈ U) :
    u (s * w)⁻¹ ((1 : F) : F ⧸ U) = u s⁻¹ ((1 : F) : F ⧸ U) - u w ((1 : F) : F ⧸ U) := by
  rw [mul_inv_rev, cosetCrossedMap_mul_of_mem hu _ _ (inv_mem hw), cosetCrossedMap_inv_of_mem hu w hw]; ring
end

theorem shapiroModP_holds : shapiroLemmaModP p := by
  intro F _ _ _ _ _ _ U hU
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun l hl => ?_⟩
  · refine ⟨(hu.1 _).comp_continuous continuous_subtype_val, fun x hx y _ => ?_⟩
    exact cosetCrossedMap_mul_of_mem hu x y hx
  · constructor
    · rintro ⟨φ, hφ⟩ h hh
      rw [hφ h]
      simp only [Pi.sub_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      rw [quotient_mk_eq_mk_one_iff_mem.2 (inv_mem hh), sub_self]
    · intro h0
      have key : ∀ s : F, u ((s : F ⧸ U).out)⁻¹ ((1 : F) : F ⧸ U) = u s⁻¹ ((1 : F) : F ⧸ U) := by
        intro s
        obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul U s
        rw [hw, cosetCrossedMap_inv_mul_of_mem hu s w w.2, h0 w w.2, sub_zero]
      refine ⟨fun q => u (q.out)⁻¹ ((1 : F) : F ⧸ U), fun g => ?_⟩
      funext q
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [Pi.sub_apply, MulAction.Quotient.smul_mk, smul_eq_mul]
      rw [key, key, cosetCrossedMap_apply_coset hu g t, mul_inv_rev, inv_inv]
  · classical
    have hl1 : l 1 = 0 := by
      have := hl.2 1 U.one_mem 1 U.one_mem
      rw [mul_one] at this
      linear_combination -this
    have hlinv : ∀ w ∈ U, l w⁻¹ = - l w := by
      intro w hw
      have := hl.2 w hw w⁻¹ (inv_mem hw)
      rw [mul_inv_cancel, hl1] at this
      linear_combination -this
    let ψ : F → ZMod p := fun t => - l (((t : F ⧸ U).out)⁻¹ * t)
    have hψ : ∀ t w, w ∈ U → ψ (t * w) = ψ t - l w := by
      intro t w hw
      have e : ((t * w : F) : F ⧸ U) = (t : F ⧸ U) := by
        rw [QuotientGroup.eq]; simpa using hw
      have hm : ((t : F ⧸ U).out)⁻¹ * t ∈ U := by
        obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U t
        rw [hv]; simp
      show - l (((t * w : F) : F ⧸ U).out⁻¹ * (t * w)) = - l (((t : F ⧸ U).out)⁻¹ * t) - l w
      rw [e, ← mul_assoc, hl.2 _ hm w hw]; ring
    have hψlc : IsLocallyConstant ψ := by
      rw [IsLocallyConstant.iff_eventually_eq]; intro s
      have hO : IsOpen (Subtype.val '' {x : U | l x = 0} : Set F) :=
        hU.isOpenMap_subtype_val _ (hl.1.isOpen_fiber 0)
      have h1O : (1 : F) ∈ Subtype.val '' {x : U | l x = 0} := ⟨1, hl1, rfl⟩
      have ht : Tendsto (fun s' => s⁻¹ * s') (𝓝 s) (𝓝 1) := by
        simpa using ((continuous_const_mul s⁻¹).tendsto s)
      filter_upwards [ht (hO.mem_nhds h1O)] with s' hs'
      obtain ⟨x, hx0, hx⟩ := hs'
      have hs'' : s' = s * x := by rw [hx, mul_inv_cancel_left]
      rw [hs'', hψ s x x.2]
      have hx0' : l x = 0 := hx0
      rw [hx0', sub_zero]
    let u : F → F ⧸ U → ZMod p := fun g q => ψ (g⁻¹ * q.out) - ψ q.out
    have hu_mk : ∀ g t : F, u g (t : F ⧸ U) = ψ (g⁻¹ * t) - ψ t := by
      intro g t
      obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul U t
      show ψ (g⁻¹ * (t : F ⧸ U).out) - ψ (t : F ⧸ U).out = ψ (g⁻¹ * t) - ψ t
      rw [hw, ← mul_assoc, hψ _ w w.2, hψ _ w w.2]; ring
    refine ⟨u, ⟨fun q => ?_, fun g h => ?_⟩, fun h hh => ?_⟩
    · obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
      have : (fun g => u g (t : F ⧸ U)) = (fun a => a - ψ t) ∘ (ψ ∘ fun g => g⁻¹ * t) := by
        funext g; simp only [hu_mk, Function.comp]
      rw [this]
      exact (hψlc.comp_continuous (continuous_inv.mul continuous_const)).comp _
    · funext q
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [Pi.add_apply, MulAction.Quotient.smul_mk, smul_eq_mul, hu_mk, mul_inv_rev, mul_assoc]
      ring
    · rw [hu_mk, mul_one]
      have := hψ 1 h⁻¹ (inv_mem hh)
      rw [one_mul] at this
      rw [this, hlinv h hh]; ring

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
