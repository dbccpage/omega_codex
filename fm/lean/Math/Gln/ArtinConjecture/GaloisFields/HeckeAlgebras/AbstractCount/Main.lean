import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AbstractCount.LatticeFreeModule
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AbstractCount.LatticeRank
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open scoped Classical Matrix Topology
open AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.UnitaryFormCount Filter ArtinGaloisProofs.B3abs
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData

theorem n_abs_holds : N_abs := by
  intro hCA p _ E Γ₁ Γ' κ I _ _ _ _ Δ K H K₁ U' τ₁ τ' θ J cf f₀ c₀ fd hKH hHK nor hpa t1 tm u1 um com θm θK hR free
    hops hf₀ hne he₀
  obtain ⟨a, hpa⟩ := hpa
  obtain ⟨R, hR⟩ := hR
  have C : Cx Δ K K₁ U' τ₁ τ' := ⟨hKH.trans hHK, nor, t1, tm, u1, um, fun a ha b hb => (com a ha).1 b hb, free⟩
  have hc : ∀ a ∈ K₁, ∀ b j, Commute (τ₁ a) (cf b j) := fun a ha b j => (com a ha).2 b j
  haveI := C.normal
  have hcard : Nat.card (↥K₁ ⧸ K.subgroupOf K₁) = p ^ a := hpa
  haveI : Finite (↥K₁ ⧸ K.subgroupOf K₁) := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  haveI : Finite (LevelDoubleCosetQuotient Δ K₁ U') := Finite.of_surjective
    (fun r : R => (DoubleCoset.mk Δ (K₁.prod U') (r : Γ₁ × Γ') : LevelDoubleCosetQuotient Δ K₁ U')) fun q => by
      obtain ⟨δ, hδ, r, hr, u, hu, e⟩ := hR q.out
      refine ⟨⟨r, hr⟩, ?_⟩
      show DoubleCoset.mk Δ (K₁.prod U') r = q
      conv_rhs => rw [← CompatibilityTheory.DoubleCoset.out_eq' Δ (K₁.prod U') q]
      exact (CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨δ, hδ, u, hu, e⟩
  haveI := Fintype.ofFinite (LevelDoubleCosetQuotient Δ K₁ U')
  have hT : ∀ f ∈ M Δ K U' τ₁ τ', ∀ b, T (J b) (cf b) f ∈ M Δ K U' τ₁ τ' := fun f hf b => (hops f hf).1 b
  have hsp : M Δ K U' τ₁ τ' ≤ Submodule.span (Ql p)
      {f | f ∈ M Δ K U' τ₁ τ' ∧ ∀ b, ∃ c : Ql p, T (J b) (cf b) f = c • f} := fun f hf => (hops f hf).2.2
  obtain ⟨e, hee, hes, hse⟩ := exists_e (c₀ := c₀) C fd hc hT hsp
  obtain ⟨f₁, hf₁0, hf₁i, hf₁G, hf₁a⟩ := int_eigen (J := J) (cf := cf) C (hKH.trans hHK) hf₀ hne he₀
  obtain ⟨x₁, hx₁⟩ := Psi_surj C hf₁G.1 hf₁i
  let H' : Subgroup (↥K₁ ⧸ K.subgroupOf K₁) := (H.subgroupOf K₁).map (QuotientGroup.mk' _)
  have hout : ∀ h ∈ H', ((h.out : K₁) : Γ₁) ∈ H := by
    rintro h ⟨a, ha, rfl⟩
    have h1 : (a : Γ₁)⁻¹ * ((QuotientGroup.mk' (K.subgroupOf K₁) a).out : K₁) ∈ K :=
      Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm)
    have h2 := H.mul_mem (Subgroup.mem_subgroupOf.1 ha) (hKH h1)
    rwa [mul_inv_cancel_left] at h2
  have hθ : ∀ a b : Γ₁, a ∈ H → a⁻¹ * b ∈ K → θ b = θ a := fun a b ha hb => by
    have := θm a ha _ (hKH hb)
    rwa [mul_inv_cancel_left, θK _ hb, mul_one] at this
  let θh : H' →* OE E :=
    { toFun := fun h => θ (((h : ↥K₁ ⧸ K.subgroupOf K₁).out : K₁) : Γ₁)
      map_one' := θK _ (Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' _)))
      map_mul' := fun g h => by
        rw [← θm _ (hout _ g.2) _ (hout _ h.2), ← Subgroup.coe_mul K₁]
        refine hθ _ _ (H.mul_mem (hout _ g.2) (hout _ h.2)) ?_
        refine Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 ?_)
        simp }
  let O := OE E
  let G := ↥K₁ ⧸ K.subgroupOf K₁
  let Λ := Lat (κ := κ) Δ K K₁ U' E
  let L : (H'' : Subgroup G) → (H'' → O) → Submodule O Λ := fun H'' χ =>
    { carrier := {x | e x = x ∧ ∀ h : H'', MonoidAlgebra.of O G h • x = χ h • x}
      zero_mem' := ⟨map_zero e, fun h => by rw [smul_zero, smul_zero]⟩
      add_mem' := fun {x y} hx hy => ⟨by rw [map_add, hx.1, hy.1],
        fun h => by rw [smul_add, smul_add, hx.2 h, hy.2 h]⟩
      smul_mem' := fun o x hx => ⟨by rw [LinearMap.map_smul_of_tower, hx.1],
        fun h => by rw [smul_comm, hx.2 h, smul_comm]⟩ }
  have count := hCA p E G H' θh.toHomUnits (dd (κ := κ) Δ K₁ U') e fd (IsPGroup.of_card hcard) hee
  have hidx : H'.index = H.relIndex K₁ := Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _) (by
    rw [QuotientGroup.ker_mk']; exact fun x hx => hKH hx)
  let LH := L H' fun h => θh h
  let L₁ := L ⊤ fun _ => 1
  have e1 : Submodule.span O {x : Λ | e x = x ∧ ∀ h : H', MonoidAlgebra.of O G h • x = (θh.toHomUnits h : O) • x} = LH := by
    simp only [MonoidHom.coe_toHomUnits]
    exact Submodule.span_eq LH
  have e2 : Submodule.span O {x : Λ | e x = x ∧ ∀ g : G, MonoidAlgebra.of O G g • x = x} = L₁ := by
    rw [← Submodule.span_eq L₁]
    congr 1
    ext x
    show _ ↔ e x = x ∧ ∀ h : (⊤ : Subgroup G), MonoidAlgebra.of O G h • x = (1 : O) • x
    simp [Subtype.forall]
  rw [e1, e2, hidx] at count
  haveI : Module.Finite O (MonoidAlgebra O G) := Module.Finite.of_surjective
    ({ toFun := fun f => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)
       map_add' := fun f g => by ext; simp
       map_smul' := fun o f => by ext; simp } : (G → O) →ₗ[O] MonoidAlgebra O G)
    fun x => ⟨⇑x.coeff, by ext; simp⟩
  haveI : Module.Finite O Λ := Module.Finite.pi
  have hx₁L : x₁ ∈ L₁ := ⟨hse _ (hx₁.symm ▸ Submodule.subset_span hf₁G), fun g => Psi_inj C (by
    rw [one_smul]
    exact (Psi_of C _ x₁).trans (by rw [hx₁]; exact hf₁a _ (SetLike.coe_mem _)))⟩
  have hpos : 0 < Module.finrank O L₁ :=
    rank_pos _ (Psi_inj C) fd L₁ hx₁L fun h0 => hf₁0 (by rw [← hx₁, h0, map_zero])
  let Tg : Set (Fn p Γ₁ Γ' κ) :=
    {f | IsIntegralForm₂ Δ H U' τ₁ τ' θ f ∧ ∀ b, ∃ c : Ql p, ‖c - c₀ b‖ < 1 ∧ IntegralOperator (J b) (cf b) f = c • f}
  show H.relIndex K₁ ≤ Module.finrank (Ql p) (Submodule.span (Ql p) Tg)
  have hTM : Submodule.span (Ql p) Tg ≤ M Δ K U' τ₁ τ' := Submodule.span_le.2 fun f hf =>
    ⟨hf.1.1, fun u hu v hv x => by rw [hf.1.2 u (hKH hu) v hv x, θK u hu]; rfl⟩
  haveI := M_fin C
  haveI : FiniteDimensional (Ql p) (Submodule.span (Ql p) Tg) := Submodule.finiteDimensional_of_le hTM
  haveI := Fintype.ofFinite H'
  let P : Module.End (Ql p) (Fn p Γ₁ Γ' κ) :=
    (Fintype.card H' : Ql p)⁻¹ • ∑ h : H', (θh h⁻¹ : Ql p) • act τ₁ (((h : G).out : K₁) : Γ₁)
  have hP : ∀ f, P f = (Fintype.card H' : Ql p)⁻¹ • ∑ h : H', (θh h⁻¹ : Ql p) • act τ₁ (((h : G).out : K₁) : Γ₁) f :=
    fun f => by simp [P]
  have hPT : ∀ f ∈ LinkedEigenforms Δ K U' τ₁ τ' J cf c₀, P f ∈ Tg := by
    intro f hf
    have hPM : P f ∈ M Δ K U' τ₁ τ' := by
      rw [hP]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (C.act_mem (SetLike.coe_mem _) hf.1))
    refine ⟨⟨hPM.1, fun u hu v hv x => ?_⟩, fun b => ?_⟩
    · have h1 : x * (u, v) = x * (u, 1) * (1, v) := by rw [mul_assoc]; simp
      rw [h1, C.right _ hPM hv, up_mv, mul_assoc, ← um _ hv _ (inv_mem hv), mul_inv_cancel, u1, mul_one]
      suffices h2 : act τ₁ u (P f) = (θ u : Ql p) • P f from congrFun h2 x
      let g : H' := ⟨QuotientGroup.mk (⟨u, hHK hu⟩ : K₁), ⟨⟨u, hHK hu⟩, hu, rfl⟩⟩
      have hg : θh g = θ u := hθ u _ hu (Subgroup.mem_subgroupOf.1
        (QuotientGroup.eq (a := (⟨u, hHK hu⟩ : K₁)).1 (QuotientGroup.out_eq' _).symm))
      rw [hP, map_smul, map_sum, smul_comm (θ u : Ql p), Finset.smul_sum (r := (θ u : Ql p))]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
      have hcx : θh g * θh (g * h)⁻¹ = θh h⁻¹ := by
        rw [mul_inv_rev, map_mul, mul_left_comm, ← map_mul θh g, mul_inv_cancel, map_one, mul_one]
      rw [map_smul, C.act_mul (hHK hu) (SetLike.coe_mem _), smul_smul, Equiv.coe_mulLeft, ← hg,
        ← MulMemClass.coe_mul, hcx]
      congr 1
      exact C.act_mk (a := ⟨u, hHK hu⟩ * (h : G).out) (b := ((g * h : H') : G).out) (by simp [g]) hf.1
    · obtain ⟨c, hc1, hc2⟩ := hf.2 b
      refine ⟨c, hc1, ?_⟩
      show T (J b) (cf b) (P f) = c • P f
      simp only [hP, map_smul, map_sum, T_act C (fun a ha j => hc a ha b j) (SetLike.coe_mem _), hc2, Finset.smul_sum,
        smul_comm c]
  have hPx : ∀ x ∈ LH, Psi Δ K K₁ U' τ₁ τ' x ∈ Submodule.span (Ql p) Tg := by
    rintro x ⟨hx1, hx2⟩
    have hfix : P (Psi Δ K K₁ U' τ₁ τ' x) = Psi Δ K K₁ U' τ₁ τ' x := by
      have : ∀ h : H', (θh h⁻¹ : Ql p) • act τ₁ (((h : G).out : K₁) : Γ₁) (Psi Δ K K₁ U' τ₁ τ' x) =
          Psi Δ K K₁ U' τ₁ τ' x := fun h => by
        rw [← Psi_of C (h : G) x, hx2 h, map_smul, Subring.smul_def, smul_smul, ← MulMemClass.coe_mul, ← map_mul,
          inv_mul_cancel, map_one, OneMemClass.coe_one, one_smul]
      rw [hP, Finset.sum_congr rfl fun h _ => this h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (Ql p),
        inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    rw [← hfix]
    have : Submodule.span (Ql p) (LinkedEigenforms Δ K U' τ₁ τ' J cf c₀) ≤ (Submodule.span (Ql p) Tg).comap P :=
      Submodule.span_le.2 fun f hf => Submodule.subset_span (hPT f hf)
    exact this (hes x hx1)
  calc H.relIndex K₁ ≤ H.relIndex K₁ * Module.finrank O L₁ := Nat.le_mul_of_pos_right _ hpos
    _ = Module.finrank O LH := count.symm
    _ ≤ _ := rank_le _ (Psi_inj C) fd (fun x => Psi_int C x) _ LH hPx

end ArtinGalois.AutomorphyLiftingGlobalData
