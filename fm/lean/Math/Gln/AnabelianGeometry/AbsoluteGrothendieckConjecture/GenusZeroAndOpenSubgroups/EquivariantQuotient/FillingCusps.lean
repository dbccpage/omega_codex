import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.FillingHypotheses

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}

def quo_N (x : Fin n → F) (S : Set (Fin n)) : Subgroup F :=
  ⨅ W : {W : Subgroup F // IsOpen (W : Set F) ∧ W.Normal ∧ ∀ b ∈ S, x b ∈ W}, W.1

omit [IsTopologicalGroup F] in
theorem quo_N_mem (x : Fin n → F) (S : Set (Fin n)) (z : F) :
    z ∈ quo_N x S ↔ ∀ W : Subgroup F, IsOpen (W : Set F) → W.Normal → (∀ b ∈ S, x b ∈ W) →
      z ∈ W := by
  rw [quo_N, Subgroup.mem_iInf]
  exact ⟨fun h W h1 h2 h3 => h ⟨W, h1, h2, h3⟩, fun h W => h W.1 W.2.1 W.2.2.1 W.2.2.2⟩

omit [IsTopologicalGroup F] in
instance quo_N_normal (x : Fin n → F) (S : Set (Fin n)) : (quo_N x S).Normal :=
  Subgroup.normal_iInf_normal fun W => W.2.2.1

theorem quo_N_closed (x : Fin n → F) (S : Set (Fin n)) : IsClosed (quo_N x S : Set F) := by
  rw [quo_N, Subgroup.coe_iInf]
  exact isClosed_iInter fun W => Subgroup.isClosed_of_isOpen _ W.2.1

instance quo_t2 (x : Fin n → F) (S : Set (Fin n)) : T2Space (F ⧸ quo_N x S) := by
  have := quo_N_closed x S
  infer_instance

instance instTotallyDisconnectedCuspQuotient (x : Fin n → F) (S : Set (Fin n)) : TotallyDisconnectedSpace (F ⧸ quo_N x S) := by
  have : TotallySeparatedSpace (F ⧸ quo_N x S) := by
    rw [totallySeparatedSpace_iff_exists_isClopen]
    intro y y' hyy'
    induction y using QuotientGroup.induction_on with | _ a => ?_
    induction y' using QuotientGroup.induction_on with | _ b => ?_
    have hab : a⁻¹ * b ∉ quo_N x S := fun h => hyy' (QuotientGroup.eq.2 h)
    rw [quo_N_mem] at hab
    simp only [not_forall] at hab
    obtain ⟨W, hWo, hWn, hWx, hW⟩ := hab
    have hNW : ∀ z ∈ quo_N x S, z ∈ W := fun z hz => (quo_N_mem x S z).1 hz W hWo hWn hWx
    let U : Set (F ⧸ quo_N x S) := {q | ∃ f : F, (f : F ⧸ quo_N x S) = q ∧ a⁻¹ * f ∈ W}
    have hpre : ((↑) : F → F ⧸ quo_N x S) ⁻¹' U = (fun f => a⁻¹ * f) ⁻¹' (W : Set F) := by
      ext f
      constructor
      · rintro ⟨f', hf', hW'⟩
        have h1 := hNW _ (QuotientGroup.eq.1 hf')
        have h2 := W.mul_mem hW' h1
        rw [mul_assoc, mul_inv_cancel_left] at h2
        exact h2
      · intro hf
        exact ⟨f, rfl, hf⟩
    refine ⟨U, ?_, ⟨a, rfl, by rw [inv_mul_cancel]; exact W.one_mem⟩, ?_⟩
    · rw [← (QuotientGroup.isQuotientMap_mk (quo_N x S)).isClopen_preimage]
      have hcl : IsClopen (W : Set F) := ⟨Subgroup.isClosed_of_isOpen _ hWo, hWo⟩
      rw [hpre]
      exact hcl.preimage (continuous_const_mul a⁻¹)
    · intro hb
      have : b ∈ ((↑) : F → F ⧸ quo_N x S) ⁻¹' U := hb
      rw [hpre] at this
      exact hW this
  infer_instance

theorem quo_e_mem (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (W : Subgroup F)
    (hW : IsClosed (W : Set F)) (h1 : e (Multiplicative.ofAdd 1) ∈ W) (z : ℤ_[p]) :
    e (Multiplicative.ofAdd z) ∈ W := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun z => e (Multiplicative.ofAdd z) ∈ W) z
    (hW.preimage (he.comp continuous_ofAdd)) fun k => ?_
  have : Multiplicative.ofAdd (k : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ k := by
    rw [← ofAdd_nsmul, nsmul_one]
  rw [this, map_pow]
  exact W.pow_mem h1 k

variable {H0 : Subgroup (padicInertiaSubgroup p)}

omit [IsTopologicalGroup F] in
theorem quo_cont (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (σ : H0) : Continuous (ρ σ) :=
  hA.comp (continuous_const.prodMk continuous_id : Continuous fun z : F => ((σ, z) : H0 × F))

theorem quo_N_stable (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (x : Fin n → F)
    (hM : Marked p ρ x) (S : Set (Fin n)) (σ : H0) (z : F) (hz : z ∈ quo_N x S) :
    ρ σ z ∈ quo_N x S := by
  rw [quo_N_mem]
  intro W hWo hWn hWx
  refine (quo_N_mem x S z).1 hz (W.comap (ρ σ).toMonoidHom) (hWo.preimage (quo_cont ρ hA σ))
    (hWn.comap _) fun b hb => ?_
  obtain ⟨e, hec, he1, heσ⟩ := hM b
  obtain ⟨t, ht⟩ := heσ σ
  show ρ σ (x b) ∈ W
  rw [ht]
  exact hWn.conj_mem _ (quo_e_mem e hec W (Subgroup.isClosed_of_isOpen _ hWo)
    (by rw [he1]; exact hWx b hb) _) t

theorem quo_N_map (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (x : Fin n → F)
    (hM : Marked p ρ x) (S : Set (Fin n)) (σ : H0) :
    (quo_N x S).map ((ρ σ : F ≃* F) : F →* F) = quo_N x S := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact quo_N_stable ρ hA x hM S σ z hz
  · intro z hz
    refine ⟨ρ σ⁻¹ z, quo_N_stable ρ hA x hM S σ⁻¹ z hz, ?_⟩
    show ρ σ (ρ σ⁻¹ z) = z
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

def quo_rho (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (x : Fin n → F)
    (hM : Marked p ρ x) (S : Set (Fin n)) : H0 →* MulAut (F ⧸ quo_N x S) where
  toFun σ := QuotientGroup.congr (quo_N x S) (quo_N x S) (ρ σ) (quo_N_map ρ hA x hM S σ)
  map_one' := by
    ext q
    induction q using QuotientGroup.induction_on with | _ z => ?_
    rw [QuotientGroup.congr_mk, map_one]
    rfl
  map_mul' σ τ := by
    ext q
    induction q using QuotientGroup.induction_on with | _ z => ?_
    rw [MulAut.mul_apply, QuotientGroup.congr_mk, QuotientGroup.congr_mk, QuotientGroup.congr_mk,
      map_mul]
    rfl

theorem quo_rho_mk (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (x : Fin n → F)
    (hM : Marked p ρ x) (S : Set (Fin n)) (σ : H0) (z : F) :
    quo_rho ρ hA x hM S σ (z : F ⧸ quo_N x S) = ((ρ σ z : F) : F ⧸ quo_N x S) :=
  QuotientGroup.congr_mk _ _ _ (quo_N_map ρ hA x hM S σ) _

theorem quo_rho_act (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (x : Fin n → F)
    (hM : Marked p ρ x) (S : Set (Fin n)) :
    isJointlyContinuousAction p H0 (F ⧸ quo_N x S) (quo_rho ρ hA x hM S) := by
  have hq : IsOpenQuotientMap (Prod.map id ((↑) : F → F ⧸ quo_N x S) :
      H0 × F → H0 × (F ⧸ quo_N x S)) :=
    IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
  rw [isJointlyContinuousAction, hq.isQuotientMap.continuous_iff]
  have : (fun q : H0 × (F ⧸ quo_N x S) => quo_rho ρ hA x hM S q.1 q.2) ∘
      (Prod.map id ((↑) : F → F ⧸ quo_N x S)) =
      fun q : H0 × F => ((ρ q.1 q.2 : F) : F ⧸ quo_N x S) := by
    funext q
    exact quo_rho_mk ρ hA x hM S q.1 q.2
  rw [this]
  exact QuotientGroup.continuous_mk.comp hA

end

theorem quo_main : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspFilling p := by
  intro hG1Q H0 F _ _ _ _ _ _ ρ g n α β x hyp m J hJ hm hgm
  have hA := hyp.1.2.2.2.2.1
  have hM := hyp.2.2
  let S : Set (Fin n) := (Set.range J)ᶜ
  let π : F →* F ⧸ quo_N x S := QuotientGroup.mk' (quo_N x S)
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have he : ∀ σ z, π (ρ σ z) = quo_rho ρ hA x hM S σ (π z) :=
    fun σ z => (quo_rho_mk ρ hA x hM S σ z).symm
  have hkill : ∀ b, b ∉ Set.range J → π (x b) = 1 := by
    intro b hb
    refine (QuotientGroup.eq_one_iff _).2 ((quo_N_mem x S _).2 fun W _ _ hW => hW b hb)
  refine ⟨F ⧸ quo_N x S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, quo_rho ρ hA x hM S, fun j => π (α j), fun j => π (β j), fun a => π (x (J a)),
    π, ?_, hπ, hs, he, fun j => ⟨rfl, rfl⟩, fun a => rfl, hkill⟩
  refine quo_transfer ρ _ π hπ hs he α β x J hJ hm hgm hyp
    (hG1Q H0 F ρ _ _ π hπ hs he hyp.1).1 (quo_rho_act ρ hA x hM S) hkill ?_
  intro P _ _ _ t0 h00 h0x z hz
  have hz' : z ∈ quo_N x S := (QuotientGroup.eq_one_iff z).1 hz
  exact (quo_N_mem x S z).1 hz' t0.ker (h00 {1}) inferInstance fun b hb => h0x b hb

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
