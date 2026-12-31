import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.JetTransfer
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.ScalarChange
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.DimensionOverField
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}

theorem lead_coords {a : F.G →* Rˣ} {e : ℤ}
    {T' : F.Lev} {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') :
    ∃ (s : ℕ) (Λ : 𝒯₂.G →ₜ* Multiplicative (Fin s → ℤ_[p])),
      (∀ g, (∀ r, q r g = q r₀ g) → Λ g = 1) ∧
      (∀ W : Chars 𝒯₂.G C, (∀ g, (∀ r, q r g = q r₀ g) → W g = 1) → ∃ V : Chars (Multiplicative (Fin s → ℤ_[p])) C, W = V.comp Λ) ∧
      ∀ η : Multiplicative ℤ_[p] →ₜ* 𝒯.G, (∀ z, 𝒯.an.d (η z) = 1) → ∀ c : Fin s → ℤ_[p],
        ∃ r, ∀ g, q r g = q r₀ g * η (.ofAdd (∑ i, c i * (Λ g).toAdd i)) := by
  let N : Subgroup 𝒯₂.G := ⨅ r, ((q r).toMonoidHom / (q r₀).toMonoidHom).ker
  have memN : ∀ g, g ∈ N ↔ ∀ r, q r g = q r₀ g := fun g => by
    simp [N, Subgroup.mem_iInf, MonoidHom.mem_ker, div_eq_one]
  have closedN : IsClosed (N : Set 𝒯₂.G) := by
    have he : (N : Set 𝒯₂.G) = ⋂ r, {g | q r g = q r₀ g} := by
      ext g; simp [memN]
    rw [he]; exact isClosed_iInter fun r => isClosed_eq (map_continuous _) (map_continuous _)
  have hT2 : T2Space (𝒯₂.G ⧸ N) := inferInstance
  let π : 𝒯₂.G →ₜ* 𝒯₂.G ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have : IsFiniteZpModule p (𝒯₂.G ⧸ N) := IsFiniteZpModule.of_surjective π (QuotientGroup.mk'_surjective N)
  have : IsMulTorsionFree (𝒯₂.G ⧸ N) := by
    refine ⟨fun n hn a b h => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N b
    have h' : (a / b) ^ n ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_div, div_pow, div_eq_one]
      exact h
    refine div_eq_one.1 ?_
    rw [← map_div]
    refine (QuotientGroup.eq_one_iff _).2 ((memN _).2 fun r => ?_)
    have h2 := (memN _).1 h' r
    rw [map_pow, map_pow] at h2
    exact IsMulTorsionFree.pow_left_injective hn h2
  obtain ⟨s, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (𝒯₂.G ⧸ N)
  let Λ : 𝒯₂.G →ₜ* Multiplicative (Fin s → ℤ_[p]) := ⟨e.toMulEquiv.toMonoidHom.comp π.toMonoidHom, (map_continuous e).comp (map_continuous π)⟩
  have hΛ : ∀ g, (∀ r, q r g = q r₀ g) → Λ g = 1 := fun g hg => by
    show e (QuotientGroup.mk' N g) = 1
    rw [show QuotientGroup.mk' N g = 1 from (QuotientGroup.eq_one_iff _).2 ((memN _).2 hg), map_one]
  refine ⟨s, Λ, hΛ, fun W hW => ?_, fun η hη c => ?_⟩
  · let ConjugateWhittakerFunction : 𝒯₂.G ⧸ N →* Cˣ := QuotientGroup.lift N W.toMonoidHom fun g hg => hW g ((memN g).1 hg)
    have hc : Continuous ConjugateWhittakerFunction := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 (map_continuous W)
    refine ⟨⟨ConjugateWhittakerFunction.comp e.symm.toMulEquiv.toMonoidHom, hc.comp (map_continuous e.symm)⟩, ?_⟩
    refine DFunLike.ext _ _ fun g => ?_
    show W g = ConjugateWhittakerFunction (e.symm (e (QuotientGroup.mk' N g)))
    rw [ContinuousMulEquiv.symm_apply_apply]
    rfl
  · let pr : Multiplicative (Fin s → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
      ⟨MonoidHom.mk' (fun v => .ofAdd (∑ i, c i * v.toAdd i)) fun v w => by
        simp [mul_add, Finset.sum_add_distrib, ofAdd_add], by
        show Continuous fun v : Multiplicative (Fin s → ℤ_[p]) => Multiplicative.ofAdd (∑ i, c i * v.toAdd i)
        fun_prop⟩
    let g₀ : T'.LevelClassGroup →ₜ* 𝒯.G := (η.comp (pr.comp Λ)).comp π₂
    have fix : ∀ x, (∀ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T', r.1.φ x = r₀.1.φ x) → g₀ x = 1 := fun x hx => by
      show η (pr (Λ (π₂ x))) = 1
      rw [hΛ _ fun r => ?_, map_one, map_one]
      have e1 := DFunLike.congr_fun (P.fac r) x
      have e2 := DFunLike.congr_fun (P.fac r₀) x
      simpa [hx r] using e1.trans ((hx r).trans e2.symm)
    refine ⟨⟨⟨r₀.1.φ * g₀, fun g => ?_, ⟨fun w hw g hg => ?_, fun w hw => absurd hw (Set.notMem_empty w)⟩⟩, fun g => ?_⟩, fun g => ?_⟩
    · show r₀.1.φ _ * g₀ _ = _
      rw [fix _ fun r => (r.1.here g).trans (r₀.1.here g).symm, mul_one, r₀.1.here g]
    · show r₀.1.φ _ * g₀ _ = 1
      rw [fix _ fun r => (r.1.away.triv w hw g hg).trans (r₀.1.away.triv w hw g hg).symm, mul_one, r₀.1.away.triv w hw g hg]
    · show 𝒯.d (r₀.1.φ (T'.toCl g) * g₀ (T'.toCl g)) = _
      rw [map_mul, r₀.2 g]
      show _ * 𝒯.an.d (η _) = _
      rw [hη, mul_one]
    · obtain ⟨x, rfl⟩ := P.surj g
      refine (DFunLike.congr_fun (P.fac _) x).trans ?_
      show r₀.1.φ x * g₀ x = _
      rw [show q r₀ (π₂ x) = r₀.1.φ x from DFunLike.congr_fun (P.fac r₀) x]
      rfl

theorem lead_inf (np : ∃ σ τ, m σ ≠ m τ) {e : ℤ} (γ' : Path 𝒯 t C (m · - e)) :
    ∃ η : Multiplicative ℤ_[p] →ₜ* 𝒯.G, (∀ z, 𝒯.an.d (η z) = 1) ∧ ∀ n : ℕ, 0 < n → γ'.χ (η (.ofAdd 1)) ^ n ≠ 1 := by
  let _ : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  suffices h : ∃ z : u.Kˣ, ‖(z : u.K)‖ = 1 ∧ Algebra.norm ℚ_[p] (z : u.K) = 1 ∧ ∀ n : ℕ, 0 < n → γ'.χ (𝒯.S.π z) ^ n ≠ 1 by
    obtain ⟨z, hz, hN, hinf⟩ := h
    obtain ⟨s, hs⟩ := Blk.recip_surjective z
    obtain ⟨η, hη⟩ := IsFiniteZpModule.exists_zpow (p := p) (𝒯.S.π z)
    refine ⟨η, fun w => ?_, fun n hn => by rw [hη]; exact hinf n hn⟩
    have hd : 𝒯.d (𝒯.S.π z) = 1 := by
      rw [← hs, 𝒯.π_recip, 𝒯.d_π]
      have hdeg : Blk.deg s.1 = 0 := by
        have h := Blk.norm_recip s
        rw [hs, hz, one_pow] at h
        have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
        exact neg_eq_zero.1 ((zpow_eq_one_iff_right₀ (by positivity) hp.ne').1 h.symm)
      have h := Blk.algNorm_recip s
      rw [hs, hN, hdeg, zpow_zero, mul_one] at h
      have h1 : fixingCyclotomicCharacter (weilToGalois s) = 1 := Units.ext (PadicInt.ext (h.symm.trans rfl))
      rw [h1, map_one]
    let l : ℤ_[p] → ℚ_[p] := fun w => (𝒯.E.ℓ (η (.ofAdd w))).toAdd
    have hl : Continuous l := by
      show Continuous fun w : ℤ_[p] => (𝒯.E.ℓ (η (.ofAdd w))).toAdd
      fun_prop
    have h0 : l = fun _ => 0 := hl.ext_on PadicInt.denseRange_natCast continuous_const (by
      rintro _ ⟨k, rfl⟩
      have e : η (.ofAdd (k : ℤ_[p])) = η (.ofAdd 1) ^ k := by rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
      simp only [l, e, hη, map_pow, toAdd_pow, ← 𝒯.ℓ_eq, hd, toAdd_one, PadicInt.coe_zero, smul_zero])
    apply Multiplicative.toAdd.injective
    apply Subtype.coe_injective
    show ((𝒯.d (η w)).toAdd : ℚ_[p]) = 0
    rw [𝒯.ℓ_eq]
    exact congrFun h0 w.toAdd
  by_contra hcon
  push Not at hcon
  let δ : u.Kˣ →ₜ* C.Cˣ := γ'.χ.comp 𝒯.S.π
  let n := Module.finrank ℚ_[p] u.K
  have hcN : Continuous (Algebra.norm ℚ_[p] (S := u.K)) :=
    Continuous.congr ((Algebra.leftMulMatrix (Module.finBasis ℚ_[p] u.K)).toLinearMap.continuous_of_finiteDimensional.matrix_det) fun x => (Algebra.norm_eq_matrix_det (Module.finBasis ℚ_[p] u.K) x).symm
  let Nm : u.Kˣ →ₜ* u.Kˣ := ⟨Units.map ((algebraMap ℚ_[p] u.K).toMonoidHom.comp (Algebra.norm ℚ_[p])),
    Continuous.units_map _ ((algebraMap_isometry ℚ_[p] u.K).continuous.comp hcN)⟩
  have hNv : ∀ v : u.Kˣ, ‖(v : u.K)‖ = 1 → ‖(Nm v : u.K)‖ = 1 := fun v hv => by
    show ‖algebraMap ℚ_[p] u.K (Algebra.norm ℚ_[p] (v : u.K))‖ = 1
    rw [norm_algebraMap', ClassFieldTheory₃.norm_norm, hv, one_pow]
  have htN : OfType (δ.comp Nm) fun _ => ∑ τ, (m τ - e) := fun v hv => by
    show ((δ (Nm v) : C.Cˣ) : C.C) = _
    rw [γ'.centre _ (hNv v hv)]
    congr 1
    have e1 : ∀ σ : Emb p u.K, σ (Nm v : u.K) = algebraMap ℚ_[p] (PadicAlgCl p) (Algebra.norm ℚ_[p] (v : u.K)) := fun σ => σ.commutes _
    simp only [Blk.mono, e1, Finset.prod_zpow, ← Blk.BlockBundleRank.prod_emb, Pi.one_apply, pow_one]
    have hne : algebraMap ℚ_[p] (PadicAlgCl p) (Algebra.norm ℚ_[p] (v : u.K)) ≠ 0 := by simp [Algebra.norm_ne_zero_iff]
    rw [← Blk.BlockBundleRank.prod_emb] at hne
    simp only [Pi.one_apply, pow_one] at hne
    generalize (∏ σ : Emb p u.K, σ (v : u.K)) = q₀ at hne ⊢
    induction (Finset.univ : Finset (Emb p u.K)) using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hne, ih]
  have hpw : ∀ v, (δ ^ n) v = δ v ^ n := fun v =>
    map_pow ({ toFun := fun χ => χ v, map_one' := rfl, map_mul' := fun _ _ => rfl } : (u.Kˣ →ₜ* C.Cˣ) →* C.Cˣ) δ n
  have htn : OfType (δ ^ n) fun τ => (n : ℤ) * (m τ - e) := fun v hv => by
    rw [hpw, Units.val_pow_eq_pow_val]
    show ((δ v : C.Cˣ) : C.C) ^ n = _
    rw [γ'.centre v hv, ← map_pow]
    congr 1
    simp only [Blk.mono]
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun τ _ => by rw [mul_comm (n : ℤ), zpow_mul, zpow_natCast]
  have hev : ∀ᶠ v : u.Kˣ in 𝓝 1, (δ ^ n) v = (δ.comp Nm) v := by
    have hc : Continuous fun v : u.Kˣ => (((δ ^ n) v * ((δ.comp Nm) v)⁻¹ : C.Cˣ) : C.C) :=
      Units.continuous_val.comp ((map_continuous (δ ^ n)).mul (map_continuous (δ.comp Nm)).inv)
    filter_upwards [LocalCharacterWeights.eventually_norm p u.K, (hc.tendsto' 1 1 (by simp)).eventually (Metric.ball_mem_nhds _ (Pow.inv_p_pos p))] with v hv hb
    have hz : ‖((v ^ n / Nm v : u.Kˣ) : u.K)‖ = 1 := by simp [hv, hNv v hv]
    have hN : Algebra.norm ℚ_[p] ((v ^ n / Nm v : u.Kˣ) : u.K) = 1 := by
      have e2 : Algebra.norm ℚ_[p] (Nm v : u.K) = Algebra.norm ℚ_[p] (v : u.K) ^ n := Algebra.norm_algebraMap _
      show ((Units.map (Algebra.norm ℚ_[p]) (v ^ n / Nm v) : ℚ_[p]ˣ) : ℚ_[p]) = 1
      rw [map_div, map_pow, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.coe_map, Units.coe_map, e2, div_self]
      exact pow_ne_zero _ (Algebra.norm_ne_zero_iff.2 v.ne_zero)
    obtain ⟨k, hk, hk1⟩ := hcon _ hz hN
    have e3 : (δ ^ n) v * ((δ.comp Nm) v)⁻¹ = γ'.χ (𝒯.S.π (v ^ n / Nm v)) := by
      rw [hpw]
      show δ v ^ n * (δ (Nm v))⁻¹ = δ (v ^ n / Nm v)
      rw [map_div, map_pow, div_eq_mul_inv]
    refine eq_of_mul_inv_eq_one (Units.ext ?_)
    refine Pow.eq_one_of_pow (p := p) hk.ne' (by simpa [dist_eq_norm] using hb) ?_
    rw [e3, ← Units.val_pow_eq_pow_val, hk1, Units.val_one]
  have hwt : ∀ σ, (n : ℤ) * (m σ - e) = ∑ τ, (m τ - e) := fun σ => by
    have h1 := LocalAtP.CriticalPoints₂.wt_of_type htn σ
    have h2 := LocalAtP.CriticalPoints₂.wt_of_type htN σ
    have : CharZero C.C := Algebra.charZero_of_charZero ℚ_[p] C.C
    have h3 := h1.symm.trans ((ArtinSoluble.L.wt_congr hev σ).trans h2)
    exact_mod_cast h3
  obtain ⟨σ, τ, hne⟩ := np
  have := mul_left_cancel₀ (Nat.cast_ne_zero.2 Module.finrank_pos.ne') ((hwt σ).trans (hwt τ).symm)
  omega

end ArtinAllFieldsProofs.RetractionTameTwist
