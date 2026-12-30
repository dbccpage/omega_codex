import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros.DerivAlg
open ArtinSoluble Iwasawa IsLocalRing MvPowerSeries

theorem coeff_single_mul {σ R : Type} [CommSemiring R] [DecidableEq σ] (i : σ) (f g : MvPowerSeries σ R) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g + coeff (Finsupp.single i 1) f * constantCoeff g := by
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

theorem derivation_eq {R S : Type} [CommRing R] [CommRing S] (j : R →+* S) (σ : S →+* R) (hσ : ∀ a, j (σ a) = a)
    (D₁ D₂ : R →+ S) (l₁ : ∀ x y, D₁ (x * y) = D₁ x * j y + j x * D₁ y) (l₂ : ∀ x y, D₂ (x * y) = D₂ x * j y + j x * D₂ y)
    (z₁ : ∀ a, D₁ (σ a) = 0) (z₂ : ∀ a, D₂ (σ a) = 0) (s : Set R) (hk : RingHom.ker j ≤ Ideal.span s)
    (hs : ∀ t ∈ s, j t = 0 ∧ D₁ t = D₂ t) (x : R) : D₁ x = D₂ x := by
  let L : Ideal R :=
    { carrier := {t | j t = 0 ∧ D₁ t = D₂ t}
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, map_add, ha.2, hb.2]⟩
      zero_mem' := ⟨map_zero j, by rw [map_zero, map_zero]⟩
      smul_mem' := fun c t ht => by
        refine ⟨by rw [smul_eq_mul, map_mul, ht.1, mul_zero], ?_⟩
        rw [smul_eq_mul, l₁, l₂, ht.1, ht.2, mul_zero, mul_zero] }
  have hL : Ideal.span s ≤ L := Ideal.span_le.2 fun t ht => hs t ht
  have ht : x - σ (j x) ∈ L := hL (hk (by rw [RingHom.mem_ker, map_sub, hσ, sub_self]))
  have e₁ : D₁ x = D₁ (x - σ (j x)) := by rw [map_sub, z₁, sub_zero]
  have e₂ : D₂ x = D₂ (x - σ (j x)) := by rw [map_sub, z₂, sub_zero]
  rw [e₁, e₂]; exact ht.2


theorem coeff_coords_of {p : ℕ} [Fact p.Prime] {O κ : Type} [CommRing O] [PComplete p O] [Fintype κ] [DecidableEq κ]
    (hp : (p : O) = 0) (z : Multiplicative (κ → ℤ_[p])) (k : κ) :
    coeff (Finsupp.single k 1) (coords (p := p) O (ContinuousMulEquiv.refl (Multiplicative (κ → ℤ_[p]))) (of O z)) =
      ((PadicInt.toZMod (z.toAdd k)).val : O) := by
  set Φ := coords (p := p) O (ContinuousMulEquiv.refl (Multiplicative (κ → ℤ_[p])))
  have hc : ∀ z, constantCoeff (Φ (of O z)) = 1 := fun z => by rw [constantCoeff_coords, aug_of]
  have hne : ∀ j : κ, (Finsupp.single j 1 : κ →₀ ℕ) ≠ 0 := fun j => Finsupp.single_ne_zero.2 one_ne_zero
  let ψ : (κ → ℤ_[p]) →+ O :=
    { toFun := fun v => coeff (Finsupp.single k 1) (Φ (of O (Multiplicative.ofAdd v)))
      map_zero' := by simp [coeff_one, hne]
      map_add' := fun v w => by
        simp only [ofAdd_add, map_mul, coeff_single_mul, hc, one_mul, mul_one]
        ring }
  have hψ : ∀ v, ψ v = coeff (Finsupp.single k 1) (Φ (of O (Multiplicative.ofAdd v))) := fun _ => rfl
  have h1 : ∀ j, ψ (Pi.single j 1) = if j = k then 1 else 0 := fun j => by
    have e : Φ (of O (Multiplicative.ofAdd (Pi.single j 1))) = 1 + X j :=
      coords_of_basis (p := p) (A := O) (ContinuousMulEquiv.refl (Multiplicative (κ → ℤ_[p]))) j
    rw [hψ, e, map_add, coeff_one, coeff_X, if_neg (hne k), zero_add]
    by_cases h : j = k
    · subst h; simp
    · rw [if_neg h, if_neg (fun e => h (Finsupp.single_left_injective one_ne_zero e).symm)]
  have hx : ∀ j (x : ℤ_[p]), ψ (Pi.single j x) = ((PadicInt.toZMod x).val : O) * ψ (Pi.single j 1) := fun j x => by
    let φ : ℤ_[p] →+ O := ψ.comp (AddMonoidHom.single (fun _ : κ => ℤ_[p]) j)
    have hφ : ∀ y, φ y = ψ (Pi.single j y) := fun _ => rfl
    set n := (PadicInt.toZMod x).val with hn
    obtain ⟨y, hy⟩ : ∃ y : ℤ_[p], x = (n : ℤ_[p]) + p * y := by
      have := PadicInt.toZMod_spec x
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
      obtain ⟨y, hy⟩ := this
      refine ⟨y, ?_⟩
      rw [mul_comm, hy, ZMod.cast_eq_val, ← hn]; ring
    rw [← hφ, ← hφ, hy, map_add]
    have e1 : φ (n : ℤ_[p]) = n * φ 1 := by
      rw [show (n : ℤ_[p]) = n • (1 : ℤ_[p]) by rw [nsmul_one], map_nsmul, nsmul_eq_mul]
    have e2 : φ ((p : ℤ_[p]) * y) = 0 := by
      rw [show (p : ℤ_[p]) * y = p • y by rw [nsmul_eq_mul], map_nsmul, nsmul_eq_mul, hp, zero_mul]
    rw [e1, e2, add_zero]
  have hv : ∀ v, ψ v = ((PadicInt.toZMod (v k)).val : O) := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, Finset.sum_eq_single k (fun j _ hj => by rw [hx, h1, if_neg hj, mul_zero]) (by simp), hx, h1,
      if_pos rfl, mul_one]
  have := hv z.toAdd
  rwa [hψ, ofAdd_toAdd] at this

theorem addHom_pi_padicInt_eq_sum_toZMod {p : ℕ} [Fact p.Prime] {κ M : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup M]
    (hp : ∀ m : M, p • m = 0) (ψ : (κ → ℤ_[p]) →+ M) (v : κ → ℤ_[p]) :
    ψ v = ∑ j, (PadicInt.toZMod (v j)).val • ψ (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let φ : ℤ_[p] →+ M := ψ.comp (AddMonoidHom.single (fun _ : κ => ℤ_[p]) j)
  have hφ : ∀ y, φ y = ψ (Pi.single j y) := fun _ => rfl
  set n := (PadicInt.toZMod (v j)).val with hn
  obtain ⟨y, hy⟩ : ∃ y : ℤ_[p], v j = (n : ℤ_[p]) + p * y := by
    have := PadicInt.toZMod_spec (v j)
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
    obtain ⟨y, hy⟩ := this
    refine ⟨y, ?_⟩
    rw [mul_comm, hy, ZMod.cast_eq_val, ← hn]; ring
  rw [← hφ, ← hφ, hy, map_add]
  have e1 : φ (n : ℤ_[p]) = n • φ 1 := by
    rw [show (n : ℤ_[p]) = n • (1 : ℤ_[p]) by rw [nsmul_one], map_nsmul]
  have e2 : φ ((p : ℤ_[p]) * y) = 0 := by
    rw [show (p : ℤ_[p]) * y = p • y by rw [nsmul_eq_mul], map_nsmul, hp]
  rw [e1, e2, add_zero]

theorem exists_lift_char {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {r : ℕ}
    (c : G ≃ₜ* Multiplicative (Fin r → ℤ_[p])) (η : G →* Multiplicative (ZMod p)) :
    ∃ π : G →ₜ* Multiplicative ℤ_[p], ∀ x, PadicInt.toZMod (π x).toAdd = (η x).toAdd := by
  let ζ : (Fin r → ℤ_[p]) →+ ZMod p :=
    { toFun := fun v => (η (c.symm (Multiplicative.ofAdd v))).toAdd
      map_zero' := by simp
      map_add' := fun a b => by simp [ofAdd_add] }
  let lam : Fin r → ℤ_[p] := fun i => ((ζ (Pi.single i 1)).val : ℤ_[p])
  let lin : (Fin r → ℤ_[p]) →+ ℤ_[p] :=
    { toFun := fun v => ∑ i, v i * lam i
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib] }
  let π₀ : G →* Multiplicative ℤ_[p] := (AddMonoidHom.toMultiplicative lin).comp (c : G →* Multiplicative (Fin r → ℤ_[p]))
  refine ⟨⟨π₀, IsFiniteZpModule.continuous (p := p) π₀⟩, fun x => ?_⟩
  have hζ : ∀ m : ZMod p, p • m = 0 := fun m => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have e1 : (η x).toAdd = ζ (c x).toAdd := by simp [ζ]
  rw [e1, addHom_pi_padicInt_eq_sum_toZMod hζ ζ]
  change PadicInt.toZMod (lin (c x).toAdd) = _
  simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_mul, lam, map_natCast, ZMod.natCast_zmod_val,
    nsmul_eq_mul]

section chart
variable {p : ℕ} [Fact p.Prime] {O G : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [PComplete p O] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

omit [Fact p.Prime] [IsAdicComplete (maximalIdeal O) O] [PComplete p O] in
theorem p_mem (hp : (p : O) = 0) : (p : O) ∈ maximalIdeal O := by rw [hp]; exact zero_mem _

def tw (hp : (p : O) = 0) (c : G →* Oˣ) (hc : ∀ g, (c g : O) - 1 ∈ maximalIdeal O) : Iwasawa O G ≃ₐ[O] Iwasawa O G :=
  twist (maximalIdeal O) (p_mem hp) c (AdicCont.of_sub_one_mem (p := p) (p_mem hp) hc)

theorem tw_of (hp : (p : O) = 0) (c : G →* Oˣ) (hc : ∀ g, (c g : O) - 1 ∈ maximalIdeal O) (g : G) :
    tw hp c hc (of O g) = algebraMap O _ (c g : O) * of O g :=
  twist_of (maximalIdeal O) (p_mem hp) c _ g

def ev (hp : (p : O) = 0) (c : G →* Oˣ) (hc : ∀ g, (c g : O) - 1 ∈ maximalIdeal O) : Iwasawa O G →+* O :=
  (aug O G).toRingHom.comp (tw hp c hc).toRingEquiv.toRingHom

theorem ev_apply (hp : (p : O) = 0) (c : G →* Oˣ) (hc : ∀ g, (c g : O) - 1 ∈ maximalIdeal O) (x : Iwasawa O G) :
    ev hp c hc x = aug O G (tw hp c hc x) := rfl

theorem ev_of (hp : (p : O) = 0) (c : G →* Oˣ) (hc : ∀ g, (c g : O) - 1 ∈ maximalIdeal O) (g : G) :
    ev hp c hc (of O g) = c g := by
  rw [ev_apply, tw_of, map_mul, AlgHom.commutes, aug_of, mul_one]; rfl

theorem ev_algebraMap (hp : (p : O) = 0) (c : G →* Oˣ) (hc : ∀ g, (c g : O) - 1 ∈ maximalIdeal O) (a : O) :
    ev hp c hc (algebraMap O _ a) = a := by
  rw [ev_apply, AlgEquiv.commutes, AlgHom.commutes]; rfl

def chart (hp : (p : O) = 0) (c : G →* Oˣ) (hc : ∀ g, (c g : O) - 1 ∈ maximalIdeal O)
    (γ : G →ₜ* Multiplicative (Fin 1 ⊕ Fin 1 → ℤ_[p])) : Iwasawa O G →+* MvPowerSeries (Fin 1 ⊕ Fin 1) O :=
  (rescale (Sum.elim 1 (-1))).comp
    ((coords (p := p) O (ContinuousMulEquiv.refl (Multiplicative (Fin 1 ⊕ Fin 1 → ℤ_[p])))).toRingEquiv.toRingHom.comp
      ((push O γ).toRingHom.comp (tw hp c hc).toRingEquiv.toRingHom))

variable (hp : (p : O) = 0) (c : G →* Oˣ) (hc : ∀ g, (c g : O) - 1 ∈ maximalIdeal O)
  (γ : G →ₜ* Multiplicative (Fin 1 ⊕ Fin 1 → ℤ_[p]))

theorem chart_apply (x : Iwasawa O G) : chart hp c hc γ x =
    rescale (Sum.elim 1 (-1)) (coords (p := p) O (ContinuousMulEquiv.refl _) (push O γ (tw hp c hc x))) := rfl

theorem constantCoeff_chart (x : Iwasawa O G) : constantCoeff (chart hp c hc γ x) = ev hp c hc x := by
  rw [chart_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_coords, aug_push, ev_apply]

theorem chart_algebraMap (a : O) : chart hp c hc γ (algebraMap O _ a) = C a := by
  rw [chart_apply, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes]
  ext n
  rw [coeff_rescale, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem chart_of (g : G) : chart hp c hc γ (of O g) =
    C (c g : O) * rescale (Sum.elim 1 (-1)) (coords (p := p) O (ContinuousMulEquiv.refl _) (of O (γ g))) := by
  rw [chart_apply, tw_of, map_mul, AlgHom.commutes, push_of, map_mul, AlgEquiv.commutes, map_mul,
    MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem rescale_X' {σ R : Type} [CommSemiring R] (a : σ → R) (k : σ) : rescale a (X k) = C (a k) * X k := by
  classical
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; rw [Finsupp.prod_single_index (by simp), pow_one]
  · simp

theorem chart_of_basis (g : G) (k : Fin 1 ⊕ Fin 1) (h : γ g = Multiplicative.ofAdd (Pi.single k 1)) :
    chart hp c hc γ (of O g) = C (c g : O) * (1 + C (Sum.elim 1 (-1) k) * X k) := by
  rw [chart_of, h]
  have e : coords (p := p) O (ContinuousMulEquiv.refl (Multiplicative (Fin 1 ⊕ Fin 1 → ℤ_[p])))
      (of O (Multiplicative.ofAdd (Pi.single k 1))) = 1 + X k :=
    coords_of_basis (p := p) (A := O) (ContinuousMulEquiv.refl (Multiplicative (Fin 1 ⊕ Fin 1 → ℤ_[p]))) k
  rw [e, map_add, map_one, rescale_X']

theorem coeff_chart_of (g : G) : coeff (Finsupp.single (Sum.inl 0) 1) (chart hp c hc γ (of O g)) =
    (c g : O) * ((PadicInt.toZMod ((γ g).toAdd (Sum.inl 0))).val : O) := by
  rw [chart_of, coeff_C_mul, coeff_rescale, Finsupp.prod_single_index (by simp), pow_one, Sum.elim_inl, Pi.one_apply,
    one_mul, coeff_coords_of hp]

theorem ker_ev : RingHom.ker (ev hp c hc) ≤ Ideal.span (Set.range fun g => of O g - algebraMap O _ (c g : O)) := by
  intro x hx
  have h1 : tw hp c hc x ∈ augIdeal O (Set.univ : Set G) := by
    rw [← ker_aug (p := p)]; exact hx
  have h2 : x ∈ Ideal.map (tw hp c hc).symm.toRingEquiv.toRingHom (augIdeal O (Set.univ : Set G)) := by
    have := Ideal.mem_map_of_mem (tw hp c hc).symm.toRingEquiv.toRingHom h1
    simpa using this
  refine (Ideal.map_le_iff_le_comap.2 ?_) h2
  rw [augIdeal, Ideal.span_le]
  rintro _ ⟨g, -, rfl⟩
  have e : (tw hp c hc).symm (of O g - 1) = algebraMap O _ ((c g)⁻¹ : Oˣ) * (of O g - algebraMap O _ (c g : O)) := by
    apply (tw hp c hc).injective
    rw [AlgEquiv.apply_symm_apply, map_mul, map_sub, AlgEquiv.commutes, AlgEquiv.commutes, tw_of, mul_sub, ← mul_assoc,
      ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [SetLike.mem_coe, Ideal.mem_comap]
  change (tw hp c hc).symm (of O g - 1) ∈ _
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, rfl⟩)

theorem derivation_eq_coeff (D : Iwasawa O G →ₗ[O] O) (hD : ∀ x y, D (x * y) = D x * ev hp c hc y + ev hp c hc x * D y)
    (hg : ∀ g, D (of O g) = (c g : O) * ((PadicInt.toZMod ((γ g).toAdd (Sum.inl 0))).val : O)) (x : Iwasawa O G) :
    D x = coeff (Finsupp.single (Sum.inl 0) 1) (chart hp c hc γ x) := by
  have hne : (Finsupp.single (Sum.inl 0 : Fin 1 ⊕ Fin 1) 1) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have D1 : D 1 = 0 := by
    have := hD 1 1
    rw [mul_one, (ev hp c hc).map_one, mul_one, one_mul] at this
    linear_combination -this
  refine derivation_eq (ev hp c hc) (algebraMap O _) (ev_algebraMap hp c hc) D.toAddMonoidHom
    ((coeff (Finsupp.single (Sum.inl 0) 1)).toAddMonoidHom.comp (chart hp c hc γ).toAddMonoidHom) hD
    (fun x y => by
      simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe, Function.comp_apply, map_mul, coeff_single_mul, constantCoeff_chart]
      ring)
    (fun a => by
      simp only [LinearMap.toAddMonoidHom_coe]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, D1, smul_zero])
    (fun a => by
      simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe, Function.comp_apply, chart_algebraMap, coeff_C, if_neg hne])
    _ (ker_ev hp c hc) ?_ x
  rintro _ ⟨g, rfl⟩
  refine ⟨by rw [map_sub, ev_of, ev_algebraMap, sub_self], ?_⟩
  simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, Function.comp_apply, map_sub, chart_algebraMap, coeff_C, if_neg hne, coeff_chart_of, hg]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, D1, smul_zero]

end chart

theorem finset_fin_one (J : Finset (Fin 1)) : J = ∅ ∨ J = Finset.univ := by
  revert J; decide

theorem coeff_of_hasExpansion {B : Type} [CommRing B] {r : MvPowerSeries (Fin 1 ⊕ Fin 1) B} {d : Finset (Fin 1) → B}
    (h : Expansion.HasExpansion constantCoeff r (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) d) :
    constantCoeff r = 0 ∧ coeff (Finsupp.single (Sum.inl 0) 1) r = d Finset.univ := by
  obtain ⟨s, c, hs, hsr, hc⟩ := h
  have hne : ∀ k : Fin 1 ⊕ Fin 1, (Finsupp.single k 1 : Fin 1 ⊕ Fin 1 →₀ ℕ) ≠ 0 :=
    fun k => Finsupp.single_ne_zero.2 one_ne_zero
  have m_univ : Expansion.mono (fun i : Fin 1 => (X (Sum.inl i) : MvPowerSeries (Fin 1 ⊕ Fin 1) B))
      (fun i => X (Sum.inr i)) Finset.univ = X (Sum.inl 0) := by
    rw [Expansion.mono, Finset.compl_univ, Finset.prod_empty, mul_one, Fin.prod_univ_one]
  have m_empty : Expansion.mono (fun i : Fin 1 => (X (Sum.inl i) : MvPowerSeries (Fin 1 ⊕ Fin 1) B))
      (fun i => X (Sum.inr i)) ∅ = X (Sum.inr 0) := by
    simp [Expansion.mono]
  have m_const : ∀ J, constantCoeff (Expansion.mono (fun i : Fin 1 => (X (Sum.inl i) : MvPowerSeries (Fin 1 ⊕ Fin 1) B))
      (fun i => X (Sum.inr i)) J) = 0 := fun J => by
    rcases finset_fin_one J with rfl | rfl
    · rw [m_empty, constantCoeff_X]
    · rw [m_univ, constantCoeff_X]
  have hform : ∀ n, coeff n (s * r) = ∑ J, coeff n (c J * Expansion.mono (fun i => X (Sum.inl i))
      (fun i => X (Sum.inr i)) J) := fun n => by
    rw [hsr, Expansion.form, map_sum]
  have h0 : constantCoeff s * constantCoeff r = 0 := by
    rw [← map_mul, ← coeff_zero_eq_constantCoeff_apply, hform]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, m_const, mul_zero]
  have hr0 : constantCoeff r = 0 := (hs.mul_right_eq_zero).1 h0
  refine ⟨hr0, ?_⟩
  have h1 := hform (Finsupp.single (Sum.inl 0) 1)
  rw [coeff_single_mul, hr0, mul_zero, add_zero,
    Finset.sum_eq_single Finset.univ (fun J _ hJ => ?_) (by simp)] at h1
  · rw [coeff_single_mul, m_const, mul_zero, add_zero, m_univ, coeff_X, if_pos rfl, mul_one, hc] at h1
    exact hs.mul_left_cancel h1
  · rcases finset_fin_one J with rfl | rfl
    · rw [coeff_single_mul, m_const, mul_zero, add_zero, m_empty, coeff_X,
        if_neg (fun e => by simpa using Finsupp.single_left_injective one_ne_zero e), mul_zero]
    · exact absurd rfl hJ

section sel
open Polynomial

theorem charpolyRev_smul' {B n : Type} [CommRing B] [Fintype n] [DecidableEq n] (M : Matrix n n B) (a : B) :
    (a • M).charpolyRev = M.charpolyRev.comp (Polynomial.C a * Polynomial.X) := by
  rw [Polynomial.comp, System.eval₂_charpolyRev, Matrix.charpolyRev]
  congr 2
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.C_mul]
  ring

theorem charpolyRev_map' {A B n : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n] (f : A →+* B)
    (M : Matrix n n A) : (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [Polynomial.map, System.eval₂_charpolyRev]; rfl

theorem charpolyRev_twistBy {G T ι A : Type} [Group G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T]
    [Fintype ι] [DecidableEq ι] [CommRing A] (ρ : MatRep G ι A) (γ : G →ₜ* T) (g : G) :
    (ρ.twistBy γ g).charpolyRev = ((ρ g).charpolyRev.map (algebraMap A _)).comp (Polynomial.C (of A (γ g)) * Polynomial.X) := by
  rw [← charpolyRev_map', ← charpolyRev_smul']
  rfl

theorem selIdeal_mulRev {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S Z : Set (Place p)}
    {A R ι ι' σ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype σ] [DecidableEq σ] {ρ : MatRep K.toSubgroup ι R}
    {ρ' : MatRep K.toSubgroup ι' R} {ρ'' : MatRep K.toSubgroup σ R} (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S)
    (hρ' : ρ'.IsRep A S) (hρ'' : ρ''.IsRep A S)
    (h : ∀ g, (ρ g).charpolyRev = (ρ' g).charpolyRev * (ρ'' g).charpolyRev) :
    ρ.selmerDetIdeal A S Z = ρ'.selmerDetIdeal A S Z * ρ''.selmerDetIdeal A S Z := by
  have := @Selmer.selIdeal_prodRev A R ι Bool _ _ _ _ _ _ (fun b => match b with | false => σ | true => ι')
    (fun b => match b with | false => ‹Fintype σ› | true => ‹Fintype ι'›)
    (fun b => match b with | false => ‹DecidableEq σ› | true => ‹DecidableEq ι'›) p _ _ E K S Z ρ hZ hρ
    (fun b => match b with | false => ρ'' | true => ρ') (by intro b; cases b; exacts [hρ'', hρ'])
    (fun g => by rw [Fintype.prod_bool]; exact h g)
  rwa [Fintype.prod_bool] at this

end sel

theorem isLocalHom_ev {p : ℕ} [Fact p.Prime] {O G : Type} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] [PComplete p O] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    (hp : (p : O) = 0) (c : G →* Oˣ) (hc : ∀ g, (c g : O) - 1 ∈ maximalIdeal O) : IsLocalHom (ev hp c hc) := by
  refine ⟨fun x hx => ?_⟩
  have h1 : IsUnit (tw hp c hc x) := (isUnit_iff (p := p) _).2 hx
  have h2 := h1.map (tw hp c hc).symm
  rwa [AlgEquiv.symm_apply_apply] at h2

end ArtinAllFieldsProofs.CharacterZeros.DerivAlg
