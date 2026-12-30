import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PrimeDegreeInertia
open Matrix

variable {G K : Type*} [Group G] [Field K] [IsAlgClosed K] [CharZero K] {N p : ℕ}

theorem central {E : Matrix (Fin N) (Fin N) K} {S : Set (Matrix (Fin N) (Fin N) K)}
    (hS : Submodule.span K S = ⊤) (h : ∀ M ∈ S, Commute E M) (hE : E * E = E) (h0 : E ≠ 0) : E = 1 := by
  have c : ∀ M : Matrix (Fin N) (Fin N) K, Commute E M := fun M => by
    have : M ∈ Submodule.span K S := hS ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact Commute.zero_right _
    | add x y _ _ a b => exact a.add_right b
    | smul a x _ b => exact b.smul_right a
  obtain ⟨r, rfl⟩ := Matrix.mem_range_scalar_of_commute_single (M := E) fun i j _ => (c _).symm
  have r0 : r ≠ 0 := fun e => h0 (by simp [e])
  have hn : Nonempty (Fin N) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    exact h0 (Subsingleton.elim _ _)
  rw [← map_mul] at hE
  have := Matrix.scalar_inj.1 hE
  rw [show r = 1 from mul_left_cancel₀ r0 (by rw [this, mul_one]), map_one]

theorem rank_one {E : Matrix (Fin N) (Fin N) K} (hE : E * E = E) (ht : E.trace = 1) :
    ∃ v : Fin N → K, v ≠ 0 ∧ E *ᵥ v = v ∧ ∀ x, ∃ c : K, E *ᵥ x = c • v := by
  let f := E.toLin'
  have hp : LinearMap.IsProj (LinearMap.range f) f := ⟨fun x => LinearMap.mem_range_self f x, by
    rintro _ ⟨y, rfl⟩
    simp [f, Matrix.mulVec_mulVec, hE]⟩
  have h1 : (Module.finrank K (LinearMap.range f) : K) = 1 := by
    rw [← hp.trace, Matrix.trace_toLin'_eq, ht]
  have h2 : Module.finrank K (LinearMap.range f) = 1 := by exact_mod_cast h1
  obtain ⟨⟨v, ⟨x, hx⟩⟩, v0, hv⟩ := finrank_eq_one_iff'.1 h2
  refine ⟨v, fun e => v0 (Subtype.ext e), ?_, fun y => ?_⟩
  · rw [← hx]; simp [f, Matrix.mulVec_mulVec, hE]
  · obtain ⟨c, hc⟩ := hv ⟨f y, LinearMap.mem_range_self f y⟩
    exact ⟨c, by simpa [f] using (congrArg Subtype.val hc).symm⟩

theorem rank_nat {E : Matrix (Fin N) (Fin N) K} (hE : E * E = E) : ∃ r : ℕ, E.trace = r := by
  let f := E.toLin'
  have hp : LinearMap.IsProj (LinearMap.range f) f := ⟨fun x => LinearMap.mem_range_self f x, by
    rintro _ ⟨y, rfl⟩
    simp [f, Matrix.mulVec_mulVec, hE]⟩
  exact ⟨_, by rw [← Matrix.trace_toLin'_eq, hp.trace]⟩

theorem det_diag (E : Fin N → Matrix (Fin N) (Fin N) K) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (v : Fin N → Fin N → K) (v0 : ∀ i, v i ≠ 0) (hv : ∀ i, E i *ᵥ v i = v i)
    (y : Matrix (Fin N) (Fin N) K) (d : Fin N → K) (hy : ∀ i, y *ᵥ v i = d i • v i) : y.det = ∏ i, d i := by
  have li : LinearIndependent K v := Fintype.linearIndependent_iff.2 fun g hg i => by
    have z : ∀ j, j ≠ i → E i *ᵥ v j = 0 := fun j hj => by
      rw [← hv j, Matrix.mulVec_mulVec, ho i j hj.symm, Matrix.zero_mulVec]
    have := congrArg (E i *ᵥ ·) hg
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [z j hj, smul_zero]) (by simp), hv] at this
    exact (smul_eq_zero.1 this).resolve_right (v0 i)
  let B : Matrix (Fin N) (Fin N) K := Matrix.of fun a i => v i a
  have u : IsUnit B := Matrix.linearIndependent_cols_iff_isUnit.1 li
  have e : y * B = B * Matrix.diagonal d := by
    ext a i
    rw [Matrix.mul_diagonal]
    have := congrFun (hy i) a
    simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
  have := congrArg Matrix.det e
  rw [det_mul, det_mul, det_diagonal, mul_comm] at this
  exact ((Matrix.isUnit_iff_isUnit_det B).1 u).mul_left_cancel this

theorem dichotomy (hN : N.Prime) (hp : p.Prime) (hpN : p < N) (ρ : G →* GL (Fin N) K)
    (hspan : Submodule.span K (Set.range fun g => (ρ g : Matrix (Fin N) (Fin N) K)) = ⊤)
    (P : Subgroup G) (hP : P.Normal) (hfin : Finite (P.map ρ)) (hpg : ∀ x ∈ P, ∃ k, ρ x ^ p ^ k = 1)
    (hdet : ∀ x ∈ P, (ρ x : Matrix (Fin N) (Fin N) K).det = 1) :
    (∀ x ∈ P, ρ x = 1) ∨ ∃ (π : G →* Equiv.Perm (Fin N)) (E : Fin N → Matrix (Fin N) (Fin N) K),
      (∀ i, E i * E i = E i) ∧ (∀ i j, i ≠ j → E i * E j = 0) ∧ (∑ i, E i = 1) ∧
      (∀ w i, (ρ w : Matrix (Fin N) (Fin N) K) * E i = E (π w i) * (ρ w : Matrix (Fin N) (Fin N) K)) ∧
      (∀ i j, ∃ w, π w i = j) ∧
      ∀ x ∈ P, ∃ d : Fin N → K, (ρ x : Matrix (Fin N) (Fin N) K) = ∑ i, d i • E i ∧ ∏ i, d i = 1 := by
  classical
  let A := P.map ρ
  let Z : Subgroup (GL (Fin N) K) := A ⊓ Subgroup.centralizer (A : Set (GL (Fin N) K))
  have : Finite Z := Finite.of_injective (Subgroup.inclusion (inf_le_left : Z ≤ A)) (Subgroup.inclusion_injective _)
  let _ : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_centralizer_iff.1 b.2.2 a.1 a.2.1) }
  let _ := Fintype.ofFinite Z
  have : NeZero (Monoid.exponent Z) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Z : ℕ) : K) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have cC := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Z K
  have : Finite (Z →* Kˣ) := Nat.finite_of_card_ne_zero (cC ▸ Nat.card_pos.ne')
  let _ := Fintype.ofFinite (Z →* Kˣ)
  let m : Z → Matrix (Fin N) (Fin N) K := fun z => (z.1 : Matrix (Fin N) (Fin N) K)
  have m1 : m 1 = 1 := rfl
  have mm : ∀ a b, m (a * b) = m a * m b := fun _ _ => rfl
  have c0 : (Fintype.card Z : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let e : (Z →* Kˣ) → Matrix (Fin N) (Fin N) K := fun χ =>
    (Fintype.card Z : K)⁻¹ • ∑ z, ((χ z)⁻¹ : Kˣ).val • m z
  have ze : ∀ z χ, m z * e χ = (χ z : K) • e χ := fun z χ => by
    simp only [e, Matrix.mul_smul]
    rw [smul_comm (χ z : K)]
    congr 1
    rw [Finset.mul_sum, Finset.smul_sum]
    simp only [Matrix.mul_smul, ← mm]
    refine Fintype.sum_equiv (Equiv.mulLeft z) (fun x : Z => ((χ x)⁻¹ : Kˣ).val • m (z * x)) _ fun x => ?_
    simp only [Equiv.coe_mulLeft, smul_smul, map_mul, _root_.mul_inv_rev, Units.val_mul]
    rw [mul_left_comm, Units.mul_inv, mul_one]
  have ee : ∀ χ ψ, e χ * e ψ = if χ = ψ then e ψ else 0 := fun χ ψ => by
    conv_lhs => arg 1; simp only [e]
    rw [Matrix.smul_mul, Finset.sum_mul]
    simp only [Matrix.smul_mul, ze, smul_smul]
    rw [← Finset.sum_smul, smul_smul]
    split_ifs with h
    · subst h
      simp [c0]
    · have : ((Units.coeHom K).comp (χ⁻¹ * ψ) : Z →* K) ≠ 1 := fun f => h (by
        refine inv_mul_eq_one.1 (MonoidHom.ext fun z => Units.ext ?_)
        exact DFunLike.congr_fun f z)
      have := sum_hom_units_eq_zero _ this
      simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.coeHom_apply, Units.val_mul] at this
      rw [this]; simp
  have e1 : ∑ χ, e χ = 1 := by
    simp only [e, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rw [Finset.sum_eq_single 1]
    · have : Fintype.card (Z →* Kˣ) = Fintype.card Z := by simpa only [Nat.card_eq_fintype_card] using cC
      simp [m1, this, smul_smul, c0]
    · intro z _ hz
      obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Z K hz
      let ev : (Z →* Kˣ) →* K :=
        { toFun := fun χ => ((χ z)⁻¹ : Kˣ).val, map_one' := by simp, map_mul' := fun a b => by simp [mul_comm] }
      have : ev ≠ 1 := fun f => hφ (by
        have := DFunLike.congr_fun f φ
        exact inv_eq_one.1 (Units.ext this))
      have := sum_hom_units_eq_zero ev this
      simp only [ev, MonoidHom.coe_mk, OneHom.coe_mk] at this
      rw [this, zero_smul]
    · simp
  have cj : ∀ (w : G) (χ : Z →* Kˣ), ∃ ψ, (ρ w : Matrix (Fin N) (Fin N) K) * e χ = e ψ * (ρ w : Matrix (Fin N) (Fin N) K) := by
    intro w χ
    have hA : ∀ (u : G), ∀ a ∈ A, ρ u * a * (ρ u)⁻¹ ∈ A := by
      rintro u _ ⟨x, hx, rfl⟩
      exact ⟨u * x * u⁻¹, hP.conj_mem x hx u, by simp⟩
    have hZ : ∀ (u : G), ∀ z ∈ Z, ρ u * z * (ρ u)⁻¹ ∈ Z := fun u z hz => ⟨hA u z hz.1,
      Subgroup.mem_centralizer_iff.2 fun a ha => by
        have hb := hA u⁻¹ a ha
        rw [map_inv, inv_inv] at hb
        have := Subgroup.mem_centralizer_iff.1 hz.2 _ hb
        have := congrArg (fun t => ρ u * t * (ρ u)⁻¹) this
        group at this ⊢
        exact this⟩
    let f : Z ≃* Z :=
      { toFun := fun z => ⟨ρ w * z * (ρ w)⁻¹, hZ w z z.2⟩
        invFun := fun z => ⟨(ρ w)⁻¹ * z * ρ w, by simpa using hZ w⁻¹ z z.2⟩
        left_inv := fun z => Subtype.ext (by group)
        right_inv := fun z => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    refine ⟨χ.comp f.symm.toMonoidHom, ?_⟩
    simp only [e, Matrix.mul_smul, Finset.mul_sum, Matrix.smul_mul, Finset.sum_mul]
    congr 1
    refine Fintype.sum_equiv f.toEquiv _ _ fun z => ?_
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    congr 1
    change (ρ w * z.1 : GL (Fin N) K).val = ((ρ w * z.1 * (ρ w)⁻¹) * ρ w : GL (Fin N) K).val
    rw [inv_mul_cancel_right]
  choose σ hσ using cj
  have cinv : ∀ (w : G) χ, e (σ w χ) = (ρ w : Matrix (Fin N) (Fin N) K) * e χ * ((ρ w)⁻¹ : GL (Fin N) K).val := fun w χ => by
    rw [hσ, mul_assoc, Units.mul_inv, mul_one]
  let S := {χ : Z →* Kˣ // e χ ≠ 0}
  have einj : ∀ χ ψ, e χ ≠ 0 → e χ = e ψ → χ = ψ := fun χ ψ h hh => by
    by_contra hne
    have a := ee χ χ
    have b := ee χ ψ
    rw [if_pos rfl] at a; rw [if_neg hne, ← hh, a] at b
    exact h b
  have sne : ∀ w (χ : S), e (σ w χ.1) ≠ 0 := fun w χ h => χ.2 (by
    have := hσ w χ.1
    rw [h, zero_mul] at this
    exact (ρ w).isUnit.mul_right_eq_zero.1 this)
  let s : G → S → S := fun w χ => ⟨σ w χ.1, sne w χ⟩
  have s1 : ∀ χ, s 1 χ = χ := fun χ => Subtype.ext (einj _ _ (sne 1 χ) (by rw [cinv]; simp))
  have smul' : ∀ a b χ, s (a * b) χ = s a (s b χ) := fun a b χ => Subtype.ext (einj _ _ (sne _ χ) (by
    rw [cinv a (s b χ).1, show e (s b χ).1 = _ from cinv b χ.1, cinv (a * b)]
    simp [mul_assoc]))
  let _ : MulAction G S := { smul := s, one_smul := s1, mul_smul := smul' }
  have ρe : ∀ w (χ : S), (ρ w : Matrix (Fin N) (Fin N) K) * e χ.1 = e (w • χ).1 * (ρ w : Matrix (Fin N) (Fin N) K) :=
    fun w χ => hσ w χ.1
  have eeS : ∀ χ ψ : S, e χ.1 * e ψ.1 = if χ = ψ then e ψ.1 else 0 := fun χ ψ => by
    rw [ee]; exact if_congr Subtype.ext_iff.symm rfl rfl
  have eS : ∑ χ : S, e χ.1 = 1 := by
    refine ((Finset.sum_subtype (Finset.univ.filter fun χ => e χ ≠ 0) (p := fun χ => e χ ≠ 0) (fun χ => by simp) e).symm).trans ?_
    rw [Finset.sum_filter_ne_zero]; exact e1
  have : NeZero N := ⟨hN.ne_zero⟩
  have ne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (α := Matrix (Fin N) (Fin N) K) (eS ▸ Finset.sum_of_isEmpty _ (f := fun χ : S => e χ.1))
  obtain ⟨χ0⟩ := ne
  have trans0 : ∀ χ : S, ∃ w : G, w • χ0 = χ := by
    let O : Finset S := Finset.univ.filter fun χ => ∃ w : G, w • χ0 = χ
    let E := ∑ χ ∈ O, e χ.1
    have hc : ∀ M ∈ Set.range (fun g => (ρ g : Matrix (Fin N) (Fin N) K)), Commute E M := by
      rintro _ ⟨w, rfl⟩
      change E * _ = _ * E
      simp only [E, Finset.mul_sum, Finset.sum_mul, ρe]
      symm
      refine Finset.sum_bij (fun χ _ => w • χ) (fun χ hχ => ?_) (fun a _ b _ h => MulAction.injective w h)
        (fun χ hχ => ⟨w⁻¹ • χ, ?_, smul_inv_smul w χ⟩) fun _ _ => rfl
      · obtain ⟨v, hv⟩ := (Finset.mem_filter.1 hχ).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w * v, by rw [mul_smul, hv]⟩
      · obtain ⟨v, hv⟩ := (Finset.mem_filter.1 hχ).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w⁻¹ * v, by rw [mul_smul, hv]⟩
    have Ee : ∀ χ : S, E * e χ.1 = if χ ∈ O then e χ.1 else 0 := fun χ => by
      simp only [E, Finset.sum_mul, eeS]
      exact Finset.sum_ite_eq' O χ fun _ => e χ.1
    have o0 : χ0 ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, one_smul _ _⟩
    have EE : E * E = E := by
      conv_lhs => arg 2; simp only [E]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ hχ => by rw [Ee, if_pos hχ]
    have E1 : E = 1 := central hspan hc EE fun h => χ0.2 (by
      have := Ee χ0
      rw [h, zero_mul, if_pos o0] at this
      exact this.symm)
    intro χ
    have := Ee χ
    rw [E1, one_mul] at this
    by_cases o : χ ∈ O
    · exact (Finset.mem_filter.1 o).2
    · rw [if_neg o] at this
      exact absurd this χ.2
  obtain ⟨r, hr⟩ := rank_nat (E := e χ0.1) (by rw [ee, if_pos rfl])
  have tr : ∀ χ : S, (e χ.1).trace = r := fun χ => by
    obtain ⟨w, rfl⟩ := trans0 χ
    rw [show (w • χ0).1 = σ w χ0.1 from rfl, cinv, Matrix.trace_mul_cycle, Units.inv_mul, one_mul, hr]
  have card : Fintype.card S * r = N := by
    have := congrArg Matrix.trace eS
    simp only [Matrix.trace_sum, tr, Matrix.trace_one, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have hA : IsPGroup p A := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨k, hk⟩ := hpg x hx
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  rcases hN.eq_one_or_self_of_dvd _ ⟨r, card.symm⟩ with h1 | hcard
  · left
    have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 h1.le
    have eone : e χ0.1 = 1 := eS ▸ (Fintype.sum_subsingleton (fun χ : S => e χ.1) χ0).symm
    have ztriv : ∀ z : Z, z = 1 := fun z => by
      have hz := ze z χ0.1
      rw [eone, mul_one] at hz
      obtain ⟨x, hx, ex⟩ := z.2.1
      obtain ⟨k, hk⟩ := hpg x hx
      set c := χ0.1 z with hcdef
      have d1 : (c : K) ^ N = 1 := by
        have := hdet x hx
        rw [ex, show (z.1 : Matrix (Fin N) (Fin N) K) = _ from hz, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
        exact this
      have zk : z ^ p ^ k = 1 := Subtype.ext (by rw [SubmonoidClass.coe_pow, ← ex, hk]; rfl)
      have d2 : c ^ p ^ k = 1 := by rw [hcdef, ← map_pow, zk, map_one]
      have d3 : c ^ N = 1 := Units.ext (by simpa using d1)
      have : orderOf c ∣ Nat.gcd N (p ^ k) := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one d3) (orderOf_dvd_of_pow_eq_one d2)
      have co : Nat.Coprime N (p ^ k) := Nat.Coprime.pow_right _ ((Nat.coprime_primes hN hp).2 (by omega))
      rw [co.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at this
      refine Subtype.ext (Units.ext ?_)
      rw [show (z.1 : Matrix (Fin N) (Fin N) K) = _ from hz, this]
      simp
    intro x hx
    by_contra hne
    have : Fact p.Prime := ⟨hp⟩
    have : Nontrivial A := ⟨⟨⟨ρ x, x, hx, rfl⟩, 1, fun h => hne (congrArg Subtype.val h)⟩⟩
    have := hA.center_nontrivial
    obtain ⟨⟨a, ha⟩, ha1⟩ := exists_ne (1 : Subgroup.center A)
    have az : a.1 ∈ Z := ⟨a.2, Subgroup.mem_centralizer_iff.2 fun b hb =>
      congrArg Subtype.val (Subgroup.mem_center_iff.1 ha ⟨b, hb⟩)⟩
    exact ha1 (Subtype.ext (Subtype.ext (congrArg Subtype.val (ztriv ⟨a.1, az⟩) : _)))
  · right
    have r1 : r = 1 := by
      rw [hcard] at card
      exact mul_left_cancel₀ hN.ne_zero (by rw [card, mul_one])
    let q : Fin N ≃ S := (Fintype.equivFinOfCardEq hcard).symm
    let π : G →* Equiv.Perm (Fin N) :=
      { toFun := fun w => (q.trans (MulAction.toPerm w)).trans q.symm
        map_one' := by ext i; simp
        map_mul' := fun a b => by ext i; simp [mul_smul] }
    let E : Fin N → Matrix (Fin N) (Fin N) K := fun i => e (q i).1
    have Eo : ∀ i j, i ≠ j → E i * E j = 0 := fun i j h => by
      change e (q i).1 * e (q j).1 = _; rw [eeS]; exact if_neg fun k => h (q.injective k)
    have Ei : ∀ i, E i * E i = E i := fun i => by change e (q i).1 * e (q i).1 = _; rw [eeS]; exact if_pos rfl
    have Es : ∑ i, E i = 1 := (Fintype.sum_equiv q _ _ fun _ => rfl).trans eS
    choose v v0 vE vr using fun i => rank_one (Ei i) (by simpa [r1] using tr (q i))
    refine ⟨π, E, Ei, Eo, Es, fun w i => ?_, fun i j => ?_, fun x hx => ?_⟩
    · change _ = e (q (q.symm (w • q i))).1 * _
      rw [Equiv.apply_symm_apply]; exact ρe w (q i)
    · obtain ⟨a, ha⟩ := trans0 (q i)
      obtain ⟨b, hb⟩ := trans0 (q j)
      refine ⟨b * a⁻¹, ?_⟩
      change q.symm ((b * a⁻¹) • q i) = j
      rw [← ha, mul_smul, inv_smul_smul, hb, Equiv.symm_apply_apply]
    · have xA : ρ x ∈ A := ⟨x, hx, rfl⟩
      have com : ∀ χ, Commute (ρ x : Matrix (Fin N) (Fin N) K) (e χ) := fun χ =>
        (Commute.sum_right _ _ _ fun z _ => Commute.smul_right
          (show Commute (ρ x : Matrix (Fin N) (Fin N) K) (m z) from
            congrArg Units.val (Subgroup.mem_centralizer_iff.1 z.2.2 _ xA)) _).smul_right _
      have ev : ∀ i, ∃ c : K, (ρ x : Matrix (Fin N) (Fin N) K) *ᵥ v i = c • v i := fun i => by
        obtain ⟨c, hc⟩ := vr i ((ρ x : Matrix (Fin N) (Fin N) K) *ᵥ v i)
        refine ⟨c, ?_⟩
        rw [← hc, Matrix.mulVec_mulVec, ← (com _).eq, ← Matrix.mulVec_mulVec, vE]
      choose d hd using ev
      refine ⟨d, ?_, (det_diag E Eo v v0 vE _ d hd).symm.trans (hdet x hx)⟩
      rw [← mul_one (ρ x : Matrix (Fin N) (Fin N) K), ← Es, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Matrix.ext_of_mulVec_single fun a => ?_
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec (d i) (E i)]
      obtain ⟨c, hc⟩ := vr i (Pi.single a 1)
      change (ρ x : Matrix (Fin N) (Fin N) K) *ᵥ (E i *ᵥ Pi.single a 1) = d i • (E i *ᵥ Pi.single a 1)
      rw [hc, Matrix.mulVec_smul, hd, smul_comm]

theorem cycle {X : Type*} [MulAction G X] (hN : N.Prime) (hpN : p < N) (π : G →* Equiv.Perm (Fin N))
    (ht : ∀ i j, ∃ w, π w i = j) (α : ℕ → X) (h0 : ∀ g : G, g • α 0 = α 0)
    (hroots : ∀ n, ∃ s : Finset X, s.card ≤ p ∧ ∀ g : G, g • α n = α n → g • α (n + 1) ∈ s) (n : ℕ) :
    ∃ w : G, w • α n = α n ∧ orderOf (π w) = N := by
  induction n with
  | zero =>
    have : NeZero N := ⟨hN.ne_zero⟩
    have : MulAction.IsPretransitive π.range (Fin N) := ⟨fun i j => by
      obtain ⟨w, hw⟩ := ht i j
      exact ⟨⟨π w, w, rfl⟩, hw⟩⟩
    have hd : N ∣ Nat.card π.range := by
      have := MulAction.index_stabilizer_of_transitive π.range (0 : Fin N)
      rw [Nat.card_fin] at this
      exact this.symm.dvd.trans (Subgroup.index_dvd_card _)
    have : Fact N.Prime := ⟨hN⟩
    obtain ⟨⟨c, w, rfl⟩, hc⟩ := exists_prime_orderOf_dvd_card' N hd
    exact ⟨w, h0 w, by rwa [← Subgroup.orderOf_coe] at hc⟩
  | succ n ih =>
    obtain ⟨w, hw, ho⟩ := ih
    obtain ⟨s, hs, hin⟩ := hroots n
    have hk : ∀ k : ℕ, w ^ k • α n = α n := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_smul, hw, ih]
    obtain ⟨a, ha, b, hb, hab, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (p + 1)) (t := s)
      (f := fun k => w ^ k • α (n + 1)) (by simp; omega) (fun k _ => hin _ (hk k))
    have main : ∀ a b, a < b → b ≤ p → w ^ a • α (n + 1) = w ^ b • α (n + 1) →
        ∃ w : G, w • α (n + 1) = α (n + 1) ∧ orderOf (π w) = N := fun a b h h' e => by
      refine ⟨w ^ (b - a), ?_, ?_⟩
      · conv_rhs => rw [← inv_smul_smul (w ^ a) (α (n + 1)), e, ← mul_smul]
        congr 1
        rw [eq_inv_mul_iff_mul_eq, ← pow_add]
        congr 1; omega
      · rw [map_pow, Nat.Coprime.orderOf_pow, ho]
        rw [ho]
        exact (hN.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    simp only [Finset.mem_range] at ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact main a b h (by omega) e
    · exact main b a h (by omega) e.symm

theorem orbit_prod (hN : N.Prime) {c : Equiv.Perm (Fin N)} (hc : orderOf c = N) (d : Fin N → K) (i : Fin N) :
    ∏ t ∈ Finset.range N, d ((c ^ t) i) = ∏ j, d j := by
  classical
  have cN : c ^ N = 1 := orderOf_dvd_iff_pow_eq_one.1 hc.dvd
  have cyc : c.IsCycle := Equiv.Perm.isCycle_of_prime_order'' (by simpa using hN) (by simpa using hc)
  have sup : c.support = Finset.univ := Finset.eq_univ_of_card _ (by rw [← cyc.orderOf, hc, Fintype.card_fin])
  refine Finset.prod_bij (fun t _ => (c ^ t) i) (fun _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ => rfl
  · intro a ha b hb e
    have := (cyc.pow_eq_pow_iff (a := a) (b := b)).2 ⟨i, by simpa [← Equiv.Perm.mem_support, sup] using e⟩
    have := pow_inj_mod.1 this
    simp only [Finset.mem_range] at ha hb
    rwa [hc, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro j _
    obtain ⟨t, ht⟩ := cyc.exists_pow_eq (x := i) (y := j) (Equiv.Perm.mem_support.1 (by simp [sup]))
      (Equiv.Perm.mem_support.1 (by simp [sup]))
    refine ⟨t % N, Finset.mem_range.2 (Nat.mod_lt _ hN.pos), ?_⟩
    rw [pow_eq_pow_mod t cN] at ht; exact ht

theorem kernel_element {X M : Type*} [MulAction G X] [CommGroup M] (hN : N.Prime) (hp : p.Prime) (hpN : p < N)
    (ρ : G →* GL (Fin N) K) (hspan : Submodule.span K (Set.range fun g => (ρ g : Matrix (Fin N) (Fin N) K)) = ⊤)
    (P : Subgroup G) (hP : P.Normal) (hfin : Finite (P.map ρ)) (hpg : ∀ x ∈ P, ∃ k, ρ x ^ p ^ k = 1)
    (hdet : ∀ x ∈ P, (ρ x : Matrix (Fin N) (Fin N) K).det = 1) (α : ℕ → X) (h0 : ∀ g : G, g • α 0 = α 0)
    (hroots : ∀ n, ∃ s : Finset X, s.card ≤ p ∧ ∀ g : G, g • α n = α n → g • α (n + 1) ∈ s)
    (ε : G →* M) (n : ℕ) {y : G} (hy : y ∈ P) (hyα : y • α n = α n) :
    ∃ s ∈ P, s • α n = α n ∧ ρ s = 1 ∧ (ε s = ε y ∨ ε s = ε y ^ N) := by
  rcases dichotomy hN hp hpN ρ hspan P hP hfin hpg hdet with h | ⟨π, E, Ei, Eo, Es, hE, ht, hd⟩
  · exact ⟨y, hy, hyα, h y hy, Or.inl rfl⟩
  obtain ⟨w, hw, ho⟩ := cycle hN hpN π ht α h0 hroots n
  obtain ⟨d, hd1, hd2⟩ := hd y hy
  have mul : ∀ a b : Fin N → K, (∑ i, a i • E i) * (∑ i, b i • E i) = ∑ i, (a i * b i) • E i := fun a b => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ h => by rw [smul_mul_smul_comm, Eo i j h.symm, smul_zero]) (by simp),
      smul_mul_smul_comm, Ei]
  have key : ∀ j, ∃ s ∈ P, s • α n = α n ∧ ε s = ε y ^ j ∧
      (ρ s : Matrix (Fin N) (Fin N) K) = ∑ i, (∏ t ∈ Finset.range j, d ((π w ^ t) i)) • E i := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, one_smul _ _, by simp, by simp [Es]⟩
    | succ j ih =>
      obtain ⟨s, s1, s2, s3, s4⟩ := ih
      refine ⟨y * (w⁻¹ * s * w), mul_mem hy (by simpa using hP.conj_mem s s1 w⁻¹), ?_, ?_, ?_⟩
      · rw [mul_smul, mul_smul, mul_smul, hw, s2, inv_smul_eq_iff.2 hw.symm, hyα]
      · simp [s3, pow_succ']
      · have c : (ρ (w⁻¹ * s * w) : Matrix (Fin N) (Fin N) K) =
            ∑ i, (∏ t ∈ Finset.range j, d ((π w ^ t) (π w i))) • E i := by
          rw [map_mul, map_mul, Units.val_mul, Units.val_mul, s4, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine (Fintype.sum_equiv (π w) _ _ fun i => ?_).symm
          rw [Matrix.smul_mul, ← hE, Matrix.mul_smul, ← mul_assoc, map_inv, Units.inv_mul, one_mul]
        rw [map_mul, Units.val_mul, hd1, c, mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.prod_range_succ', mul_comm]
        simp [pow_succ, Equiv.Perm.mul_apply]
  obtain ⟨s, s1, s2, s3, s4⟩ := key N
  refine ⟨s, s1, s2, Units.ext ?_, Or.inr s3⟩
  rw [s4]
  simp only [orbit_prod hN ho d, hd2, one_smul, Es, Units.val_one]

end ArtinAllFieldsProofs.PrimeDegreeInertia
