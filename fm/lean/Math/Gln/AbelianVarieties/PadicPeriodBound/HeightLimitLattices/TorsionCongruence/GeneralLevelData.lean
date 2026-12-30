import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.TwistedAction

open Finset Matrix NumberField
noncomputable section
namespace HeightLimitLattices
open MumfordTateTateForms Dat

theorem datumGen (K : IntermediateField ℚ ℂ) [NumberField K] (hI : Complex.I ∈ K) (n : ℕ) (X : GalRep K n) (m k : ℕ)
    (Ψ : (Fin m → Fin n) → ℤ) (hψ : PM X k Ψ) : ∀ (C c : ℝ), 0 < c → ∃ C' : ℝ, 0 < C' ∧
    ∀ (l' b N lam I N₀ : ℕ) (ν r : ℝ) (e : (Fin m → Fin n) → ℤ), l'.Prime → 1 ≤ b → lam = l' ^ b → 1 ≤ I →
      N₀ = N * lam ^ I → 3 ≤ N₀ → 0 ≤ r → Level X C c ν N₀ → TensorConditionAtLevel X k N e → ¬ TensorConditionAtLevel X k (N * l') e →
      ∃ R : ℕ, (R : ℝ) ≤ C' * (r + Real.log N₀ ^ 3) ∧ Nonempty (Datum Ψ e C' ν r R N lam N₀) := by
  classical
  intro C c hc
  obtain ⟨S, S0, hS⟩ := trunc n hc
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = |C| + S + Module.finrank ℚ K + 1 + 2 / c * (|C| + S + 1) := ⟨_, rfl⟩
  have a0 := abs_nonneg C
  have a1 := le_abs_self C
  have k0 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have c0 : 0 ≤ 2 / c := by positivity
  have c1 : 0 ≤ 2 / c * (|C| + S + 1) := by positivity
  refine ⟨C', by linarith, fun l' b N lam I N₀ ν r e hl hb hlam hI1 hN h3 r0 V he hne => ?_⟩
  have N0 : N₀ ≠ 0 := by omega
  haveI : NeZero N₀ := ⟨N0⟩
  have Nne : N ≠ 0 := left_ne_zero_of_mul (hN ▸ N0)
  haveI : NeZero lam := ⟨hlam ▸ pow_ne_zero _ hl.ne_zero⟩
  have d0 : N * lam ∣ N₀ := hN ▸ mul_dvd_mul_left _ (dvd_pow_self _ (by omega))
  have d1 : N * l' ∣ N₀ := (mul_dvd_mul_left _ (hlam ▸ dvd_pow_self _ (by omega))).trans d0
  have t1 : 1 ≤ Real.log N₀ := by
    have : (3 : ℝ) ≤ N₀ := by exact_mod_cast h3
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have t3 : 1 ≤ Real.log N₀ ^ 3 := one_le_pow₀ t1
  have t4 : Real.log N₀ ^ 3 ≤ Real.log N₀ ^ 4 := pow_le_pow_right₀ t1 (by norm_num)
  have up : ∀ x : ℝ, 0 ≤ x → C * x ≤ C' * x := fun x hx => mul_le_mul_of_nonneg_right (by linarith) hx
  have up' : C * Real.log N₀ ^ 3 + S ≤ C' * Real.log N₀ ^ 4 := by
    have : (|C| + S) * Real.log N₀ ^ 3 ≤ C' * Real.log N₀ ^ 4 :=
      mul_le_mul (by linarith) t4 (by linarith) (by linarith)
    nlinarith
  have x0 : 0 ≤ 2 / c * (r + |C| * Real.log N₀ ^ 3 + S) := by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = ⌈2 / c * (r + |C| * Real.log N₀ ^ 3 + S)⌉₊ := ⟨_, rfl⟩
  have R1 : r + |C| * Real.log N₀ ^ 3 + S ≤ c / 2 * R := by
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (2 / c * (r + |C| * Real.log N₀ ^ 3 + S))) (half_pos hc).le
    rwa [← hR, ← mul_assoc, show c / 2 * (2 / c) = 1 by field_simp, one_mul] at this
  refine ⟨R, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one x0).le
    rw [← hR] at h1
    have h2 : r + |C| * Real.log N₀ ^ 3 + S ≤ (|C| + S + 1) * (r + Real.log N₀ ^ 3) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 c0
    have h4 : (1 + 2 / c * (|C| + S + 1)) * (r + Real.log N₀ ^ 3) ≤ C' * (r + Real.log N₀ ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  haveI := V.nf
  haveI := V.gal
  haveI : FiniteDimensional K V.L := Module.Finite.of_restrictScalars_finite ℚ K V.L
  choose γ hγ using V.ext
  choose η hη using fun p => exists_sub_mul_eq_twistedAction X (k := k) ((dvd_mul_right N lam).trans d0) N0 he (γ p)
  have hB : Fintype.card (B V.L) = Module.finrank ℚ V.L := (Module.finrank_eq_card_basis (integralBasis V.L)).symm
  have same : ∀ {M}, M ∣ N₀ → ∀ g g' : ℂ ≃ₐ[K] ℂ, (∀ x : V.L, g x = g' x) → ∀ v, TwistedGaloisActionOnForms X m k M g v = TwistedGaloisActionOnForms X m k M g' v := by
    intro M hM g g' h v
    have h1 : X.r M (g⁻¹ * g')⁻¹ = 1 := by
      rw [← X.rep_castHom_compatible hM N0, V.through _ fun x => by simp [h]]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have h2 : X.χ M (g⁻¹ * g') = 1 := by
      rw [← castHom_chi X hM N0, chi_eq X N0 _ 1 (by
        have := h ⟨_, V.zeta⟩
        rw [pow_one, AlgEquiv.mul_apply, ← this]
        exact g.symm_apply_apply _)]
      rw [Nat.cast_one, map_one]
    have : TwistedGaloisActionOnForms X m k M (g⁻¹ * g') v = v := by rw [TwistedGaloisActionOnForms, h1, h2]; simp [tens_one]
    rw [← this, ← twistedAction_mul₄, this, mul_inv_cancel_left]
  have A1 : ∀ {M}, M ∣ N₀ → ∀ v, TwistedGaloisActionOnForms X m k M (γ 1) v = v := fun hM v =>
    (same hM _ 1 (fun x => hγ 1 x) v).trans (twistedAction_one₃ X _ v)
  have Am : ∀ {M}, M ∣ N₀ → ∀ p q v, TwistedGaloisActionOnForms X m k M (γ (p * q)) v = TwistedGaloisActionOnForms X m k M (γ p) (TwistedGaloisActionOnForms X m k M (γ q) v) := fun hM p q v =>
    (same hM _ (γ p * γ q) (fun x => by rw [AlgEquiv.mul_apply, hγ q, hγ p, hγ]; rfl) v).trans (twistedAction_mul₄ X _ _ _ v)
  have fix : ∀ {q : ℕ}, N * q ∣ N₀ → ∀ p, (∀ w, (q : ℤ) ∣ η p w) ↔
      TwistedGaloisActionOnForms X m k (N * q) (γ p) (fun w => e w) = fun w => (e w : ZMod (N * q)) := fun h p => by
    rw [funext_iff]
    refine forall_congr' fun w => ?_
    rw [twistedAction_eq_cast_sub_mul X h N0 (hη p)]
    simpa only [mul_zero, sub_zero] using (sub_iff Nne (e w) (η p w) 0).symm
  have hf : ∀ a p x, ((p ((V.Q₁ a x : V.L) / (V.Q₂ a x : V.L)) : V.L) : ℂ) =
      ((V.Q₁ a (X.r N₀ (γ p) *ᵥ x) : V.L) : ℂ) / ((V.Q₂ a (X.r N₀ (γ p) *ᵥ x) : V.L) : ℂ) := fun a p x => by
    rw [← hγ, ← V.equiv]; rfl
  have hz : ∀ p, ((p ⟨_, V.zeta⟩ : V.L) : ℂ) = γ p (ee (1 / N₀)) := fun p => (hγ p _).symm
  have band : ∀ p f, Four (Real.exp (C * Real.log N₀ ^ 3)) c f → IsNearCharacterSum ((p ⟨_, V.zeta⟩ : V.L) : ℂ) (gU X N₀ (γ p)).1 r R
      fun x => f (pt N₀ (X.r N₀ (γ p) *ᵥ x)) := fun p f h => by
    obtain ⟨κ, hκ⟩ := (hS _ f (Real.exp_pos _).le h).2 R
    refine ⟨κ, fun x => ?_⟩
    have := hκ (pt N₀ (X.r N₀ (γ p) *ᵥ x))
    simp only [← chr_eq X, ← Real.exp_add] at this
    rw [hz]
    exact this.trans (Real.exp_le_exp.2 (by nlinarith))
  obtain ⟨ω, hω, hω'⟩ := V.small
  refine ⟨{
    L := V.L, ζ := ⟨_, V.zeta⟩, prim := (isPrimitiveRoot_expTwoPiI_one_div₃ N₀).of_map_of_injective (f := V.L.val) Subtype.val_injective
    deg := ?_, small := ⟨ω, hω, fun b σ => (hω' b σ).trans (Real.exp_le_exp.2 (up _ (by linarith)))⟩
    P := V.L ≃ₐ[K] V.L, σ := _, places := Dat.places hI V.L, share := ?_, g := fun p => gU X N₀ (γ p)
    Q₁ := fun a x => V.Q₁ a x, Q₂ := fun a x => V.Q₂ a x
    Q_ne := fun a x => ⟨RingOfIntegers.coe_ne_zero_iff.2 (V.Q₁_ne a x), RingOfIntegers.coe_ne_zero_iff.2 (V.Q₂_ne a x)⟩
    Q_int := fun a x => ⟨(V.Q₁ a x).2, (V.Q₂ a x).2⟩
    house := fun a x τ => ⟨(V.house₁ a x τ).trans (Real.exp_le_exp.2 (up _ (by linarith))),
      (V.house₂ a x τ).trans (Real.exp_le_exp.2 (up _ (by linarith)))⟩
    Bad := fun a p => univ.filter fun x => X.r N₀ (γ p) *ᵥ x ∉ V.Good a
    bad := fun a p => ?_, near := fun a p x hx => ?_
    α := fun a p x => V.α a (pt N₀ (X.r N₀ (γ p) *ᵥ x)), β := fun a p x => V.β a (pt N₀ (X.r N₀ (γ p) *ᵥ x))
    val := fun a p x hx => (congrArg _ (hf a p x)).trans (V.val a _ (by simpa using hx))
    size := fun a p x hx => ⟨(Real.exp_le_exp.2 (by linarith)).trans (V.low a _ (by simpa using hx)),
      ((hS _ _ (Real.exp_pos _).le (V.fourβ a)).1 _).trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.2 up')⟩
    band := fun a p => ⟨band p _ (V.fourα a), band p _ (V.fourβ a)⟩
    η := η, twist := fun p => twist_of_twistedAction_eq X hψ N0 _ e _ (hη p)
    P₀ := univ.filter fun p => ∀ w, (lam : ℤ) ∣ η p w, P₁ := (univ.filter fun p => ∀ w, (l' : ℤ) ∣ η p w)ᶜ
    share₀ := ?_, share₁ := ?_, on₀ := fun p hp => by simpa using hp, on₁ := fun p hp => ?_ }⟩
  · rw [hB, Real.log_le_iff_le_exp (by exact_mod_cast Module.finrank_pos)]
    exact V.deg.trans (Real.exp_le_exp.2 (up _ (by linarith)))
  · rw [hB, ← Module.finrank_mul_finrank ℚ K V.L, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · have h1 : (univ.filter fun x => X.r N₀ (γ p) *ᵥ x ∉ V.Good a).card ≤ (V.Good a)ᶜ.card :=
      card_le_card_of_injOn (fun x => X.r N₀ (γ p) *ᵥ x) (fun x hx => by simpa using hx) fun x _ y _ h => by
        have := congrArg (fun z => X.r N₀ (γ p)⁻¹ *ᵥ z) h
        simpa [← map_mul] using this
    have h2 := card_add_card_compl (V.Good a)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h2
    have h3 : (((univ.filter fun x => X.r N₀ (γ p) *ᵥ x ∉ V.Good a).card : ℕ) : ℝ) + (V.Good a).card ≤ (N₀ : ℝ) ^ n := by
      exact_mod_cast (by omega : _ + _ ≤ N₀ ^ n)
    linarith [V.share a]
  · have hx' : X.r N₀ (γ p) *ᵥ x ∈ V.Good a := by simpa using hx
    have h1 := V.near a _ hx'
    have h2 := (Real.exp_pos _).trans_le (V.low a _ hx')
    rw [← V.val a _ hx', mul_comm (V.β a _), ← sub_mul, norm_mul, mul_le_mul_iff_left₀ h2, ← hf] at h1
    have h3 := chr_eq X (γ p) (Pi.single a 1) x
    rw [← hz, show (fun l => (((Pi.single a 1 : Fin n → ℤ) l : ℤ) : ZMod N₀)) = Pi.single a 1 from
      funext fun l => by simp [Pi.single_apply], show ∑ i, (((Pi.single a 1 : Fin n → ℤ) i : ℤ) : ℝ) *
      pt N₀ (X.r N₀ (γ p) *ᵥ x) i = pt N₀ (X.r N₀ (γ p) *ᵥ x) a by simp [Pi.single_apply]] at h3
    rw [← h3] at h1
    exact h1
  · have := count₀ (fun p => TwistedGaloisActionOnForms X m k (N * lam) (γ p)) (A1 d0) (Am d0) (fun w => e w)
      (univ.filter fun p => ∀ w, (lam : ℤ) ∣ η p w) (fun p => by rw [← fix d0]; simp)
      (fun p w => (η p w : ZMod lam)) fun p q h => funext fun w => by
        rw [twistedAction_eq_cast_sub_mul X d0 N0 (hη p), twistedAction_eq_cast_sub_mul X d0 N0 (hη q), sub_iff Nne, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact (congrFun h w).symm
    simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using this
  · obtain ⟨g, hg⟩ := not_forall.1 (mt (fixedMod_iff_twistedAction_eq X _ e).2 hne)
    refine count₁ (fun p => TwistedGaloisActionOnForms X m k (N * l') (γ p)) (Am d1) (fun w => e w) _ (fun p => by rw [← fix d1]; simp)
      (q := g.restrictNormal V.L) fun h => hg ?_
    rw [← same d1 (γ (g.restrictNormal V.L)) g fun x => (hγ _ x).trans (g.restrictNormal_commutes V.L x)]
    exact (fix d1 _).1 (by simpa using h)
  · obtain ⟨w, hw⟩ : ∃ w, ¬ (l' : ℤ) ∣ η p w := by simpa using hp
    refine ⟨w, ?_⟩
    rw [hlam, Nat.cast_pow]
    exact (((Nat.prime_iff_prime_int.1 hl).coprime_iff_not_dvd.2 hw).symm).pow_right

end HeightLimitLattices
