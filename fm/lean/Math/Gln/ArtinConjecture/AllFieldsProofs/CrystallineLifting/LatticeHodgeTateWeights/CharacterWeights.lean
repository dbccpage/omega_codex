import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeHodgeTateWeights.TriangularReduction

set_option autoImplicit false

open PadicHodge Filter Topology
open scoped Matrix

noncomputable section
namespace ArtinAllFieldsProofs.LatticeHodgeTate

open ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂ ArtinSoluble.P.PadicPeriodWeights ClassFieldsTheory.LA

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)}

theorem isChar_of_isRep_diagonal {μ : Γ p → (Qp p)ˣ} (h : IsRepL H (dgL fun _ : Fin 1 => μ)) : ArtinSoluble.P.IsChar H μ := by
  have e : ∀ g, (dgL (fun _ : Fin 1 => μ) g).val 0 0 = (μ g : Qp p) := fun g => by simp [dgL]
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · have := congrArg (fun x : GL (Fin 1) (Qp p) => (x : Matrix (Fin 1) (Fin 1) (Qp p)) 0 0) (h.2.1 a ha b hb)
    simpa [e, Matrix.mul_apply] using this
  · have := continuousOn_pi.1 (continuousOn_pi.1 h.2.2 0) 0
    exact this.congr fun g _ => (e g).symm

theorem eta_data {χ u₀ u₁ : Γ p → (Qp p)ˣ} {s₁ : Γ p} [DecidablePred (· ∈ H)] (hs : s₁ ∉ H)
    (hn : ∀ g ∈ H, s₁⁻¹ * g * s₁ ∈ H) (hsq : s₁ * s₁ ∈ H) (hχ : IsRepL H (dgL fun _ : Fin 1 => χ))
    (ht : ∀ γ, HasHT H (dgL fun _ : Fin 1 => χ) γ {if γ ∈ H then -1 else 0})
    (h₀ : IsRepL H (dgL fun _ : Fin 1 => u₀)) (i₀ : ∀ g ∈ H, Deg g 0 0 → u₀ g = 1)
    (h₁ : IsRepL H (dgL fun _ : Fin 1 => u₁)) (i₁ : ∀ g ∈ H, Deg g 0 0 → u₁ g = 1)
    (n a b : ℤ) (w : ℕ) {η : Γ p → (Qp p)ˣ}
    (hη : ∀ g, η g = (χ g * (χ (s₁⁻¹ * g * s₁))⁻¹) ^ n * (epsL g ^ a * u₁ g * χ g ^ w) * (epsL g ^ b * u₀ g)⁻¹) :
    ArtinSoluble.P.IsChar H η ∧ wt η 1 = ((n + a + w - b : ℤ) : Qp p) ∧ wt η s₁ = ((-n + a - b : ℤ) : Qp p) := by
  have ho : IsOpen (H : Set (Γ p)) := hχ.1
  have cχ := isChar_of_isRep_diagonal hχ
  obtain ⟨χc, eχc⟩ : ∃ f : Γ p → (Qp p)ˣ, f = fun g => χ (s₁⁻¹ * g * s₁) := ⟨_, rfl⟩
  have cc : ArtinSoluble.P.IsChar H χc := by
    subst eχc
    refine ⟨fun x hx y hy => ?_, cχ.2.comp (by fun_prop : Continuous fun g => s₁⁻¹ * g * s₁).continuousOn hn⟩
    show χ (s₁⁻¹ * (x * y) * s₁) = χ (s₁⁻¹ * x * s₁) * χ (s₁⁻¹ * y * s₁)
    rw [← cχ.1 _ (hn x hx) _ (hn y hy)]; congr 1; group
  have c0 := isChar_of_isRep_diagonal h₀
  have c1 := isChar_of_isRep_diagonal h₁
  have cm := char_zpow (char_mul cχ (char_inv cc)) n
  have ca := char_mul (char_mul (char_zpow isChar_eps a) c1) (char_zpow cχ (w : ℤ))
  have cb := char_mul (char_zpow (isChar_eps (H := H)) b) c0
  have e : η = (χ * χc⁻¹) ^ n * (epsL ^ a * u₁ * χ ^ (w : ℤ)) * (epsL ^ b * u₀)⁻¹ :=
    funext fun g => by simp [hη g, eχc]
  have wu : ∀ {u : Γ p → (Qp p)ˣ}, ArtinSoluble.P.IsChar H u → (∀ g ∈ H, Deg g 0 0 → u g = 1) → ∀ s, wt u s = 0 :=
    fun c i s => HasWt.wt_eq ((isHom_log c ho).hasWt_unram ho fun g hg d => by simp [logOf, i g hg d])
  have wχ : ∀ s, wt χ s = ((if s ∈ H then 1 else 0 : ℤ) : Qp p) := fun s => by
    rw [weight_eq_neg_of_hodgeTateWeight ho cχ (fun g _ => by simp [dgL]) (ht s)]
    split_ifs <;> simp
  have wc : ∀ s, wt χc s = wt χ (s * s₁) := fun s => by
    subst eχc; exact wtHom_conj (l := logOf χ) (s := s) s₁
  have W : ∀ s, wt η s = n * (wt χ s - wt χ (s * s₁)) + (a + w * wt χ s) - b := fun s => by
    rw [e, wt_mul ho (char_mul cm ca) (char_inv cb), wt_mul ho cm ca, wt_zpow ho (char_mul cχ (char_inv cc)),
      wt_mul ho cχ (char_inv cc), wt_inv ho cc, wc, wt_mul ho (char_mul (char_zpow isChar_eps a) c1) (char_zpow cχ (w : ℤ)),
      wt_mul ho (char_zpow isChar_eps a) c1, wt_zpow ho isChar_eps, wt_zpow ho cχ, wt_inv ho cb,
      wt_mul ho (char_zpow isChar_eps b) c0, wt_zpow ho isChar_eps, wu c0 i₀, wu c1 i₁, wt_eps]
    push_cast; ring
  refine ⟨e ▸ char_mul (char_mul cm ca) (char_inv cb), ?_, ?_⟩
  · rw [W, one_mul, wχ, wχ, if_pos H.one_mem, if_neg hs]; push_cast; ring
  · rw [W, wχ, wχ, if_pos hsq, if_neg hs]; push_cast; ring

theorem exists_per {χ : Γ p → (Qp p)ˣ} {s : Γ p} {n : ℤ} (ho : IsOpen (H : Set (Γ p))) (hχ : ArtinSoluble.P.IsChar H χ)
    (hw : wt χ s = -(n : Qp p)) :
    ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ ∀ᶠ g in 𝓝 1, toPadicComplex₂ (χ g : Qp p) * σC (cj s g) Ω = Ω * toPadicComplex₂ ((epsL g : Qp p) ^ (-n)) := by
  obtain ⟨Ω, ne, h⟩ := (wt_iff ho hχ).1 hw
  refine ⟨Ω, ne, h.mono fun g e => ?_⟩
  have e0 : toPadicComplex₂ (epsL g : Qp p) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  simp only [Pi.mul_apply, Pi.pow_apply, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀] at e ⊢
  rw [zpow_neg, eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ e0)]
  linear_combination e

theorem exists_split {χ : Γ p → (Qp p)ˣ} {c : Γ p → Qp p} (ho : IsOpen (H : Set (Γ p))) (hχ : ArtinSoluble.P.IsChar H χ)
    (hz : c ∈ ArtinSoluble.P.Z1 H (ArtinSoluble.P.ofChar χ)) (fx : ∀ g ∈ H, ∀ h ∈ H, g (c h) = c h) (hw : wt χ 1 ≠ 0) :
    ∃ β : ℂ_[p], ∀ᶠ g in 𝓝 1, toPadicComplex₂ (χ g : Qp p) * σC (cj 1 g) β + toPadicComplex₂ (c g) = β := by
  obtain ⟨m, cc⟩ := mem_cocycles_ofChar_iff.1 hz
  obtain ⟨x, u, h⟩ := tate_h1_padicComplex (s := 1) ho hχ (y := fun g => toPadicComplex₂ (c g))
    ((continuous_algebraMap (Qp p) ℂ_[p]).comp_continuousOn cc) fun g hg k hk => by
      rw [conj_one_left, galois_toCp_comm, fx g hg k hk, m g hg k hk, map_add, map_mul]
  have x0 : x = 0 := by_contra fun ne => hw ((wt_zero_iff ho hχ).2 ⟨x, ne, h.mono fun _ e => e.1⟩)
  refine ⟨-u, h.mono fun g e => ?_⟩
  rw [e.2, x0, map_neg]; ring

theorem index_two {K : IntermediateField ℚ_[p] (Qp p)}
    (hK : K = IntermediateField.adjoin ℚ_[p] {x : Qp p | x ^ (p ^ 2 - 1) = 1}) :
    (∀ s g, g ∈ K.fixingSubgroup → s⁻¹ * g * s ∈ K.fixingSubgroup) ∧
      ∀ s t, s ∉ K.fixingSubgroup → t ∉ K.fixingSubgroup → s * t ∈ K.fixingSubgroup ∧ s⁻¹ * t ∈ K.fixingSubgroup := by
  obtain ⟨d, -, hd⟩ := exists_overHom p 2
  have p2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out (p := p.Prime)).pos
  have key : ∀ g, g ∈ K.fixingSubgroup ↔ d g = 1 := fun g => by
    rw [show d g = 1 ↔ d g = Multiplicative.ofAdd (0 : ZMod 2) from Iff.rfl, ← hd, IntermediateField.mem_fixingSubgroup_iff, hK]
    constructor
    · intro h x hx
      simp only [ZMod.val_zero, pow_zero, pow_one]
      rcases eq_or_ne x 0 with rfl | x0
      · exact map_zero g
      refine h x (IntermediateField.subset_adjoin _ _ ?_)
      refine mul_right_cancel₀ x0 ?_
      rw [← pow_succ, Nat.sub_add_cancel p2, one_mul]; exact hx
    · intro h x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        have : x ^ p ^ 2 = x := by
          conv_lhs => rw [← Nat.sub_add_cancel p2, pow_succ, Set.mem_ofPred.1 hx, one_mul]
        simpa using h x this
      | algebraMap a => exact g.commutes a
      | add x y _ _ a b => rw [map_add, a, b]
      | inv x _ a => rw [map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, a, b]
  have two : ∀ z : Multiplicative (ZMod 2), z ≠ 1 → z = Multiplicative.ofAdd 1 := by decide
  refine ⟨fun s g hg => ?_, fun s t hs ht => ?_⟩
  · rw [key] at hg ⊢; rw [map_mul, map_mul, hg, mul_one, map_inv, inv_mul_cancel]
  · rw [key] at hs ht ⊢; rw [key, map_mul, map_mul, map_inv, two _ hs, two _ ht]
    exact ⟨by decide, by simp⟩

end ArtinAllFieldsProofs.LatticeHodgeTate
