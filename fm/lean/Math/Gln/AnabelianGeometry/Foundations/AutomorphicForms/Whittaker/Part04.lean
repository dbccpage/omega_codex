import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.Comparison
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.LevelSubgroups
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ms HasFiniteDoubleCosetSupport IsBiInvariant₂)
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {n : ℕ}

theorem mem_constSubgroup_iff (Δ : Subgroup (GL (Fin n) K)) (x : Fam ka K n) : x ∈ cG ka Δ ↔ ∃ γ ∈ Δ, cst γ = x := by
  have : cG ka Δ = Δ.map (Pi.constMonoidHom (P ka K) _) := by
    rw [← Subgroup.closure_eq (Δ.map _), Subgroup.coe_map]; rfl
  rw [this]; rfl

def RestrictedWhittakerSum (p : GL (Fin n) K → Prop) (W : Fam ka K n → Om) (g : Fam ka K n) : Om :=
  ∑ᶠ c : GL (Fin n) K ⧸ UpperUnitriangularSubgroup₂ n K, if p (Quotient.out c) then W (cst (Quotient.out c)⁻¹ * g) else 0

theorem restrictedWhittakerSum_invariant (p : GL (Fin n) K → Prop) (W : Fam ka K n → Om) (hp : ∀ x, ∀ a ∈ UpperUnitriangularSubgroup₂ n K, ∀ b ∈ UpperUnitriangularSubgroup₂ n K, p (a * x * b) ↔ p x)
    (hW : ∀ γ ∈ UpperUnitriangularSubgroup₂ n K, ∀ g, W (cst γ * g) = W g) (δ) (hδ : δ ∈ UpperUnitriangularSubgroup₂ n K) (g h) (hh : ∀ g, W (g * h) = W g) :
    RestrictedWhittakerSum p W (cst δ * g * h) = RestrictedWhittakerSum p W g := by
  unfold RestrictedWhittakerSum
  rw [← finsum_comp_equiv (MulAction.toPerm δ)]
  refine finsum_congr fun c => ?_
  obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ n K) (δ • Quotient.out c)
  rw [MulAction.Quotient.mk_smul_out, smul_eq_mul] at hν
  rw [MulAction.toPerm_apply, hν]
  refine if_congr (hp _ _ hδ _ ν.2) ?_ rfl
  rw [← mul_assoc, hh, ← hW _ ν.2]
  congr 1
  funext V
  simp only [Pi.mul_apply, cst]; group

theorem restrictedWhittakerSum_zero_step (W : Fam ka K n → Om) (hW : ∀ γ ∈ UpperUnitriangularSubgroup₂ n K, ∀ g, W (cst γ * g) = W g) (g) : RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup n 0 K) W g = W g := by
  unfold RestrictedWhittakerSum
  rw [← unipotent_eq_partialUnipotentSubgroup_zero]
  obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ n K) 1
  rw [finsum_eq_single _ (QuotientGroup.mk 1), hν, one_mul, if_pos ν.2, hW _ (inv_mem ν.2)]
  intro c hc
  refine if_neg fun h => hc ?_
  rw [← QuotientGroup.out_eq' c, QuotientGroup.eq]
  simpa using h

theorem whittaker_mass_of_parts : DoubleCosetMass.M0 → G0 → F1 → F2 → DoubleCosetMass.MassUnfolding → DoubleCosetMass.MassOrbitDecomposition → DoubleCosetMass.NontrivialCharacterMassVanishes → DoubleCosetMass.MassLevelChange → T3 → WhittakerFunctionUniqueness₂ → UnipotentGroupFacts → WhittakerMirabolicProperty := by
  intro m0 g0 f1 f2 _ ob _ lv _ wu na ka K Om _ _ _ _ gen K0 om ψ k fr N d φ W κ hφ hw hκ hF
  have := fr.2.2.1
  obtain ⟨ga, gc, gN⟩ := g0 ka K Om gen K0 om ψ (k + 1) fr
  obtain ⟨nm, nc, nH⟩ := na ka K Om gen K0 om ψ k fr
  choose U hU hUn hUf using nH
  obtain ⟨V, y, hy⟩ := exists_local_character_ne_one f1 f2 fr
  have hN := hφ.1
  obtain ⟨gJ, -, gS, -⟩ := gN N hN
  have a1 : IsAdelicFamily (1 : Fam ka K (k + 1)) := (gc 1).1
  let A : Subgroup (Fam ka K (k + 1)) := Subgroup.ofDiv {g | IsAdelicFamily g} ⟨1, a1⟩ fun x hx y hy => (ga x y hx hy).1
  have hA : ∀ g, g ∈ A ↔ IsAdelicFamily g := fun _ => Iff.rfl
  have cA : ∀ γ, cst γ ∈ A := fun γ => (gc γ).1
  have kA : ∀ h, IsInPrincipalCongruenceLevel N h → h ∈ A := fun h hh => Set.finite_empty.subset fun V hV => hV (hh V).1
  have U0 : ∀ u, u ∈ U 0 ↔ Up u := fun u => (hU 0 u).trans ⟨And.left, fun h => ⟨h, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  have hΓ : cG ka (UpperUnitriangularSubgroup₂ (k + 1) K) ≤ U 0 := fun x hx => by
    obtain ⟨γ, hγ, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
    exact (U0 _).2 (nc γ hγ).1
  have hUA : ∀ j, U j ≤ A := fun j u hu => ((hU j u).1 hu).1.1
  have hSt : ∀ g ∈ A, Finite (DoubleCosetMass.DoubleCosetStabilizer (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup (k + 1) N) g) := fun g hg => by
    have := (gS g hg).1
    refine Finite.of_injective (β := DoubleCosetMass.DoubleCosetStabilizer (cG ka ⊤) (AdelicCongruenceSubgroup (k + 1) N) g)
      (fun a => ⟨⟨a.1.1, Subgroup.closure_mono (Set.image_mono (Set.subset_univ _)) a.1.2⟩, a.2⟩) fun a b h => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1) h))
  have hCm : ∀ g ∈ A, (MulAut.conj g • AdelicCongruenceSubgroup (k + 1) N).relIndex (AdelicCongruenceSubgroup (k + 1) N) ≠ 0 := fun g hg h0 => by
    obtain ⟨N', l, -, q⟩ := (gS g hg).2
    obtain ⟨r1, r2, -⟩ := gN N' (hN.trans l)
    refine r2 (Subgroup.relIndex_eq_zero_of_le_left (fun x hx => ?_) (Subgroup.relIndex_eq_zero_of_le_right
      (Subgroup.closure_mono fun x hx => mem_maximalCompact_of_mem_congruence hx) h0))
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simpa using (gJ _).2 (q x ((r1 x).1 hx))
  have p0 : ∀ u : Fam ka K (k + 1), psN om ψ u ≠ 0 := fun u => (ψ.val_isUnit _).ne_zero
  have Wl : ∀ γ ∈ UpperUnitriangularSubgroup₂ (k + 1) K, ∀ g, W (cst γ * g) = W g := fun γ hγ g => by
    by_cases hg : g ∈ A
    · rw [hw.1 _ g (nc γ hγ).1 hg, (nc γ hγ).2, one_mul]
    · rw [hw.2.1 g hg, hw.2.1 _ fun h => hg ((mul_mem_cancel_left (cA γ)).1 ((hA _).2 h))]
  have Wr : ∀ h, IsInPrincipalCongruenceLevel N h → ∀ g, W (g * h) = W g := fun h hh g => by
    have w := wu ka K Om gen K0 om ψ k fr
    have a := (w φ W _ _ hw).2.1 (-1) ((w φ W φ W hw).2.2 h (kA h hh))
    have b := congrFun ((w _ _ φ W a).1 fun x hx => by
      have : φ (1 * x * h) = φ x := hφ.2 x hx 1 (one_mem _) h hh
      rw [one_mul] at this
      simp [this]) g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at b
    linear_combination b
  have kk : ∀ u g h, Up u → g ∈ A → IsInPrincipalCongruenceLevel N h → κ (u * g * h) = κ g / psN om ψ u := fun u g h hu hg hh => by
    have : κ (1 * (u * g) * h) = κ (u * g) := hκ.1.2 _ (mul_mem ((hA _).2 hu.1) hg : _ ∈ A) 1 (one_mem _) h hh
    rw [one_mul] at this
    rw [this, eq_div_iff (p0 u), mul_comm, hκ.2 u g hu hg]
  have cc : ∀ u g h : Fam ka K (k + 1), Up u → IsInPrincipalCongruenceLevel N h → (IsAdelicFamily (u * g * h) ∧ IsDeg (u * g * h) d ↔ IsAdelicFamily g ∧ IsDeg g d) := fun u g h hu hh =>
    and_congr (by rw [← hA, ← hA, mul_mem_cancel_right (kA h hh), mul_mem_cancel_left ((hA _).2 hu.1)]) (isDeg_unipotent_mul_mul_integral_iff hu (fun V => (hh V).1) d)
  have k1 : IsInPrincipalCongruenceLevel N (1 : Fam ka K (k + 1)) := (gJ 1).1 (one_mem _)
  have iv : ∀ p : GL (Fin (k + 1)) K → Prop, (∀ x, ∀ a ∈ UpperUnitriangularSubgroup₂ (k + 1) K, ∀ b ∈ UpperUnitriangularSubgroup₂ (k + 1) K, p (a * x * b) ↔ p x) →
      IsBiInvariant₂ (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup (k + 1) N) (cut d (κ * RestrictedWhittakerSum p W)) := by
    intro p hp g x hx h hh
    obtain ⟨γ, hγ, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
    replace hh := (gJ h).1 hh
    refine if_ctx_congr (cc _ g h (nc γ hγ).1 hh) (fun hg => ?_) fun _ => rfl
    rw [Pi.mul_apply, Pi.mul_apply, kk _ g h (nc γ hγ).1 hg.1 hh, (nc γ hγ).2, div_one, restrictedWhittakerSum_invariant p W hp Wl γ hγ g h (Wr h hh)]
  have bi : ∀ j x, ∀ a ∈ UpperUnitriangularSubgroup₂ (k + 1) K, ∀ b ∈ UpperUnitriangularSubgroup₂ (k + 1) K, a * x * b ∈ PartialUnipotentSubgroup (k + 1) j K ↔ x ∈ PartialUnipotentSubgroup (k + 1) j K := fun j x a ha b hb => by
    rw [unipotent_eq_partialUnipotentSubgroup_zero] at ha hb
    rw [mul_mem_cancel_right (partialUnipotentSubgroup_mono (Nat.zero_le j) hb), mul_mem_cancel_left (partialUnipotentSubgroup_mono (Nat.zero_le j) ha)]
  have fin : ∀ (p : GL (Fin (k + 1)) K → Prop) j, j ≤ k → (∀ x, p x → x ∈ PartialUnipotentSubgroup (k + 1) j K) → ∀ g, IsAdelicFamily g →
      (Function.support fun c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K => if p (Quotient.out c) then W (cst (Quotient.out c)⁻¹ * g) else 0).Finite :=
    fun p j hj hp g hg => (hw.2.2 g hg).1.subset fun c hc => by
      have := ite_ne_right_iff.1 hc
      exact ⟨(isMirabolicMatrix_iff_mem_partialUnipotentSubgroup _).2 (partialUnipotentSubgroup_mono hj (hp _ this.1)), this.2⟩
  refine DoubleCosetMass.mass_eq_of_mass_mul_eq m0 _ (U 0) _ A hΓ (hUA 0) (fun h hh => kA h ((gJ h).1 hh)) (fun g hg => hUf 0 N g hN hg) hSt _ _ hF ?_
    (fun g hg => if_neg fun h => hg h.1) (fun g hg => if_neg fun h => hg h.1) fun e e1 e2 => ?_
  · intro g u hu h hh
    replace hh := (gJ h).1 hh
    replace hu := (U0 u).1 hu
    refine if_ctx_congr (cc _ g h hu hh) (fun hg => ?_) fun _ => rfl
    rw [Pi.mul_apply, Pi.mul_apply, kk _ g h hu hg.1 hh, Wr h hh, hw.1 u g hu hg.1]
    have := p0 u
    field_simp
  have top : cut d (κ * φ) = cut d (κ * RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (k + 1) k K) W) := by
    funext g
    refine if_ctx_congr Iff.rfl (fun hg => ?_) fun _ => rfl
    rw [Pi.mul_apply, Pi.mul_apply, (hw.2.2 g hg.1).2]
    congr 1
    refine finsum_congr fun c => ?_
    rw [finsum_eq_if]
    exact if_congr (isMirabolicMatrix_iff_mem_partialUnipotentSubgroup _) rfl rfl
  rw [top]
  suffices ∀ j, j ≤ k → ms (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup (k + 1) N) (e * cut d (κ * RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (k + 1) j K) W)) = _ from this k le_rfl
  intro j
  induction j with
  | zero => intro _; rw [show RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (k + 1) 0 K) W = W from funext (restrictedWhittakerSum_zero_step W Wl)]
  | succ j ih =>
  intro hj
  rw [← ih (by omega)]
  let p : GL (Fin (k + 1)) K → Prop := fun x => x ∈ PartialUnipotentSubgroup (k + 1) (j + 1) K ∧ x ∉ PartialUnipotentSubgroup (k + 1) j K
  have F1 := (m0 _ Om _ _ e _ e1).2.1 (iv _ (bi j))
  have F2 := (m0 _ Om _ _ e _ e1).2.1 (iv p fun x a ha b hb => and_congr (bi _ x a ha b hb) (bi _ x a ha b hb).not)
  have sp : e * cut d (κ * RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (k + 1) (j + 1) K) W) =
      e * cut d (κ * RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (k + 1) j K) W) + e * cut d (κ * RestrictedWhittakerSum p W) := by
    rw [← mul_add]
    congr 1
    funext g
    simp only [cut, Pi.add_apply, Pi.mul_apply]
    split_ifs with hg
    swap
    · simp
    rw [← mul_add]
    congr 1
    unfold RestrictedWhittakerSum
    rw [← finsum_add_distrib (fin _ j (by omega) (fun _ h => h) g hg.1) (fin p _ hj (fun _ h => h.1) g hg.1)]
    refine finsum_congr fun c => ?_
    by_cases h : Quotient.out c ∈ PartialUnipotentSubgroup (k + 1) j K
    · simp [p, h, partialUnipotentSubgroup_mono (Nat.le_succ j) h]
    · simp [p, h]
  rw [sp, ((m0 _ Om _ _ _ _ F1).1 F2).2, add_eq_left]
  have up : ∀ x ∈ PartialUnipotentSubgroup (k + 1) (j + 1) K, ∀ u ∈ U (j + 1), Up (cst x * u * (cst x)⁻¹ : Fam ka K (k + 1)) := fun x hx u hu =>
    ⟨(hA _).1 (mul_mem (mul_mem (cA x) (hUA _ hu)) (inv_mem (cA x))), fun V a b h =>
      conj_mem_partialUnipotentSubgroup_zero hx (fun a b _ => ((hU _ u).1 hu).1.2 V a b) (((hU _ u).1 hu).2 V) a b (Nat.zero_le _) h⟩
  refine DoubleCosetMass.mass_eq_zero_of_nontrivial_characters m0 lv ob _ (U (j + 1)) _ A (hΓ.trans (hUA 0)) (hUA _) (fun u hu γ hγ => hUn _ u hu γ ((U0 γ).1 (hΓ hγ)))
    (fun g hg => hUf _ N g hN hg) hSt hCm _ F2 (fun g hg => mul_eq_zero_of_right _ (if_neg fun h => hg h.1))
    (fun (c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K) u => psN om ψ (cst (Quotient.out c)⁻¹ * u * (cst (Quotient.out c)⁻¹)⁻¹) / psN om ψ u) fun g hg => ?_
  have hf := fin p _ hj (fun _ h => h.1) g hg
  have pp : ∀ x, p x → x ∈ PartialUnipotentSubgroup (k + 1) (j + 1) K ∧ x ∉ PartialUnipotentSubgroup (k + 1) j K := fun _ h => h
  clear_value p
  refine ⟨hf.toFinset, fun c => e g * cut d κ g * if p (Quotient.out c) then W (cst (Quotient.out c)⁻¹ * g) else 0, fun c hc => ?_, fun u hu => ?_⟩
  · have hp := pp _ (ite_ne_right_iff.1 (hf.mem_toFinset.1 hc)).1
    refine ⟨fun u hu v hv => ?_, ?_⟩
    · rw [div_mul_div_comm, ← nm _ _ ((hU _ u).1 hu).1 ((hU _ v).1 hv).1, ← nm _ _ (up _ (inv_mem hp.1) u hu) (up _ (inv_mem hp.1) v hv)]
      congr 2; group
    · obtain ⟨u, hu, q⟩ := exists_uc_psN_conj_ne_of_not_mem V y hy hj (inv_mem hp.1) (fun h => hp.2 (inv_mem_iff.1 h))
      exact ⟨u, (hU _ u).2 hu, fun h => q ((div_eq_one_iff_eq (p0 u)).1 h)⟩
  · have hu' := ((hU _ u).1 hu).1
    have t1 := e2 g u ((U0 u).2 hu') 1 (one_mem _)
    have t2 := kk u g 1 hu' hg k1
    have t3 := cc u g 1 hu' k1
    rw [mul_one] at t1 t2 t3
    have t4 : RestrictedWhittakerSum p W (u * g) = ∑ c ∈ hf.toFinset, (if p (Quotient.out c) then W (cst (Quotient.out c)⁻¹ * g) else 0) *
        psN om ψ (cst (Quotient.out c)⁻¹ * u * (cst (Quotient.out c)⁻¹)⁻¹) := by
      refine Eq.trans ?_ (finsum_eq_sum_of_support_subset _ (fun c hc => hf.mem_toFinset.2 (left_ne_zero_of_mul hc)))
      refine finsum_congr fun c => ?_
      split_ifs with hp
      · rw [mul_comm (W _), ← hw.1 _ _ (up _ (inv_mem (pp _ hp).1) u hu) (mul_mem (cA _) hg : _ ∈ A)]
        congr 1; group
      · simp
    simp only [cut, Pi.mul_apply, t1, t2, t3, t4]
    by_cases hd : IsAdelicFamily g ∧ IsDeg g d
    · simp only [if_pos hd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    · simp [if_neg hd]
end PadicSections.G.FunctionFieldLanglands.B2
