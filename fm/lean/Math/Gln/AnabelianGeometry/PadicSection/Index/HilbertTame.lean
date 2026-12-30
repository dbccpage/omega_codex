import Gln.AnabelianGeometry.PadicSection.Index.TameCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProductNonvanishing.HilbertNinety

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index

variable {p : ℕ} [Fact p.Prime]

namespace Tame
variable {l : ℕ} [Fact l.Prime] {Γ : Subgroup (AbsGalois p)} {ψ : AddChar (ZMod l) (PadicAlgCl p)}
  {a b : Γ → ZMod l}

theorem card_le_of_dependent {A : Type} [AddCommGroup A] (hl : ∀ x : A, l • x = 0)
    (h : ∀ x y : A, ∃ i j : ℤ, IsCoprime i j ∧ i • x = j • y) : Finite A ∧ Nat.card A ≤ l := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) A) := ⟨AddCommGroup.zmodModule hl⟩
  obtain ⟨x, hx⟩ : ∃ x : A, Function.Surjective fun c : ZMod l => c • x := by
    rcases subsingleton_or_nontrivial A with _ | _
    · exact ⟨0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    refine ⟨x, fun y => ?_⟩
    obtain ⟨i, j, hij, e⟩ := h x y
    rw [← Int.cast_smul_eq_zsmul (ZMod l), ← Int.cast_smul_eq_zsmul (ZMod l)] at e
    have hj : (j : ZMod l) ≠ 0 := fun hj => by
      have hi : (i : ZMod l) = 0 := by simpa [hj, hx] using e
      simpa [hi, hj] using hij.intCast (R := ZMod l)
    exact ⟨(j : ZMod l)⁻¹ * i, (mul_smul _ _ _).trans (by rw [e, inv_smul_smul₀ hj])⟩
  exact ⟨.of_surjective _ hx, by simpa using Nat.card_le_card_of_surjective _ hx⟩

theorem character_pow (ha : IsCharacter a) (σ : Γ) (n : ℕ) : a (σ ^ n) = n * a σ := by
  induction n with
  | zero => simpa using ha.2 1 1
  | succ n ih => rw [pow_succ, ha.2, ih, Nat.cast_succ, add_one_mul]

theorem character_conj (ha : IsCharacter a) (g σ : Γ) : a (g⁻¹ * (σ * g)) = a σ := by
  have h := ha.2 g (g⁻¹ * (σ * g))
  rw [mul_inv_cancel_left, ha.2 σ g] at h
  linear_combination -h

theorem isCoboundary_swap (hfix : ∀ (σ : Γ) x, σ.1 (ψ x) = ψ x) (ha : IsCharacter a)
    (hb : IsCharacter b) (h : IsCoboundary Γ fun σ τ => ψ (a σ * b τ)) :
    IsCoboundary Γ fun σ τ => ψ (b σ * a τ) := by
  obtain ⟨t, ht, h0, h⟩ := h
  have hne (x) : ψ x ≠ 0 := (ψ.val_isUnit x).ne_zero
  refine ⟨fun σ => (ψ (a σ * b σ) * t σ)⁻¹, (((ha.1.mul hb.1).comp ψ).mul ht).inv,
    fun σ => inv_ne_zero (mul_ne_zero (hne _) (h0 σ)), fun σ τ => ?_⟩
  simp only [map_inv₀, map_mul, hfix, ha.2, hb.2, add_mul, mul_add, ψ.map_add_eq_mul]
  rw [← mul_inv, mul_mul_mul_comm (ψ (a σ * b σ)) (t σ), ← h, mul_comm (a τ) (b σ)]
  have := hne (b σ * a τ)
  field_simp

variable (hΓ : IsOpen (Γ : Set (AbsGalois p)))
include hΓ

theorem hilbert90_ker (ha : IsCharacter a) {t : Γ → PadicAlgCl p} (ht : IsLocallyConstant t)
    (h0 : ∀ σ, t σ ≠ 0) (h : ∀ σ τ, a σ = 0 → t (σ * τ) = t σ * σ.1 (t τ)) :
    ∃ u ≠ 0, ∀ σ : Γ, a σ = 0 → σ.1 u = t σ * u := by
  let H := (MonoidHom.mk' (fun σ => Multiplicative.ofAdd (a σ)) ha.2).ker.map Γ.subtype
  have hle : H ≤ Γ := Subgroup.map_subtype_le _
  obtain ⟨u, hu, e⟩ := AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing.hilbertNinetyOpenSubgroups_holds p H (hΓ.isOpenMap_subtype_val _ (ha.1.isOpen_fiber 0))
    (t ∘ Subgroup.inclusion hle) (ht.comp_continuous (continuous_inclusion hle)) (fun _ => h0 _)
    (by rintro ⟨_, σ, hσ, rfl⟩ τ; exact h σ (Subgroup.inclusion hle τ) hσ)
  exact ⟨u, hu, fun σ hσ => e ⟨σ, σ, hσ, rfl⟩⟩

theorem exists_fixed_norm_eq (ha : IsCharacter a) (hb : IsCharacter b) {g : Γ} (hg : a g = 1)
    {β : PadicAlgCl p} (hβ : IsRadical ψ b β) (h : IsCoboundary Γ fun σ τ => ψ (a σ * b τ)) :
    ∃ w : PadicAlgCl p, ‖w‖ = ‖β‖ ∧ ∀ σ : Γ, a σ = 0 → σ.1 w = w := by
  obtain ⟨t, ht, h0, h⟩ := h
  have hker (σ τ) (hσ : a σ = 0) : t (σ * τ) = t σ * σ.1 (t τ) := by simpa [hσ] using h σ τ
  obtain ⟨u, hu0, hu⟩ := hilbert90_ker hΓ ha ht h0 hker
  have hone (σ) (hσ : a σ = 0) : ‖t σ‖ = 1 := by
    simpa [norm_map, hu0] using congrArg norm (hu σ hσ)
  let ν : Γ →* ℝ := ⟨⟨fun σ => ‖t σ‖, hone 1 (by simpa using ha.2 1 1)⟩, fun σ τ => by
    simpa [norm_map] using congrArg norm (h σ τ)⟩
  have htg : ‖t g‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne l)).1
    ((ν.map_pow g l).symm.trans (hone _ (by simp [character_pow ha])))
  refine ⟨t g * u * β / g.1 u, by simp [htg, norm_map, hu0], fun σ hσ => ?_⟩
  have e₁ : σ.1 (g.1 u) = g.1 (t (g⁻¹ * (σ * g))) * g.1 u := by
    simpa using congrArg g.1 (hu _ ((character_conj ha g σ).trans hσ))
  have e₂ := h g (g⁻¹ * (σ * g))
  simp only [hg, one_mul, character_conj hb, mul_inv_cancel_left, hker σ g hσ] at e₂
  rw [map_div₀, div_eq_div_iff (by simpa using hu0) (by simpa using hu0), map_mul, map_mul, hβ,
    hu σ hσ, e₁]
  linear_combination u * β * g.1 u * e₂

variable (hfix : ∀ (σ : Γ) x, σ.1 (ψ x) = ψ x)
include hfix

theorem exists_isRadical (ha : IsCharacter a) : ∃ α ≠ 0, IsRadical ψ a α :=
  AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing.hilbertNinetyOpenSubgroups_holds p Γ hΓ (fun σ => ψ (a σ)) (ha.1.comp ψ) (fun _ => (ψ.val_isUnit _).ne_zero)
    fun σ τ => by rw [ha.2, hfix, ψ.map_add_eq_mul]

variable (hp : l ≠ p) (hψ : ψ.IsPrimitive)
include hp hψ

theorem mem_unramified (ha : IsCharacter a) (hb : IsCharacter b) (hu : a ∈ unramified Γ ψ)
    (h0 : a ≠ 0) (h : IsCoboundary Γ fun σ τ => ψ (a σ * b τ)) : b ∈ unramified Γ ψ := by
  obtain ⟨σ, hσ⟩ : ∃ σ, a σ ≠ 0 := Function.ne_iff.1 h0
  have hs : Function.Surjective a := fun x => ⟨σ ^ (x / a σ).val, by simp [character_pow ha, hσ]⟩
  obtain ⟨β, hβ0, hβ⟩ := exists_isRadical hΓ hfix hb
  obtain ⟨w, hwβ, hw⟩ := exists_fixed_norm_eq hΓ ha hb (hs 1).choose_spec hβ h
  obtain ⟨n, α, hαw, hα⟩ := exists_isRadical_norm_eq hp hψ hfix ha hs hw
  rw [← sub_add_cancel b (n • a)]
  exact add_mem ⟨β / α, by simp [hαw, hwβ, hβ0], hβ.div hα⟩ (zsmul_mem hu n)

theorem card_mul_index_mem {Z Z' : AddSubgroup (Γ → ZMod l)} (hZ : ∀ a ∈ Z, IsCharacter a)
    (hZ' : ∀ b ∈ Z', IsCharacter b)
    (h : ∀ a ∈ Z, ∀ b ∈ Z', IsCoboundary Γ fun σ τ => ψ (a σ * b τ)) :
    Nat.card ((unramified Γ ψ).addSubgroupOf Z) * ((unramified Γ ψ).addSubgroupOf Z').index ∈
      Set.Ioc 0 l := by
  set U := (unramified Γ ψ).addSubgroupOf Z
  set U' := (unramified Γ ψ).addSubgroupOf Z'
  have hl (c : Γ → ZMod l) : l • c = 0 := by ext; simp
  rcases U.bot_or_exists_ne_zero with hU | ⟨a, ha, h0⟩
  · obtain ⟨_, hc⟩ := card_le_of_dependent (l := l) (A := Z' ⧸ U')
      (QuotientAddGroup.forall_mk.2 fun c => by
        rw [← QuotientAddGroup.mk_nsmul, show l • c = 0 from Subtype.ext (hl c)]; rfl)
      (QuotientAddGroup.forall_mk.2 fun b => QuotientAddGroup.forall_mk.2 fun c => by
        obtain ⟨β, hβ0, hβ⟩ := exists_isRadical hΓ hfix (hZ' b b.2)
        obtain ⟨γ, hγ0, hγ⟩ := exists_isRadical hΓ hfix (hZ' c c.2)
        obtain ⟨i, j, hij, e⟩ := hβ.exists_isCoprime hγ hβ0 hγ0
        exact ⟨i, j, hij, (QuotientAddGroup.eq_iff_sub_mem (x := i • b) (y := j • c)).2 e⟩)
    rw [hU, AddSubgroup.card_bot, one_mul]
    exact ⟨Nat.card_pos (α := Z' ⧸ U'), hc⟩
  · have hU' : U' = ⊤ := AddSubgroup.addSubgroupOf_eq_top.2 fun b hb =>
      mem_unramified hΓ hfix hp hψ (hZ a a.2) (hZ' b hb) ha (by simpa using h0) (h a a.2 b hb)
    obtain ⟨_, hc⟩ := card_le_of_dependent (l := l) (A := U)
      (fun c => Subtype.ext (Subtype.ext (hl c))) fun b c => by
        obtain ⟨i, j, hij, e⟩ := exists_isCoprime_of_unramified hp hψ b.2 c.2
        exact ⟨i, j, hij, Subtype.ext (Subtype.ext e)⟩
    rw [hU', AddSubgroup.index_top, mul_one]
    exact ⟨Nat.card_pos, hc⟩

end Tame

theorem hilbertSymbolBound_of_ne {l : ℕ} (hl : l.Prime) (hp : l ≠ p) :
    HilbertSymbolBound p l := by
  intro Γ ζ Z Z' hΓ hζ hfix hZ hZ' h
  have := Fact.mk hl
  let ψ := AddChar.zmodChar l hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root l hζ
  replace hfix (σ : Γ) (x) : σ.1 (ψ x) = ψ x := by rw [AddChar.zmodChar_apply, map_pow, hfix _ σ.2]
  obtain ⟨h₁, h₂⟩ := Tame.card_mul_index_mem hΓ hfix hp hψ hZ hZ' h
  obtain ⟨h₃, h₄⟩ := Tame.card_mul_index_mem hΓ hfix hp hψ hZ' hZ fun b hb a ha =>
    Tame.isCoboundary_swap hfix (hZ a ha) (hZ' b hb) (h a ha b hb)
  obtain ⟨h0, hle⟩ : 0 < Nat.card Z * Nat.card Z' ∧ Nat.card Z * Nat.card Z' ≤ l ^ 2 := by
    rw [← ((Tame.unramified Γ ψ).addSubgroupOf Z).card_mul_index,
      ← ((Tame.unramified Γ ψ).addSubgroupOf Z').card_mul_index]
    exact ⟨by linarith [Nat.mul_pos h₁ h₃], by linarith [Nat.mul_le_mul h₂ h₄]⟩
  exact ⟨Nat.finite_of_card_ne_zero (left_ne_zero_of_mul h0.ne'),
    Nat.finite_of_card_ne_zero (right_ne_zero_of_mul h0.ne'), by simpa [wildDegree, hp] using hle⟩

end MainClauses.AnabelianReciprocity.PadicSection.Index
