import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem basis_sep {X : Type} : ∀ (h : ℕ) (E : Type) [AddCommGroup E] [Module (ZMod p) E]
    [FiniteDimensional (ZMod p) E] (ι : E →ₗ[ZMod p] (X → ZMod p)), Function.Injective ι →
    Module.finrank (ZMod p) E = h → ∃ u : Fin h → X, ∀ l : E, (∀ j, ι l (u j) = 0) → l = 0 := by
  intro h
  induction h with
  | zero =>
    intro E _ _ _ ι _ hE
    refine ⟨Fin.elim0, fun l _ => ?_⟩
    have := Module.finrank_zero_iff.1 hE
    exact Subsingleton.elim _ _
  | succ h ih =>
    intro E _ _ _ ι hι hE
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
    obtain ⟨l0, hl0⟩ := exists_ne (0 : E)
    have h1 : ι l0 ≠ 0 := fun h => hl0 (hι (by rw [h, map_zero]))
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h1
    let φ : Module.Dual (ZMod p) E := (LinearMap.proj z).comp ι
    have hφ : φ ≠ 0 := fun h => hz (LinearMap.congr_fun h l0)
    have hk : Module.finrank (ZMod p) (LinearMap.ker φ) = h := by
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
      omega
    obtain ⟨u, hu⟩ := ih (LinearMap.ker φ) (ι.comp (LinearMap.ker φ).subtype)
      (hι.comp Subtype.val_injective) hk
    refine ⟨Fin.cons z u, fun l hl => ?_⟩
    have hl0 : l ∈ LinearMap.ker φ := hl 0
    have := hu ⟨l, hl0⟩ (fun j => hl j.succ)
    exact congrArg Subtype.val this

def basis_ev {X ι : Type} (H : Submodule (ZMod p) (X → ZMod p)) (a : ι → X) :
    H →ₗ[ZMod p] (ι → ZMod p) :=
  (LinearMap.funLeft (ZMod p) (ZMod p) a).domRestrict H

theorem basis_ev_apply {X ι : Type} (H : Submodule (ZMod p) (X → ZMod p)) (a : ι → X) (l : H) (j : ι) :
    basis_ev p H a l j = (l : X → ZMod p) (a j) := rfl

theorem basis_ev_inj {X ι : Type} (H : Submodule (ZMod p) (X → ZMod p)) (a : ι → X)
    (h0 : ∀ l ∈ H, (∀ j, l (a j) = 0) → l = 0) : Function.Injective (basis_ev p H a) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro l hl
  exact Subtype.ext (h0 l l.2 fun j => congrFun hl j)

theorem basis_fin_le {X ι : Type} [Fintype ι] (H : Submodule (ZMod p) (X → ZMod p)) (a : ι → X)
    (h0 : ∀ l ∈ H, (∀ j, l (a j) = 0) → l = 0) :
    FiniteDimensional (ZMod p) H ∧ Module.finrank (ZMod p) H ≤ Fintype.card ι := by
  have hi := basis_ev_inj p H a h0
  refine ⟨FiniteDimensional.of_injective _ hi, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_fintype_fun_eq_card] at this

theorem basis_fin_eq {X ι : Type} [Fintype ι] (H : Submodule (ZMod p) (X → ZMod p)) (a : ι → X)
    (h0 : ∀ l ∈ H, (∀ j, l (a j) = 0) → l = 0) (h1 : ∀ α : ι → ZMod p, ∃ l ∈ H, ∀ j, l (a j) = α j) :
    Module.finrank (ZMod p) H = Fintype.card ι := by
  have hi := basis_ev_inj p H a h0
  have hs : Function.Surjective (basis_ev p H a) := by
    intro α
    obtain ⟨l, hl, h⟩ := h1 α
    exact ⟨⟨l, hl⟩, funext h⟩
  rw [(LinearEquiv.ofBijective _ ⟨hi, hs⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem alpha_lin {HV HW : Type} [AddCommGroup HV] [Module (ZMod p) HV]
    [FiniteDimensional (ZMod p) HV] [AddCommGroup HW] [Module (ZMod p) HW]
    [FiniteDimensional (ZMod p) HW] (R m : ℕ) (hHV : Module.finrank (ZMod p) HV = R)
    (hHW : Module.finrank (ZMod p) HW ≤ 2 * R)
    (ev : HV →ₗ[ZMod p] (Fin (m + 1) → ZMod p)) (Ψ1 Ψ2 : HW →ₗ[ZMod p] HV)
    (Ψ3 : HW →ₗ[ZMod p] (Fin (m + 1) → ZMod p)) (hsum : ∀ l, ∑ e, ev l e = 0)
    (hon : ∀ (l1 l2 : HV) (κ : Fin (m + 1) → ZMod p), ev l1 = ev l2 → ∃ h c, Ψ1 h = l1 ∧ Ψ2 h = l2 ∧ ∀ e, Ψ3 h e = κ e - c) :
    (∀ ξ : Fin (m + 1) → ZMod p, ∑ e, ξ e = 0 → ∃ l, ev l = ξ) ∧
      ∀ h, Ψ1 h = 0 → Ψ2 h = 0 → Ψ3 h = 0 → h = 0 := by
  let Y := HV × HV × (Fin (m + 1) → ZMod p)
  let Θ : Y →ₗ[ZMod p] (Fin (m + 1) → ZMod p) :=
    ev.comp (LinearMap.fst _ _ _) - ev.comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  let w : Y := (0, 0, fun _ => 1)
  let Ψ : HW × ZMod p →ₗ[ZMod p] Y :=
    (Ψ1.prod (Ψ2.prod Ψ3)).coprod (LinearMap.toSpanSingleton (ZMod p) Y w)
  let σ : Module.Dual (ZMod p) (Fin (m + 1) → ZMod p) :=
    { toFun := fun ξ => ∑ e, ξ e
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum] }
  have hσ : σ ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (Pi.single 0 1)
    simp [σ] at this
  have hΨ : ∀ h c, Ψ (h, c) = (Ψ1 h, Ψ2 h, fun e => Ψ3 h e + c) := by
    intro h c
    have h0 : Ψ (h, c) = (Ψ1 h, Ψ2 h, Ψ3 h) + c • w := rfl
    rw [h0]
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun e => ?_))
    · show Ψ1 h + c • (0 : HV) = Ψ1 h
      simp
    · show Ψ2 h + c • (0 : HV) = Ψ2 h
      simp
    · show Ψ3 h e + c • (1 : ZMod p) = Ψ3 h e + c
      simp
  have e1 := LinearMap.finrank_range_add_finrank_ker Θ
  have e2 : Module.finrank (ZMod p) Y = R + (R + (m + 1)) := by
    simp only [Y, Module.finrank_prod, hHV, Module.finrank_fin_fun]
  have e3 := LinearMap.finrank_range_add_finrank_ker Ψ
  have e4 : Module.finrank (ZMod p) (HW × ZMod p) = Module.finrank (ZMod p) HW + 1 := by
    simp only [Module.finrank_prod, Module.finrank_self]
  have e5 : Module.finrank (ZMod p) (LinearMap.ker Θ) ≤ Module.finrank (ZMod p) (LinearMap.range Ψ) := by
    apply Submodule.finrank_mono
    rintro ⟨l1, l2, κ⟩ h
    have h' : ev l1 = ev l2 := sub_eq_zero.1 h
    obtain ⟨h, c, h1, h2, h3⟩ := hon l1 l2 κ h'
    refine ⟨(h, c), ?_⟩
    rw [hΨ, h1, h2]
    congr 2
    funext e
    rw [h3]; ring
  have e6 : Module.finrank (ZMod p) (LinearMap.range Θ) ≤ Module.finrank (ZMod p) (LinearMap.range ev) := by
    apply Submodule.finrank_mono
    rintro _ ⟨⟨l1, l2, κ⟩, rfl⟩
    exact ⟨l1 - l2, map_sub ev l1 l2⟩
  have hle : LinearMap.range ev ≤ LinearMap.ker σ := by
    rintro _ ⟨l, rfl⟩
    exact hsum l
  have e7 := Submodule.finrank_mono hle
  have e8 := Module.Dual.finrank_ker_add_one_of_ne_zero hσ
  rw [Module.finrank_fin_fun] at e8
  have e9 : Module.finrank (ZMod p) (LinearMap.ker σ) ≤ Module.finrank (ZMod p) (LinearMap.range ev) := by
    omega
  have e10 : Module.finrank (ZMod p) (LinearMap.ker Ψ) = 0 := by omega
  constructor
  · intro ξ hξ
    have : LinearMap.range ev = LinearMap.ker σ := Submodule.eq_of_le_of_finrank_le hle e9
    have h2 : ξ ∈ LinearMap.range ev := by rw [this]; exact hξ
    exact h2
  · intro h h1 h2 h3
    have hb : LinearMap.ker Ψ = ⊥ := Submodule.finrank_eq_zero.1 e10
    have hm : (h, (0 : ZMod p)) ∈ LinearMap.ker Ψ := by
      rw [LinearMap.mem_ker, hΨ, h1, h2, h3]
      simp only [Pi.zero_apply, add_zero]
      rfl
    rw [hb, Submodule.mem_bot] at hm
    exact congrArg Prod.fst hm

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis
