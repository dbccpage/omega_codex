import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.NormaliserCosets

open Filter Topology Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique
open FullP CosetP
namespace CyclicP
theorem identityComponent_eq_ker {G Γ : Cpt} [TotallyDisconnectedSpace Γ] {γ : G →ₜ* Γ} (o : Over γ) : G0 G = componentMapKernel γ := by
  refine le_antisymm (fun x hx => ?_) fun x hx => o.2.subset_connectedComponent (one_mem _) hx
  have := γ.continuous.image_connectedComponent_subset 1 ⟨x, hx, rfl⟩
  rw [connectedComponent_eq_singleton] at this
  exact Eq.trans this γ.toMonoidHom.map_one

def cj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G) [n : K.Normal] (x : G) : K →ₜ* K :=
  ⟨⟨⟨fun y => ⟨x * y * x⁻¹, n.conj_mem _ y.2 x⟩, Subtype.ext (by simp)⟩, fun a b => Subtype.ext (by simp [mul_assoc])⟩, by fun_prop⟩

variable {G G' Γ : Cpt} [TotallyDisconnectedSpace Γ] {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop} {Φ : Subgroup (G × G')}
theorem adjust (h24 : St_inner) (h33 : St_full) [IsLie G] (hS : Strong γ γ' S) (h : Graph γ γ' S Φ) {x x'} (e : γ x = γ' x') :
    ∃ u ∈ componentMapKernel γ, (x * u, x') ∈ Subgroup.normalizer (Φ : Set (G × G')) := by
  obtain ⟨i, φ, hφ⟩ := id h
  have : ConnectedSpace (componentMapKernel γ) := isConnected_iff_connectedSpace.1 hS.1.2
  let c : componentMapKernel γ →ₜ* componentMapKernel γ := (φ.symm : componentMapKernel γ' →ₜ* componentMapKernel γ).comp ((cj _ x').comp (φ : componentMapKernel γ →ₜ* componentMapKernel γ'))
  have hc : ∀ y, ((c y).1, x' * φ y * x'⁻¹) ∈ Φ := fun y => (hφ _).2 ⟨c y, Prod.ext rfl (by simp [c]; rfl)⟩
  obtain ⟨u, hu⟩ := h24.2 (G.sub _ (isClosed_continuousHomKer γ)) ((cj _ x⁻¹).comp c) fun y => by
    obtain ⟨v, hv, ev⟩ := (h33 G' G Γ γ' γ _ (symm hS)).2.1 _ _ _ (hS.2.2.1.conj _ _ x x' (i _ ((hφ _).2 ⟨y, rfl⟩)) e) (i _ (hc y))
    refine isConj_iff.2 ⟨cj _ x⁻¹ ⟨v, hv⟩, Subtype.ext ?_⟩
    show x⁻¹ * v * x⁻¹⁻¹ * y * (x⁻¹ * v * x⁻¹⁻¹)⁻¹ = x⁻¹ * (c y).1 * x⁻¹⁻¹
    rw [show (c y).1 = _ from ev]; group
  refine ⟨u.1, u.2, norm_of h fun p hp => ?_⟩
  obtain ⟨y, rfl⟩ := (hφ p).1 hp
  have : x⁻¹ * (c y).1 * x⁻¹⁻¹ = u * y * u.1⁻¹ := congrArg Subtype.val (hu y)
  convert hc y using 1
  refine Prod.ext ?_ rfl
  show x * u * y * (x * u)⁻¹ = c y
  calc _ = x * (u * y * u.1⁻¹) * x⁻¹ := by group
    _ = _ := by rw [← this]; group
end CyclicP
open CyclicP

theorem s_cyclic (h24 : St_inner) (h29 : St_cliff) (h32 : St_rig) (h33 : St_full) (h34 : St_coset) : St_cyclic := by
  intro G G' Γ _ γ γ' S hS _ _ fin cyc Φ h
  obtain ⟨o, o', a, b⟩ := id hS
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Γ)
  obtain ⟨g₀, rfl⟩ := o.1 σ
  have m0 : 0 < Nat.card Γ := Nat.card_pos
  have := h32 G g₀ (Nat.card Γ)
  rw [identityComponent_eq_ker o] at this
  obtain ⟨x, t, hx, xm, sh, rig⟩ := this (sup_top _ fun z => hσ _) m0 (by rw [mem_continuousHomKer_iff, map_pow, pow_card_eq_one'])
  generalize Nat.card Γ = m at m0 xm
  have ex : γ g₀ = γ x := by rwa [mem_continuousHomKer_iff, map_mul, map_inv, inv_mul_eq_one] at hx
  have cj1 : ∀ {g g' y}, S g g' → y ∈ componentMapKernel γ' → S g (y * g' * y⁻¹) := fun {g g' y} s hy => by
    simpa using a.conj _ _ 1 y s (by rw [map_one, mem_continuousHomKer_iff.1 hy])
  obtain ⟨x', sx, xt⟩ : ∃ x', S x x' ∧ (t.1, x' ^ m) ∈ Φ := by
    obtain ⟨x', sx⟩ := a.total x
    obtain ⟨t', ht⟩ := ex1 h t.2
    obtain ⟨y, hy, e⟩ := (h33 G G' Γ γ γ' S hS).2.1 _ _ _ (xm ▸ a.pow _ _ m sx) (h.1 _ ht)
    exact ⟨_, cj1 sx hy, by rw [conj_pow, ← show t' = _ from e]; exact ht⟩
  have pw : ∀ {x'}, S x x' → ∀ k n : ℕ, S (x ^ k * t.1 ^ n) (x' ^ k * (x' ^ m) ^ n) := fun s k n => by
    simpa only [pow_add, pow_mul, xm] using a.pow _ _ (k + m * n) s
  obtain ⟨u, hu, nu⟩ := adjust h24 h33 hS h (a.same _ _ sx)
  have c1 : Commute (x * u) t.1 := by
    have : (x * u * t.1 * (x * u)⁻¹, x' * x' ^ m * x'⁻¹) ∈ Φ := (Subgroup.mem_normalizer_iff.1 nu _).1 xt
    rw [show x' * x' ^ m * x'⁻¹ = x' ^ m by group] at this
    exact mul_inv_eq_iff_eq_mul.1 (left_unique_of_mem_graph h this xt)
  obtain ⟨y, hy, cy, z⟩ := rig (x * u) (by simpa using hu) c1 fun d k ρ i => by
    obtain ⟨f', c', tw⟩ := twin_top a (isCh_tr_rep ρ)
    have e0 : ∀ g, extendByZero₈ (tr (ρ.comp (incl ⊤))) g = tr ρ g := fun g => extendByZero_of_mem₆ (H := ⊤) _ trivial
    obtain ⟨s, s0, hs⟩ := scalar h29 h (H := ⊤) (H' := ⊤) isClosed_univ isClosed_univ le_top le_top (ρ.comp (incl ⊤))
      ⟨i.1, fun M hM => i.2 M fun g hg => hM ⟨g, trivial⟩ hg⟩ (c'.isCharacterOn_of_isUnitaryCharacter _) (fun p hp => (e0 _).trans (tw _ _ (h.1 p hp))) (pow_mem nu k) trivial trivial
    refine ⟨s⁻¹, fun n => ?_⟩
    have := hs _ (pow_mem xt n)
    rw [e0] at this
    rw [tw _ _ (pw sx k n), eq_inv_mul_iff_mul_eq₀ s0]
    exact this.symm
  obtain ⟨y', yy⟩ := ex1 h hy
  have sw := cj1 sx (mem2 h yy)
  have wt : (t.1, (y' * x' * y'⁻¹) ^ m) ∈ Φ := by
    have : (y * t.1 * y⁻¹, y' * x' ^ m * y'⁻¹) ∈ Φ := mul_mem (mul_mem yy xt) (inv_mem yy)
    rwa [cy.eq, mul_inv_cancel_right, ← conj_pow] at this
  have nw : (x, y' * x' * y'⁻¹) ∈ Subgroup.normalizer (Φ : Set (G × G')) := by
    have nz : (x⁻¹ * (y * (x * u) * y⁻¹), (1 : G')) ∈ Subgroup.normalizer (Φ : Set (G × G')) := norm_of h fun p hp => by
      convert hp using 1
      refine Prod.ext ?_ (by simp)
      exact mul_inv_eq_iff_eq_mul.2 (Subgroup.mem_centralizer_iff.1 z _ (mem1 h hp)).symm
    have ny := Subgroup.le_normalizer yy
    convert mul_mem (mul_mem (mul_mem ny nu) (inv_mem ny)) (inv_mem nz) using 1
    refine Prod.ext ?_ (by simp)
    show x = y * (x * u) * y⁻¹ * (x⁻¹ * (y * (x * u) * y⁻¹))⁻¹
    group
  generalize y' * x' * y'⁻¹ = x' at sw wt nw
  refine ⟨Subgroup.zpowers (x, x') ⊔ Φ, le_sup_right, fun q hq => ?_, fun g => ?_⟩
  · rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ (Subgroup.zpowers_le.2 nw)] at hq
    obtain ⟨_, ⟨k, rfl⟩, p, hp, rfl⟩ := hq
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (b := m) (by omega))
    have wm : (x, x') ^ m ∈ Φ := by rw [Prod.pow_mk, xm]; exact wt
    have := h34 G G' Γ γ γ' S hS fin Φ ((x, x') ^ r) t _ h (norm_iff.2 (pow_mem nw r)) wt sh
      (xm ▸ Commute.pow_pow_self x r m) (pw sw r) _ (mul_mem (zpow_mem wm (k / m)) hp)
    rwa [← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← hr, Int.emod_add_mul_ediv] at this
  · obtain ⟨k, e⟩ := hσ (γ g)
    obtain ⟨v, hv⟩ := ex1 h (x := (x ^ k)⁻¹ * g) (by rw [mem_continuousHomKer_iff, map_mul, map_inv, map_zpow, ← ex, ← e, inv_mul_cancel])
    refine ⟨x' ^ k * v, ?_⟩
    convert Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers (x, x') k) hv using 1
    simp

end GeneralLinearForms.Unique
