import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.FiniteRingModels

noncomputable section

namespace ArtinSoluble.Lines
open DiscreteCohomology Dual

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {q : Marked p} {M C : Type} [AddCommGroup M] [AddCommGroup C]
  {σ : Representation ℤ K.toSubgroup M} {h h' : K.toSubgroup → M}

theorem cocycle_eq_zero_of_isDeep (hq : q.IsDeep K) (a : h ∈ Z1 σ q.w.D) (h1 : h (inK K q.τ) = 0) (h2 : h (inK K q.φ) = 0)
    (g : K.toSubgroup) (hg : ↑g ∈ q.w.D) : h g = 0 := by
  obtain ⟨U, hU⟩ := a.1
  let H : Subgroup K.toSubgroup :=
    { carrier := {g | ↑g ∈ q.w.D ∧ h g = 0}
      one_mem' := ⟨one_mem _, Z1.map_one a⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, by simp [a.2 _ _ x.1 y.1, x.2, y.2]⟩
      inv_mem' := fun {g} x => ⟨inv_mem x.1, by simpa [Z1.map_one a, x.2] using (a.2 g⁻¹ g (inv_mem x.1) x.1).symm⟩ }
  have := hq.D_le (H := H.map K.toSubgroup.subtype ⊔ U.toSubgroup)
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right U.isOpen))
    (Subgroup.mem_sup_left ⟨_, ⟨τ_mem_D hq, h1⟩, coe_τ hq⟩) (Subgroup.mem_sup_left ⟨_, ⟨φ_mem_D hq, h2⟩, coe_φ hq⟩) ⟨hg, g.2⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, u, hu, e⟩ := Subgroup.mem_sup_of_normal_right.1 this
  rw [← hx.2, ← hU x (x⁻¹ * g) hx.1 (mul_mem (inv_mem hx.1) hg) (by simp [← e]; exact hu), mul_inv_cancel_left]

theorem cocycle_ext_of_isDeep (hq : q.IsDeep K) (a : h ∈ Z1 σ q.w.D) (a' : h' ∈ Z1 σ q.w.D) (h1 : h (inK K q.τ) = h' (inK K q.τ))
    (h2 : h (inK K q.φ) = h' (inK K q.φ)) (g : K.toSubgroup) (hg : ↑g ∈ q.w.D) : h g = h' g :=
  sub_eq_zero.1 (cocycle_eq_zero_of_isDeep hq (sub_mem a a') (sub_eq_zero.2 h1) (sub_eq_zero.2 h2) g hg)

variable (σ q) in
def kos : M × M →+ M :=
  (-(σ (inK K q.φ) - 1).toAddMonoidHom).coprod (σ (inK K q.τ) - 1).toAddMonoidHom

theorem mem_kos {x : M × M} : x ∈ (kos q σ).ker ↔ σ (inK K q.φ) x.1 - x.1 = σ (inK K q.τ) x.2 - x.2 := neg_add_eq_zero

theorem cocycle_mem_ker_koszul (hq : q.IsDeep K) (a : h ∈ Z1 σ q.w.D) : (h (inK K q.τ), h (inK K q.φ)) ∈ (kos q σ).ker := by
  have := congrArg h (commute hq).eq
  rw [a.2 _ _ (τ_mem_D hq) (φ_mem_D hq), a.2 _ _ (φ_mem_D hq) (τ_mem_D hq)] at this
  rw [mem_kos]
  linear_combination (norm := abel) -this

variable (σ) in
def kos₀ (hq : q.IsDeep K) : M →+ (kos q σ).ker :=
  ((σ (inK K q.τ) - 1).toAddMonoidHom.prod (σ (inK K q.φ) - 1).toAddMonoidHom).codRestrict _ fun x =>
    mem_kos.2 (LinearMap.congr_fun ((((commute hq).map σ).sub_left (.one_left _)).sub_right (.one_right _)).symm.eq x)

variable {σ' : Representation ℤ K.toSubgroup (M →+ C)} {N : ℕ}

theorem kos_surj (hC : FinModel.Dualises C N) (hN : ∀ m : M, N • m = 0) (hB : IsDual σ σ' .eval) (hq : q.IsDeep K) :
    Nat.card (kos q σ).ker ≤ Nat.card M * Nat.card (Z0 σ' q.w.D) ∧
      ∀ x : (kos q σ).ker, ∃ h ∈ Z1 σ q.w.D, h (inK K q.τ) = x.1.1 ∧ h (inK K q.φ) = x.1.2 := by
  have := hB.left.finite
  have := hB.right.finite
  have fix : ∀ (f : M →+ C) (g : K.toSubgroup), ↑g ∈ q.w.D → (∀ x, f (σ g x) = f x) → σ' g f - f = 0 := fun f g hg e => by
    rw [sub_eq_zero]; ext x
    have := hB.equiv g (σ g⁻¹ x) f
    rw [mem_epsKer.1 (hq.deep.2 ⟨hg, g.2⟩), Units.val_one, pmul_one hB.tors] at this
    simpa [← e (σ g⁻¹ x)] using this
  have le : Nat.card (kos q σ).ker ≤ Nat.card M * Nat.card (Z0 σ' q.w.D) := by
    have e := (kos q σ).ker.card_mul_index
    rw [AddSubgroup.index_ker, Nat.card_prod] at e
    nth_rw 2 [← hC.card_ann hN (kos q σ).range] at e
    rw [← mul_assoc] at e
    rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos e]
    refine Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective (fun f => ⟨f.1, fun g hg => sub_eq_zero.1 ?_⟩)
      fun _ _ e => Subtype.ext (congrArg (·.1) e))
    refine cocycle_eq_zero_of_isDeep (h := fun g => σ' g f - f) hq (B1_le_Z1 hB.right.smooth ⟨f, fun _ _ => rfl⟩)
      (fix _ _ (τ_mem_D hq) fun x => ?_) (fix _ _ (φ_mem_D hq) fun x => ?_) g hg <;> rw [← sub_eq_zero, ← map_sub]
    exacts [f.2 ⟨(0, x), by simp [kos]⟩, f.2 ⟨(-x, 0), by simp [kos, neg_add_eq_sub]⟩]
  refine ⟨le, fun x => ?_⟩
  have e := card_Z1_local_euler_characteristic hB q.w
  rw [pDeg, if_neg hq.moving.not_mem_pPlaces, pow_one] at e
  obtain ⟨h, rfl⟩ := (Function.Injective.bijective_of_nat_card_le
    (f := fun h : {h // h ∈ Z1 σ q.w.D ∧ ∀ g : K.toSubgroup, (g : 𝔾 p) ∉ q.w.D → h g = 0} =>
      (⟨_, cocycle_mem_ker_koszul hq h.2.1⟩ : (kos q σ).ker)) (fun h h' e => by
    ext g
    by_cases hg : ↑g ∈ q.w.D
    · exact cocycle_ext_of_isDeep hq h.2.1 h'.2.1 (congrArg (·.1.1) e) (congrArg (·.1.2) e) g hg
    · rw [h.2.2 g hg, h'.2.2 g hg]) (le.trans e.ge)).2 x
  exact ⟨h, h.2.1, rfl, rfl⟩

theorem exists_kosPair (hC : FinModel.Dualises C N) (hN : ∀ m : M, N • m = 0) (hB : IsDual σ σ' .eval) (hq : q.IsDeep K) :
    ∃ P : Z1 σ' q.w.D →+ (kos q σ).ker →+ C, (∀ k, P k = 0 → k.1 ∈ B1 σ' q.w.D) ∧
      ∀ x : (kos q σ).ker, ∃ h ∈ Z1 σ q.w.D, h (inK K q.τ) = x.1.1 ∧ h (inK K q.φ) = x.1.2 ∧ ∀ k, P k x = pair q.w .eval h k.1 := by
  choose c hc h1 h2 using (kos_surj hC hN hB hq).2
  have key : ∀ (k : Z1 σ' q.w.D) (x : (kos q σ).ker), ∀ h ∈ Z1 σ q.w.D, x.1.1 = h (inK K q.τ) → x.1.2 = h (inK K q.φ) →
      pair q.w .eval (c x) k.1 = pair q.w .eval h k.1 := fun k x h a e1 e2 =>
    pair_map hB.1 a k.2 hB.tors (.id _) _ _ _ fun g _ hg _ => by
      rw [cocycle_ext_of_isDeep hq (hc x) a ((h1 x).trans e1) ((h2 x).trans e2) g hg]; rfl
  refine ⟨.mk' (fun k => .mk' (fun x => pair q.w .eval (c x) k.1) fun x y => ?_)
    fun k k' => AddMonoidHom.ext fun x => pair_add_right hB.1 (hc x) k.2 k'.2,
    fun k e => mem_B1_of_pair hB.flip k.2 fun h a => ?_, fun x => ⟨c x, hc x, h1 x, h2 x, fun _ => rfl⟩⟩
  · rw [key k (x + y) _ (add_mem (hc x) (hc y)) (by simp [h1]) (by simp [h2]), pair_add_left hB.1 (hc x) (hc y) k.2]
  · rw [pair_flip hB.1 a k.2, neg_eq_zero, ← key k ⟨_, cocycle_mem_ker_koszul hq a⟩ h a rfl rfl]
    exact DFunLike.congr_fun e _

end ArtinSoluble.Lines
