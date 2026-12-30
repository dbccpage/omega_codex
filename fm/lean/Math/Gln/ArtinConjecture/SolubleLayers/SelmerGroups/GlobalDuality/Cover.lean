import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.CocycleCount
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.PrincipalIdealTheorem
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃.Glob
open Function
set_option linter.unusedSectionVars false
variable {Γ Δ ι X Y W M N Q M' N' Q' A : Type} [Group Γ] [Group Δ] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup Q'] [AddCommGroup A] {p d n : ℕ} [Fact p.Prime] [Fintype ι]
  {𝓕 : Filter Γ} {D : ι → Subgroup Γ} {ρ : Γ → M →+ M} {σ : Γ → N →+ N} {τ : Γ → Q →+ Q} {ρ' : Γ → M' →+ M'}
  {σ' : Γ → N' →+ N'} {τ' : Γ → Q' →+ Q'} {α : Γ → A →+ A} {i : M →+ N} {π : N →+ Q} {B : M →+ M' →+ A}
  {B₁ : N →+ N' →+ A} {B₂ : Q →+ Q' →+ A}

variable (p 𝓕 D) in
structure Arith : Prop where
  factor : ∀ {X : Type} (f : Γ → X), (∀ᶠ j in 𝓕, ∀ a, f (a * j) = f a) → ∃ (Δ : Type) (_ : Group Δ) (_ : Finite Δ)
    (φ : Γ →* Δ) (F : Δ → X), Surjective φ ∧ (∀ᶠ j in 𝓕, φ j = 1) ∧ ∀ a, F (φ a) = f a
  deg : ∀ L : Subgroup Γ, (∀ᶠ j in 𝓕, j ∈ L) → ∀ v, ∃ W : Subgroup Γ, (∀ᶠ j in 𝓕, j ∈ W) ∧ ∃ g ∈ D v ⊓ L, ∀ k, g ^ k ∈ W → p ∣ k
  hilb : ∀ L : Subgroup Γ, L.Normal → (∀ᶠ j in 𝓕, j ∈ L) → ∀ᶠ g in 𝓕, ∀ W ≤ L, (∀ᶠ j in 𝓕, j ∈ W) →
    (∀ a ∈ L, ∀ b ∈ L, a * b * a⁻¹ * b⁻¹ ∈ W) → (∀ v, ∀ y ∈ D v ⊓ L, ∀ x, x * y * x⁻¹ ∈ W) → g ∈ W

def cov (φ : Γ →* Δ) (ρ : Γ → M →+ M) (g : Γ) : (Δ → M) →+ Δ → M :=
  .mk' (fun f x => ρ g (f ((φ g)⁻¹ * x))) fun _ _ => by ext; simp
@[simp] theorem cov_apply (φ : Γ →* Δ) (g f x) : cov φ ρ g f x = ρ g (f ((φ g)⁻¹ * x)) := rfl

variable (𝓕 n σ τ π) in
structure IsCover : Prop where
  mod : Mod 𝓕 n σ
  tors : ∀ q : ℕ, (∀ x : Q, q • x = 0) → ∀ x : N, q • x = 0
  equiv : ∀ g x, π (σ g x) = τ g (π x)
  surj : Surjective π

theorem IsCover.comp (a : IsCover n 𝓕 σ τ π) (b : IsCover n 𝓕 ρ σ i) : IsCover n 𝓕 ρ τ (π.comp i) :=
  ⟨b.mod, fun q h => b.tors q (a.tors q h), by simp [a.equiv, b.equiv], a.surj.comp b.surj⟩

theorem isCover_cov [Fintype Δ] (m : Mod 𝓕 n ρ) {φ : Γ →* Δ} (h : ∀ᶠ j in 𝓕, φ j = 1) :
    IsCover n 𝓕 (cov φ ρ) ρ (.mk' (fun f => ∑ x, f x) fun _ _ => Finset.sum_add_distrib) := by
  classical
  have := m.finite
  exact ⟨⟨inferInstance, fun _ => funext fun _ => m.tors _, fun _ => by ext; simp [m.one],
    fun _ _ _ => by ext; simp [m.mul, mul_assoc], (h.and m.triv).mono fun j h _ => by ext; simp [h]⟩,
    fun _ h _ => funext fun _ => h _, fun g f => by simpa using Equiv.sum_comp (Equiv.mulLeft (φ g)⁻¹) fun x => ρ g (f x),
    fun x => ⟨Pi.single 1 x, by simp⟩⟩

theorem map_mem_trivialisedCocycles (e : ∀ g x, π (σ g x) = τ g (π x)) {h t} (z : (h, t) ∈ TrivialisedCocycles 𝓕 D σ) :
    (fun g => π (h g), fun v => π (t v)) ∈ TrivialisedCocycles 𝓕 D τ :=
  ⟨(cocycleMap₂ 𝓕 e ⟨h, z.1⟩).2, fun v g hg => by simpa [e] using congrArg π (z.2 v g hg)⟩

theorem add_coboundary_mem_trivialisedCocycles (m : Mod 𝓕 n ρ) {h t} (z : (h, t) ∈ TrivialisedCocycles 𝓕 D ρ) (y : M) :
    (fun g => h g + (ρ g y - y), fun v => t v + y) ∈ TrivialisedCocycles 𝓕 D ρ :=
  ⟨add_mem z.1 (m.coboundary y), fun v g hg => by have := z.2 v g hg; simp only at this; simp only [this, map_add]; abel⟩

namespace Arith
variable (R : Arith p 𝓕 D)
include R

theorem exists_quot (W : Subgroup Γ) (h : ∀ᶠ j in 𝓕, j ∈ W) : ∃ (Δ : Type) (_ : Group Δ) (_ : Fintype Δ) (φ : Γ →* Δ),
    Surjective φ ∧ (∀ᶠ j in 𝓕, φ j = 1) ∧ ∀ g, φ g = 1 ↔ ∀ x, x * g * x⁻¹ ∈ W := by
  obtain ⟨Δ, _, _, φ, F, -, h1, hF⟩ := R.factor (fun a => (a : Γ ⧸ W)) (h.mono fun j h a => QuotientGroup.mk_mul_of_mem a h)
  have l : φ.ker ≤ W.normalCore := Subgroup.normal_le_normalCore.2 fun g (hg : φ g = 1) => by
    simpa using QuotientGroup.eq.1 (show ((1 : Γ) : Γ ⧸ W) = g by rw [← hF, ← hF, hg, map_one])
  have := Subgroup.finiteIndex_of_le l
  exact ⟨Γ ⧸ W.normalCore, _, .ofFinite _, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _,
    h1.mono fun j h => (QuotientGroup.eq_one_iff j).2 (l h), QuotientGroup.eq_one_iff⟩

theorem cover_kills_locally_trivial (m : Mod 𝓕 n ρ) (L : Subgroup Γ) [nL : L.Normal] (hL : ∀ᶠ j in 𝓕, j ∈ L) (tr : ∀ g ∈ L, ∀ x, ρ g x = x) :
    ∃ (E : Type) (_ : AddCommGroup E) (σ : Γ → E →+ E) (π : E →+ M), IsCover n 𝓕 σ ρ π ∧
      ∀ h t, (h, t) ∈ TrivialisedCocycles 𝓕 D σ → (∀ g, p • h g = 0) → ∀ g ∈ L, π (h g) = 0 := by
  obtain ⟨Δ, _, _, φ, -, h1, ker⟩ := R.exists_quot (sInf {W | W ≤ L ∧ (∀ᶠ j in 𝓕, j ∈ W) ∧
    (∀ a ∈ L, ∀ b ∈ L, a * b * a⁻¹ * b⁻¹ ∈ W) ∧ ∀ v, ∀ y ∈ D v ⊓ L, ∀ x, x * y * x⁻¹ ∈ W})
    ((R.hilb L nL hL).mono fun g h => Subgroup.mem_sInf.2 fun W k => h W k.1 k.2.1 k.2.2.1 k.2.2.2)
  have c := isCover_cov m h1
  refine ⟨_, _, _, _, c, fun h t z tors g hg => ?_⟩
  have mul : ∀ a b, h (a * b) = h a + cov φ ρ a (h b) := z.1.1
  have loc : ∀ v, ∀ y ∈ D v ⊓ L, ∀ x, h (x * y * x⁻¹) = 0 := fun v y hy x => by
    have e : ∀ f, cov φ ρ y f = f := fun f => by
      ext; simp [tr y hy.2, (ker y).2 fun x => Subgroup.mem_sInf.2 fun W k => k.2.2.2 v y hy x]
    rw [mul_assoc, mul, mul, show h y = _ from z.2 v y hy.1, e, e, sub_self, zero_add, ← mul]
    simpa [c.mod.one] using mul 1 1
  obtain ⟨T, hT⟩ : ∃ T : AddSubgroup M, ∀ x, x ∈ T ↔ p • x = 0 := ⟨(p • AddMonoidHom.id M).ker, fun _ => .rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Γ → Δ → T, ∀ a x, k a x = h a x := ⟨fun a x => ⟨_, (hT _).2 (congrFun (tors a) x)⟩, fun _ _ => rfl⟩
  have := AddCommGroup.zmodModule (n := p) (G := T) fun x => Subtype.ext ((hT _).1 x.2)
  suffices ∑ x, k g x = 0 by simpa [hk] using congrArg Subtype.val this
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun l => ?_
  rw [map_sum]
  refine principal (φ.comp L.subtype) (fun a x => l (k a x)) (fun a b x => ?_) (fun C _ ψ hψ a ha => ?_) ⟨g, hg⟩
  · rw [← map_add]; exact congrArg l (Subtype.ext (by simp [hk, mul, tr a a.2]))
  have mem : ∀ y ∈ L, h y = 0 → y ∈ ψ.ker.map L.subtype := fun y hy e => ⟨⟨y, hy⟩, hψ _ (funext fun x => by
    simp [show k y x = 0 from Subtype.ext (by simp [hk, e])]), rfl⟩
  simpa using Subgroup.mem_sInf.1 ((ker a).1 ha 1) (ψ.ker.map L.subtype) ⟨Subgroup.map_subtype_le _,
    (hL.and z.1.2).mono fun j h => mem j h.1 h.2, fun a ha b hb => ⟨⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹,
      by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]; simp, rfl⟩,
    fun v y hy x => mem _ (nL.conj_mem y hy.2 x) (loc v y hy x)⟩

theorem cover_one (m : Mod 𝓕 n ρ) (v₀ : ι) : ∃ (E : Type) (_ : AddCommGroup E) (σ : Γ → E →+ E) (π : E →+ M),
    IsCover n 𝓕 σ ρ π ∧ ∀ h t, (h, t) ∈ TrivialisedCocycles 𝓕 D σ → t v₀ = 0 → (∀ g, p • h g = 0) → (∀ v, p • t v = 0) →
      (∀ g, π (h g) = 0) ∧ ∀ v, π (t v) = 0 := by
  obtain ⟨L, hL, tr⟩ : ∃ L : Subgroup Γ, (∀ᶠ j in 𝓕, j ∈ L) ∧ ∀ g ∈ L, ∀ x, ρ g x = x := by
    obtain ⟨Δ, _, _, φ, F, -, h1, hF⟩ := R.factor ρ (m.triv.mono fun j h a => by ext; simp [m.mul, h])
    exact ⟨φ.ker, h1, fun g (hg : φ g = 1) x => by rw [← hF, hg, ← map_one φ, hF, m.one]⟩
  choose W hW γ hγ ord using R.deg L hL
  obtain ⟨Δ, _, _, φ, hs, h1, ker⟩ := R.exists_quot (L ⊓ ⨅ v, W v) (by simpa using ⟨hL, hW⟩)
  replace ker : ∀ g, φ g = 1 → g ∈ L ∧ ∀ v, g ∈ W v := fun g h => by simpa using (ker g).1 h 1
  have c := isCover_cov m h1
  obtain ⟨E, _, σ, π, c', sha⟩ := R.cover_kills_locally_trivial c.mod φ.ker h1 fun g (hg : φ g = 1) f => by ext; simp [hg, tr g (ker g hg).1]
  refine ⟨E, _, σ, _, c.comp c', fun h t z t0 th tt => ?_⟩
  obtain ⟨⟨mul, -⟩, loc⟩ := map_mem_trivialisedCocycles c'.equiv z
  dsimp only at mul loc
  obtain ⟨f, hf⟩ : ∃ f : Δ → M, ∀ a, f (φ a) = -π (h a) (φ a) := ⟨fun x => -π (h (surjInv hs x)) x, fun a => by
    have := mul a (a⁻¹ * surjInv hs (φ a))
    rw [sha h t z th (a⁻¹ * _) (by simp [surjInv_eq]), mul_inv_cancel_left] at this
    simp [this]⟩
  have cob : ∀ g, π (h g) = cov φ ρ g f - f := fun g => funext <| (hs.comp (mul_left_surjective g)).forall.2 fun a => by
    rw [comp_apply, Pi.sub_apply, hf, mul]; simp [hf]
  have sum : ∀ v, ∑ x, π (t v) x = ∑ x, f x := fun v => by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have k : ∀ e x, p • e = 0 → p • π e x = 0 := fun e x h => by rw [← Pi.smul_apply, ← map_nsmul, h]; simp
    refine sum_eq_zero_of_order (p := p) (hs.forall.2 fun a => by simp [hf, k _ _ (th a), k _ _ (tt v)]) (g := φ (γ v))
      (ord v _ ((ker _ (by simp)).2 v)) fun x => ?_
    have := congrFun ((cob _).symm.trans (loc v _ (hγ v).1)) (φ (γ v) * x)
    simp only [Pi.sub_apply, cov_apply, inv_mul_cancel_left, tr _ (hγ v).2] at this
    linear_combination (norm := abel) this
  have f0 : ∑ x, f x = 0 := by simp [← sum v₀, t0]
  exact ⟨fun g => by rw [AddMonoidHom.comp_apply, cob, map_sub, c.equiv]; simp only [AddMonoidHom.mk'_apply, f0]; simp,
    fun v => (sum v).trans f0⟩

theorem cover [Nonempty ι] (m : Mod 𝓕 n ρ) (tors : IsTorsionKilledByPow p M) :
    ∃ (E : Type) (_ : AddCommGroup E) (σ : Γ → E →+ E) (π : E →+ M), IsCover n 𝓕 σ ρ π ∧
      ∀ h t, (h, t) ∈ TrivialisedCocycles 𝓕 D σ → ∃ y, (∀ g, π (h g) = ρ g y - y) ∧ ∀ v, π (t v) = y := by
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  have key : ∀ k : ℕ, ∃ (E : Type) (_ : AddCommGroup E) (σ : Γ → E →+ E) (π : E →+ M), IsCover n 𝓕 σ ρ π ∧
      ∀ h t, (h, t) ∈ TrivialisedCocycles 𝓕 D σ → t v₀ = 0 → (∀ g, p ^ k • h g = 0) → (∀ v, p ^ k • t v = 0) →
        (∀ g, π (h g) = 0) ∧ ∀ v, π (t v) = 0 := fun k => by
    induction k with
    | zero => exact ⟨M, _, ρ, .id M, ⟨m, fun _ h => h, fun _ _ => rfl, surjective_id⟩, by simp +contextual⟩
    | succ k ih =>
      obtain ⟨E, _, σ, π, c, H⟩ := ih
      obtain ⟨E', _, σ', π', c', H'⟩ := R.cover_one c.mod v₀
      refine ⟨E', _, σ', _, c.comp c', fun h t z t0 th tt => ?_⟩
      have := H' _ _ (map_mem_trivialisedCocycles (π := p ^ k • .id E') (τ := σ') (by simp) z) (by simp [t0])
        (by simpa [pow_succ', mul_smul] using th) (by simpa [pow_succ', mul_smul] using tt)
      exact H _ _ (map_mem_trivialisedCocycles c'.equiv z) (by simp [t0]) (by simpa using this.1) (by simpa using this.2)
  obtain ⟨k, hk⟩ := tors
  obtain ⟨E, _, σ, π, c, H⟩ := key k
  refine ⟨E, _, σ, π, c, fun h t z => ⟨π (t v₀), ?_⟩⟩
  have := H _ _ (add_coboundary_mem_trivialisedCocycles c.mod z (-t v₀)) (by simp) (fun _ => c.tors _ hk _) fun _ => c.tors _ hk _
  simp only [map_add, map_sub, map_neg, c.equiv] at this
  exact ⟨fun g => by linear_combination (norm := abel) this.1 g, fun v => add_neg_eq_zero.1 (this.2 v)⟩

end Arith
end ArtinSoluble.PoitouTate₃.GreenbergWiles₃.Glob
