import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.BlockDiagonal

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P
open SiegelZilberPink SiegelEffective Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem weaklySpecialFibre_holds₂ (rsp : AndrePinkZannierTheory.RealSpanCharacterisation) (fib : AndrePinkZannierTheory.FibreLieAlgebra) (l1 : SiegelZilberPink.L1) (l4 : SiegelZilberPink.L4) (l5 : SiegelZilberPink.L5) (l9 : SiegelZilberPink.L9) : AndrePinkZannierTheory.WeaklySpecialFibre := by
  intro g h 𝔩 s τ ⟨𝔥₀, lie, e₀⟩ nor
  have mono : ∀ 𝔞 𝔟 : Pair g h, 𝔞 ≤ 𝔟 → fibre 𝔞 s ⊆ fibre 𝔟 s := fun 𝔞 𝔟 le x hx => ⟨hx.1, Submodule.span_mono (Set.image_mono le) hx.2⟩
  obtain ⟨𝔥₁, m₁⟩ : ∃ 𝔥₁ : Pair g h, ∀ A, A ∈ 𝔥₁ ↔ A ∈ 𝔥₀ ∧ A.1 ∈ 𝔩.normalizer := ⟨𝔥₀ ⊓ 𝔩.normalizer.toSubmodule.comap (LinearMap.fst ℚ _ _), fun _ => Iff.rfl⟩
  have lie₁ : IsLie 𝔥₁ := fun A a B b => (m₁ _).2 ⟨lie A ((m₁ A).1 a).1 B ((m₁ B).1 b).1, 𝔩.normalizer.lie_mem ((m₁ A).1 a).2 ((m₁ B).1 b).2⟩
  have t₁ : τ ∈ fibre 𝔥₁ s := ⟨nor.1, ((rsp g h).2.2 _ _).2 fun l => (m₁ _).2 ⟨((rsp g h).2.2 _ _).1 (e₀.ge rfl).2 l,
    (SiegelEffective.U.FibrePowerBlockStatement.mem_realSpan_iff_map_mem _ _).1 (((l4 g).2.2.1 𝔩 _).2 nor.2.2) l⟩⟩
  obtain ⟨𝔥, m⟩ : ∃ 𝔥 : Pair g h, ∀ A, A ∈ 𝔥 ↔ ∃ a ∈ 𝔥₁, ∃ x ∈ 𝔩, a + (x, 0) = A := ⟨𝔥₁ ⊔ 𝔩.toSubmodule.map (LinearMap.inl ℚ _ _), fun A => Submodule.mem_sup.trans
    ⟨fun ⟨a, ha, _, ⟨x, hx, rfl⟩, e⟩ => ⟨a, ha, x, hx, e⟩, fun ⟨a, ha, x, hx, e⟩ => ⟨a, ha, _, ⟨x, hx, rfl⟩, e⟩⟩⟩
  have nm : ∀ a ∈ 𝔥₁, ∀ y ∈ 𝔩, a.1 * y - y * a.1 ∈ 𝔩 := fun a ha => (𝔩.mem_normalizer_iff a.1).1 ((m₁ a).1 ha).2
  have lie₂ : IsLie 𝔥 := fun A hA B hB => by
    obtain ⟨a, ha, x, hx, rfl⟩ := (m A).1 hA
    obtain ⟨b, hb, y, hy, rfl⟩ := (m B).1 hB
    have xy : x * y - y * x ∈ 𝔩 := 𝔩.lie_mem hx hy
    refine (m _).2 ⟨_, lie₁ a ha b hb, _, add_mem (sub_mem (nm a ha y hy) (nm b hb x hx)) xy, Prod.ext ?_ ?_⟩
    · show a.1 * b.1 - b.1 * a.1 + (a.1 * y - y * a.1 - (b.1 * x - x * b.1) + (x * y - y * x)) = (a.1 + x) * (b.1 + y) - (b.1 + y) * (a.1 + x)
      simp only [mul_add, add_mul]
      abel
    · show a.2 * b.2 - b.2 * a.2 + 0 = (a.2 + 0) * (b.2 + 0) - (b.2 + 0) * (a.2 + 0)
      simp only [add_zero]
  obtain ⟨𝔨, mk, hk⟩ := fib g h 𝔥₁ lie₁
  obtain ⟨𝔩', ml, hl⟩ := fib g h 𝔥 lie₂
  obtain ⟨nk, ek⟩ := hk s τ t₁
  obtain ⟨nl, el⟩ := hl s τ (mono _ _ (fun a ha => (m a).2 ⟨a, ha, 0, zero_mem _, add_zero a⟩) t₁)
  obtain ⟨𝔰, ms, -⟩ := (l4 g).2.1
  have kl : rs 𝔨 ⊓ anti τ ≤ rs 𝔩 := ((l9 g 𝔨 τ nk).2.2.2.1 𝔩 nor).1.1 fun x hx => by
    rw [show x = τ from e₀.le (mono _ _ (fun a ha => ((m₁ a).1 ha).1) (ek.ge hx))]
    exact (l9 g 𝔩 τ nor).1
  have jj := ((l1 g).1 τ nor.1).1
  have an : ∀ Y, Y ∈ anti τ ↔ cx τ * Y + Y * cx τ = 0 := fun _ => Iff.rfl
  have sp : rs 𝔩' ≤ rs 𝔨 ⊔ rs 𝔩 := Submodule.span_le.2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, x, hx, e⟩ := (m _).1 ((ml A).1 hA).2
    have e' : a = (A - x, 0) := (eq_sub_of_add_eq e).trans (Prod.ext rfl (sub_self _))
    have k : A - x ∈ 𝔨 := (mk _).2 ⟨(ms _).1 (sub_mem ((ms A).2 ((ml A).1 hA).1) ((ms x).2 (nor.2.1 x hx))), e' ▸ ha⟩
    exact Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨_, k, rfl⟩, _, Submodule.subset_span ⟨_, hx, rfl⟩, Matrix.ext fun i j => by simp⟩)
  refine ⟨𝔥, lie₂, el.trans (Set.Subset.antisymm (((l9 g 𝔩' τ nl).2.2.2.1 𝔩 nor).1.2 fun Y hY => ?_) fun x hx => ⟨hx.1, Submodule.span_mono (Set.image_mono fun A hA =>
    (ml A).2 ⟨nor.2.1 A hA, (m _).2 ⟨0, zero_mem _, A, hA, zero_add _⟩⟩) hx.2⟩)⟩
  obtain ⟨K, hK, L, hL, e⟩ := Submodule.mem_sup.1 (sp hY.1)
  have k : K + cx τ * K * cx τ ∈ rs 𝔩 := kl ⟨add_mem hK ((l5 g 𝔨 τ nk).1 K hK), (an _).2 (by
    rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, jj, mul_assoc (cx τ * K), jj, neg_one_mul, mul_neg_one, neg_mul]
    abel)⟩
  have y : cx τ * Y * cx τ = Y := by rw [eq_neg_of_add_eq_zero_left ((an Y).1 hY.2), neg_mul, mul_assoc, jj, mul_neg_one, neg_neg]
  have t := add_mem k (add_mem hL ((l5 g 𝔩 τ nor).1 L hL))
  rw [add_add_add_comm, ← add_mul, ← mul_add, e, y, ← two_smul ℝ Y] at t
  exact (Submodule.smul_mem_iff _ two_ne_zero).1 t
end AndrePinkZannierTheory.P
