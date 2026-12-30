import Gln.AnabelianGeometry.Foundations.FreeProPGroup.BurnsideBasisGeneration

namespace PadicSections
namespace G

def CharacterFixingAutomorphisms.K (l : ℕ) (Q : Type) [Group Q] : Subgroup Q :=
  ⨅ χ : Q →* Multiplicative (ZMod l), χ.ker

def CharacterFixingAutomorphisms.S (l : ℕ) (Q : Type) [Group Q] : Type :=
  {y : Q → Q // ∀ x, x⁻¹ * y x ∈ CharacterFixingAutomorphisms.K l Q}

def CharacterFixingAutomorphisms.A (l : ℕ) (Q : Type) [Group Q] : Subgroup (MulAut Q) where
  carrier := {φ | ∀ χ : Q →* Multiplicative (ZMod l), ∀ x, χ (φ x) = χ x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb χ x => by
    show χ (a (b x)) = χ x
    rw [ha χ, hb χ]
  inv_mem' := fun {a} ha χ x => by
    have := ha χ (a⁻¹ x)
    have e : a (a⁻¹ x) = x := by simp
    rw [e] at this
    exact this.symm

theorem CharacterFixingAutomorphisms.mem_K {l : ℕ} {Q : Type} [Group Q] {k : Q} :
    k ∈ CharacterFixingAutomorphisms.K l Q ↔ ∀ χ : Q →* Multiplicative (ZMod l), χ k = 1 := by
  simp [CharacterFixingAutomorphisms.K, Subgroup.mem_iInf, MonoidHom.mem_ker]

instance CharacterFixingAutomorphisms.act (l : ℕ) (Q : Type) [Group Q] :
    MulAction (CharacterFixingAutomorphisms.A l Q) (CharacterFixingAutomorphisms.S l Q) where
  smul φ y := ⟨fun x => (φ : MulAut Q) (y.1 x), fun x => by
    rw [CharacterFixingAutomorphisms.mem_K]
    intro χ
    have h1 := (CharacterFixingAutomorphisms.mem_K.mp (y.2 x)) χ
    rw [map_mul, map_inv] at h1 ⊢
    rw [φ.2 χ]
    exact h1⟩
  one_smul y := rfl
  mul_smul a b y := rfl

end G
end PadicSections

namespace PadicSections
namespace G

theorem CharacterFixingAutomorphisms.gen {l : ℕ} [Fact l.Prime] {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup l Q) (y : CharacterFixingAutomorphisms.S l Q) :
    Subgroup.closure (Set.range y.1) = ⊤ := by
  by_contra h
  obtain ⟨χ, hχ, g, hg⟩ := PadicSections.U.FreeGenBurnside.finite_char l Q hQ _ h
  have h1 := (CharacterFixingAutomorphisms.mem_K.mp (y.2 g)) χ
  rw [map_mul, map_inv, hχ _ (Subgroup.subset_closure ⟨g, rfl⟩), mul_one, inv_eq_one] at h1
  exact hg h1

noncomputable def CharacterFixingAutomorphisms.eqv (l : ℕ) (Q : Type) [Group Q] :
    CharacterFixingAutomorphisms.S l Q ≃ (Q → CharacterFixingAutomorphisms.K l Q) where
  toFun y x := ⟨x⁻¹ * y.1 x, y.2 x⟩
  invFun k := ⟨fun x => x * (k x : Q), fun x => by simp⟩
  left_inv y := by
    apply Subtype.ext; funext x; simp
  right_inv k := by
    funext x; apply Subtype.ext; simp

theorem CharacterFixingAutomorphisms.card_S {l : ℕ} [Fact l.Prime] {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup l Q) : ∃ n, Nat.card (CharacterFixingAutomorphisms.S l Q) = l ^ n := by
  obtain ⟨m, hm⟩ := (IsPGroup.iff_card.mp (hQ.to_subgroup (CharacterFixingAutomorphisms.K l Q)))
  refine ⟨m * Nat.card Q, ?_⟩
  rw [Nat.card_congr (CharacterFixingAutomorphisms.eqv l Q), Nat.card_fun, hm, pow_mul]

theorem CharacterFixingAutomorphisms.pgroup {l : ℕ} [Fact l.Prime] {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup l Q) : IsPGroup l (CharacterFixingAutomorphisms.A l Q) := by
  have hfin : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  rw [IsPGroup.iff_orderOf]
  intro g
  have hn : orderOf g ≠ 0 := (orderOf_pos g).ne'
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn fun {q} hq hqd => ?_⟩
  by_contra hql
  have : Fact q.Prime := ⟨hq⟩
  set τ := g ^ (orderOf g / q) with hτ
  have hoτ : orderOf τ = q := orderOf_pow_orderOf_div hn hqd
  have hP : IsPGroup q (Subgroup.zpowers τ) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hoτ, pow_one])
  obtain ⟨N, hN⟩ := CharacterFixingAutomorphisms.card_S (l := l) hQ
  have hnd : ¬ q ∣ Nat.card (CharacterFixingAutomorphisms.S l Q) := by
    rw [hN]
    intro h
    exact hql ((Nat.prime_dvd_prime_iff_eq hq (Fact.out)).mp (hq.dvd_of_dvd_pow h))
  obtain ⟨y, hy⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card _ hnd
  have hfix : ∀ x, ((τ : MulAut Q)) (y.1 x) = y.1 x := by
    intro x
    have := congrArg (fun z : CharacterFixingAutomorphisms.S l Q => z.1 x)
      (hy ⟨τ, Subgroup.mem_zpowers τ⟩)
    exact this
  have hτ1 : τ = 1 := by
    apply Subtype.ext
    have : ((τ : MulAut Q) : Q →* Q) = MonoidHom.id Q :=
      MonoidHom.eq_of_eqOn_dense (CharacterFixingAutomorphisms.gen hQ y) (by
        rintro _ ⟨x, rfl⟩; exact hfix x)
    ext x
    exact DFunLike.congr_fun this x
  rw [hτ1, orderOf_one] at hoτ
  exact hq.one_lt.ne hoτ

end G
end PadicSections
