import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

variable (p : ℕ) [Fact p.Prime] (r : ℕ) (T T₀ C : Type) [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C]

structure Data where
  j : T →ₜ* T₀
  σ : T →ₜ* T
  cover : CyclicCover p r j σ
  base : Crowell p T₀
  rep : C →* Module.End (Iwasawa p T₀) base.module
  τ : C → Iwasawa p T
  seven_le : 7 ≤ p
  two_le : 2 ≤ r
  good : base.IsGood (Set.range rep)
  pseudo : IsPseudocharacter (p * r) τ
  congruence : ∀ n, ∃ a : ℕ → Iwasawa p T,
    HasTrace (rep n) (∑ i ∈ .range p, Iwasawa.map p j (a i) * Iwasawa.of p (cover.down (.inl 0)) ^ i) ∧
      τ n = ∑ i ∈ .range p, (Iwasawa.map p σ ^ i) (a 0)

variable {p r T T₀ C}

def IsGoodPrime (j : T →ₜ* T₀) (q : Ideal (Iwasawa p T)) : Prop :=
  ∃ q₀ : Ideal (Iwasawa p T₀), q₀.IsPrime ∧ (p : Iwasawa p T₀) ∈ q₀ ∧ q₀.height ≤ 4 ∧
    q = q₀.comap (Iwasawa.map p j)

def HasCoprimeDiscriminants {S : Type} [CommRing S] (n : ℕ) (τ : C → S) : Prop :=
  ∀ h : S, (∀ z z' : Fin n × Fin n → C, h ∣ (Matrix.of fun a b => τ (z a * z' b)).det) → IsUnit h

def dualOrder (S : Type) [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {n : ℕ}
    (ρ : C →* Matrix (Fin n) (Fin n) Ω) : Submodule S (Matrix (Fin n) (Fin n) Ω) where
  carrier := {z | ∀ c, ∃ s : S, (z * ρ c).trace = algebraMap S Ω s}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' h h' c := by
    obtain ⟨s, hs⟩ := h c
    obtain ⟨t, ht⟩ := h' c
    exact ⟨s + t, by simp [add_mul, hs, ht]⟩
  smul_mem' a z h c := by
    obtain ⟨s, hs⟩ := h c
    exact ⟨a * s, by rw [smul_mul_assoc, Matrix.trace_smul, hs, Algebra.smul_def, map_mul]⟩

variable (D : Data p r T T₀ C)

def Data.IsPure : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (Iwasawa p T) Ω] [FaithfulSMul (Iwasawa p T) Ω]
    (ρ : C →* Matrix (Fin (p * r)) (Fin (p * r)) Ω), (∀ c, (ρ c).trace = algebraMap _ Ω (D.τ c)) →
    ∀ (q : Ideal (Iwasawa p T)) [q.IsPrime], IsGoodPrime D.j q →
      Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl (dualOrder (Iwasawa p T) ρ))

variable (M : Type) [AddCommGroup M] [Module (Iwasawa p T) M]

structure Model where
  finite : Module.Finite (Iwasawa p T) M
  reflexive : Module.IsReflexive (Iwasawa p T) M
  finrank : Module.finrank (Iwasawa p T) M = p * r
  free : ∀ (q : Ideal (Iwasawa p T)) [q.IsPrime], IsGoodPrime D.j q →
    Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl M)
  rep : C →* Module.End (Iwasawa p T) M
  hasTrace : ∀ n, HasTrace (rep n) (D.τ n)

structure Reduction extends Model D M where
  deck : M ≃+ M
  deck_smul : ∀ (a : Iwasawa p T) v, deck (a • v) = Iwasawa.map p D.σ a • deck v
  deck_rep : ∀ n v, deck (rep n v) = rep n (deck v)
  hom : M →+ D.base.module
  hom_smul : ∀ (a : Iwasawa p T) v, hom (a • v) = Iwasawa.map p D.j a • hom v
  hom_rep : ∀ n v, hom (rep n v) = D.rep n (hom v)
  hom_deck : ∃ w : Iwasawa p T₀, IsUnit w ∧ ∀ v, hom (deck v) = w • hom v
  hom_local : ∀ q : Ideal (Iwasawa p T), IsGoodPrime D.j q → ∃ s ∉ q,
    (∀ v₀, ∃ v, hom v = Iwasawa.map p D.j s • v₀) ∧
      ∀ v, hom v = 0 → s • v ∈ RingHom.ker (Iwasawa.map p D.j) • (⊤ : Submodule (Iwasawa p T) M)

variable {D M}

def Reduction.IsCrowell (R : Reduction D M) : Prop :=
  ∃ (K : Crowell p T) (e : M ≃ₗ[Iwasawa p T] K.module) (f : K.Transition D.base D.j),
    ∀ v, f.hom (e v) = R.hom v

def Reduction.IsGood (R : Reduction D M) : Prop :=
  ∀ (K : Crowell p T) (e : M ≃ₗ[Iwasawa p T] K.module), K.IsGood (Set.range fun n => e.conj (R.rep n))

end MainClauses.AnabelianReciprocity.Tower.Cyclic
