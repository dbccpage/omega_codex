import Mathlib

noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
abbrev M2 (k : Type) := Matrix (Fin 2) (Fin 2) k
def Nk {G k : Type} [Field k] (r : G → M2 k) (U : G → Prop) : Prop := ∀ v ≠ 0, ∃ σ, U σ ∧ ∀ c : k, r σ *ᵥ v ≠ c • v
def NI : Prop := ∀ (G k : Type) [Field k] (r : G → M2 k) (U : G → Prop), Nk r U ↔ ∀ V : Submodule k (Fin 2 → k), (∀ σ, U σ → ∀ x ∈ V, r σ *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤
def TR : Prop := ∀ (G k k' : Type) [Monoid G] [Field k] [IsAlgClosed k] [Field k'] (f : k →+* k') (ρ : G →* M2 k) (r : G →* M2 k') (U : G → Prop), U 1 → (∀ a b, U a → U b → U (a * b)) →
  Nk ρ U → (∀ g, U g → (r g).trace = f (ρ g).trace) → Nk r U
def Ck {k : Type} [Field k] (a b : M2 k) : Prop := b * b - a.trace • b + a.det • 1 = 0
def BR : Prop := ∀ (G k : Type) [Group G] [Field k] [CharZero k] [IsAlgClosed k] (ρ r : G →* M2 k), Nk ρ (fun _ => True) → (∀ g, Ck (ρ g) (r g)) → ∃ X, IsUnit X ∧ ∀ g, ρ g * X = X * r g
def PW : Prop := ∀ (G k : Type) [Group G] [Field k] (ρ r : G →* M2 k) (g τ : G) (n : ℤ), Ck (ρ g) (r g) → Ck (ρ (τ * g ^ n * τ⁻¹)) (r (τ * g ^ n * τ⁻¹))
def IS : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [Field A] (e e' : A →+* PadicAlgCl p), (∀ x, ‖e x‖ ≤ 1 → ‖e' x‖ ≤ 1) → ∃ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ x, g (e x) = e' x
abbrev Qa := AlgebraicClosure ℚ
def Fb (P : Ideal (𝓞 Qa)) (q : ℕ) (σ : Qa ≃ₐ[ℚ] Qa) : Prop := ∀ x : 𝓞 Qa, σ • x - x ^ q ∈ P
def FE : Prop := ∀ (K : IntermediateField ℚ Qa) [NumberField K] (v : HeightOneSpectrum (𝓞 K)), ∃ (P : Ideal (𝓞 Qa)) (σ : K.fixingSubgroup),
  (P.IsMaximal ∧ P.comap (algebraMap (𝓞 K) _) = v.asIdeal) ∧ Fb P (Ideal.absNorm v.asIdeal) σ
def CY : Prop := ∀ (l : ℕ) [Fact l.Prime] (P : Ideal (𝓞 Qa)) (q : ℕ) σ, P.IsPrime → (l : 𝓞 Qa) ∉ P → Fb P q σ → (cyclotomicCharacter Qa l σ.toRingEquiv : ℤ_[l]) = q
def AO (T : ∀ (_ : IntermediateField ℚ ℂ) (_ : Subring ℂ), Prop) : Prop := ∀ (E : IntermediateField ℚ ℂ) (O : Subring ℂ), FiniteDimensional ℚ E → (∀ x, x ∈ O ↔ x ∈ E ∧ IsIntegral ℤ x) → T E O
def OE : Prop := AO fun E O => (∀ x : E, ∃ (n : ℕ) (t : O), n ≠ 0 ∧ (t : ℂ) = n * x) ∧
  ∀ (R : Type) [Ring R] [Algebra ℚ R] (j : O →+* R), ∃ J : E →+* R, ∀ (t : O) (x : E), (t : ℂ) = x → J x = j t
def KA : Prop := AO fun _ O => ∀ (l : ℕ) [Fact l.Prime], Finite (O →+* ℂ_[l]) ∧ ∀ j : O →+* ℂ_[l], ∃ κ : PadicAlgCl l ≃+* ℂ, ∀ t : O, j t = algebraMap _ _ (κ.symm t)
section
variable {Q : Type} [AddCommGroup Q] (l : ℕ)
def Tk (Q : Type) [AddCommGroup Q] (l : ℕ) : Set (ℕ → Q) := {x | x 0 = 0 ∧ ∀ n, l • x (n + 1) = x n}
variable {l} [Fact l.Prime]
def Bd (c : (ℕ → Q) → ℂ_[l]) : Prop := ∃ B : ℝ, ∀ x ∈ Tk Q l, ‖c x‖ ≤ B ∧ ∀ y ∈ Tk Q l, c (x + y) = c x + c y
def Fn {O : Subring ℂ} (ι : O →+* AddMonoid.End Q) (j : O →+* ℂ_[l]) (c : (ℕ → Q) → Fin 2 → ℂ_[l]) : Prop := Submodule.span ℂ_[l] (c '' Tk Q l) = ⊤ ∧
  ∀ x ∈ Tk Q l, ‖c x‖ ≤ 1 ∧ (∀ y ∈ Tk Q l, c (x + y) = c x + c y) ∧ ∀ t, c (ι t ∘ x) = j t • c x
end
def SH : Prop := ∀ (Q : Type) [AddCommGroup Q] (l : ℕ) [Fact l.Prime] (c : (ℕ → Q) → ℂ_[l]), Bd c → ∃ B : ℝ, ∀ n, ∀ x ∈ Tk Q l, ∀ y ∈ Tk Q l,
  x - y ∈ Tk Q l ∧ c (x - y) = c x - c y ∧ (x n = y n → ‖c x - c y‖ ≤ B * (l : ℝ)⁻¹ ^ n)
def dk {V : Type} [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V) (l : ℕ) (z : V) (n : ℕ) : V ⧸ Λ := (((l : ℝ) ^ n)⁻¹ • z : V)
def AL (T : ∀ (V : Type) [AddCommGroup V] [Module ℝ V], AddSubgroup V → ℕ → Prop) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V) (n : ℕ) (B : Module.Basis (Fin n) ℝ V), (Submodule.span ℤ (Set.range B)).toAddSubgroup = Λ → T V Λ n
def LE : Prop := AL fun V _ _ Λ _ => ∀ (l : ℕ) [Fact l.Prime], (∀ u : Λ →+ ℂ_[l], ∃ c, Bd c ∧ ∀ z : Λ, c (dk Λ l z) = u z) ∧
  ∀ c c' : _ → ℂ_[l], Bd c → Bd c' → (∀ z ∈ Λ, c (dk Λ l z) = c' (dk Λ l z)) → ∀ x ∈ Tk (V ⧸ Λ) l, c x = c' x
def LS : Prop := AL fun V _ _ Λ _ => ∀ (l : ℕ) [Fact l.Prime], (∀ (k : ℕ) (y : V ⧸ Λ), l ^ k • y = 0 → ∃ x ∈ Tk (V ⧸ Λ) l, x k = y) ∧
  ∀ x ∈ Tk (V ⧸ Λ) l, (∀ u : Λ →+ ℤ, ∃ c : _ → ℂ_[l], Bd c ∧ (∀ z : Λ, c (dk Λ l z) = u z) ∧ c x = 0) → x = 0
def AT (T : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V) (_ : IntermediateField ℚ ℂ) (O : Subring ℂ), (O →+* AddMonoid.End (V ⧸ Λ)) → Prop) : Prop :=
  AL fun V _ _ Λ n => AO fun E O => ∀ ι : O →+* AddMonoid.End (V ⧸ Λ), n = 2 * Module.finrank ℚ E → (∀ t, ∃ f : V →ₗ[ℝ] V, ∀ z : V, ι t z = (f z : V)) → T V Λ E O ι
def LM : Prop := AT fun V _ _ Λ E O ι => ∃ (f : O → Λ → Λ) (μ : Λ →+ Fin 2 → E), Function.Injective μ ∧ (∀ w, ∃ (n : ℕ) (z : Λ), n ≠ 0 ∧ μ z = n • w) ∧
  ∀ (t : O) (z : Λ), (∀ s : ℝ, ι t (s • z : V) = (s • f t z : V)) ∧ ∀ i, (μ (f t z) i : ℂ) = t * μ z i
def PA : Prop := AT fun V _ _ Λ _ O ι => ∀ (l : ℕ) [Fact l.Prime] (j : O →+* ℂ_[l]), (∃ c, Fn ι j c) ∧
  ∀ c c', Fn ι j c → Bd c' → (∀ x ∈ Tk (V ⧸ Λ) l, ∀ t, c' (ι t ∘ x) = j t * c' x) → ∃ m, ∀ x ∈ Tk (V ⧸ Λ) l, c' x = m ⬝ᵥ c x
def PS : Prop := AT fun V _ _ Λ _ O ι => ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Tk (V ⧸ Λ) l, (∀ (j : O →+* ℂ_[l]) c, Fn ι j c → c x = 0) → x = 0
def OfA : Prop := (NI → TR) ∧ (NI → BR) ∧ (OE → KA) ∧ (SH → LE) ∧ (SH → LS) ∧ (OE → LM) ∧ (OE → LE → LM → PA) ∧ (LE → LS → LM → PA → PS)
end ProPGrothendieck.GrothendieckReductions.S
