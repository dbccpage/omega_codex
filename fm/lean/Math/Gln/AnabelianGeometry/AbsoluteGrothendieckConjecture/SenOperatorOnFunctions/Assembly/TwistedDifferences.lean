import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.ExtensionByZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Statement
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem inertia_smul_sub₃ (σ : padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a - b) = σ • a - σ • b :=
  map_sub (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) a b
theorem inertia_smul_mul₃ (σ : padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b :=
  map_mul (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) a b
theorem inertia_smul_zero (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)

section
variable {F : Type} [Group F]
def top_K (χ ψ : F → ℂ_[p]) (f : F → ℂ_[p]) : ℕ → (ℕ → F) × F × F → ℂ_[p]
  | 0 => fun t => f (t.2.1 * t.2.2) - f t.2.1
  | j + 1 => fun t => χ (t.1 0) * top_K χ ψ f j (fun i => t.1 (i + 1), t.2.1 * t.1 0, t.2.2) -
      ψ (t.1 0) * top_K χ ψ f j (fun i => t.1 (i + 1), t.2.1, t.2.2)

theorem twistedDifference_sub_mul (ψ : F → ℂ_[p]) (l : List F) (c : ℂ_[p]) : ∀ g g' : F → ℂ_[p],
    twistedDifference ψ l (fun z => g z - c * g' z) = twistedDifference ψ l g - c * twistedDifference ψ l g' := by
  induction l with
  | nil => intro g g'; rfl
  | cons a l ih =>
    intro g g'
    simp only [twistedDifference]
    rw [← ih]; congr 1; funext z; ring

variable (V : Subgroup F) (ψ : V → ℂ_[p])

theorem top_K_list (f : F → ℂ_[p]) (l : List V) : ∀ (x : ℕ → F), (∀ (i : ℕ) (h : i < l.length), x i = l[i]) →
    ∀ z y : F, top_K p (xt p V 1 1) (xt p V 1 ψ) f l.length (x, z, y) =
      twistedDifference ψ l fun w : V => f (z * w * y) - f (z * w) := by
  induction l with
  | nil => intro x _ z y; simp [top_K, twistedDifference]
  | cons a l ih =>
    intro x hx z y
    have h0 : x 0 = a := hx 0 (by simp)
    have h1 := ih (fun i => x (i + 1)) fun i h => hx (i + 1) (by simpa using h)
    simp only [List.length_cons, top_K, twistedDifference, h1, h0]
    have e1 : xt p V 1 1 (a : F) = 1 := by simp [xt]
    have e2 : xt p V 1 ψ (a : F) = ψ a := by simp [xt]
    rw [e1, e2, one_mul, ← twistedDifference_sub_mul]
    simp only [Subgroup.coe_mul, mul_assoc]

theorem top_K_cases (f : F → ℂ_[p]) (j : ℕ) : ∀ x : ℕ → F,
    (∀ z y, top_K p (xt p V 1 1) (xt p V 1 ψ) f j (x, z, y) = 0) ∨
      ∃ l : List V, l.length = j ∧ ∀ (i : ℕ) (h : i < l.length), x i = l[i] := by
  induction j with
  | zero => intro x; exact Or.inr ⟨[], rfl, fun i h => absurd h (by simp)⟩
  | succ j ih =>
    intro x
    by_cases h0 : x 0 ∈ V
    · rcases ih (fun i => x (i + 1)) with h | ⟨l, hl, h⟩
      · exact Or.inl fun z y => by simp [top_K, h]
      · refine Or.inr ⟨⟨x 0, h0⟩ :: l, by simp [hl], fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ i => exact h i (by simpa using hi)
    · exact Or.inl fun z y => by simp [top_K, xt, h0]

theorem twistedDifference_galois_smul (σ : padicInertiaSubgroup p) (r : V →* V) (hψ : ∀ v, σ • ψ (r v) = ψ v) (l : List V) :
    ∀ g : V → ℂ_[p], twistedDifference ψ l (fun w => σ • g (r w)) = σ • twistedDifference ψ (l.map r) g := by
  induction l with
  | nil => intro g; simp [twistedDifference]
  | cons a l ih =>
    intro g
    simp only [twistedDifference, List.map_cons]
    rw [← ih]; congr 1; funext w
    simp only [inertia_smul_sub₃, inertia_smul_mul₃, hψ, map_mul]

theorem exists_dif_eq_twistedDifference (N : Subgroup F) (hNV : N ≤ V) (hψ : ∀ v : V, (v : F) ∈ N → ψ v = 1) (l : List F)
    (hl : ∀ v ∈ l, v ∈ N) : ∃ l' : List V, l'.length = l.length ∧ ∀ g : F → ℂ_[p],
      dif l g = twistedDifference ψ l' fun w : V => g w := by
  induction l with
  | nil => exact ⟨[], rfl, fun g => rfl⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2⟩ := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
    have ha := hl a List.mem_cons_self
    refine ⟨⟨a, hNV ha⟩ :: l', by simp [h1], fun g => ?_⟩
    simp only [dif, twistedDifference, h2, hψ ⟨a, hNV ha⟩ ha, one_mul, Subgroup.coe_mul]
end

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
def diagonalInertiaAction (σ : padicInertiaSubgroup p) (t : (ℕ → F) × F × F) : (ℕ → F) × F × F :=
  (fun i => ac p ρ σ (t.1 i), ac p ρ σ t.2.1, ac p ρ σ t.2.2)

theorem top_ac_mul (σ : padicInertiaSubgroup p) (u v : F) : ac p ρ σ (u * v) = ac p ρ σ u * ac p ρ σ v := by
  unfold ac; split_ifs <;> simp

theorem top_K_T (hp2 : p ≠ 2) (hA : AlgebraicStep p) (hN : SenOperatorEquivariance p) (T : Module.End ℂ_[p] (F → ℂ_[p]))
    (hT : IsSen p (ac p ρ) T) (T' : Module.End ℂ_[p] ((ℕ → F) × F × F → ℂ_[p])) (hT' : IsSen p (diagonalInertiaAction p ρ) T')
    (χ ψ : F → ℂ_[p]) (hχ : χ ∈ Fn p (ac p ρ)) (hψ : ψ ∈ Fn p (ac p ρ)) (hχ0 : T χ = 0) (hψ0 : T ψ = 0)
    (f : F → ℂ_[p]) (hf : f ∈ Fn p (ac p ρ)) (j : ℕ) :
    top_K p χ ψ f j ∈ Fn p (diagonalInertiaAction p ρ) ∧ T' (top_K p χ ψ f j) = top_K p χ ψ (T f) j := by
  obtain ⟨⟨A, hAe⟩, -, hL⟩ := hA hp2 _ _ T' hT'
  have hm : ∀ g, g ∈ A ↔ g ∈ Fn p (diagonalInertiaAction p ρ) := fun g => by rw [← hAe]; rfl
  have pb := fun (ι : (ℕ → F) × F × F → F) h => hN hp2 F _ _ _ T T' ι ⊤ isOpen_univ h hT hT'
  have pb2 := fun (ι : (ℕ → F) × F × F → (ℕ → F) × F × F) h => hN hp2 _ _ _ _ T' T' ι ⊤ isOpen_univ h hT' hT'
  induction j with
  | zero =>
    obtain ⟨a1, a2⟩ := pb (fun t => t.2.1 * t.2.2) (fun σ _ t => (top_ac_mul p ρ σ _ _).symm) f hf
    obtain ⟨b1, b2⟩ := pb (fun t => t.2.1) (fun σ _ t => rfl) f hf
    have e : ∀ g : F → ℂ_[p], top_K p χ ψ g 0 = (g ∘ fun t => t.2.1 * t.2.2) - (g ∘ fun t => t.2.1) :=
      fun g => rfl
    rw [e, e, map_sub, a2, b2]
    exact ⟨(hm _).1 (A.sub_mem ((hm _).2 a1) ((hm _).2 b1)), rfl⟩
  | succ j ih =>
    obtain ⟨a1, a2⟩ := pb (fun t => t.1 0) (fun σ _ t => rfl) χ hχ
    obtain ⟨b1, b2⟩ := pb (fun t => t.1 0) (fun σ _ t => rfl) ψ hψ
    obtain ⟨c1, c2⟩ := pb2 (fun t => (fun i => t.1 (i + 1), t.2.1 * t.1 0, t.2.2))
      (fun σ _ t => by simp only [diagonalInertiaAction, top_ac_mul]) _ ih.1
    obtain ⟨d1, d2⟩ := pb2 (fun t => (fun i => t.1 (i + 1), t.2.1, t.2.2)) (fun σ _ t => rfl) _ ih.1
    have e : ∀ g : F → ℂ_[p], top_K p χ ψ g (j + 1) =
        (χ ∘ fun t => t.1 0) * (top_K p χ ψ g j ∘ fun t => (fun i => t.1 (i + 1), t.2.1 * t.1 0, t.2.2)) -
        (ψ ∘ fun t => t.1 0) * (top_K p χ ψ g j ∘ fun t => (fun i => t.1 (i + 1), t.2.1, t.2.2)) :=
      fun g => rfl
    rw [e, e, map_sub, hL _ a1 _ c1, hL _ b1 _ d1, a2, b2, c2, d2, hχ0, hψ0, ih.2]
    refine ⟨(hm _).1 (A.sub_mem (A.mul_mem ((hm _).2 a1) ((hm _).2 c1))
      (A.mul_mem ((hm _).2 b1) ((hm _).2 d1))), ?_⟩
    funext t
    simp
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
