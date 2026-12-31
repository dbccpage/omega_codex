import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.LocalScalars
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
noncomputable section
namespace ArtinSoluble.L.Multivectors.ArtinFormalismRatio
open Filter Topology Chars
open Blk (H twist IsSec Off Frame Conj ofChar Weil)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' I : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {E : Edge p G} {Z Z' : Set (Chars G C)} {f f' Θ Θ' : Chars G C → A}
  {J : V → Type} [∀ v, Fintype (J v)] {γ : ∀ v, J v → (K v)ˣ →ₜ* Aˣ} {F F' : Chars G C → AllPos A K → A}

section
variable {C : Type} [NontriviallyNormedField C] {Z Z' : Set (Chars G C)}

theorem zar_inter_of_zar (h : IsZariskiOpen₂ Z) (k : IsZariskiOpen₂ Z') : IsZariskiOpen₂ (Z ∩ Z') := fun U hU χ m => by
  obtain ⟨g, a, b, c⟩ := h U hU χ ⟨m.1.1, m.2⟩
  obtain ⟨g', a', b', c'⟩ := k U hU χ ⟨m.1.2, m.2⟩
  exact ⟨_, a.mul hU a', mul_ne_zero b b', fun ψ m n => ⟨c ψ m (left_ne_zero_of_mul n), c' ψ m (right_ne_zero_of_mul n)⟩⟩

theorem zar_preimage_mul_comp (h : IsZariskiOpen₂ Z) (χ₀ : Chars G C) (π : G →ₜ* G') : IsZariskiOpen₂ {ψ : Chars G' C | χ₀ * ψ.comp π ∈ Z} := fun U hU χ m => by
  obtain ⟨g, a, b, c⟩ := h _ (hU.affine χ₀ π) _ ⟨m.1, χ, m.2, rfl⟩
  exact ⟨_, a.affine hU χ₀ π fun ψ m => ⟨ψ, m, rfl⟩, b, fun ψ m => c _ ⟨ψ, m, rfl⟩⟩

theorem zar_finite_iInter [Fintype I] {Z : I → Set (Chars G C)} (h : ∀ i, IsZariskiOpen₂ (Z i)) : IsZariskiOpen₂ {χ | ∀ i, χ ∈ Z i} := fun U hU χ m => by
  choose g a b c using fun i => h i U hU χ ⟨m.1 i, m.2⟩
  exact ⟨fun χ => ∏ i, g i χ, (UnifLim.prod hU.unif _ fun i _ => (a i).unif).approx, Finset.prod_ne_zero_iff.2 fun i _ => b i,
    fun ψ m n i => c i ψ m (Finset.prod_ne_zero_iff.1 n i (by simp))⟩
end

section
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {δ δ' : Kˣ →ₜ* Aˣ}
open Classical in
def carry (δ δ' : Kˣ →ₜ* Aˣ) : H δ →ₗ[A] H δ' := if h : δ = δ' then (Blk.H.cast h).toLinearMap else 0
@[simp] theorem carry_self (x) : carry δ δ x = x := by simp [carry]
theorem carry_all (x : ∀ δ : Kˣ →ₜ* Aˣ, H δ) (e : δ = δ') : carry δ δ' (x δ) = x δ' := by subst e; simp

theorem isSec_carry {M : Submonoid (I → C)} {U} {δ δ' : I → Kˣ →ₜ* Aˣ} {s : ∀ x, H (δ x)} (h : IsSec M U s) (e : ∀ x ∈ U, δ x = δ' x) :
    IsSec M U fun x => carry _ (δ' x) (s x) := by
  obtain ⟨R, a, b, c, d, f, g, B, η, y, h₁, h₂, h⟩ := h
  refine ⟨R, a, b, c, d, f, g, B, η, y, h₁, h₂, fun x m => ?_⟩
  beta_reduce
  rw [← e x m]
  simpa using h x m
end

theorem exists_ext {X : Type} {Y : X → Type} [∀ x, Nonempty (Y x)] {δ : I → X} (inj : δ.Injective) (y : ∀ i, Y (δ i)) :
    ∃ x : ∀ d, Y d, ∀ i, x (δ i) = y i := by
  have this (d) : ∃ x : Y d, ∀ i, δ i = d → HEq x (y i) := by
    obtain ⟨i, rfl⟩ | h := em (∃ i, δ i = d)
    · exact ⟨y i, fun j e => by cases inj e; rfl⟩
    · exact ⟨Classical.arbitrary _, fun i e => (h ⟨i, e⟩).elim⟩
  choose x h using this
  exact ⟨x, fun i => eq_of_heq (h _ i rfl)⟩

theorem exists_torus (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] : ∃ (G' : Type) (_ : CommGroup G') (_ : TopologicalSpace G')
    (_ : IsFiniteZpModule p G') (_ : IsMulTorsionFree G') (π : G →ₜ* G') (s : G' →ₜ* G), (∀ g, π (s g) = g) ∧
      ∀ (l : G →ₜ* Multiplicative ℚ_[p]) g, l (s (π g)) = l g := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) (G := G)
  refine ⟨Multiplicative (Fin n → ℤ_[p]), _, _, inferInstance, inferInstance, .comp (.snd _ _) (.toContinuousMonoidHom e),
    .comp (.toContinuousMonoidHom e.symm) (.inr _ _), fun g => congrArg Prod.snd (e.apply_symm_apply _), fun l g => ?_⟩
  have : g = e.symm ((e g).1, 1) * e.symm (1, (e g).2) := by simp [← map_mul]
  conv_rhs => rw [this, map_mul, he, show l (e g).1 = 1 from (l.toMonoidHom.isOfFinOrder (e g).1.2).eq_one', one_mul]
  rfl

variable (loc γ Z) in
inductive IsProd : (Chars G C → AllPos A K → A) → Prop
  | const (c : A) : IsProd fun _ _ => c
  | mul {F F' : _} : IsProd F → IsProd F' → IsProd fun χ x => F χ x * F' χ x
  | form {κ : Type} [Fintype κ] (v : κ → V) (i : ∀ b, J (v b)) (j : ∀ b, Fin (half (K (v b))))
      (z : ∀ χ : Chars G C, MultilinearMap A (fun b => H (twist (γ _ (i b)) (loc _) χ)) A)
      (hol : ∀ U, Affinoid U → ∀ χ ∈ Z ∩ U, ∀ s : ∀ (ψ : Chars G C) b, H (twist (γ _ (i b)) (loc _) ψ), (∀ b, IsSec (monomials G C) U (s · b)) →
        ∃ (g : Chars G C → C) (f : Chars G C → A), Approx U g ∧ Approx U f ∧ g χ ≠ 0 ∧ ∀ ψ ∈ U, g ψ ≠ 0 → g ψ • z ψ (s ψ) = f ψ) :
      IsProd fun χ x => z χ fun b => x _ _ (j b)

theorem IsProd.multi (e : ∀ v, Fin N → J v) {z : ∀ χ : Chars G C, Multi fun v i => twist (γ v (e v i)) (loc v) χ} (h : HolMulti Z' z) (le : Z ⊆ Z') :
    IsProd loc Z γ fun χ x => z χ (x.at fun v i => twist (γ v (e v i)) (loc v) χ) := by
  have := IsProd.form (K := K) (J := J) (γ := γ) (loc := loc) (Z := Z) (κ := Slot N K) (·.1) (fun a => e a.1 a.2.1) (·.2.2) z
  exact this fun U hU χ m => h.hol U hU χ ⟨le m.1, m.2⟩

theorem at_smul {δ : Blocks N A K} (z : Multi δ) (c : ∀ v, ((K v)ˣ →ₜ* Aˣ) → Fin (half (K v)) → A) (x : AllPos A K) :
    z (AllPos.at (fun v δ j => c v δ j • x v δ j) δ) = (∏ a : Slot N K, c a.1 (δ a.1 a.2.1) a.2.2) * z (x.at δ) :=
  z.map_smul_univ (fun a => c a.1 (δ a.1 a.2.1) a.2.2) (x.at δ)

theorem IsProd.prod (s : Finset I) {F : I → Chars G C → AllPos A K → A} (h : ∀ i, IsProd loc Z γ (F i)) :
    IsProd loc Z γ fun χ x => ∏ i ∈ s, F i χ x := by
  induction s using Finset.cons_induction with
  | empty => exact .const 1
  | cons i s _ ih => simpa only [Finset.prod_cons] using (h i).mul ih

theorem IsProd.tendsto (h : IsProd loc Z γ F) {U} (hU : Affinoid U) {χ} (hχ : χ ∈ Z ∩ U) {s : Chars G C → AllPos A K} {y : AllPos A K}
    (hs : ∀ v i j, IsSec (monomials G C) U fun ψ => s ψ v (twist (γ v i) (loc v) ψ) j) (e : ∀ v i j, s χ v (twist (γ v i) (loc v) χ) j = y v _ j)
    {u : ℕ → Chars G C} (hu : ∀ n, u n ∈ U) (lim : ∀ g, Tendsto (fun n => (u n g : C)) atTop (𝓝 (χ g))) :
    Tendsto (fun n => F (u n) (s (u n))) atTop (𝓝 (F χ y)) := by
  induction h with
  | const c => exact tendsto_const_nhds
  | mul _ _ a b => exact a.mul b
  | form v i j z hol =>
    obtain ⟨g, f, hg, hf, ne, k⟩ := hol U hU χ hχ (fun ψ b => s ψ _ _ (j b)) fun b => hs _ _ _
    have a := hg.tendsto (.of_forall hu) hχ.2 lim
    have b := (a.inv₀ ne).smul (hf.tendsto (.of_forall hu) hχ.2 lim)
    simp only [← k χ hχ.2 ne, inv_smul_smul₀ ne, e] at b
    exact b.congr' ((a.eventually_ne ne).mono fun n ne => by simp only [← k _ (hu n) ne, inv_smul_smul₀ ne])

variable (hp : p ≠ 2) (off : ∀ χ ∈ Z, ∀ v i, Off (twist (γ v i) (loc v) χ)) (zar : IsZariskiOpen₂ Z)
include hp off zar

theorem IsProd.polyOn [IsFiniteZpModule p G'] [IsMulTorsionFree G'] {π : G →ₜ* G'} {s : G' →ₜ* G} (hs : ∀ g, π (s g) = g) (χ : Bool → Chars G C) (t o : Bool)
    (h : IsProd loc Z γ F) : ∃ P, Blk.PolyOn (fun a : Σ v, (Bool × J v) × Emb p (K v) =>
        twist (twist (γ a.1 a.2.1.2) (loc a.1) (χ a.2.1.1)) (π.comp (loc a.1))) {ψ : Chars G' C | ∀ o, χ o * ψ.comp π ∈ Z} P ∧
      ∀ ψ y (x : AllPos A K), (∀ v i j, y ⟨v, (o, i), enum _ t j⟩ = x v _ j) → P ψ y = F (χ o * ψ.comp π) x := by
  have zar' := zar_finite_iInter fun o => zar_preimage_mul_comp zar (χ o) π
  have tw (o v i) (ψ : Chars G' C) : twist (twist (γ v i) (loc v) (χ o)) (π.comp (loc v)) ψ = twist (γ v i) (loc v) (χ o * ψ.comp π) :=
    (twist_mul _ _ _ (ψ.comp π)).symm
  induction h with
  | const c =>
    refine ⟨fun _ _ => c, fun U hU ψ m => ?_, fun _ _ _ _ => rfl⟩
    obtain ⟨g, a, b, k⟩ := zar' U hU ψ m
    exact ⟨g, _, a, b, .const (a.smul hU (.const c)).unif, fun ψ m n => ⟨k ψ m n, fun _ => rfl⟩⟩
  | mul _ _ a b =>
    obtain ⟨P, hP, a⟩ := a
    obtain ⟨Q, hQ, b⟩ := b
    exact ⟨_, hP.mul hQ, fun ψ y x e => by rw [a ψ y x e, b ψ y x e]⟩
  | @form κ _ v i j z hol =>
    let z' (ψ : Chars G' C) := (z (χ o * ψ.comp π)).compLinearMap fun b =>
      carry (twist (twist (γ (v b) (i b)) (loc (v b)) (χ o)) (π.comp (loc (v b))) ψ) (twist (γ (v b) (i b)) (loc (v b)) (χ o * ψ.comp π))
    have key := Blk.polyOn_multilinear (Z := {ψ : Chars G' C | ∀ o, χ o * ψ.comp π ∈ Z}) (K := fun a : Σ v, (Bool × J v) × Emb p (K v) => K a.1)
      (δ := fun a => twist (twist (γ a.1 a.2.1.2) (loc a.1) (χ a.2.1.1)) (π.comp (loc a.1))) hp (fun b : κ => (⟨v b, (o, i b), enum _ t (j b)⟩ : Σ v, (Bool × J v) × Emb p (K v)))
      (fun _ _ h => Blk.isFam_twist h _ _) z'
      (fun ψ m a => by rw [tw]; exact off _ (m _) _ _)
    refine ⟨_, key fun U hU ψ m y hy => ?_, fun ψ y x e => ?_⟩
    · let Ψ (ξ : Chars G C) : Chars G' C := ((χ o).comp s)⁻¹ * ξ.comp s
      have inv (ψ : Chars G' C) : Ψ (χ o * ψ.comp π) = ψ := ContinuousMonoidHom.ext fun g =>
        show (χ o (s g))⁻¹ * (χ o (s g) * ψ (π (s g))) = _ by rw [hs, inv_mul_cancel_left]
      have hU' := hU.affine (χ o) π
      obtain ⟨g, f, hg, hf, ne, k⟩ := hol _ hU' _ ⟨m.1 o, ψ, m.2, rfl⟩ (fun ξ b => carry _ _ (y b (Ψ ξ))) fun b => by
        refine isSec_carry ((hy b).comp hU'.unif Ψ ?_ ?_) ?_
        · rintro _ ⟨ψ, m, rfl⟩; rwa [inv]
        · rintro _ ⟨g, rfl⟩; exact ((Hol.apply g).affine _ s _ hU').unif
        · rintro _ ⟨ψ, m, rfl⟩; rw [inv, tw]
      obtain ⟨g', a, b, c⟩ := zar' U hU ψ m
      refine ⟨_, _, a.mul hU (hg.affine hU (χ o) π fun ψ m => ⟨ψ, m, rfl⟩), a.smul hU (hf.affine hU (χ o) π fun ψ m => ⟨ψ, m, rfl⟩),
        mul_ne_zero b ne, fun ψ m n => ⟨c ψ m (left_ne_zero_of_mul n), ?_⟩⟩
      rw [← k _ ⟨ψ, m, rfl⟩ (right_ne_zero_of_mul n), mul_smul, inv]
      rfl
    · simp only [z', MultilinearMap.compLinearMap_apply]
      refine congrArg (z (χ o * ψ.comp π)) (funext fun b => ?_)
      exact (congrArg (carry _ _) (e (v b) (i b) (j b))).trans (carry_all (x _ · (j b)) (tw ..))

variable (F F') in
def SameDeg : Prop := ∀ χ (c : ∀ v, ((K v)ˣ →ₜ* Aˣ) → Fin (half (K v)) → A) (x : AllPos A K), ∃ m,
  F χ (fun v δ j => c v δ j • x v δ j) = m * F χ x ∧ F' χ (fun v δ j => c v δ j • x v δ j) = m * F' χ x

def eAll (Fr : ∀ v, Frame (K v)) (t : Bool) : AllPos A K := fun v δ j => (Fr v).exp δ (enum _ t j)

variable (ne : ∀ v, Pairwise fun i j => ∃ u, IsUnit ((γ v i u : A) - γ v j u))
include ne

omit hp off zar in
theorem inj_twist (v) (χ : Chars G C) : Function.Injective fun i => twist (γ v i) (loc v) χ := fun i j e =>
  by_contra fun n => by simpa [mul_right_cancel e] using ne v n

variable {k : ℤ} (hγ : ∀ v i (σ : Emb p (K v)), wt (γ v i) σ = k) [∀ v, Nonempty (J v)] (hF : IsProd loc Z γ F) (hF' : IsProd loc Z γ F')
  (deg : SameDeg F F') {Fr : ∀ v, Frame (K v)} {t : Bool}
include hγ hF hF' deg

theorem two_sets [IsFiniteZpModule p G'] [IsMulTorsionFree G'] {π : G →ₜ* G'} {s : G' →ₜ* G} (hs : ∀ g, π (s g) = g) (full : Blk.Full fun v => π.comp (loc v))
    {χ κ : Chars G C} (hχ : χ ∈ Z) (hκ : χ * κ ∈ Z) (w : ∀ v (σ : Emb p (K v)), wt (κ.comp (loc v)) σ = 0)
    (apart : ∀ v i j, ∃ u, IsUnit ((γ v i u : A) - twist (γ v j) (loc v) κ u)) {ψ₀ : Chars G' C}
    (int : ∀ v (σ : Emb p (K v)), ∃ n : ℤ, wt ((χ * ψ₀.comp π).comp (loc v)) σ = n) {ε : ℝ} (hε : 0 < ε) (m : ℕ) {a b : A}
    (h : ∀ (ψ : Chars G' C) ξ, ψ / ψ₀ ∈ ball C .univ ε → ξ = χ * ψ.comp π → (∀ v, High m (ξ.comp (loc v))) →
      a * F' ξ (eAll Fr t) * F (ξ * κ) (eAll Fr t) = b * F ξ (eAll Fr t) * F' (ξ * κ) (eAll Fr t)) (x y) :
    a * F' χ x * F (χ * κ) y = b * F χ x * F' (χ * κ) y := by
  let X (o : Bool) := cond o (χ * κ) χ
  obtain ⟨P₁, h₁, e₁⟩ := ((IsProd.const a).mul hF').polyOn hp off zar hs X t false
  obtain ⟨P₂, h₂, e₂⟩ := hF.polyOn hp off zar hs X t true
  obtain ⟨P₃, h₃, e₃⟩ := ((IsProd.const b).mul hF).polyOn hp off zar hs X t false
  obtain ⟨P₄, h₄, e₄⟩ := hF'.polyOn hp off zar hs X t true
  have wX (o v) (σ : Emb p (K v)) : wt ((X o).comp (loc v)) σ = wt (χ.comp (loc v)) σ := by
    cases o
    · rfl
    · exact (wt_mul_comp ..).trans (by rw [w, add_zero])
  have wts (o v i) (σ : Emb p (K v)) (ψ : Chars G' C) :
      wt (twist (twist (γ v i) (loc v) (X o)) (π.comp (loc v)) ψ) σ = algebraMap C A (k + wt ((χ * ψ.comp π).comp (loc v)) σ) := by
    rw [wt_twist, wt_twist, wX, hγ, wt_mul_comp, map_add, map_add, map_intCast, add_assoc]; rfl
  have mem : ∀ o, X o ∈ Z := Bool.forall_bool.2 ⟨hχ, hκ⟩
  have one (ξ : Chars G C) : ξ * (1 : Chars G' C).comp π = ξ := mul_one ξ
  have key := Blk.density (η := fun v (i : Bool × J v) => twist (γ v i.2) (loc v) (X i.1)) hp Fr full
    ⟨fun v σ => ⟨k + wt (χ.comp (loc v)) σ, fun i => by rw [wt_twist, wX, hγ, map_add, map_intCast]⟩, ?_⟩ ((h₁.mul h₂).sub (h₃.mul h₄)) ψ₀
    (fun v i σ => (int v σ).elim fun n e => ⟨k + n, by rw [wts, e]; simp⟩) hε (m + k.natAbs) ?_ 1 (fun o => (one _).symm ▸ mem o)
    (fun v i => by rw [twist_one]; exact off _ (mem _) _ _)
    fun a => Function.extend (enum (K a.1) t) (cond a.2.1.1 y x a.1 _) 0 a.2.2
  · have inj (v) : (enum (K v) t).Injective := Subtype.val_injective.comp (enumEquiv _ t).injective
    rw [e₁ _ _ x fun v _ _ => (inj v).extend_apply .., e₂ _ _ y fun v _ _ => (inj v).extend_apply ..,
      e₃ _ _ x fun v _ _ => (inj v).extend_apply .., e₄ _ _ y fun v _ _ => (inj v).extend_apply .., one, one] at key
    exact sub_eq_zero.1 key
  · rintro v ⟨o, i⟩ ⟨o', j⟩ n
    have un (ξ : Chars G C) (u) {c d : A} (h : IsUnit c) (e : c * algebraMap C A (ξ (loc v u)) = d) : IsUnit d := e ▸ h.mul ((Units.isUnit _).map _)
    obtain rfl | e := eq_or_ne o o'
    · exact (ne v (i := i) (j := j) (by simpa using n)).imp fun u h => un (X o) u h (sub_mul ..)
    · cases o <;> cases o' <;> try contradiction
      · exact (apart v i j).imp fun u h => un χ u h (by simp [X]; ring)
      · exact (apart v j i).imp fun u h => un χ u h.neg (by simp [X]; ring)
  · intro ψ _ near hi c
    have ex (o v) := exists_ext (Y := fun _ => Fin (half (K v)) → A) (δ := fun i => twist (twist (γ v i) (loc v) (X o)) (π.comp (loc v)) ψ)
      (fun i j e => inj_twist ne v (X o) (mul_right_cancel e)) fun i j => c ⟨v, (o, i), enum _ t j⟩
    choose d hd using ex
    let x (o) : AllPos A K := fun v δ j => d o v δ j • eAll Fr t v δ j
    choose n hn hn' using fun o => deg (X o * ψ.comp π) (d o) (eAll Fr t)
    rw [e₁ _ _ (x false), e₂ _ _ (x true), e₃ _ _ (x false), e₄ _ _ (x true), hn, hn, hn', hn']
    · have := h ψ _ near rfl fun v σ => by
        obtain ⟨l, lt, e⟩ := hi v (Classical.arbitrary _) σ
        rw [wts, ← map_natCast (algebraMap C A), (algebraMap C A).injective.eq_iff] at e
        refine ⟨(l - k).toNat, by omega, ?_⟩
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        push_cast
        exact eq_sub_of_add_eq' e
      simp only [X, cond, mul_right_comm χ κ]
      linear_combination n false * n true * this
    all_goals exact fun v i j => by simp only [x, hd, eAll]

theorem main [IsFiniteZpModule p G] (fit : EdgeOf E loc) (full : Blk.Full loc) (e : IsMult E loc (F · (eAll Fr t)) Θ) (e' : IsMult E loc (F' · (eAll Fr t)) Θ')
    (cross : Cross E Θ Θ') {χ χ' : Chars G C} (hχ : χ ∈ Z) (hχ' : χ' ∈ Z) (same : ∀ v u, χ' (loc v u) = χ (loc v u)) (x y) :
    F' χ x * F χ' y = F χ x * F' χ' y := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨G', _, _, _, _, π, s, hs, hl⟩ := exists_torus (p := p) G
  have full' : Blk.Full fun v => π.comp (loc v) := fun l => (full l).elim fun L h => ⟨L.comp s, fun v u => (hl L _).trans (h v u)⟩
  obtain ⟨ψ₀, int⟩ := Blk.Red.exists_int full' fun v => χ.comp (loc v)
  obtain ⟨r, r0, r1, hr⟩ := exists_ball (p := p) (χ * ψ₀.comp π)
  obtain ⟨m, g, hg, e⟩ := e
  obtain ⟨m', g', hg', e'⟩ := e'
  obtain ⟨ζ⟩ : Nonempty (Roots p C) := inferInstance
  obtain ⟨n, hn⟩ := ((((e ζ).and (e' ζ)).and (E.far_of_near ζ cross)) r r1).exists_forall_of_atTop
  replace hn := hn (2 * n) (by omega) (by simp)
  generalize 2 * n = n at hn
  have θ : ((E.θ ζ n).comp s).comp π = E.θ ζ n := ContinuousMonoidHom.ext fun g =>
    show E.θ ζ n (s (π g)) = _ by rw [E.θ_apply, hl, E.θ_apply]
  have cm (a b : Chars G' C) : (a * b).comp π = a.comp π * b.comp π := rfl
  obtain ⟨ρ, l, hρ⟩ := AnalyticCoordinates.exists_res C A
  have unit (a) (h : ρ a ≠ 0) : IsUnit a := by
    simpa using IsNilpotent.isUnit_add_right_of_commute (IsNilpotent.neg ⟨l, hρ a⟩) (h.isUnit.map (algebraMap C A)) (.all _ _)
  choose κ small unr apart using fun l : ℕ => Blk.Red.exists_unr (ι := fun v => J v × J v) full'
    (fun v i => Units.map (ρ : A →* C) (γ v i.2 Blk.primeUnit₂) / Units.map (ρ : A →* C) (γ v i.1 Blk.primeUnit₂)) (pow_pos r0 (l + 1))
  let u (l) := χ' * (κ l).comp π
  have u_loc (l v a) : (u l / χ) (loc v a) = κ l (π.comp (loc v) a) := by simp [u, same]
  have key (l) (mem : u l ∈ Z) (y) : algebraMap C A ((u l / χ) (g' n)) * F' χ x * F (u l) y = algebraMap C A ((u l / χ) (g n)) * F χ x * F' (u l) y := by
    have triv : E.D ≤ (u l / χ).toMonoidHom.ker := by
      rw [fit.D_eq, Subgroup.closure_le]
      rintro _ ⟨v, a, h, rfl⟩
      exact (u_loc l v a).trans (unr l v a h)
    have := two_sets hp off zar ne hγ hF hF' deg (Fr := Fr) (t := t) hs full' (κ := u l / χ) (ψ₀ := ψ₀ * (E.θ ζ n).comp s) hχ (by simpa using mem)
      (fun v => wt_of_unramified fun a h => triv (fit.mem h)) (fun v i j => ⟨Blk.primeUnit₂, unit _ fun z => apart l v (i, j) 0 ?_⟩)
      (fun v σ => (int v σ).imp fun z h => ?_) r0 (m + m') (a := algebraMap C A ((u l / χ) (g' n))) (b := algebraMap C A ((u l / χ) (g n))) ?_ x y
    · simpa only [mul_div_cancel] using this
    · rw [Blk.twist_apply, u_loc, map_sub, sub_eq_zero, map_mul, AlgHom.commutes] at z
      rw [zpow_zero, Units.val_div_eq_div_val, div_mul_eq_mul_div, div_eq_one_iff_eq (Units.ne_zero _)]
      exact z.symm
    · rw [cm, θ, ← mul_assoc, wt_mul_comp, wt_θ_comp, add_zero]; exact h
    · intro ψ ξ near hξ hi
      obtain ⟨⟨a, b⟩, c⟩ := hn _ (ball_anti (Set.subset_univ _) (mul_mem_ball r1 hr (comp_mem_ball (φ := π) (fun _ _ => Set.mem_univ _) near)))
      have eq : ξ = E.θ ζ n * (χ * ψ₀.comp π * (ψ / (ψ₀ * (E.θ ζ n).comp s)).comp π) := by
        conv_lhs => rw [hξ, ← mul_div_cancel (ψ₀ * (E.θ ζ n).comp s) ψ, cm, cm, θ]
        ac_rfl
      obtain ⟨a, ha⟩ := a ξ eq fun v => high_mono (hi v) (by omega)
      obtain ⟨b, hb⟩ := b ξ eq fun v => high_mono (hi v) (by omega)
      rw [← eq] at c
      have a₁ : F ξ (eAll Fr t) = a * Θ ξ := by simpa using ha 1 fun _ _ => rfl
      have b₁ : F' ξ (eAll Fr t) = b * Θ' ξ := by simpa using hb 1 fun _ _ => rfl
      beta_reduce at ha hb
      rw [ha _ triv, hb _ triv, a₁, b₁, Algebra.smul_def, Algebra.smul_def]
      linear_combination algebraMap C A ((u l / χ) (g' n)) * algebraMap C A ((u l / χ) (g n)) * a * b * c _ triv
  have hU := (affinoid_ball (p := p) (G := G') (C := C) r1).affine χ' π
  set U := (fun ψ : Chars G' C => χ' * ψ.comp π) '' ball C .univ r
  have mem : χ' ∈ Z ∩ U := ⟨hχ', 1, one_mem_ball r0.le, mul_one χ'⟩
  have hu (l) : u l ∈ U := ⟨_, ball_mono (pow_le_of_le_one r0.le r1.le l.succ_ne_zero) (small l), rfl⟩
  have lim (g) : Tendsto (fun l => (u l g : C)) atTop (𝓝 (χ' g)) := by
    have : Tendsto (fun l => (κ l (π g) : C)) atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ => norm_nonneg _) (fun l => small l _ trivial) ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).comp (tendsto_add_atTop_nat 1))
    simpa [u] using this.const_mul (χ' g : C)
  have mono {g} (h : g ∈ ⨆ v, (loc v).toMonoidHom.range) : Tendsto (fun l => algebraMap C A ((u l / χ) g)) atTop (𝓝 1) := by
    have : χ' g = χ g := (iSup_le (a := χ'.toMonoidHom.eqLocus χ.toMonoidHom) fun v => by rintro _ ⟨a, rfl⟩; exact same v a) h
    simpa [this, Function.comp_def] using ((continuous_algebraMap C A).tendsto _).comp ((lim g).div_const (χ g : C))
  choose sec hsec at' using fun v i j => (Blk.isFam_twist hU (γ v i) (loc v)).exists_sec hp mem.2 (off _ hχ' v i).2 (y v _ j)
  choose Y hY using fun (ψ : Chars G C) v => exists_ext (Y := fun δ : (K v)ˣ →ₜ* Aˣ => Fin (half (K v)) → H δ) (inj_twist (loc := loc) ne v ψ) fun i j => sec v i j ψ
  have go {F} (h : IsProd loc Z γ F) := h.tendsto hU mem (s := Y) (y := y) (by simpa only [hY] using hsec) (by simpa only [hY] using at') hu lim
  obtain ⟨q, a, b, c⟩ := zar U hU χ' mem
  simpa using tendsto_nhds_unique_of_eventuallyEq (((mono (hg' n)).mul_const (F' χ x)).mul (go hF)) (((mono (hg n)).mul_const (F χ x)).mul (go hF'))
    (((a.tendsto (.of_forall hu) mem.2 lim).eventually_ne b).mono fun l h => key l (c _ (hu l) h) _)

end ArtinSoluble.L.Multivectors.ArtinFormalismRatio
