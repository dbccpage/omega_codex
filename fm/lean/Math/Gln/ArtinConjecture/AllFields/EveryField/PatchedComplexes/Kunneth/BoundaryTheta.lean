import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryZeta
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Theta
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open _root_.ArtinAllFields.Cx Lc IsLocalRing
open _root_.ArtinAllFields.EF.Op.Bd.CentralCharacter₄
variable {p : ℕ} [Fact p.Prime] (n n' : ℕ) [NeZero n] [NeZero n']
section
variable {K R P Z : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace Z] (X : Side p K)

def PatchedKunneth.BdRule (b : Bool) (T : Set (Pl K)) (c : ∀ N, [NeZero N] → Ker N N K R) (ψ : (Af K)ˣ → R) (ι : (P → Z) → (Af K)ˣ) (m : Set (P → Z × Z) → R) (u : R) : Prop :=
  ∀ S ⊆ T, ∀ (ω₁ ω₂ : (Af K)ˣ → Rˣ) (𝒵₁ 𝒵₂ : Set ((Af K)ˣ × R)), IsLocallyConstant (ω₁ ∘ ι) → IsLocallyConstant (ω₂ ∘ ι) →
    (∀ z, (ι z, (ω₁ (ι z))⁻¹.val) ∈ 𝒵₁ ∧ (ι z, (ω₂ (ι z))⁻¹.val) ∈ 𝒵₂) →
    ∀ la len (la₁ la₂ : ℕ → (Af K)ˣ → R), IsClassFn T la → (∀ a, IsClassFn T (la₁ a) ∧ IsClassFn T (la₂ a)) →
    ∀ r, (∀ x y, (integ m fun z => (ω₁ (ι (Prod.fst ∘ z))).val * (ω₂ (ι (Prod.snd ∘ z))).val * la (x / ι (Prod.fst ∘ z) ^ n * (y / ι (Prod.snd ∘ z) ^ n'))) =
      r * ∑ a ∈ .range len, la₁ a x * la₂ a y) →
    (Oper.zeta X S T (c (n + n')) (la * ψ)).HasBd b 𝒵₁ 𝒵₂ len (fun a => (u * r) • Oper.zeta X S T (c n) (la₁ a * ψ)) fun a => Oper.zeta X S T (c n') (la₂ a * ψ)

variable {n n' X} in
theorem PatchedKunneth.BdRule.char [CompactSpace Z] {b S T ψ m} {c : ∀ N, [NeZero N] → Ker N N K R} {ι : (P → Z) → _} {u : R} (h : BdRule n n' X b T c ψ ι m u) (d : Kron.IsDist .univ m) (le : S ⊆ T)
    {la ω₁ ω₂ : (Af K)ˣ →* Rˣ} {𝒵₁ 𝒵₂ : Set ((Af K)ˣ × R)} (l₁ : IsLocallyConstant (ω₁ ∘ ι)) (l₂ : IsLocallyConstant (ω₂ ∘ ι)) (ct : Continuous ι)
    (mem : ∀ z, (ι z, (ω₁ (ι z))⁻¹.val) ∈ 𝒵₁ ∧ (ι z, (ω₂ (ι z))⁻¹.val) ∈ 𝒵₂) (cl : IsClassFn T la) :
    (Oper.zeta X S T (c (n + n')) fun x => la x * ψ x).HasBd b 𝒵₁ 𝒵₂ 1
      (fun _ => (u * integ m fun z => ((ω₁ / la ^ n) (ι (Prod.fst ∘ z))).val * ((ω₂ / la ^ n') (ι (Prod.snd ∘ z))).val) • Oper.zeta X S T (c n) fun x => la x * ψ x)
      fun _ => Oper.zeta X S T (c n') fun x => la x * ψ x := by
  have k := classFn_val cl
  refine h S le ω₁ ω₂ _ _ l₁ l₂ mem (fun x => la x) 1 (fun _ x => la x) (fun _ x => la x) k (fun _ => ⟨k, k⟩) _ fun x y => ?_
  have s := isSchwartz_of_isLocallyConstant_compact (smooth_pair (f := fun z => (ω₁ / la ^ n) (ι z)) (g := fun z => (ω₂ / la ^ n') (ι z))
    (l₁.div ((cl.1.comp_continuous ct).comp (· ^ n))) (l₂.div ((cl.1.comp_continuous ct).comp (· ^ n'))))
  rw [Finset.sum_range_one, mul_comm, ← smul_eq_mul, ← integ_smul d s]
  have key (z z') : ω₁ z * ω₂ z' * la (x / z ^ n * (y / z' ^ n')) = la x * la y * ((ω₁ / la ^ n) z * (ω₂ / la ^ n') z') := by
    apply Additive.ofMul.injective
    simp only [MonoidHom.div_apply, MonoidHom.pow_apply, map_mul, map_div, map_pow, ofMul_mul, ofMul_div, ofMul_pow]
    module
  exact congrArg (integ m) (funext fun _ => congrArg Units.val (key _ _))

theorem PatchedKunneth.bdRule_tame (b) : ∃ u : ℤ_[p]ˣ, ∀ (A R P Z : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (φ : A →+* R) T χ (c : ∀ N, [NeZero N] → Ker N N K A) (ψ : (Af K)ˣ →* Aˣ) (ι : (P → Z) → (Af K)ˣ) (m m₀ : Set (P → Z × Z) → A) (r : A), Continuous ι →
    (∀ z, part (wild p K)ᶜ (ι z) = 1) → Kron.IsDist .univ m₀ → (∀ U, IsClopen U → m U = r * m₀ U) →
    (∀ N [NeZero N] la, IsClassFn T la → EF.Op.IsZeta X T χ (c N) (la * fun x => (ψ (part (wild p K)ᶜ x)).val)) →
    EF.Op.Bd.HasFace X T b χ n n' (fun U => m ((fun z => (ι (Prod.fst ∘ z), ι (Prod.snd ∘ z))) ⁻¹' U)) c →
    BdRule n n' X b T (fun N _ => (φ ∘ c N ·)) (fun x => φ (ψ (part (wild p K)ᶜ x)).val) ι (fun U => φ (m₀ U)) (u.val • φ r) := by
  obtain ⟨u, B⟩ := Oper.hasBd_zeta X n n' b
  refine ⟨u, fun A R P Z _ _ _ _ _ _ _ φ T χ c ψ ι m m₀ r ct w d eq ze fa S le ω₁ ω₂ 𝒵₁ 𝒵₂ l₁ l₂ mem la len la₁ la₂ hl cl r' sum => ?_⟩
  replace ze (N) [NeZero N] := ze N 1 (classFn_const 1)
  rw [one_mul] at ze
  have D₀ : Kron.IsDist .univ fun U => φ (m₀ U) := d.map φ.toAddMonoidHom
  have E (U) (t : Kron.IsTest .univ U) : φ (m U) = φ r * φ (m₀ U) := by rw [eq U t.isClopen, map_mul]
  have D : Kron.IsDist .univ fun U => φ (m U) := (D₀.const_mul (φ r)).congr E
  have tw {la} (h : IsClassFn T la) := twFn_mul h ((ze n).map φ).cls
  rw [smul_mul_assoc]
  refine B R (P → Z × Z) S T _ (fun N _ => (φ ∘ c N ·)) (fun z => (ι (Prod.fst ∘ z), ι (Prod.snd ∘ z))) _ le (by fun_prop) (fun _ => ⟨w _, w _⟩) D
    (fa.map (ze n).lev (ze n).nil (fun N _ => (ze N).ker) φ) ω₁ ω₂ _ _ (smooth_pair l₁ l₂) (fun _ => ⟨.inr (mem _).1, .inr (mem _).2⟩) _ len _ _
    (fun N _ => { (ze N).map φ with cls := tw hl }) (fun a => ⟨tw (cl a).1, tw (cl a).2⟩) _ fun x y => ?_
  have s := isSchwartz_of_isLocallyConstant_compact ((smooth_pair l₁ l₂).mul (hl.1.comp_continuous (f := fun z : P → Z × Z => x / ι (Prod.fst ∘ z) ^ n * (y / ι (Prod.snd ∘ z) ^ n')) (by fun_prop)))
  refine .trans (congrArg _ (funext fun z => ?_)) ((integ_smul D s (φ (ψ (part (wild p K)ᶜ x)).val * φ (ψ (part (wild p K)ᶜ y)).val)).trans ?_)
  · simp only [Pi.mul_apply, Function.comp_apply, map_mul, map_div, map_pow, w, one_pow, div_one, Units.val_mul, smul_eq_mul]; ring
  · rw [integ_congr s fun U t _ => E U t, integ_mul_left D₀.empty s]
    erw [sum x y]
    simp only [smul_eq_mul, Finset.mul_sum, Function.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
end

open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Witt)
variable {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K] [Fact (7 ≤ p)]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} (𝔰 : EF.Op.Stage Q K F) (X : Side p K)

theorem PatchedKunneth.bdRule_theta : ∃ (w : (Witt p)ˣ) (u : Bool → ℤ_[p]ˣ), ∀ (Λ A : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] (τ : 𝔰.Twist Λ A) b, ∃ e : ℤˣ,
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : A →+* R) T, τ.IsGlobal T → BdRule n n' X b T (fun N _ => (φ ∘ τ.ker X N ·)) (fun x => φ (τ.tame x)) 𝔰.cen
      (fun U => φ (EF.Op.kappaAll F n n' τ.𝔟 τ.s U)) ((u b).val • φ (e.val * algebraMap Λ A (algebraMap _ Λ w.val))) := by
  choose u B using bdRule_tame n n' X
  obtain ⟨w, H⟩ := hasFace n n' 𝔰 X
  refine ⟨w, u, fun Λ A _ _ _ _ _ _ _ _ _ τ b => ?_⟩
  obtain ⟨e, m, eq, H⟩ := H Λ A τ b
  exact ⟨e, fun R _ _ φ T g => B b A R P (Z2 p)ˣ φ T τ.χ (τ.ker X) τ.ψ 𝔰.cen m _ _ (continuous_cen 𝔰) (part_cen 𝔰)
    (EF.Op.isUnitDist_kappaAll (Q := Q) (F := F) (a := n) (b := n') (𝔟 := τ.𝔟) (s := τ.s) (root 𝔰 X)).dist eq (fun N _ _ h => τ.isZeta N X g h) (H T g.1)⟩

end ArtinAllFields.EF.Sh
