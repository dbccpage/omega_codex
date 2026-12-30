import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.ArithmeticFiniteness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteTestDetection
open ArtinGalois.Z ArtinSoluble
open ArtinGalois.ArithmeticCohomologyFiniteness (Gam)
open ArtinSoluble.Z.K (cob prism)

theorem mem_Gam {K : Type} [Field K] [NumberField K] {N : ℕ} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {a : FiniteAdelicGeneralLinear₂ K N}
    {γ : GL (Fin N) K} : γ ∈ Gam U a ↔ a⁻¹ * iK K N γ * a ∈ U := by
  simp [Gam]

section retr
variable {G : Type} [Group G] (H : Subgroup G)
def ro (g : G) : G := g * (QuotientGroup.mk (s := H) g⁻¹ : G ⧸ H).out

theorem cosetRetraction_mem (g : G) : ro H g ∈ H := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
  simp [ro, hh]

theorem cosetRetraction_mul₃ {γ : G} (hγ : γ ∈ H) (g : G) : ro H (γ * g) = γ * ro H g := by
  unfold ro
  have : (QuotientGroup.mk ((γ * g)⁻¹) : G ⧸ H) = QuotientGroup.mk g⁻¹ :=
    QuotientGroup.eq.2 (by simpa [mul_assoc] using hγ)
  rw [this, mul_assoc]
end retr

theorem prism_zero {I A : Type*} [AddCommGroup A] (f g : I → I) (s : List I) :
    prism f g (fun _ => (0 : A)) s = 0 := by
  have := ArtinSoluble.Z.K.prism_sub (c := fun _ => (0 : A)) (c' := fun _ => (0 : A)) f g s
  simpa using this

theorem prism_equiv {I A : Type*} [AddCommGroup A] (φ f g : I → I) (hf : ∀ x, f (φ x) = φ (f x))
    (hg : ∀ x, g (φ x) = φ (g x)) (L : A →+ A) (s : List I) :
    ∀ c c' : List I → A, (∀ t, L (c (t.map φ)) = c' t) → L (prism f g c (s.map φ)) = prism f g c' s := by
  induction s with
  | nil => intro c c' _; simp [prism]
  | cons x s ih =>
    intro c c' h
    simp only [List.map_cons, prism]
    rw [map_sub]
    congr 1
    · have e : (s.map φ).map g = (s.map g).map φ := by simp [List.map_map, Function.comp_def, hg]
      rw [hf, hg, e]
      simpa using h (f x :: g x :: s.map g)
    · refine ih _ _ fun t => ?_
      rw [hf]
      simpa using h (f x :: t)

def vm {δ : Type} [Fintype δ] (M : Matrix δ δ ℂ) : (δ → ℂ) →+ (δ → ℂ) :=
  AddMonoidHom.mk' (fun v => v ᵥ* M) fun a b => by simp [Matrix.add_vecMul]

section loc
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N))

theorem local_prim (a : FiniteAdelicGeneralLinear₂ K N) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) (hθ : ArtinSoluble.L.Op.IsComplexCochain V U θ) (hc : cob θ = 0)
    (β₀ : List (Gam U a) → δ → ℂ) (h0 : β₀ [] = 0)
    (heq : ∀ (γ : Gam U a) t, β₀ (t.map (γ * ·)) ᵥ* V γ = β₀ t)
    (hcob : ∀ t, θ (t.map (↑)) a = cob β₀ t) :
    ∃ B : List (GL (Fin N) K) → δ → ℂ, B [] = 0 ∧
      (∀ γ : Gam U a, ∀ s, B (s.map ((γ : GL (Fin N) K) * ·)) ᵥ* V γ = B s) ∧ ∀ s, θ s a = cob B s := by
  let ι : GL (Fin N) K → GL (Fin N) K := fun g => ro (Gam U a) g
  let rr : GL (Fin N) K → Gam U a := fun g => ⟨ro (Gam U a) g, cosetRetraction_mem (Gam U a) g⟩
  let ca : List (GL (Fin N) K) → δ → ℂ := fun s => θ s a
  have hca : ∀ (γ : Gam U a) t, ca (t.map ((γ : GL (Fin N) K) * ·)) ᵥ* V γ = ca t := by
    intro γ t
    have hu : a⁻¹ * iK K N γ * a ∈ U := mem_Gam.1 γ.2
    have e : iK K N γ * a = a * (a⁻¹ * iK K N γ * a) := by group
    have := hθ.left γ t a
    rw [e, hθ.right _ hu] at this
    exact this
  have hcc : ∀ t, cob ca t = 0 := fun t => by
    show cob (fun t => θ t a) t = 0
    rw [← ArtinSoluble.Z.K.cob_apply, hc]; rfl
  refine ⟨fun s => β₀ (s.map rr) + prism ι id ca s, ?_, ?_, ?_⟩
  · show β₀ [] + prism ι id ca [] = 0
    simp [prism, h0]
  · intro γ s
    have hr : (s.map ((γ : GL (Fin N) K) * ·)).map rr = (s.map rr).map (γ * ·) := by
      simp only [List.map_map]
      congr 1
      funext g
      exact Subtype.ext (cosetRetraction_mul₃ (Gam U a) γ.2 g)
    show (β₀ _ + prism ι id ca _) ᵥ* V γ = _
    rw [Matrix.add_vecMul, hr, heq]
    congr 1
    exact prism_equiv ((γ : GL (Fin N) K) * ·) ι id (fun x => cosetRetraction_mul₃ (Gam U a) γ.2 x) (fun _ => rfl) (vm (V γ)) s ca ca
      (fun t => hca γ t)
  · intro s
    have h1 : cob (fun t => β₀ (t.map rr) + prism ι id ca t) s =
        cob (fun t => β₀ (t.map rr)) s + cob (prism ι id ca) s := ArtinSoluble.Z.K.cob_add
    rw [h1, ← ArtinSoluble.Z.K.cob_map, ← hcob, ArtinSoluble.Z.K.cob_prism]
    have h2 : prism ι id (cob ca) s = 0 := by
      have : cob ca = fun _ => 0 := funext hcc
      rw [this, prism_zero]
    rw [h2, List.map_map]
    simp only [List.map_id]
    show θ s a = θ (s.map _) a + (θ s a - θ (s.map ι) a - 0)
    have : ((↑) ∘ rr : GL (Fin N) K → GL (Fin N) K) = ι := rfl
    rw [this]; abel
end loc
end ArtinGaloisProofs.FiniteTestDetection
