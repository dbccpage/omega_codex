import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ArithmeticFiniteness.DetectingSimplices
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ArithmeticFiniteness.Shapiro
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.LatticeLengthInvariance
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteTestDetection
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinGalois.ArithmeticCohomologyFiniteness (Gam ArithFin)
open ArtinSoluble.Z.K (cob prism)

section glob
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N))

theorem th_equiv {θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ} (hθ : ArtinSoluble.L.Op.IsComplexCochain V U θ) {a : FiniteAdelicGeneralLinear₂ K N} {γ : GL (Fin N) K}
    (hγ : γ ∈ Gam U a) (t : List (GL (Fin N) K)) : θ (t.map (γ * ·)) a ᵥ* V γ = θ t a := by
  have hu : a⁻¹ * iK K N γ * a ∈ U := mem_Gam.1 hγ
  have e : iK K N γ * a = a * (a⁻¹ * iK K N γ * a) := by group
  have := hθ.left γ t a
  rw [e, hθ.right _ hu] at this
  exact this

theorem indep {a : FiniteAdelicGeneralLinear₂ K N} (B : List (GL (Fin N) K) → δ → ℂ)
    (hBe : ∀ γ : Gam U a, ∀ s, B (s.map ((γ : GL (Fin N) K) * ·)) ᵥ* V γ = B s)
    {g g' : GL (Fin N) K} {u u' : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ U) (hu' : u' ∈ U)
    (e : iK K N g * a * u = iK K N g' * a * u') (s : List (GL (Fin N) K)) :
    B (s.map (g⁻¹ * ·)) ᵥ* V g⁻¹ = B (s.map (g'⁻¹ * ·)) ᵥ* V g'⁻¹ := by
  have hγ : g'⁻¹ * g ∈ Gam U a := by
    rw [mem_Gam]
    have : a⁻¹ * iK K N (g'⁻¹ * g) * a = u' * u⁻¹ := by
      rw [map_mul, map_inv]
      calc a⁻¹ * ((iK K N g')⁻¹ * iK K N g) * a = a⁻¹ * (iK K N g')⁻¹ * (iK K N g * a * u) * u⁻¹ := by group
        _ = a⁻¹ * (iK K N g')⁻¹ * (iK K N g' * a * u') * u⁻¹ := by rw [e]
        _ = u' * u⁻¹ := by group
    rw [this]; exact U.mul_mem hu' (U.inv_mem hu)
  have h := hBe ⟨_, hγ⟩ (s.map (g⁻¹ * ·))
  have hl : (s.map (g⁻¹ * ·)).map ((g'⁻¹ * g) * ·) = s.map (g'⁻¹ * ·) := by
    simp only [List.map_map]; congr 1; funext x; simp [Function.comp, mul_assoc]
  simp only [hl] at h
  rw [← h, Matrix.vecMul_vecMul, ← map_mul]
  congr 2; group

def InDoubleCosetOfRepresentative (A : Finset (FiniteAdelicGeneralLinear₂ K N)) (x a : FiniteAdelicGeneralLinear₂ K N) : Prop := a ∈ A ∧ ∃ γ : GL (Fin N) K, ∃ u ∈ U, x = iK K N γ * a * u

def rep (A : Finset (FiniteAdelicGeneralLinear₂ K N)) (x : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N := Classical.epsilon (InDoubleCosetOfRepresentative U A x)

theorem rep_inv (A : Finset (FiniteAdelicGeneralLinear₂ K N)) (x : FiniteAdelicGeneralLinear₂ K N) (γ : GL (Fin N) K) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ U) :
    rep U A (iK K N γ * x * u) = rep U A x := by
  unfold rep
  congr 1
  funext a
  apply propext
  unfold InDoubleCosetOfRepresentative
  constructor
  · rintro ⟨ha, γ', u', hu', e⟩
    refine ⟨ha, γ⁻¹ * γ', u' * u⁻¹, U.mul_mem hu' (U.inv_mem hu), ?_⟩
    rw [map_mul, map_inv]
    calc x = (iK K N γ)⁻¹ * (iK K N γ * x * u) * u⁻¹ := by group
      _ = (iK K N γ)⁻¹ * (iK K N γ' * a * u') * u⁻¹ := by rw [e]
      _ = _ := by group
  · rintro ⟨ha, γ', u', hu', e⟩
    refine ⟨ha, γ * γ', u' * u, U.mul_mem hu' hu, ?_⟩
    rw [map_mul, e]; group

theorem glob (A : Finset (FiniteAdelicGeneralLinear₂ K N)) (hA : ∀ x, ∃ g ∈ A, ∃ γ : GL (Fin N) K, ∃ u ∈ U, x = iK K N γ * g * u)
    (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) (hθ : ArtinSoluble.L.Op.IsComplexCochain V U θ) (B : FiniteAdelicGeneralLinear₂ K N → List (GL (Fin N) K) → δ → ℂ)
    (hB : ∀ a ∈ A, B a [] = 0 ∧ (∀ γ : Gam U a, ∀ s, B a (s.map ((γ : GL (Fin N) K) * ·)) ᵥ* V γ = B a s) ∧
      ∀ s, θ s a = cob (B a) s) :
    ∃ β, ArtinSoluble.L.Op.IsComplexCochain V U β ∧ θ = cob β := by
  have spec : ∀ x, InDoubleCosetOfRepresentative U A x (rep U A x) := fun x => by
    obtain ⟨g, hg, γ, u, hu, e⟩ := hA x
    exact Classical.epsilon_spec (p := InDoubleCosetOfRepresentative U A x) ⟨g, hg, γ, u, hu, e⟩
  choose gg uu huu hxx using fun x => (spec x).2
  let β : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ := fun s x => B (rep U A x) (s.map ((gg x)⁻¹ * ·)) ᵥ* V (gg x)⁻¹
  have beq : ∀ x h u, u ∈ U → x = iK K N h * rep U A x * u → ∀ s,
      β s x = B (rep U A x) (s.map (h⁻¹ * ·)) ᵥ* V h⁻¹ := by
    intro x h u hu e s
    exact indep V U _ (hB _ (spec x).1).2.1 (huu x) hu ((hxx x).symm.trans e) s
  refine ⟨β, ⟨?_, ?_, ?_⟩, ?_⟩
  · funext x
    show B (rep U A x) ([].map _) ᵥ* _ = 0
    rw [List.map_nil, (hB _ (spec x).1).1, Matrix.zero_vecMul]
  · intro γ s x
    have hr : rep U A (iK K N γ * x) = rep U A x := by
      simpa using rep_inv U A x γ U.one_mem
    have e : iK K N γ * x = iK K N (γ * gg x) * rep U A (iK K N γ * x) * uu x := by
      calc iK K N γ * x = iK K N γ * (iK K N (gg x) * rep U A x * uu x) := by rw [← hxx x]
        _ = _ := by rw [hr, map_mul]; simp only [mul_assoc]
    rw [beq _ _ _ (huu x) e, hr]
    have hl : (s.map (γ * ·)).map ((γ * gg x)⁻¹ * ·) = s.map ((gg x)⁻¹ * ·) := by
      simp only [List.map_map]; congr 1; funext y; simp [Function.comp, mul_assoc]
    rw [hl, Matrix.vecMul_vecMul, ← map_mul]
    show _ = B (rep U A x) (s.map ((gg x)⁻¹ * ·)) ᵥ* V (gg x)⁻¹
    congr 2; group
  · intro u hu s x
    have hr : rep U A (x * u) = rep U A x := by
      simpa using rep_inv U A x 1 hu
    have e : x * u = iK K N (gg x) * rep U A (x * u) * (uu x * u) := by
      rw [hr, ← mul_assoc, ← hxx x]
    rw [beq _ _ _ (U.mul_mem (huu x) hu) e, hr]
  · funext s x
    rw [ArtinSoluble.Z.K.cob_apply]
    have hf : (fun t => β t x) = fun t => vm (V (gg x)⁻¹) (B (rep U A x) (t.map ((gg x)⁻¹ * ·))) := rfl
    rw [hf, ← ArtinSoluble.Z.K.map_cob, ← ArtinSoluble.Z.K.cob_map, ← (hB _ (spec x).1).2.2]
    show θ s x = θ (s.map ((gg x)⁻¹ * ·)) (rep U A x) ᵥ* V (gg x)⁻¹
    have hx : iK K N (gg x)⁻¹ * x = rep U A x * uu x := by
      calc iK K N (gg x)⁻¹ * x = iK K N (gg x)⁻¹ * (iK K N (gg x) * rep U A x * uu x) := by rw [← hxx x]
        _ = _ := by rw [map_inv]; group
    have := hθ.left (gg x)⁻¹ s x
    rw [hx, hθ.right _ (huu x)] at this
    exact this.symm
end glob

theorem finTest_of (hAr : ArithFin) : FinTest := by
  unfold FinTest
  intro K _ _ N X E _ _ e Φ 𝒱 k eq hM hS
  obtain ⟨A, hA⟩ := ArtinGaloisProofs.z4trunc.comp_fin X.U X.opn
  choose T hT using fun a => hAr K N X E e Φ 𝒱 k eq hM hS a
  refine ⟨A.biUnion fun a => (T a).image fun t => (t.map (↑), a), fun θ h1 h2 h3 h4 => ?_⟩
  have loc : ∀ a, ∃ B : List (GL (Fin N) K) → (E → 𝒱.d) → ℂ, a ∈ A → (B [] = 0 ∧
      (∀ γ : Gam X.U a, ∀ s, B (s.map ((γ : GL (Fin N) K) * ·)) ᵥ* ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k γ = B s) ∧
      ∀ s, θ s a = cob B s) := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨β₀, h0, he, hc⟩ := hT a (fun t => θ (t.map (↑)) a)
        (by show θ ([].map _) a = 0; rw [List.map_nil, h1.nil]; rfl)
        (fun γ t => by
          show θ ((t.map (γ * ·)).map (↑)) a ᵥ* _ = θ (t.map (↑)) a
          have : (t.map (γ * ·)).map ((↑) : Gam X.U a → GL (Fin N) K) = (t.map (↑)).map ((γ : GL (Fin N) K) * ·) := by
            simp [List.map_map, Function.comp_def]
          rw [this]; exact th_equiv _ X.U h1 γ.2 _)
        (by
          funext t
          show cob (fun t => θ (t.map (↑)) a) t = 0
          have hm := ArtinSoluble.Z.K.cob_map (Subtype.val : Gam X.U a → GL (Fin N) K) (fun u => θ u a) t
          beta_reduce at hm
          rw [← hm, ← ArtinSoluble.Z.K.cob_apply, h2]; rfl)
        (fun t ht => by
          show θ (t.map (↑)) a = 0
          rw [h3 _ (by simpa using ht)]; rfl)
        (fun t ht => h4 (t.map (↑), a) (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image_of_mem _ ht⟩))
      obtain ⟨B, hB0, hBe, hBc⟩ := local_prim (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U a θ h1 h2 β₀ h0 he (fun t => congrFun hc t)
      exact ⟨B, fun _ => ⟨hB0, hBe, hBc⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose B hB using loc
  exact glob _ X.U A hA θ h1 B hB
end ArtinGaloisProofs.FiniteTestDetection
