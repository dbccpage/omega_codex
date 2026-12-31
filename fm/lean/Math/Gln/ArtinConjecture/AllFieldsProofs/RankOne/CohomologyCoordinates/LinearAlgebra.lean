import Mathlib
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Generators
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Local
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Matrix
namespace ArtinAllFieldsProofs.CohomologyCoordinates
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA ArtinAllFields.EF.MC Module

theorem exists_minor_of_le {k G : Type} [Field k] {n N : ℕ} (T : (Fin n → k) →ₗ[k] (G → k))
    (hN : N ≤ finrank k (LinearMap.range T)) :
    ∃ (g : Fin N → G) (s : Fin N → Fin n), (Matrix.of fun i j => T (Pi.single (s j) 1) (g i)).det ≠ 0 := by
  classical
  set ρ : G → Fin n → k := fun g l => T (Pi.single l 1) g with hρ
  have hT (a : Fin n → k) (g : G) : T a g = ∑ l, a l * ρ g l := by
    conv_lhs => rw [show a = ∑ l, a l • Pi.single l (1 : k) by ext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, Finset.sum_apply, ρ]
  obtain ⟨f, mem, sp, ind⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range ρ)
  choose g₀ hg₀ using mem
  have hc (g : G) : ∃ c : Fin (finrank k (Submodule.span k (Set.range ρ))) → k, ∑ i, c i • f i = ρ g :=
    (Submodule.mem_span_range_iff_exists_fun k).1 (by rw [sp]; exact Submodule.subset_span ⟨g, rfl⟩)
  choose c hc using hc
  let B : (Fin n → k) →ₗ[k] (Fin (finrank k (Submodule.span k (Set.range ρ))) → k) := (Matrix.of fun i l => f i l).mulVecLin
  let Q : (Fin (finrank k (Submodule.span k (Set.range ρ))) → k) →ₗ[k] (G → k) := (Matrix.of fun g i => c g i).mulVecLin
  have hQB : T = Q ∘ₗ B := by
    refine LinearMap.ext fun a => funext fun g => ?_
    rw [hT, ← hc g]
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Q, B,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hd : N ≤ finrank k (Submodule.span k (Set.range ρ)) := by
    refine hN.trans ?_
    rw [hQB, LinearMap.range_comp]
    refine (Submodule.finrank_map_le _ _).trans ?_
    exact (Submodule.finrank_le _).trans (Module.finrank_fin_fun k).le
  let D : Matrix (Fin N) (Fin n) k := Matrix.of fun i l => f (Fin.castLE hd i) l
  have li : ∀ y, y ᵥ* D = 0 → y = 0 := by
    intro y hy
    have := (Fintype.linearIndependent_iff.1 (ind.comp _ (Fin.castLE_injective hd))) y (by
      ext l; have := congrFun hy l
      simpa [Matrix.vecMul, dotProduct, D, Finset.sum_apply, mul_comm] using this)
    funext i; exact this i
  obtain ⟨s, hs⟩ := ArtinAllFields.EF.MC.Det.exists_minor li
  refine ⟨fun i => g₀ (Fin.castLE hd i), s, ?_⟩
  convert hs using 2
  ext i j
  simp [D, ← hg₀, ρ]

variable {G Λ A k : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [IsCNL Λ] [CommRing A] [Field k]

def pairForm (b : G → A) (g₀ g : G) : Form G Unit A := Finsupp.single (g, ()) (b g₀) - Finsupp.single (g₀, ()) (b g)

theorem val_pairForm (b : G → A) (g₀ g : G) (z : G → Unit → A) : (pairForm b g₀ g).val z = b g₀ * z g () - b g * z g₀ () := by
  rw [pairForm, Form.val, Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), Finsupp.sum_single_index (zero_mul _),
    Finsupp.sum_single_index (zero_mul _)]

theorem val_map_pairForm (b : G → A) (g₀ g : G) (φ : A →+* k) (z : G → Unit → k) :
    ((pairForm b g₀ g).map φ).val z = φ (b g₀) * z g () - φ (b g) * z g₀ () := by
  rw [Form.map, Form.val, Finsupp.sum_mapRange_index (fun _ => zero_mul _), pairForm,
    Finsupp.sum_sub_index (fun _ _ _ => by rw [map_sub, sub_mul]), Finsupp.sum_single_index (by rw [map_zero, zero_mul]),
    Finsupp.sum_single_index (by rw [map_zero, zero_mul])]

theorem exists_coords (r : MatRep G Unit Λ) (a : Λ →+* A) (φ : A →+* k) {m n : ℕ}
    {D : Matrix (Fin m) (Fin n) Λ} {u : G → Matrix Unit (Fin n) Λ} (P : Presents (r.cocycleFam Λ ∅) D u)
    {X : Matrix (Fin n) (Fin m) Λ} {Δ : Λ} (hX : D * X = Δ • 1) (hΔ : φ (a Δ) ≠ 0)
    {g₀ : G} (h₀ : φ (a (r g₀ () ())) ≠ 1) {N : ℕ} (hN : m + N + 1 ≤ n) :
    ∃ (c : Fin N → Form G Unit A) (z : Fin N → contCocycles Λ r.lin ∅),
      (∀ i (v : Unit → A), (c i).val (fun g => (r g).map a *ᵥ v - v) = 0) ∧
      (∀ i (v : Unit → k), ((c i).map φ).val (fun g => (r g).map (φ.comp a) *ᵥ v - v) = 0) ∧
      (Matrix.of fun i j => ((c i).map φ).on (φ.comp a) r (z j)).det ≠ 0 := by
  classical
  set f₀ : Λ →+* k := φ.comp a with hf₀
  obtain ⟨y, L, H⟩ := CohomologyPosition.CocycleGenerators.exists_gens P hX
  letI : Algebra Λ k := f₀.toAlgebra
  have sm (x : Λ) (c : k) : x • c = f₀ x * c := by rw [Algebra.smul_def]; rfl
  have hΔ' : f₀ Δ ≠ 0 := hΔ
  have hβ₀ : f₀ (r g₀ () ()) - 1 ≠ 0 := sub_ne_zero.2 h₀
  let β : G → k := fun g => f₀ (r g () ()) - 1
  let W : Matrix G (Fin n) k := Matrix.of fun g l => f₀ ((y l).1 g ())
  let Φ : (G → k) →ₗ[k] (G → k) :=
    { toFun := fun z g => β g₀ * z g - β g * z g₀
      map_add' := fun z z' => by ext g; simp only [Pi.add_apply]; ring
      map_smul' := fun c z => by ext g; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let T := Φ ∘ₗ W.mulVecLin
  let Dk : Matrix (Fin m) (Fin n) k := D.map f₀
  let U : Matrix G (Fin n) k := Matrix.of fun g j => f₀ (u g () j)
  let K₀ := LinearMap.ker Dk.mulVecLin
  let Bm : K₀ →ₗ[k] (G → k) := U.mulVecLin ∘ₗ K₀.subtype
  have mvecD (x : Fin n → k) : mvec D x = Dk *ᵥ x := by
    ext i; simp [mvec, Matrix.mulVec, dotProduct, sm, Dk]
  have mvecU (x : Fin n → k) (g : G) : mvec (u g) x () = (U *ᵥ x) g := by
    simp [mvec, Matrix.mulVec, dotProduct, sm, U]
  have inK (x : K₀) : x.1 ∈ {x : Fin n → k | mvec D x = 0} := by
    show mvec D x.1 = 0; rw [mvecD]; exact x.2
  have mem (x : K₀) : (fun t => mvec (u t) x.1) ∈ contCocycles Λ (r.tensor k) ∅ := (P k).mapsTo (inK x)
  have inj : Function.Injective Bm := by
    intro x x' h
    refine Subtype.ext ((P k).injOn (inK x) (inK x') (funext fun t => funext fun i => ?_))
    cases i
    have := congrFun h t
    simpa [Bm, mvecU] using this
  have inW (x : K₀) : ∃ c, W *ᵥ c = Bm x := by
    refine ⟨fun l => (f₀ Δ)⁻¹ * (L l).sum (fun a c => f₀ c * mvec (u a.1) x.1 a.2), funext fun g => ?_⟩
    have := H k _ (mem x) g ()
    simp only [sm] at this
    have e : (Bm x) g = mvec (u g) x.1 () := (mvecU x.1 g).symm
    rw [e]
    simp only [Matrix.mulVec, dotProduct, W, Matrix.of_apply]
    rw [show (∑ l, f₀ ((y l).1 g ()) * ((f₀ Δ)⁻¹ * (L l).sum (fun a c => f₀ c * mvec (u a.1) x.1 a.2))) =
      (f₀ Δ)⁻¹ * ∑ l, f₀ ((y l).1 g ()) * (L l).sum (fun a c => f₀ c * mvec (u a.1) x.1 a.2) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, ← this, ← mul_assoc, inv_mul_cancel₀ hΔ', one_mul]
  have hK₀ : n - m ≤ finrank k K₀ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Dk.mulVecLin
    have h2 : finrank k (LinearMap.range Dk.mulVecLin) ≤ m := (Submodule.finrank_le _).trans (Module.finrank_fin_fun k).le
    rw [Module.finrank_fin_fun] at h1; show n - m ≤ finrank k (LinearMap.ker Dk.mulVecLin); omega
  let ΦB := Φ ∘ₗ Bm
  have hker : finrank k (LinearMap.ker ΦB) ≤ 1 := by
    let ℓ : LinearMap.ker ΦB →ₗ[k] k := (LinearMap.proj g₀ ∘ₗ Bm) ∘ₗ (LinearMap.ker ΦB).subtype
    have hℓ : Function.Injective ℓ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h1 : Φ (Bm x.1) = 0 := x.2
      have h2 : Bm x.1 g₀ = 0 := hx
      have h3 : Bm x.1 = 0 := by
        funext g
        have := congrFun h1 g
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, h2, mul_zero, sub_zero, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this).resolve_left hβ₀
      exact Subtype.ext (inj (h3.trans (map_zero Bm).symm))
    simpa using LinearMap.finrank_le_finrank_of_injective hℓ
  have hrange : N ≤ finrank k (LinearMap.range ΦB) := by
    have := LinearMap.finrank_range_add_finrank_ker ΦB; omega
  have hle : LinearMap.range ΦB ≤ LinearMap.range T := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := inW x
    exact ⟨c, by simp only [T, ΦB, LinearMap.comp_apply, Matrix.mulVecLin_apply, hc]⟩
  have hT : N ≤ finrank k (LinearMap.range T) :=
    hrange.trans (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle))
  obtain ⟨g, s, hdet⟩ := exists_minor_of_le T hT
  refine ⟨fun i => pairForm (fun g => a (r g () ()) - 1) g₀ (g i), fun j => y (s j), fun i v => ?_, fun i v => ?_, ?_⟩
  · rw [val_pairForm]; simp [Matrix.mulVec, dotProduct]; ring
  · rw [val_map_pairForm]; simp [Matrix.mulVec, dotProduct, hf₀]; ring
  · convert hdet using 2
    ext i j
    simp [Form.on, val_map_pairForm, T, Φ, W, β, Matrix.mulVec_single, f₀]

end ArtinAllFieldsProofs.CohomologyCoordinates
