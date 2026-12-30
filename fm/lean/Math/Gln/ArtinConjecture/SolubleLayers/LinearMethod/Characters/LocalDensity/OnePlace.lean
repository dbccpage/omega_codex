import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.Spreading
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
open Filter Topology IsLocalRing
noncomputable section
namespace ArtinSoluble.L.CharacterCase.DL
open Blk hiding Over
open C.Gal (val)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {F G T Λ : Type}
  [NormedField F] [NormedAlgebra (PadicAlgCl p) F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T] [CommRing Λ] [IsLocalRing Λ]
  {ι : Λ →+* F} {E : Edge p T} {Fr : Frame K} (hp : p ≠ 2) (D : Bd₀ Fr) {φ : Kˣ →ₜ* T} (loc : IsLocal E φ)
  (full : ∀ l : Kˣ →ₜ* Multiplicative ℚ_[p], ∃ L : T →ₜ* Multiplicative ℚ_[p], ∀ u, L (φ u) = l u)
include hp loc full

theorem density_one (η : Kˣ →ₜ* Fˣ) {P} (hP : ∀ U, Chars.Affinoid U → IsPoly (Chars.monomials T F) U (fun _ : Σ _ : Unit, Unit × Emb p K => twist η φ) P)
    (h : ∀ᶠ χ in E.near F, ∀ x : (Σ _ : Unit, Unit × Emb p K) → H (twist η φ χ), (∀ a, x a ∈ Submodule.span F (D.h _ '' cmType K (side a.2.2))) → P χ x = 0)
    {χ} (off : Off (twist η φ χ)) (x) : P χ x = 0 := by
  have := density_bd (V := Unit) (K := fun _ => K) (ι := fun _ => Unit) (C := F) (A := F) (η := fun _ _ => η) (φ := fun _ => φ) (Z := .univ) (P := P) hp (fun _ => D)
    (fun l => (full (l ())).imp fun _ h _ => h) ⟨fun _ σ => ⟨wt η σ, fun _ => rfl⟩, fun _ => Subsingleton.pairwise⟩ (fun _ => loc)
    (fun U hU _ _ => ⟨fun _ => 1, P, .const 1, one_ne_zero, hP U hU, fun _ _ _ => ⟨trivial, fun _ => one_smul _ _⟩⟩) (h.mono fun _ h _ => h) χ trivial
  apply this <;> exact fun _ _ => off

theorem core (pt : IsPoint ι) (π : K.fixingSubgroup →ₜ* G) (q : G →ₜ* T) (hφ : φ = onUnits (q.comp π)) {a : ℕ} (rk : Fintype.card (Emb p K) = 2 * a) {t}
    (e : Fin a ≃ cmType K t) {Z : Chars G F → (Fin a → commutator K.fixingSubgroup →₀ F) → F} (pol : Pol ι Z) (χ : Chars G F) (c)
    (h : ∀ b, ∀ᶠ ψ : Chars T F in E.near F, ∀ δ V, IsVal (δ := δ) ((χ * ψ.comp q).comp π) V → ∀ x : Fin a → H δ, (∀ i, x i ∈ Submodule.span F (D.h δ '' cmType K t)) →
      Z (χ * ψ.comp q) (cut c b fun i => V (x i)) = 0) : Z χ c = 0 := by
  have hol (x : Iwasawa Λ G) := (pt.hol_ev x).affine χ q
  suffices ∀ᶠ ψ in E.near F, Z (χ * ψ.comp q) c = 0 by
    obtain ⟨ψ, h⟩ := (E.eventually_mul_ball this one_half_lt_one).exists
    rw [← mul_one χ]
    exact Chars.Hol.eq_zero (p := p) (pol _ (Chars.holAlg T F F) _ _ hol (over_const c _)) (.ball one_half_pos) ψ (fun δ m => h δ fun g _ => m g trivial) 1
  obtain ⟨η, hη⟩ : ∃ η : Kˣ →ₜ* Fˣ, ∀ ψ : Chars T F, twist η φ ψ = onUnits (χ.comp π * ψ.comp (q.comp π)) :=
    ⟨onUnits (χ.comp π), fun _ => hφ ▸ Chars.ext_val fun _ => rfl⟩
  choose V v using fun ψ => exists_isVal (hη ψ)
  have near (n) : ∀ᶠ ψ in E.near F, Near n (twist η φ ψ) := (loc.near η n).mono fun _ h => h _ fun _ _ => (twist_apply ..).trans (mul_comm _ _)
  filter_upwards [near 2, near D.c] with ψ two near
  obtain ⟨B, -⟩ := D.basis near
  have := Module.Finite.of_basis B
  obtain ⟨x, b, eq⟩ := exists_cut ((v ψ).injective two.unit.ne_zero) ((Module.finrank_eq_card_basis B).trans rk) c
  obtain ⟨s, inj, hs⟩ : ∃ s : Fin a → Σ _ : Unit, Unit × Emb p K, Function.Injective s ∧ ∀ i, side (s i).2.2 = t :=
    ⟨fun i => ⟨(), (), e i⟩, fun i j h => e.injective (Subtype.ext (congrArg (·.2.2) h)), fun i => (Finset.mem_filter.1 (e i).2).2⟩
  obtain ⟨x, rfl⟩ := inj.surjective_comp_right x
  rw [← eq]
  refine density_one hp D loc full η (P := fun ψ x => Z (χ * ψ.comp q) (cut c b fun i => V ψ (x (s i)))) (fun U hU => ?_)
    ((h b).mono fun ψ h x m => h _ _ (v ψ) _ fun i => hs i ▸ m (s i)) ⟨fun m _ => (two.avoids m).1, fun m _ => (two.avoids m).2⟩ x
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra F ((Σ ψ : Chars T F, (Σ _ : Unit, Unit × Emb p K) → H (twist η φ ψ)) → F),
      ∀ f, f ∈ S ↔ IsPoly (Chars.monomials T F) U (fun _ => twist η φ) fun ψ x => f ⟨ψ, x⟩ :=
    ⟨{ carrier := {f | IsPoly (Chars.monomials T F) U (fun _ => twist η φ) fun ψ x => f ⟨ψ, x⟩}
       add_mem' := Blk.IsPoly.add, mul_mem' := Blk.IsPoly.mul, algebraMap_mem' a := Blk.IsPoly.const (.const a) }, fun _ => .rfl⟩
  exact (hS _).1 (pol _ S (fun y => χ * y.1.comp q) _ (fun x => (hS _).2 (.const (hol x U hU).unif))
    (over_cut c b (S := S) (x := fun y i => V y.1 (y.2 (s i))) fun i g => (hS _).2 (.form (δ := fun _ => twist η φ) (s i) (isForm hU _ v g))))

end ArtinSoluble.L.CharacterCase.DL
