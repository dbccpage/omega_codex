import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.BrauerQuotients
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.TubeChains
open Ch
variable {p : ℕ} {R Γ I M M₀ P : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup P] [Module R P] {Φ : Sys R Γ I M} {Φ₀ : Sys R Γ I M₀} {𝒮 : Submodule R M} {𝒮₀ : Submodule R M₀} {T : Set (List I)}
  {σ : M → M} {r : M → M₀} {σS : Module.End R 𝒮} {rS : 𝒮 →ₗ[R] 𝒮₀}

variable (Φ 𝒮) in
structure Inside : Prop where
  valid : Φ.Valid
  le : ∀ s, Φ.sub s ≤ 𝒮
  null : ∀ s, ∀ a ∈ Φ.null s, a = 0

namespace Inside
variable (h : Inside Φ 𝒮)

def incl (s) : Φ.Stalk s →ₗ[R] 𝒮 := Submodule.liftQ _ (Submodule.inclusion (h.le s)) fun a m => Subtype.ext (h.null s a m)

include h

theorem projective [Module.Projective R 𝒮] (e : List I → Module.End R M) (mem : ∀ s, s ≠ [] → ∀ a ∈ 𝒮, e s a ∈ Φ.sub s)
    (fix : ∀ s, ∀ a ∈ Φ.sub s, e s a = a) : Module.Projective R Φ.Ch :=
  h.valid.projective fun s n => .of_split (h.incl s) (Submodule.mkQ _ ∘ₗ (e s).restrict (mem s n))
    (by ext a; exact congrArg Submodule.Quotient.mk (Subtype.ext (fix s a a.2)))

theorem ext (hT : ∀ s, s ≠ [] → ∃! γ, List.map (Φ.act γ) s ∈ T) {f g : Φ.Ch →ₗ[R] P}
    (e : ∀ (s : T) (a : 𝒮), a.1 ∈ Φ.sub s → f (Φ.of s a) = g (Φ.of s a)) : f = g := Sys.hom_ext fun s n a m => by
  obtain ⟨γ, k, -⟩ := hT s n
  have := h.valid.sub_act γ s a m
  rw [← h.valid.of_act γ m]
  exact e ⟨_, k⟩ ⟨_, h.le _ this⟩ this

theorem exists_lift (ne : [] ∉ T) (hT : ∀ s, s ≠ [] → ∃! γ, List.map (Φ.act γ) s ∈ T) (F : T → 𝒮 →ₗ[R] P) :
    ∃ G : Φ.Ch →ₗ[R] P, ∀ (s : T) (a : 𝒮), a.1 ∈ Φ.sub s → G (Φ.of s a) = F s a := by
  classical
  obtain ⟨E, hE⟩ := h.valid.exists_equiv T ne hT
  refine ⟨DirectSum.toModule R _ P (fun s => F s ∘ₗ h.incl s) ∘ₗ E.symm.toLinearMap, fun s a m => ?_⟩
  rw [← hE s ⟨a, m⟩, LinearMap.comp_apply, LinearEquiv.coe_coe, E.symm_apply_apply, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

theorem isPerm (h₀ : Inside Φ₀ 𝒮₀) (mσ : Φ.IsMap Φ id id σ) (mr : Φ.IsMap Φ₀ id id r) (cσ : ∀ a, σS a = σ a) (cr : ∀ a, rS a = r a)
    (sp : IsSplit p σS rS) (e : List I → Module.End R M) (mem : ∀ s, s ≠ [] → ∀ a ∈ 𝒮, e s a ∈ Φ.sub s) (fix : ∀ s, ∀ a ∈ Φ.sub s, e s a = a)
    (eσ : ∀ s a, σ (e s a) = e s (σ a)) (er : ∀ s a, r a ∈ Φ₀.sub s → r (e s a) = r a) : IsPerm p (Φ.map Φ id σ) (Φ.map Φ₀ id r) := by
  have hom := mr.isHom h.valid h₀.valid
  refine ⟨?_, h.valid.isDifferentialGraded₂, h₀.valid.isDifferentialGraded₂, mσ.isHom h.valid h.valid, hom.deg, fun x _ => (hom.comm x).symm⟩
  obtain ⟨T, ne, hT⟩ := h.valid.exists_reps
  have hT₀ := hT
  rw [show Φ.act = Φ₀.act from funext₂ mr.act] at hT₀
  have n (s : T) : s.1 ≠ [] := ne_of_mem_of_not_mem s.2 ne
  obtain ⟨g, hg⟩ : ∃ g : T → 𝒮 →ₗ[R] Φ.Ch, ∀ s a, g s a = Φ.of s (e s a) :=
    ⟨fun s => (Φ.isCo_of.lin s).lm ∘ₗ (e s).restrict (mem s (n s)), fun _ _ => rfl⟩
  have og {s : T} {a : 𝒮} (m : a.1 ∈ Φ.sub s) : Φ.of s a = g s a := by rw [hg, fix _ _ m]
  have gσ (s a) : Φ.map Φ id σ (g s a) = g s (σS a) := by rw [hg, hg, mσ.map_of (mem _ (n s) _ a.2), List.map_id, eσ, cσ]
  have gk (s) (k : ℕ) (a) : (Φ.map Φ id σ ^ k) (g s a) = g s ((σS ^ k) a) := (Calc.pow_eqv (f := g s) (fun a => (gσ s a).symm) k a).symm
  have sσ {s : T} {a : 𝒮} (m : a.1 ∈ Φ.sub s) : (σS a).1 ∈ Φ.sub s := by simpa [cσ] using mσ.sub _ (n s) _ m
  have sk {s : T} {a : 𝒮} (m : a.1 ∈ Φ.sub s) (k : ℕ) : ((σS ^ k) a).1 ∈ Φ.sub s := by
    induction k with
    | zero => exact m
    | succ k i => rw [pow_succ']; exact sσ i
  have ro {s : T} {a : 𝒮} (m : a.1 ∈ Φ.sub s) : Φ.map Φ₀ id r (Φ.of s a) = Φ₀.of s (rS a) := by rw [mr.map_of m, List.map_id, cr]
  obtain ⟨j, u, e₁, e₂, e₃⟩ := sp.split
  obtain ⟨J, hJ⟩ := h₀.exists_lift ne hT₀ (g · ∘ₗ j)
  obtain ⟨V, hV⟩ := h.exists_lift ne hT (g · ∘ₗ u)
  refine ⟨sp.char, h.ext hT fun s a m => ?_, h.ext hT fun s a m => ?_, J, V, h₀.ext hT₀ fun s a m => ?_, h₀.ext hT₀ fun s a m => ?_, h.ext hT fun s a m => ?_⟩
  · rw [og m, gk, sp.pow]; rfl
  · rw [LinearMap.comp_apply, ro m, og m, gσ, ← og (sσ m), ro (sσ m), ← rS.comp_apply, sp.inv]
  · rw [LinearMap.comp_apply, hJ s a m, LinearMap.comp_apply, gσ, ← σS.comp_apply, e₁]
  · have : r (j a) = a := by rw [← cr, ← rS.comp_apply, e₂]; rfl
    rw [LinearMap.comp_apply, hJ s a m, LinearMap.comp_apply, hg, mr.map_of (mem _ (n s) _ (j a).2), er _ _ (this ▸ m), this, List.map_id]; rfl
  · have (k : ℕ) : V (g s ((σS ^ k) a)) = g s (u ((σS ^ k) a)) := by rw [← og (sk m k)]; exact hV s _ (sk m k)
    rw [LinearMap.add_apply, LinearMap.comp_apply, ro m, hJ s _ (by simpa [cr] using mr.sub _ (n s) _ m), og m]
    simpa [gk, this] using congrArg (fun f : Module.End R 𝒮 => g s (f a)) e₃

end ArtinAllFields.SphereSpectrum.SmithTheory.TubeChains.Inside
