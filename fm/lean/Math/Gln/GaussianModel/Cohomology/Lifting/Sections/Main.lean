import Gln.GaussianModel.Cohomology.Lifting.Sections.Thickening
import Gln.GaussianModel.Cohomology.Lifting.Sections.MatrixChain
import Gln.GaussianModel.Cohomology.Lifting.Sections.Heart

namespace GaussianCohomology.Lift

open RamanujanBound Variety ClassSpace TensorProduct Sections Thick

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {S : X.System (Fin 2)}

theorem exists_matrices (flat : S.Flat X.A) : ∃ (n : ℕ → ℕ) (g b : ℕ → X.G) (h : X.G) (ℓ : X.G →₀ ℝ), X.Polarises h ∧
    ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (μ : ClassSpace S.special R →L[ℝ] ℝ) (ν : ℕ → ClassSpace S.special R →L[ℝ] ℝ), ‖μ‖ ≤ 1 →
      (∀ x, ν 0 x = (ℓ.sum fun a c => c * chi (twist (X := S.special) a x)) + μ x) →
      (∀ j x, ν j x + ν (j + 1) x = n j * chi (twist (X := S.special) (g j) x)) → ∀ N : ℕ,
      ∃ (W : Wild k R) (d : ∀ j, Matrix (Fin (n (j + 1))) (Fin (n j)) (X.A ⊗[k] PowerSeries W))
        (mem : ∀ j i i', d j i i' ∈ X.O.timesDeg (PowerSeries W) (g j - g (j + 1))),
        (∀ j i i', ∃ u v : X.A ⊗[k] PowerSeries W, (d (j + 1) * d j) i i' = S.eqn (PowerSeries.X : PowerSeries W) * u + ((1 : X.A) ⊗ₜ[k] (PowerSeries.X ^ N : PowerSeries W)) * v) ∧
        ∀ j (M : S.special.Rep W) x, Presents M x ((Pres.ofRows (g j) (d j) (mem j)).map (.of S.fromSpecial (residue k W))) →
          ∀ E : S.special.Rep R, E.RegularFrom h (b j) → rdim W.Joint ((W.pair.symm.product M (E.H 0)).Part 0) = ν j E.cl := by
  let V := Cut.polar X
  obtain ⟨c, m, th⟩ := exists_thick S V.polarises
  obtain ⟨w, real⟩ := exists_realised_near flat (Cut.idealOf_cutMap (.span {S.val 1}))
  refine ⟨count c m w, place (X.width + 1) c V.deg, fun j => place (X.width + 1) c V.deg (j + 1) - (X.width + 1) • V.deg, V.deg,
    ∑ i, .single (i.1 • V.deg) (w i), V.polarises, fun R _ _ _ _ μ ν one zero succ N => ?_⟩
  have pol := polarises_cut _ (isNilpotent_var S N) V.polarises
  obtain ⟨α, H, e⟩ := real R μ one (fromThickening S N) (isNilpotent_eqn S N) (toThickening S N) (from_toThickening S N)
  obtain ⟨W, d, mem, z, dim⟩ := (th N (V.comap (fromThickening S N) pol).toSystem rfl).some.exists_presents H pol (toThickening S N) (V.polarises.cut _).ample ν
    (fun x => (zero x).trans (congrArg₂ _ (show _ = ell (X := S.special) V.deg w x by simp [ell, ← Finsupp.sum_finsetSum_index, add_mul]) congr($e x).symm)) succ
  obtain ⟨φ, lift, red, ker⟩ := exists_series S N W
  choose D a b using fun j i i' => lift _ _ (mem j i i')
  refine ⟨W, fun j => .of fun i i' => φ (D j i i'), b, fun j i i' => ?_, fun j M x p => dim j M x ?_⟩
  · simpa only [map_sum, map_mul] using! ker (∑ l, D (j + 1) i l * D j l i') (by simpa only [map_sum, map_mul, a] using! congr($(z j) i i'))
  · convert p
    refine Pres.ext rfl ((Set.range_comp _ _).symm.trans ((congrArg Set.range (funext₂ fun i i' => ?_)).trans (Set.range_comp _ _)))
    exact ((red (D j i i')).trans (congrArg _ (a j i i'))).symm

end GaussianCohomology.Lift
