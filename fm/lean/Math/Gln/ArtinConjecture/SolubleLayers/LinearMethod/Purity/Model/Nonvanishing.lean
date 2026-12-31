import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.ClassGroupTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Theta
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.StablePosition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarOnVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws.KidaCongruence
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Point V 𝔏 ι) {N L : Subgroup (𝔾 p)} {S : Set (Place p)} {χ : 𝔾 p → Cˣ}

variable (O) in
theorem exists_free_edge {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) :
    ∃ (n : ℕ) (q : G →ₜ* Multiplicative (Fin n → ℤ_[p])) (F : Edge p _) (h : E.IsHom F q), (∀ g, F.ℓ (q g) = E.ℓ g) ∧
      ∀ x : E.𝔸 O.WW, x.Primitive → (Edge.map h (.id _) x).Primitive := by
  obtain ⟨n, q, s, qs, ker⟩ := IsFiniteZpModule.exists_torus (p := p) (G := G)
  have e : ∀ g, E.ℓ.comp s (q g) = E.ℓ g := fun g => by
    obtain ⟨m, m0, h⟩ := ((ker (s (q g) / g)).2 (by simp [qs])).exists_pow_eq_one
    exact div_eq_one.1 ((map_div E.ℓ _ _).symm.trans ((pow_eq_one_iff_left m0.ne').1 ((map_pow E.ℓ _ _).symm.trans ((congrArg E.ℓ h).trans (map_one _)))))
  have : CA.IsCNL O.WW := {}
  have := E.zpFinite
  let F : Edge p _ := ⟨E.ℓ.comp s, E.D.map q.toMonoidHom,
    IsFiniteZpModule.subgroup _ ((isCompact_iff_compactSpace.2 (inferInstance : CompactSpace E.D)).image (map_continuous q)).isClosed, q E.γ, ⟨_, E.γ_mem, rfl⟩,
    (e _).trans_ne E.ℓ_γ, by rintro _ ⟨d, m, rfl⟩; have := E.norm_le d m; rwa [← e d, ← e E.γ] at this⟩
  have h : E.IsHom F q := ⟨fun d m => ⟨d, m, rfl⟩, fun d _ => by rw [← e d]⟩
  refine ⟨n, q, F, h, e, fun x hx => SliceTheory.Inst.primitive_map (𝔫 := (E.𝕀 O.WW).radical) (le := Ideal.le_radical) (n := hx) h (fun y => ⟨_, qs y⟩) le_rfl
    (X := q.toMonoidHom.ker) ?_ fun g m => ?_⟩
  · rw [Subgroup.closure_eq]; exact SetLike.coe_injective (isClosed_singleton.preimage (map_continuous q)).closure_eq.symm
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) ((ker g).2 m)
  have : CharP (E.𝔸 O.WW ⧸ (E.𝕀 O.WW).radical) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (map_natCast (algebraMap (Iwasawa O.WW G) (E.𝔸 O.WW)) p ▸
      Ideal.mem_map_of_mem _ (E.natCast_mem_I O.WW) : (p : E.𝔸 O.WW) ∈ E.𝕀 O.WW)))
  refine Ideal.Quotient.eq.1 (iterateFrobenius_inj _ p k ?_)
  rw [iterateFrobenius_def, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hk]; simp only [map_one, Units.val_one]

end ArtinSoluble.L.Purity₂.Mod.Point
