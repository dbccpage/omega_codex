import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix CategoryTheory ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices
variable {J : ArtinGalois.Fam.Base}

theorem datum_placeEmbedding_mul (D : Datum J) (w : RamanujanSelberg.Pl D.K) (a b : GL (Fin D.N) (w.adicCompletion D.K)) :
    finitePlaceInclusion₂ (N := D.N) w (a * b) = finitePlaceInclusion₂ (N := D.N) w a * finitePlaceInclusion₂ (N := D.N) w b := by
  unfold finitePlaceInclusion₂; rw [map_mul]; exact map_mul _ _ _

theorem datum_placeEmbedding_inv (D : Datum J) (w : RamanujanSelberg.Pl D.K) (a : GL (Fin D.N) (w.adicCompletion D.K)) :
    finitePlaceInclusion₂ (N := D.N) w a⁻¹ = (finitePlaceInclusion₂ (N := D.N) w a)⁻¹ := by
  unfold finitePlaceInclusion₂; rw [map_inv]; exact map_inv _ _

theorem placeComponent_eq_localComponent (D : Datum J) (w : RamanujanSelberg.Pl D.K) (g : ArtinGalois.Fam.FiniteAdelicGL₁₁ D) : cpt (K := D.K) (N := D.N) w g = atW D w g := rfl

section hk
variable {D : Datum J} {U : Subgroup (ArtinGalois.Fam.FiniteAdelicGL₁₁ D)} {w : RamanujanSelberg.Pl D.K}
  {Jl : ∀ w' : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w'.adicCompletion D.K))}

theorem placeEmbedding_mem_level (hJw : Jl w = RamanujanSelberg.KO w D.N) (hU : ∀ g, g ∈ U ↔ ∀ w', cpt w' g ∈ Jl w')
    (k : GL (Fin D.N) (w.adicCompletion D.K)) (hk : k ∈ RamanujanSelberg.KO w D.N) : finitePlaceInclusion₂ (N := D.N) w k ∈ U := by
  rw [hU]; intro w'
  by_cases h : w' = w
  · subst h; rw [placeComponent_eq_localComponent, localComponent_placeEmbedding_self, hJw]; exact hk
  · rw [placeComponent_eq_localComponent, localComponent_placeEmbedding_of_ne D h]; exact one_mem _

theorem levelFunction_invariant_placeEmbedding {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R U M}
    (hJw : Jl w = RamanujanSelberg.KO w D.N) (hU : ∀ g, g ∈ U ↔ ∀ w', cpt w' g ∈ Jl w')
    (htriv : ∀ (k : GL (Fin D.N) (w.adicCompletion D.K)) (h : finitePlaceInclusion₂ (N := D.N) w k ∈ U), ρ ⟨_, h⟩ = 1)
    (f : EquivariantFunctions₃ (K := D.K) (N := D.N) U ρ) (g : ArtinGalois.Fam.FiniteAdelicGL₁₁ D) (k : GL (Fin D.N) (w.adicCompletion D.K))
    (hk : k ∈ RamanujanSelberg.KO w D.N) : f.1 (g * finitePlaceInclusion₂ (N := D.N) w k) = f.1 g := by
  have hm := placeEmbedding_mem_level hJw hU k hk
  have hm' := placeEmbedding_mem_level hJw hU k⁻¹ (inv_mem hk)
  have e := f.2 ⟨_, hm⟩ g
  have hinv : (⟨_, hm⟩ : U)⁻¹ = ⟨_, hm'⟩ := Subtype.ext (by show (finitePlaceInclusion₂ (N := D.N) w k)⁻¹ = finitePlaceInclusion₂ (N := D.N) w k⁻¹; rw [datum_placeEmbedding_inv])
  rw [hinv, htriv] at e
  exact e

theorem maximalCompact_smul_coset (k : RamanujanSelberg.KO w D.N) (x : GL (Fin D.N) (w.adicCompletion D.K)) :
    k • (x : GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N) =
      (((k : GL (Fin D.N) (w.adicCompletion D.K)) * x : GL (Fin D.N) (w.adicCompletion D.K)) :
        GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N) := rfl

theorem localComponent_mem_maximalCompact_of_mem_level (hJw : Jl w = RamanujanSelberg.KO w D.N) (hU : ∀ g, g ∈ U ↔ ∀ w', cpt w' g ∈ Jl w') {u : ArtinGalois.Fam.FiniteAdelicGL₁₁ D}
    (hu : u ∈ U) : atW D w u ∈ RamanujanSelberg.KO w D.N := by
  have := (hU u).1 hu w; rwa [placeComponent_eq_localComponent, hJw] at this

theorem heckeI {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R U M}
    (hJw : Jl w = RamanujanSelberg.KO w D.N) (hU : ∀ g, g ∈ U ↔ ∀ w', cpt w' g ∈ Jl w')
    (htriv : ∀ (k : GL (Fin D.N) (w.adicCompletion D.K)) (h : finitePlaceInclusion₂ (N := D.N) w k ∈ U), ρ ⟨_, h⟩ = 1)
    (hreps : ∀ t : ArtinGalois.Fam.FiniteAdelicGL₁₁ D, ∃ Rs, IsReps D U t Rs) (i : ℕ) (ψ : FuR D U ρ ⟶ FuR D U ρ)
    (hTop : IsTop D U ρ w i ψ) : IsHecke (K := D.K) (N := D.N) (U := U) (ρ := ρ) w i (cochainMapOfHom D ψ) := by
  intro ϖ hϖ q c γ g
  set d : GL (Fin D.N) (w.adicCompletion D.K) := RamanujanSelberg.blockScalarDiagonal i ϖ with hd
  set t : ArtinGalois.Fam.FiniteAdelicGL₁₁ D := finitePlaceInclusion₂ (N := D.N) w d with ht
  have hloc : IsLocAt D w (Matrix.diagonal fun j => if j.val < i then ϖ.val else 1) t :=
    ⟨by rw [ht, localComponent_placeEmbedding_self]; rfl, fun w' h => localComponent_placeEmbedding_of_ne D h d⟩
  have hDCt := hTop ϖ.val hϖ t hloc
  set O := MulAction.orbit (RamanujanSelberg.KO w D.N) (d : GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N) with hO
  have hmem : ∀ h ∈ O, ∃ k, k ∈ RamanujanSelberg.KO w D.N ∧ h = ((k * d : GL (Fin D.N) (w.adicCompletion D.K)) :
      GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N) := by
    rintro h ⟨k, rfl⟩; exact ⟨k, k.2, maximalCompact_smul_coset k d⟩
  choose! kk hkk hkd using hmem
  have hatt : atW D w t = d := by rw [ht, localComponent_placeEmbedding_self]
  have hatt' : ∀ w', w' ≠ w → atW D w' t = 1 := fun w' h => by rw [ht, localComponent_placeEmbedding_of_ne D h]
  obtain ⟨Rs0, hRs0⟩ := hreps t
  have hfin : O.Finite := by
    refine (Rs0.finite_toSet.image (fun x => ((atW D w x : GL (Fin D.N) (w.adicCompletion D.K)) :
      GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N))).subset ?_
    intro h hh
    have hy : ∃ u ∈ U, ∃ u' ∈ U, finitePlaceInclusion₂ (N := D.N) w (kk h) * t = u * t * u' :=
      ⟨_, placeEmbedding_mem_level hJw hU _ (hkk h hh), 1, one_mem _, by rw [mul_one]⟩
    obtain ⟨x, ⟨hx, hxy⟩, -⟩ := hRs0.2 _ hy
    refine ⟨x, hx, ?_⟩
    rw [hkd h hh, QuotientGroup.eq]
    have := localComponent_mem_maximalCompact_of_mem_level hJw hU hxy
    rwa [map_mul, map_mul, map_inv, localComponent_placeEmbedding_self, hatt] at this
  let G : (GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N) → ArtinGalois.Fam.FiniteAdelicGL₁₁ D := fun h => finitePlaceInclusion₂ (N := D.N) w (kk h * d)
  have hGt : ∀ h, G h * t⁻¹ = finitePlaceInclusion₂ (N := D.N) w (kk h) := fun h => by
    simp only [G, ht, datum_placeEmbedding_mul, mul_inv_cancel_right]
  have hGU : ∀ h ∈ O, G h * t⁻¹ ∈ U := fun h hh => (hGt h).symm ▸ placeEmbedding_mem_level hJw hU _ (hkk h hh)
  have hGw : ∀ h, atW D w (G h) = kk h * d := fun h => localComponent_placeEmbedding_self D w _
  have hGw' : ∀ h w', w' ≠ w → atW D w' (G h) = 1 := fun h w' hw => localComponent_placeEmbedding_of_ne D hw _
  have hGinj : Set.InjOn G O := by
    intro h1 hh1 h2 hh2 he
    rw [hkd h1 hh1, hkd h2 hh2, ← hGw, ← hGw, he]
  let Rs := hfin.toFinset.image G
  have hRt : ∀ x ∈ Rs, x * t⁻¹ ∈ U := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx
    exact hGU h (hfin.mem_toFinset.1 hh)
  have hReps : IsReps D U t Rs := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨_, placeEmbedding_mem_level hJw hU _ (hkk h (hfin.mem_toFinset.1 hh)), 1, one_mem _, by
        rw [mul_one, ← hGt h, inv_mul_cancel_right]⟩
    · rintro y ⟨u, hu, u', hu', rfl⟩
      have huw := localComponent_mem_maximalCompact_of_mem_level hJw hU hu
      have hu'w := localComponent_mem_maximalCompact_of_mem_level hJw hU hu'
      set h0 : GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N :=
        ((atW D w u * d : GL (Fin D.N) (w.adicCompletion D.K)) : GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N)
      have h0O : h0 ∈ O := ⟨⟨_, huw⟩, maximalCompact_smul_coset ⟨_, huw⟩ d⟩
      have hmemU : ∀ h ∈ O, h = h0 → (G h)⁻¹ * (u * t * u') ∈ U := by
        intro h hh he
        rw [hU]; intro w'
        rw [placeComponent_eq_localComponent, map_mul, map_mul, map_mul, map_inv]
        by_cases hw : w' = w
        · subst hw
          rw [hJw, hGw, hatt]
          have e1 : (kk h * d)⁻¹ * (atW D w' u * d) ∈ RamanujanSelberg.KO w' D.N := by
            rw [← QuotientGroup.eq, ← hkd h hh, he]
          rw [← mul_assoc, ← mul_assoc]
          exact mul_mem (by rw [mul_assoc]; exact e1) hu'w
        · rw [hGw' h w' hw, hatt' w' hw, inv_one, one_mul, mul_one]
          exact mul_mem ((hU u).1 hu w') ((hU u').1 hu' w')
      refine ⟨G h0, ⟨Finset.mem_image_of_mem G (hfin.mem_toFinset.2 h0O), hmemU h0 h0O rfl⟩, ?_⟩
      rintro x ⟨hx, hxy⟩
      obtain ⟨h1, hh1, rfl⟩ := Finset.mem_image.1 hx
      have hh1O := hfin.mem_toFinset.1 hh1
      congr 1
      have := localComponent_mem_maximalCompact_of_mem_level hJw hU hxy
      rw [map_mul, map_mul, map_mul, map_inv, hGw, hatt] at this
      rw [hkd h1 hh1O, QuotientGroup.eq]
      have e2 := mul_mem this (inv_mem hu'w)
      rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel_right, mul_assoc] at e2
  have key := hDCt Rs hReps hRt (c γ) g
  change (Rep.fn D ψ (c γ)).1 g = _
  rw [key, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_image (fun h1 hh1 h2 hh2 he => hGinj (hfin.mem_toFinset.1 hh1) (hfin.mem_toFinset.1 hh2) he)]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhO := hfin.mem_toFinset.1 hh
  rw [dif_pos (hGU h hhO)]
  have hρ : ρ ⟨G h * t⁻¹, hGU h hhO⟩ = 1 := by
    have e := htriv (kk h) (placeEmbedding_mem_level hJw hU _ (hkk h hhO))
    rw [← e]; congr 1; exact Subtype.ext (hGt h)
  rw [LinearMap.comp_id, hρ, Module.End.one_apply]
  have hκ : (kk h * d)⁻¹ * h.out ∈ RamanujanSelberg.KO w D.N := by
    rw [← QuotientGroup.eq, ← hkd h hhO, QuotientGroup.out_eq']
  rw [show h.out = (kk h * d) * ((kk h * d)⁻¹ * h.out) by group, datum_placeEmbedding_mul, ← mul_assoc,
    levelFunction_invariant_placeEmbedding hJw hU htriv (c γ) _ _ hκ]

theorem hecke0 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R U M}
    (hJw : Jl w = RamanujanSelberg.KO w D.N) (hU : ∀ g, g ∈ U ↔ ∀ w', cpt w' g ∈ Jl w')
    (htriv : ∀ (k : GL (Fin D.N) (w.adicCompletion D.K)) (h : finitePlaceInclusion₂ (N := D.N) w k ∈ U), ρ ⟨_, h⟩ = 1) :
    IsHecke (K := D.K) (N := D.N) (U := U) (ρ := ρ) w 0 (𝟙 _) := by
  intro ϖ hϖ q c γ g
  have hd : (RamanujanSelberg.blockScalarDiagonal 0 ϖ : GL (Fin D.N) (w.adicCompletion D.K)) = 1 := by
    ext a b; simp [RamanujanSelberg.blockScalarDiagonal, Matrix.one_apply]
  have horb : MulAction.orbit (RamanujanSelberg.KO w D.N) ((RamanujanSelberg.blockScalarDiagonal 0 ϖ : GL (Fin D.N) (w.adicCompletion D.K)) :
      GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N) =
      {((1 : GL (Fin D.N) (w.adicCompletion D.K)) : GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N)} := by
    rw [hd]; ext h; constructor
    · rintro ⟨k, rfl⟩
      rw [Set.mem_singleton_iff]
      show k • (((1 : GL (Fin D.N) (w.adicCompletion D.K))) : GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N) = _
      show ((((k : GL (Fin D.N) (w.adicCompletion D.K)) * 1 : GL (Fin D.N) (w.adicCompletion D.K))) :
        GL (Fin D.N) (w.adicCompletion D.K) ⧸ RamanujanSelberg.KO w D.N) = _
      rw [QuotientGroup.eq]
      simpa using k.2
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [horb, finsum_mem_singleton]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w D.N) (1 : GL (Fin D.N) (w.adicCompletion D.K))
  rw [hk, one_mul, levelFunction_invariant_placeEmbedding hJw hU htriv (c γ) g k k.2]
  rfl

end hk

theorem heckeZ_holds : HeckeZ := by
  intro J D U R M _ _ _ ρ w hJ htriv hreps
  obtain ⟨Jl, hJw, hU⟩ := hJ
  exact ⟨hecke0 hJw hU htriv, fun i ψ _ _ hT => heckeI hJw hU htriv hreps i ψ hT⟩

end ArtinGaloisProofs.LevelComplexHeckeMatrices
