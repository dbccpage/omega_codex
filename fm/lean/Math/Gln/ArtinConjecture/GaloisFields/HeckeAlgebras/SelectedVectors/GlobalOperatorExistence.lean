import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.Basic
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalHeckeOperator
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.CuspidalOccurrence

variable {B : Base} (D : Datum B)

theorem comp_eq (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : comp D g w = (atW D w g).val := rfl

theorem mem_U {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hP : IsProd D U Uw) (g : FiniteAdelicGL₁₁ D) : g ∈ U ↔ ∀ w, atW D w g ∈ Uw w := by
  rw [hP.1]
  refine forall_congr' fun w => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨h, hh, e⟩
  rwa [show atW D w g = h from Units.ext (e.trans (comp_eq D g w)).symm]

theorem eventually_cofinite_atW_mem_KO (g : FiniteAdelicGL₁₁ D) : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, atW D w g ∈ RamanujanSelberg.KO w D.N := by
  have h : ∀ x : FiniteAdelicGL₁₁ D, ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite,
      ∀ i j, (x.val i j) w ∈ w.adicCompletionIntegers D.K := fun x =>
    eventually_all.2 fun i => eventually_all.2 fun j => (x.val i j).2
  filter_upwards [h g, h g⁻¹] with w h1 h2
  let M : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) := Matrix.of fun i j => ⟨_, h1 i j⟩
  let M' : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) := Matrix.of fun i j => ⟨_, h2 i j⟩
  have e : M.map (w.adicCompletionIntegers D.K).subtype = (atW D w g).val := rfl
  have e' : M'.map (w.adicCompletionIntegers D.K).subtype = (atW D w g⁻¹).val := rfl
  have inj : Function.Injective fun A : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) =>
      A.map (w.adicCompletionIntegers D.K).subtype := Matrix.map_injective Subtype.val_injective
  refine ⟨⟨M, M', inj ?_, inj ?_⟩, Units.ext e⟩
  · show (M * M').map _ = (1 : Matrix _ _ _).map _
    rw [Matrix.map_mul, e, e', Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul, ← map_mul, mul_inv_cancel,
      map_one, Units.val_one]
  · show (M' * M).map _ = (1 : Matrix _ _ _).map _
    rw [Matrix.map_mul, e, e', Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one]

theorem orbit_finite_loc {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] (K : Subgroup G)
    (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (t : G) :
    (MulAction.orbit K (t : G ⧸ K)).Finite := by
  have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology ho
  have h : IsCompact ((fun k : G => ((k * t : G) : G ⧸ K)) '' (K : Set G)) :=
    hc.image (continuous_quotient_mk'.comp (continuous_mul_const t))
  refine h.finite_of_discrete.subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k, k.2, rfl⟩

theorem orbit_finite {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hL : Lev D U Uw S) (t : FiniteAdelicGL₁₁ D) : (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite := by
  obtain ⟨hP, -, -, hoc, -⟩ := hL
  let O : ∀ w, Set (GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w) := fun w =>
    MulAction.orbit (Uw w) (atW D w t : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w)
  have hO : ∀ w, (O w).Finite := fun w => orbit_finite_loc _ (hoc w).1 (hoc w).2 _
  obtain ⟨T, hT⟩ : ∃ T : Finset (RamanujanSelberg.Pl D.K), ∀ w ∉ T, atW D w t ∈ Uw w := by
    have h : ∀ᶠ w in cofinite, atW D w t ∈ Uw w := by
      filter_upwards [hP.2, eventually_cofinite_atW_mem_KO D t] with w h1 h2
      rw [h1]; exact h2
    exact ⟨(eventually_cofinite.1 h).toFinset, fun w hw => by simpa using hw⟩
  let F : FiniteAdelicGL₁₁ D ⧸ U → ∀ w : T, GL (Fin D.N) (w.1.adicCompletion D.K) ⧸ Uw w.1 := fun c w =>
    ((atW D w.1 c.out : GL (Fin D.N) (w.1.adicCompletion D.K)) : _ ⧸ Uw w.1)
  have key : ∀ c ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U), ∃ u ∈ U, ∀ w,
      ((atW D w c.out : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw w) =
        ((atW D w u * atW D w t : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw w) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * t)
    refine ⟨u, u.2, fun w => ?_⟩
    show ((atW D w ((u.1 * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U).out : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw w) = _
    rw [hk, map_mul, map_mul, QuotientGroup.mk_mul_of_mem _ ((mem_U D hP k.1).1 k.2 w)]
  refine Set.Finite.of_finite_image (f := F) ((Set.Finite.pi fun w : T => hO w.1).subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩ w -
    obtain ⟨u, hu, h⟩ := key c hc
    exact ⟨⟨_, (mem_U D hP u).1 hu w.1⟩, (h w.1).symm⟩
  · intro a ha b hb e
    obtain ⟨u, hu, h⟩ := key a ha
    obtain ⟨u', hu', h'⟩ := key b hb
    rw [← a.out_eq', ← b.out_eq', QuotientGroup.eq, mem_U D hP]
    intro w
    rw [map_mul, map_inv, ← QuotientGroup.eq]
    by_cases hw : w ∈ T
    · exact congrFun e ⟨w, hw⟩
    · rw [h w, h' w, QuotientGroup.mk_mul_of_mem _ (hT w hw), QuotientGroup.mk_mul_of_mem _ (hT w hw)]
      exact QuotientGroup.eq.2 ((Uw w).mul_mem ((Uw w).inv_mem ((mem_U D hP u).1 hu w)) ((mem_U D hP u').1 hu' w))

variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)} (s : Finset (FiniteAdelicGL₁₁ D ⧸ U))

theorem sum_shift (hs : ∀ u : U, ∀ c, c ∈ s → u • c ∈ s) (f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) (u : U) (g : FiniteAdelicGL₁₁ D) :
    ∑ c ∈ s, f.1 (g * u.1 * c.out) = ∑ c ∈ s, f.1 (g * c.out) := by
  refine Finset.sum_nbij' (fun c => u • c) (fun c => u⁻¹ • c) (fun c hc => hs u c hc) (fun c hc => hs u⁻¹ c hc)
    (fun c _ => inv_smul_smul u c) (fun c _ => smul_inv_smul u c) fun c _ => ?_
  have e : u • c = ((u.1 * c.out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) := by
    conv_lhs => rw [← c.out_eq']
    rfl
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * c.out)
  rw [e, hk, ← mul_assoc, ← mul_assoc]
  exact (f.2 k.1 k.2 _).symm

def opL (hs : ∀ u : U, ∀ c, c ∈ s → u • c ∈ s) : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U →ₗ[ℂ] LevelInvariantFunctions₂ D (R := ℂ) (M := V) U where
  toFun f := ⟨fun g => ∑ c ∈ s, f.1 (g * c.out), fun u hu g => sum_shift D s hs f ⟨u, hu⟩ g⟩
  map_add' f f' := Subtype.ext (funext fun _ => Finset.sum_add_distrib)
  map_smul' r f := Subtype.ext (funext fun g => show ∑ c ∈ s, r • f.1 (g * c.out) = r • ∑ c ∈ s, f.1 (g * c.out) from Finset.smul_sum.symm)

end ArtinGaloisProofs.GlobalHeckeOperator

theorem ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds : ArtinGalois.CuspidalOccurrence.GlobalHeckeOperatorExists := by
  unfold ArtinGalois.CuspidalOccurrence.GlobalHeckeOperatorExists
  intro B D V _ _ σ U Uw S hL t
  have hf := ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL t
  have hs : ∀ u : U, ∀ c, c ∈ hf.toFinset → u • c ∈ hf.toFinset := fun u c hc => by
    rw [Set.Finite.mem_toFinset] at hc ⊢
    exact (MulAction.mapsTo_smul_orbit u _) hc
  refine ⟨Rep.ofHom ⟨ArtinGaloisProofs.GlobalHeckeOperator.opL D hf.toFinset hs, fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)⟩,
    fun f g => ?_⟩
  · simp [ArtinGaloisProofs.GlobalHeckeOperator.opL, ArtinGalois.Fam.DiagonalInvariantFunctionsRep, mul_assoc]
  · show ∑ c ∈ hf.toFinset, _ = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hf]
