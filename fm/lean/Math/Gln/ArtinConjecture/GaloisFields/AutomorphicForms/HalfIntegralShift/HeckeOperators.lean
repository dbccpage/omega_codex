import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank}

abbrev GL' (L : NumberFieldOddRank) (w : RamanujanSelberg.Pl L.K) : Type := GL (Fin L.N) (w.adicCompletion L.K)

def at' (w : RamanujanSelberg.Pl L.K) : FiniteAdelicGL₁₂ L →* GL' L w := ArithmeticGroupCohomology.localComponentGL w
def loc (w : RamanujanSelberg.Pl L.K) : GL' L w →* FiniteAdelicGL₁₂ L := ArithmeticGroupCohomology.localToAdelicGL w

theorem comp_eq (g : FiniteAdelicGL₁₂ L) (w : RamanujanSelberg.Pl L.K) : comp L g w = (at' w g).val := rfl

theorem at_loc (w : RamanujanSelberg.Pl L.K) (x : GL' L w) : at' w (loc w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem at_loc_ne {w w' : RamanujanSelberg.Pl L.K} (h : w' ≠ w) (x : GL' L w) : at' w' (loc w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem finiteAdelicGL_ext_atPlace {g g' : FiniteAdelicGL₁₂ L} (h : ∀ w, at' w g = at' w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => congrArg (fun x : GL' L w => x.val a b) (h w))

theorem loc_comm {w : RamanujanSelberg.Pl L.K} {y : FiniteAdelicGL₁₂ L} (hy : at' w y = 1) (h : GL' L w) : Commute y (loc w h) := by
  refine finiteAdelicGL_ext_atPlace fun u => ?_
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e; rw [hy, one_mul, mul_one]
  · rw [at_loc_ne e, one_mul, mul_one]

theorem loc_loc {w u : RamanujanSelberg.Pl L.K} (h : u ≠ w) (a : GL' L w) (b : GL' L u) : Commute (loc w a) (loc u b) :=
  loc_comm (at_loc_ne h a) b

variable {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}

theorem mem_U (hP : IsProd L U Uw) (g : FiniteAdelicGL₁₂ L) : g ∈ U ↔ ∀ w, at' w g ∈ Uw w := by
  rw [hP.1]
  refine forall_congr' fun w => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨h, hh, e⟩
  rwa [show at' w g = h from Units.ext (e.trans (comp_eq g w)).symm]

theorem loc_mem (hP : IsProd L U Uw) {w : RamanujanSelberg.Pl L.K} {x : GL' L w} (h : x ∈ Uw w) : loc w x ∈ U :=
  (mem_U hP _).2 fun u => by
    by_cases e : u = w
    · subst e; rwa [at_loc]
    · rw [at_loc_ne e]; exact one_mem _

theorem eventually_atPlace_mem_maximalCompact (g : FiniteAdelicGL₁₂ L) : ∀ᶠ w : RamanujanSelberg.Pl L.K in cofinite, at' w g ∈ RamanujanSelberg.KO w L.N := by
  have h : ∀ x : FiniteAdelicGL₁₂ L, ∀ᶠ w : RamanujanSelberg.Pl L.K in cofinite,
      ∀ i j, (x.val i j) w ∈ w.adicCompletionIntegers L.K := fun x =>
    eventually_all.2 fun i => eventually_all.2 fun j => (x.val i j).2
  filter_upwards [h g, h g⁻¹] with w h1 h2
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => Valued.toNormedField.norm_le_one_iff.2 (h1 a b),
    fun a b => Valued.toNormedField.norm_le_one_iff.2 (h2 a b)⟩

theorem orbit_finite_loc {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] (K : Subgroup G)
    (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (t : G) :
    (MulAction.orbit K (t : G ⧸ K)).Finite := by
  have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology ho
  have h : IsCompact ((fun k : G => ((k * t : G) : G ⧸ K)) '' (K : Set G)) :=
    hc.image (continuous_quotient_mk'.comp (continuous_mul_const t))
  refine h.finite_of_discrete.subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k, k.2, rfl⟩

theorem orbit_fin (hL : Lev L U Uw S) (t : FiniteAdelicGL₁₂ L) : (MulAction.orbit U (t : FiniteAdelicGL₁₂ L ⧸ U)).Finite := by
  obtain ⟨hP, -, -, hoc, -⟩ := hL
  let O : ∀ w, Set (GL' L w ⧸ Uw w) := fun w => MulAction.orbit (Uw w) (at' w t : GL' L w ⧸ Uw w)
  have hO : ∀ w, (O w).Finite := fun w => orbit_finite_loc _ (hoc w).1 (hoc w).2 _
  obtain ⟨T, hT⟩ : ∃ T : Finset (RamanujanSelberg.Pl L.K), ∀ w ∉ T, at' w t ∈ Uw w := by
    have h : ∀ᶠ w in cofinite, at' w t ∈ Uw w := by
      filter_upwards [hP.2, eventually_atPlace_mem_maximalCompact t] with w h1 h2
      rw [h1]; exact h2
    exact ⟨(eventually_cofinite.1 h).toFinset, fun w hw => by simpa using hw⟩
  let F : FiniteAdelicGL₁₂ L ⧸ U → ∀ w : T, GL' L w.1 ⧸ Uw w.1 := fun c w => ((at' w.1 c.out : GL' L w.1) : _ ⧸ Uw w.1)
  have key : ∀ c ∈ MulAction.orbit U (t : FiniteAdelicGL₁₂ L ⧸ U), ∃ u ∈ U, ∀ w,
      ((at' w c.out : GL' L w) : _ ⧸ Uw w) = ((at' w u * at' w t : GL' L w) : _ ⧸ Uw w) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * t)
    refine ⟨u, u.2, fun w => ?_⟩
    show ((at' w ((u.1 * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U).out : GL' L w) : _ ⧸ Uw w) = _
    rw [hk, map_mul, map_mul, QuotientGroup.mk_mul_of_mem _ ((mem_U hP k.1).1 k.2 w)]
  refine Set.Finite.of_finite_image (f := F) ((Set.Finite.pi fun w : T => hO w.1).subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩ w -
    obtain ⟨u, hu, h⟩ := key c hc
    exact ⟨⟨_, (mem_U hP u).1 hu w.1⟩, (h w.1).symm⟩
  · intro a ha b hb e
    obtain ⟨u, hu, h⟩ := key a ha
    obtain ⟨u', hu', h'⟩ := key b hb
    rw [← a.out_eq', ← b.out_eq', QuotientGroup.eq, mem_U hP]
    intro w
    rw [map_mul, map_inv, ← QuotientGroup.eq]
    by_cases hw : w ∈ T
    · exact congrFun e ⟨w, hw⟩
    · rw [h w, h' w, QuotientGroup.mk_mul_of_mem _ (hT w hw), QuotientGroup.mk_mul_of_mem _ (hT w hw)]
      exact QuotientGroup.eq.2 ((Uw w).mul_mem ((Uw w).inv_mem ((mem_U hP u).1 hu w)) ((mem_U hP u').1 hu' w))

section op
variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem levelFunction_apply_out (f : LevelFunctions₂ L (R := ℂ) (M := M) U) (g x : FiniteAdelicGL₁₂ L) : f.1 (g * (x : FiniteAdelicGL₁₂ L ⧸ U).out) = f.1 (g * x) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U x
  rw [hk, ← mul_assoc]; exact f.2 k.1 k.2 _

theorem sum_shift {s : Finset (FiniteAdelicGL₁₂ L ⧸ U)} (hs : ∀ u : U, ∀ c, c ∈ s → u • c ∈ s) (f : LevelFunctions₂ L (R := ℂ) (M := M) U)
    (u : U) (g : FiniteAdelicGL₁₂ L) : ∑ c ∈ s, f.1 (g * u.1 * c.out) = ∑ c ∈ s, f.1 (g * c.out) := by
  refine Finset.sum_nbij' (fun c => u • c) (fun c => u⁻¹ • c) (fun c hc => hs u c hc) (fun c hc => hs u⁻¹ c hc)
    (fun c _ => inv_smul_smul u c) (fun c _ => smul_inv_smul u c) fun c _ => ?_
  have e : u • c = ((u.1 * c.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) := by
    conv_lhs => rw [← c.out_eq']
    rfl
  rw [e, levelFunction_apply_out, ← mul_assoc]

variable (σ : Representation ℂ (GL (Fin L.N) L.K) M)

def opL (s : Finset (FiniteAdelicGL₁₂ L ⧸ U)) (hs : ∀ u : U, ∀ c, c ∈ s → u • c ∈ s) :
    LevelFunctions₂ L (R := ℂ) (M := M) U →ₗ[ℂ] LevelFunctions₂ L (R := ℂ) (M := M) U where
  toFun f := ⟨fun g => ∑ c ∈ s, f.1 (g * c.out), fun u hu g => sum_shift hs f ⟨u, hu⟩ g⟩
  map_add' f f' := Subtype.ext (funext fun _ => Finset.sum_add_distrib)
  map_smul' r f := Subtype.ext (funext fun g =>
    show ∑ c ∈ s, r • f.1 (g * c.out) = r • ∑ c ∈ s, f.1 (g * c.out) from Finset.smul_sum.symm)

theorem cosetSumOperator_equivariant (s : Finset (FiniteAdelicGL₁₂ L ⧸ U)) (hs : ∀ u : U, ∀ c, c ∈ s → u • c ∈ s) (γ : GL (Fin L.N) L.K)
    (f : LevelFunctions₂ L (R := ℂ) (M := M) U) : opL s hs (LevelFunctionsRep L U σ γ f) = LevelFunctionsRep L U σ γ (opL s hs f) :=
  Subtype.ext (funext fun g => by simp [opL, ArtinGalois.ZCoh.LevelFunctionsRep, mul_assoc])

theorem stable_orbit (hL : Lev L U Uw S) (t : FiniteAdelicGL₁₂ L) :
    ∀ u : U, ∀ c, c ∈ (orbit_fin hL t).toFinset → u • c ∈ (orbit_fin hL t).toFinset := fun u c hc => by
  rw [Set.Finite.mem_toFinset] at hc ⊢
  exact (MulAction.mapsTo_smul_orbit u _) hc

def hop (hL : Lev L U Uw S) (t : FiniteAdelicGL₁₂ L) : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ) :=
  Rep.ofHom ⟨opL (orbit_fin hL t).toFinset (stable_orbit hL t),
    fun γ => LinearMap.ext fun f => cosetSumOperator_equivariant σ _ _ γ f⟩

theorem isHk_heckeOperator (hL : Lev L U Uw S) (t : FiniteAdelicGL₁₂ L) : IsHeckeOperator L U σ t (hop σ hL t) := fun f g => by
  show ∑ c ∈ _, _ = _
  rw [finsum_mem_eq_finite_toFinset_sum _ (orbit_fin hL t)]

theorem isHeckeOperator_eq {t : FiniteAdelicGL₁₂ L} {φ ψ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ)}
    (h : IsHeckeOperator L U σ t φ) (h' : IsHeckeOperator L U σ t ψ) : φ = ψ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => (h f g).trans (h' f g).symm)))

theorem hk_eq (hL : Lev L U Uw S) {t : FiniteAdelicGL₁₂ L} {φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ)}
    (h : IsHeckeOperator L U σ t φ) : φ = hop σ hL t := isHeckeOperator_eq σ h (isHk_heckeOperator σ hL t)

end op
end ArtinGaloisProofs.HalfIntegralShiftReduction
