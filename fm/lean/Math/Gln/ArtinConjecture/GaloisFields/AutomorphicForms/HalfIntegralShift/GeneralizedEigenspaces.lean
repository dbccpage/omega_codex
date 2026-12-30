import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.LevelInclusion
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank} {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin L.N) L.K) M)
  {U U' : Subgroup (FiniteAdelicGL₁₂ L)} {Uw Uw' : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S S' : Set (RamanujanSelberg.Pl L.K)}

theorem orb_surj (hN : Nice U U') (t : FiniteAdelicGL₁₂ L) {u : FiniteAdelicGL₁₂ L} (hu : u ∈ U) :
    ∃ a ∈ U', ((u * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) = ((a * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) := by
  obtain ⟨a, ha, b, hb, e⟩ := hN.2.2 t u hu
  refine ⟨a, ha, ?_⟩
  rw [show u * t = a * t * (b * u) by rw [← mul_assoc, ← e]; group,
    QuotientGroup.mk_mul_of_mem _ (U.mul_mem (hN.1 hb) hu)]

theorem sum_fib {α β : Type} (s : Finset α) (t : Finset β) (p : α → β) (hp : ∀ a ∈ s, p a ∈ t)
    (k : ℕ) (hk : ∀ b ∈ t, (s.filter fun a => p a = b).card = k) (Φ : β → M) :
    ∑ a ∈ s, Φ (p a) = (k : ℂ) • ∑ b ∈ t, Φ b := by
  rw [← Finset.sum_fiberwise_of_maps_to hp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const, hk b hb,
    Nat.cast_smul_eq_nsmul]

theorem heckeOperator_inclusion (hL : Lev L U Uw S) (hL' : Lev L U' Uw' S') (hN : Nice U U') (t : FiniteAdelicGL₁₂ L) :
    ∃ k : ℕ, incl σ hN.1 ≫ hop σ hL' t = (k : ℂ) • (hop σ hL t ≫ incl σ hN.1) ∧
      ((∀ a ∈ U', ∀ b ∈ U', ((a * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) = ((b * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) →
        ((a * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U') = ((b * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U')) → k = 1) := by
  set s := (orbit_fin hL' t).toFinset
  set r := (orbit_fin hL t).toFinset
  let p : FiniteAdelicGL₁₂ L ⧸ U' → FiniteAdelicGL₁₂ L ⧸ U := fun c => (c.out : FiniteAdelicGL₁₂ L ⧸ U)
  have pm : ∀ x : FiniteAdelicGL₁₂ L, p (x : FiniteAdelicGL₁₂ L ⧸ U') = (x : FiniteAdelicGL₁₂ L ⧸ U) := fun x => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U' x
    show ((x : FiniteAdelicGL₁₂ L ⧸ U').out : FiniteAdelicGL₁₂ L ⧸ U) = _
    rw [hk, QuotientGroup.mk_mul_of_mem _ (hN.1 k.2)]
  have hp : ∀ a ∈ s, p a ∈ r := fun a ha => by
    obtain ⟨u, rfl⟩ := (orbit_fin hL' t).mem_toFinset.1 ha
    refine (orbit_fin hL t).mem_toFinset.2 ⟨⟨u.1, hN.1 u.2⟩, ?_⟩
    exact (pm (u.1 * t)).symm
  let b0 : FiniteAdelicGL₁₂ L ⧸ U := (t : FiniteAdelicGL₁₂ L ⧸ U)
  let k := (s.filter fun a => p a = b0).card
  have hk : ∀ b ∈ r, (s.filter fun a => p a = b).card = k := fun b hb => by
    obtain ⟨u, rfl⟩ := (orbit_fin hL t).mem_toFinset.1 hb
    obtain ⟨a, ha, e⟩ := orb_surj hN t u.2
    let A : U' := ⟨a, ha⟩
    have e' : (u • (t : FiniteAdelicGL₁₂ L ⧸ U)) = ((a * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) := e
    have pe : ∀ (B : U') c, p (B • c) = ((B.1 * c.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) := fun B c => by
      rw [show B • c = ((B.1 * c.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U') from (congrArg (B • ·) (QuotientGroup.out_eq' c).symm).trans rfl, pm]
    have st : ∀ (B : U') c, c ∈ s → B • c ∈ s := fun B c hc => stable_orbit hL' t B c hc
    refine Finset.card_nbij' (fun c => A⁻¹ • c) (fun c => A • c) (fun c hc => ?_) (fun c hc => ?_)
      (fun c _ => smul_inv_smul A c) (fun c _ => inv_smul_smul A c)
    · simp only [Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq] at hc ⊢
      refine ⟨st _ c hc.1, ?_⟩
      rw [pe]
      have h2 : ((c.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) = ((a * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) := hc.2.trans e'
      show ((a⁻¹ * c.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) = ((t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U)
      rw [QuotientGroup.eq] at h2 ⊢
      simpa [mul_assoc] using h2
    · simp only [Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq] at hc ⊢
      refine ⟨st _ c hc.1, ?_⟩
      rw [pe]
      show ((a * c.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) = u • (t : FiniteAdelicGL₁₂ L ⧸ U)
      rw [e']
      have h2 : ((c.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) = ((t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) := hc.2
      rw [QuotientGroup.eq] at h2 ⊢
      simpa [mul_assoc] using h2
  refine ⟨k, levelFunctionRep_hom_ext fun f g => ?_, fun inj => ?_⟩
  · show ∑ c ∈ s, f.1 (g * c.out) = (k : ℂ) • ∑ c ∈ r, f.1 (g * c.out)
    rw [← sum_fib s r p hp k (fun b hb => by convert hk b hb) fun b => f.1 (g * b.out)]
    exact Finset.sum_congr rfl fun c _ => (levelFunction_apply_out f g c.out).symm
  · refine Finset.card_eq_one.2 ⟨(t : FiniteAdelicGL₁₂ L ⧸ U'), Finset.ext fun c => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hc, h⟩ => ?_, fun h => h ▸ ⟨(orbit_fin hL' t).mem_toFinset.2 (MulAction.mem_orbit_self _), pm t⟩⟩
    obtain ⟨u, rfl⟩ := (orbit_fin hL' t).mem_toFinset.1 hc
    have h' : ((u.1 * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) = ((1 * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) := by
      rw [one_mul]; exact (pm _).symm.trans h
    have := inj u.1 u.2 1 U'.one_mem h'
    rw [one_mul] at this
    exact this

theorem isLoc_one {w v : RamanujanSelberg.Pl L.K} {j : ℕ} {ϖ : (w.adicCompletion L.K)ˣ} {t : FiniteAdelicGL₁₂ L} (h : IsLoc L w j ϖ t)
    (hv : v ≠ w) : at' v t = 1 :=
  Units.ext (Matrix.ext fun a b => (h a b v).trans (by simp [hv, Matrix.one_apply]))

theorem inclusion_comp_heckeOperator_of_local (hL : Lev L U Uw S) (hL' : Lev L U' Uw' S') (hN : Nice U U') {w : RamanujanSelberg.Pl L.K}
    (hw : Uw' w = Uw w) {t : FiniteAdelicGL₁₂ L} (ht : ∀ v, v ≠ w → at' v t = 1) :
    incl σ hN.1 ≫ hop σ hL' t = hop σ hL t ≫ incl σ hN.1 := by
  obtain ⟨k, e, h1⟩ := heckeOperator_inclusion σ hL hL' hN t
  rw [e, h1 fun a ha b hb h => ?_, Nat.cast_one, one_smul]
  rw [QuotientGroup.eq] at h ⊢
  refine (mem_U hL'.1 _).2 fun v => ?_
  by_cases hv : v = w
  · subst hv; rw [hw]; exact (mem_U hL.1 _).1 h v
  · simp only [map_mul, map_inv, ht v hv, mul_one]
    exact (Uw' v).mul_mem ((Uw' v).inv_mem ((mem_U hL'.1 a).1 ha v)) ((mem_U hL'.1 b).1 hb v)

def GEv {X : Type*} [AddCommGroup X] [Module ℂ X] (T : Module.End ℂ X) (c : ℂ) (x : X) : Prop :=
  ∃ k : ℕ, ((T - c • 1) ^ k) x = 0

theorem mem_iSup_ker_pow_iff_generalizedEigenvector {X : Type*} [AddCommGroup X] [Module ℂ X] (T : Module.End ℂ X) (c : ℂ) (x : X) :
    x ∈ ⨆ k : ℕ, LinearMap.ker ((T - c • 1) ^ k) ↔ GEv T c x := by
  have hm : Monotone fun k : ℕ => LinearMap.ker ((T - c • 1) ^ k) := fun a b hab y hy => by
    simp only [LinearMap.mem_ker] at hy ⊢
    rw [← Nat.sub_add_cancel hab, pow_add, Module.End.mul_apply, hy, map_zero]
  rw [Submodule.mem_iSup_of_directed _ hm.directed_le]
  rfl

theorem map_sub_smul_one_pow_of_intertwining {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] {T : Module.End ℂ X}
    {T' : Module.End ℂ Y} {F : X →ₗ[ℂ] Y} (h : ∀ x, F (T x) = T' (F x)) (c : ℂ) (k : ℕ) (x : X) :
    F (((T - c • 1) ^ k) x) = ((T' - c • 1) ^ k) (F x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    simp [h]

theorem mem_GE (hL : Lev L U Uw S) {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ} {x : HcV L U σ i} :
    x ∈ GeneralisedEigenspace L U σ S A i ↔ ∀ w, w ∉ S → ∀ (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ), RamanujanSelberg.Unif w ϖ →
      ∀ t : FiniteAdelicGL₁₂ L, IsLoc L w j ϖ t → GEv (InducedCohomologyMap (hop σ hL t) i) (ev L w j (A w)) x := by
  unfold GeneralisedEigenspace
  simp only [Submodule.mem_iInf]
  constructor
  · intro h w hw j ϖ hϖ t ht
    exact (mem_iSup_ker_pow_iff_generalizedEigenvector _ _ x).1 (h w hw j ϖ hϖ t ht _ (isHk_heckeOperator σ hL t))
  · intro h w hw j ϖ hϖ t ht φ hφ
    rw [hk_eq σ hL hφ, cohomologyEnd_eq_inducedCohomologyMap]
    exact (mem_iSup_ker_pow_iff_generalizedEigenvector _ _ x).2 (h w hw j ϖ hϖ t ht)

theorem GE_incl (hL : Lev L U Uw S) (hL' : Lev L U' Uw' S') (hN : Nice U U') (hS : S ⊆ S')
    (hw : ∀ w ∉ S', Uw' w = Uw w) {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ} {x : HcV L U σ i}
    (hx : x ∈ GeneralisedEigenspace L U σ S A i) : InducedCohomologyMap (incl σ hN.1) i x ∈ GeneralisedEigenspace L U' σ S' A i := by
  rw [mem_GE σ hL] at hx
  rw [mem_GE σ hL']
  intro w hw' j ϖ hϖ t ht
  obtain ⟨k, hk⟩ := hx w (fun h => hw' (hS h)) j ϖ hϖ t ht
  refine ⟨k, ?_⟩
  rw [← map_sub_smul_one_pow_of_intertwining (T := InducedCohomologyMap (hop σ hL t) i) (fun y => by
    rw [← inducedCohomologyMap_comp, ← inducedCohomologyMap_comp, inclusion_comp_heckeOperator_of_local σ hL hL' hN (hw w hw') fun v hv => isLoc_one ht hv]) _ k x, hk, map_zero]

theorem GE_refl (hL : Lev L U Uw S) (hL' : Lev L U' Uw' S') (hN : Nice U U')
    {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ} {x : HcV L U σ i} (hw : ∀ w ∉ S', Uw' w = Uw w)
    (hx : InducedCohomologyMap (incl σ hN.1) i x ∈ GeneralisedEigenspace L U' σ S' A i) :
    ∀ w, w ∉ S' → ∀ (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ), RamanujanSelberg.Unif w ϖ →
      ∀ t : FiniteAdelicGL₁₂ L, IsLoc L w j ϖ t → GEv (InducedCohomologyMap (hop σ hL t) i) (ev L w j (A w)) x := by
  rw [mem_GE σ hL'] at hx
  intro w hw' j ϖ hϖ t ht
  obtain ⟨k, hk⟩ := hx w hw' j ϖ hϖ t ht
  refine ⟨k, cohomologyMap_inclusion_injective σ hL hL' hN.1 i ?_⟩
  rw [map_sub_smul_one_pow_of_intertwining (T' := InducedCohomologyMap (hop σ hL' t) i) (fun y => by
    rw [← inducedCohomologyMap_comp, ← inducedCohomologyMap_comp, inclusion_comp_heckeOperator_of_local σ hL hL' hN (hw w hw') fun v hv => isLoc_one ht hv]) _ k x, hk, map_zero]

theorem exists_cohomologyMap_heckeOperator_inclusion_eq_smul (hL : Lev L U Uw S) (hL' : Lev L U' Uw' S') (hN : Nice U U') (t : FiniteAdelicGL₁₂ L) (i : ℕ) :
    ∃ k : ℂ, ∀ x, InducedCohomologyMap (hop σ hL' t) i (InducedCohomologyMap (incl σ hN.1) i x) = InducedCohomologyMap (incl σ hN.1) i (k • InducedCohomologyMap (hop σ hL t) i x) := by
  obtain ⟨k, e, -⟩ := heckeOperator_inclusion σ hL hL' hN t
  exact ⟨k, fun x => by rw [← inducedCohomologyMap_comp, e, inducedCohomologyMap_smul, inducedCohomologyMap_comp, map_smul]⟩

end ArtinGaloisProofs.HalfIntegralShiftReduction
