import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.Basic
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalIrreducibility
open ArtinGalois.CuspidalCohomologyInputs
variable {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (U : Subgroup (GL (Fin n) x.K))

theorem memFix (y : σ.V) : y ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U ↔ ∀ g ∈ U, σ.π g y = y := by
  unfold ArtinGalois.CohomologicalHeckeSystems.Fix
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall₂_congr fun g _ => sub_eq_zero

theorem piMul (g h : GL (Fin n) x.K) (v : σ.V) : σ.π (g * h) v = σ.π g (σ.π h v) := by
  rw [map_mul]; rfl

def F (v : σ.V) (q : GL (Fin n) x.K ⧸ U) : σ.V := σ.π (Quotient.out q) v

theorem F_mk {v : σ.V} (hv : v ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U) (g : GL (Fin n) x.K) :
    F σ U v (g : GL (Fin n) x.K ⧸ U) = σ.π g v := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U g
  change σ.π (Quotient.out (g : GL (Fin n) x.K ⧸ U)) v = _
  erw [hk]
  rw [piMul, (memFix σ U v).1 hv k k.2]

theorem F_smul {v : σ.V} (hv : v ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U) (u : U) (q : GL (Fin n) x.K ⧸ U) :
    F σ U v (u • q) = σ.π u (F σ U v q) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    change F σ U v (((u : GL (Fin n) x.K) * g : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U) = _
    rw [F_mk σ U hv, F_mk σ U hv, piMul]

theorem orb_fin (ho : IsOpen (U : Set (GL (Fin n) x.K))) (hc : IsCompact (U : Set (GL (Fin n) x.K)))
    (q : GL (Fin n) x.K ⧸ U) : (MulAction.orbit U q).Finite := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    have : DiscreteTopology (GL (Fin n) x.K ⧸ U) := QuotientGroup.discreteTopology ho
    have h := (hc.image (f := fun u => ((u * g : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U))
      (QuotientGroup.continuous_mk.comp (continuous_mul_const g))).finite_of_discrete
    apply h.subset
    rintro _ ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩

theorem orb_iff (u : U) (q h : GL (Fin n) x.K ⧸ U) :
    h ∈ MulAction.orbit U q ↔ u • h ∈ MulAction.orbit U q := by
  rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]

def S (v : σ.V) (q : GL (Fin n) x.K ⧸ U) : σ.V := ∑ᶠ h ∈ MulAction.orbit U q, F σ U v h

theorem exists_isLocalHeckeOperator (ho : IsOpen (U : Set (GL (Fin n) x.K))) (hc : IsCompact (U : Set (GL (Fin n) x.K)))
    (t : GL (Fin n) x.K) : ∃ T, IsLocalHeckeOperator σ U t T := by
  have hf := orb_fin U ho hc (t : GL (Fin n) x.K ⧸ U)
  let L : ArtinGalois.CohomologicalHeckeSystems.Fix σ U →ₗ[ℂ] σ.V := ∑ h ∈ hf.toFinset, (σ.π (Quotient.out h)).comp (ArtinGalois.CohomologicalHeckeSystems.Fix σ U).subtype
  have hL : ∀ v : ArtinGalois.CohomologicalHeckeSystems.Fix σ U, L v = ∑ h ∈ hf.toFinset, F σ U v h := by
    intro v; simp [L, F]
  refine ⟨L.codRestrict (ArtinGalois.CohomologicalHeckeSystems.Fix σ U) ?_, ?_⟩
  · intro v
    rw [memFix]
    intro u hu
    rw [hL, map_sum]
    refine Finset.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : U)) (fun h => ?_) (fun h _ => ?_)
    · simp only [Set.Finite.mem_toFinset, MulAction.toPerm_apply]
      exact orb_iff U ⟨u, hu⟩ _ _
    · exact (F_smul σ U v.2 ⟨u, hu⟩ h).symm
  · intro v
    change L v = _
    rw [hL, finsum_mem_eq_finite_toFinset_sum _ hf]
    rfl

theorem span_top {v : σ.V} (hv : v ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U) (h0 : v ≠ 0) :
    Submodule.span ℂ (Set.range (F σ U v)) = ⊤ := by
  let P : Subrepresentation σ.π := ⟨Submodule.span ℂ (Set.range (F σ U v)), by
    intro g w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨q, rfl⟩ := hw
      refine Submodule.subset_span ⟨((g * Quotient.out q : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U), ?_⟩
      rw [F_mk σ U hv, piMul]; rfl
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha⟩
  have := σ.irr
  rcases IsSimpleOrder.eq_bot_or_eq_top P with h | h
  · exfalso
    apply h0
    have hm : v ∈ P.toSubmodule := Submodule.subset_span ⟨((1 : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ U), by
      rw [F_mk σ U hv]; simp⟩
    rw [h] at hm
    exact (Submodule.mem_bot ℂ).1 hm
  · exact congrArg Subrepresentation.toSubmodule h

theorem sum_mem (ho : IsOpen (U : Set (GL (Fin n) x.K))) (hc : IsCompact (U : Set (GL (Fin n) x.K)))
    {v z : σ.V} (hv : v ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U) (hz : z ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U) (hsp : z ∈ Submodule.span ℂ (Set.range (F σ U v)))
    (M : Submodule ℂ σ.V) (hM : ∀ q, S σ U v q ∈ M) : z ∈ M := by
  obtain ⟨c, hcz⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hsp
  have : ∀ q : c.support, Finite (MulAction.orbit U (q : GL (Fin n) x.K ⧸ U)) :=
    fun q => (orb_fin U ho hc q.1).to_subtype
  let f : U →* ((q : c.support) → Equiv.Perm (MulAction.orbit U (q : GL (Fin n) x.K ⧸ U))) :=
    MonoidHom.pi fun q => MulAction.toPermHom U (MulAction.orbit U (q : GL (Fin n) x.K ⧸ U))
  have : Fintype f.range := Fintype.ofFinite _
  have hr : ∀ p : f.range, ∃ u : U, f u = p := fun p => p.2
  choose r hr using hr
  have heq : ∀ (a b : U), f a = f b → ∀ q ∈ c.support, ∀ h ∈ MulAction.orbit U q, a • h = b • h := by
    intro a b hab q hq h hh
    exact congrArg Subtype.val (congrArg (fun e => e ⟨h, hh⟩) (congrFun hab ⟨q, hq⟩))
  let E : σ.V → σ.V := fun w => ∑ p : f.range, σ.π (r p) w
  have hEinv : ∀ q ∈ c.support, ∀ h ∈ MulAction.orbit U q, E (F σ U v h) = E (F σ U v q) := by
    rintro q hq h ⟨a, rfl⟩
    refine Fintype.sum_equiv (Equiv.mulRight (⟨f a, a, rfl⟩ : f.range)) _ _ fun p => ?_
    rw [← F_smul σ U hv, ← F_smul σ U hv]
    congr 1
    rw [← mul_smul]
    refine heq _ _ ?_ q hq q (MulAction.mem_orbit_self q)
    rw [map_mul, hr, hr]
    rfl
  have hES : ∀ q ∈ c.support, E (F σ U v q) ∈ M := by
    intro q hq
    have hf := orb_fin U ho hc q
    have hS : S σ U v q = ∑ h ∈ hf.toFinset, F σ U v h := finsum_mem_eq_finite_toFinset_sum _ hf
    have hu : ∀ u : U, σ.π u (S σ U v q) = S σ U v q := by
      intro u
      rw [hS, map_sum]
      refine Finset.sum_equiv (MulAction.toPerm u) (fun h => ?_) (fun h _ => ?_)
      · simp only [Set.Finite.mem_toFinset, MulAction.toPerm_apply]
        exact orb_iff U u _ _
      · exact (F_smul σ U hv u h).symm
    have h1 : (hf.toFinset.card : ℂ) • E (F σ U v q) ∈ M := by
      have : (hf.toFinset.card : ℂ) • E (F σ U v q) = ∑ h ∈ hf.toFinset, E (F σ U v h) := by
        rw [Finset.sum_congr rfl (fun h hh => hEinv q hq h (hf.mem_toFinset.1 hh)),
          Finset.sum_const, Nat.cast_smul_eq_nsmul]
      rw [this]
      simp only [E]
      rw [Finset.sum_comm]
      refine Submodule.sum_mem _ fun p _ => ?_
      rw [← map_sum, ← hS, hu]
      exact hM q
    have hne : (hf.toFinset.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨q, hf.mem_toFinset.2 (MulAction.mem_orbit_self q)⟩)
    exact (Submodule.smul_mem_iff _ hne).1 h1
  have hEz : E z = (Fintype.card f.range : ℂ) • z := by
    simp only [E, (memFix σ U z).1 hz _ (SetLike.coe_mem _)]
    rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hEc : E z ∈ M := by
    have : E z = ∑ q ∈ c.support, c q • E (F σ U v q) := by
      simp only [E, ← hcz, Finsupp.sum, map_sum, map_smul, Finset.smul_sum]
      exact Finset.sum_comm
    rw [this]
    exact Submodule.sum_mem _ fun q hq => M.smul_mem _ (hES q hq)
  rw [hEz] at hEc
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 hEc

end ArtinGaloisProofs.LocalIrreducibility

theorem ArtinGalois.CuspidalOccurrence.locIrr_holds : ArtinGalois.CuspidalOccurrence.LocIrr := by
  intro x n σ U ho hc W hW
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff W).1 hne
  refine eq_top_iff.2 fun z _ => ?_
  have hy0' : (y : σ.V) ≠ 0 := fun e => hy0 (Subtype.ext e)
  have hsp : (z : σ.V) ∈ Submodule.span ℂ (Set.range (ArtinGaloisProofs.LocalIrreducibility.F σ U y)) := by
    rw [ArtinGaloisProofs.LocalIrreducibility.span_top σ U y.2 hy0']; trivial
  have h := ArtinGaloisProofs.LocalIrreducibility.sum_mem σ U ho hc y.2 z.2 hsp (W.map (ArtinGalois.CohomologicalHeckeSystems.Fix σ U).subtype) (fun q => by
    induction q using QuotientGroup.induction_on with
    | H t =>
      obtain ⟨T, hT⟩ := ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator σ U ho hc t
      exact ⟨T y, hW t T hT y hy, hT y⟩)
  obtain ⟨w, hw, e⟩ := h
  rwa [← Subtype.ext (show (w : σ.V) = z from e)]
