import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.SimpleUnderPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart04.Part02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR
theorem mem_closed_subgroup_of_generators_mem₆ {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (D : Subgroup Y.Q) (c : IsClosed (D : Set Y.Q)) (m : ∀ i, Sum.elim Y.a Y.b i ∈ D) (y) : y ∈ D := H.h_dn (p := p) (x := Sum.elim Y.a Y.b) (fun N n _ => Y.pro ⟨N, n⟩) Y.sf D c m y
theorem powersToOpenSubgroups_holds : PowersToOpenSubgroups := fun p hp Y => ⟨p, hp.out.ne_zero, fun G _ _ _ α cα pp ψ lc h O => by
  have : Module.Finite ℂ_[p] (ContinuousTwistedCocycles ψ) := .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] (Sum.elim Y.a Y.b) ∘ₗ (ContinuousTwistedCocycles ψ).subtype) ((injective_iff_map_eq_zero _).2 fun c e => Subtype.ext (funext (mem_closed_subgroup_of_generators_mem₆ Y
    ⟨⟨⟨{y | c.1 y = 0}, fun a b => by simp only [Set.mem_ofPred_eq] at *; rw [(continuous_and_cocycle_of_mem_Zc₂ c.2).2, a, b, mul_zero, add_zero]⟩, twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ c.2).2⟩, fun a => by simp only [Set.mem_ofPred_eq] at *; rw [twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ c.2).2, a, mul_zero, neg_zero]⟩
      (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ c.2).1 continuous_const) (congrFun e))))
  let Γ : Subgroup G := ⟨⟨⟨{e | ψ ∘ α e = ψ}, fun {a b} u v => funext fun y => by rw [map_mul]; exact (congrFun u _).trans (congrFun v y)⟩, funext fun y => by simp⟩, fun {a} u => funext fun y => (congrFun u _).symm.trans (by simp)⟩
  have BZ : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := Submodule.span_mono (Set.singleton_subset_iff.2 ⟨(IsLocallyConstant.continuous lc).sub continuous_const, fun u v => by simp; ring⟩)
  let r : Γ → ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] ContinuousTwistedCocycles ψ := fun e => (LinearMap.funLeft ℂ_[p] ℂ_[p] (α (e⁻¹).1)).restrict fun c m => Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp (cα.comp (Continuous.prodMk_right _)), fun u v =>
    (congrArg c (map_mul _ u v)).trans (((continuous_and_cocycle_of_mem_Zc₂ m).2 _ _).trans (congrArg (_ + · * _) (congrFun (e⁻¹).2 u)))⟩
  let B := (TwistedCoboundaries ψ).comap (ContinuousTwistedCocycles ψ).subtype
  let ρ : Γ →* Module.End ℂ_[p] (ContinuousTwistedCocycles ψ ⧸ B) := ⟨⟨fun e => B.mapQ B (r e) fun c m => by
    obtain ⟨a, k⟩ := Submodule.mem_span_singleton.1 m
    exact Submodule.mem_span_singleton.2 ⟨a, funext fun y => (congrArg (fun t => a * (t - 1)) (congrFun (e⁻¹).2 y).symm).trans (congrFun k _)⟩,
    B.linearMap_qext (LinearMap.ext fun c => congrArg B.mkQ (Subtype.ext (funext fun y => congrArg c.1 (by simp))))⟩, fun a b => B.linearMap_qext (LinearMap.ext fun c => congrArg B.mkQ (Subtype.ext (funext fun y => congrArg c.1 (by simp))))⟩
  have s1 : K.IsSimpleUnder₂ ρ (Set.range (· ^ p)) := fun W w => (h ((W.comap B.mkQ).map (ContinuousTwistedCocycles ψ).subtype) (fun c m => ⟨⟨c, BZ m⟩, B.le_comap_mkQ W (show (⟨c, BZ m⟩ : ContinuousTwistedCocycles ψ) ∈ B from m), rfl⟩) (Submodule.map_subtype_le _ _) (by
    rintro _ ⟨g, u, rfl⟩ - _ ⟨c, m, rfl⟩
    exact ⟨r (⟨g, u⟩⁻¹ ^ p) c, w _ ⟨_, rfl⟩ _ m, funext fun y => congrArg c.1 (by simp)⟩)).imp (fun e => (Submodule.eq_bot_iff _).2 (B.mkQ_surjective.forall.2 fun c m => (Submodule.Quotient.mk_eq_zero B).2 (e.le ⟨c, m, rfl⟩)))
      fun e => Submodule.eq_top_iff'.2 (B.mkQ_surjective.forall.2 fun c => let ⟨_, m, k⟩ := e.ge c.2; Subtype.ext k ▸ m)
  have := O.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, e⟩ := pp ⟨O.toSubgroup.normalCore ⊔ α.ker, Subgroup.isOpen_mono le_sup_left (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O.toSubgroup.normalCore_isClosed O.isClosed))⟩ le_sup_right
  obtain ⟨n, -, e⟩ := (Nat.dvd_prime_pow hp.out).1 ((Subgroup.relIndex_dvd_index_of_normal (O.toSubgroup.normalCore ⊔ α.ker) Γ).trans e.dvd)
  have s2 : K.IsSimpleUnder₂ ρ ((O.toSubgroup.normalCore ⊔ α.ker).subgroupOf Γ) := (subsingleton_or_nontrivial (ContinuousTwistedCocycles ψ ⧸ B)).elim (fun _ _ _ => .inl (Subsingleton.elim _ _)) fun _ => K.simple_of_normal_index_pow s1 n _ inferInstance e
  refine fun F f1 f2 f3 => (s2 ((F.comap (ContinuousTwistedCocycles ψ).subtype).map B.mkQ) ?_).imp (fun e => f1.antisymm' fun c m => (Submodule.Quotient.mk_eq_zero B (x := ⟨c, f2 m⟩)).1 (e.le ⟨_, m, rfl⟩)) fun e => f2.antisymm fun c m => ?_
  · rintro g u _ ⟨c, m, rfl⟩
    obtain ⟨o, a, z, b, k⟩ := Subgroup.mem_sup_of_normal_right.1 (inv_mem u)
    replace k : α o = α (g⁻¹).1 := by rw [← show o * z = (g⁻¹).1 from k, map_mul, show α z = 1 from b, mul_one]
    exact ⟨r g c, show c.1 ∘ α (g⁻¹).1 ∈ F from k ▸ f3 o (O.toSubgroup.normalCore_le a) (k ▸ (g⁻¹).2) _ m, rfl⟩
  obtain ⟨d, u, v⟩ := e.ge (Submodule.mem_top (x := B.mkQ ⟨c, m⟩))
  simpa using sub_mem (show d.1 ∈ F from u) (f1 ((Submodule.Quotient.eq B).1 v))⟩
end ProPGrothendieck.MonodromyTensorLemmas.M
