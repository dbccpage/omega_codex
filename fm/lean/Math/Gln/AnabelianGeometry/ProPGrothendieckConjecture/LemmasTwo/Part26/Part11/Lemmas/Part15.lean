import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem lo_em {p : ℕ} {k Ω Q : Type} [Field k] [Field Ω] [Algebra k Ω] [Group Q] [TopologicalSpace Q] {M : IntermediateField k Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q}
    (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M C h) : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h := by
  obtain ⟨⟨c1, c2, c3, c4, -⟩, hc, hs, hk, ⟨x, y, n⟩, hI⟩ := mc
  have tr : ∀ V, IsPlaceTrivialOnConstants k V → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ NuS M C Set.univ := fun V pl s i => by
    have m : h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} ∈ ({{1}} : Set (Set Q)) := by rw [hI]; exact ⟨V, pl, rfl⟩
    rw [← hk]
    exact MonoidHom.mem_ker.2 (Set.mem_singleton_iff.1 ((Set.mem_singleton_iff.1 m).subset ⟨s, i, rfl⟩))
  have le : ∀ S : Set ℕ, NuS M ∅ S ≤ NuS M C S := fun S => le_sInf fun U u =>
    sInf_le ⟨u.1, u.2.1, u.2.2.1, fun V pl _ s i => Subgroup.mem_sInf.1 (tr V pl s i) U ⟨u.1, u.2.1, fun _ _ _ => trivial, u.2.2.2⟩⟩
  exact ⟨⟨c1, c2, c3, c4, Set.finite_empty⟩, hc, hs, hk.trans (le_antisymm (le_sInf fun U u => sInf_le ⟨u.1, u.2.1, u.2.2.1, fun V pl _ => u.2.2.2 V pl (Set.notMem_empty _)⟩) (le _)),
    ⟨x, y, fun o => n (le _ o)⟩, hI⟩
theorem lo_cm {T : Type} [CommGroup T] {g : ℕ} (u v : Fin g → T) : rel u v = 1 := by
  have : (fun i => u i * v i * (u i)⁻¹ * (v i)⁻¹) = fun _ => 1 := funext fun i => by rw [mul_comm (u i), mul_inv_cancel_right, mul_inv_cancel]
  rw [rel, this, List.ofFn_const, List.prod_replicate, one_pow]
theorem card_locallyConstant_hom_zmod_two {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {g : ℕ} {a b : Fin g → P} {y : Fin 0 → P} (pa : ProfiniteSurfaceGroupLocal.PreAll a b y) :
    Nat.card {t : P →* Multiplicative (ZMod 2) // IsLocallyConstant t} = 2 ^ g * 2 ^ g := by
  have r : ∀ u v : Fin g → Multiplicative (ZMod 2), _ := fun u v => (ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators u v Fin.elim0).trans (lo_cm u v)
  have bij : Function.Bijective fun t : {t : P →* Multiplicative (ZMod 2) // IsLocallyConstant t} => ((t.1 ∘ a, t.1 ∘ b) : (Fin g → Multiplicative (ZMod 2)) × (Fin g → Multiplicative (ZMod 2))) := by
    refine ⟨fun s t e => Subtype.ext ?_, fun z => ?_⟩
    · exact (pa.2 _ (t.1 ∘ a) (t.1 ∘ b) Fin.elim0 (r _ _)).unique ⟨s.2, congrFun (congrArg Prod.fst e), congrFun (congrArg Prod.snd e), fun c => c.elim0⟩ ⟨t.2, fun _ => rfl, fun _ => rfl, fun c => c.elim0⟩
    · obtain ⟨t, ⟨t0, ta, tb, -⟩, -⟩ := pa.2 _ z.1 z.2 Fin.elim0 (r _ _)
      exact ⟨⟨t, t0⟩, Prod.ext (funext ta) (funext tb)⟩
  have c2 : Nat.card (Multiplicative (ZMod 2)) = 2 := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  rw [Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_prod, Nat.card_fun, c2, Nat.card_fin]
theorem genus_unique_of_presentation {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {g g' : ℕ} {a b : Fin g → P} {y : Fin 0 → P} {a' b' : Fin g' → P} {y' : Fin 0 → P} (pa : ProfiniteSurfaceGroupLocal.PreAll a b y) (pa' : ProfiniteSurfaceGroupLocal.PreAll a' b' y') :
    g = g' := by
  have e := (card_locallyConstant_hom_zmod_two pa).symm.trans (card_locallyConstant_hom_zmod_two pa')
  rw [← pow_add, ← pow_add] at e
  have := Nat.pow_right_injective (le_refl 2) e
  omega
