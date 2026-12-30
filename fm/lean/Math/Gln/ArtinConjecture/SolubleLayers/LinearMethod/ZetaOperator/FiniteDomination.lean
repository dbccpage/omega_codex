import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMapDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.AdelicLattices
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {N : ℕ}

theorem IsNeat.exists_dominate {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (h : IsNeat U) :
    ∃ (T : Finset (List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N)) (P H : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → Chain K N), H [] = 0 ∧
      (∀ s a, ∀ x ∈ (H s a).support, x.1.length = s.length + 1) ∧
      (∀ γ s a, ∀ u ∈ U, H (s.map (γ * ·)) (iK K N γ * a * u) = (H s a).mapDomain fun x => (x.1.map (γ * ·), iK K N γ * x.2 * u)) ∧
      (∀ s a, ∀ x ∈ (P s a).support, ∃ y ∈ T, ∃ γ, ∃ u ∈ U, x = (y.1.map (γ * ·), iK K N γ * y.2 * u)) ∧
      ∀ (A : Type) [AddCommGroup A] (c : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A), c [] = 0 → ∀ s a,
        c s a = integ (P s a) c + integ (H s a) (cob c) + cob (fun s a => integ (H s a) c) s a := by
  classical
  let _ : MulAction (GL (Fin N) K) (FiniteAdelicGeneralLinear₂ K N ⧸ U) := .compHom _ (iK K N)
  obtain ⟨D⟩ := FiniteDomination.adelic h.compact h.isOpen (fun _ _ => rfl) h.free
  refine ⟨(D.fin.image fun y => (y.1, y.2.out)).toFinset, fun s a => (D.P a s).mapDomain (·, a), fun s a => (FiniteDomination.ht (D.P a) s).mapDomain (·, a),
    funext fun _ => Finsupp.mapDomain_zero, fun s a x m => ?_, fun γ s a u hu => ?_, fun s a x m => ?_, fun A _ c _ s a => ?_⟩
  · obtain ⟨t, k, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
    exact (FiniteDomination.ht_mem (K := .univ) (fun s _ => FiniteDomination.chainSpan_mono (D.mem a s) (by simp)) (by simp) k).2
  · have : FiniteDomination.ht (D.P ↑(iK K N γ * a)) (s.map (γ * ·)) = FiniteDomination.mp (γ * ·) (FiniteDomination.ht (D.P a) s) := FiniteDomination.rc_map _ _ (by simp)
      (fun x s y => by rw [show D.P ↑(iK K N γ * a) _ = _ from D.eqv γ a _]; simp [FiniteDomination.mp_cone]) s
    have e (z : FiniteDomination.Ch (GL (Fin N) K)) : FiniteDomination.mp (γ * ·) z = z.mapDomain (List.map (γ * ·)) := by
      simp [FiniteDomination.mp, FiniteDomination.ex, FiniteDomination.dl, Finsupp.linearCombination_apply, Finsupp.mapDomain]
    dsimp only
    rw [QuotientGroup.mk_mul_of_mem _ hu, this, e, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
  · obtain ⟨t, k, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
    obtain ⟨γ, (hγ : (_, QuotientGroup.mk (iK K N γ * a)) ∈ D.T)⟩ := (D.mem a s k).1
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U (iK K N γ * a)
    exact ⟨_, (Set.Finite.mem_toFinset _).2 ⟨_, hγ, rfl⟩, γ⁻¹, _, inv_mem u.2, by simp [e, mul_assoc]⟩
  · have e (z : FiniteDomination.Ch (GL (Fin N) K)) (c : _ → _ → A) : integ (z.mapDomain (·, a)) c = FiniteDomination.ex (c · a) z :=
      Finsupp.sum_mapDomain_index_inj (Prod.mk_left_injective a)
    simp only [e, Z.K.cob_apply]
    rw [← FiniteDomination.ex_bd, FiniteDomination.bd_ht (D.nil a) (D.bd_eq a), map_sub, map_sub, Z.K.map_cob, FiniteDomination.extend_delta]; abel

end ArtinSoluble.L.Op
