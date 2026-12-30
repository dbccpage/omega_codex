import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.Kuhn
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.Uniqueness

open Matrix Filter Topology
namespace ArtinSoluble.C.Zeta.EisensteinKronecker
open Z.K
open scoped ComplexOrder
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {r : ℕ} (o : Fin (r + 1) ≃ n × X.Φ) (v : Module.Basis (Fin (r + 1)) ℂ (n × X.Φ → ℂ)) {u : Fin r → GL n k}

theorem jet_stair (hu : IsTorus X v u) (hd : ∀ i, IsAut X (u i) ∧ IsDiag v (X.gl (u i))) : ∃ s : ℤˣ,
    ∀ N (y : n → k), Dvd X 0 y → ¬ Dvd X N y → (∀ i, Dvd X N (y ᵥ* (u i).val - y)) →
    ∀ φ ∈ ball X N y, Vanishes X φ → (∀ i x, φ ((u i).val *ᵥ x) = φ x) →
    ∀ e, IsKoszulStaircase dC (fun i b => act (u i) b - b) (fun r => rat (glob X N y r)) (fun r => rat (loc X N y r)) (List.finRange r) e →
      HasPoles o (dC (e [])) φ → ∃ G : (n × X.Φ → ℂ) → ℂ, AnalyticAt ℂ G 0 ∧ ↑G = atNil (e (List.finRange r)) ∧
      ∀ w ≥ 3, Even w → (∀ i, (X.gl (u i)).val.det ^ w = 1) → basisDeterminant o v * jet v (w - 1) G = (s : ℤ) * series X v u φ w := by
  obtain ⟨γ, gen, eg, free⟩ := Val.exists_hom hu fun i => (hd i).2
  have all (P : Subgroup (GL n k)) (h : ∀ i, u i ∈ P) : ∀ g, γ g ∈ P := Val.tor_mem (P.comap γ) fun i => by rw [Subgroup.mem_comap, gen]; exact h i
  have bd := hu.bounded.imp fun D h => And.intro h.1 fun g => h.2 _ (all _ (fun i => Subgroup.subset_closure (Set.mem_range_self i)) g)
  have eg' (m σ) : eig v (X.gl (γ m)) σ = ∏ i, eig v (X.gl (u i)) σ ^ m.toAdd i := by rw [eig, eg]; simp
  have diag (m) : IsDiag v (X.gl (γ m)) := fun σ => by rw [eg, eg']
  obtain ⟨H, pos, hH⟩ : ∃ H : Matrix _ _ ℂ, H.PosDef ∧ ∀ z w, herm H z w = ∑ σ, v.repr z σ * star (v.repr w σ) :=
    ⟨pullbackHermitianForm (LinearMap.toMatrix' v.equivFun.toLinearMap) 1, posDef_pullbackHermitianForm (fun a b e => by simpa using e) .one,
      fun z w => by rw [herm_pullbackHermitianForm]; simp [herm, dotProduct]⟩
  obtain ⟨s, hs⟩ := sum_gauss (Fin.revPerm.trans o) v hu (fun i => (hd i).2) (fun m => pullbackHermitianForm (X.gl (γ (.ofAdd m))).val H) fun m z w => by
    rw [herm_pullbackHermitianForm, hH]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [(Unfold.diag (diag _)).2, eg', toAdd_ofAdd, Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def, map_mul]; ring
  obtain ⟨s', vd⟩ : ∃ s' : ℤˣ, basisDeterminant (Fin.revPerm.trans o) v * (-1) ^ (r + 1) = (s' : ℤ) * basisDeterminant o v :=
    ⟨Equiv.Perm.sign (Fin.revPerm (n := r + 1)) * (-1) ^ (r + 1), by
      rw [show basisDeterminant (Fin.revPerm.trans o) v = _ from det_permute' Fin.revPerm (.of fun σ j => v σ (o j)), basisDeterminant, mul_right_comm]; simp⟩
  refine ⟨s' * s, fun N y y0 y1 yu φ hφ van inv e st pl => ?_⟩
  have hγ := all (Val.sym X N y φ) fun i => ⟨(hd i).1, yu i, inv i⟩
  have st : IsKoszulStaircase dC (fun i b => act (γ (Val.gen i)) b - b) (Val.globalRationalCochains X N y) (Val.localRationalCochains X N y) (.finRange r) e := by
    simp only [gen]; exact fun J h => ⟨Val.rat_le (st J h).1, Val.rat_le (st J h).2⟩
  obtain ⟨G, an, eG⟩ := Val.exists_analyticAt_eq_atNil (Nat.sub_self _ ▸ (st _ (.refl _)).1 :)
  refine ⟨G, an, eG, fun w w3 _ det => ?_⟩
  have det' (g) : (X.gl (γ g)).val.det ^ (w - 1 + 1) = 1 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact all ((powMonoidHom w).comp (detMonoidHom.comp ((Units.coeHom _).comp X.gl))).ker det g
  obtain ⟨ε, hε⟩ := Val.exists_jet (Val.dirs v (w - 1))
  have uniq (f sf pf) := Val.stair_unique (e := f) o y0 y1 hγ sf pf st pl ε fun g G h => by
    rw [CechFormalProperties.pull_coe, hε _ (analyticAt_const.fun_mul (CechFormalProperties.analytic_pull (by rwa [mulVec_zero]))), hε G h]
    exact (congrFun (Val.der_pull (diag g) (det' g)) 0).trans (by rw [mulVec_zero])
  rw [← eG, hε G an, ← Val.jet_eq] at uniq
  rcases eq_or_ne φ 0 with rfl | ne
  · let D : Cx X n N →+ Cx X n N := .mk' dC fun _ _ => cechDifferential_add
    let A (g) : Cx X n N →+ Cx X n N := .mk' (act (γ g)) fun _ _ => act_add (hγ g).1
    have z := Val.stair_sub (d := D) (T := fun i => A (Val.gen i) - AddMonoidHom.id (Cx X n N)) st st
    rw [← uniq _ z
      (by rw [sub_self, show dC _ = _ from D.map_zero]; exact hasPoles_zero), sub_self, ← Germ.coe_zero, atNil_coe]
    simp [series]
  obtain ⟨I, _, j, π, hj, πj, jπ, sm⟩ : ∃ (I : Type) (_ : MulAction (Val.Tor r) I) (j : I → ChartCandidate (n × X.Φ)) (π : _ → I), (∀ i, j i ∈ Val.off X N φ) ∧
      (∀ i, π (j i) = i) ∧ (∀ U ∈ Val.off X N φ, j (π U) = U) ∧ ∀ g i, j (g • i) = ChartCandidate.pull (X.gl (γ g)) (j i) := by
    obtain ⟨_, i, w, h, -⟩ := Val.exists_setting y1 hφ van hγ bd
    have : Nonempty (Val.off X N φ) := ⟨_, h i⟩
    exact ⟨Val.off X N φ, {
      smul g U := ⟨_, Val.off_pull (hγ g) U.2⟩
      one_smul U := Subtype.ext (show ChartCandidate.pull _ _ = _ by rw [map_one, map_one, CechFormalProperties.index_pull_one]; rfl)
      mul_smul a b U := Subtype.ext (show ChartCandidate.pull _ _ = _ by rw [mul_comm, map_mul, map_mul, CechFormalProperties.chartCandidate_pull_mul]; rfl) },
      Subtype.val, _, fun i => i.2, Function.leftInverse_invFun Subtype.val_injective, fun U h => Function.invFun_eq ⟨⟨U, h⟩, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨c, eq, cyc, len, mem, pole⟩ := Val.exists_inv o y0 y1 hφ r.succ_ne_zero γ hγ
    (fun g i h => free g _ (hj i).1.pos (congrArg Prod.fst ((sm g i).symm.trans (congrArg j h)))) j π hj πj jπ sm
  obtain ⟨x, hx, val⟩ := Val.kuhn_value y1 hφ van hγ bd ne o j π hj πj jπ sm eq cyc mem pole diag pos
  obtain ⟨f, sf, pf, ef⟩ := Val.stair_steps hφ hγ o j π hj πj jπ sm eq cyc len mem pole hx
  have val := val _ det' ε fun G h => by rw [hε G h, Val.jet_eq]
  rw [← ef, uniq f sf pf] at val
  obtain ⟨D, D0, hD⟩ := Val.ball_bd hφ
  have := (congrArg _ val).trans (hs w w3 det φ D D0 hD inv)
  rw [Units.val_mul, Int.cast_mul, mul_assoc, ← this, ← mul_assoc (basisDeterminant _ _), vd]
  rcases Int.units_eq_one_or s' with rfl | rfl <;> simp

end ArtinSoluble.C.Zeta.EisensteinKronecker
