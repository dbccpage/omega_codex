import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
section
open scoped Classical Matrix
open Module Finset CharactersWithLocalConditions GaloisComparison
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
variable {x : Pt} {n : ℕ}
theorem nrm_Phi (z : ℂ) : nrm x.k x.P z (Phi x.k x.P) = (x.q : ℂ) ^ (-z) := by
  simp [nrm, (weil.phi x).2.1]
theorem multiset_map_finset_sum₂₅ {α β γ : Type} (s : Finset γ) (F : γ → Multiset α) (f : α → β) :
    (∑ j ∈ s, F j).map f = ∑ j ∈ s, (F j).map f := map_sum (Multiset.mapAddMonoidHom f) F s
theorem prim_sum (V : WeilDeligneRep₂ x.k x.P ℂ n) (w : x.W) :
    ((∑ j ∈ range n, dec x.k x.P (V.prim j)).map fun a => a.1.1 w * nrm x.k x.P a.2 w).sum =
      tO (L (V.ρ w)) (LinearMap.ker (L V.N)) := by
  have : LinearMap.ker (L V.N) = KerInfRangePow₂ (L V.N) 0 := by simp [KerInfRangePow₂, End.one_eq_id]
  rw [this, traceOn_kerInfRangePow (N_pow V), ← range_eq_Ico, multiset_map_finset_sum₂₅, Multiset.sum_sum]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨m, h⟩ := isSmoothCharacterBounded_prim V j
  rw [← prim_eq]
  conv_rhs => rw [← h.dec weil, multiset_map_sum_apply₃]
  rfl
theorem par_L (V : WeilDeligneRep₂ x.k x.P ℂ n) (s : ℂ) : SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := locOf x) V.par s = V.InverseLFactor₂ s := by
  have := det_inv V (U := LinearMap.ker (L V.N)) (fun w => by simpa using st_ker (rel V w) (nu_ne ℂ x _) 1)
    _ (prim_sum V) ((x.q : ℂ) ^ (-s)) 1
  rw [one_smul] at this
  refine Eq.trans ?_ this.symm
  change (Multiset.map (fun a : IrrF x × ℝ => (locOf x).Linv a.1 (s + a.2)) V.par).prod = _
  simp only [WeilDeligneRep₂.par, multiset_map_finset_sum₂₅, Multiset.prod_sum, Multiset.map_map]
  refine prod_congr rfl fun j _ => congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
  change (if IsUnramifiedIrreducible a.1 then 1 - a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 - j / 2 : ℝ) + j / 2)) else 1) = _
  rw [nrm_Phi, mul_left_comm, ← Complex.cpow_add _ _ (q_ne weil x)]
  congr 4; push_cast; ring
theorem isFrobeniusSemisimplification_and_isSp_of_pow_ne_zero {E : Type} [Field E] [IsAlgClosed E] [CharZero E] {m : ℕ} (hm : 0 < m) (V : WeilDeligneRep₂ x.k x.P E m)
    (triv : ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → V.ρ σ = 1) (hN : V.N ^ (m - 1) ≠ 0) : V.IsFrobeniusSemisimplification V ∧ V.IsSpecialUnramifiedTwist := by
  let F : x.W := ⟨_, (weil.phi x).1⟩
  have d1 : deg x.k x.P F = -1 := (weil.phi x).2.1
  have hF : IsFrob x.k x.P (F : G)⁻¹ := (weil.ker x _ F⁻¹.2).2.1 (by
    rw [Subgroup.coe_inv, weil_deg_inv₂ weil x F.2, d1]; rfl)
  have q0 : (qq x.k x.P : E) ≠ 0 := by simpa using nu_ne E x 1
  obtain ⟨a, X, a0, x1, x2⟩ := regular_form hm ((Group.isUnit F).map V.ρ) (zpow_ne_zero (deg x.k x.P F) q0)
    (fun n hn => by
      rw [d1, zpow_neg_one, inv_pow, inv_eq_one] at hn
      have : qq x.k x.P ^ n = 1 := by exact_mod_cast hn
      have h := (weil.phi x).2.2.1
      exact (Nat.pow_eq_one.1 this).resolve_left h.ne') (V.rel F) V.nil hN
  refine ⟨⟨rfl, F, 1, hF, by simp, by simp, isSemisimple_of_conj_eq_diagonal x2, by simp⟩, Units.mk0 a a0, X, x1, fun w => ?_⟩
  let ρ' : x.W →* Mat m E :=
    { toFun := fun w => Matrix.diagonal fun j : Fin m =>
        ((Units.mk0 a a0 ^ (-deg x.k x.P w) : Eˣ) : E) * (qq x.k x.P : E) ^ (-(deg x.k x.P w * j.val))
      map_one' := by simp [deg_one weil]
      map_mul' := fun u v => by
        rw [Matrix.diagonal_mul_diagonal, Subgroup.coe_mul, weil.mul x _ u.2 _ v.2]
        simp only [neg_add, add_mul, zpow_add₀ q0, zpow_add, Units.val_mul, mul_mul_mul_comm] }
  let ρ'' : x.W →* Mat m E :=
    { toFun := fun w => X.val * V.ρ w * X⁻¹.val
      map_one' := by simp
      map_mul' := fun u v => by simp [mul_assoc] }
  have e1 : ρ''.toHomUnits F = ρ'.toHomUnits F := Units.ext (x2.trans (by simp [ρ', d1]))
  have e2 : ρ'' (F ^ (-deg x.k x.P w)) = ρ' (F ^ (-deg x.k x.P w)) := by
    have := congrArg (fun u : (Mat m E)ˣ => (u ^ (-deg x.k x.P w)).val) e1
    simp only [← map_zpow] at this
    exact this
  have h0 : deg x.k x.P ((F ^ (-deg x.k x.P w))⁻¹ * w : x.W) = 0 := by
    rw [Subgroup.coe_mul, weil.mul x _ (_ : x.W).2 _ w.2, Subgroup.coe_inv, weil_deg_inv₂ weil x (_ : x.W).2,
      Subgroup.coe_zpow, weil_deg_zpow₃ weil x F.2, d1]; ring
  change ρ'' w = ρ' w
  generalize hσ : (F ^ (-deg x.k x.P w))⁻¹ * w = σ at h0
  generalize F ^ (-deg x.k x.P w) = u at e2 hσ
  rw [show w = u * σ by rw [← hσ]; group, map_mul ρ'', map_mul ρ', e2]
  congr 1
  simp [ρ', ρ'', h0, triv σ ((mem_localInertiaGroup_iff_deg_eq_zero weil σ.2).2 h0)]
theorem prim_one (V : WeilDeligneRep₂ x.k x.P ℂ (n + 1)) : V.prim n 1 = 0 ↔ V.N ^ n = 0 := by
  have h1 : KerInfRangePow₂ (L V.N) (n + 1) = ⊥ := by simp [KerInfRangePow₂, N_pow V]
  have h2 : KerInfRangePow₂ (L V.N) n = LinearMap.range (L V.N ^ n) := inf_eq_right.2 (by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← End.mul_apply, ← pow_succ', N_pow V]; rfl)
  rw [show (1 : G) = (1 : x.W) from rfl, prim_eq, pr, h1, h2, traceOn_bot, sub_zero, map_one,
    show L (1 : Mat (n + 1) ℂ) = 1 from Matrix.mulVecLin_one, EquivariantJordanDecomposition.traceOn_one, Nat.cast_eq_zero,
    Submodule.finrank_eq_zero, LinearMap.range_eq_bot, ← L_pow]
  exact ⟨fun h => L_inj (h.trans Matrix.mulVecLin_zero.symm), fun h => h ▸ Matrix.mulVecLin_zero⟩
theorem seg_I (j s) {g} (hg : g ∈ LocalInertiaGroup x.k x.P) : seg x j s g = j + 1 := by
  simp [seg, Finset.sum_apply, nrm_I weil x _ hg]
theorem isSp_iff_par_eq_singleton (V : WeilDeligneRep₂ x.k x.P ℂ (n + 1)) : (∃ V', V.IsFrobeniusSemisimplification V' ∧ V'.IsSpecialUnramifiedTwist) ↔
    ∃ a z, IsUnramifiedIrreducible a ∧ V.par = {((a, n), z)} := by
  constructor
  · rintro ⟨V', h1, α, X, h2, h3⟩
    rw [← par_ext (isFrobeniusSemisimplification_spec h1).2]
    have hN : V'.N ^ n ≠ 0 := fun h => by
      have : (X.val * V'.N * X⁻¹.val) ^ n = 0 := by rw [Units.conj_pow, h]; simp
      have := congrFun (congrFun (h2 ▸ this) 0) (Fin.last n)
      rw [jordanBlock_pow_apply] at this; simp at this
    obtain ⟨m, hm⟩ := isSmoothCharacterBounded_prim V' n
    obtain ⟨c, hc⟩ : ∃ c, c ∈ dec x.k x.P (V'.prim n) := Multiset.exists_mem_of_ne_zero fun h =>
      hN ((prim_one V').1 (by rw [← hm.dec weil, h]; rfl))
    obtain ⟨φ, hφ⟩ := Multiset.exists_cons_of_mem (s := V'.par) (a := ((c.1, n), c.2 - (n : ℝ) / 2))
      (Multiset.mem_sum.2 ⟨n, by simp, Multiset.mem_map_of_mem _ hc⟩)
    have pos : ∀ a : IrrF x, a.2 + 1 ≤ (locOf x).dim a := fun a => by
      obtain ⟨k, hk, h⟩ := a.1.isB (b := False)
      change _ ≤ ⌊(a.1.1 1).re⌋₊ * (a.2 + 1)
      rw [h.one]; simpa using Nat.succ_le_of_lt hk
    have hd := par_dim V'
    rw [hφ] at hd
    replace hd : (Multiset.map (fun a : IrrF x × ℝ => (locOf x).dim a.1) (_ ::ₘ φ)).sum = _ := hd
    rw [Multiset.map_cons, Multiset.sum_cons] at hd
    have := pos (c.1, n)
    have h0 : φ = 0 := by
      by_contra h
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h
      have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _
        (Multiset.mem_map_of_mem (fun a : IrrF x × ℝ => (locOf x).dim a.1) hb)
      have := pos b.1
      simp only at *; omega
    refine ⟨c.1, _, fun g hg => ?_, by rw [hφ, h0]; rfl⟩
    lift g to x.W using (weil.le x).1 hg
    have e := congrFun (character_par V') g
    have e2 := congrArg Matrix.trace (h3 g)
    rw [Matrix.trace_units_conj] at e2
    rw [hφ, h0, ch, subgroupExtendByZero_coe, e2] at e
    replace e : ({c.1.1 * seg x n (c.2 - n / 2 : ℝ)} : Multiset (G → ℂ)).sum g = _ := e
    simp only [Multiset.sum_singleton, Pi.mul_apply, seg_I _ _ hg, (mem_localInertiaGroup_iff_deg_eq_zero weil g.2).1 hg] at e
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) (by simpa using e)
  · rintro ⟨a, z, ha, h⟩
    refine ⟨V, isFrobeniusSemisimplification_and_isSp_of_pow_ne_zero n.succ_pos V (fun σ hσ => ?_) fun h0 => ?_⟩
    · have := det_inv V (U := ⊤) (fun _ _ _ => trivial)
        ((range (n + 1)).val.map fun i : ℕ => (a, z + n / 2 - i)) (fun w => by
          have e := congrFun (character_par V) w
          rw [traceOn_top, L_trace, ← show ch V.ρ w = _ from subgroupExtendByZero_coe _ w, ← e, h]
          rw [Multiset.map_map]
          change ∑ i ∈ range (n + 1), _ = ({a.1 * seg x n z} : Multiset (G → ℂ)).sum w
          simp [seg, Finset.sum_apply, mul_sum]) 0 2
      rw [detOn, dif_pos (fun v hv => by simpa [Matrix.smul_mulVec] using Submodule.smul_mem _ (2 : ℂ) hv),
        show LinearMap.restrict _ _ = (2 : ℂ) • LinearMap.id by
          ext1 v; ext1; simp [LinearMap.restrict_apply, Matrix.smul_mulVec], LinearMap.det_smul] at this
      simp only [LinearMap.det_id, mul_one, Multiset.map_map, Function.comp_def, if_pos ha, zero_mul, sub_zero,
        Multiset.map_const', Multiset.prod_replicate, card_val, card_range, inf_top_eq] at this
      have h2 : finrank ℂ ↥(V.inv ⊓ ⊤) = n + 1 := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
      rw [inf_top_eq] at h2
      have h3 : V.inv = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using h2)
      exact L_inj (LinearMap.ext fun v => by simpa using inv_mem.1 (h3 ▸ Submodule.mem_top) σ hσ)
    · have h1 := (prim_one V).2 h0
      obtain ⟨m, hm⟩ := isSmoothCharacterBounded_prim V n
      have : ((a, n), z) ∈ V.par := by rw [h]; exact Multiset.mem_singleton_self _
      obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 this
      obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 hj
      obtain rfl : j = n := congrArg (·.1.2) e
      obtain rfl : m = 0 := by exact_mod_cast hm.one.symm.trans h1
      obtain ⟨ρ, _, -, e⟩ := hm
      have : dec x.k x.P (V.prim j) = 0 := (dec' weil).inj x (by
        beta_reduce
        rw [(dec' weil).ex x _ _ ⟨ρ, ‹_›, e⟩, e]
        funext g; simp [ch, subgroupExtendByZero₃])
      simp [this] at hc
end WeilDeligneTheory.P
end
end
section
open scoped Classical Matrix Kronecker
open Module Finset CharactersWithLocalConditions GaloisComparison
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
theorem primitiveTrace_prodMap {E V V' : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [AddCommGroup V'] [Module E V'] [FiniteDimensional E V'] {A N : End E V} {A' N' : End E V'} {ν : E}
    (hν : ν ≠ 0) (h : A * N = ν • (N * A)) (h' : A' * N' = ν • (N' * A')) (j) :
    pr (A.prodMap A') (N.prodMap N') j = pr A N j + pr A' N' j := by
  have hp : ∀ j, (N.prodMap N' : End E (V × V')) ^ j = (N ^ j).prodMap (N' ^ j) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, ih, pow_succ, pow_succ]; rfl
  have : ∀ j, tO (A.prodMap A') (KerInfRangePow₂ (N.prodMap N') j) = tO A (KerInfRangePow₂ N j) + tO A' (KerInfRangePow₂ N' j) := fun j => by
    rw [KerInfRangePow₂, hp, LinearMap.ker_prodMap, LinearMap.range_prodMap, Submodule.prod_inf_prod, ← KerInfRangePow₂, ← KerInfRangePow₂,
      LinearMap.prod_eq_sup_map, traceOn_sup_of_disjoint, traceOn_map_of_injOn (A := A) _ (stable_kerInfRangePow h hν j) (by simp) (by simp),
      traceOn_map_of_injOn (A := A') _ (stable_kerInfRangePow h' hν j) (by simp) (by simp)]
    · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, stable_kerInfRangePow h hν j v hv, by simp⟩
    · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, stable_kerInfRangePow h' hν j v hv, by simp⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨v, -, rfl⟩ ⟨v', -, e⟩
      simpa using (congrArg Prod.fst e).symm
  rw [pr, pr, pr, this, this]; ring
variable {x : Pt} {n n' : ℕ}
theorem exists_add (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ x.k x.P ℂ n') :
    ∃ U : WeilDeligneRep₂ x.k x.P ℂ (n + n'), U.par = V.par + V'.par := by
  let e : ((Fin n → ℂ) × (Fin n' → ℂ)) ≃ₗ[ℂ] (Fin (n + n') → ℂ) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let ψ : (Mat n ℂ × Mat n' ℂ) →ₐ[ℂ] Mat (n + n') ℂ :=
    (Matrix.toLinAlgEquiv'.symm.toAlgHom.comp (e.conjAlgEquiv ℂ).toAlgHom).comp
      ((LinearMap.prodMapAlgHom ℂ _ _ ).comp
        (Matrix.toLinAlgEquiv'.toAlgHom.prodMap Matrix.toLinAlgEquiv'.toAlgHom))
  have hψ : ∀ A B v, e (((L A).prodMap (L B)) v) = L (ψ (A, B)) (e v) := fun A B v => by
    have : L (ψ (A, B)) = e.conjAlgEquiv ℂ ((L A).prodMap (L B)) := Matrix.toLinAlgEquiv'.apply_symm_apply _
    rw [this]; simp
  obtain ⟨N₁, a1, a2⟩ := V.smooth
  obtain ⟨N₂, b1, b2⟩ := V'.smooth
  obtain ⟨N, c1, -, c2, c3⟩ := exists_normal_gal_le_gal a1 b1
  obtain ⟨k, hk⟩ := V.nil
  obtain ⟨k', hk'⟩ := V'.nil
  refine ⟨⟨ψ.toMonoidHom.comp (V.ρ.prod V'.ρ), ψ (V.N, V'.N), ⟨N, c1, fun g a b => ?_⟩,
    IsNilpotent.map ⟨k + k', ?_⟩ ψ, fun w => ?_⟩, Z_inj weil x ?_⟩
  · change ψ (V.ρ g, V'.ρ g) = 1
    rw [a2 g a (c2 b), b2 g a (c3 b)]; exact map_one ψ
  · rw [Prod.pow_mk, pow_add, hk, add_comm, pow_add, hk']; simp
  · change ψ (V.ρ w, V'.ρ w) * _ = _ • (_ * ψ (V.ρ w, V'.ρ w))
    rw [← map_mul, ← map_mul, ← map_smul, Prod.mk_mul_mk, V.rel, V'.rel]; rfl
  · funext t g
    rw [map_add, Pi.add_apply, Pi.add_apply, Z_par _ le_rfl, Z_par V (M := n + n') (by omega),
      Z_par V' (M := n + n') (by omega), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_mul, ← add_mul]
    congr 2
    by_cases hg : g ∈ x.W
    · lift g to x.W using hg
      rw [prim_eq, prim_eq, prim_eq, ← primitiveTrace_prodMap (nu_ne ℂ x _) (rel V g) (rel V' g)]
      refine (primitiveTrace_eq_of_equiv e (ν := _) ?_ (nu_ne ℂ x (deg x.k x.P g)) (hψ _ _) (hψ _ _) j).symm
      change (L (V.ρ g) * L V.N).prodMap (L (V'.ρ g) * L V'.N) = _
      rw [rel, rel]; rfl
    · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]
theorem exists_par_eq_tensor (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ x.k x.P ℂ n') :
    ∃ U : WeilDeligneRep₂ x.k x.P ℂ (n * n'), U.par = SymmetricPowerDeduction.Loc.tenP (l := locOf x) V.par V'.par := by
  let r := Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv (m := n) (n := n'))
  obtain ⟨N₁, a1, a2⟩ := V.smooth
  obtain ⟨N₂, b1, b2⟩ := V'.smooth
  obtain ⟨N, c1, -, c2, c3⟩ := exists_normal_gal_le_gal a1 b1
  have pw : ∀ (A : Mat n ℂ) (B : Mat n' ℂ) k, (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := fun A B k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]
  refine ⟨⟨r.toAlgHom.toMonoidHom.comp (kron V.ρ V'.ρ), r (V.N ⊗ₖ 1 + 1 ⊗ₖ V'.N), ⟨N, c1, fun g a b => ?_⟩,
    IsNilpotent.map (Commute.isNilpotent_add ?_ (V.nil.imp fun k hk => by rw [pw, hk]; simp)
      (V'.nil.imp fun k hk => by rw [pw, hk]; simp)) r, fun w => ?_⟩, parTen x n n' V V' _ (fun _ => rfl) rfl⟩
  · change r (V.ρ g ⊗ₖ V'.ρ g) = 1
    rw [a2 g a (c2 b), b2 g a (c3 b)]; simp
  · simp [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul]
  · change r (V.ρ w ⊗ₖ V'.ρ w) * _ = _ • (_ * r (V.ρ w ⊗ₖ V'.ρ w))
    rw [← map_mul, ← map_mul, ← map_smul]
    simp [mul_add, add_mul, ← Matrix.mul_kronecker_mul, V.rel, V'.rel, Matrix.smul_kronecker, Matrix.kronecker_smul]
def ofRep (ρ : x.W →* Mat n ℂ) (h : Smooth ρ) : WeilDeligneRep₂ x.k x.P ℂ n := ⟨ρ, 0, h, IsNilpotent.zero, by simp⟩
theorem par_N0 (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : V.N = 0) : V.par = parameterOfCharacter x (ch V.ρ) := Z_inj weil x (by
  funext t g
  rw [Z_par V (M := n + 1) (by omega), invariant_parameterOfCharacter weil x (b := False) ⟨V.ρ, V.smooth, False.elim, rfl⟩,
    sum_range_succ', sum_eq_zero]
  · by_cases hg : g ∈ x.W
    · lift g to x.W using hg
      simp [prim_eq, pr, h, KerInfRangePow₂, traceOn_bot, End.one_eq_id, traceOn_top, L_trace, ch]
    · simp [WeilDeligneRep₂.prim, ch, subgroupExtendByZero_of_not_mem _ hg]
  · intro j _
    by_cases hg : g ∈ x.W
    · lift g to x.W using hg
      simp [prim_eq, pr, h, KerInfRangePow₂, traceOn_bot]
    · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg])
theorem exists_par_eq_special (x : Pt) (j : ℕ) : ∃ U : WeilDeligneRep₂ x.k x.P ℂ (j + 1), U.par = {((trivialIrreducibleWeilCharacter x.k x.P, j), 0)} := by
  have k : ∀ (w : G) (z : ℂ), nrm x.k x.P z w = (qq x.k x.P : ℂ) ^ deg x.k x.P w * nrm x.k x.P (z - 1) w :=
    fun w z => by
      have := congrFun (nrm_add weil x 1 (z - 1)) w
      rw [add_sub_cancel] at this
      rw [this]; simp [nrm]
  let U : WeilDeligneRep₂ x.k x.P ℂ (j + 1) :=
    { ρ := { toFun := fun w => Matrix.diagonal fun i => weilNormHom weil x (j / 2 - i.val) w
             map_one' := by simp
             map_mul' := fun a b => by simp [Matrix.diagonal_mul_diagonal] }
      N := JordanBlock₄ (j + 1) ℂ
      smooth := ⟨⊥, inferInstance, fun g a _ => by simp [weilNormHom, nrm_I weil x _ a]⟩
      nil := ⟨_, jordanBlock_pow_eq_zero⟩
      rel := fun w => by
        ext a b
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
          Matrix.of_apply, weilNormHom, smul_eq_mul]
        split_ifs with h
        · rw [h, k w (j / 2 - a.val)]; simp [sub_sub]
        · simp }
  obtain ⟨a, z, -, h⟩ := (isSp_iff_par_eq_singleton U).1 ⟨U, isFrobeniusSemisimplification_and_isSp_of_pow_ne_zero j.succ_pos U (fun σ hσ => by
    simp [U, weilNormHom, nrm_I weil x _ hσ]) fun h => by
      have := congrFun (congrFun h 0) (Fin.last j)
      rw [jordanBlock_pow_apply] at this; simp at this⟩
  have e := character_par U
  rw [h] at e
  have : ((range (j + 1)).val.map fun i : ℕ => (a, z + j / 2 - i)) =
      (range (j + 1)).val.map fun i : ℕ => (trivialIrreducibleWeilCharacter x.k x.P, (j : ℝ) / 2 - i) := (dec' weil).inj x (by
    funext g
    have e : ({a.1 * seg x j z} : Multiset (G → ℂ)).sum g = _ := congrFun e g
    simp only [Multiset.map_map, multiset_map_sum_apply₃]
    change ∑ i ∈ range (j + 1), _ = ∑ i ∈ range (j + 1), _
    by_cases hg : g ∈ x.W
    · lift g to x.W using hg
      simp only [ch, subgroupExtendByZero_coe, U, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_diagonal, weilNormHom,
        Fin.sum_univ_eq_sum_range (fun i => nrm x.k x.P (j / 2 - i) g)] at e
      simpa [seg, Finset.sum_apply, mul_sum, trivialIrreducibleWeilCharacter_apply g.2] using e
    · simp [BoundedIrreducibleWeilCharacter.not_mem _ hg])
  have h1 : (a, z + j / 2 - (0 : ℕ)) ∈ (range (j + 1)).val.map fun i : ℕ => (trivialIrreducibleWeilCharacter x.k x.P, (j : ℝ) / 2 - i) :=
    this ▸ Multiset.mem_map_of_mem _ (mem_range.2 j.succ_pos)
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h1
  have h2 := congrArg (fun M => (M.map Prod.snd).sum) this
  simp only [Multiset.map_map] at h2
  change ∑ i ∈ range (j + 1), _ = ∑ i ∈ range (j + 1), _ at h2
  simp only [Function.comp_apply, add_sub_assoc, sum_add_distrib, add_eq_right, sum_const, card_range,
    smul_eq_zero, Nat.add_one_ne_zero, false_or] at h2
  exact ⟨U, by rw [h, h2, show a = trivialIrreducibleWeilCharacter x.k x.P from (Prod.ext_iff.1 hi).1.symm]⟩
theorem par_surj (x : Pt) (φ : Par x) : ∃ V : WeilDeligneRep₂ x.k x.P ℂ (SymmetricPowerDeduction.Loc.parameterDim φ), V.IsFrobeniusSemisimple ∧ V.par = φ := by
  have : ∃ (n : ℕ) (V : WeilDeligneRep₂ x.k x.P ℂ n), V.par = φ := by
    induction φ using Multiset.induction_on with
    | empty => exact ⟨0, Classical.arbitrary _, by simp [WeilDeligneRep₂.par]; rfl⟩
    | cons a φ ih =>
      obtain ⟨n, V, hV⟩ := ih
      obtain ⟨m, ρ, h1, -, -, h2⟩ := a.1.1.2
      obtain ⟨S, hS⟩ := exists_par_eq_special x a.1.2
      obtain ⟨T, hT⟩ := exists_par_eq_tensor (ofRep _ (h1.tw weil a.2)) S
      obtain ⟨U, hU⟩ := exists_add T V
      refine ⟨_, U, hU.trans ?_⟩
      rw [hV, ← Multiset.singleton_add]
      congr 1
      refine hT.trans (Z_inj weil x ?_)
      funext t g
      refine (z_tenP weil x _ _ t g).trans ?_
      rw [par_N0 _ rfl, hS]
      refine (congrArg (· * _) (invariant_parameterOfCharacter weil x (b := False) ⟨_, h1.tw weil a.2, False.elim, rfl⟩ t g)).trans ?_
      refine Eq.trans ?_ ((Z_apply x {a} t g).trans (Multiset.sum_singleton _)).symm
      by_cases hg : g ∈ x.W
      · simp [Z_apply, TwistedIrreducibleInvariant, ofRep, character_twist_weilNormHom, ← h2, trivialIrreducibleWeilCharacter_apply hg]
      · simp [Z_apply, TwistedIrreducibleInvariant, ofRep, character_twist_weilNormHom, ← h2, BoundedIrreducibleWeilCharacter.not_mem _ hg]
  obtain ⟨n, V, rfl⟩ := this
  obtain ⟨V', h⟩ := exists_isFrobeniusSemisimplification V
  have e := par_ext (isFrobeniusSemisimplification_spec h).2
  have : ∀ m, m = n → ∃ U : WeilDeligneRep₂ x.k x.P ℂ m, U.IsFrobeniusSemisimple ∧ U.par = V.par := by
    rintro _ rfl; exact ⟨V', (isFrobeniusSemisimplification_spec h).1, e⟩
  exact this _ (par_dim V)
end WeilDeligneTheory.P
end
end
section
open scoped Classical Matrix
open Module Finset CharactersWithLocalConditions GaloisComparison
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
section
variable {E H : Type} [Field E] [CharZero E] [Group H] {n n' : ℕ}
def StA (ρ : H →* Mat n E) (U : Submodule E (Fin n → E)) : Prop := ∀ g, IsStableUnderEnd (L (ρ g)) U
def Cmp (ρ : H →* Mat n E) : Prop := ∀ U, StA ρ U → ∃ U', StA ρ U' ∧ IsCompl U U'
def Min (ρ : H →* Mat n E) (S : Submodule E (Fin n → E)) : Prop :=
  StA ρ S ∧ S ≠ ⊥ ∧ ∀ S' ≤ S, StA ρ S' → S' = ⊥ ∨ S' = S
theorem Min.irr {ρ : H →* Mat n E} {S} (h : Min ρ S) : ∃ (a : ℕ) (σ : H →* Mat a E)
    (R : Matrix (Fin a) (Fin n) E) (I : Matrix (Fin n) (Fin a) E), Irred σ ∧ R * I = 1 ∧
    LinearMap.range I.mulVecLin = S ∧ (∀ g, ρ g * I = I * σ g) ∧ trc σ = fun g => tO (L (ρ g)) S := by
  obtain ⟨a, b, σ, -, R, I, h1, -, h2, rfl, h4, -⟩ := split ρ S h.1
  have hs : ∀ g, ρ g * I = I * σ g := fun g => by
    rw [h4, ← Stab.mul_eq h2 (h.1 g)]; simp only [Matrix.mul_assoc]
  have hi : Function.Injective I.mulVecLin := fun v w e => by
    have := congrArg R.mulVec e
    simpa [h2] using this
  refine ⟨a, σ, R, I, ⟨h1 ▸ Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 h.2.1), fun U hU => ?_⟩, h2, rfl,
    hs, funext fun g => by rw [trc, h4, ← trOn_eq h2 (h.1 g)]; rfl⟩
  refine (h.2.2 (U.map I.mulVecLin) LinearMap.map_le_range fun g => ?_).imp (fun e => ?_) fun e => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hU g v hv, by simp [hs]⟩
  · exact Submodule.map_injective_of_injective hi (by simpa using e)
  · exact Submodule.map_injective_of_injective hi (by simpa using e)
theorem exists_min {ρ : H →* Mat n E} : ∀ (d : ℕ) (U : Submodule E (Fin n → E)), finrank E U = d → StA ρ U →
    U ≠ ⊥ → ∃ S ≤ U, Min ρ S := fun d => by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U hd hU h0
    by_cases h : Min ρ U
    · exact ⟨U, le_rfl, h⟩
    · simp only [Min, hU, h0, ne_eq, not_false_eq_true, true_and, not_forall, not_or] at h
      obtain ⟨S, h1, h2, h3, h4⟩ := h
      obtain ⟨S', a, b⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (h1.lt_of_ne h4)) S rfl h2 h3
      exact ⟨S', a.trans h1, b⟩
theorem Cmp.split {ρ : H →* Mat n E} (hc : Cmp ρ) {S U} (hS : StA ρ S) (hU : StA ρ U) (hle : S ≤ U) (h0 : S ≠ ⊥) :
    ∃ D, IsCompl S D ∧ StA ρ (D ⊓ U) ∧ S ⊔ D ⊓ U = U ∧ finrank E ↥(D ⊓ U) < finrank E U ∧
      ∀ g, tO (L (ρ g)) U = tO (L (ρ g)) S + tO (L (ρ g)) (D ⊓ U) := by
  obtain ⟨D, h1, h2⟩ := hc S hS
  have e : S ⊔ D ⊓ U = U := by rw [← sup_inf_assoc_of_le _ hle, h2.sup_eq_top, top_inf_eq]
  have d : Disjoint S (D ⊓ U) := h2.disjoint.mono_right inf_le_left
  refine ⟨D, h2, fun g => (h1 g).inf (hU g), e, Submodule.finrank_lt_finrank_of_lt (inf_le_right.lt_of_ne
    fun h => h0 (d.eq_bot_of_le (h.symm ▸ hle))), fun g => ?_⟩
  rw [← traceOn_sup_of_disjoint (hS g) ((h1 g).inf (hU g)) d, e]
theorem exists_sum_minimal_traceOn_eq {ρ : H →* Mat n E} (hc : Cmp ρ) : ∀ (d : ℕ) (U : Submodule E (Fin n → E)), finrank E U = d →
    StA ρ U → ∃ M : Multiset (H → E), (∀ a ∈ M, ∃ S ≤ U, Min ρ S ∧ a = fun g => tO (L (ρ g)) S) ∧
      M.sum = fun g => tO (L (ρ g)) U := fun d => by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U hd hU
    by_cases h0 : U = ⊥
    · exact ⟨0, by simp, by funext g; simp [h0, traceOn_bot]⟩
    obtain ⟨S, h1, h2⟩ := exists_min _ U rfl hU h0
    obtain ⟨D, -, k1, -, k2, k3⟩ := hc.split h2.1 hU h1 h2.2.1
    obtain ⟨M, m1, m2⟩ := ih _ (hd ▸ k2) _ rfl k1
    refine ⟨(fun g => tO (L (ρ g)) S) ::ₘ M, fun a ha => ?_, by funext g; simp [m2, k3]⟩
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact ⟨S, h1, h2, rfl⟩
    · obtain ⟨S', a, b⟩ := m1 a ha
      exact ⟨S', a.trans inf_le_right, b⟩
theorem exists_intertwiner_of_traceOn_eq {ρ : H →* Mat n E} {ρ' : H →* Mat n' E} (hc : Cmp ρ) (hc' : Cmp ρ') : ∀ (d : ℕ)
    (U : Submodule E (Fin n → E)) (U' : Submodule E (Fin n' → E)), finrank E U = d → StA ρ U → StA ρ' U' →
    (∀ g, tO (L (ρ g)) U = tO (L (ρ' g)) U') → ∃ T : (Fin n → E) →ₗ[E] (Fin n' → E), U.map T = U' ∧
      ∀ g, ∀ v ∈ U, T (L (ρ g) v) = L (ρ' g) (T v) := fun d => by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U U' hd hU hU' e
    by_cases h0 : U = ⊥
    · have := e 1
      rw [h0, traceOn_bot, map_one, show L (1 : Mat n' E) = 1 from Matrix.mulVecLin_one, EquivariantJordanDecomposition.traceOn_one, eq_comm,
        Nat.cast_eq_zero, Submodule.finrank_eq_zero] at this
      exact ⟨0, by simp [this], by simp⟩
    obtain ⟨S, h1, h2⟩ := exists_min _ U rfl hU h0
    obtain ⟨D, k0, k1, k4, k2, k3⟩ := hc.split h2.1 hU h1 h2.2.1
    obtain ⟨M, m1, m2⟩ := exists_sum_minimal_traceOn_eq hc _ _ rfl k1
    obtain ⟨M', m1', m2'⟩ := exists_sum_minimal_traceOn_eq hc' _ _ rfl hU'
    have irr : ∀ {m} {τ : H →* Mat m E} {S}, Min τ S → (fun g => tO (L (τ g)) S) ∈ IrreducibleCharacters E H := fun h =>
      let ⟨a, σ, _, _, h1, _, _, _, h2⟩ := h.irr; ⟨a, σ, h1, h2.symm⟩
    have : (fun g => tO (L (ρ g)) S) ::ₘ M = M' := multiset_eq_of_sum_irreducible_eq (fun a ha => by
        rcases Multiset.mem_cons.1 ha with rfl | ha
        · exact irr h2
        · obtain ⟨S', -, b, rfl⟩ := m1 a ha; exact irr b)
      (fun a ha => by obtain ⟨S', -, b, rfl⟩ := m1' a ha; exact irr b) (by funext g; simp [m2, m2', ← k3, e])
    obtain ⟨S', h1', h2', e'⟩ := m1' _ (this ▸ Multiset.mem_cons_self _ _)
    obtain ⟨D', -, k1', k4', -, k3'⟩ := hc'.split h2'.1 hU' h1' h2'.2.1
    obtain ⟨T, t1, t2⟩ := ih _ (hd ▸ k2) _ _ rfl k1 k1' fun g => by
      have := e g
      rwa [k3, k3', congrFun e' g, add_right_inj] at this
    obtain ⟨a, σ, R, I, i1, i2, rfl, i4, i5⟩ := h2.irr
    obtain ⟨a', σ', R', I', i1', -, rfl, i4', i5'⟩ := h2'.irr
    obtain ⟨A, B, b1, b2, b3⟩ := bn' i1' i1 (by rw [i5, i5', e'])
    let p := Submodule.projection _ _ k0
    have p1 : ∀ u, p (I *ᵥ u) = I *ᵥ u := fun u => Submodule.projection_apply_left k0 ⟨_, u, rfl⟩
    have p2 : ∀ u ∈ D ⊓ U, p u = 0 := fun u hu => Submodule.projection_apply_right k0 ⟨_, hu.1⟩
    let X := (I' * A * R).mulVecLin ∘ₗ p + T ∘ₗ (1 - p)
    have x1 : ∀ u, X (I *ᵥ u) = I' *ᵥ (A *ᵥ u) := fun u => by simp [X, p1, Matrix.mul_assoc, i2]
    have x2 : ∀ u ∈ D ⊓ U, X u = T u := fun u hu => by simp [X, p2 u hu]
    refine ⟨X, ?_, fun g v hv => ?_⟩
    · rw [← k4, ← k4', Submodule.map_sup, ← t1]
      congr 1
      · ext v; constructor
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨_, (x1 u).symm⟩
        · rintro ⟨u, rfl⟩; exact ⟨_, ⟨B *ᵥ u, rfl⟩, (x1 _).trans (by simp [Matrix.mul_assoc, b1])⟩
      · ext v; constructor <;> rintro ⟨u, hu, rfl⟩
        exacts [⟨u, hu, (x2 u hu).symm⟩, ⟨u, hu, x2 u hu⟩]
    · rw [← k4] at hv
      obtain ⟨_, ⟨u, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add, map_add, map_add, map_add, x2 c hc, x2 _ (k1 g c hc), t2 g c hc]
      congr 1
      simp only [Matrix.mulVecLin_apply, x1]
      rw [Matrix.mulVec_mulVec, i4, ← Matrix.mulVec_mulVec, x1]
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, i4']
      rw [Matrix.mul_assoc, Matrix.mul_assoc, b3]
end
variable {x : Pt} {n : ℕ} {E : Type} [Field E] [CharZero E]
theorem complemented_of_frobeniusSemisimple {V : WeilDeligneRep₂ x.k x.P E n} (h : V.IsFrobeniusSemisimple) : Cmp V.ρ := fun U hU => by
  obtain ⟨N₀, a, h1⟩ := V.smooth
  obtain ⟨N, hN, hn, hle, -⟩ := exists_normal_gal_le_gal a a
  have := gal_fi hN
  let F : x.W := ⟨_, (weil.phi x).1⟩
  let m := (Gal N).index
  have hm : m ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hF : deg x.k x.P (F ^ m : x.W) = -m := by
    rw [Subgroup.coe_pow, ← zpow_natCast, weil_deg_zpow₃ weil x F.2, (weil.phi x).2.1]; ring
  obtain ⟨q, hq, hc⟩ := End.isSemisimple_iff.1 (h (F ^ m) fun h => by
    rw [mem_localInertiaGroup_iff_deg_eq_zero weil (Subtype.prop _), hF] at h; omega) U (hU _)
  let p := U.projection q hc
  have pZ : Commute (ToEndHom₂ V.ρ (F ^ m)) p := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := v)))
    have e1 : ∀ a ∈ U, p a = a := fun a ha => Submodule.projection_apply_left hc ⟨a, ha⟩
    have e2 : ∀ a ∈ q, p a = 0 := fun a ha => Submodule.projection_apply_right hc ⟨a, ha⟩
    simp only [End.mul_apply, map_add, e1 a ha, e2 b hb, toEndHom_apply₂, e1 _ (hU _ a ha), e2 _ (hq hb), map_zero]
  let K : Subgroup x.W := (Gal N).subgroupOf x.W ⊓ (AddSubgroup.zmultiples (m : ℤ)).toSubgroup.comap (dg weil x)
  have : (AddSubgroup.zmultiples (m : ℤ)).toSubgroup.FiniteIndex := ⟨by simpa using hm⟩
  have : ((AddSubgroup.zmultiples (m : ℤ)).toSubgroup.comap (dg weil x)).FiniteIndex :=
    ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨T, _, r, hr⟩ := exists_reps ⊤ K inferInstance
  have pK : ∀ u ∈ K, Commute (ToEndHom₂ V.ρ u) p := fun u hu => by
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j • (m : ℤ) = deg x.k x.P u := hu.2
    have e : V.ρ ((F ^ m) ^ j * u) = 1 := h1 _ (by
      rw [mem_localInertiaGroup_iff_deg_eq_zero weil (Subtype.prop _), Subgroup.coe_mul, weil.mul x _ (Subtype.prop _) _ u.2, Subgroup.coe_zpow,
        weil_deg_zpow₃ weil x (Subtype.prop _), hF, ← hj]; simp)
      (hle (mul_mem (zpow_mem (Subgroup.pow_index_mem _ _) _) hu.1))
    have e2 : ToEndHom₂ V.ρ u = ((ToEndHom₂ V.ρ).toHomUnits (F ^ m) ^ (-j)).val := by
      rw [← map_zpow, show u = (F ^ m) ^ (-j) * ((F ^ m) ^ j * u) by group, map_mul, toEndHom_apply₂ _ (_ * u), e,
        show L (1 : Mat n E) = 1 from Matrix.mulVecLin_one, mul_one]; rfl
    rw [e2]
    exact Commute.units_zpow_left pZ _
  let c : x.W → End E (Fin n → E) := fun s => ToEndHom₂ V.ρ s * p * ToEndHom₂ V.ρ s⁻¹
  have hT : (Fintype.card T : E) ≠ 0 := by
    obtain ⟨t, -⟩ := hr.ex 1 trivial
    have : Nonempty T := ⟨t⟩
    simp
  have inv : ∀ g, ToEndHom₂ V.ρ g * ∑ t, c (r t) = (∑ t, c (r t)) * ToEndHom₂ V.ρ g := fun g => by
    conv_rhs => rw [hr.sum_eq (hr.mul_left (s := g) trivial) c fun s _ u _ hu => by
      simp only [c, map_mul, mul_inv_rev]
      rw [mul_assoc (ToEndHom₂ V.ρ s), (pK u hu).eq]
      simp only [mul_assoc]
      rw [← mul_assoc (ToEndHom₂ V.ρ u), ← map_mul]; simp]
    simp only [c, mul_sum, sum_mul, map_mul, mul_inv_rev, mul_assoc]
    simp only [← map_mul, inv_mul_cancel, mul_one]
  have pr : LinearMap.IsProj U ((Fintype.card T : E)⁻¹ • ∑ t, c (r t)) := ⟨fun v => U.smul_mem _ (by
      rw [LinearMap.sum_apply]
      exact U.sum_mem fun t _ => hU _ _ (Submodule.projection_apply_mem hc _)), fun v hv => by
    have : ∀ t, c (r t) v = v := fun t => by
      have : p (ToEndHom₂ V.ρ (r t)⁻¹ v) = ToEndHom₂ V.ρ (r t)⁻¹ v := Submodule.projection_apply_left hc ⟨_, hU _ v hv⟩
      simp only [c, End.mul_apply, this]
      rw [← End.mul_apply, ← map_mul]; simp
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, this, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul E,
      smul_smul, inv_mul_cancel₀ hT, one_smul]⟩
  refine ⟨_, fun g v hv => ?_, pr.isCompl⟩
  rw [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_zero_iff_right (inv_ne_zero hT)] at hv ⊢
  rw [← toEndHom_apply₂, ← End.mul_apply, ← inv, End.mul_apply, hv, map_zero]
theorem iso_of_prim {V V' : WeilDeligneRep₂ x.k x.P E n} (h : V.IsFrobeniusSemisimple) (h' : V'.IsFrobeniusSemisimple) (e : ∀ j, V.prim j = V'.prim j) :
    V.Iso V' := by
  obtain ⟨P, J, hP⟩ := exists_equivariantJordanDecomposition (fun w => L (V.ρ w)) _ _ (fun w => nu_ne E x _) (rel V) (complemented_of_frobeniusSemisimple h)
  obtain ⟨P', J', hP'⟩ := exists_equivariantJordanDecomposition (fun w => L (V'.ρ w)) _ _ (fun w => nu_ne E x _) (rel V') (complemented_of_frobeniusSemisimple h')
  choose T t1 t2 using fun j => exists_intertwiner_of_traceOn_eq (complemented_of_frobeniusSemisimple h) (complemented_of_frobeniusSemisimple h') _ (P j) (P' j) rfl (hP · j) (hP' · j) fun g => by
    have := congrFun (e j) g
    rw [prim_eq, prim_eq, J.primitiveTrace_eq_pow_mul_trace (rel V g) (nu_ne E x _) (hP g j), J'.primitiveTrace_eq_pow_mul_trace (rel V' g) (nu_ne E x _) (hP' g j)]
      at this
    exact mul_left_cancel₀ (pow_ne_zero _ (nu_ne E x _)) this
  obtain ⟨X, hX⟩ := J.define (N_pow V) (fun j i => (L V'.N ^ i) ∘ₗ T j ∘ₗ (P j).subtype) fun j i hi => by
    ext1 p; exact J'.zero hi (t1 j ▸ ⟨p, p.2, rfl⟩)
  have hX' : ∀ j i, ∀ p ∈ P j, X ((L V.N ^ i) p) = (L V'.N ^ i) (T j p) := fun j i p hp => hX j i ⟨p, hp⟩
  have hs : Function.Surjective X := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← J'.surj (N_pow V')]
    rintro _ ⟨m, rfl⟩
    simp only [EquivariantJordanDecomposition.Φ, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun y _ => ?_
    obtain ⟨p, hp, e⟩ : (m y).1 ∈ (P y.1).map (T y.1) := (t1 _).symm ▸ (m y).2
    exact ⟨_, (hX' _ y.2 p hp).trans (by rw [e]; rfl)⟩
  obtain ⟨A, rfl⟩ := L_surj X
  obtain ⟨A, rfl⟩ : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.1 hs
  refine ⟨A, L_inj ?_, fun w => L_inj ?_⟩ <;> rw [L_mul, L_mul] <;>
    refine J.ext (N_pow V) fun j i _ _ p hp => ?_
  · rw [End.mul_apply, End.mul_apply, hX' j i p hp, ← End.mul_apply (L V.N), ← pow_succ', hX' j _ p hp, pow_succ']; rfl
  · rw [End.mul_apply, End.mul_apply, hX' j i p hp, rel_ap (rel V w), rel_ap (rel V' w), map_smul,
      hX' j i _ (hP w j p hp), t2 j w p hp]
theorem parFacts : T.ParFacts where
  dim _ _ := par_dim
  chP _ _ := character_par
  fss _ _ V := ⟨exists_isFrobeniusSemisimplification V, fun _ h => ⟨(isFrobeniusSemisimplification_spec h).1, par_ext (isFrobeniusSemisimplification_spec h).2⟩⟩
  inj _ _ _ _ := ⟨fun h => par_ext (prim_iso h), fun h h' e => iso_of_prim h h' (prim_of_par e)⟩
  surj := par_surj
  L _ _ := par_L
  sp _ _ := isSp_iff_par_eq_singleton
end WeilDeligneTheory.P
end
end
