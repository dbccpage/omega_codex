import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ}
def stN (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) : Subgroup Y.Q := (Subgroup.normalClosure (Set.range fun i => S.c i (ofAdd 1))).topologicalClosure
variable (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
theorem st_cl : IsClosed (stN S : Set Y.Q) := Subgroup.isClosed_topologicalClosure _
theorem stN_normal : (stN S).Normal := Subgroup.is_normal_topologicalClosure _
theorem cuspGenerator_mem_cuspClosure (i q) : cu S i q ∈ stN S := (stN_normal S).conj_mem _ (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_range_self i))) q
variable {S}
theorem st_le {K : Subgroup Y.Q} (c : IsClosed (K : Set Y.Q)) (h : ∀ i q, cu S i q ∈ K) : stN S ≤ K := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun d m => by
  obtain ⟨_, ⟨i, rfl⟩, m⟩ := Group.mem_conjugatesOfSet_iff.1 m
  obtain ⟨q, rfl⟩ := isConj_iff.1 m
  exact h i q) c
theorem conj_cusp_ofAdd_mem_of_isClosed {K : Subgroup Y.Q} (c : IsClosed (K : Set Y.Q)) {i q} (m : cu S i q ∈ K) (τ : ℤ_[p]) : q * S.c i (.ofAdd τ) * q⁻¹ ∈ K :=
  PadicInt.denseRange_natCast.induction_on τ (c.preimage (f := fun τ : ℤ_[p] => q * S.c i (.ofAdd τ) * q⁻¹) (by fun_prop)) fun k => by
    rw [← nsmul_one, ofAdd_nsmul, map_pow, ← conj_pow]
    exact pow_mem m k
variable (S) in
theorem exists_closedSurfaceGroup_quotient (g2 : 2 ≤ γ) : ∃ (Y' : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (π : Y.Q →* Y'.Q), Continuous π ∧ Function.Surjective π ∧ π.ker = stN S ∧ Y'.g = γ := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨F, _, _, _, j, js, jk⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq (stN S) (stN_normal S) (st_cl S)
  have jc : Continuous j := j.continuous_toFun
  have k1 : ∀ d ∈ stN S, j d = 1 := fun d m => jk.ge m
  have qm := jc.isClosedMap.isQuotientMap jc js
  refine ⟨{ Q := F, g := γ, a := j ∘ S.a, b := j ∘ S.b, odd := Y.odd, pro := fun U => ?_, sf := ⟨g2, ?_, ?_⟩ }, j.toMonoidHom, jc, js, jk, rfl⟩
  · obtain ⟨e, h⟩ := Y.pro (U.comap j.toMonoidHom jc)
    exact ⟨e, h ▸ (Subgroup.index_comap_of_surjective _ js).symm⟩
  · have h := congrArg j S.one
    have h2 : j (List.ofFn fun i => S.c i (ofAdd 1)).prod = 1 := k1 _ (Subgroup.list_prod_mem _ fun d m => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 m
      simpa [cu] using cuspGenerator_mem_cuspClosure S i 1)
    rw [CuspidalExtension.rel, map_mul, h2, mul_one, map_one] at h
    rw [← h]
    simp [ProPGrothendieck.rel, map_list_prod, List.map_ofFn, Function.comp_def]
  intro P _ _ hP α β hr
  obtain ⟨t0, ⟨l0, ha, hb, hc⟩, u0⟩ := S.univ P hP α β (fun _ => 1) (by
    rw [CuspidalExtension.rel, List.ofFn_const, List.prod_replicate, one_pow, mul_one]; exact hr)
  have kk : j.toMonoidHom.ker ≤ t0.ker := jk.le.trans (st_le (l0.isClosed_fiber 1) fun i q => by
    show t0 _ = 1
    rw [cu, map_mul, map_mul, hc, mul_one, ← map_mul, mul_inv_cancel, map_one])
  have ht := fun d => j.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv js) ⟨t0, kk⟩ d
  generalize j.toMonoidHom.liftOfRightInverse _ (Function.rightInverse_surjInv js) ⟨t0, kk⟩ = t at ht
  refine ⟨t, ⟨fun s => qm.isOpen_preimage.1 (by convert l0 s using 1; ext d; show t (j d) ∈ s ↔ t0 d ∈ s; rw [show t (j d) = t0 d from ht d]), funext fun i => (ht _).trans (ha i), funext fun i => (ht _).trans (hb i)⟩,
    fun t' ⟨l', a', b'⟩ => ?_⟩
  have := u0 (t'.comp j.toMonoidHom) ⟨l'.comp_continuous jc, fun i => congrFun a' i, fun i => congrFun b' i, fun i => by
    show t' (j _) = 1
    rw [k1 _ (by simpa [cu] using cuspGenerator_mem_cuspClosure S i 1), map_one]⟩
  exact MonoidHom.ext (js.forall.2 fun d => (DFunLike.congr_fun this d).trans (ht d).symm)
variable {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable (T S v D x) in
structure stD (Y' : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (π : Y.Q →* Y'.Q) (T' : BranchedGaloisCover (Qb p) Y'.Q) (ι : T'.KK →ₐ[Qb p] T.KK) (v' : AbsoluteValue T'.KK ℝ) (D' : Derivation (Qb p) T'.KK T'.KK) (x' : T'.KK) : Prop where
  c : Continuous π
  s : Function.Surjective π
  k : π.ker = stN S
  g : Y'.g = γ
  rg : ι.fieldRange = fx (Qb p) T.af π.ker
  eq : ∀ d a, ι (T'.af (π d) a) = T.af d (ι a)
  hv : ∀ a, v (ι a) = v' a
  hD : ∀ a, ι (D' a) = D (ι a)
  hx : ι x' = x
  auxiliaryFullCondition : T'.IsFreeOnPlacesWithGenus Y'.g
  oy : G.IsTowerFrame T' v' D' x' ⊤
theorem map_fixedField_eq_fixedField_comap₂ {Y' : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {π : Y.Q →* Y'.Q} {T' : BranchedGaloisCover (Qb p) Y'.Q} {ι : T'.KK →ₐ[Qb p] T.KK} (s : Function.Surjective π) (rg : ι.fieldRange = fx (Qb p) T.af π.ker) (eq : ∀ d a, ι (T'.af (π d) a) = T.af d (ι a))
    (O : Subgroup Y'.Q) : (fx (Qb p) T'.af O).map ι = fx (Qb p) T.af (O.comap π) := SetLike.ext fun y => ⟨by
  rintro ⟨a, m, rfl⟩
  exact (tower_mem_fixedField_iff T _ _).2 fun d o => (eq d a).symm.trans (congrArg ι ((tower_mem_fixedField_iff T' _ _).1 m _ o)), fun m => by
  obtain ⟨a, rfl⟩ := rg.ge ((tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 m d (MonoidHom.ker_le_comap _ _ o))
  exact ⟨a, (tower_mem_fixedField_iff T' _ _).2 (s.forall.2 fun d o => ι.injective ((eq d a).trans ((tower_mem_fixedField_iff T _ _).1 m d o))), rfl⟩⟩
theorem st_ex {V : Fin (r + 1) → ValuationSubring T.KK} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (xm : x ∈ fx (Qb p) T.af ⊤) (mk : HasFormWithZerosAtFirstCusp T S v D x V) :
    ∃ Y' π T' ι v' D' x', stD S T v D x Y' π T' ι v' D' x' := by
  obtain ⟨-, g2, gn, gd, orr, ⟨c1, c2⟩, -⟩ := mk
  obtain ⟨Y', π, cπ, sπ, kπ, gπ⟩ := exists_closedSurfaceGroup_quotient S g2
  have hs : Function.Surjective (π.comp (⊤ : Subgroup Y.Q).subtype) := sπ.comp fun d => ⟨⟨d, trivial⟩, rfl⟩
  have hc := cπ.comp (continuous_subtype_val (p := (· ∈ (⊤ : Subgroup Y.Q))))
  obtain ⟨T', ι, he, hr⟩ := allQuotientTowerExists_holds (Qb p) Y'.Q Y.Q T ⊤ (π.comp (Subgroup.subtype _)) isOpen_univ hc hs
  have rg : ι.fieldRange = fx (Qb p) T.af π.ker := SetLike.ext fun y => (hr y).trans ⟨fun h => (tower_mem_fixedField_iff T _ y).2 fun d m => h ⟨d, trivial⟩ m, fun h d => (tower_mem_fixedField_iff T _ y).1 h d.1⟩
  have eq : ∀ d a, ι (T'.af (π d) a) = T.af d (ι a) := fun d => he ⟨d, trivial⟩
  have ft : (fx (Qb p) T'.af ⊤).map ι = fx (Qb p) T.af ⊤ := by rw [map_fixedField_eq_fixedField_comap₂ sπ rg eq, Subgroup.comap_top]
  obtain ⟨D', hD'⟩ := A.P.exists_derivation_restrict_of_stable ι D fun a => rg.ge ((tower_mem_fixedField_iff T _ _).2 fun d o => by
    rw [← derivation_act_comm T D fun a m => (gd.1.2.2.2.2 a m).1, (tower_mem_fixedField_iff T _ (ι a)).1 (rg.le ⟨a, rfl⟩) d o])
  obtain ⟨x, rfl⟩ := rg.ge ((tower_mem_fixedField_iff T _ _).2 fun d _ => (tower_mem_fixedField_top_iff T _).1 xm d)
  have hv : ∀ a, v (ι a) = v.comp ι.toRingHom.injective a := fun _ => rfl
  generalize v.comp ι.toRingHom.injective = v' at hv
  refine ⟨Y', π, T', ι, v', D', x, cπ, sπ, kπ, gπ, rg, eq, hv, hD', rfl, ⟨gπ ▸ genus_fixedField_top_of_genus_fixedField hs he hr (ProPGrothendieck.genusBasicProperties_holds (Qb p)) gn, fun O => sπ.forall.2 fun e m => ?_⟩,
    A.P.Gd_of_Gd_map hv hD' na (ft ▸ gd), A.P.Or_of_Or_map hv hD' (fun c => by rw [← hv, ι.commutes, vc]) (ft ▸ orr)⟩
  obtain ⟨O1, o⟩ := (quo_orb hr isOpen_univ hc).1 O
  obtain ⟨w, e1, m1⟩ := quo_up (bf := T'.af) he hr isOpen_univ hc (v := ⟨e, trivial⟩) o o m
  refine Eq.trans e1.symm (show π w.1 = 1 from ?_)
  by_cases w1 : w.1 = 1
  · rw [w1, map_one]
  obtain ⟨i, q, h⟩ := c2 O1.1 w.1 (SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed O1.2.2 O1.2.1) w1 fun a => (m1 a).symm
  obtain ⟨t, ht⟩ := ((c1 i).2 (q⁻¹ * w.1 * q)).1 fun a => by
    rw [← h, ← RingAut.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply, ← m1, h]
  refine kπ.ge ?_
  rw [show w.1 = q * S.c i (.ofAdd t.toAdd) * q⁻¹ by rw [ofAdd_toAdd, ht]; group]
  exact conj_cusp_ofAdd_mem_of_isClosed (st_cl S) (cuspGenerator_mem_cuspClosure S i q) _
end ProPGrothendieck.CurveTowers.W
