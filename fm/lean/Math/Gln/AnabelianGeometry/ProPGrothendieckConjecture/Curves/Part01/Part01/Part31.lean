import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part18

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup
variable {p : ℕ} [hp : Fact p.Prime] {g k : ℕ} {G : Type} [Group G] [TopologicalSpace G] [Pf G]
def functionsByActingGroup (p : ℕ) [Fact p.Prime] (X Γ : Type) : Type := (X → ℤ_[p]) × Γ
section
variable {X Γ : Type} [Group Γ] [MulAction Γ X]
instance rcM : Mul (functionsByActingGroup p X Γ) := ⟨fun a b => (fun x => a.1 x + b.1 (a.2⁻¹ • x), a.2 * b.2)⟩
instance rcO : One (functionsByActingGroup p X Γ) := ⟨(0, 1)⟩
instance rcI : Inv (functionsByActingGroup p X Γ) := ⟨fun a => (fun x => -a.1 (a.2 • x), a.2⁻¹)⟩
instance rcG : Group (functionsByActingGroup p X Γ) := Group.ofLeftAxioms
  (fun a b c => Prod.ext (funext fun x => show a.1 x + b.1 (a.2⁻¹ • x) + c.1 ((a.2 * b.2)⁻¹ • x) = a.1 x + (b.1 (a.2⁻¹ • x) + c.1 (b.2⁻¹ • a.2⁻¹ • x)) by rw [mul_inv_rev, mul_smul, add_assoc]) (mul_assoc _ _ _))
  (fun a => Prod.ext (funext fun x => show 0 + a.1 ((1 : Γ)⁻¹ • x) = a.1 x by simp) (one_mul _))
  fun a => Prod.ext (funext fun x => show -a.1 (a.2 • x) + a.1 (a.2⁻¹⁻¹ • x) = 0 by simp) (inv_mul_cancel _)
theorem continuous_hom_of_isOpen_ker {D : Type} [Group D] [TopologicalSpace D] [ContinuousMul D] (f : G →* D) (o : IsOpen (f.ker : Set G)) : Continuous f :=
  continuous_of_continuousAt_one f (continuousAt_const.congr (Filter.mem_of_superset (o.mem_nhds f.ker.one_mem) fun _ m => Eq.symm m))
theorem rc_ext (T : CuspidalExtension.ProPSurfaceGroup p g (k + 1) G) {D : Type} [Group D] [TopologicalSpace D] [T2Space D] {f f' : G →* D} (c : Continuous f) (c' : Continuous f') (a : ∀ i, f (T.a i) = f' (T.a i)) (b : ∀ i, f (T.b i) = f' (T.b i))
    (e : ∀ i : Fin k, f (T.c i.succ (ofAdd 1)) = f' (T.c i.succ (ofAdd 1))) : f = f' := continuous_hom_ext_of_topological_generators T.dense f f' c c' (by
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact a i
  · exact b i
  refine i.cases ?_ e
  have r := ((map_rel _ _ _ f).symm.trans ((congrArg f T.one).trans f.map_one)).trans ((map_rel _ _ _ f').symm.trans ((congrArg f' T.one).trans f'.map_one)).symm
  simpa only [CuspidalExtension.rel, List.ofFn_succ, List.prod_cons, a, b, e, mul_right_inj, mul_left_inj] using r)
theorem rc_co [Finite Γ] (hΓ : IsPGroup p Γ) (T : CuspidalExtension.ProPSurfaceGroup p g (k + 1) G) (π : G →* Γ) (o : IsOpen (π.ker : Set G)) (φ : G → X → ℤ_[p]) : ∃ F : G → X → ℤ_[p], Continuous F ∧
    (∀ u v x, F (u * v) x = F u x + F v ((π u)⁻¹ • x)) ∧ (∀ i, F (T.a i) = φ (T.a i)) ∧ (∀ i, F (T.b i) = φ (T.b i)) ∧ ∀ i : Fin k, F (T.c i.succ (ofAdd 1)) = φ (T.c i.succ (ofAdd 1)) := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  let _ : TopologicalSpace (functionsByActingGroup p X Γ) := inferInstanceAs (TopologicalSpace (_ × _))
  have c1 : Continuous fun a : functionsByActingGroup p X Γ => a.1 := continuous_fst
  have c2 : Continuous fun a : functionsByActingGroup p X Γ => a.2 := continuous_snd
  have c3 : ∀ x, Continuous fun z : Γ × (X → ℤ_[p]) => z.2 (z.1 • x) := fun x => continuous_prod_of_discrete_left.2 fun γ => continuous_apply (γ • x)
  have : IsTopologicalGroup (functionsByActingGroup p X Γ) :=
    { continuous_mul := (continuous_pi fun x => ((continuous_apply x).comp (c1.comp continuous_fst)).add ((c3 x).comp ((c2.comp continuous_fst).inv.prodMk (c1.comp continuous_snd)))).prodMk
        ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := (continuous_pi fun x => ((c3 x).comp (c2.prodMk c1)).neg).prodMk c2.inv }
  have : CompactSpace (functionsByActingGroup p X Γ) := inferInstanceAs (CompactSpace (_ × _))
  have : T2Space (functionsByActingGroup p X Γ) := inferInstanceAs (T2Space (_ × _))
  have : TotallyDisconnectedSpace (functionsByActingGroup p X Γ) := inferInstanceAs (TotallyDisconnectedSpace (_ × _))
  have : Pf (functionsByActingGroup p X Γ) := {}
  let ρ : functionsByActingGroup p X Γ →* Γ := .mk' (·.2) fun _ _ => rfl
  let κ : Multiplicative (X → ℤ_[p]) →* functionsByActingGroup p X Γ := .mk' (fun a => (a.toAdd, 1)) fun u v => Prod.ext (funext fun x => show _ = u.toAdd x + v.toAdd ((1 : Γ)⁻¹ • x) by simp) (mul_one _).symm
  have pp : CuspidalExtension.IsProPGroup₃ p (functionsByActingGroup p X Γ) := Pp_of_pow_prime_pow_mem_nhds fun z O hO => by
    obtain ⟨e, he⟩ := hΓ (ρ z)
    obtain ⟨b, hb⟩ : ∃ b, z ^ p ^ e = κ b := ⟨ofAdd (z ^ p ^ e).1, Prod.ext rfl ((map_pow ρ _ _).trans he)⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun x => by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))).mul_const (b.toAdd x)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually hO).exists
    exact ⟨e + m, by rwa [pow_add, pow_mul, hb, ← map_pow]⟩
  let s : G → functionsByActingGroup p X Γ := fun y => (φ y, π y)
  obtain ⟨t, ⟨ta, tb, tc⟩, -⟩ := surfaceUniversalProperty_holds p g _ G T _ pp (fun i => s (T.a i)) (fun i => s (T.b i)) (Fin.cons ((List.ofFn fun i => s (T.a i) * s (T.b i) * (s (T.a i))⁻¹ * (s (T.b i))⁻¹).prod⁻¹ *
    (List.ofFn fun i : Fin k => s (T.c i.succ (ofAdd 1))).prod⁻¹) fun i => s (T.c i.succ (ofAdd 1))) (by simp [CuspidalExtension.rel, List.ofFn_succ])
  have e := rc_ext T (f := ρ.comp t.toMonoidHom) (f' := π) (c2.comp t.continuous) (continuous_hom_of_isOpen_ker π o) (fun i => congrArg ρ (ta i)) (fun i => congrArg ρ (tb i)) fun i => congrArg ρ (tc i.succ)
  exact ⟨fun y => (t y).1, c1.comp t.continuous, fun u v x => (congrArg (fun z : functionsByActingGroup p X Γ => z.1 x) (map_mul t u v)).trans (by rw [← e]; rfl), fun i => congrArg (·.1) (ta i), fun i => congrArg (·.1) (tb i), fun i => congrArg (·.1) (tc i.succ)⟩
end
theorem exists_continuous_transfer_eq₂ (T : CuspidalExtension.ProPSurfaceGroup p g (k + 1) G) (W : Subgroup G) [W.FiniteIndex] (e : G →* Multiplicative ℤ_[p]) (o : IsOpen (W : Set G)) (c : Continuous e) :
    ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ MonoidHom.transfer l = e := by
  classical
  let _ := W.fintypeQuotientOfFiniteIndex
  have n : IsOpen ((MulAction.toPermHom G (G ⧸ W)).ker : Set G) := W.normalCore_eq_ker ▸ Subgroup.isOpen_of_isClosed_of_finiteIndex _ (W.normalCore_isClosed (W.isClosed_of_isOpen o))
  obtain ⟨a, ha⟩ := T.pro ⟨_, n⟩
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := rc_co (X := G ⧸ W) (.of_card ((Subgroup.index_ker _).symm.trans ha)) T (MulAction.toPermHom G (G ⧸ W)).rangeRestrict (by rwa [MonoidHom.ker_rangeRestrict])
    fun y => Pi.single ((1 : G) : G ⧸ W) (e y).toAdd
  replace f2 : ∀ u v x, F (u * v) x = F u x + F v (u⁻¹ • x) := fun u v x => by rw [f2, ← map_inv]; rfl
  have s : ∀ (u : G) (f : G ⧸ W → ℤ_[p]), ∑ x, f (u • x) = ∑ x, f x := fun u f => Equiv.sum_comp (MulAction.toPerm u) f
  have E := rc_ext T (f := .mk' (fun y => ofAdd (∑ x, F y x)) fun u v => by simp only [f2, Finset.sum_add_distrib, s u⁻¹ (F v), ofAdd_add]) (f' := e)
    (continuous_ofAdd.comp (continuous_finsetSum _ fun x _ => (continuous_apply x).comp f1)) c (fun i => by simp [f3, -ofAdd_sum]) (fun i => by simp [f4, -ofAdd_sum]) fun i => by simp [f5, -ofAdd_sum]
  have f0 : ∀ x, F 1 x = 0 := fun x => by simpa using f2 1 1 x
  have f6 : ∀ (q : G ⧸ W) z, F (q.out⁻¹ * z) (1 : G) = F z q - F q.out q := fun q z => by
    have := f2 q.out⁻¹ q.out (1 : G)
    rw [inv_mul_cancel, f0] at this
    rw [f2]
    simp only [inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.out_eq'] at this ⊢
    linear_combination -this
  refine ⟨.mk' (fun w => ofAdd (F w (1 : G))) fun u v => ?_, continuous_ofAdd.comp ((continuous_apply _).comp (f1.comp continuous_subtype_val)), MonoidHom.ext fun y => ?_⟩
  · rw [Subgroup.coe_mul, f2, MulAction.Quotient.smul_mk, show ((u.1⁻¹ • (1 : G) : G) : G ⧸ W) = (1 : G) from QuotientGroup.eq.2 (by simp), ofAdd_add]
  rw [transfer_eq_prod_of_section _ _ QuotientGroup.out_eq' y fun q => QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq', smul_inv_smul]), ← E]
  simp only [MonoidHom.mk'_apply, f6, ← ofAdd_sum]
  simp only [f2, Finset.sum_sub_distrib, Finset.sum_add_distrib, s y⁻¹ fun q => F q.out q, add_sub_cancel_right]
theorem rc_key {Y : Su p} {r} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) (U : OpenSubgroup Y.Q) : ∃ (h k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p h (k + 1) U.toSubgroup), (∀ i q, cu S i q ∈ U) → ∃ (β : Fin (r + 1) → Y.Q → Fin (k + 1)) (u : Fin (k + 1) → ℤ_[p]ˣ),
    (∀ i s j o, β i s = β j o ↔ i = j ∧ s * o⁻¹ ∈ U) ∧ ∀ i s (d : U.toSubgroup), d = cu S i s → IsConj (T.c (β i s) (ofAdd (u (β i s) : ℤ_[p]))) d := by
  have : Pf Y.Q := {}
  obtain ⟨⟨k, i, q, e, cs⟩, H⟩ := wt_SH p 1 _ Y.Q S U.toSubgroup (by omega) r.succ_pos U.isOpen
  obtain ⟨⟨h, T, -, c⟩, -⟩ := H k i q e cs
  choose u v c using c
  choose β b1 b2 using cs.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (β 0 1).pos.ne'
  refine ⟨h, k, T, fun m => ?_⟩
  have e0 : ∀ b, e b = 0 := fun b => by_contra fun n => PadicInt.irreducible_p.not_isUnit ((isUnit_pow_iff n).1 (isUnit_of_dvd_one ((cs.1 b 1).1 (m _ _))))
  have k1 : ∀ j x b, β j x = b ↔ i b = j ∧ x * (q b)⁻¹ ∈ U := fun j x b => ⟨by
    rintro rfl
    obtain ⟨a, w, n, t, o⟩ := b1 j x
    generalize β j x = b at a o
    subst a o
    exact ⟨rfl, by rw [mul_assoc w, mul_assoc w]; exact mul_mem n ((cs.1 b t.toAdd).2 (by simp [e0]))⟩, fun o => (b2 j x b ⟨o.1, _, o.2, 1, by simp⟩).symm⟩
  refine ⟨β, u, fun j s j' o => ?_, fun j s d o => ?_⟩
  · obtain ⟨a, b⟩ := (k1 j' o _).1 rfl
    rw [k1, a, eq_comm, ← mul_mem_cancel_right (y := s * o⁻¹) b, mul_assoc, inv_mul_cancel_left]
  obtain ⟨a, b⟩ := (k1 j s _).1 rfl
  refine (isConj_iff.2 ⟨v (β j s), rfl⟩).trans (isConj_iff.2 ⟨⟨_, b⟩, Subtype.ext ?_⟩)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, c, e0, pow_zero, a, o, cu]
  simp only [Subgroup.coe_inv]
  group
theorem rc_up (w : Fin k → ZMod p) (h : ∑ i, w i = 0) : ∃ z : Fin k → ℤ_[p], ∑ i, z i = 0 ∧ ∀ i, PadicInt.toZMod (z i) = w i ∧ (w i = 0 → z i = 0) := by
  by_cases! n : ∀ i, w i = 0
  · exact ⟨0, by simp, by simp [n]⟩
  obtain ⟨b, n⟩ := n
  refine ⟨(fun i => ((w i).val : ℤ_[p])) - Pi.single b (∑ i, ((w i).val : ℤ_[p])), by simp [-ZMod.natCast_val], fun i => ?_⟩
  by_cases o : i = b
  · subst o
    exact ⟨by simp only [Pi.sub_apply, Pi.single_eq_same, map_sub, map_sum, map_natCast, ZMod.natCast_zmod_val, h, sub_zero], fun o => (n o).elim⟩
  · rw [Pi.sub_apply, Pi.single_eq_of_ne o, sub_zero]
    exact ⟨by rw [map_natCast, ZMod.natCast_zmod_val], fun o => by simp [o]⟩
omit hp in
theorem rc_holds : ClassesWithTwoPoles := by
  intro p _ Y r S U
  have : Pf Y.Q := {}
  have pf := fun V : OpenSubgroup Y.Q => ((finite_quotients_auxiliary_lemma_holds p Y.Q S.pro V.toSubgroup).2 V.isClosed).1
  refine ⟨fun V _ W _ e o c => ?_, fun m => ?_⟩
  · obtain ⟨h, k, T, -⟩ := rc_key S V
    have := pf V
    exact exists_continuous_transfer_eq₂ T W e o c
  obtain ⟨h, k, T, H⟩ := rc_key S U
  obtain ⟨β, u, b1, b2⟩ := H m
  have := pf U
  have := (padicPowersInProPGroups_holds p).1
  refine ⟨fun l c => ?_, fun i q j o n => ?_⟩
  · obtain ⟨z, z1, z2⟩ := rc_up (fun b => (l (T.c b (ofAdd 1))).toAdd) (by rw [← toAdd_prod, ← map_rel_eq_prod_of_commGroup l T.a T.b, T.one, map_one, toAdd_one])
    obtain ⟨e, ⟨e1, e2, e3⟩, -⟩ := surfaceUniversalProperty_holds p _ _ _ T _ (padicPowersInProPGroups_holds p).2.1 (fun i => ofAdd (l (T.a i)).toAdd.val) (fun i => ofAdd (l (T.b i)).toAdd.val) (fun b => ofAdd (z b))
      ((map_rel_eq_prod_of_commGroup (.id _) _ _ _).trans ((ofAdd_sum _ _).symm.trans (congrArg ofAdd z1)))
    have ct : Continuous (PadicInt.toZMod (p := p)) := continuous_hom_of_isOpen_ker (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative (show IsOpen {x : ℤ_[p] | PadicInt.toZMod x = 0} by
      convert isOpen_lt (continuous_norm (E := ℤ_[p])) (continuous_const (y := 1)) using 1
      exact Set.ext fun x => (congrArg (x ∈ ·) PadicInt.ker_toZMod).to_iff.trans PadicInt.mem_nonunits)
    have E : ∀ d, PadicInt.toZMod (e d).toAdd = (l d).toAdd := fun d => congrArg toAdd (DFunLike.congr_fun (rc_ext T (f := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp e.toMonoidHom) (f' := l)
      (ct.comp e.continuous) c (fun i => (congrArg (fun x => ofAdd (PadicInt.toZMod x.toAdd)) (e1 i)).trans (congrArg ofAdd ((map_natCast _ _).trans (ZMod.natCast_zmod_val _))))
      (fun i => (congrArg (fun x => ofAdd (PadicInt.toZMod x.toAdd)) (e2 i)).trans (congrArg ofAdd ((map_natCast _ _).trans (ZMod.natCast_zmod_val _))))
      fun i => (congrArg (fun x => ofAdd (PadicInt.toZMod x.toAdd)) (e3 _)).trans (congrArg ofAdd (z2 _).1)) d)
    refine ⟨e.toMonoidHom, e.continuous, fun d => ⟨E d, fun o i q n => ?_⟩⟩
    have a : e d = ofAdd (z (β i q) * u (β i q)) := (isConj_iff_eq.1 (e.toMonoidHom.map_isConj (b2 i q d n))).symm.trans (DFunLike.congr_fun (continuous_hom_padicInt_ext_one (e.toMonoidHom.comp (T.c _).toMonoidHom)
      (AddMonoidHom.mulLeft (z (β i q))).toMultiplicative (e.continuous.comp (T.c _).continuous) (continuous_const_mul (z (β i q))) ((e3 _).trans (congrArg ofAdd (mul_one _).symm))) _)
    have b := E d
    rw [a, o, toAdd_ofAdd, map_mul, toAdd_one, ((u _).isUnit.map _).mul_left_eq_zero, (z2 _).1] at b
    exact a.trans (by rw [(z2 _).2 b, zero_mul, ofAdd_zero])
  obtain ⟨e, h⟩ := exists_hom_cusp_eq_ite T (β i q) (β j o)
  refine ⟨(AddMonoidHom.mulLeft ((u (β i q))⁻¹ : ℤ_[p]ˣ).1).toMultiplicative.comp e.toMonoidHom, (continuous_const_mul ((u (β i q))⁻¹ : ℤ_[p]ˣ).1).comp e.continuous, fun k s d a => ?_⟩
  rw [← b1] at n
  rw [← b1, ← b1, MonoidHom.comp_apply, ← isConj_iff_eq.1 (e.toMonoidHom.map_isConj (b2 k s d a))]
  refine ⟨fun b => ?_, fun b c => ?_⟩
  · rw [b, show e.toMonoidHom _ = _ from h _ _ n]
    simp
  · rw [show e.toMonoidHom _ = _ from h _ _ c, if_neg b, map_one]
end ProPGrothendieck.CurveTowers.A.P
