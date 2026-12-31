import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
open ProPGrothendieck.CurveTowers.A.P (functionsByActingGroup continuous_hom_of_isOpen_ker transfer_eq_prod_of_section)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm fkC cocycle_one_apply)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {G X Z A : Type} [Group G] [TopologicalSpace G] [Pf G] {N : Subgroup G} [AddCommGroup A] [TopologicalSpace A]
theorem exists_continuous_cocycle_prescribed_values (q : QuotientIsFreeProP p N) : ∃ (n : ℕ) (x : Fin n → G), (∀ D : Subgroup G, IsClosed (D : Set G) → N ≤ D → (∀ i, x i ∈ D) → ∀ g, g ∈ D) ∧ ∀ (X Γ : Type) [Group Γ] [MulAction Γ X] [Finite Γ] (π : G →* Γ), IsPGroup p Γ →
    IsOpen (π.ker : Set G) → N ≤ π.ker → ∀ φ : Fin n → X → ℤ_[p], ∃ F : G → X → ℤ_[p], Continuous F ∧ (∀ u v x, F (u * v) x = F u x + F v ((π u)⁻¹ • x)) ∧ (∀ i, F (x i) = φ i) ∧ ∀ g ∈ N, F g = 0 := by
  obtain ⟨-, -, kn, n, x, fe⟩ := q
  have de (D : Subgroup G) (c : IsClosed (D : Set G)) (l : N ≤ D) (h : ∀ i, x i ∈ D) (g) : g ∈ D := by_contra fun o => by
    obtain ⟨f, a, b, d, e⟩ := T1.G.exists_zmod_character_trivial_on_proper_closed isClosed_univ c (kn.trans l) le_rfl trivial o
    exact e (DFunLike.congr_fun ((fe _ (.of_card (n := 1) (by simp)) 1).unique (y₁ := f.comp ((MonoidHom.id G).codRestrict ⊤ fun _ => trivial)) ⟨(IsLocallyConstant.iff_continuous _).2 (a.comp (continuous_id.subtype_mk _)),
      fun d m => b _ (l m), funext fun i => b _ (h i)⟩ ⟨(IsLocallyConstant.const 1 : IsLocallyConstant (1 : G →* _)), fun _ _ => rfl, rfl⟩) d.1 :)
  refine ⟨n, x, de, fun X Γ _ _ _ π hΓ o l φ => ?_⟩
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
  have dn : Dense (Subgroup.closure (Set.range x ∪ N) : Set G) := de (Subgroup.closure (Set.range x ∪ N)).topologicalClosure (Subgroup.isClosed_topologicalClosure _)
    (fun _ m => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr m))) fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl ⟨i, rfl⟩))
  let s : Fin n → functionsByActingGroup p X Γ := fun i => (φ i, π (x i))
  choose t₀ t1 t3 t2 using fun V : OpenNormalSubgroup (functionsByActingGroup p X Γ) => have := finite_quotient_openNormalSubgroup V; (fe _ (isPGroup_quotient_of_Pp pp V) fun i => QuotientGroup.mk' V.toSubgroup (s i)).exists
  obtain ⟨t, ht⟩ := exists_lift_of_maps_to_finite_quotients dn t₀ t1 (by rintro _ (⟨i, rfl⟩ | m); exacts [⟨s i, fun V => congrFun (t2 V) i⟩, ⟨1, fun V => t3 V m⟩])
  have ts : ∀ i, t (x i) = s i := fun i => eq_of_forall_openNormal_quotient_eq fun V => (ht V _).trans (congrFun (t2 V) i)
  have tn : ∀ g ∈ N, t g = 1 := fun g m => eq_of_forall_openNormal_quotient_eq fun V => (ht V _).trans (t3 V m)
  have e := continuous_hom_ext_of_topological_generators dn (ρ.comp t.toMonoidHom) π (c2.comp t.continuous) (continuous_hom_of_isOpen_ker π o) (by rintro _ (⟨i, rfl⟩ | m); exacts [congrArg ρ (ts i), (congrArg ρ (tn _ m)).trans (l m).symm])
  exact ⟨fun y => (t y).1, c1.comp t.continuous, fun u v x => (congrArg (fun z : functionsByActingGroup p X Γ => z.1 x) (map_mul t u v)).trans (by rw [← e]; rfl), fun i => congrArg (·.1) (ts i), fun g m => congrArg (·.1) (tn g m)⟩
theorem exists_continuous_cocycle_lift [T2Space A] [MulAction G Z] (q : QuotientIsFreeProP p N) {B : Subgroup G} (o : IsOpen (B : Set G)) (l : N ≤ B) (π : (G ⧸ B → ℤ_[p]) →+ (Z → A)) (πc : Continuous π) (πs : Function.Surjective π)
    (πe : ∀ (g : G) w z, π (fun ξ => w (g • ξ)) z = π w (g • z)) {E : G → Z → A} (ec : Continuous E) (h : ∀ u v z, E (u * v) z = E u z + E v (u⁻¹ • z)) (n : ∀ g ∈ N, E g = 0) :
    ∃ F : G → G ⧸ B → ℤ_[p], Continuous F ∧ fkC F ∧ (∀ g ∈ N, F g = 0) ∧ ∀ g, π (F g) = E g := by
  obtain ⟨_, x, de, co⟩ := exists_continuous_cocycle_prescribed_values q
  choose σ hσ using πs
  have := B.quotient_finite_of_isOpen o
  have := q.1
  have k : (MulAction.toPermHom G (G ⧸ B)).rangeRestrict.ker = B.normalCore := (MonoidHom.ker_rangeRestrict _).trans B.normalCore_eq_ker.symm
  have nl := Subgroup.normal_le_normalCore.2 l
  obtain ⟨Q, ⟨-, _, e, b⟩, u⟩ := T1.G.exists_layer_disjoint_of_isClosed isClosed_univ (T1.G.isOpen_normalCore_of_isOpen₂ o).isClosed_compl fun d m n => n (nl (q.2.2.1 m))
  obtain ⟨F, f1, f2, f3, f4⟩ := co (G ⧸ B) _ (MulAction.toPermHom G (G ⧸ B)).rangeRestrict ((MonoidHom.rangeRestrict_surjective _).forall.2 fun g =>
    ⟨e, (map_pow _ _ _).symm.trans (k.ge (not_not.1 (u ((⟨g, trivial⟩ : (⊤ : Subgroup G)) ^ p ^ e) (b ▸ Q.pow_index_mem _) :)))⟩) (k ▸ T1.G.isOpen_normalCore_of_isOpen₂ o) (k ▸ nl) fun i => σ (E (x i))
  replace f2 : fkC F := fun u v x => by rw [f2, ← map_inv]; rfl
  have sc (u v z) : π (F (u * v)) z = π (F u) z + π (F v) (u⁻¹ • z) := by rw [← πe, ← Pi.add_apply, ← map_add]; exact congrArg (π · z) (funext (f2 u v))
  have w (g) (m : g ∈ N) : π (F g) = E g := by rw [f4 g m, n g m, map_zero]
  exact ⟨F, f1, f2, f4, de
    { carrier := {g | π (F g) = E g}
      one_mem' := w 1 (one_mem _)
      mul_mem' := fun {u v} c d => funext fun z => by rw [sc, h, c, d]
      inv_mem' := fun {u} c => funext fun z => add_right_cancel (b := E u (u⁻¹⁻¹ • z)) (by rw [← h, ← show _ = E u from c, ← sc, inv_mul_cancel, w 1 (one_mem _)]) }
    (isClosed_eq (πc.comp f1) ec) w fun i => (congrArg π (f3 i)).trans (hσ _)⟩
theorem out_inv_mul_mul_out_smul_mem {G : Type} [Group G] (H : Subgroup G) (g : G) (q : G ⧸ H) : q.out⁻¹ * (g * (g⁻¹ • q).out) ∈ H :=
  QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq', smul_inv_smul])
variable {H : Type} [Group H] [TopologicalSpace H] {j : H →* G} (je : IsOpenEmbedding j)
include je
theorem exists_induced_cocycle₃ [N.Normal] (e : H →* Multiplicative A) (c : Continuous e) (a : ∀ g ∈ N, ∃ w, j w = g ∧ e w = 1) : ∃ E : G → G ⧸ j.range → A, Continuous E ∧ (∀ u v z, E (u * v) z = E u z + E v (u⁻¹ • z)) ∧
    (∀ g ∈ N, E g = 0) ∧ ∀ y, E (j y) (1 : G) = (e y).toAdd := by
  have : DiscreteTopology (G ⧸ j.range) := QuotientGroup.discreteTopology je.isOpen_range
  choose k hk using out_inv_mul_mul_out_smul_mem j.range
  refine ⟨fun g z => (e (k g z)).toAdd, continuous_pi fun z => continuous_toAdd.comp (c.comp (je.isInducing.continuous_iff.2 ?_)), fun u v z => ?_, fun g m => funext fun z => ?_, fun y => ?_⟩
  · simp only [Function.comp_def, hk]
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    exact continuous_const.mul (continuous_id.mul ((continuous_of_discreteTopology (f := fun q : G ⧸ j.range => q.out)).comp (QuotientGroup.continuous_mk.comp (continuous_inv.mul (continuous_const (y := z))))))
  · rw [← toAdd_mul, ← map_mul]
    exact congrArg (fun y => (e y).toAdd) (je.injective (by simp only [map_mul, hk, mul_inv_rev, mul_smul]; group))
  · obtain ⟨w, f, f'⟩ := a _ (‹N.Normal›.conj_mem' g m z.out)
    have t : z = g • z := by rw [← z.out_eq']; exact QuotientGroup.eq.2 ⟨w, f.trans (mul_assoc _ _ _)⟩
    exact congrArg toAdd ((congrArg e (je.injective (by rw [hk, f, inv_smul_eq_iff.2 t, mul_assoc]))).trans f')
  obtain ⟨s, hs⟩ : ((1 : G) : G ⧸ j.range).out ∈ j.range := by simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : G) : G ⧸ j.range))
  simp [show k (j y) (1 : G) = s⁻¹ * (y * s) from je.injective (by
    rw [hk, MulAction.Quotient.smul_mk, show (((j y)⁻¹ • (1 : G) : G) : G ⧸ j.range) = (1 : G) from QuotientGroup.eq.2 ⟨y, by simp⟩, ← hs]; simp), -QuotientGroup.mk_one]
theorem exists_padicInt_hom_lift_toZMod (q : QuotientIsFreeProP p N) (e : H →* Multiplicative (ZMod p)) (c : Continuous e) (a : ∀ g ∈ N, ∃ w, j w = g ∧ e w = 1) :
    ∃ l : H →* Multiplicative ℤ_[p], Continuous l ∧ (∀ d, j d ∈ N → l d = 1) ∧ ∀ d, PadicInt.toZMod (l d).toAdd = (e d).toAdd := by
  have := q.1
  obtain ⟨E, e1, e2, e3, e4⟩ := exists_induced_cocycle₃ je e c a
  have : Pf (Multiplicative ℤ_[p]) := {}
  have cz : Continuous (PadicInt.toZMod (p := p)) := continuous_hom_of_isOpen_ker (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative
    (Subgroup.isOpen_mono (fun d m => (ProPGrothendieck.CurveTowers.X.E.r1_z d.toAdd).2 (by simpa using (T1.H.mem_level_iff_pow_dvd₂ _ _ _).1 m)) (T1.H.isOpen_level₃ (τ := .id _) continuous_id 1))
  obtain ⟨F, f1, f2, f3, f4⟩ := exists_continuous_cocycle_lift q je.isOpen_range (fun g m => (a g m).imp fun _ o => o.1) (PadicInt.toZMod.toAddMonoidHom.compLeft _) (continuous_pi fun z => cz.comp (continuous_apply z))
    (fun u => ⟨fun z => (u z).val, funext fun z => by simp⟩) (fun _ _ _ => rfl) e1 e2 e3
  exact ⟨.mk' (fun w => ofAdd (F (j w) (1 : G))) fun u v => by
    rw [map_mul, f2, MulAction.Quotient.smul_mk, show (((j u)⁻¹ • (1 : G) : G) : G ⧸ j.range) = (1 : G) from QuotientGroup.eq.2 ⟨u, by simp⟩, ofAdd_add],
    continuous_ofAdd.comp ((continuous_apply _).comp (f1.comp je.continuous)), fun d m => congrArg ofAdd (congrFun (f3 _ m) _), fun d => (congrFun (f4 _) _).trans (e4 d)⟩
theorem exists_continuous_character_transfer_eq (q : QuotientIsFreeProP p N) (W : Subgroup H) [W.FiniteIndex] (o : IsOpen (W : Set H)) (e : H →* Multiplicative ℤ_[p]) (c : Continuous e) (a : ∀ g ∈ N, ∃ w ∈ W, j w = g ∧ e w = 1) :
    ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ (∀ d : W, j d ∈ N → l d = 1) ∧ MonoidHom.transfer l = e := by
  have := q.1
  obtain ⟨E, e1, e2, e3, e4⟩ := exists_induced_cocycle₃ je e c fun g m => (a g m).imp fun _ o => o.2
  have o' : IsOpen (W.map j : Set G) := je.isOpenMap _ o
  have : Finite (G ⧸ W.map j) := Subgroup.quotient_finite_of_isOpen _ o'
  let _ := Fintype.ofFinite (G ⧸ W.map j)
  let _ := W.fintypeQuotientOfFiniteIndex
  let π := Subgroup.quotientMapOfLE (Subgroup.map_le_range j W)
  have πe (g : G) : ∀ ξ, π (g • ξ) = g • π ξ := QuotientGroup.mk_surjective.forall.2 fun _ => rfl
  choose σ hσ using show π.Surjective from QuotientGroup.mk_surjective.forall.2 fun g => ⟨g, rfl⟩
  obtain ⟨F, f1, f2, k4, f3⟩ := exists_continuous_cocycle_lift q o' (fun g m => (a g m).imp fun _ o => ⟨o.1, o.2.1⟩) (.mk' (fun w z => ∑ ξ, if π ξ = z then w ξ else 0) fun w w' => funext fun z => by
      rw [Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ξ _ => by split_ifs <;> simp)
    (continuous_pi fun z => continuous_finsetSum _ fun ξ _ => by split_ifs; exacts [continuous_apply ξ, continuous_const])
    (fun u => ⟨fun ξ => if ξ = σ (π ξ) then u (π ξ) else 0, funext fun z => (Finset.sum_eq_single (σ z) (fun ξ _ m => by split_ifs <;> simp_all) (by simp)).trans (by simp [hσ])⟩)
    (fun g w z => Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ξ => by simp [πe]) e1 e2 e3
  let J : H ⧸ W → G ⧸ W.map j := fun q => (j q.out : G)
  have Jm : ∀ y : H, J y = (j y : G) := fun y => QuotientGroup.eq.2 ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (y : H ⧸ W)), by simp⟩
  have Je : ∀ (y : H) q, J (y • q) = j y • J q := fun y => QuotientGroup.mk_surjective.forall.2 fun z => by
    rw [MulAction.Quotient.smul_mk, Jm, Jm, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, map_mul]
  have f6 : ∀ (q : H ⧸ W) z, F (j (q.out⁻¹ * z)) (1 : G) = F (j z) (J q) - F (j q.out) (J q) := fun q z => by
    have := f2 (j q.out)⁻¹ (j q.out) (1 : G)
    rw [inv_mul_cancel, cocycle_one_apply f2] at this
    rw [map_mul, map_inv, f2]
    simp only [inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this ⊢
    linear_combination -this
  refine ⟨.mk' (fun w => ofAdd (F (j w) (1 : G))) fun u v => ?_, continuous_ofAdd.comp ((continuous_apply _).comp (f1.comp (je.continuous.comp continuous_subtype_val))),
    fun d m => congrArg ofAdd (congrFun (k4 _ m) _), MonoidHom.ext fun y => ?_⟩
  · rw [Subgroup.coe_mul, map_mul, f2, MulAction.Quotient.smul_mk, show (((j u)⁻¹ • (1 : G) : G) : G ⧸ W.map j) = (1 : G) from QuotientGroup.eq.2 ⟨u, u.2, by simp⟩, ofAdd_add]
  rw [transfer_eq_prod_of_section _ _ QuotientGroup.out_eq' y (out_inv_mul_mul_out_smul_mem W y)]
  simp only [MonoidHom.mk'_apply, f6, ← ofAdd_sum]
  simp only [map_mul, f2 (j y), ← map_inv, ← Je, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show ∑ q : H ⧸ W, F (j (y⁻¹ • q).out) (J (y⁻¹ • q)) = _ from Equiv.sum_comp (MulAction.toPerm y⁻¹) fun q => F (j q.out) (J q), add_sub_cancel_right]
  rw [← ofAdd_toAdd (e _), ← e4, ← f3]
  refine congrArg ofAdd (Fintype.sum_of_injective J (fun q q' f => ?_) _ _ (fun ξ o => if_neg fun m => o ?_) fun q =>
    (if_pos (show ((j q.out : G) : G ⧸ j.range) = (1 : G) from QuotientGroup.eq.2 ⟨q.out⁻¹, by simp⟩)).symm)
  · obtain ⟨w, m, f⟩ := QuotientGroup.eq.1 f
    rw [← map_inv, ← map_mul] at f
    rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (je.injective f ▸ m)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ξ
    obtain ⟨y, f⟩ := QuotientGroup.eq.1 m.symm
    exact ⟨y, (Jm y).trans (by simp [f])⟩
omit je hp in
theorem normsInFreeQuotient_holds : NormsInFreeQuotient := by
  intro p _ P _ _ _ _ _ U N nu q
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have : Pf U.toSubgroup := {}
  have je {V : Subgroup P} (le : V ≤ U) (o : IsOpen (V : Set P)) : IsOpenEmbedding (Subgroup.inclusion le) := IsOpenEmbedding.inclusion le (o.preimage continuous_subtype_val)
  refine ⟨fun V le W _ e oV oW nW ⟨nV, ec, en⟩ => exists_continuous_character_transfer_eq (je le oV) q W oW e ec fun g m => ⟨⟨g, nV m⟩, nW m, rfl, en _ m⟩, fun V => ⟨fun s => ?_, fun nV le f c k =>
    (exists_padicInt_hom_lift_toZMod (je le V.isOpen) q f ((IsLocallyConstant.iff_continuous _).1 c) fun g m => ⟨⟨g, nV m⟩, rfl, k m⟩).imp fun _ o => ⟨⟨nV, o.1, o.2.1⟩, o.2.2⟩⟩⟩
  have le : V.toSubgroup ≤ U := le_sup_left.trans s.le
  have c := (je le V.isOpen).continuous
  obtain ⟨nm, cl, kn, n, x, fe⟩ := q
  let φ := (QuotientGroup.mk' (N.subgroupOf U)).comp (Subgroup.inclusion le)
  have su : Function.Surjective φ := QuotientGroup.mk_surjective.forall.2 fun u => by
    obtain ⟨v, a, b, m, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (show u ∈ V.toSubgroup.subgroupOf U ⊔ N.subgroupOf U by rw [← Subgroup.subgroupOf_sup le nu, s]; exact u.2)
    exact ⟨⟨v, a⟩, QuotientGroup.eq.2 (show v⁻¹ * (v * b) ∈ _ by simpa using m)⟩
  choose y hy using fun i => su (x i)
  refine ⟨nm.comap (Subgroup.inclusion le), cl.preimage c, ?_, n, y, fun G _ _ pg α => ?_⟩
  · rintro _ ⟨d, m, rfl⟩
    exact kn (x := Subgroup.inclusion le d) ⟨⟨_, trivial⟩, Subgroup.mem_sInf.2 fun A o => Subgroup.mem_sInf.1 m _ (M.mk_lq (((Subgroup.inclusion le).comp (⊤ : Subgroup _).subtype).codRestrict ⊤ fun _ => trivial)
      ((c.comp continuous_subtype_val).subtype_mk _) o), rfl⟩
  obtain ⟨t, ⟨a, b, rfl⟩, u⟩ := fe G pg α
  refine ⟨t.comp (Subgroup.inclusion le), ⟨a.comp_continuous c, fun d m => b (x := Subgroup.inclusion le d) m, funext fun i => (t.eq_iff.2 (b (QuotientGroup.eq.1 (hy i)))).symm⟩, fun t' ⟨a', b', e⟩ => ?_⟩
  let r := φ.liftOfSurjective su ⟨t', fun d m => b' ((QuotientGroup.eq_one_iff (Subgroup.inclusion le d)).1 m :)⟩
  have w (d) : r (φ d) = t' d := φ.liftOfRightInverse_comp_apply _ _ _ d
  rw [← u (r.comp (QuotientGroup.mk' _)) ⟨isLocallyConstant_of_open_le_ker₂ _ (V := t'.ker.map (Subgroup.inclusion le)) ((je le V.isOpen).isOpenMap _ (a' {1})) (by rintro _ ⟨d, m, rfl⟩; exact (w d).trans m),
    fun d m => (congrArg r ((QuotientGroup.eq_one_iff d).2 m)).trans r.map_one, funext fun i => (congrArg r (hy i).symm).trans ((w _).trans (congrFun e i))⟩]
  exact MonoidHom.ext fun d => (w d).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
