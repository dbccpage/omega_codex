import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open AbsoluteGrothendieck.L0 (Qb)
open Topology
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (mem_level_iff_pow_dvd₂ isOpen_level₃)
section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
theorem mem_open_of_tendsto_pow_of_coprime_pow_mem {y : P} {l r : ℕ} {H : Subgroup P} (t : Tendsto (fun i => y ^ l ^ i) atTop (𝓝 1)) (o : IsOpen (H : Set P)) (c : l.Coprime r) (m : y ^ r ∈ H) : y ∈ H := by
  obtain ⟨i, k⟩ := (t.eventually (o.mem_nhds H.one_mem)).exists
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 (c.pow_left i)
  rw [← zpow_one y, ← e, zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  exact mul_mem (zpow_mem k _) (zpow_mem m _)
omit hp in
theorem mem_proPKernel_of_tendsto_pow_of_coprime {y : P} {l : ℕ} {H : Subgroup P} (t : Tendsto (fun i => y ^ l ^ i) atTop (𝓝 1)) (c : l.Coprime p) (m : y ∈ H) : y ∈ ProPQuotientKernel p H :=
  ⟨⟨y, m⟩, Subgroup.mem_sInf.2 fun A ⟨a, _, e, k⟩ => mem_open_of_tendsto_pow_of_coprime_pow_mem (l := l) (tendsto_subtype_rng.2 t) a (c.pow_right e) (k ▸ A.pow_index_mem _), rfl⟩
omit [TopologicalSpace P] in
theorem ker_le_levelSubgroup {τ : P →* Multiplicative ℤ_[p]} (k : ℕ) : τ.ker ≤ LevelSubgroupAt τ k := fun d m => (mem_level_iff_pow_dvd₂ τ k d).2 (by rw [show τ d = 1 from m]; exact dvd_zero _)
omit [TopologicalSpace P] in
theorem pow_prime_pow_mem_levelSubgroup (τ : P →* Multiplicative ℤ_[p]) (k : ℕ) (d : P) : d ^ p ^ k ∈ LevelSubgroupAt τ k := (mem_level_iff_pow_dvd₂ τ k _).2 (by simp)
theorem exists_continuous_monoidHom_toAdd_apply_eq {E : P → ℤ_[p]} (h : E ∈ GoodReductionTowerFrames.HomClassModule p) : ∃ e : P →* Multiplicative ℤ_[p], Continuous e ∧ ∀ d, (e d).toAdd = E d := by
  have : Continuous E ∧ ∀ a b, E (a * b) = E a + E b := Submodule.span_induction (fun _ => id) ⟨continuous_const, by simp⟩
    (fun _ _ _ _ a b => ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2, b.2]; ring⟩) (fun c _ _ a => ⟨a.1.const_smul c, fun x y => by simp only [Pi.smul_apply, a.2, smul_add]⟩) h
  exact ⟨.mk' (fun d => ofAdd (E d)) this.2, this.1, fun _ => rfl⟩
variable [IsTopologicalGroup P] [CompactSpace P]
theorem fr_fin {g : ℕ} {a b : Fin g → P} (s : IsProPSurfaceGroup p a b) {Λ : Submodule ℤ_[p] (P → ℤ_[p])} (h : Λ ≤ GoodReductionTowerFrames.HomClassModule p) : Module.Finite ℤ_[p] Λ := by
  refine .of_injective (((LinearMap.funLeft _ _ a).prod (LinearMap.funLeft _ _ b)).comp Λ.subtype) ((injective_iff_map_eq_zero _).2 fun E o => Subtype.ext (funext fun d => B.padicInt_eq_zero_of_forall_pow_dvd₆ fun j => ?_))
  obtain ⟨e, c, k⟩ := exists_continuous_monoidHom_toAdd_apply_eq (h E.2)
  have u := isOpen_level₃ c j
  have := (LevelSubgroupAt e j).quotient_finite_of_isOpen u
  have := QuotientGroup.discreteTopology u
  have : (LevelSubgroupAt e j).Normal := Subgroup.normal_comap _
  have w {x : Fin g → P} (v : E.1 ∘ x = 0) : QuotientGroup.mk' (LevelSubgroupAt e j) ∘ x = 1 := funext fun i => (QuotientGroup.eq_one_iff _).2 (ker_le_levelSubgroup j (toAdd.injective ((k _).trans (congrFun v i))))
  have := (s.2.2 (P ⧸ LevelSubgroupAt e j) (fun q => QuotientGroup.induction_on q fun x => ⟨j, (QuotientGroup.eq_one_iff (x ^ p ^ j)).2 (pow_prime_pow_mem_levelSubgroup e j x)⟩) 1 1 (by simp [rel])).unique
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, w (congrArg Prod.fst o), w (congrArg Prod.snd o)⟩ ⟨(IsLocallyConstant.const 1 : IsLocallyConstant (1 : P →* _)), rfl, rfl⟩
  exact k d ▸ (mem_level_iff_pow_dvd₂ e j d).1 ((QuotientGroup.eq_one_iff d).1 (DFunLike.congr_fun this d))
end
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p}
theorem proPKernel_le_proPKernel_of_le_open (st : B.ST) {H O : Subgroup X.P} (h : IsOpen (H : Set X.P)) (o : IsOpen (O : Set X.P)) (l : ProPQuotientKernel p H ≤ O) : ProPQuotientKernel p H ≤ ProPQuotientKernel p O := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen h).isCompact
  have : Nonempty {A : Subgroup H // IsOpenNormalOfPrimePowerIndex p A} := ⟨⟨⊤, isOpen_univ, inferInstance, 0, by simp⟩⟩
  obtain ⟨A, a⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed ((o.preimage (continuous_subtype_val (p := (· ∈ H)))).isClosed_compl.isCompact) (fun A : {A : Subgroup H // IsOpenNormalOfPrimePowerIndex p A} => (A.1 : Set H)) (fun A => A.1.isClosed_of_isOpen A.2.1)
    (Set.eq_empty_of_forall_notMem fun d m => m.1 (l ⟨d, Subgroup.mem_sInf.2 fun A n => Set.mem_iInter.1 m.2 ⟨A, n⟩, rfl⟩)) fun ⟨A, a, _, e, k⟩ ⟨B, b, _, f, n⟩ =>
      ⟨⟨A ⊓ B, a.inter b, inferInstance, ((Nat.dvd_prime_pow hp.out).1 (show _ ∣ p ^ (e + f) by
        rw [pow_add, ← k, ← n, ← Subgroup.relIndex_mul_index (inf_le_right : A ⊓ B ≤ B), Subgroup.inf_relIndex_right]
        exact mul_dvd_mul_right (A.relIndex_dvd_index_of_normal B) _)).imp fun _ o => o.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩
  refine ((st p X ⟨H, h⟩).2.1 ⟨A.1.map H.subtype, h.isOpenMap_subtype_val _ A.2.1⟩ (Subgroup.map_subtype_le A.1) ?_).ge.trans (proPKernel_mono ?_)
  · exact (congrArg (IsOpenNormalOfPrimePowerIndex p) (Subgroup.comap_map_eq_self_of_injective H.subtype_injective A.1)).mpr A.2
  · rintro _ ⟨d, m, rfl⟩
    exact by_contra fun n => a.le ⟨n, m⟩
theorem fr_in {s d : X.P} (m : d ∈ X.TowerInertiaSet X.v) : s⁻¹ * d * s ∈ X.TowerInertiaSet (cv X s) := fun a h => by
  rw [conjValuation_apply, map_sub, ← towerAction_mul_apply, mul_assoc, mul_inv_cancel_left, towerAction_mul_apply]
  exact m _ h
theorem decomposition_stabilises_inertia {N θ c} (t : X.IsTameGenerator N θ c) : StabilisesSubgroupJointly c X.towerDecompositionSubgroup X.towerInertiaSubgroup := fun d m => ⟨fun a h => by
  have u (x) (o : X.v x < 1) : X.v (θ x) < 1 := by rw [← sub_add_cancel (θ x) x]; exact (X.gd.1 _ _).trans_lt (max_lt ((t.2 x).1 o.le) o)
  obtain ⟨b, rfl⟩ := θ.surjective a
  rw [← RingAut.mul_apply, ← t.1.2.2.1, RingAut.mul_apply, ← map_sub]
  refine u _ (m b (le_of_not_gt fun o => ?_))
  have := u b⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ o)
  rw [map_inv₀, map_inv₀, inv_lt_one₀ (X.v.pos ((map_ne_zero _).2 fun e => by simp [e, not_lt.2 zero_le_one] at o))] at this
  exact h.not_gt this, fun s o a h => by
    have := fr_in (s := s⁻¹) m a ((inv_mem o a).trans_le h)
    rwa [conjValuation_apply, inv_mem o, inv_inv] at this⟩
theorem decomposition_onto_inf_ker {c z n k} {τ : X.P →* Multiplicative ℤ_[p]} {O N S : Subgroup X.P} [O.Normal] (ce : T1.G.IsCellAtLevel c τ (X.TowerInertiaSet X.v) z n k O N) (sd : T1.G.HasCyclotomicKilledTower c τ (X.TowerInertiaSet X.v) n k O N S) (h : SetSubgroupPairCondition (X.DecompositionSet₂ X.v) τ.ker ⊤) : SetSubgroupPairCondition (X.DecompositionSet₂ X.v) (S ⊓ τ.ker) ⊤ := ⟨le_top, fun u _ => by
  obtain ⟨d, a, b⟩ := h.2 u trivial
  obtain ⟨s, e, o, f, i⟩ := (Subgroup.mul_normal S O).le (sd.2.2.1.ge (ker_le_levelSubgroup k b))
  obtain ⟨x, j, v⟩ := sd.2.2.2.1.2 o f
  obtain ⟨y, q, r⟩ := ce.2.2.2.2.1.2 x j
  refine ⟨y * d, X.towerDecompositionSubgroup.mul_mem (X.mem_decompositionSet_of_mem_inertia q) a, ?_⟩
  rw [mul_inv_rev, ← mul_assoc]
  exact ⟨i ▸ by simpa [mul_assoc] using mul_mem e (mul_mem v.1 (sd.1 r)), mul_mem b (((τ.ker).mul_mem_cancel_left j.2).1 (ce.2.2.2.1 r))⟩⟩
theorem fr_of (st : B.ST) (sm : H.InertiaFieldSmooth) (_ : T1.G.PP) (tg : InertiaProPTameLayersGood) (su : H.SU) (jg : T1.G.CommonLatticeForCells) (is : DivisionMakesLatticeIsotropic) : FrameStatement := by
  intro p hp X ζ hz N₁ θ c _ th _ K N₀ J V W₀ A _ τ m z l k n a O S N Λ i₀ ε ε0 kk kp hJ fm nw li lh rk ln h
  obtain ⟨y, gy⟩ := mk_g1 (X := X)
  obtain ⟨I, hI, cI, pI, -⟩ := sm p X _ y gy
  obtain rfl : I = X.towerInertiaSubgroup := SetLike.coe_injective hI
  obtain rfl : J = X.towerInertiaSubgroup ⊓ K := SetLike.coe_injective hJ
  choose lt nt tc ka lp lq sy using h
  have ce i := (sy i).2.2.2.2.2.2.2.1
  have sd i := (sy i).2.2.2.2.2.2.2.2
  have on i : (O i).toSubgroup.Normal := ⟨fun d m s => ((sy i).2.1 d m).2 s trivial⟩
  have vn : V.toSubgroup.Normal := ⟨fun d m s => (fm.1.2.2.1 d m).2 s trivial⟩
  have pV : ¬ p ∣ V.toSubgroup.index := Subgroup.relIndex_top_right V.toSubgroup ▸ fm.1.2.2.2.2
  have dn : SetSubgroupPairCondition (X.DecompositionSet₂ X.v) N₀ ⊤ := ⟨le_top, fun u _ => by
    obtain ⟨d, a, b⟩ := ((tg p X).2 ⟨V, vn⟩ pV).2 u
    obtain ⟨x, j, v⟩ := fm.2.2.2.2.2 _ b
    exact ⟨x * d, X.towerDecompositionSubgroup.mul_mem (X.mem_decompositionSet_of_mem_inertia j.1) a, by rwa [mul_inv_rev, ← mul_assoc]⟩⟩
  have cp i : (l i).Coprime (p * n) := (lp i).coprime_iff_not_dvd.2 (lq i)
  have ol i := isOpen_level₃ (lt i).1
  have nv : N₀ ≤ (W₀ ⊓ V).toSubgroup := le_inf nw fm.2.2.1.2.2.1
  obtain ⟨S', U', g, Λ', ts, os, la, ij, gI, kn, cl⟩ := jg p X c _ _ K N₀ V (W₀ ⊓ V) A τ z n k (fun i => O i ⊓ ⟨_, ol i (k i)⟩) S N a cI pI (decomposition_stabilises_inertia th) kk.2.1 kk.2.2.1 kp fm nv inf_le_right fun i =>
    have ⟨_, _, _, _, zd, zt, zv, _⟩ := sy i
    ⟨(lt i).1, nt i, tc i, ka i, ⟨zd, mem_proPKernel_of_tendsto_pow_of_coprime zt (cp i).coprime_mul_right_right (zv ⟨V, vn⟩ pV)⟩, fun j ne u => by
      have t : Tendsto (fun r => (u * z i * u⁻¹) ^ l i ^ r) atTop (𝓝 1) := by simpa [conj_pow] using (zt.const_mul u).mul_const u⁻¹
      have w r := mem_open_of_tendsto_pow_of_coprime_pow_mem t (ol j r) ((cp i).coprime_mul_right_right.pow_right r) (pow_prime_pow_mem_levelSubgroup _ r _)
      obtain ⟨r, dv, -⟩ := (sy j).2.2.2.1
      exact (ce j).2.2.1.2.1 (mem_proPKernel_of_tendsto_pow_of_coprime t (cp i).coprime_mul_right_right ⟨mem_open_of_tendsto_pow_of_coprime_pow_mem t (O j).isOpen (((((Nat.coprime_primes (lp i) (lp j)).2 (li.ne ne.symm)).mul_right (cp i).coprime_mul_left_right).pow_right r).coprime_dvd_right dv)
        ((O j).toSubgroup.pow_relIndex_mem (w 1)), w _⟩), ce i, sd i⟩
  have nw' i : N i ≤ ((S i).toSubgroup ⊓ ((O i).toSubgroup ⊓ LevelSubgroupAt (τ i) (k i))) ⊓ LevelSubgroupAt (τ i) a := le_inf (le_inf (sd i).1 (ce i).2.2.1.2.2.1) ((ce i).2.2.2.1.trans (ker_le_levelSubgroup a))
  have uw := (cl _ 1 (.inl ⟨rfl, nv, continuous_const, fun _ _ => rfl⟩)).1
  have uo i := (cl _ 1 (.inr ⟨i, rfl, nw' i, continuous_const, fun _ _ => rfl⟩)).1
  have c1 {W : Subgroup X.P} (e : W →* Multiplicative ℤ_[p]) (w : W₀.toSubgroup ≤ W) (ke : ClassKillsSubgroup N₀ e) : (fun d : U'.toSubgroup => (e ⟨d, w (uw d.2).1⟩).toAdd) ∈ Λ' :=
    (cl _ (e.comp (Subgroup.inclusion (inf_le_left.trans w))) (.inl ⟨rfl, nv, ke.2.1.comp (continuous_inclusion fun _ o => w o.1), fun d => ke.2.2 ⟨d, w d.2.1⟩⟩)).2
  have : CompactSpace U'.toSubgroup := isCompact_iff_compactSpace.1 U'.isClosed.isCompact
  obtain ⟨_, _, sf⟩ := X.sq.2 U' p hp.out
  have := fr_fin sf (Λ := Λ') fun E o => Submodule.subset_span ⟨(la E o).1, (la E o).2.1⟩
  obtain ⟨S'', -, U, uu, g', gJ, N', fm', kn', nt', cl'⟩ := is p X ζ hz (MulAut.conj g * c) (X.towerInertiaSubgroup ⊓ K) S' U' Λ' (τ i₀) ε ε0 (cI.inter kk.2.1) Set.inter_subset_left
    (fun d m => ⟨⟨(decomposition_stabilises_inertia th _ (decomposition_stabilises_inertia th d m.1).1).2 g (X.mem_decompositionSet_of_mem_inertia gI), (kp _ (kp d m.2).1).2 g trivial⟩, fun s o => by simpa [show s = 1 from o] using m⟩) ts os la ij
    (rk.trans (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.funLeft _ _ fun d : U'.toSubgroup => ⟨d, trivial⟩).restrict fun E o => by
      obtain ⟨e, b, k⟩ := exists_continuous_monoidHom_toAdd_apply_eq (lh o)
      exact (funext k : _ = E) ▸ c1 e le_top ⟨le_top, b, fun d m => toAdd.injective ((k d).trans (ln E o d m))⟩) ((injective_iff_map_eq_zero _).2 fun E o => Subtype.ext (funext fun d => by
        obtain ⟨e, -, k⟩ := exists_continuous_monoidHom_toAdd_apply_eq (lh E.2)
        obtain ⟨r, r0, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.relIndex_top_right U'.toSubgroup ▸ B.relIndex_ne_zero_of_isOpen₂ U'.isOpen ⊤) d.1
        simpa [k, r0.ne'] using (k (d ^ r)).trans (congrFun (congrArg Subtype.val o) ⟨_, w⟩))))) (fun d => by simp [tc])
    (c1 ((τ i₀).comp (⊤ : Subgroup _).subtype) le_top ⟨le_top, (lt i₀).1.comp continuous_subtype_val, fun d m => nt i₀ m⟩)
  have oi {O : A → OpenSubgroup X.P} : IsOpen ((V.toSubgroup ⊓ ⨅ i, (O i).toSubgroup : Subgroup _) : Set X.P) := by rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact V.isOpen.inter (isOpen_iInter_of_finite fun i => (O i).isOpen)
  have kH : ProPQuotientKernel p (V.toSubgroup ⊓ ⨅ i, (O i).toSubgroup) ≤ N' := (proPKernel_le_proPKernel_of_le_open st oi U'.isOpen ((proPKernel_le_proPKernel_of_le_open st oi oi (le_inf ((Subgroup.map_subtype_le _).trans inf_le_left) (le_iInf fun i => le_inf
    ((Subgroup.map_subtype_le _).trans (inf_le_right.trans (iInf_le _ i))) ((proPKernel_mono inf_le_left).trans (fm.2.2.1.2.1.trans ((nt i).trans (ker_le_levelSubgroup _))))))).trans kn)).trans kn'
  have fq := fm'.2.2.1
  refine ⟨g' * g, X.towerInertiaSubgroup.mul_mem gJ.1 gI, S'', U, N', by rwa [map_mul, mul_assoc], fun d m => (uw (uu m)).2, kH, nt', ⟨fq.2.1, fq.2.2.1, ⟨fun d m s => (fq.2.2.2.1 d m).2 s s.2⟩, fq.2.2.2.2.1, fun s => ⟨⟨fq.2.2.1, fun u m => ?_⟩,
    (exists_element_for_conjugate_value s.1).elim fun y o => su p X _ y ⟨_, oi⟩ U o ⟨fun d m s => ⟨vn.1 d m.1 s, Subgroup.mem_iInf.2 fun i => (on i).1 d (Subgroup.mem_iInf.1 m.2 i) s⟩⟩ (kH.trans fq.2.2.1)
      fun d m => ⟨(uw (uu m)).2, Subgroup.mem_iInf.2 fun i => (uo i (uu m)).1.2.1⟩⟩⟩, fun ξ ρ r o => ?_⟩
  · obtain ⟨d, b, e⟩ := fm'.2.2.2.2.2 _ ((fm'.1.2.2.1 u m).2 s s.2)
    exact ⟨_, fr_in b.1, by simpa [mul_assoc] using (fm'.2.1 _ e).2 s⁻¹ (inv_mem s.2)⟩
  suffices ∃ (W : Subgroup X.P) (e : W →* Multiplicative ℤ_[p]) (w : U'.toSubgroup ≤ W), IsOpen (W : Set X.P) ∧ (fun d => (e (Subgroup.inclusion w d)).toAdd) ∈ Λ' ∧ ∀ s, cv X s ξ = X.v ξ ∧ IsLeadApproximation X.T (cv X s) X.D ζ e ξ ρ by
    obtain ⟨W, e, w, b, f, j⟩ := this
    exact (cl' (e.comp (Subgroup.inclusion w)) f).imp fun e' q => ⟨q.1, fun s => ⟨(j s).1, q.2 s ξ ρ r ((exists_element_for_conjugate_value s).elim fun _ o => leafData_restrict_open_subgroup hz b sm o U'.isOpen (fun d => ⟨w d.2, rfl⟩) (j s).2)⟩⟩
  obtain ⟨W, w, f, e, ke, ld⟩ | ⟨i, d, -, j, ja, ξ, dO, rfl, f, e, ke, ld⟩ := o
  · have b := mk_on dn le_rfl ke.1 le_top
    exact ⟨_, e, fun d m => w (uw m).1, W.isOpen, c1 e w ke, fun s => ⟨conjValuation_eq_of_mem_fixedField b f s, mk_lc b f ld s⟩⟩
  have ln r : (LevelSubgroupAt (τ i) r).Normal := Subgroup.normal_comap _
  have b := mk_on (decomposition_onto_inf_ker (ce i) (sd i) (mk_on dn le_rfl (nt i) le_top)) le_rfl (inf_le_inf_left _ (ker_le_levelSubgroup j)) le_top
  let W := ((S i).toSubgroup ⊓ ((O i).toSubgroup ⊓ LevelSubgroupAt (τ i) (k i))) ⊓ LevelSubgroupAt (τ i) a
  have oW : IsOpen (W : Set X.P) := ((S i).isOpen.inter ((O i).isOpen.inter (ol i _))).inter (ol i a)
  have w : W ≤ (S i).toSubgroup ⊓ LevelSubgroupAt (τ i) j := fun x m => ⟨m.1.1, (mem_level_iff_pow_dvd₂ _ _ _).2 ((pow_dvd_pow _ ja).trans ((mem_level_iff_pow_dvd₂ _ _ _).1 m.2))⟩
  have cj {d} (o : d ∈ LevelSubgroupAt (τ i) (k i)) (x : W) : d * x * d⁻¹ ∈ W := ⟨((sd i).2.1 _ x.2.1).2 d o, (ln a).1 _ x.2.2 d⟩
  let e' := e.comp (((MulAut.conj d⁻¹).toMonoidHom.comp W.subtype).codRestrict _ fun x => w (cj (inv_mem dO.2) x))
  have c' : Continuous e' := ke.2.1.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
  refine ⟨W, e', uo i, oW, (cl W e' (.inr ⟨i, rfl, nw' i, c', fun x m => ke.2.2 _ (((ce i).2.1 _ m).2 _ (inv_mem dO.2))⟩)).2, fun s => ⟨?_, leafData_conj_action (e := e.comp (Subgroup.inclusion w)) c' (fun x => ⟨cj dO.2 x, congrArg e (Subtype.ext (by simp [mul_assoc]))⟩) ?_⟩⟩
  · rw [conjValuation_apply, ← towerAction_mul_apply, ← conjValuation_apply, ← conjValuation_apply, conjValuation_eq_of_mem_fixedField b f, conjValuation_eq_of_mem_fixedField b f]
  rw [show H.comapRingAut (cv X s) (X.T.af d) = cv X (s * d) from AbsoluteValue.ext fun x => congrArg X.v (towerAction_mul_apply s d x).symm]
  exact (exists_element_for_conjugate_value (s * d)).elim fun _ o => leafData_restrict_open_subgroup hz ((S i).isOpen.inter (ol i j)) sm o oW (fun x => ⟨w x.2, rfl⟩) (mk_lc b f ld _)
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
