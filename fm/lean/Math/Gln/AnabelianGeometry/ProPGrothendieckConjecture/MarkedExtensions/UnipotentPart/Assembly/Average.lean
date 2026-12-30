import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.Minimum

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module Submodule LinearMap
theorem coboundary_of_coboundary_on_finiteIndex {G K V : Type} [Group G] [Field K] [CharZero K] [AddCommGroup V] [Module K V] (ρ : G →* End K V) (c : G → V) (cc : ∀ x y, c (x * y) = c x + ρ x (c y))
    (H : Subgroup G) [Finite (G ⧸ H)] (v : V) (h : ∀ x ∈ H, c x = ρ x v - v) : ∃ v, ∀ x, c x = ρ x v - v := by
  have := Fintype.ofFinite (G ⧸ H)
  let d : G ⧸ H → V := Quotient.lift (fun x => ρ x v - c x) fun x y e => by
    rw [← mul_inv_cancel_left x y, cc, h _ (QuotientGroup.leftRel_apply.1 e), map_mul ρ x, End.mul_apply, map_sub]; abel
  refine ⟨(Fintype.card (G ⧸ H) : K)⁻¹ • ∑ t, d t, fun x => ?_⟩
  rw [map_smul, ← smul_sub, eq_inv_smul_iff₀ (by simp), map_sum, ← Equiv.sum_comp (MulAction.toPerm x) d, ← Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
  change _ = ρ x (ρ t v - c t) - (ρ (x * t) v - c (x * t))
  rw [cc, map_mul, End.mul_apply, map_sub]; abel
theorem exists_eigenvector_mem_of_sSup_eq_top {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [Module.Finite K V] (f : End K V) (S : Set (Submodule K V)) (h : ∀ A ∈ S, ∀ v ∈ A, f v ∈ A) (t : sSup S = ⊤)
    {α} (e : f.HasEigenvalue α) : ∃ A ∈ S, ∃ v ∈ A, v ≠ 0 ∧ f v = α • v := by
  by_contra! c
  refine e.mem_spectrum ((isUnit_iff_range_eq_top _).2 (eq_top_iff.2 (t ▸ sSup_le fun A m v u => ?_)))
  exact ((injective_iff_surjective (f := (algebraMap K _ α - f).restrict (p := A) fun v u => sub_mem (smul_mem _ _ u) (h A m v u))).1 ((injective_iff_map_eq_zero _).2 fun v u =>
    Subtype.ext (not_not.1 fun z => c A m v v.2 z (sub_eq_zero.1 (congrArg Subtype.val u)).symm)) ⟨v, u⟩).elim fun y e => ⟨y, congrArg Subtype.val e⟩
theorem sq_eq_rpow_of_pow_sq_eq {a q w : ℝ} {k : ℕ} (hk : 0 < k) (q0 : 0 ≤ q) (h : (a ^ k) ^ 2 = (q ^ k) ^ w) : a ^ 2 = q ^ w :=
  (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 (by rw [pow_right_comm, h, Real.rpow_pow_comm q0])
theorem weightDataPullback_holds : WeightDataPullback := by
  intro p _ B _ _ _ W _ ⟨n1, _, c1, _, _, g1, cm, ⟨z, m⟩, ph, wt⟩ E _ _ _ π z0 hs
  refine ⟨n1.comap _, MonoidHom.normal_ker _, c1.preimage π.continuous, isClosed_singleton.preimage π.continuous, fun x h => show π x ∈ W.G from (show π x = 1 from h) ▸ one_mem _, fun x h => g1 h,
    fun x y => show π _ ∈ W.G by simpa using cm _ _, (hs z.1).elim fun x e => ⟨(x, z.2), show (π x, z.2) ∈ W.Ph by rw [e]; exact m⟩, fun x q m => (ph _ _ m).imp_right (And.imp_right (And.imp
      (fun h y => show (π _, q) ∈ W.Ph by simpa using h _) fun h k u => show (π _, _) ∈ W.Ph by simpa using h k u)), fun U V _ _ ρ s => ?_⟩
  obtain ⟨o, _, a, b⟩ := sh_iff.1 s
  have key : ∀ c, (pb W π).IsContinuousVanishingOnOpenFibre c → (∀ x y, c (x * y) = c x + ρ x (c y)) → ∃ (N : OpenNormalSubgroup E) (U' : Subgroup B) (σ : U' →* End _ V) (d : U' → V), W.IsSheafRepresentation σ ∧ W.IsContinuousVanishingOnOpenFibre d ∧
      (∀ x ∈ N.toSubgroup, π x ∈ U') ∧ (∀ y : U', ∃ x : U, x.1 ∈ N.toSubgroup ∧ π x = y) ∧ ∀ (x : U) (y : U'), x.1 ∈ N.toSubgroup → π x = y → σ y = ρ x ∧ d y = c x := fun c h cc => by
    obtain ⟨N, l, hN⟩ := exists_openNormalSubgroup_of_eventually_nhds_one₂ o (b.and h.2)
    have ex : ∀ y : N.toSubgroup.map π.toMonoidHom, ∃ x : U, x.1 ∈ N.toSubgroup ∧ π x = y := fun y => y.2.elim fun x u => ⟨⟨x, l u.1⟩, u⟩
    choose t t1 t2 using id ex
    have e : ∀ (x : U) y, x.1 ∈ N.toSubgroup → π x = y.1 → ρ (t y) = ρ x ∧ c (t y) = c x := fun x y m u => by
      have v : π (x.1⁻¹ * t y) = 1 := by rw [map_mul, map_inv, t2, u, inv_mul_cancel]
      have := hN _ (mul_mem (inv_mem m) (t1 y))
      rw [← mul_inv_cancel_left x (t y), map_mul, cc, show ρ (x⁻¹ * t y) = 1 from this.1 v, show c (x⁻¹ * t y) = 0 from this.2 v]; simp
    have := profinite_of_isClosed_subgroup _ N.isClosed
    have rc : Continuous (π.toMonoidHom.subgroupMap N.toSubgroup) := (π.continuous.comp continuous_subtype_val).subtype_mk _
    have q := rc.isClosedMap.isQuotientMap rc (π.toMonoidHom.subgroupMap_surjective N.toSubgroup)
    have oz : ∀ x : N.toSubgroup.map π.toMonoidHom, x.1 ∈ W.Z → ρ (t x) = ρ 1 ∧ c (t x) = c 1 := fun x u => e 1 x (one_mem _) ((map_one π).trans (z0.le u).symm)
    exact ⟨N, _, ⟨⟨fun y => ρ (t y), (oz 1 (one_mem _)).1.trans (map_one ρ)⟩, fun x y => (e (t x * t y) _ (mul_mem (t1 x) (t1 y)) ((map_mul π _ _).trans (by rw [t2, t2]; rfl))).1.trans (map_mul ρ _ _)⟩,
      fun y => c (t y), sh_iff.2 ⟨MonoidHom.isOpenMap_of_sigmaCompact π.toMonoidHom hs π.continuous _ N.isOpen, ‹_›, fun f => q.continuous_iff.2 ((a.co (continuous_inclusion l) f).congr fun x =>
        congrArg f (e ⟨x, l x.2⟩ _ x.2 rfl).1.symm), .of_forall fun x u => (oz x u).1.trans (map_one ρ)⟩, ⟨fun f => q.continuous_iff.2 ((IsWeaklyContinuous.co h.1 (continuous_inclusion l) f).congr fun x =>
        congrArg f (e ⟨x, l x.2⟩ _ x.2 rfl).2.symm), .of_forall fun x u => (oz x u).2.trans ((hN 1 (one_mem _)).2 (one_mem _))⟩, fun x m => ⟨x, m, rfl⟩, ex, e⟩
  obtain ⟨N, U', σ, _, sσ, -, l, -, e⟩ := key 0 ⟨weaklyContinuous_const 0, .of_forall fun _ _ => rfl⟩ (by simp)
  have := N.isNormal'
  refine ⟨fun r x u => ?_, fun ir => ?_, fun w lt h c c1 c2 => ?_⟩
  · obtain ⟨k, k0, m⟩ := exists_pos_pow_mem_openNormalSubgroup N x
    have := (wt _ _ σ sσ).1 r ⟨_, l _ m⟩ (pow_mem u k :)
    rw [(e (x ^ k) _ m rfl).1, map_pow] at this
    exact this.of_pow k0.ne'
  · rcases subsingleton_or_nontrivial V with _ | _
    · exact ⟨0, fun x q α m e => (e (Subsingleton.elim _ _)).elim⟩
    obtain ⟨A, st, a0, i⟩ := w_min σ
    refine ((wt _ _ _ (sh_s sσ A st)).2.1 i).imp fun w h x q α m u => ⟨_, rfl, ?_⟩
    obtain ⟨k, k0, n⟩ := exists_pos_pow_mem_openNormalSubgroup N x
    have cj : ∀ (y : U) v, ρ (x ^ k)⁻¹ (ρ y v) = ρ y (σ ⟨_, l _ (this.conj_mem _ n y⁻¹)⟩⁻¹ v) := fun y v => by
      rw [(e (y⁻¹ * x ^ k * y⁻¹⁻¹)⁻¹ _ (inv_mem (this.conj_mem _ n y⁻¹)) (map_inv π _)).1, ← End.mul_apply, ← map_mul, ← End.mul_apply, ← map_mul]; simp [mul_assoc]
    obtain ⟨_, ⟨y, rfl⟩, _, ⟨v, f, rfl⟩, z, u⟩ := exists_eigenvector_mem_of_sSup_eq_top (ρ (x ^ k)⁻¹) (Set.range fun y => A.map (ρ y)) (by rintro _ ⟨y, rfl⟩ _ ⟨v, f, rfl⟩; exact ⟨_, st _ f, (cj y v).symm⟩)
      ((ir _ fun x => iSup_le (f := fun y => A.map (ρ y)) (a := .comap (ρ x) (⨆ y, A.map (ρ y))) (by
        rintro y _ ⟨v, f, rfl⟩; exact mem_iSup_of_mem (p := fun y => A.map (ρ y)) (x * y) ⟨v, f, by simp⟩)).resolve_left fun c => a0 (eq_bot_iff.2 fun v f =>
          c.le (mem_iSup_of_mem (p := fun y => A.map (ρ y)) 1 ⟨v, f, by simp⟩))) (α := α ^ k) (by rw [← inv_pow, map_pow]; exact u.pow k)
    obtain ⟨q1, -, p1, p2⟩ := ph _ _ m
    obtain ⟨_, rfl, u⟩ := h ⟨_, l _ (this.conj_mem _ n y⁻¹)⟩ (q ^ k) (α ^ k) (by simpa using (ph _ _ (p2 k k0)).2.2.1 (π y)⁻¹) (w_ev (v := (⟨v, f⟩ : A))
      (fun c => z (by rw [show v = 0 from congrArg Subtype.val c, map_zero])) (Subtype.ext (((End.isUnit_iff _).1 ((Group.isUnit y).map ρ)).1 ((cj y v).symm.trans (u.trans (map_smul _ _ _).symm)))))
    exact sq_eq_rpow_of_pow_sq_eq k0 (zero_lt_one.trans q1).le (by rwa [map_pow, norm_pow] at u)
  · obtain ⟨N, U', σ, d, sσ, cd, l, ex, e⟩ := key c c1 c2
    obtain ⟨v, hv⟩ := (wt _ _ σ sσ).2.2 w lt (fun y q α m u => (ex y).elim fun x n => h x q α (show (π x, q) ∈ W.Ph from n.2 ▸ m)
      ((e x⁻¹ y⁻¹ (inv_mem n.1) ((map_inv π _).trans (congrArg _ n.2))).1 ▸ u)) d cd fun y y' => by
      obtain ⟨x, n, u⟩ := ex y
      obtain ⟨x', n', u'⟩ := ex y'
      rw [(e x y n u).1, (e x y n u).2, (e x' y' n' u').2, (e (x * x') _ (mul_mem n n') ((map_mul π _ _).trans (by rw [u, u']; rfl))).2, c2]
    have := finite_quotient_openNormalSubgroup N
    have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact (coboundary_of_coboundary_on_finiteIndex (ρ.comp ((pb W π).G.subgroupOf U).subtype) (c ∘ Subtype.val) (fun x y => c2 _ _) ((N.toSubgroup.subgroupOf U).subgroupOf _) v fun x n =>
      (e x ⟨_, l _ n⟩ n rfl).2.symm.trans ((hv ⟨_, l _ n⟩ x.2).trans (by rw [(e x _ n rfl).1]; rfl))).imp fun v h x u => h ⟨x, u⟩
theorem b0_of (l0 : L0) (bs : ExistsLargeSubgroupClass) (co : LayersAreCofinal) : B0 := by
  intro p _ g X W hp ax z0 hχ dn x q m O e l α rfl l1 h
  have ax' := weightDataPullback_holds p _ W hp ax _ X.M.π z0 X.M.surj
  obtain ⟨L, a, b, c⟩ := l0 p g X _ hp ax' rfl (congrArg (MonoidHom.comp · X.M.π.toMonoidHom) hχ) dn
  obtain ⟨T, t1, t2⟩ := bs p g X _ hp ax' rfl (congrArg (MonoidHom.comp · X.M.π.toMonoidHom) hχ) dn
  have em := (X.M.j.continuous.isClosedEmbedding X.M.inj).isInducing
  obtain ⟨S, s1, s2⟩ := (em.nhds_eq_comap 1 ▸ O.isOpen.mem_nhds O.one_mem : (O : Set X.F) ∈ (nhds (X.M.j 1)).comap X.M.j)
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_coset_subset_nhds s1
  have := N.isNormal'
  obtain ⟨L', p1, u⟩ := co p _ _ hp ax' L T t1 ⟨b, t2 L a c⟩ N.toOpenSubgroup
  choose i hi using fun y => (X.M.ex (L'.j y)).1 (L'.fib.1 y)
  have io : ∀ y, i y ∈ O := fun y => s2 (hN _ (by erw [map_one X.M.j, map_one]; exact ((QuotientGroup.eq_one_iff _).2 (hi y ▸ u y)).symm))
  refine p1 e q (fun y => (l ⟨_, io y⟩).toAdd) α m rfl ⟨l.continuous.comp ((em.continuous_iff.2 (L'.j.continuous.congr fun y => (hi y).symm)).subtype_mk _), fun y z => by
    rw [MonoidHom.one_apply, one_mul, ← toAdd_mul, ← map_mul]; exact congrArg (l ·) (Subtype.ext (X.M.inj (by simp [hi])))⟩ (fun c => l1 (DFunLike.ext _ _ fun y => ?_)) ?_
  · obtain ⟨M, hM⟩ := exists_openNormalSubgroup_coset_subset_nhds L'.fib.2
    have := M.isNormal'
    obtain ⟨k, k0, n⟩ := exists_pos_pow_mem_openNormalSubgroup M (X.M.j y)
    obtain ⟨z, e⟩ := hM _ ((map_one _).trans ((QuotientGroup.eq_one_iff _).2 n).symm) (pow_mem (Mx_proj_comp_j _ _) k)
    obtain ⟨t, c⟩ := mem_span_singleton.1 c
    have := congrFun c z
    rw [show (⟨_, io z⟩ : O) = y ^ k from Subtype.ext (X.M.inj (by simp [hi, e])), map_pow] at this
    simpa [k0.ne'] using this
  · convert Submodule.zero_mem _
    funext y
    obtain ⟨z, a, b⟩ := h ⟨_, io y⟩
    exact sub_eq_zero.2 ((congrArg (fun z => (l z).toAdd) (Subtype.ext (X.M.inj (by rw [a, hi, hi, L'.act])))).trans b)
end ProPGrothendieck.MarkedExtensions₂.B
