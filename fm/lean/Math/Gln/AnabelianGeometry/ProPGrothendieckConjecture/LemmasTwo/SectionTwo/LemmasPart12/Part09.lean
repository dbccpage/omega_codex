import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E}
variable {ι : Ω →+* Qb p} {h : ℕ} {O Q : Subgroup P} {l : O →* PadicCoordinateGroup p h} [Pf P] [Pf E]
theorem k2_most (pg : S.FewTwistsHaveMap) (cl : Continuous l) (le : Q ≤ O) {J : Finset P} (hJ : (Q : Set P) = closure (Subgroup.closure (J : Set P))) {i} (hl : ∀ y : O, y.1 ∈ Q → (l y).toAdd i = 0)
    {𝓤 : ℕ → Ultrafilter (S.BoundedHomSpace₂ p)} (sm : ∀ m, ∀ W ∈ 𝓝 1, ∀ᶠ Z in (𝓤 m : Filter (S.BoundedHomSpace₂ p)), Z.H ⊆ W) {H : ℕ → Subgroup E}
    (hH : ∀ m, ∀ s ∈ H m, ∀ ω : PadicCoordinateGroup p h →* ℂ_[p], ω ^ p ^ (m + 1) = 1 → s ∈ characterStabilizer₅ X ((ω.comp l).comp (Subgroup.inclusion le)))
    (lf : ∀ m, ∀ N ∈ 𝓝 (1 : E), ∀ᶠ σ in 𝓝 1, ∃ e ∈ H m, e ∈ N ∧ (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι) (τ : padicAbsGaloisGroup p) {e} (he : ∀ m, e ∈ H m) {ν : (Fin h → ℕ) → ℤ_[p]} {b c} (ij : injectiveOnLines p ν i b c)
    {θ : ℕ → ℂ_[p]} (pr : ∀ m, IsPrimitiveRoot (θ m) (p ^ (m + 1))) {𝓖} (cf : ExponentFilterCondition 𝓖) : ∀ᶠ z in 𝓖, ∀ ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _, (∀ j, ω (ofAdd (Pi.single j 1)) = θ z.1 ^ (b j + p ^ c * z.2 j)) → ∀ N ∈ 𝓝 (1 : E),
      ∀ᶠ Z in (𝓤 z.1 : Filter (S.BoundedHomSpace₂ p)), NoTripleEquivariantMap X (θ z.1) Z (crossedHomKernelRestrictions ((ω.comp l).comp (Subgroup.inclusion le)) (θ z.1) ∅) (insert (τ, e, θ z.1 ^ (2 * ν fun j => b j + p ^ c * z.2 j).appr (z.1 + 1))
        {w | w.1 ∈ Z.H ∧ w.2.1 ∈ H z.1 ∧ w.2.1 ∈ N ∧ (w.2.1, w.1) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ w.2.2 = 1}) := by
  refine cf.2 _ i (2 * J.card) fun t A a => (k2_sep (fun s => 2 * ν fun j => b j + p ^ c * update t i s j) (fun s s' u => ij t (mul_left_cancel₀ two_ne_zero u)) A).mono fun m k => ?_
  by_contra n
  simp only [not_exists, not_and, not_forall, exists_prop, ← Ultrafilter.eventually_not] at n
  choose! ω c1 v N w o using n
  obtain ⟨s₀, m₀⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt a)
  have q : ∀ s ∈ A, ((ω s).comp l).comp (Subgroup.inclusion le) = ((ω s₀).comp l).comp (Subgroup.inclusion le) := fun s u => MonoidHom.ext fun y => by
    change ω s (l _) = ω s₀ (l _)
    rw [k2_val (pr m) (c1 s u) (v s u), k2_val (pr m) (c1 s₀ m₀) (v s₀ m₀), k2_lin, k2_lin, hl _ y.2, mul_zero, mul_zero]
  obtain ⟨Z, z1, z2⟩ := (((eventually_all_finset A).2 o).and (sm m _ (lf m _ ((biInter_finset_mem A).2 w)))).exists
  have d := k2_ord (pr m) (c1 s₀ m₀) (v s₀ m₀)
  refine a.not_ge (k2_cnt pg (pr m) ((IsLocallyConstant.continuous (c1 s₀ m₀)).comp (cl.comp (continuous_subtype_val.subtype_mk _))) hJ Z τ (hH m e (he m) _ d) A
    (fun s => θ m ^ (2 * ν fun j => b j + p ^ c * update t i s j).appr (m + 1)) (fun s => by rw [← pow_mul, mul_comm, pow_mul, (pr m).pow_eq_one, one_pow]) (fun s u s' u' x => k s u s' u' ((k2_eq (pr m) _ _).1 x))
    (fun s => {w | w.1 ∈ Z.H ∧ w.2.1 ∈ H m ∧ w.2.1 ∈ N s ∧ (w.2.1, w.1) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ w.2.2 = 1}) (fun σ u => ?_) fun s u => ?_)
  · obtain ⟨e', e1, e2, e3⟩ := z2 u
    exact ⟨e', hH m e' e1 _ d, fun s x => ⟨u, e1, Set.mem_iInter₂.1 e2 s x, e3, rfl⟩⟩
  · rw [← q s u]
    exact z1 s u
end
theorem linePreservedNearOne_of (_ : ShrinkingClaim) (pg : S.FewTwistsHaveMap) (nx : S.TwoPieceStatement) (kn : TwistInjectiveOnLines) (k1 : K1) : LinePreservedNearOne := by
  intro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hg ι Y h O l R a fr lx F _ _ _ u r fd
  obtain ⟨oO, cl, dO, lc⟩ := fr.op
  have le := fun k => (fr.pc k).1
  choose J hJ using fun k => (fr.pc k).2.1
  choose i hi hl using fun k => (fr.pc k).2.2.1
  have pc : ∀ k, ∀ᶠ σ in 𝓝 1, ∃ e ∈ k2N X (Set.range Y.i) ⊓ k2N X (R k), (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι := fun k => (fr.pc k).2.2.2.mono fun σ ⟨e, b⟩ => ⟨e, b.2.2, b.1⟩
  have w := eventually_all.2 pc
  obtain ⟨U₀, u1, u2, u3⟩ := k2_u0 (X := X) (ι := ι) w
  obtain ⟨σ, ⟨⟨e, e1, e2, e3⟩, s1, s2, m₀, w₀, c₀, s3, s4⟩, ⟨k2, wσ⟩, u4⟩ := (fr.ku.and_eventually (((k1 p g n K Ω P E X p2 hg ι Y lx F u r fd O oO dO).and w).and u3)).exists
  obtain ⟨κ, α, β, κ1, κ2, κ3, k3⟩ := k2 e e1 e2 s1 s2
  clear k1 k2
  choose ε ε1 ε2 using wσ
  have sq : ∀ s, (s, σ) ∈ PairsOverPlace X.π.toMonoidHom ι → (s ^ 2, σ ^ 2) ∈ PairsOverPlace X.π.toMonoidHom ι := fun s b => (pairsOverEmbedding X.π.toMonoidHom ι).pow_mem (x := (s, σ)) b 2
  have e4 : ActionSetCondition X (e ^ 2) (Set.range Y.i) := (k2N X _).pow_mem e2 2
  choose δ hδ using fun k => k2_rel Y (sq _ e1) (sq _ (ε2 k)) e4 ((k2N X _).pow_mem (ε1 k).1 2)
  let ρ : Y.D →* O := Y.i.toMonoidHom.codRestrict O fun d => dO ⟨d, rfl⟩
  have hx : ∀ k, ∃ x : ℤ_[p] × ℤ_[p], ∀ j, (l (ρ (δ k))).toAdd j = x.1 * a 0 j + x.2 * a 1 j := fun k => (k2_ab Y (l.comp ρ) (cl.comp (Y.i.continuous.subtype_mk _)) (δ k)).imp fun x b j => by
    refine (congrFun b j).symm.trans ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, lc 0 (ρ (Y.c 0)) rfl, lc 1 (ρ (Y.c 1)) rfl]
    rfl
  choose x hx using hx
  obtain ⟨η, hη⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 p2))).exists_right_inv
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 2 → ℤ → ℤ → ℤ_[p], ∀ k a b, ν k a b = a * κ (a / (a + b)) + b * κ (b / (a + b)) + a * (α - (x k).1 * η) + b * (β - (x k).2 * η) := ⟨_, fun _ _ _ => rfl⟩
  have κ4 : ∃ y ≠ 0, κ y ≠ 0 := ⟨c₀, fun o => s4 (by rw [pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.1 (s3.trans (Rat.cast_eq_zero.2 (Rat.cast_eq_zero.1 o))), map_zero]), κ3 m₀ w₀ c₀ s3 s4⟩
  have ev : ∀ᶠ v in atTop, ∀ k, padicArrayCondition p (ν k) v ∧ padicArrayCondition p (fun a b => ν k b a) v := eventually_all.2 fun k => (kn p κ _ _ _ p2 κ1 κ2 κ4 (hν k)).and
    (kn p κ (β - (x k).2 * η) (α - (x k).1 * η) (fun a b => ν k b a) p2 κ1 κ2 κ4 fun a b => by rw [hν, add_comm (b : ℚ_[p]) a]; ring)
  obtain ⟨U, hU⟩ : ∃ U : ℕ → OpenSubgroup E, ∀ m s, s ∈ U m ↔ s ∈ U₀ ∧ ∀ ω : PadicCoordinateGroup p h →* ℂ_[p], ω ^ p ^ (m + 1) = 1 → s ∈ characterStabilizer₅ X (ω.comp l) :=
    ⟨fun m => U₀ ⊓ ⟨⨅ (ω : PadicCoordinateGroup p h →* ℂ_[p]) (_ : ω ^ p ^ (m + 1) = 1), characterStabilizer₅ X (ω.comp l), Subgroup.isOpen_of_mem_nhds _ ((k2_u1 (X := X) oO cl (m + 1)).mono fun s b => Subgroup.mem_iInf.2 fun ω => Subgroup.mem_iInf.2 (b ω))⟩,
      fun m s => and_congr_right fun _ => Subgroup.mem_iInf.trans (forall_congr' fun _ => Subgroup.mem_iInf)⟩
  have v1 : ∀ m, e ∈ U m := fun m => (hU _ _).2 ⟨u4 e e1, fun ω _ => ⟨e3.1, fun y z b => congrArg ω (e3.2 y z b)⟩⟩
  have v2 : ∀ m d, X.j (Y.i d) ∈ U m := fun m d => (hU _ _).2 ⟨u1 _, fun ω _ => geometric_mem_characterStabilizer X (ρ d)⟩
  obtain ⟨𝓕, f1, f2⟩ := k3 U fun m => ⟨v1 m, v2 m⟩
  clear k3
  choose 𝓤 h𝓤 using fun m => @Ultrafilter.exists_le _ (𝓕 m) (f1 m).1
  have sm := fun m W b => ((f1 m).2 W b).filter_mono (h𝓤 m)
  let H : Fin 2 → ℕ → Subgroup E := fun k m => (U m).toSubgroup ⊓ (k2N X (Set.range Y.i) ⊓ k2N X (R k))
  have hH : ∀ k m, ∀ s ∈ H k m, ∀ ω : PadicCoordinateGroup p h →* ℂ_[p], ω ^ p ^ (m + 1) = 1 → s ∈ characterStabilizer₅ X ((ω.comp l).comp (Subgroup.inclusion (le k))) := fun k m s b ω o => k2_res (((hU m s).1 b.1).2 ω o) _ b.2.2
  have lf : ∀ k m, ∀ N ∈ 𝓝 (1 : E), ∀ᶠ σ in 𝓝 1, ∃ e ∈ H k m, e ∈ N ∧ (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι := fun k m N b =>
    (k2_lift ((isClosed_k2N (isCompact_range Y.i.continuous).isClosed).inter (isClosed_k2N (hJ k ▸ isClosed_closure))) (pc k) (inter_mem b (U m).mem_nhds_one)).mono fun σ ⟨s, t1, t2, t3⟩ => ⟨s, ⟨t2.2, t1⟩, t2.1, t3⟩
  have he : ∀ k m, ε k ^ 2 ∈ H k m := fun k m => ⟨((U m).toSubgroup.mul_mem_cancel_right (v2 m (δ k))).1 (hδ k ▸ (U m).toSubgroup.pow_mem (v1 m) 2), pow_mem (ε1 k) 2⟩
  refine ev.mono fun v kv e₀ c bl vc => (k2_two kv hi bl vc).imp fun t ht => (ht.and (eventually_gt_atTop v)).mono fun c' ⟨ij, vc'⟩ t' => ?_
  have bl' := isBelyiFunction_add_pow_mul (isBelyiFunction_add_pow_mul bl vc t) vc' t'
  replace ij := ij t'
  generalize (fun j => e₀ j + p ^ c * t j + p ^ c' * t' j) = b at bl' ij ⊢
  intro θ 𝓖 pr cf
  have bz := fun τ => not_dvd_and_emultiplicity_add_eq_of_bl (isBelyiFunction_add_pow_mul bl' vc' τ)
  choose M hM using fun τ : Fin h → ℕ => eventually_atTop.1 (f2 _ (k2S (a 1) fun j => b j + p ^ c' * τ j) (bz τ).1 (fun o => (bz τ).2.1 (o ▸ dvd_zero _)) fun o => by simpa [o] using (bz τ).2.2)
  have E1 : ∀ᶠ z in 𝓖, M z.2 ≤ z.1 := cf.2 _ (i 0) 0 fun τ A o => (Finset.card_pos.1 o).elim fun s m => (eventually_ge_atTop (M (update τ (i 0) s))).mono fun _ q => ⟨s, m, q⟩
  refine ((E1.and (k2_wall fr.sp b c' θ 𝓖 pr cf)).and (eventually_all.2 fun k => k2_most pg cl (le k) (hJ k) (hl k) sm (hH k) (lf k) (σ ^ 2) (he k) (ij k) pr cf)).mono ?_
  rintro ⟨m, τ⟩ ⟨⟨z1, z2⟩, z3⟩ ω cω vω
  have d := k2_ord (pr m) cω vω
  have hz := (z2 ω cω vω).1
  have vl := k2_val (pr m) cω vω
  have gd : ∀ s ∈ U m, s ∈ characterStabilizer₅ X (ω.comp l) := fun s q => ((hU m s).1 q).2 ω d
  have va : ∀ (k : Fin 2) (y : O), y = Y.i (Y.c k.castSucc) → ω (l y) = θ m ^ k2S (a k) fun j => b j + p ^ c' * τ j := fun k y q => by
    rw [vl, k2_tw (pr m), lc k y q]
    simp [k2S]
  have lω : IsLocallyConstant (ω.comp l) := IsLocallyConstant.comp_continuous (g := ω) (f := l) cω cl
  obtain ⟨N, n1, n2⟩ := hM τ m z1 (θ m) (ω.comp l) (⋃ k, R k) (pr m) lω (MonoidHom.ext fun y => DFunLike.congr_fun d (l y)) (fun y => ⟨va 0 y, va 1 y⟩) gd hz fun z a1 a2 a3 =>
    k2_line Y lω.continuous dO (fun o => (bz τ).1 ((dvd_pow_self _ m.succ_ne_zero).trans (by exact_mod_cast ((pr m).zpow_eq_one_iff_dvd _).1 ((va 0 _ rfl).symm.trans o)))) hz (gd _ a2) fun y y' q o => by
      obtain ⟨k, o⟩ := Set.mem_iUnion.1 o
      obtain ⟨s, t1, t2⟩ := u2 z a1 ((hU m _).1 a2).1 k
      exact (exists_leaf_conj_mem_of_normalizes Y a1 t2 a3 t1.1 t1.2 q o).imp fun _ o => Set.mem_iUnion.2 ⟨k, o⟩
  obtain ⟨Z, ⟨y1, y2⟩, y3⟩ := (((n2.filter_mono (h𝓤 m)).and (eventually_all.2 fun k => z3 k ω cω vω N n1)).and (sm m _ (eventually_all.2 fun k => lf k m _ univ_mem))).exists
  refine y1 ?_
  rw [eq_crossedHomKernelRestrictions_union]
  refine k2_join nx ((pr m).ne_zero (pow_ne_zero _ hp.out.ne_zero)) le (fun f q o y o' => (hz ⟨q.1, ?_⟩).2 y (.inl y.2) o') Z (fun k => ?_) (fun k => ?_) y2
  · rintro y ((s | s) | s)
    exacts [q.2 y (.inl s), (Set.mem_iUnion.1 s).elim fun k s => o k y s, q.2 y (.inr s)]
  · rintro z (rfl | ⟨a1, -, a2, a3, -⟩)
    · exact ⟨_, hH k m _ (he k m) ω d, ρ (δ k), hδ k⟩
    · obtain ⟨s, t1, -, t2⟩ := y3 a1 k
      obtain ⟨q, hq⟩ := k2_rel Y a2 t2 a3 t1.2.1
      exact ⟨s, hH k m s t1 ω d, ρ q, hq⟩
  · rintro z (rfl | ⟨a1, a2, a3, a4, a5⟩)
    · refine ⟨hH k m _ (he k m) ω d, _, .inl rfl, rfl, gd _ (pow_mem (v1 m) 2), normalizes_union_cuspGroups _ e4, pow_mem (mem_adjoin_simple_self _ _) _, ρ (δ k), hδ k, ?_⟩
      refine Eq.trans ?_ (congrArg (· * _) (vl (l (ρ (δ k)))).symm)
      refine Eq.trans (congrArg (fun y : ℤ_[p] => θ m ^ y.appr (m + 1)) ?_) (k2_add (pr m) _ _)
      have sm : ∑ j, ((b j + p ^ c' * τ j : ℕ) : ℤ_[p]) * (l (ρ (δ k))).toAdd j = (x k).1 * (k2S (a 0) fun j => b j + p ^ c' * τ j : ℤ) + (x k).2 * (k2S (a 1) fun j => b j + p ^ c' * τ j : ℤ) := by
        simp only [k2S, hx, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [sm, hν]
      push_cast at hη
      linear_combination ((x k).1 * (k2S (a 0) fun j => b j + p ^ c' * τ j : ℤ) + (x k).2 * (k2S (a 1) fun j => b j + p ^ c' * τ j : ℤ)) * hη
    · exact ⟨hH k m _ a2 ω d, z, .inr ⟨a1, a3, a4, a2.2.1, a5⟩, rfl, gd _ a2.1, normalizes_union_cuspGroups _ a2.2.1, a5 ▸ one_mem _, 1, by simp, by simp⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
