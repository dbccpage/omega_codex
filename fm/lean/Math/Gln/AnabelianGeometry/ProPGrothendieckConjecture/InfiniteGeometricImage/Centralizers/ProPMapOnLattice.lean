import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter MvPowerSeries ProPGrothendieck.IR Topology
open scoped MvPowerSeries.WithPiTopology Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_pow_apply_eq_add_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {A : Module.End R M} {r : R} (h : ∀ m, ∃ m', A m = m + r • m') (n : ℕ) (m m' : M) (e : A m = m + r • m') :
    ∃ w, (A ^ n) m = m + r • ((n : R) • m' + r • w) := by
  induction n generalizing m m' with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, a⟩ := ih m m' e
    obtain ⟨u, b⟩ := h m'
    obtain ⟨v, c⟩ := ih m' u b
    exact ⟨w + ((n : R) • u + r • v), by rw [pow_succ, Module.End.mul_apply, e, map_add, map_smul, a, c]; push_cast; module⟩
theorem exists_iterate_prime_pow_congr_on_lattice {Z : Type} {M : Submodule ℤ_[p] (Z → ℤ_[p])} (fg : M.FG) : ∃ c, ∀ κ : Z → Z, (∀ F ∈ M, F ∘ κ ∈ M) → (∀ F ∈ M, ∀ y, Tendsto (fun a => F (κ^[p ^ a] y)) atTop (𝓝 (F y))) →
    ∀ j m, ∀ F ∈ M, ∃ G ∈ M, F ∘ κ^[p ^ (c + j) * m] = F + (p : ℤ_[p]) ^ (j + 1) • G := by
  have := Module.Finite.iff_fg.2 fg
  let N : Submodule ℤ_[p] M := RingHom.ker (PadicInt.toZMod (p := p)) • ⊤
  have hN m : m ∈ N ↔ ∃ m', (p : ℤ_[p]) • m' = m := by
    simp only [N, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  have := Finite.of_injective _ (RingHom.kerLift_injective (PadicInt.toZMod (p := p)))
  have : N.toAddSubgroup.FiniteIndex := @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ (Submodule.finite_quotient_smul _ Module.Finite.fg_top)
  have : Finite (M ⧸ N) := Submodule.finite_quotient_smul _ Module.Finite.fg_top
  have o : IsOpen (N : Set M) := N.toAddSubgroup.isOpen_of_isClosed_of_finiteIndex (Submodule.isCompact_of_fg (IsNoetherian.noetherian N)).isClosed
  have : Finite (Module.End ℤ_[p] (M ⧸ N)) := .of_injective _ DFunLike.coe_injective
  refine ⟨Nat.card (Module.End ℤ_[p] (M ⧸ N)), fun κ s t => ?_⟩
  let T : Module.End ℤ_[p] M := (LinearMap.funLeft _ _ κ).restrict s
  have e n F : ((T ^ n) F).1 = F.1 ∘ κ^[n] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Function.iterate_succ, ← Function.comp_assoc, ← ih]; rfl
  let S : Module.End ℤ_[p] (M ⧸ N) := N.mapQ N T fun m a => by
    obtain ⟨m, rfl⟩ := (hN m).1 a
    exact (hN _).2 ⟨T m, (map_smul T _ m).symm⟩
  have q n F : (S ^ n) (N.mkQ F) = N.mkQ ((T ^ n) F) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
  obtain ⟨a, ha⟩ := (eventually_all (l := atTop) (p := fun q a => (S ^ p ^ a) q = q).2 (N.mkQ_surjective.forall.2 fun F => by
    have : Tendsto (fun a => (T ^ p ^ a) F) atTop (𝓝 F) := tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun y => (t F F.2 y).congr fun a => (congrFun (e _ F) y).symm)
    filter_upwards [(this.sub_const F).eventually (o.mem_nhds (by simp))] with a m
    exact (q _ F).trans ((Submodule.Quotient.eq N).2 m))).exists
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp.1).1 (orderOf_dvd_of_pow_eq_one (show S ^ p ^ a = 1 from LinearMap.ext ha))
  generalize hc : Nat.card (Module.End ℤ_[p] (M ⧸ N)) = c
  have hS : S ^ p ^ c = 1 := orderOf_dvd_iff_pow_eq_one.1 (hb ▸ pow_dvd_pow p ((Nat.lt_pow_self hp.1.one_lt).le.trans (hb.ge.trans (orderOf_le_card.trans hc.le))))
  have k j : ∀ F, ∃ G, (T ^ p ^ (c + j)) F = F + (p : ℤ_[p]) ^ (j + 1) • G := by
    induction j with
    | zero => exact fun F => ((hN _).1 ((Submodule.Quotient.eq N).1 ((q _ F).symm.trans (DFunLike.congr_fun hS _)))).imp fun G u => by simp [u]
    | succ j ih =>
      intro F
      obtain ⟨G, u⟩ := ih F
      obtain ⟨w, v⟩ := exists_pow_apply_eq_add_smul ih p F G u
      exact ⟨G + (p : ℤ_[p]) ^ j • w, by rw [← add_assoc, pow_succ, pow_mul, v]; module⟩
  intro j m F f
  obtain ⟨G, u⟩ := k j ⟨F, f⟩
  obtain ⟨w, v⟩ := exists_pow_apply_eq_add_smul (k j) m _ G u
  rw [← pow_mul] at v
  exact ⟨_, Subtype.prop _, (e _ ⟨F, f⟩).symm.trans (congrArg Subtype.val v)⟩
theorem exists_coeff_subst_eq_sum_low_degree {I : Type} [Finite I] {a : I → MvPowerSeries I ℤ_[p]} (h : ∀ i, constantCoeff (a i) = 0) {c : ℕ} {e : I →₀ ℕ} (l : e.degree < c) :
    ∃ b : (I →₀ ℕ) → ℤ_[p], ∀ f : MvPowerSeries I ℤ_[p], coeff e (subst a f) = ∑ d ∈ (Finsupp.finite_of_degree_lt c).toFinset, b d * coeff d f := ⟨_, fun f => by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h), finsum_eq_sum_of_support_subset (s := (Finsupp.finite_of_degree_lt c).toFinset) _ fun d n => by_contra fun o => n ?_]
  · exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have : c ≤ d.degree := by simpa using o
  refine smul_eq_zero_of_right _ (coeff_of_lt_order (lt_of_lt_of_le (b := (d.degree : ℕ∞)) (by exact_mod_cast l.trans_le this) (le_trans ?_ (le_order_prod _ _))))
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (h i)⟩
theorem continuous_mvPowerSeries_subst {I : Type} [Finite I] {a : I → MvPowerSeries I ℤ_[p]} (h : ∀ i, constantCoeff (a i) = 0) : Continuous (subst a : MvPowerSeries I ℤ_[p] → _) := continuous_pi fun e =>
  (exists_coeff_subst_eq_sum_low_degree h e.degree.lt_succ_self).elim fun _ o => (continuous_finsetSum _ fun _ _ => continuous_const.mul (WithPiTopology.continuous_coeff _ _)).congr fun f => (o f).symm
theorem iterateSizeBound_holds : IterateSizeBound := by
  intro p hp Y U h x χ c u
  classical
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen u.1).isCompact
  have dn (D : Subgroup U) (a : IsClosed (D : Set U)) (b : ∀ i, x i ∈ D) y : y ∈ D := SurfaceGroupOuterActions.M.mk_dense (fun N n _ => (Y.pro ⟨N.map U.subtype, u.1.isOpenMap_subtype_val _ n⟩).elim fun _ w =>
    ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right) u.2.1 D a (by rwa [Sum.elim_comp_inl_inr]) y
  have c0 y : constantCoeff (χ y - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact dn (((constantCoeff : SurfacePowerSeriesRing p h →+* ℤ_[p]).toMonoidHom.comp χ).eqLocus 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp u.2.2.1) continuous_const)
      (fun i => show constantCoeff (χ (x i)) = 1 by simp [u.2.2.2]) y
  have hs (g : U → U) : HasSubst fun i => χ (g (x i)) - 1 := hasSubst_of_constantCoeff_zero fun _ => c0 _
  have sb (g : U →* U) (a : Continuous g) y : substAlgHom (hs g) (χ y) = χ (g y) :=
    dn (((substAlgHom (R := ℤ_[p]) (hs g) : SurfacePowerSeriesRing p h →* SurfacePowerSeriesRing p h).comp χ).eqLocus (χ.comp g)) (isClosed_eq (((continuous_mvPowerSeries_subst fun _ => c0 _).comp u.2.2.1).congr fun y => (substAlgHom_apply (hs g) _).symm) (u.2.2.1.comp a))
      (fun i => show substAlgHom (hs g) (χ (x i)) = χ (g (x i)) by rw [u.2.2.2, map_add, map_one, substAlgHom_X, add_sub_cancel]) y
  have d1 d (m : d ∈ ContinuousTwistedCocycles χ) : d 1 = 0 := by simpa using (mem_continuousTwistedCocycles_iff₂.1 m).2 1 1
  let S := {I : Fin h ⊕ Fin h →₀ ℕ // I.degree < c}
  have : Finite S := Finsupp.finite_of_degree_lt c
  let W : Submodule ℤ_[p] (U → S → ℤ_[p]) := ⟨⟨⟨{w | ∃ d ∈ ContinuousTwistedCocycles χ, w = fun y I => coeff I.1 (d y)}, by
    rintro _ _ ⟨d, m, rfl⟩ ⟨d', m', rfl⟩
    exact ⟨d + d', add_mem m m', rfl⟩⟩, 0, zero_mem _, rfl⟩, by
    rintro r _ ⟨d, m, rfl⟩
    exact ⟨r • d, Submodule.smul_of_tower_mem _ r m, rfl⟩⟩
  have mu (a b : SurfacePowerSeriesRing p h) (o : ∀ I : S, coeff I.1 b = 0) (I : S) : coeff I.1 (a * b) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun q m => mul_eq_zero_of_right _ (o ⟨q.2, lt_of_le_of_lt ?_ I.2⟩)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add]
    exact le_add_self
  have fW : Module.Finite ℤ_[p] W := .of_injective ((LinearMap.funLeft ℤ_[p] _ x).domRestrict W) ((injective_iff_map_eq_zero _).2 (by
    rintro ⟨_, d, m, rfl⟩ o
    have z := mem_continuousTwistedCocycles_iff₂.1 m
    have cl : IsClosed {y | ∀ I : S, coeff I.1 (d y) = 0} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun I : S => isClosed_eq ((WithPiTopology.continuous_coeff _ I.1).comp z.1) continuous_const
    refine Subtype.ext (funext fun y => funext (dn ⟨⟨⟨{y | ∀ I : S, coeff I.1 (d y) = 0}, fun a b I => by rw [z.2, map_add, a, mu _ _ b, add_zero]⟩, fun I => by simp [d1 d m]⟩, fun {y} a I => ?_⟩
      cl (fun i => congrFun (congrFun o i)) y))
    simpa [d1 d m, mu _ _ a, eq_comm (a := (0 : ℤ_[p]))] using congrArg (coeff I.1) (z.2 y⁻¹ y)))
  let M : Submodule ℤ_[p] (U → ℤ_[p]) := ⨆ I : S, W.map ((LinearMap.proj I).compLeft U)
  have m1 d (m : d ∈ ContinuousTwistedCocycles χ) (I : S) : (fun y => coeff I.1 (d y)) ∈ M := Submodule.mem_iSup_of_mem I ⟨_, ⟨d, m, rfl⟩, rfl⟩
  have m2 (P : (U → ℤ_[p]) → Prop) (a : ∀ d ∈ ContinuousTwistedCocycles χ, ∀ I : S, P fun y => coeff I.1 (d y)) (z : P 0) (b : ∀ F G, P F → P G → P (F + G)) F (f : F ∈ M) : P F :=
    Submodule.iSup_induction _ (motive := P) f (by rintro I _ ⟨_, ⟨d, m, rfl⟩, rfl⟩; exact a d m I) z b
  obtain ⟨e, he⟩ := exists_iterate_prime_pow_congr_on_lattice (M := M) (Submodule.fg_iSup _ fun _ => (Module.Finite.iff_fg.1 fW).map _)
  refine ⟨p ^ e, fun k n y z ε pp ke hz sz d m I l => ?_⟩
  let g : U →* U := (k.toMonoidHom.comp U.subtype).codRestrict U fun y => (ke.2 y).2 y.2
  let g' : U →* U := (k⁻¹.toMonoidHom.comp U.subtype).codRestrict U fun y => (ke.inv.2 y).2 y.2
  have cg : Continuous g := (pp.1.comp continuous_subtype_val).subtype_mk _
  have cg' : Continuous g' := ((continuous_inv_mulAut_of_t2 pp.1).comp continuous_subtype_val).subtype_mk _
  have it n (y : U) : (g^[n] y).1 = (k ^ n) y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ']; exact congrArg k ih
  have st : ∀ F ∈ M, F ∘ g ∈ M := m2 _ (fun d m I => by
    obtain ⟨b, o⟩ := exists_coeff_subst_eq_sum_low_degree (fun i => c0 (g (x i))) I.2
    have z := mem_continuousTwistedCocycles_iff₂.1 m
    have m' : (fun y => substAlgHom (hs g') (d (g y))) ∈ ContinuousTwistedCocycles χ := mem_continuousTwistedCocycles_iff₂.2 ⟨((continuous_mvPowerSeries_subst fun _ => c0 _).comp (z.1.comp cg)).congr fun y => (substAlgHom_apply (hs g') _).symm, fun v w => by
      rw [map_mul, z.2, map_add, map_mul, sb g' cg', show g' (g v) = v from Subtype.ext (k.symm_apply_apply v)]⟩
    have i f : subst (fun i => χ (g (x i)) - 1) (substAlgHom (R := ℤ_[p]) (hs g') f) = f := by
      rw [substAlgHom_apply, subst_comp_subst_apply (hs g') (hs g), show (fun s => subst (fun i => χ (g (x i)) - 1) (χ (g' (x s)) - 1)) = X from funext fun s => by
        rw [← substAlgHom_apply (hs g), map_sub, map_one, sb g cg, show g (g' (x s)) = x s from Subtype.ext (k.apply_symm_apply _), u.2.2.2, add_sub_cancel_left], subst_self, id]
    convert Submodule.sum_mem M (t := (Finsupp.finite_of_degree_lt c).toFinset) (f := fun J => b J • fun y => coeff J (substAlgHom (hs g') (d (g y)))) fun J j => M.smul_mem _ (m1 _ m' ⟨J, by simpa using j⟩)
    funext y
    rw [Finset.sum_apply]
    exact (congrArg (coeff I.1) (i _).symm).trans (o _)) M.zero_mem fun _ _ => M.add_mem
  have tn (y : U) : Tendsto (fun a => g^[p ^ a] y) atTop (𝓝 y) := tendsto_subtype_rng.2 (tendsto_nhds.2 fun V o v => by
    obtain ⟨N, cr, le⟩ := exists_Cr_subset_of_isOpen Y (o.preimage (continuous_const_mul y.1)) (by simpa using v)
    have := normal_of_Cr cr
    obtain ⟨_, -, a, b⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr pp.1)
    obtain ⟨j, rfl⟩ := b (proP_surfaceGroup Y) pp
    have w i : y.1⁻¹ * ((k ^ p ^ j) ^ i) y ∈ N := by
      induction i with
      | zero => simp
      | succ i ih => simpa [pow_succ', mul_assoc] using N.mul_mem ih (a (((k ^ p ^ j) ^ i) y))
    filter_upwards [eventually_ge_atTop j] with i q
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le q
    simpa [it, pow_add, pow_mul] using le (w (p ^ i)))
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (sz d m I l)
  have bd : ∀ F ∈ M, ‖F y‖ ≤ ε := m2 _ (fun d m I => by simpa [d1 d m] using sz d m I.1 I.2) (by simpa) fun _ _ a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  obtain rfl : z = g^[n] y := Subtype.ext (hz.trans (it n y).symm)
  rcases eq_or_ne n 0 with rfl | n0
  · simp
  obtain ⟨v, r, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.1.ne_one
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.pos
  rw [map_sub, Nat.cast_mul, norm_mul, PadicInt.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 nd), mul_one, Nat.cast_pow, norm_pow, PadicInt.norm_p, inv_pow]
  rcases le_total e v with q | q <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le q
  · obtain ⟨G, a, b⟩ := he g st (fun F f y => ((m2 Continuous (fun d m I => (WithPiTopology.continuous_coeff _ I.1).comp (mem_continuousTwistedCocycles_iff₂.1 m).1) continuous_const (fun _ _ => .add) F f).tendsto y).comp (tn y)) j r _ (m1 d m ⟨I, l⟩)
    rw [show coeff I (d (g^[p ^ (e + j) * r] y)) - coeff I (d y) = _ from sub_eq_iff_eq_add'.2 (congrFun b y), Pi.smul_apply, norm_smul, norm_pow, PadicInt.norm_p, pow_add (p : ℝ) e, mul_inv, mul_inv_cancel_left₀ (by positivity), inv_pow]
    exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_right₀ p1 j.le_succ)) (bd G a) (norm_nonneg _) (by positivity)
  · have si n : ∀ F ∈ M, F ∘ g^[n] ∈ M := n.rec (fun _ => id) fun n a F f => st _ (a F f)
    rw [pow_add, mul_right_comm _ _ _⁻¹, mul_inv_cancel₀ (by positivity), one_mul]
    exact (bd _ (M.sub_mem (si _ _ (m1 d m ⟨I, l⟩)) (m1 d m ⟨I, l⟩))).trans (le_mul_of_one_le_left e0 (one_le_pow₀ p1))
end ProPGrothendieck.SO.C
