import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CupProductKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Filter PadicInt AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsUniversalNormHom IsFreeProPQuotient)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime] {G M S : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [MulAction G S] [MeasureValuedCocycles.Pf G] {s : Finset G}
theorem gc_fin (d : Dense (Subgroup.closure (s : Set G) : Set G)) [Finite S] [Finite M] [TopologicalSpace M] [DiscreteTopology M] : Finite {y : G → S → M // IsCoinducedCocycle y} := by
  let ρ : Representation ℤ G (S → M) := ⟨⟨fun g => LinearMap.funLeft ℤ M (g⁻¹ • ·), by ext1 f; ext; simp⟩, fun _ _ => by ext1 f; ext; simp [mul_smul]⟩
  have : ∀ y : {y : G → S → M // IsCoinducedCocycle y}, IsCoboundaryOn ⊤ ρ 0 y.1 := fun y => isCoboundaryOn_top_iff.2 ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_pi y.2.1), fun g h => funext fun q => (sub_eq_zero.2 (y.2.2 g h q).symm).symm⟩
  exact .of_injective (fun y (x : s) => y.1 x) fun u v e => Subtype.ext (isCoboundaryOn_unique_of_dense d (this u) (this v) fun x m => congrFun e ⟨x, m⟩)
theorem isLocallyConstant_toZModPow₇ (j : ℕ) : IsLocallyConstant (toZModPow (p := p) j) := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
  mem_of_superset (Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-j))) fun y m => (RingHom.sub_mem_ker_iff _).1 (by rw [ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]; exact m)
theorem continuous_of_toZModPow₂ {X : Type} [TopologicalSpace X] {f : X → ℤ_[p]} (h : ∀ j, Continuous fun x => toZModPow j (f x)) : Continuous f := continuous_iff_continuousAt.2 fun x => Metric.continuousAt_iff'.2 fun ε e => by
  obtain ⟨j, hj⟩ := exists_pow_neg_lt p e
  exact (((IsLocallyConstant.iff_continuous _).2 (h j)).eventually_eq x).mono fun y m => lt_of_le_of_lt (by rwa [dist_eq_norm, norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.sub_mem_ker_iff]) hj
theorem gc_lim (d : Dense (Subgroup.closure (s : Set G) : Set G)) [Finite S] {I : Type} (l : Filter I) [l.NeBot] (Y : I → G → S → ℤ_[p]) (h : ∀ j, ∀ᶠ i in l, IsCoinducedCocycle fun g q => toZModPow j (Y i g q)) :
    ∃ y, IsCoinducedCocycle y ∧ ∀ j, ∃ᶠ i in l, ∀ g q, toZModPow j (y g q) = toZModPow j (Y i g q) := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of l).map Y) (by simp)
  have k : ∀ j, ∃ᶠ i in l, (IsCoinducedCocycle fun g q => toZModPow j (Y i g q)) ∧ ∀ g q, toZModPow j (y g q) = toZModPow j (Y i g q) := fun j => by
    have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
    have := gc_fin (S := S) (M := ZMod (p ^ j)) d
    obtain ⟨z, hz⟩ := (Ultrafilter.eventually_exists_iff (P := fun (z : {y : G → S → ZMod (p ^ j) // IsCoinducedCocycle y}) i => z.1 = fun g q => toZModPow j (Y i g q))).1 (((h j).filter_mono (Ultrafilter.of_le l)).mono fun i o => ⟨⟨_, o⟩, rfl⟩)
    refine (hz.mono fun i o => ⟨o ▸ z.2, fun g q => ?_⟩).frequently.filter_mono (Ultrafilter.of_le l)
    obtain ⟨i', a, b⟩ := (hz.and (Tendsto.eventually (f := Y) hy (((isLocallyConstant_toZModPow₇ j).comp_continuous (continuous_apply_apply g q)).eventually_eq y))).exists
    exact b.symm.trans (congrFun (congrFun (a.symm.trans o) g) q)
  exact ⟨y, ⟨fun q => continuous_of_toZModPow₂ fun j => (k j).exists.elim fun i o => by simpa only [o.2] using o.1.1 q, fun g h q => ext_of_toZModPow.1 fun j => (k j).exists.elim fun i o => by simpa only [map_add, o.2] using o.1.2 g h q⟩,
    fun j => (k j).mono fun _ o => o.2⟩
theorem toZModPow_val_eq_castHom {j k : ℕ} (h : j ≤ k) (a : ZMod (p ^ k)) : toZModPow j (a.val : ℤ_[p]) = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) a := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  rw [map_natCast, ZMod.natCast_val]; rfl
theorem gc_lim' (d : Dense (Subgroup.closure (s : Set G) : Set G)) [Finite S] (Y : ∀ k, G → S → ZMod (p ^ k)) (h : ∀ k, IsCoinducedCocycle (Y k)) :
    ∃ y : G → S → ℤ_[p], IsCoinducedCocycle y ∧ ∀ j, ∃ (k : ℕ) (l : j ≤ k), ∀ g q, toZModPow j (y g q) = ZMod.castHom (pow_dvd_pow p l) (ZMod (p ^ j)) (Y k g q) :=
  (gc_lim d atTop (fun k g q => (Y k g q).val) fun j => (eventually_ge_atTop j).mono fun k l => by
    simp only [toZModPow_val_eq_castHom l]; exact ⟨fun q => continuous_of_discreteTopology.comp ((h k).1 q), fun g a q => by simp only [(h k).2, map_add]⟩).imp fun y o =>
    ⟨o.1, fun j => ((o.2 j).and_eventually (eventually_ge_atTop j)).exists.imp fun k q => ⟨q.2, fun g r => (q.1 g r).trans (toZModPow_val_eq_castHom q.2 _)⟩⟩
theorem exists_character_of_not_dense (pr : ProP p G) {H : Subgroup G} (n : ¬ Dense (H : Set G)) : ∃ χ : G →* Multiplicative (ZMod p), Continuous χ ∧ Function.Surjective χ ∧ H ≤ χ.ker := by
  obtain ⟨g, m⟩ := not_forall.1 n
  obtain ⟨O, o, _, l⟩ := exists_open_normal_subset₂ ((isClosed_closure (s := (H : Set G))).isOpen_compl.preimage (continuous_const_mul g)) (by simpa using m)
  have := O.quotient_finite_of_isOpen o
  have := QuotientGroup.discreteTopology o
  obtain ⟨f, a, b⟩ := C.exists_surjective_zmod_le_ker_of_isPGroup (H := H.map (QuotientGroup.mk' O)) (IsPGroup.iff_card.2 (pr O o ‹_›)) fun e => by
    obtain ⟨x, u, v⟩ := e.ge (mem_top (g : G ⧸ O))
    exact l (QuotientGroup.eq.1 v.symm) (_root_.subset_closure (by simpa using u))
  exact ⟨f.comp (QuotientGroup.mk' O), (continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk, a.comp (QuotientGroup.mk'_surjective O), map_le_iff_le_comap.1 b⟩
omit hp in
theorem hom_ext_of_dense_closure {A : Set G} (d : Dense (Subgroup.closure A : Set G)) {P : Type} [Group P] {t t' : G →* P} (l : IsLocallyConstant t) (l' : IsLocallyConstant t') (e : ∀ x ∈ A, t x = t' x) : t = t' :=
  MonoidHom.ext (d.induction (P := fun g => t g = t' g) (fun _ m => MonoidHom.eqOn_closure e m) (by simpa only [Pi.div_apply, div_eq_one] using (l.div l').isClosed_fiber 1))
theorem exists_basis_modulo_subgroup (pr : ProP p G) (d : Dense (Subgroup.closure (s : Set G) : Set G)) (K : Subgroup G) : ∃ (n : ℕ) (x : Fin n → G), Dense (Subgroup.closure (Set.range x ∪ K) : Set G) ∧
    ∀ a : Fin n → ZMod p, ∃ χ : G →* Multiplicative (ZMod p), Continuous χ ∧ K ≤ χ.ker ∧ ∀ i, (χ (x i)).toAdd = a i := by
  classical
  have ex : ∃ n, ∃ x : Fin n → G, Dense (Subgroup.closure (Set.range x ∪ K) : Set G) := ⟨_, fun i => s.equivFin.symm i, d.mono (Subgroup.closure_mono fun y m => .inl ⟨s.equivFin ⟨y, m⟩, by simp⟩)⟩
  obtain ⟨x, dx⟩ := Nat.find_spec ex
  have mn := @Nat.find_min _ _ ex
  generalize Nat.find ex = n at x dx mn
  have : ∀ i, ∃ χ : G →* Multiplicative (ZMod p), Continuous χ ∧ K ≤ χ.ker ∧ (χ (x i)).toAdd ≠ 0 ∧ ∀ j ≠ i, χ (x j) = 1 := fun i => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
    obtain ⟨χ, c, u, l⟩ := exists_character_of_not_dense pr fun o => mn n.lt_succ_self ⟨x ∘ i.succAbove, o⟩
    have k : K ≤ χ.ker := fun y m => l (Subgroup.subset_closure (.inr m))
    have z : ∀ j ≠ i, χ (x j) = 1 := fun j o => (Fin.exists_succAbove_eq o).elim fun r e => l (Subgroup.subset_closure (.inl ⟨r, congrArg x e⟩))
    refine ⟨χ, c, k, fun o => ?_, z⟩
    obtain ⟨g, e⟩ := u (ofAdd 1)
    rw [hom_ext_of_dense_closure dx ((IsLocallyConstant.iff_continuous χ).2 c) (t' := 1) (.const 1) (by
      rintro _ (⟨j, rfl⟩ | m); exacts [(em (j = i)).elim (· ▸ o) (z j), k m])] at e
    exact zero_ne_one (ofAdd.injective e)
  choose χ c k a b using this
  refine ⟨n, x, dx, fun v => ⟨∏ i, χ i ^ (v i / (χ i (x i)).toAdd).val, ?_, fun y m => by simp [show ∀ i, χ i y = 1 from fun i => k i m], fun i => ?_⟩⟩
  · exact (continuous_finset_prod Finset.univ fun i _ => (c i).pow (v i / (χ i (x i)).toAdd).val).congr fun g => by simp
  · rw [MonoidHom.finset_prod_apply, Finset.prod_eq_single i (fun j _ o => by simp [b j i o.symm]) (by simp)]; simp [div_mul_cancel₀ _ (a i)]
theorem fr_core (pr : ProP p G) (d : Dense (Subgroup.closure (s : Set G) : Set G)) {K : Subgroup G} (h : ∀ c : G → G → ZMod p, Z2 1 c → IsRightInvariant₂ K c → (∀ g, IsRightInvariant₂ K (c g)) → ∃ u, IsRightInvariant₂ K u ∧ IsCoboundaryOn ⊤ 1 c u) : IsFreeProPQuotient p K := by
  obtain ⟨n, x, dx, hx⟩ := exists_basis_modulo_subgroup pr d K
  refine ⟨n, x, fun P _ _ pg α => existsUnique_of_exists_of_unique ?_ fun t t' a b => hom_ext_of_dense_closure dx a.1 b.1 (by
    rintro _ (⟨j, rfl⟩ | m); exacts [congrFun (a.2.2.trans b.2.2.symm) j, (a.2.1 m).trans (b.2.1 m).symm])⟩
  induction' e : Nat.card P using Nat.strong_induction_on with N ih generalizing P
  cases subsingleton_or_nontrivial P
  · exact ⟨1, .const 1, fun _ _ => rfl, Subsingleton.elim _ _⟩
  have := pg.center_nontrivial
  obtain ⟨z, oz⟩ := exists_prime_orderOf_dvd_card' (G := center P) p ((pg.to_subgroup _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  let ι : Multiplicative (ZMod p) →* P := (center P).subtype.comp ((zpowers z).subtype.comp (mulEquivOfPrimeCardEq (p := p) (by simp) ((Nat.card_zpowers z).trans oz)).toMonoidHom)
  have i1 : Function.Injective ι := Subtype.val_injective.comp (Subtype.val_injective.comp (MulEquiv.injective _))
  have i2 : ∀ a b, b * ι a = ι a * b := fun a => mem_center_iff.1 (Subtype.property _)
  clear_value ι
  have : ι.range.Normal := ⟨by rintro _ ⟨a, rfl⟩ b; exact ⟨a, by rw [i2, mul_inv_cancel_right]⟩⟩
  obtain ⟨t, lt, kt, et⟩ := ih _ (by
    rw [← e, card_eq_card_quotient_mul_card_subgroup ι.range]
    exact (Nat.lt_mul_iff_one_lt_right Nat.card_pos).2 ((one_lt_card_iff_ne_bot _).2 fun o => one_ne_zero (ofAdd.injective (i1 ((mem_bot.1 (o.le ⟨ofAdd 1, rfl⟩)).trans ι.map_one.symm))))) (P ⧸ ι.range) inferInstance inferInstance (pg.to_quotient _) (fun i => α i) rfl
  have q : ∀ a b : P, (a : P ⧸ ι.range) = b → ∃ r : ZMod p, b = a * ι (ofAdd r) := fun a b o => (QuotientGroup.eq.1 o).elim fun r e => ⟨r.toAdd, by simp [e]⟩
  choose c hc using fun a b : P ⧸ ι.range => q (a * b).out (a.out * b.out) (by simp)
  have tk : ∀ g, ∀ w ∈ K, t (g * w) = t g := fun g w m => by rw [map_mul, kt m, mul_one]
  obtain ⟨u, ku, du⟩ := h (fun g k => c (t g) (t k)) ⟨(lt.comp_continuous continuous_fst).comp₂ (lt.comp_continuous continuous_snd) c, fun g k l => ofAdd.injective (i1 (mul_left_cancel (a := (t g * t k * t l).out) (by
      simp only [map_mul, ofAdd_add, MonoidHom.one_apply, Module.End.one_apply]
      rw [← mul_assoc _ (ι (ofAdd (c (_ * _) _))), ← hc, mul_assoc (t g * t k).out, i2 _ (t l).out, ← mul_assoc (t g * t k).out, ← hc, i2 _ (ι _), ← mul_assoc, mul_assoc (t g), ← hc, mul_assoc, ← hc, mul_assoc])))⟩
    (fun g w m => by simp only [tk g w m]) fun _ g w m => by simp only [tk g w m]
  obtain ⟨lu, cu⟩ := isCoboundaryOn_top_iff.1 du
  choose r hr using fun i => q ((t (x i)).out * ι (ofAdd (-u (x i)))) (α i) (by rw [QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.2 ⟨_, rfl⟩)]; exact (Quotient.out_eq _).trans (congrFun et i))
  obtain ⟨χ, cχ, kχ, eχ⟩ := hx r
  let T : G →* P := .mk' (fun g => (t g).out * ι (ofAdd (-u g) * χ g)) fun g k => by
    rw [mul_assoc, ← mul_assoc (ι _), ← i2 _ (t k).out, mul_assoc, ← mul_assoc, hc, mul_assoc, ← map_mul ι, ← map_mul ι, map_mul t, show c (t g) (t k) = u g + u k - u (g * k) from cu g k]
    congr 2; exact toAdd.injective (by simp; abel)
  refine ⟨T, (lt.comp Quotient.out).mul (lu.comp₂ ((IsLocallyConstant.iff_continuous χ).2 cχ) fun a b => ι (ofAdd (-a) * b)), fun w m => ?_, funext fun i => ?_⟩
  · rw [MonoidHom.mem_ker, ← T.map_one, ← one_mul w]; simp only [T, MonoidHom.mk'_apply, tk 1 w m, ku 1 w m, map_mul χ, show χ w = 1 from kχ m, mul_one]
  · rw [hr, ← eχ, mul_assoc, ← map_mul]; rfl
theorem fz_den (pr : ProP p G) {K : Subgroup G} {n} {x : Fin n → G} (h : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α, ∃! t : G →* P, IsLocallyConstant t ∧ K ≤ t.ker ∧ t ∘ x = α) :
    Dense (Subgroup.closure (Set.range x ∪ K) : Set G) := by_contra fun o => by
  obtain ⟨χ, c, u, l⟩ := exists_character_of_not_dense pr o
  obtain ⟨g, e⟩ := u (ofAdd 1)
  rw [(h _ (.of_card (n := 1) (by simp)) 1).unique ⟨(IsLocallyConstant.iff_continuous χ).2 c, fun y m => l (Subgroup.subset_closure (.inr m)), funext fun i => l (Subgroup.subset_closure (.inl ⟨i, rfl⟩))⟩ (y₂ := 1) ⟨.const 1, fun _ _ => rfl, rfl⟩] at e
  exact zero_ne_one (ofAdd.injective e)
theorem fz_z1 (pr : ProP p G) {n} {x : Fin n → G} (h : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α, ∃! t : G →* P, IsLocallyConstant t ∧ ⊥ ≤ t.ker ∧ t ∘ x = α) {ρ : Representation ℤ G M} (sh : IsSmoothPrimaryTorsion p ρ) (a : Fin n → M) :
    ∃ d, Z1 ⊤ ρ d ∧ d ∘ x = a := by
  obtain ⟨O, o, nO, l⟩ := exists_open_normal_subset₂ (isOpen_iInter_of_finite fun i => (sh (a i)).1) (by simp)
  have := O.quotient_finite_of_isOpen o
  have := QuotientGroup.discreteTopology o
  have pg := IsPGroup.iff_card.2 (pr O o nO)
  let N := Submodule.span ℤ (⋃ i, Set.range (ρ · (a i)))
  have : Module.Finite ℤ N := .span_of_finite _ (Set.finite_iUnion fun i => (sh.lc continuous_id (.const (a i))).range_finite)
  have tn : ∀ m : N, ∃ k, p ^ k • m = 0 := fun m => (sh m).2.imp fun k e => Subtype.ext e
  have : Finite N := Module.finite_of_fg_torsion N fun m => (tn m).elim fun k e => ⟨⟨(p ^ k : ℕ), mem_nonZeroDivisors_of_ne_zero (by simp [hp.1.ne_zero])⟩, (natCast_zsmul m _).trans e⟩
  let τ := ρ.subrepresentation N fun g => Submodule.span_le.2 (by rintro _ ⟨_, ⟨i, rfl⟩, k, rfl⟩; exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, g * k, by simp⟩)
  let φ₀ : G →* MulAut (Multiplicative N) := .mk' (fun g => AddEquiv.toMultiplicative (LinearMap.GeneralLinearGroup.toLinearEquiv (τ.toHomUnits g)).toAddEquiv) fun g k => MulEquiv.ext fun m => LinearMap.congr_fun (map_mul τ g k) m
  let φ := QuotientGroup.lift O φ₀ fun g m => MulEquiv.ext fun y => Subtype.ext ((Submodule.span_le (p := LinearMap.eqLocus (ρ g) .id)).2 (by
    rintro _ ⟨_, ⟨i, rfl⟩, k, rfl⟩
    have : ρ (k⁻¹ * g * k) (a i) = a i := Set.mem_iInter.1 (l (nO.conj_mem' g m k)) i
    change ρ g (ρ k _) = ρ k _
    conv_rhs => rw [← this]
    simp) y.2)
  have : Finite (Multiplicative N ⋊[φ] (G ⧸ O)) := .of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨t, lt, -, e⟩ := (h (Multiplicative N ⋊[φ] (G ⧸ O)) (fun y => by
    obtain ⟨j, hj⟩ := pg y.right
    obtain ⟨m, hm⟩ := SemidirectProduct.range_inl_eq_ker_rightHom.ge (show y ^ p ^ j ∈ _ from (map_pow SemidirectProduct.rightHom y _).trans hj)
    exact (tn m.toAdd).elim fun k e => ⟨j + k, by rw [pow_add, pow_mul, ← hm, ← map_pow, show m ^ p ^ k = 1 from e, map_one]⟩) fun i => ⟨ofAdd ⟨a i, Submodule.subset_span ⟨_, ⟨i, rfl⟩, 1, by simp⟩⟩, x i⟩).exists
  have r : SemidirectProduct.rightHom.comp t = QuotientGroup.mk' O := (h _ pg _).unique ⟨lt.comp (·.right), bot_le, funext fun i => congrArg (·.right) (congrFun e i)⟩ ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, bot_le, rfl⟩
  refine ⟨fun g => (t g).left.toAdd.1, z1_top.2 ⟨lt.comp (·.left.toAdd.1), fun g k => ?_⟩, funext fun i => congrArg (·.left.toAdd.1) (congrFun e i)⟩
  rw [map_mul, SemidirectProduct.mul_left, show (t g).right = g from DFunLike.congr_fun r g]; rfl
theorem fz_z2 (pr : ProP p G) (f : IsFreeProPQuotient p (⊥ : Subgroup G)) {ρ : Representation ℤ G M} (sh : IsSmoothPrimaryTorsion p ρ) {c} (z : Z2 ρ c) : ∃ u, IsCoboundaryOn ⊤ ρ c u := by
  obtain ⟨n, x, h⟩ := f
  have lZ : IsLocallyConstant (fun g y : G => c g (g⁻¹ * y)).uncurry := z.1.comp_continuous (continuous_fst.prodMk (continuous_fst.inv.mul continuous_snd))
  have dZ : ∀ g k y, cu lZ g y + ρ g (cu lZ k (g⁻¹ • y)) = cu lZ (g * k) y + c g k := fun g k y => by
    change c g _ + ρ g (c k (k⁻¹ * (g⁻¹ * y))) = c _ _ + _
    simpa [add_comm, mul_assoc] using z.2 g k (k⁻¹ * (g⁻¹ * y))
  obtain ⟨d, hd, e⟩ := fz_z1 pr h (sh.fn (S := G)) (cu lZ ∘ x)
  obtain ⟨ld, cd⟩ := z1_top.1 hd
  have := isCoboundaryOn_unique_of_dense (ρ := dq G ρ) (c := 0) (u := (cs G M).mkQ ∘ cu lZ) (v := (cs G M).mkQ ∘ d) (s := Set.range x) (by simpa using fz_den pr h) (isCoboundaryOn_top_iff.2 ⟨(isLocallyConstant_curry₃ lZ).comp _, fun g k => (sub_eq_zero.2 ((mkQ_eq_iff_exists_add_const (f := cu lZ g + fn G ρ g (cu lZ k))).2 ⟨_, dZ g k⟩)).symm⟩)
    (isCoboundaryOn_top_iff.2 ⟨ld.comp _, fun g k => (sub_eq_zero.2 (congrArg (cs G M).mkQ (cd g k)).symm).symm⟩) (by rintro _ ⟨i, rfl⟩; exact congrArg (cs G M).mkQ (congrFun e i).symm)
  choose u hu using fun g => mkQ_eq_iff_exists_add_const.1 (congrFun this g)
  refine ⟨u, isCoboundaryOn_top_iff.2 ⟨?_, fun g k => ?_⟩⟩
  · convert ((isLocallyConstant_curry₃ lZ).sub ld).comp (· 1) using 1
    exact funext fun g => eq_sub_of_add_eq' (hu g 1).symm
  · have := dZ g k 1
    rw [hu, hu, hu, show d (g * k) 1 = d g 1 + ρ g (d k (g⁻¹ • 1)) from DFunLike.congr_fun (cd g k) 1, map_add] at this
    linear_combination (norm := abel) -this
omit hp [MeasureValuedCocycles.Pf G] in
theorem cosetConstant_bot {A : Type} (u : G → A) : IsRightInvariant₂ ⊥ u := fun g w m => by rw [Subgroup.mem_bot.1 m, mul_one]
omit hp [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G]
theorem fr_holds : FreeOfNoDegreeTwoClass := fun _ _ _ _ _ _ _ pr d _ _ => fr_core pr d
theorem fz_holds : FZ := by
  intro p hp G _ _ _ s pr de f
  obtain ⟨n, x, h⟩ := id f
  have dx : Dense (Subgroup.closure (Set.range x) : Set G) := by simpa using fz_den pr h
  have zp : ∀ a : Fin n → Multiplicative ℤ_[p], ∃ t : G →* Multiplicative ℤ_[p], Continuous t ∧ t ∘ x = a := fun a => by
    choose d hd e using fun k => fz_z1 pr h (sh_one (M := ZMod (p ^ k)) fun m => ⟨k, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩) fun i => toZModPow k (a i).toAdd
    obtain ⟨y, hy, k⟩ := gc_lim' (S := PUnit) de (fun k g _ => d k g) fun k => ⟨fun _ => (z1_top.1 (hd k)).1.continuous, fun g l _ => (z1_top.1 (hd k)).2 g l⟩
    exact ⟨.mk' (fun g => ofAdd (y g ())) fun g l => hy.2 g l (), hy.1 (), funext fun i => ext_of_toZModPow.1 fun j => (k j).elim fun m ⟨l, o⟩ => (o _ _).trans ((congrArg _ (congrFun (e m) i)).trans (cast_toZModPow j m l _))⟩
  refine ⟨n, x, dx, ?_, fun O o => ?_, zp, fun M _ ρ sh => ⟨fz_z1 pr h sh, fun _ => fz_z2 pr f sh⟩⟩
  · refine (LinearEquiv.ofBijective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (HomomorphismSpan p ⊤).subtype) ⟨(injective_iff_map_eq_zero _).2 fun l e => Subtype.ext (funext ?_), LinearMap.range_eq_top.1 (top_unique ?_)⟩).finrank_eq.trans (by simp)
    · have o := C.Ho_of_mem_span l.2
      exact dx.induction (P := fun g => l.1 g = 0) (fun g m => (closure_le (MonoidHom.mk' (fun g => ofAdd (l.1 g)) fun a b => o.2.2 a trivial b trivial).ker).2 (by rintro _ ⟨i, rfl⟩; exact congrFun e i) m) (isClosed_eq o.1 continuous_const)
    · rw [← (Pi.basisFun ℂ_[p] (Fin n)).span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨t, c, e⟩ := zp fun j => ofAdd (Pi.single (M := fun _ => ℤ_[p]) i 1 j)
      exact ⟨⟨_, Submodule.subset_span (C.isForm_padicComplex_comp (m := fun g => (t g).toAdd) ⟨c, fun _ o => (o trivial).elim, fun a _ b _ => map_mul t a b⟩)⟩, funext fun j => (congrArg (zC p ·.toAdd) (congrFun e j)).trans (by simp [Pi.single_apply])⟩
  · refine property_of_open_subgroup fr_holds pr de o ⊥ inferInstance fun c z _ _ => ?_
    obtain ⟨a, b, e⟩ := co_z2 o (sh_one (p := p) fun m => ⟨1, by simp⟩) ⟨Quotient.out, Quotient.out_eq⟩ z
    exact ((fz_z2 pr f a b).elim e).imp fun u q => ⟨cosetConstant_bot u, q⟩
end ProPGrothendieck.SO.V
