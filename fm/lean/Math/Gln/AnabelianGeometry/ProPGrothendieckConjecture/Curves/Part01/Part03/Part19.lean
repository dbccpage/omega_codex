import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.WeightsPermuted

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology MvPowerSeries ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology commutatorElement
section
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {r : ℕ} {x : Fin (r + 2) → V} (fe : IsFreeProPOn₂ p x)
include fe
theorem mem_closed_subgroup_of_free_generators_mem₂ (D : Subgroup V) (c : IsClosed (D : Set V)) (m : ∀ i, x i ∈ D) (y) : y ∈ D := by
  by_contra n
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun z => y * z) ⁻¹' (D : Set V)ᶜ) (c.isOpen_compl.preimage (continuous_const_mul y)) (by simpa using n)
  obtain ⟨_, g⟩ := MarkedLine.finite_and_isPGroup_quotient_openNormal fe.1 N
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := fe.2 (D.map (QuotientGroup.mk' N.toSubgroup)) (g.to_subgroup _) fun i => ⟨_, x i, m i, rfl⟩
  have := (fe.2 _ g _).unique (y₁ := (Subgroup.subtype _).comp t) (y₂ := QuotientGroup.mk' _) ⟨t1.comp Subtype.val, funext fun i => congrArg Subtype.val (congrFun t2 i)⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, rfl⟩
  obtain ⟨z, a, e⟩ := (t y).2
  exact hN (QuotientGroup.eq.1 ((DFunLike.congr_fun this y).symm.trans e.symm)) (by simpa using a)
theorem continuous_hom_ext_free_generators {R : Type} [Monoid R] [TopologicalSpace R] [T2Space R] {ψ ψ' : V →* R} (c : Continuous ψ) (c' : Continuous ψ') (e : ∀ i, ψ (x i) = ψ' (x i)) : ψ = ψ' :=
  MonoidHom.ext (mem_closed_subgroup_of_free_generators_mem₂ fe (ψ.eqLocus ψ') (isClosed_eq c c') e)
omit [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] in
theorem existsUnique_continuous_hom_free_generators {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (hG : ∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e) (α) :
    ∃! s : V →* G, Continuous s ∧ s ∘ x = α := HyperbolicCurves.em_up _ _ fun N => have := (MarkedLine.finite_and_isPGroup_quotient_openNormal hG N).1; fe.2 _ (MarkedLine.finite_and_isPGroup_quotient_openNormal hG N).2 _
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
theorem cocycle_eq_zero_of_generators_eq_zero [T2Space R] {ψ : V →* R} {c} (m : c ∈ ContinuousTwistedCocycles ψ) (e : ∀ i, c (x i) = 0) (y) : c y = 0 :=
  mem_closed_subgroup_of_free_generators_mem₂ fe ⟨⟨⟨{v | c v = 0}, fun {x y} u v => ((continuous_and_cocycle_of_mem_Zc₂ m).2 x y).trans (by rw [u, v]; simp)⟩, twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ m).2⟩, fun {x} u => (twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ m).2 x).trans (by rw [u]; simp)⟩
    (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ m).1 continuous_const) e y
theorem exists_cocycle_with_values [CompactSpace R] [TotallyDisconnectedSpace R] {ψ : V →* R} (cψ : Continuous ψ) (t0 : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) (w : Fin (r + 2) → R) : ∃ c ∈ ContinuousTwistedCocycles ψ, ∀ i, c (x i) = w i := by
  have hA : ∀ v, ∀ a ∈ (⊤ : AddSubgroup R), ψ v * a ∈ (⊤ : AddSubgroup R) := fun _ _ _ => trivial
  have : CompactSpace (⊤ : AddSubgroup R) := isCompact_iff_compactSpace.1 isCompact_univ
  have c1 : Continuous fun a : fxA hA => a.1 := continuous_fst
  have c2 : Continuous fun a : fxA hA => a.2 := continuous_snd
  have : IsTopologicalGroup (fxA hA) :=
    { continuous_mul := ((c1.comp continuous_fst).add (((cψ.comp (c2.comp continuous_fst)).mul (continuous_subtype_val.comp (c1.comp continuous_snd))).subtype_mk _)).prodMk
        ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := (((cψ.comp c2.inv).mul (continuous_subtype_val.comp c1)).subtype_mk _).neg.prodMk c2.inv }
  have : CompactSpace (fxA hA) := inferInstanceAs (CompactSpace ((⊤ : AddSubgroup R) × V))
  have : TotallyDisconnectedSpace (fxA hA) := inferInstanceAs (TotallyDisconnectedSpace ((⊤ : AddSubgroup R) × V))
  let π : fxA hA →* V := .mk' (·.2) fun _ _ => rfl
  let ι : V →* fxA hA := .mk' (fun v => (0, v)) fun u v => Prod.ext (Subtype.ext (show 0 = 0 + ψ u * 0 by simp)) rfl
  let κ : Multiplicative (⊤ : AddSubgroup R) →* fxA hA := .mk' (fun a => (a.toAdd, 1)) fun u v => Prod.ext (Subtype.ext (show u.toAdd.1 + v.toAdd.1 = u.toAdd.1 + ψ 1 * v.toAdd.1 by simp)) (mul_one _).symm
  have hG : ProP p (fxA hA) := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun q => ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨e, he⟩ : ∃ e, (N.comap ι).index = p ^ e := fe.1 ⟨N.comap ι, o.preimage (continuous_const.prodMk continuous_id)⟩
    have a : ι (π (q ^ p ^ e)) ∈ N := map_pow π q _ ▸ he ▸ (N.comap ι).pow_index_mem (π q)
    obtain ⟨b, hb⟩ : ∃ b, q ^ p ^ e = κ b * ι (π (q ^ p ^ e)) :=
      ⟨.ofAdd (q ^ p ^ e).1, Prod.ext (Subtype.ext (show _ = (q ^ p ^ e).1.1 + ψ 1 * 0 by simp)) (one_mul _).symm⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (by simpa using t0.mul_const b.toAdd.1)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually (o.mem_nhds N.one_mem)).exists
    refine ⟨e + m, ?_⟩
    rw [pow_add, pow_mul, ← map_pow, hb, map_mul, show QuotientGroup.mk' N (ι _) = 1 from (QuotientGroup.eq_one_iff _).2 a, mul_one, ← map_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hm
  have co : ∀ u v : fxA hA, (u * v).1.1 = u.1.1 + ψ.comp π u * v.1.1 := fun _ _ => rfl
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := existsUnique_continuous_hom_free_generators fe (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hG) fun i => (⟨w i, trivial⟩, x i)
  have s4 : π.comp s = .id V := (existsUnique_continuous_hom_free_generators fe fe.1 x).unique ⟨c2.comp s1, funext fun i => congrArg π (congrFun s2 i)⟩ ⟨continuous_id, rfl⟩
  exact ⟨fun v => (s v).1.1, Submodule.subset_span ⟨continuous_subtype_val.comp (c1.comp s1), fun u v => by
    have := co (s u) (s v)
    rwa [← map_mul, MonoidHom.comp_apply, show π (s u) = u from DFunLike.congr_fun s4 u] at this⟩, fun i => congrArg (·.1.1) (congrFun s2 i)⟩
omit fe in
theorem tendsto_padicInt_pow_zero : Tendsto (fun n => (p : ℤ_[p]) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt))
theorem exists_continuous_hom_padicInt (w : Fin (r + 2) → ℤ_[p]) : ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ ∀ i, (l (x i)).toAdd = w i := by
  obtain ⟨c, m, e⟩ := exists_cocycle_with_values fe (ψ := 1) continuous_const tendsto_padicInt_pow_zero w
  obtain ⟨l, a, b⟩ := exists_continuous_hom_of_trivial_cocycle (fun _ => rfl) m
  exact ⟨l, a, fun i => (b _).trans (e i)⟩
omit fe in
def universalCharacterCocycles (x : Fin (r + 2) → V) (χ : V →* MvPowerSeries (Fin (r + 2)) ℤ_[p]) (d : Fin (r + 2) → V → MvPowerSeries (Fin (r + 2)) ℤ_[p]) : Prop :=
  Continuous χ ∧ (∀ i, χ (x i) = 1 + X i) ∧ (∀ y z, (∀ l : HomSpace p V, l z = l y) → χ z = χ y) ∧ ∀ j, d j ∈ ContinuousTwistedCocycles χ ∧ ∀ i, d j (x i) = if i = j then 1 else 0
theorem exists_universal_character : ∃ χ d, universalCharacterCocycles (p := p) x χ d := by
  have : CompactSpace (MvPowerSeries (Fin (r + 2)) ℤ_[p]) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : TotallyDisconnectedSpace (MvPowerSeries (Fin (r + 2)) ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  choose f cf hf using exists_padic_power_one_add_X (p := p) (I := Fin (r + 2))
  choose l cl h1 using fun i : Fin (r + 2) => exists_continuous_hom_padicInt fe fun k => if i = k then 1 else 0
  have hl : ∀ i k, l i (x k) = .ofAdd (if i = k then 1 else 0) := h1
  have c : Continuous (∏ i, (f i).comp (l i) :) := (continuous_finsetProd _ fun i _ => (cf i).comp (cl i)).congr fun y => (MonoidHom.finsetProd_apply (fun i => (f i).comp (l i)) _ y).symm
  choose d m e using fun j => exists_cocycle_with_values fe c (by simpa [Function.comp_def] using (WithPiTopology.continuous_C.tendsto 0).comp (tendsto_padicInt_pow_zero (p := p))) fun i => if i = j then 1 else 0
  refine ⟨_, d, c, fun k => ?_, fun y z a => ?_, fun j => ⟨m j, e j⟩⟩
  · rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single k (fun i _ n => by simp [hl, n]) (by simp)]
    simp [hl, hf]
  · rw [MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply]
    exact Finset.prod_congr rfl fun i _ => congrArg (f i) (a ⟨l i, cl i⟩)
variable {χ d} (u : universalCharacterCocycles (p := p) x χ d)
include u
omit fe [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] [IsTopologicalRing R] in
theorem eval_comp_mem_cocycles (ev : MvPowerSeries (Fin (r + 2)) ℤ_[p] →+* R) (k : Continuous ev) (j) : ev ∘ d j ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) :=
  Submodule.subset_span ⟨k.comp (continuous_and_cocycle_of_mem_Zc₂ (u.2.2.2 j).1).1, fun a b => by simp [(continuous_and_cocycle_of_mem_Zc₂ (u.2.2.2 j).1).2]⟩
theorem cocycle_eq_sum_foxDerivative [T2Space R] (ev : MvPowerSeries (Fin (r + 2)) ℤ_[p] →+* R) (k : Continuous ev) {c} (m : c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) (y) : c y = ∑ j, ev (d j y) * c (x j) := by
  have := cocycle_eq_zero_of_generators_eq_zero fe (sub_mem m (sum_mem (t := Finset.univ) fun j _ => Submodule.smul_mem _ (c (x j)) (eval_comp_mem_cocycles u ev k j))) (fun i => by simp [(u.2.2.2 _).2, apply_ite ev]) y
  simpa [sub_eq_zero, mul_comm] using this
theorem constantCoeff_universal_character (y) : constantCoeff (χ y) = 1 :=
  DFunLike.congr_fun (continuous_hom_ext_free_generators fe (ψ := constantCoeff.toMonoidHom.comp χ) (ψ' := 1) ((WithPiTopology.continuous_constantCoeff _).comp u.1) continuous_const fun i => by simp [u.2.1]) y
theorem exists_eval_comp_eq_character (ψ : V →* ℂ_[p]) (c : Continuous ψ) : ∃ ev : MvPowerSeries (Fin (r + 2)) ℤ_[p] →+* ℂ_[p], Continuous ev ∧ ev.toMonoidHom.comp χ = ψ := by
  obtain ⟨ev, k, e, -⟩ := exists_continuous_eval_hasSum (fun i => ψ (x i) - 1) fun i => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ψ ⁻¹' Metric.ball 1 1) (Metric.isOpen_ball.preimage c) (by simp)
    obtain ⟨e, he⟩ : ∃ e, N.toSubgroup.index = p ^ e := fe.1 N.toOpenSubgroup
    have := N.isNormal'
    have := hN (N.toSubgroup.pow_index_mem (x i))
    rw [he, Set.mem_preimage, map_pow, mem_ball_iff_norm] at this
    exact HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ this
  exact ⟨ev, k, continuous_hom_ext_free_generators fe (k.comp u.1) c fun i => by simp [u.2.1, e]⟩
theorem norm_eigenvalue_sub_one_lt_one (ψ : V →* ℂ_[p]) (cψ : Continuous ψ) {c} (m : c ∈ ContinuousTwistedCocycles ψ) (z : Fin (r + 2) → V) (t : ℂ_[p]) (hl : ∀ (l : HomSpace p V) i, l (z i) = l (x i)) (e : ∀ i, c (z i) = t * c (x i)) (c0 : c ≠ 0) : ‖t - 1‖ < 1 := by
  obtain ⟨ev, k, rfl⟩ := exists_eval_comp_eq_character fe u ψ cψ
  obtain ⟨j₀, n0⟩ := not_forall.1 fun a => c0 (funext (cocycle_eq_zero_of_generators_eq_zero fe m a))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c (x i)‖) ⟨j₀, Finset.mem_univ _⟩
  have po : 0 < ‖c (x i)‖ := (norm_pos_iff.2 n0).trans_le (hi j₀ (Finset.mem_univ _))
  have a2 : ∀ j, constantCoeff (d j (z i) - d j (x i)) = 0 := fun j => by
    obtain ⟨l, cl, el⟩ := exists_continuous_hom_of_trivial_cocycle (constantCoeff_universal_character fe u) (eval_comp_mem_cocycles u constantCoeff (WithPiTopology.continuous_constantCoeff _) j)
    rw [map_sub, sub_eq_zero]
    exact (el _).symm.trans ((congrArg _ (hl ⟨l, cl⟩ i)).trans (el _))
  have a3 : (t - 1) * c (x i) = ∑ j, ev (d j (z i) - d j (x i)) * c (x j) := by
    rw [sub_mul, ← e, one_mul, cocycle_eq_sum_foxDerivative fe u ev k m, cocycle_eq_sum_foxDerivative fe u ev k m (x i)]
    simp [sub_mul]
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨i, Finset.mem_univ i⟩ fun j => ev (d j (z i) - d j (x i)) * c (x j)
  have a4 : ‖ev (d j (z i) - d j (x i))‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map k (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (a2 j)))
  rw [← a3, norm_mul, norm_mul] at hj
  exact (le_of_mul_le_mul_right (hj.trans (mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _))) po).trans_lt a4
theorem mvPowerSeries_eq_zero_of_vanish_on_ball {T} (bl : ContainsCharacterBall p T) (f : MvPowerSeries (Fin (r + 2)) ℤ_[p]) (hf : ∀ ev : _ →+* ℂ_[p], Continuous ev → T (ev.toMonoidHom.comp χ) → ev f = 0) : f = 0 := by
  obtain ⟨l₀, k, c₀, B⟩ := bl
  refine dn_low f (fun i => Set.range fun j : ℕ => (((l₀ (x i)).toAdd.appr k + p ^ k * j : ℕ) : ℤ_[p])) (fun i => Set.infinite_range_of_injective fun j j' e =>
    Nat.eq_of_mul_eq_mul_left (pow_pos hp.1.pos k) (Nat.add_left_cancel (Nat.cast_injective e))) fun v m => ?_
  have : ∀ i, ∃ (n : ℕ) (w : ℤ_[p]), (n : ℤ_[p]) = v i ∧ (l₀ (x i)).toAdd + p ^ k * w = n := fun i => by
    obtain ⟨j, e⟩ := m i trivial
    obtain ⟨w, r⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k (l₀ (x i)).toAdd)
    exact ⟨_, j - w, e, by push_cast; linear_combination r⟩
  choose n w n1 n2 using this
  obtain ⟨l, cl, l1⟩ := exists_continuous_hom_padicInt fe w
  have lv : ∀ y, ((l₀ * l ^ p ^ k) y).toAdd = (l₀ y).toAdd + p ^ k * (l y).toAdd := fun y => by simp
  have lx : ∀ i, ((l₀ * l ^ p ^ k) (x i)).toAdd = n i := fun i => by rw [lv, ← n2, l1]
  have lc : Continuous (l₀ * l ^ p ^ k :) := (c₀.mul (cl.pow (p ^ k))).congr fun y => by simp
  replace B := B _ lc fun y => ⟨_, by rw [lv, add_sub_cancel_left]⟩
  generalize l₀ * l ^ p ^ k = L at lx lc B
  obtain ⟨s, cs, hs⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i => (1 + X ()) ^ n i - 1) fun i => by simp
  refine ⟨s, fun i => ∑ j ∈ Finset.range (n i), (1 + X ()) ^ j, cs, dn_one _ (B.mono ?_), fun i => ⟨by rw [hs, ← mul_geom_sum, add_sub_cancel_left], by simp [n1]⟩⟩
  rintro m ⟨θ, ψ, t, e, r⟩
  refine ⟨θ, t, fun ev c v => ?_⟩
  have pw : ∀ (z : ℤ_[p]) (j : ℕ), PadicInt.toZModPow m z = j → θ ^ z.appr m = θ ^ j := fun z j o => pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 o) t.pow_eq_one
  have cψ : Continuous ψ := ((((FinitelyGeneratedFields.et_cont_iff _).1 (continuous_toAdd.comp lc) m).comp fun z => θ ^ z.val).continuous).congr fun y =>
    ((e y).trans (pw _ _ (ZMod.natCast_zmod_val _).symm)).symm
  have q : (ev.comp s).toMonoidHom.comp χ = ψ := continuous_hom_ext_free_generators fe ((c.comp cs).comp u.1) cψ fun i => by
    show ev (s (χ (x i))) = ψ (x i)
    rw [e, lx, pw _ _ (map_natCast _ _), u.2.1]
    simp [hs, v]
  exact hf (ev.comp s) (c.comp cs) (q ▸ r)
open Module Module.End in
theorem fox_vectors_agree {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N] (φ φ' : N →* MulAut V) (c1 : ∀ n, Continuous (φ n)) (c2 : ∀ n, Continuous (φ' n))
    (t1 : ∀ n y (l : HomSpace p V), l (φ n y) = l y) (t2 : ∀ n y (l : HomSpace p V), l (φ' n y) = l y) (bl : ContainsCharacterBall p fun ψ => ∀ᶠ n in 𝓝 1, ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator V, c (φ n y) = c (φ' n y)) :
    ∃ m ≠ 0, ∀ v ∈ PowerCommutatorSubgroup m Set.univ, ∀ y ∈ commutator V, ∀ j, d j (φ v y) = d j (φ' v y) := by
  obtain ⟨m, m0, hm⟩ := smoothVectorsLemma_of projectivePGroupCommutingPowers_holds p ((r + 2) * (r + 2))
  refine ⟨m, m0, fun v hv y my j => sub_eq_zero.1 (mvPowerSeries_eq_zero_of_vanish_on_ball fe u bl _ fun ev k ak => ?_)⟩
  rw [map_sub, sub_eq_zero]
  have md := eval_comp_mem_cocycles u ev k j
  have iv : ∀ φ : N →* MulAut V, (∀ n y (l : HomSpace p V), l (φ n y) = l y) → ∀ n y, ev.toMonoidHom.comp χ (φ n y) = ev.toMonoidHom.comp χ y := fun φ t n y => congrArg ev (u.2.2.1 _ _ (t n y))
  have cψ : Continuous (ev.toMonoidHom.comp χ) := k.comp u.1
  generalize ev.toMonoidHom.comp χ = ψ at ak md iv cψ
  have i : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles ψ).subtype) := (injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (funext (cocycle_eq_zero_of_generators_eq_zero fe c.2 (congrFun z)))
  have : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := .of_injective _ i
  have rk : finrank ℂ_[p] (ContinuousTwistedCocycles ψ) ≤ r + 2 := (LinearMap.finrank_le_finrank_of_injective i).trans_eq (by simp)
  have eg : ∀ (φ : N →* MulAut V) cφ t n c, HasEigenvalue (cocycleRepresentation φ ψ cφ (iv φ t) n) c → ‖c - 1‖ < 1 := fun φ cφ t n c h => by
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact norm_eigenvalue_sub_one_lt_one fe u ψ cψ v.2 (fun i => φ n⁻¹ (x i)) c (fun l i => t _ _ l) (fun i => congrFun (congrArg Subtype.val hv.apply_eq_smul) _) fun z => hv.2 (Subtype.ext z)
  let S : Submodule ℂ_[p] (ContinuousTwistedCocycles ψ) :=
    { carrier := {c | ∀ y ∈ commutator V, c.1 y = 0}
      add_mem' := fun a b y m => by simp [a y m, b y m]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ a y m => by simp [a y m] }
  let σ := (cocycleRepresentation φ' ψ c2 (iv φ' t2)).quotient S fun n c a y m => a _ (mulAut_mem_commutator _ m)
  let τ := (cocycleRepresentation φ ψ c1 (iv φ t1)).linHom σ
  have w3 : ∀ n, τ n S.mkQ = S.mkQ ↔ ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator V, c (φ n y) = c (φ' n y) := fun n => by
    rw [LinearMap.ext_iff, Subtype.forall]
    refine forall₂_congr fun c m => (Submodule.Quotient.eq S).trans ?_
    show (∀ y ∈ commutator V, c (φ n⁻¹⁻¹ (φ' n⁻¹ y)) - c y = 0) ↔ _
    refine ⟨fun h y m => ?_, fun h y m => ?_⟩
    · simpa using sub_eq_zero.1 (h _ (mulAut_mem_commutator (φ' n) m))
    · exact sub_eq_zero.2 (by simpa using h _ (mulAut_mem_commutator (φ' n⁻¹) m))
  have w2 : ∀ n (c : ℂ_[p]), HasEigenvalue (τ n) c → ‖c - 1‖ < 1 := fun n => norm_eigenvalue_sub_one_lt_one_on_linearMap _ (σ n) _ (fun _ _ => rfl) (eg φ c1 t1 n⁻¹) fun c h => eg φ' c2 t2 n c (hasEigenvalue_of_hasEigenvalue_quotient _ _ S.mkQ S.mkQ_surjective (fun _ => rfl) h)
  have w1 : finrank ℂ_[p] (ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] ContinuousTwistedCocycles ψ ⧸ S) ≤ (r + 2) * (r + 2) := by
    rw [finrank_linearMap]
    exact Nat.mul_le_mul rk (S.finrank_quotient_le.trans rk)
  have : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] ContinuousTwistedCocycles ψ ⧸ S) := finiteDimensional_linearMap_space
  generalize S.mkQ = w at w3
  clear_value τ
  let U : Subgroup N :=
    { carrier := {u | τ u w = w}
      one_mem' := by simp
      mul_mem' := fun {u v} (a : τ u w = w) (b : τ v w = w) => show τ (u * v) w = w by rw [map_mul, Module.End.mul_apply, b, a]
      inv_mem' := fun {u} (a : τ u w = w) => show τ u⁻¹ w = w by rw [← congrArg (τ u⁻¹) a, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have := U.quotient_finite_of_isOpen (U.isOpen_of_mem_nhds (g := 1) (ak.mono fun n q => (w3 n).2 q))
  exact (w3 v).1 (hm N _ τ U w w1 U.finiteIndex_of_finite_quotient.1 (fun _ => id) w2 _ (by rw [Set.image_univ]) v hv) _ md y my
end
theorem cocycle_eq_zero_of_commutator_eq_zero {Q R : Type} [Group Q] [CommRing R] [NoZeroDivisors R] {ψ : Q →* R} {e : Q → R} (h : ∀ u v, e (u * v) = e u + ψ u * e v) {a y : Q} (n : ψ a - 1 ≠ 0) (o : ψ y = 1)
    (z : e ⁅a, y * a * y⁻¹⁆ = 0) : e y = 0 := by
  have h1 := h ⁅a, y * a * y⁻¹⁆ (y * a * y⁻¹ * a)
  have h2 := h (y * a * y⁻¹) y
  have b : ψ (y * a * y⁻¹) = ψ a := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have c : ψ ⁅a, y * a * y⁻¹⁆ = 1 := congrArg Units.val (Abelianization.commutator_subset_ker ψ.toHomUnits (Subgroup.commutator_mem_commutator trivial trivial))
  rw [inv_mul_cancel_right, h y, b, o] at h2
  rw [show ⁅a, y * a * y⁻¹⁆ * (y * a * y⁻¹ * a) = a * (y * a * y⁻¹) by rw [commutatorElement_def]; group, h a, h _ a, z, b, c] at h1
  exact (mul_eq_zero_iff_left (mul_ne_zero n n)).1 (by linear_combination -(ψ a - 1) * h2 - h1)
def restrictMulAut {Q N : Type} [Group Q] [Group N] (ρ : N →* MulAut Q) (O : Subgroup Q) (h : ∀ n (y : O), ρ n y ∈ O) : N →* MulAut O where
  toFun n := ⟨⟨fun y => ⟨_, h n y⟩, fun y => ⟨_, h n⁻¹ y⟩, fun y => Subtype.ext (by simp), fun y => Subtype.ext (by simp)⟩, fun a b => Subtype.ext (map_mul (ρ n) a.1 b.1)⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
theorem ballToAllCharacters_of_groupTupleLemma (fo : GroupTupleLemma) : BallToAllCharacters := by
  intro p _ Q _ _ _ _ _ r x p2 fe N _ _ _ _ ρ ρ' O cρ cρ' tr bl
  obtain ⟨s, z, fz⟩ : ∃ (s : ℕ) (z : Fin (s + 2) → O.toSubgroup), IsFreeProPOn₂ p z := fo p Q r x p2 fe O
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨χ, d, u⟩ := exists_universal_character fe
  obtain ⟨χ', d', u'⟩ := exists_universal_character fz
  have c1 : ∀ a, Continuous (ρ a) := fun a => cρ.comp (Continuous.prodMk_right a)
  have c2 : ∀ a, Continuous (ρ' a) := fun a => cρ'.comp (Continuous.prodMk_right a)
  have k1 : ∀ {k}, Tr p O.toSubgroup k → ∀ y : O.toSubgroup, ∃ m : k y ∈ O.toSubgroup, ∀ l : HomSpace p O.toSubgroup, l ⟨_, m⟩ = l y := fun t y => by
    obtain ⟨⟨z, m⟩, rfl, b⟩ := t y
    exact ⟨m, b⟩
  obtain ⟨m, m0, hm⟩ := fox_vectors_agree fz u' (restrictMulAut ρ _ fun n y => (k1 (tr n).1 y).1) (restrictMulAut ρ' _ fun n y => (k1 (tr n).2 y).1) (fun n => ((c1 n).comp continuous_subtype_val).subtype_mk _)
    (fun n => ((c2 n).comp continuous_subtype_val).subtype_mk _) (fun n y => (k1 (tr n).1 y).2) (fun n y => (k1 (tr n).2 y).2) (by
      obtain ⟨l₀, k, c0, b⟩ := bl
      exact ⟨l₀, k, c0, fun l cl n => (b l cl n).mono fun _ ⟨θ, ψ, b1, b2, b3⟩ => ⟨θ, ψ, b1, b2, b3.mono fun n q c mc y my =>
        q c mc y _ _ rfl rfl (congrArg Units.val (Abelianization.commutator_subset_ker ψ.toHomUnits (mulAut_mem_commutator _ my)))⟩⟩)
  refine ⟨m, m0, fun v hv ψ cψ c mc y my => ?_⟩
  obtain ⟨ev, k, rfl⟩ := exists_eval_comp_eq_character fe u ψ cψ
  rw [cocycle_eq_sum_foxDerivative fe u ev k mc, cocycle_eq_sum_foxDerivative fe u ev k mc (ρ' v y)]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun a => ev a * _) (sub_eq_zero.1 ?_)
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := O.toSubgroup.finiteIndex_of_finite_quotient
  have n0 : O.toSubgroup.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have pw := O.toSubgroup.normalCore.pow_index_mem
  generalize O.toSubgroup.normalCore.index = n at n0 pw
  have iv : ∀ k : MulAut Q, Tr p O.toSubgroup k → ∀ y, χ (k y) = χ y := fun k t y => u.2.2.1 _ _ fun l => by
    have : l (k (y ^ n)) = l (y ^ n) := (k1 t ⟨_, Subgroup.normalCore_le _ (pw y)⟩).2 ⟨l.toMonoidHom.comp (Subgroup.subtype _), l.continuous.comp continuous_subtype_val⟩
    rw [map_pow, map_pow, map_pow] at this
    exact pow_left_injective n0 this
  refine cocycle_eq_zero_of_commutator_eq_zero (a := x 0 ^ n) (continuous_and_cocycle_of_mem_Zc₂ (sub_mem (comp_mem_Zc_of_mulHomClass _ (c1 v) (iv _ (tr v).1) (u.2.2.2 j).1) (comp_mem_Zc_of_mulHomClass _ (c2 v) (iv _ (tr v).2) (u.2.2.2 j).1))).2 ?_
    (congrArg Units.val (Abelianization.commutator_subset_ker χ.toHomUnits my)) (sub_eq_zero.2 ?_)
  · rw [map_pow, u.2.1, ← mul_geom_sum, add_sub_cancel_left]
    exact mul_ne_zero (fun e => by simpa using congrArg (coeff (Finsupp.single 0 1)) e) fun e => n0 (by simpa using congrArg constantCoeff e)
  obtain ⟨e, ce, he⟩ := exists_continuous_eval_mvPowerSeries (fun i => χ (z i) - 1) fun i => by simp [constantCoeff_universal_character fe u]
  have q : e.toMonoidHom.comp χ' = χ.comp (Subgroup.subtype _) := continuous_hom_ext_free_generators fz (ce.comp u'.1) (u.1.comp continuous_subtype_val) fun i => by simp [u'.2.1, he]
  have f := cocycle_eq_sum_foxDerivative fz u' e ce (comp_mem_Zc_of_mulHomClass (Subgroup.subtype _) continuous_subtype_val (fun y => (DFunLike.congr_fun q y).symm) (u.2.2.2 j).1)
  have g := hm v hv ⁅⟨_, Subgroup.normalCore_le _ (pw (x 0))⟩, ⟨_, pw (x 0) y⟩⁆ (Subgroup.commutator_mem_commutator trivial trivial)
  exact (f _).trans ((Finset.sum_congr rfl fun i _ => congrArg (fun a => e a * _) (g i)).trans (f _).symm)
end ProPGrothendieck.CurveTowers.A
