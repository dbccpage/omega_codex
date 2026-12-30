import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.MeromorphicFractions
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Disc.ReciprocityFractions
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X Y V : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [TopologicalSpace V] {D : Disc p ι X} {f f' t : ι → X → ℂ_[p]} {v : V → X} {Ψ Ψ' : V → ℂ_[p]} {e k g u w : X → ℂ_[p]}

theorem rad_perturb {S : Type} [CommRing S] {I : Ideal S} (fg : I.FG) (hI : I ≤ Ideal.jacobson ⊥) {c : S} {P r : ι → S}
    (h : I ≤ (Ideal.span (insert c (.range P))).radical) (hr : ∀ J : Ideal S, J.IsPrime → c ∈ J → ∀ i (n : ℕ), r i ∈ J ⊔ I ^ n) :
    I ≤ (Ideal.span (insert c (.range fun i => r i + P i))).radical := by
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h fg
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun J ⟨hJ, pr⟩ => pr.le_of_pow_le (n := n) (Submodule.le_of_le_smul_of_le_jacobson_bot (Submodule.FG.pow fg n) hI (hn.trans ?_))
  rw [Ideal.span_le, Set.insert_subset_iff, Set.range_subset_iff] at hJ ⊢
  refine ⟨Ideal.mem_sup_left hJ.1, fun i => (Ideal.add_mem_iff_right _ ?_).1 (Ideal.mem_sup_left (hJ.2 i))⟩
  rw [smul_eq_mul, ← pow_succ']; exact hr J pr hJ.1 i _

theorem sys_family {E : Disc p κ Y} {w : X × Y → ℂ_[p]} (hw : w ∈ (D.prod E).int) (y : ι → Y) (o : Y) (h : D.IsSys t) :
    D.IsSys fun i x => w (x, y i) - w (x, o) + t i x := by
  have le (y : Y) j a : E.T y j a ∈ padicComplexIntegers₄ p := (mem_int.1 (T_mem j a)).2 y
  obtain ⟨e, he⟩ : ∃ e : Y → (D.prod E).int →+* D.int, ∀ y g x, (e y g).1 x = g.1 (x, y) :=
    ⟨fun y => (isMor_id.prod (ψ := fun _ => y) fun j a => const_mem (le y j a)).hom, fun _ _ _ => rfl⟩
  lift w to (D.prod E).int using hw
  simp only [← he]
  obtain ⟨t, rfl⟩ : ∃ s : ι → D.int, (fun i => (s i).1) = t := ⟨fun i => ⟨_, h.1 i⟩, rfl⟩
  rw [isSys_iff] at h
  show D.IsSys fun i => (e (y i) w - e o w + t i).1
  rw [isSys_iff]
  refine rad_perturb (r := fun i => e (y i) w - e o w) (I := D.defIdeal (padicComplexIntegers₄ p)) (Submodule.fg_span (Set.toFinite _))
    (IsAdicComplete.le_jacobson_bot _) h fun J pr hJ i n => ?_
  generalize y i = y
  have cont y : ∃ m, (D.prod E).defIdeal (padicComplexIntegers₄ p) ^ m ≤ (D.defIdeal (padicComplexIntegers₄ p) ^ n).comap (e y) :=
    Ideal.exists_pow_le_of_le_radical_of_fg (fun g hg => by
      obtain ⟨k, hk⟩ := (mem_radical_iff (e y g) D.nonempty.some).2 (by rw [he]; exact (mem_radical_iff g _).1 (Ideal.le_radical hg))
      exact ⟨k * n, by rw [Ideal.mem_comap, (e y).map_pow, pow_mul]; exact Ideal.pow_mem_pow hk n⟩) (Submodule.fg_span (Set.toFinite _))
  choose m hm using cont
  obtain ⟨g, hg, d⟩ := exists_poly w (max (m y) (m o))
  have small (g : D.int) (c : ℂ_[p]) (h : ∀ x, g.1 x = c) (hc : ‖c‖ < 1) : g ∈ J := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (p_ne (p := p))) hc
    refine pr.mem_of_pow_mem k (J.mem_of_dvd ⟨⟨_, const_mem (c := c ^ k / (p : ℂ_[p])) ?_⟩, ?_⟩ hJ)
    · rw [mem_integers_iff_norm_le_one₅, norm_div, norm_pow]; exact div_le_one_of_le₀ hk.le (norm_nonneg _)
    · ext x; simp [h, mul_div_cancel₀ _ (p_ne (p := p))]
  obtain ⟨T, hT⟩ : ∃ T : Subring (D.prod E).int, ∀ g, g ∈ T ↔ e y g - e o g ∈ J :=
    ⟨((Ideal.Quotient.mk J).comp (e y)).eqLocus ((Ideal.Quotient.mk J).comp (e o)), fun _ => Ideal.Quotient.eq⟩
  obtain ⟨g', gT, gg⟩ : g.1 ∈ T.map (Subring.subtype _) := by
    refine Subring.closure_le.2 ?_ hg
    rintro _ (⟨c, hc, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨⟨_, const_mem hc⟩, (hT _).2 (small _ 0 (by simp [he]) (by simp)), rfl⟩
    rw [← Symb.prod_pows]
    refine Subring.prod_mem _ fun j _ => ⟨⟨_, T_mem j (a j)⟩, (hT _).2 ?_, rfl⟩
    generalize a j = b
    rcases j with j | j
    · exact small _ 0 (by simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, he]; exact fun _ => sub_self _) (by simp)
    rcases (PInvertedNaturals.nonneg b).eq_or_lt with rfl | b0
    · exact small _ 0 (by simp [he]) (by simp)
    have lt y : ‖E.T y j b‖ < 1 := by
      rw [norm_addChar]; exact Real.rpow_lt_one (norm_nonneg _) (E.lt _ _) (by exact_mod_cast b0)
    exact J.sub_mem (small _ _ (he _ _) (lt y)) (small _ _ (he _ _) (lt o))
  obtain rfl : g' = g := Subtype.ext gg
  refine Submodule.mem_sup.2 ⟨e y g' - e o g', (hT _).1 gT, e y (w - g') - e o (w - g'), Ideal.sub_mem _ ?_ ?_, ?_⟩
  · exact Ideal.mem_comap.1 (hm y (Ideal.pow_le_pow_right (le_max_left _ (m o)) d))
  · exact Ideal.mem_comap.1 (hm o (Ideal.pow_le_pow_right (le_max_right (m y) _) d))
  rw [(e y).map_sub, (e o).map_sub]; ring

theorem attained (α : M p ι) : ∃ a, ‖α a‖ = ‖α‖ := by
  by_cases h : α = 0
  · exact ⟨Symb.onePole, by simp [h]⟩
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 h
  obtain ⟨a, ha⟩ := (map_continuous α).norm.exists_forall_ge' b ((zero_at_infty α).norm.eventually (eventually_le_nhds (by simpa using hb)))
  exact ⟨a, (Symb.apply_le α a).antisymm (M.norm_le_iff.2 ha)⟩

theorem value_le (h : D.IsSys t) (hg : g ∈ D.hol) {x : X} (hx : ∀ i, t i x = 0) : ‖g x‖ ≤ ‖D.mul g (D.inv t)‖ := by
  obtain ⟨a, ha⟩ := attained (D.mul g (D.inv t))
  obtain ⟨r, hr, e⟩ := (h.norm_le_iff hg _).1 ha.ge
  rw [sub_eq_zero.1 (vanish e hx), Pi.smul_apply, norm_smul, ha]
  exact mul_le_of_le_one_right (norm_nonneg _) (Symb.le_one hr x)

theorem add_frob {a b : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖(a + b) ^ p - (a ^ p + b ^ p)‖ ≤ ‖(p : ℂ_[p])‖ := by
  lift a to padicComplexIntegers₄ p using ha
  lift b to padicComplexIntegers₄ p using hb
  obtain ⟨r, h⟩ := exists_add_pow_prime_eq hp.out a b
  exact (LF.dvd_iff (a := (p : padicComplexIntegers₄ p)) (b := (a + b) ^ p - (a ^ p + b ^ p))).1 ⟨a * b * r, by rw [h]; ring⟩

variable (p) in
def graph : Subring (ℂ_[p] × ℂ_[p]) where
  carrier := {x | ‖x.1‖ ≤ 1 ∧ ‖x.1 ^ p - x.2‖ ≤ ‖(p : ℂ_[p])‖}
  zero_mem' := by simp [hp.out.ne_zero]
  one_mem' := by simp
  add_mem' h k := ⟨Symb.ultra h.1 k.1, le_of_eq_of_le (congrArg _ (by dsimp; ring)) (Symb.ultra (add_frob h.1 k.1) (Symb.ultra h.2 k.2))⟩
  neg_mem' h := have k := (norm_neg _).trans_le h.1
    ⟨k, le_of_eq_of_le ((norm_sub_rev _ _).trans (congrArg _ (by simp [hp.out.ne_zero]; ring))) (Symb.ultra (add_frob h.1 k) h.2)⟩
  mul_mem' h k := have m := (padicComplexIntegers₄ p).pow_mem k.1 p
    ⟨Symb.mul_le h.1 k.1, le_of_eq_of_le (congrArg _ (by dsimp; ring))
      (Symb.ultra (Symb.mul_le ((padicComplexIntegers₄ p).pow_mem h.1 p) k.2) (Symb.mul_le (Symb.ultra_sub (mem_integers_iff_norm_le_one₅.1 m) (k.2.trans p_lt.le)) h.2))⟩

theorem pow_graph {a : ℂ_[p]} (h : ‖a‖ ≤ 1) : (a, a ^ p) ∈ graph p := ⟨h, by simp⟩

theorem root (hg : g ∈ D.int) : ∃ r ∈ D.int, ∀ x, (r x, g x) ∈ graph p := by
  have p0 := hp.out.ne_zero
  have (a : ι → PInvertedNaturals p) : ∃ r ∈ D.int, ∀ x, r x ^ p = D.coeff g a * D.mon a x := by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (D.coeff g a) hp.out.pos
    have c1 : c ∈ padicComplexIntegers₄ p := (pow_le_one_iff_of_nonneg (norm_nonneg c) p0).1 (by rw [← norm_pow, hc]; exact Symb.coeff_le hg a)
    refine ⟨_, mul_mem (const_mem c1) (mon_mem fun i => ppow p (-1) * a i), fun x => ?_⟩
    have (b : PInvertedNaturals p) : p • (ppow p (-1) * b) = b := Subtype.ext (by show p • ((p : ℚ) ^ (-1 : ℤ) * b) = b.1; simp [p0])
    simp only [Pi.mul_apply, mul_pow, hc, mon, ← Finset.prod_pow, ← AddChar.map_nsmul_eq_pow, this]
  choose r hr e using this
  have S := isSeries_coeff (mem_hol hg)
  have null (ρ) (hρ : ρ < 1) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ a in cofinite, ∀ x, D.rad x ≤ ρ → ‖r a x‖ < ε := by
    obtain ⟨ρ', h, h1⟩ := exists_between (max_lt hρ one_pos)
    rw [max_lt_iff] at h
    filter_upwards [(S.conv ρ' h.2 h1).eventually (eventually_lt_nhds (pow_pos hε p))] with a ha x hx
    refine lt_of_pow_lt_pow_left₀ p hε.le (lt_of_le_of_lt ?_ ha)
    rw [← norm_pow, e]; exact ((Bd.const _).mul (.mon h.2 a)).2 x (hx.trans h.1.le)
  have (x : X) : Summable (r · x) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Metric.tendsto_nhds.2 fun ε hε => (null _ (D.rad_lt x) ε hε).mono fun a h => by simpa using h x le_rfl)
  choose R hR using this
  refine ⟨R, Approx.mem fun ρ hρ ε hε => ?_, fun x => ?_⟩
  · have F := eventually_cofinite.1 (null ρ hρ ε hε)
    refine ⟨∑ a ∈ F.toFinset, r a, Subring.sum_mem _ fun a _ => hr a, fun x hx => ?_⟩
    rw [Finset.sum_apply]
    exact tail (hR x) _ hε.le fun a ha => (not_not.1 (mt F.mem_toFinset.2 ha) x hx).le
  · have : IsClosed (graph p : Set (ℂ_[p] × ℂ_[p])) := (isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le ((continuous_fst.pow p).sub continuous_snd).norm continuous_const)
    exact this.mem_of_tendsto ((hR x).prodMk (S.sum x)) (.of_forall fun s => Subring.sum_mem _ fun a _ => by
      rw [← e]; exact pow_graph (Symb.le_one (hr a) x))

theorem sys_frob (h : D.IsSys t) : D.IsSys fun i => (t i + 1) ^ p - 1 := by
  choose r hr using fun i => exists_add_pow_prime_eq hp.out (⟨t i, h.1 i⟩ : D.int) 1
  convert RF.perturb (h.pow fun _ => p) fun i => mul_mem (h.1 i) (r i).2 with i
  have := congrArg Subtype.val (hr i)
  push_cast at this
  rw [this]; ext; simp; ring

theorem frob_le (h : D.IsSys t) (he : e ∈ D.hol) (idem : e * (e - 1) ∈ D.ideal fun i => (t i + 1) ^ p - 1) {ν : ℝ}
    (hν : ‖D.mul e (D.inv fun i => (t i + 1) ^ p - 1)‖ = ν) (h1 : 1 ≤ ν) :
    ‖D.mul e (D.inv t)‖ ^ p ≤ max ν (‖(p : ℂ_[p])‖ * ν ^ p) := by
  have p0 := hp.out.ne_zero
  have s := sys_frob h
  obtain ⟨c, rfl⟩ : ∃ c : ℂ_[p], ‖c‖ = ν := (attained _).elim fun _ h => ⟨_, h.trans hν⟩
  have c0 := norm_pos_iff.1 (one_pos.trans_le h1)
  obtain ⟨r, hr, q⟩ := (s.norm_le_iff he c).1 hν.le
  have d : c / c ^ p ∈ padicComplexIntegers₄ p := by
    rw [mem_integers_iff_norm_le_one₅, norm_div, norm_pow]; exact div_le_one_of_le₀ (le_self_pow₀ h1 p0) (by positivity)
  have alg (S : Type) [CommRing S] (I : Ideal S) (e y : S) (h : e * (e - 1) ∈ I) (k : e - y ∈ I) : y ^ p - y ∈ I := by
    rw [mul_sub_one] at h
    rw [← Ideal.Quotient.eq] at h k ⊢
    rw [map_pow, ← k]; exact IsIdempotentElem.pow_eq (a := Ideal.Quotient.mk I e) h p0
  have := s.mem_span_int (sub_mem (pow_mem hr p) (mul_mem (const_mem d) hr))
    (ofEq (lmul (cmem (c ^ p)⁻¹) (mem_holomorphicIdeal.1 (alg _ (holomorphicIdeal _) ⟨e, he⟩ ⟨_, smul_mem_hol c (mem_hol hr)⟩ (mem_holomorphicIdeal.2 idem) q)))
      (by ext; simp [mul_pow]; field_simp))
  have span (S W : Type) [CommRing S] [AddCommGroup W] {_ : Module S W} (x : W) (y : ι → W) (h : x ∈ Submodule.span S (.range y)) :=
    (Submodule.mem_span_range_iff_exists_fun S).1 h
  obtain ⟨b, (hb : ∑ i, (b i).1 * ((t i + 1) ^ p - 1) = _)⟩ := span _ _ _ _ this
  choose ρ hρ gr using fun i => root (b i).2
  obtain ⟨B, B0, hB⟩ : ∃ B ≥ 0, B ^ p = max ‖c‖ (‖(p : ℂ_[p])‖ * ‖c‖ ^ p) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) p0⟩
  have m : ∑ i, ρ i * t i ∈ D.ideal t := sum_mem fun i _ => lmul (mem_hol (hρ i)) (gen i)
  rw [← hB]; gcongr
  refine norm_of_bd h (u := c • (r - ∑ i, ρ i * t i)) ⟨smul_mem_hol _ (sub_mem (mem_hol hr) (toHol m fun i => mem_hol (h.1 i))),
    fun x _ => le_of_pow_le_pow_left₀ p0 B0 ?_⟩ (ofEq (add_mem (incl q fun i => ?_) (lmul (cmem c) m)) (by ext; dsimp; ring))
  · have G : ((r - ∑ i, ρ i * t i) x, c / c ^ p * r x) ∈ graph p := by
      convert sub_mem (pow_graph (Symb.le_one hr x)) (Subring.sum_mem _ (t := .univ) fun i _ => mul_mem (gr i x)
        (sub_mem (pow_graph (Symb.le_one (add_mem (h.1 i) (one_mem _)) x)) (one_mem _))) using 1
      have := congrFun hb x
      simp at this
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, this]
    rw [hB, ← norm_pow, Pi.smul_apply, smul_eq_mul]
    generalize (r - ∑ i, ρ i * t i) x = y at G
    refine le_of_eq_of_le (congrArg _ ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (Symb.mul_le (Symb.le_one hr x) (le_refl ‖c‖)) (norm_mul_le_of_le G.2 (norm_pow c p).le)))
    dsimp only; field_simp; ring
  · exact ofEq (lmul (Subring.sum_mem _ (t := .range p) fun j _ => pow_mem (add_mem (mem_hol (h.1 i)) (one_mem _)) j) (gen i))
      (by rw [← geom_sum_mul, add_sub_cancel_right])

end ArtinSoluble.C.Rec.Disc.ReciprocityFractions
