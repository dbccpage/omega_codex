import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.WiebeDescent
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Disc.ReciprocityFractions
variable {p : ℕ} [Fact p.Prime] {ι X V : Type} [Fintype ι] [TopologicalSpace V] {R : Subring ℂ_[p]} [hR : IsRingOfIntegersOfClosed R]
  {e g u w r P Q A : X → ℂ_[p]}

theorem retract (hc : IsCompact (R : Set ℂ_[p])) : ∃ l : padicComplexIntegers₄ p →+ ℂ_[p], (∀ x, l x ∈ R) ∧ l 1 = 1 ∧
    (∀ r x : padicComplexIntegers₄ p, r.1 ∈ R → l (r * x) = r * l x) ∧ ∀ x, ‖l x‖ ≤ ‖(p : ℂ_[p])‖⁻¹ * ‖x‖ := by
  classical
  choose N N1 m hN m1 using fun s : Finset (padicComplexIntegers₄ p) =>
    Symb.exists_retract R (Subtype.val '' (s : Set (padicComplexIntegers₄ p))) (Set.toFinite _) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (padicComplexIntegers₄ p)))
  obtain ⟨F, FR, hF⟩ : ∃ F : ℂ_[p] → Finset (padicComplexIntegers₄ p) → ℂ_[p], (∀ x s, F x s ∈ R) ∧ ∀ s (x : N s), F x s = m s x :=
    ⟨fun x s => (if h : x ∈ N s then m s ⟨x, h⟩ else 0 : R), fun _ _ => Subtype.prop _, fun s x => by simp⟩
  have ev (x : padicComplexIntegers₄ p) : ∀ᶠ s in U, x.1 ∈ N s := hU ((eventually_ge_atTop {x}).mono fun s h => hN s ⟨x, h (by simp), rfl⟩)
  have (x : padicComplexIntegers₄ p) : ∃ l ∈ R, Tendsto (F x) U (𝓝 l) := hc.ultrafilter_le_nhds' (U.map (F x)) (mem_map.2 (univ_mem' (FR x)))
  choose l lR hl using this
  have lm (r x : padicComplexIntegers₄ p) (hr : r.1 ∈ R) : l (r * x) = r * l x :=
    tendsto_nhds_unique_of_eventuallyEq (hl _) ((hl x).const_mul _) ((ev x).mono fun s h =>
      (hF s ((⟨r, hr⟩ : R) • ⟨x, h⟩)).trans (by simp only [(m s).map_smul, hF s ⟨x, h⟩]; rfl))
  refine ⟨.mk' l fun x y => tendsto_nhds_unique_of_eventuallyEq (hl _) ((hl x).add (hl y)) ?_, lR,
    tendsto_nhds_unique (hl 1) (tendsto_const_nhds.congr fun s => .symm ((hF s ⟨1, N1 s⟩).trans (by rw [m1]; rfl))), lm, fun x => ?_⟩
  · filter_upwards [ev x, ev y] with s h k
    rw [hF s ⟨x, h⟩, hF s ⟨y, k⟩, ← R.coe_add, ← (m s).map_add, ← hF]; rfl
  have p0 := norm_pos_iff.2 (p_ne (p := p))
  show ‖l x‖ ≤ _
  rcases eq_or_ne x 0 with rfl | x0
  · simpa using lm 0 0 R.zero_mem
  obtain ⟨k, k1, k2⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 x0) x.2 p0 p_lt
  obtain ⟨y, rfl⟩ : ∃ y : padicComplexIntegers₄ p, p ^ k * y = x := ⟨⟨x / p ^ k, IsRingOfIntegersOfClosed.div _ x.2 _ (pow_mem (natCast_mem _ p) k) (by simpa using k2)⟩,
    Subtype.ext (mul_div_cancel₀ _ (pow_ne_zero k p_ne))⟩
  rw [le_inv_mul_iff₀ p0, lm _ _ (pow_mem (natCast_mem R p) k)]
  refine le_trans ?_ k1.le
  push_cast
  rw [norm_mul, norm_pow, ← mul_assoc, ← pow_succ']
  exact mul_le_of_le_one_right (by positivity) (hR.le (lR y))

theorem project (D : Disc p ι X) (hc : IsCompact (R : Set ℂ_[p])) : ∃ L : D.int → X → ℂ_[p], (∀ g, L g ∈ D.holIn R) ∧
    (∀ f g, L (f + g) = L f + L g) ∧ ∀ f : D.int, f.1 ∈ D.holIn R → L f = f ∧ ∀ g, L (f * g) = f * L g := by
  obtain ⟨l, lR, l1, lm, lb⟩ := retract hc
  let c (g : D.int) a : padicComplexIntegers₄ p := ⟨_, coeff_mem IsRingOfIntegersOfClosed.closed g.2 a⟩
  have (g : D.int) := D.exists_isSeries (c := fun a => l (c g a)) fun ρ h0 h1 => by
    have := ((isSeries_coeff (mem_hol g.2)).conv ρ h0 h1).const_mul ‖(p : ℂ_[p])‖⁻¹
    rw [mul_zero] at this
    exact squeeze_zero (fun _ => by positivity) (fun a => by rw [← mul_assoc]; gcongr; exact lb _) this
  choose L hL using this
  have m g := (hL g).mem fun _ => lR _
  have ext {g u} (hu : u ∈ D.holIn R) (h : ∀ a, l (c g a) = D.coeff u a) : L g = u :=
    funext fun x => ((hL g).sum x).unique (by simpa only [h] using (isSeries_coeff (mem_hol hu)).sum x)
  refine ⟨L, m, fun f g => ext (add_mem (m f) (m g)) fun a => ?_, fun f hf => ⟨ext hf fun a => ?_,
    fun g => ext (mul_mem hf (m g)) fun a => ?_⟩⟩
  · rw [coeff_add (mem_hol (m f)) (mem_hol (m g)), (hL f).coeff_eq, (hL g).coeff_eq, Pi.add_apply, ← l.map_add]
    exact congrArg l (Subtype.ext (congrFun (coeff_add (mem_hol f.2) (mem_hol g.2)) a))
  · simpa [l1] using lm (c f a) 1 (coeff_mem hR.closed hf a)
  · have : HasSum (fun b : (ι → PInvertedNaturals p) × (ι → PInvertedNaturals p) => if b.1 + b.2 = a then c f b.1 * c g b.2 else 0) (c (f * g) a) :=
      (IsInducing.hasSum_iff (g := (padicComplexIntegers₄ p).subtype) .subtypeVal _ _).1
        ((coeff_mul (mem_hol f.2) (mem_hol g.2) a).congr_fun fun b => by dsimp only [Function.comp]; split_ifs <;> rfl)
    refine (this.map l (AddMonoidHomClass.continuous_of_bound l _ lb)).unique ((coeff_mul (mem_hol hf) (mem_hol (m g)) a).congr_fun fun b => ?_)
    rw [(hL g).coeff_eq]; dsimp only [Function.comp]; split_ifs
    exacts [lm _ _ (coeff_mem hR.closed hf _), l.map_zero]

theorem descend {D : Disc p ι X} (hc : IsCompact (R : Set ℂ_[p])) (hu : u ∈ D.holIn R) (hw : w ∈ D.holIn R) (hP : P ∈ D.holIn R)
    (a b : D.int) (h : u = w * a + P * b) : ∃ a ∈ D.holIn R, ∃ b ∈ D.holIn R, u = w * a + P * b := by
  obtain ⟨L, m, La, Lm⟩ := project D hc
  lift u to D.int using holIn_mono hR.le hu
  lift w to D.int using holIn_mono hR.le hw
  lift P to D.int using holIn_mono hR.le hP
  exact ⟨_, m a, _, m b, by rw [← (Lm u hu).1, ← (Lm w hw).2, ← (Lm P hP).2, ← La]; exact congrArg L (Subtype.ext h)⟩

variable {D : Disc p (Fin 1) X}

theorem mem_one : u ∈ D.ideal (fun _ : Fin 1 => P) ↔ ∃ g ∈ D.hol, u = g * P :=
  ⟨fun h => let ⟨g, hg, e⟩ := combo h; ⟨_, hg 0, by simpa using e⟩, fun ⟨_, hg, e⟩ => ofEq (lmul hg (gen 0)) e⟩

theorem descend_one (hc : IsCompact (R : Set ℂ_[p])) (s : D.IsSys fun _ => P) (hu : u ∈ D.holIn R) (hw : w ∈ D.holIn R)
    (hP : P ∈ D.holIn R) (hr : r ∈ D.int) (h : u - w * r ∈ D.ideal fun _ : Fin 1 => P) :
    ∃ a ∈ D.holIn R, ∃ b ∈ D.holIn R, u = w * a + P * b := by
  have (S W : Type) [CommRing S] [AddCommGroup W] {_ : Module S W} (x y : W) (h : x ∈ Submodule.span S (.range fun _ : Fin 1 => y)) :
      ∃ b : S, b • y = x := by rwa [Set.range_const, Submodule.mem_span_singleton] at h
  obtain ⟨b, (e : b.1 * P = _)⟩ := this _ _ _ _ (s.mem_span_int (sub_mem (holIn_mono hR.le hu) (mul_mem (holIn_mono hR.le hw) hr)) h)
  exact descend hc hu hw hP ⟨r, hr⟩ b (by linear_combination -e)

theorem sys_mul (h : D.IsSys fun _ => P) (k : D.IsSys fun _ => Q) : D.IsSys fun _ => P * Q := by
  lift P to D.int using h.1 0
  lift Q to D.int using k.1 0
  have (S : Type) [CommRing S] (I : Ideal S) (c P Q : S) (h : I ≤ (Ideal.span (insert c (.range fun _ : Fin 1 => P))).radical)
      (k : I ≤ (Ideal.span (insert c (.range fun _ : Fin 1 => Q))).radical) :
      I ≤ (Ideal.span (insert c (.range fun _ : Fin 1 => P * Q))).radical := by
    simp only [Ideal.radical_eq_sInf, le_sInf_iff, Set.mem_setOf_eq, Ideal.span_le, Set.range_const, Set.pair_subset_iff] at h k ⊢
    exact fun J ⟨⟨a, b⟩, pr⟩ => (pr.mem_or_mem b).elim (fun b => h J ⟨⟨a, b⟩, pr⟩) fun b => k J ⟨⟨a, b⟩, pr⟩
  exact (isSys_iff fun _ => P * Q).2 (this _ _ _ _ _ ((isSys_iff fun _ => P).1 h) ((isSys_iff fun _ => Q).1 k))

theorem sys_add (h : D.IsSys fun _ => P) {c : ℂ_[p]} (hc : ‖c‖ < 1) : D.IsSys fun _ x => c + P x := by
  obtain ⟨hP, ε, h1, a, A, h0, hA, h⟩ := h
  refine ⟨fun i => add_mem (const_mem (mem_integers_iff_norm_le_one₅.2 hc.le)) (hP i), _, max_lt h1 hc, a, A, le_max_of_le_left h0, hA, fun i x => ?_⟩
  refine le_of_eq_of_le ?_ ((IsUltrametricDist.norm_add_le_max _ (-(A i 0 x * c))).trans (max_le_max (h i x) ?_))
  · congr 1; simp [Matrix.mulVec, dotProduct]; ring
  · rw [norm_neg, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ((mem_int.1 (hA i 0)).2 x)

theorem mul_eq_iff (h : D.IsSys fun _ => P) (hu : u ∈ D.hol) (hw : w ∈ D.hol) :
    D.mul u (D.inv fun _ => P) = D.mul w (D.inv fun _ => P) ↔ u - w ∈ D.ideal fun _ : Fin 1 => P := by
  have := h.isFin.add_mul (sub_mem hu hw) hw
  rw [sub_add_cancel] at this
  rw [this, add_eq_right, ← norm_le_zero_iff, ← norm_zero (E := ℂ_[p]), h.norm_le_iff (sub_mem hu hw)]
  simp only [zero_smul, sub_zero]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, zero_mem _, h⟩⟩

theorem mul_smul_left {α : M p (Fin 1)} (h : D.IsFin α) (c : ℂ_[p]) (hu : u ∈ D.hol) : D.mul (c • u) α = c • D.mul u α :=
  (h.mul_mul (cmem c) hu).trans (mul_const _ _)

theorem cross (h : D.IsSys fun _ => P) (k : D.IsSys fun _ => Q) (hu : u ∈ D.hol) (hw : w ∈ D.hol)
    (e : D.mul u (D.inv fun _ => Q) = D.mul w (D.inv fun _ => P)) : u * P - w * Q ∈ D.ideal fun _ : Fin 1 => P * Q := by
  have {P Q} (h : D.IsSys fun _ => P) (k : D.IsSys fun _ => Q) : D.mul P (D.inv fun _ => P * Q) = D.inv fun _ => Q := by
    have : (Matrix.of fun _ _ : Fin 1 => P).mulVec (fun _ => Q) = fun _ => P * Q := by ext1; simp [Matrix.mulVec, dotProduct]
    rw [inv_eq_mul_det k.1 (A := .of fun _ _ => P) (fun i _ => h.1 i) (by rw [this]; exact sys_mul h k), this, Matrix.det_fin_one]; rfl
  have s := sys_mul h k
  have a := mem_hol (h.1 0)
  have b := mem_hol (k.1 0)
  rwa [← mul_eq_iff s (mul_mem hu a) (mul_mem hw b), s.isFin.mul_mul hu a, s.isFin.mul_mul hw b, this h k, mul_comm P, this k h]

theorem frac_one {v : V → X} {Ψ : V → ℂ_[p]} (h : D.FractionHypotheses (fun _ => A * P) v Ψ u w) (s : D.IsSys fun _ => P) (hA : A ∈ D.hol)
    (he : e ∈ D.hol) (sep : IsSeparableRootModulo D (fun _ => P) e) (h0 : ∀ a, P (v a) = 0 → (A * w) (v a) ≠ 0 ∧ e (v a) = Ψ a)
    (h1 : ∀ a, P (v a) ≠ 0 → Ψ a = 0) : ∃ t ∈ D.hol, t * (A * w) - 1 ∈ D.ideal (fun _ : Fin 1 => P) ∧
      D.frac (fun _ => A * P) v Ψ u w = D.mul (t * (e * u)) (D.inv fun _ => P) := by
  obtain ⟨t, ht, k1⟩ := invert h.1 s (mul_mem hA h.5) fun a z => (h0 a (z 0)).1
  rw [sup_eq_right.2 fun _ h => incl h fun _ => mem_one.2 ⟨A, hA, rfl⟩] at k1
  have tw := mul_mem ht h.5
  have kP : t * (A * w) * P ∈ D.ideal fun _ : Fin 1 => A * P := mem_one.2 ⟨_, tw, by ring⟩
  have I := idem_cut s k1 fun _ => kP
  have G := mul_mem (mul_mem ht hA) h.4
  have ke := mul_mem I.1 he
  refine ⟨t, ht, k1, h.frac_eq ⟨_, _, G, ⟨ke, (sepa_iff_forall_isMaximal ke).2 fun m hm => ?_, I.3.mul he⟩, funext fun a => ?_,
    ofEq (lmul (mul_mem he h.4) I.2) (by ring), h.1.mem, mul_mem ke G, _, _, .of fun _ _ => t * w, s, fun _ _ => tw, k1,
    fun _ => by simp [Matrix.mulVec, dotProduct]; ring, fun _ => ofEq (lmul (mul_mem he G) kP) (by ring), ?_⟩⟩
  · by_cases km : ⟨_, I.1⟩ ∈ m
    · exact ⟨0, 1 - ⟨_, I.1⟩, fun h => hm.ne_top (m.eq_top_iff_one.2 ((m.sub_mem_iff_left km).1 h)),
        ofEq (neg_mem (lmul he I.2)) (by ext; simp; ring)⟩
    · obtain ⟨c, y, ym, hy⟩ := (sepa_iff_forall_isMaximal he).1 sep m hm
      exact ⟨c, _, hm.isPrime.mul_notMem km ym, ofEq (add_mem (kills hy fun _ => kP) (lmul (mul_mem y.2 he) I.2)) (by push_cast; ring)⟩
  · generalize t * (A * w) = k at k1 kP
    by_cases z : P (v a) = 0
    · simp [(h0 a z).2, sub_eq_zero.1 (vanish k1 fun _ => z)]
    · simp [h1 a z, (mul_eq_zero.1 (vanish kP (h.1.zero · a))).resolve_right z]
  · have m := mul_mem ht (mul_mem he h.4)
    rw [Matrix.det_fin_one, Matrix.of_apply, mul_eq_iff s m (mul_mem (mul_mem ke G) tw)]
    exact ofEq (neg_mem (lmul (mul_mem m (add_mem I.1 (one_mem _))) k1)) (by ring)

open Polynomial in
theorem hermite {F : Type} [Field F] [IsAlgClosed F] {G : Polynomial F} (hG : G ≠ 0) (ψ : F → F) :
    ∃ (H : Polynomial F) (s : Finset F), G ∣ ∏ c ∈ s, (H - .C c) ∧ ∀ y, G.eval y = 0 → H.eval y = ψ y := by
  classical
  obtain ⟨H, h⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun y : G.roots.toFinset => .span {(.X - .C y.1 : Polynomial F) ^ G.roots.count y.1})
    (fun a b ab => (Ideal.isCoprime_span_singleton_iff _ _).2 (pairwise_coprime_X_sub_C Subtype.val_injective ab).pow) fun y => .C (ψ y)
  simp only [Ideal.mem_span_singleton, Subtype.forall] at h
  refine ⟨H, G.roots.toFinset.image ψ, ?_, fun y hy => ?_⟩
  · refine (dvd_of_eq (IsAlgClosed.splits G).eq_prod_roots).trans ((C_mul_dvd (leadingCoeff_ne_zero.2 hG)).2 ?_)
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ ab => ?_) fun y hy => ?_
    · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 ab).isUnit).pow
    · have := Finset.dvd_prod_of_mem (fun c : F => H - Polynomial.C c) (Finset.mem_image_of_mem ψ hy)
      exact (h y hy).trans this
  · have := (mem_roots hG).2 hy
    simpa [sub_eq_zero] using dvd_iff_isRoot.1 ((dvd_pow_self _ (Multiset.count_ne_zero.2 this)).trans (h y (Multiset.mem_toFinset.2 this)))

end ArtinSoluble.C.Rec.Disc.ReciprocityFractions
