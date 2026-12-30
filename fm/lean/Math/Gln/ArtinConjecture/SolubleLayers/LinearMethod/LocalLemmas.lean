import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm

noncomputable section
namespace ArtinSoluble.L.BaseAux
open Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem quad_ring {O k : Type} [CommRing O] [IsDomain O] [Field k] [CharP k p] (p2 : p ≠ 2) (f : O →+* k) (σ : O →+* O)
    (hσ : ∀ x, f x = 0 → f (σ x) = 0) {r y : O} {c : ℤ} (hr : r ^ 2 = c) (hc : ¬ IsSquare (c : ZMod p)) (hy : y ^ (p - 1) = -1) :
    σ r = r ↔ ∀ z, z ^ p ^ 2 = z → σ z = z := by
  have odd := hp.out.odd_of_ne_two p2
  have two : (2 : k) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq k p])
  have fix (x) (h : f x ^ p = f x) : f (σ x) = f x := by
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p k).1 ((Subfield.mem_bot_iff_pow_eq_self k p).2 h)
    simpa [sub_eq_zero, hn] using hσ (x - n) (by simp [hn])
  have c0 : (c : ZMod p) ≠ 0 := fun e => hc (e ▸ IsSquare.zero)
  have neg {x : k} (h : x ^ (p - 1) = -1) : x ≠ 0 ∧ x ^ p = -x :=
    ⟨ne_zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt) (by simp [h]), by rw [← pow_sub_one_mul hp.out.ne_zero, h, neg_one_mul]⟩
  obtain ⟨r0, rp⟩ := neg (x := f r) (by
    have := congrArg (ZMod.castHom dvd_rfl k)
      ((ZMod.pow_div_two_eq_neg_one_or_one p c0).resolve_left (mt (ZMod.euler_criterion p c0).2 hc))
    rw [map_pow, map_intCast, map_neg, map_one] at this
    rwa [show p - 1 = 2 * (p / 2) by grind, pow_mul, ← map_pow, hr, map_intCast])
  refine ⟨fun h z hz => ?_, fun h => ?_⟩
  · have zz : (f z ^ p) ^ p = f z := by rw [← pow_mul, ← sq, ← map_pow, hz]
    have a := fix (z + z ^ p) (by rw [map_add, map_pow, add_pow_char, zz, add_comm])
    have b := fix (r * (z - z ^ p)) (by rw [map_mul, map_sub, map_pow, mul_pow, sub_pow_char, zz, rp]; ring)
    simp only [map_add, map_sub, map_mul, h] at a b
    have e : f (σ z) = f z := mul_left_cancel₀ two (by linear_combination a + mul_left_cancel₀ r0 b)
    by_contra ne
    have := geom_sum₂_mul (σ z) z (p ^ 2)
    rw [← σ.map_pow z (p ^ 2), hz, mul_eq_right₀ (sub_ne_zero.2 ne)] at this
    simpa [e, geom_sum₂_self] using congrArg f this
  · obtain ⟨y0, yp⟩ := neg (x := f y) (by simpa using congrArg f hy)
    have e : y ^ p = -y := by rw [← pow_sub_one_mul hp.out.ne_zero, hy, neg_one_mul]
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hr, map_intCast])).resolve_right fun n => mul_ne_zero two (mul_ne_zero r0 y0) ?_
    have b := fix (r * y) (by rw [map_mul, mul_pow, rp, yp]; ring)
    simp only [map_mul, n, map_neg, h y (by rw [sq, pow_mul, e, odd.neg_pow, e, neg_neg])] at b
    linear_combination -b

variable {r : PadicAlgCl p} {c : ℤ}

theorem norm_le_of_pow {n} (n0 : n ≠ 0) (hr : r ^ n = c) : ‖r‖ ≤ 1 :=
  (pow_le_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, hr]; exact IsUltrametricDist.norm_intCast_le_one _ _)

theorem quad (p2 : p ≠ 2) (hr : r ^ 2 = c) (hc : ¬ IsSquare (c : ZMod p)) (s : PadicAbsoluteGaloisGroup₂ p) : s r = r ↔ ∀ z, z ^ p ^ 2 = z → s z = z := by
  let O := (NormedField.valuation (K := PadicAlgCl p)).valuationSubring
  have mem {x} (h : ‖x‖ ≤ 1) : x ∈ O := h
  have ns (x) : ‖s x‖ = ‖x‖ := (spectralNorm_eq_of_equiv s x).symm
  have res (x : O) : IsLocalRing.residue O x = 0 ↔ ‖x.1‖ < 1 :=
    (IsLocalRing.residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff _ _)
  have : CharP (IsLocalRing.ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((res p).2 (by
    change ‖(p : PadicAlgCl p)‖ < 1
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one))
  have p1 := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl p) p1
  have := quad_ring p2 (IsLocalRing.residue O) (RingHom.restrict (s : PadicAlgCl p →+* PadicAlgCl p) O O fun x h => mem ((ns x).trans_le h))
    (fun x h => (res _).2 ((ns x).trans_lt ((res x).1 h))) (r := ⟨r, mem (norm_le_of_pow two_ne_zero hr)⟩)
    (y := ⟨y, mem (norm_le_of_pow (c := -1) p1.ne' (by simpa))⟩) (Subtype.ext hr) hc (Subtype.ext hy)
  simp only [Subtype.ext_iff] at this
  refine this.trans ⟨fun h z hz => h ⟨z, mem (not_lt.1 fun l => ?_)⟩ hz, fun h z => h z⟩
  exact (lt_self_pow₀ l (Nat.one_lt_pow two_ne_zero hp.out.one_lt)).ne (by rw [← norm_pow, hz])

theorem exists_moves (hr : r ^ 2 = c) (hc : ¬ IsSquare (c : ZMod p)) : ∃ s : PadicAbsoluteGaloisGroup₂ p, s r ≠ r := by
  by_contra! h
  obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 h
  obtain ⟨b, rfl⟩ : ∃ b : ℤ_[p], b = a := ⟨⟨a, by simpa using norm_le_of_pow two_ne_zero hr⟩, rfl⟩
  have : b ^ 2 = c := PadicInt.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective (by simpa using hr))
  exact hc (by simpa [this] using (IsSquare.sq b).map PadicInt.toZMod)

def up : ℤ_[p]ˣ →* PadicAlgCl p := ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom).toMonoidHom.comp (Units.coeHom _)

theorem norm_up (u : ℤ_[p]ˣ) : ‖up u‖ = 1 := (norm_algebraMap' (PadicAlgCl p) ((u : ℤ_[p]) : ℚ_[p])).trans (PadicInt.norm_units u)

theorem algebraMap_padicLog_unit (u : ℤ_[p]ˣ) : algebraMap _ _ (P.padicLogarithm ((u : ℤ_[p]) : ℚ_[p])) = P.padicLogarithm (up u) :=
  (P.padicLog_algebraMap (PadicInt.norm_units u)).symm

def lg : ℤ_[p]ˣ →ₜ* Multiplicative ℚ_[p] :=
  ⟨.mk' (fun u => .ofAdd (P.padicLogarithm ((u : ℤ_[p]) : ℚ_[p]))) fun a b => by
      rw [← ofAdd_add]
      exact congrArg _ ((algebraMap ℚ_[p] (PadicAlgCl p)).injective (by
        rw [map_add, algebraMap_padicLog_unit, algebraMap_padicLog_unit, algebraMap_padicLog_unit, map_mul, P.padicLogarithm_mul₂ (norm_up a) (norm_up b)])),
    continuous_ofAdd.comp ((algebraMap_isometry ℚ_[p] (PadicAlgCl p)).isEmbedding.continuous_iff.2 (by
      simp only [Function.comp_def, algebraMap_padicLog_unit]
      exact continuous_iff_continuousAt.2 fun u => (P.continuousAt_padicLogarithm (norm_up u)).comp
        ((continuous_algebraMap ℚ_[p] _).comp (continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p])))).continuousAt))⟩

theorem tendsto_padicLog_unit (u : ℤ_[p]ˣ) :
    Tendsto (fun n : ℕ => (((u : ℤ_[p]) : ℚ_[p]) ^ n.factorial - 1) / n.factorial) atTop (𝓝 (P.padicLogarithm ((u : ℤ_[p]) : ℚ_[p]))) := by
  rw [(algebraMap_isometry ℚ_[p] (PadicAlgCl p)).isEmbedding.tendsto_nhds_iff, algebraMap_padicLog_unit]
  exact (P.tendsto_padicLogarithm (norm_up u)).congr fun n => by simp [up]; rfl

theorem isOfFinOrder_of_lg_eq_one {u : ℤ_[p]ˣ} (h : lg u = 1) : IsOfFinOrder u :=
  (Function.Injective.isOfFinOrder_iff (f := up) fun _ _ e => Units.ext (PadicInt.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective e))).1
    ((P.padicLogarithm_eq_zero_iff (norm_up u)).1 (by rw [← algebraMap_padicLog_unit, map_eq_zero]; exact h))

theorem eq_one_of_eps (a : PadicAbsoluteGaloisGroup₂ p →ₜ* Multiplicative ℚ_[p]) {s : PadicAbsoluteGaloisGroup₂ p} (hs : HasDeg s 0) (ε : PadicAbsoluteGaloisGroup₂ p →ₜ* ℤ_[p]ˣ)
    (hε : ∀ s, ε s = cyclotomicCharacter (PadicAlgCl p) p s.toRingEquiv) (h : ε s = 1) : a s = 1 := by
  let i : (⊥ : PField p).fixingSubgroup →ₜ* PadicAbsoluteGaloisGroup₂ p := ⟨Subgroup.subtype _, continuous_subtype_val⟩
  obtain ⟨u, hu, e⟩ := exists_artin_eq (K := ⊥) (s := ⟨s, by simp⟩) hs
  have c := cyclotomicCharacter_artinMap u
  obtain ⟨x, hx⟩ : ∃ x, algebraMap ℚ_[p] (⊥ : PField p) x = u := (IntermediateField.mem_bot.1 u.1.2).imp fun _ => Subtype.ext
  have n : ‖x‖ = 1 := by simpa [← hx] using hu
  have v : x.valuation = 0 := le_antisymm (by simpa using (Padic.norm_le_one_iff_val_nonneg x⁻¹).1 (by simp [n]))
    ((Padic.norm_le_one_iff_val_nonneg x).1 n.le)
  rw [← hε, show ε (art _ u).1 = 1 from (onUnits_eq (ε.comp i) e).trans h, ← hx, Algebra.norm_algebraMap] at c
  obtain rfl : 1 = x := by simpa [v] using c
  obtain rfl : u = 1 := Units.ext (hx.symm.trans (map_one _))
  exact (onUnits_eq (a.comp i) e).symm.trans (map_one _)

variable {G : Type} [Group G] [TopologicalSpace G]

theorem proportional {I : Subgroup G} (hI : IsCompact (I : Set G)) (a b : G →ₜ* Multiplicative ℚ_[p]) (h : ∀ x ∈ I, b x = 1 → a x = 1)
    {x y} (hx : x ∈ I) (hy : y ∈ I) : (a x).toAdd * (b y).toAdd = (a y).toAdd * (b x).toAdd := by
  wlog le : ‖(b x).toAdd‖ ≤ ‖(b y).toAdd‖ generalizing x y
  · exact (this hy hx (le_of_not_ge le)).symm
  by_cases y0 : b y = 1
  · simp [y0, h y hy y0]
  have m (t : ℤ_[p]) : (t * (a y).toAdd, t * (b y).toAdd) ∈ (fun z => ((a z).toAdd, (b z).toAdd)) '' I :=
    PadicInt.denseRange_natCast.induction_on t ((hI.image (f := fun z => ((a z).toAdd, (b z).toAdd))
      ((continuous_toAdd.comp a.continuous).prodMk (continuous_toAdd.comp b.continuous))).isClosed.preimage (by fun_prop)) fun n => ⟨y ^ n, I.pow_mem hy n, by simp⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ_[p], t * (b y).toAdd = (b x).toAdd :=
    ⟨⟨(b x).toAdd / (b y).toAdd, by rw [norm_div]; exact div_le_one_of_le₀ le (norm_nonneg _)⟩, div_mul_cancel₀ _ y0⟩
  obtain ⟨z, hz, e⟩ := m t
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have := h _ (I.div_mem hz hx)
  simp only [map_div, div_eq_one] at this
  rw [← this (e2.trans ht), e1, ← ht]; ring

def scale (c : ℚ_[p]) : Multiplicative ℤ_[p] →ₜ* Multiplicative ℚ_[p] :=
  ⟨.mk' (fun x => .ofAdd (c * x.toAdd)) fun x y => by simp [mul_add], continuous_const.mul (M := ℚ_[p]) continuous_subtype_val⟩

theorem scale_apply (c : ℚ_[p]) (x) : (scale c x).toAdd = c * x.toAdd := rfl

theorem exists_scale [CompactSpace G] (l : G →ₜ* Multiplicative ℚ_[p]) : ∃ a : G →ₜ* Multiplicative ℤ_[p], ∀ x, a x = 1 ↔ l x = 1 := by
  have cl : Continuous fun x => (l x).toAdd := l.continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn cl.continuousOn
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] C
  have lt (x) := (hC x trivial).trans_lt hc
  have c0 : c ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (lt 1))
  have le (x) : ‖(l x).toAdd / c‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ (lt x).le (norm_nonneg _)
  obtain ⟨a, ca, ha⟩ : ∃ a : G → ℤ_[p], Continuous a ∧ ∀ x, (a x : ℚ_[p]) = (l x).toAdd / c :=
    ⟨fun x => ⟨_, le x⟩, (cl.div_const c).subtype_mk le, fun _ => rfl⟩
  refine ⟨⟨.mk' (fun x => .ofAdd (a x)) fun x y => show a _ = a x + a y from PadicInt.ext (by simp [ha, add_div]), ca⟩, fun x => ?_⟩
  change a x = 0 ↔ _
  rw [← PadicInt.coe_eq_zero, ha]; simp [c0]

end ArtinSoluble.L.BaseAux
