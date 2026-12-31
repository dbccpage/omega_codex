import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part17

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup ProPGrothendieck.CurveTowers.T.K
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {ξ ξ' μ s : T.KK} {ρ : ℝ} {K N : Subgroup Y.Q}
theorem kummerRoot_mem : ξ ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) K N ⊤ 1 ↔ ∃ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]), N ≤ O.toSubgroup ∧ ClassKillsSubgroup K e ∧ v ξ ≤ ρ ∧ IsLeadApproximation T v D ζ e ξ ρ := by
  simp [KillingClassForms]
theorem kills_sup_of_kills {O K' : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} (c : Continuous e) (h : K ≤ O) (h' : K' ≤ O) (k : ∀ d : O, d.1 ∈ K → e d = 1) (k' : ∀ d : O, d.1 ∈ K' → e d = 1) : ClassKillsSubgroup (K ⊔ K') e := by
  refine ⟨sup_le h h', c, fun d m => ?_⟩
  have : K ⊔ K' ≤ e.ker.map O.subtype := sup_le (fun a o => ⟨⟨a, h o⟩, k _ o, rfl⟩) fun a o => ⟨⟨a, h' o⟩, k' _ o, rfl⟩
  obtain ⟨d', o, q⟩ := this m
  rwa [← Subtype.ext q]
theorem val_prime_eq_inv (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) : v (p : T.KK) = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (Qb p) T.KK), cv, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
  exact Padic.norm_p
theorem eventually_val_pow_mul_logDeriv_lt (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (r : 0 < ρ) (s : T.KK) : ∀ᶠ m in atTop, ∀ L : IntermediateField (Qb p) T.KK, IsSmoothWithCoordinate v D L s → ∀ w ∈ L, w ≠ 0 → v (p ^ m * D w / w) < ρ :=
  (xa_small v cv (v (D s) / ρ)).mono fun m hm L hs w hw h0 => by
    have := (hs.2.2.2.2 w hw).2
    rw [← mul_div_assoc, div_lt_one r] at hm
    rw [map_div₀, map_mul, map_pow, mul_div_assoc]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (v.nonneg _) _)) hm
    rwa [div_le_iff₀' (v.pos h0)]
variable (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (hs : ∀ O : OpenSubgroup Y.Q, ∃ s, IsSmoothWithCoordinate v D (fx _ T.af O) s)
include na in
theorem kummerRoot_nr (h : ξ ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) K N ⊤ 1) (o : v (μ - ξ) < ρ) : μ ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) K N ⊤ 1 := by
  obtain ⟨O, e, a, k, b, l⟩ := kummerRoot_mem.1 h
  refine kummerRoot_mem.2 ⟨O, e, a, k, absoluteValue_le_of_sub_le na o.le b, l.1, l.2.mono fun m c y q => ?_⟩
  have := et_alt na (c y q) (show v (ξ - μ) < ρ by rwa [v.map_sub])
  rwa [sub_add_sub_cancel] at this
include na cv z
theorem Ld_div_sub {O : OpenSubgroup Y.Q} {e e' : O.toSubgroup →* Multiplicative ℤ_[p]} (sm : IsSmoothWithCoordinate v D (fx _ T.af O) s) (l : IsLeadApproximation T v D ζ e ξ ρ) (l' : IsLeadApproximation T v D ζ e' ξ' ρ) : IsLeadApproximation T v D ζ (e / e') (ξ - ξ') ρ :=
  w_ex na cv z sm (l.1.div' l'.1) ((l.2.and l'.2).mono fun m a => by
    obtain ⟨y, k⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z O e l.1 m
    obtain ⟨y', k'⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z O e' l'.1 m
    have y0 := k.1
    have y1 := k'.1
    refine ⟨y / y', ⟨div_ne_zero y0 y1, fun d => ?_⟩, ?_⟩
    · have a4 := xa_appr (z m).1.pow_eq_one ((e / e') d).toAdd (e' d).toAdd
      rw [show ((e / e') d).toAdd + (e' d).toAdd = (e d).toAdd from sub_add_cancel _ _] at a4
      have b0 : algebraMap (Qb p) T.KK (ζ m ^ (e' d).toAdd.appr m) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ ((z m).1.ne_zero (pow_ne_zero _ hp.out.ne_zero)))
      rw [map_div₀, k.2, k'.2, a4]
      simp only [Algebra.smul_def, map_mul]
      field_simp
    · convert absoluteValue_sub_lt_of_lt₂ na (a.1 y k) (a.2 y' k') using 2
      rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring)
include hs
theorem Xn_of_mem_Xn (h : ξ ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) K N ⊤ 1) (h' : ξ' ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) K N ⊤ 1) : ξ - ξ' ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) K N ⊤ 1 := by
  obtain ⟨O, e, a, k, b, l⟩ := kummerRoot_mem.1 h
  obtain ⟨O', e', a', k', b', l'⟩ := kummerRoot_mem.1 h'
  obtain ⟨s, sm⟩ := hs (O ⊓ O')
  have i : (O ⊓ O').toSubgroup ≤ O.toSubgroup := fun _ h => h.1
  have i' : (O ⊓ O').toSubgroup ≤ O'.toSubgroup := fun _ h => h.2
  have L := Ld_div_sub na cv z sm (lead_comp_inclusion₂ na cv z i sm l) (lead_comp_inclusion₂ na cv z i' sm l')
  refine kummerRoot_mem.2 ⟨O ⊓ O', _, fun d h => ⟨a h, a' h⟩, ⟨fun d h => ⟨k.1 h, k'.1 h⟩, L.1, fun d h => ?_⟩, ?_, L⟩
  · show e (inclusion i d) / e' (inclusion i' d) = 1
    rw [k.2.2 _ h, k'.2.2 _ h, div_one]
  · have := na ξ (-ξ')
    rw [v.map_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le b b')
theorem mem_Xn_auxiliary : ξ ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) N N ⊤ 1 ↔ p * ξ ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ / p) N N ⊤ 1 := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have vm : v (p * ξ) ≤ ρ / p ↔ v ξ ≤ ρ := by rw [map_mul, val_prime_eq_inv cv, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.2 p0)]
  have ld : ∀ {O : OpenSubgroup Y.Q} {e : O.toSubgroup →* Multiplicative ℤ_[p]}, IsLeadApproximation T v D ζ (e ^ p) (p * ξ) (ρ / p) ↔ IsLeadApproximation T v D ζ e ξ ρ := fun {O e} => by
    simpa [val_prime_eq_inv cv, div_eq_inv_mul] using lead_pow_prime_pow_iff (ξ := ξ) (ρ := ρ) (e := e) cv z 1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨O, e, a, k, b, l⟩ := kummerRoot_mem.1 h
    have L := ld.2 l
    exact kummerRoot_mem.2 ⟨O, e ^ p, a, ⟨k.1, L.1, fun d h => by rw [MonoidHom.pow_apply, k.2.2 d h, one_pow]⟩, vm.2 b, L⟩
  obtain ⟨O, e, a, k, b, l⟩ := kummerRoot_mem.1 h
  let P : Subgroup O.toSubgroup := ⟨⟨⟨{d | ‖(e d).toAdd‖ < 1}, fun {a b} h k => by
    change ‖(e (a * b)).toAdd‖ < 1
    rw [map_mul, toAdd_mul]
    exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt h k)⟩, by simp⟩, fun {a} h => by simpa using h⟩
  have oP : IsOpen (P : Set O.toSubgroup) := isOpen_lt (continuous_norm.comp (continuous_toAdd.comp l.1)) continuous_const
  let O' : OpenSubgroup Y.Q := ⟨P.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ oP⟩
  have i : O'.toSubgroup ≤ O.toSubgroup := map_subtype_le P
  obtain ⟨s, sm⟩ := hs O'
  have l' := lead_comp_inclusion₂ na cv z i sm l
  obtain ⟨f, c, q⟩ := g2_div l'.1 1 fun d => by
    obtain ⟨d', o, r⟩ := d.2
    rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd]
    have u : inclusion i d = d' := Subtype.ext r.symm
    show ‖(e (inclusion i d)).toAdd‖ < 1
    rw [u]
    exact o
  rw [pow_one] at q
  rw [← q] at l'
  refine kummerRoot_mem.2 ⟨O', f, fun d h => ⟨⟨d, a h⟩, by simp [P, k.2.2 ⟨d, a h⟩ h], rfl⟩, ⟨fun d h => ⟨⟨d, a h⟩, by simp [P, k.2.2 ⟨d, a h⟩ h], rfl⟩, c, fun d h => ?_⟩, vm.1 b, ld.1 l'⟩
  have := (DFunLike.congr_fun q d).trans (k.2.2 (inclusion i d) h)
  rw [MonoidHom.pow_apply] at this
  exact toAdd.injective ((mul_eq_zero.1 ((nsmul_eq_mul _ _).symm.trans (congrArg toAdd this))).resolve_left (Nat.cast_ne_zero.2 hp.out.ne_zero))
variable {t : Y.Q →* Y.Q} {g : ℕ} (rt : IsRetractionOfRank g t) (hk : ∀ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]), Continuous e → (∀ d : O.toSubgroup, t d = 1 → e d = 1) → ∀ r > 0, IsLeadApproximation T v D ζ e 0 r) (kt : K ≤ t.ker)
omit na cv z hs in
include hk in
theorem zero_mem_Xn (r : 0 < ρ) : 0 ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) K N ⊤ 1 :=
  kummerRoot_mem.2 ⟨⊤, 1, le_top, ⟨le_top, continuous_const, fun _ _ => rfl⟩, by simpa using r.le, hk ⊤ 1 continuous_const (fun _ _ => rfl) ρ r⟩
include rt hk kt
theorem Xn_class_sub_retraction_pullback {G : Subgroup Y.Q} (gr : G ≤ t.range) (r : 0 < ρ) : KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) K (K ⊔ G) ⊤ 1 ⊆ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) (K ⊔ G) (K ⊔ G) ⊤ 1 := fun ξ h => by
  obtain ⟨O, e, a, k, b, l⟩ := kummerRoot_mem.1 h
  let O' : OpenSubgroup Y.Q := O ⊓ O.comap t rt.1
  have i : O'.toSubgroup ≤ O.toSubgroup := fun _ h => h.1
  let τ : O'.toSubgroup →* O.toSubgroup := (t.comp O'.toSubgroup.subtype).codRestrict O.toSubgroup fun d => d.2.2
  have cτ : Continuous τ := (rt.1.comp continuous_subtype_val).subtype_mk _
  obtain ⟨s, sm⟩ := hs O'
  have L := Ld_div_sub na cv z sm (lead_comp_inclusion₂ na cv z i sm l) (hk O' (e.comp τ) (l.1.comp cτ) (fun d h => (congrArg e (Subtype.ext h : τ d = 1)).trans e.map_one) ρ r)
  rw [sub_zero] at L
  have tg : ∀ d ∈ G, t d = d := fun d h => by
    obtain ⟨c, rfl⟩ := gr h
    exact rt.2.1 c
  have h1 : K ≤ O'.toSubgroup := fun d h => ⟨k.1 h, show t d ∈ O by rw [show t d = 1 from kt h]; exact one_mem _⟩
  have h2 : G ≤ O'.toSubgroup := fun d h => ⟨a (le_sup_right (a := K) h), show t d ∈ O by rw [tg d h]; exact a (le_sup_right (a := K) h)⟩
  refine kummerRoot_mem.2 ⟨O', _, sup_le h1 h2, kills_sup_of_kills L.1 h1 h2 (fun d h => ?_) fun d h => ?_, b, L⟩
  · show e (inclusion i d) / e (τ d) = 1
    rw [k.2.2 _ h, show τ d = 1 from Subtype.ext (kt h), map_one, div_one]
  · show e (inclusion i d) / e (τ d) = 1
    rw [show τ d = inclusion i d from Subtype.ext (tg _ h), div_self']
variable (va : ∀ d a, v (T.af d a) = v a) (dc : ∀ d a, D (T.af d a) = T.af d (D a))
  (hu : ∀ (A O : OpenSubgroup Y.Q) s, O ≤ A → A.toSubgroup ⊓ t.ker ≤ O.toSubgroup → IsSmoothWithCoordinate v D (fx _ T.af A) s → IsSmoothWithCoordinate v D (fx _ T.af O) s)
include va dc hu
omit hk in
theorem trace_mem_leads_of_retraction (V : OpenNormalSubgroup Y.Q) (nk : ∀ c ∈ t.range, ∀ k ∈ K, c * k * c⁻¹ ∈ K) (r : 0 < ρ) (h : ξ ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) (K ⊔ t.range ⊓ V.toSubgroup) (K ⊔ t.range ⊓ V.toSubgroup) ⊤ 1) :
    ∑ᶠ q : t.range ⧸ V.toSubgroup.subgroupOf t.range, T.af q.out ξ ∈ KillingClassForms (p := p) T (fun _ : Unit => v) D ζ (fun _ => ρ) (K ⊔ t.range) (K ⊔ t.range) ⊤ 1 := by
  obtain ⟨O, e, a, k, v1, ce, ld⟩ := kummerRoot_mem.1 h
  generalize hH : V.toSubgroup.subgroupOf t.range = H
  have nm : H.Normal := hH ▸ inferInstance
  have o : IsOpen (H : Set t.range) := hH ▸ V.isOpen.preimage continuous_subtype_val
  have hO : ∀ d ∈ H, d.1 ∈ O := fun d h => a (le_sup_right (a := K) ⟨d.2, by subst hH; exact h⟩)
  have kK : ∀ d : O.toSubgroup, d.1 ∈ K → e d = 1 := fun d h => k.2.2 d (le_sup_left (a := K) h)
  have : CompactSpace t.range := isCompact_iff_compactSpace.1 (isCompact_range rt.1)
  have := Subgroup.quotient_finite_of_isOpen H o
  have := Fintype.ofFinite (t.range ⧸ H)
  have := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have oc : IsOpen (O.toSubgroup.normalCore : Set Y.Q) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O.toSubgroup.normalCore_isClosed O.isClosed)
  let A₀ : Subgroup Y.Q := ⟨⟨⟨{a | ∀ c ∈ t.range, c * a * c⁻¹ ∈ O}, fun {a b} h k c m => by simpa [mul_assoc] using mul_mem (h c m) (k c m)⟩, fun c _ => by simp⟩,
    fun {a} h c m => by simpa [mul_assoc] using inv_mem (h c m)⟩
  let A : OpenSubgroup Y.Q := ⟨A₀, Subgroup.isOpen_mono (show O.toSubgroup.normalCore ≤ A₀ from fun a h c _ => h c) oc⟩
  have cA : ∀ c ∈ t.range, ∀ a ∈ A₀, c * a * c⁻¹ ∈ A₀ := fun c m a h b n => by simpa [mul_assoc] using h (b * c) (mul_mem n m)
  have c1 : Continuous fun d => d * (t d)⁻¹ := continuous_id.mul rt.1.inv
  let U' : OpenSubgroup Y.Q := ⟨⟨⟨⟨{d | d * (t d)⁻¹ ∈ A₀}, fun {a b} h k => by simpa [mul_assoc] using mul_mem h (cA (t a) ⟨a, rfl⟩ _ k)⟩, by simp⟩,
    fun {a} h => by simpa [mul_assoc] using cA (t a)⁻¹ (inv_mem ⟨a, rfl⟩) _ (inv_mem h)⟩, A.isOpen.preimage c1⟩
  let ψ : t.range → U'.toSubgroup → O.toSubgroup := fun c d => ⟨(c : Y.Q)⁻¹ * (d * (t d)⁻¹) * (c : Y.Q)⁻¹⁻¹, d.2 _ (inv_mem c.2)⟩
  let e' : U'.toSubgroup →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => ∏ q : t.range ⧸ H, e (ψ q.out d)) fun a b => by
    rw [← Equiv.prod_comp (Equiv.mulLeft ((t.rangeRestrict a)⁻¹ : t.range ⧸ H)) fun q => e (ψ q.out b), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    obtain ⟨h, k⟩ := QuotientGroup.mk_out_eq_mul H ((t.rangeRestrict a)⁻¹ * q.out)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.mk_inv] at k
    simp only [Equiv.coe_mulLeft]
    rw [k, ← mul_inv_cancel_comm (e ⟨_, hO _ h.2⟩) (e (ψ _ b)), ← map_inv e, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg e (Subtype.ext (by simp [ψ, mul_assoc]))
  have sl : ∀ a : t.range ⧸ H → T.KK, (∀ q, v (a q) < ρ) → v (∑ q, a q) < ρ := fun a h => Finset.sum_induction a (v · < ρ) (fun a b h k => (na a b).trans_lt (max_lt h k)) (by simpa using r) fun q _ => h q
  rw [finsum_eq_sum_of_fintype]
  have h1 : K ≤ U'.toSubgroup := fun d h => by
    change d * (t d)⁻¹ ∈ A₀
    rw [show t d = 1 from kt h, inv_one, mul_one]
    exact fun c m => k.1 (le_sup_left (a := K) (nk c m d h))
  have h2 : t.range ≤ U'.toSubgroup := by
    rintro _ ⟨d, rfl⟩
    change _ * _ ∈ A₀
    rw [rt.2.1, mul_inv_cancel]
    exact one_mem _
  have ce' : Continuous e' := continuous_finsetProd _ fun q _ => ce.comp (((continuous_const.mul (c1.comp continuous_subtype_val)).mul continuous_const).subtype_mk _)
  refine kummerRoot_mem.2 ⟨U', e', sup_le h1 h2, kills_sup_of_kills ce' h1 h2 (fun d h => ?_) (fun d h => ?_),
    Finset.sum_induction _ (v · ≤ ρ) (fun a b h k => (na a b).trans (max_le h k)) (by simpa using r.le) fun q _ => (va _ _).trans_le v1, ce', ?_⟩
  · refine Finset.prod_eq_one fun q _ => kK _ ?_
    show (q.out : Y.Q)⁻¹ * (d * (t d)⁻¹) * (q.out : Y.Q)⁻¹⁻¹ ∈ K
    rw [show t d = 1 from kt h, inv_one, mul_one]
    exact nk _ (inv_mem q.out.2) _ h
  · obtain ⟨_, m⟩ := d
    obtain ⟨d, rfl⟩ := h
    exact Finset.prod_eq_one fun q _ => (congrArg e (Subtype.ext (by simp [ψ, rt.2.1]))).trans e.map_one
  obtain ⟨s, s2⟩ := hs A
  filter_upwards [ld, eventually_val_pow_mul_logDeriv_lt (D := D) cv r s] with m ld ev y' k'
  obtain ⟨y, ky⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z O e ce m
  have y0 : ∀ q : t.range ⧸ H, T.af q.out y ≠ 0 := fun q => (map_ne_zero _).2 ky.1
  have Y0 := Finset.prod_ne_zero_iff.2 fun q (_ : q ∈ Finset.univ) => y0 q
  obtain ⟨w, rfl⟩ : ∃ w, y' = w * ∏ q : t.range ⧸ H, T.af q.out y := ⟨_, (div_mul_cancel₀ _ Y0).symm⟩
  have w0 := left_ne_zero_of_mul k'.1
  have sa : ∀ d (c : Qb p) z, T.af d (c • z) = c • T.af d z := fun d c z => by rw [Algebra.smul_def, map_mul, T.lin.1, Algebra.smul_def]
  let S : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer (RingAut T.KK) w).comap T.af, T.lin.2 w⟩
  have fw : A.toSubgroup ⊓ t.ker ≤ (A ⊓ S).toSubgroup := fun d h => ⟨h.1, by
    have d1 : t d = 1 := h.2
    let u : U'.toSubgroup := ⟨d, show d * (t d)⁻¹ ∈ A₀ by rw [d1, inv_one, mul_one]; exact h.1⟩
    have a := k'.2 u
    have b : ∀ q : t.range ⧸ H, T.af d (T.af q.out y) = ζ m ^ (e (ψ q.out u)).toAdd.appr m • T.af q.out y := fun q => by
      rw [← sa, ← ky.2, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
      simp [ψ, u, d1, mul_assoc]
    rw [map_mul, map_prod, Finset.prod_congr rfl fun q _ => b q, Finset.prod_smul, ← pow_appr_prod_eq_prod_pow_appr (z m).1.pow_eq_one, mul_smul_comm] at a
    exact mul_right_cancel₀ Y0 (smul_right_injective _ (pow_ne_zero _ ((z m).1.ne_zero (pow_ne_zero _ hp.out.ne_zero))) a)⟩
  have dw := ev _ (hu A (A ⊓ S) s inf_le_left fw s2) w (subset_adjoin _ _ fun d h => h.2) w0
  rw [mul_div_assoc, logDeriv_mul_prod_eq_add_sum D _ y0 w0, mul_add, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine et_alt na (by rwa [← mul_div_assoc]) (sl _ fun q => ?_)
  convert (va q.out _).trans_lt (ld y ky)
  simp [dc, mul_div_assoc]
end
theorem leadsFormGroups_of (lu : CurveTowers.T.K.SmoothLayersFormModPower) (ku : A.P.OrdinaryKummerFormExists) : LeadsFormGroups := by
  intro p _ Y T v D ζ t x na cv z rt va it sm dx B K U kb nk kt _ _ ρ r
  have l0 := lu p Y T v D ζ ⊤ x na cv z sm
  have hs : ∀ O : OpenSubgroup Y.Q, ∃ s, IsSmoothWithCoordinate v D (fx _ T.af O) s := fun O => (l0.2.2.1 O le_top).1
  have dc : ∀ d a, D (T.af d a) = T.af d (D a) := fun d a => l0.2.1 d trivial a
  have hu : ∀ (A O : OpenSubgroup Y.Q) s, O ≤ A → A.toSubgroup ⊓ t.ker ≤ O.toSubgroup → IsSmoothWithCoordinate v D (fx _ T.af A) s → IsSmoothWithCoordinate v D (fx _ T.af O) s :=
    fun A O s h k m => ((lu p Y T v D ζ A s na cv z m).2.2.1 O h).2 fun d ⟨a, b⟩ => k ⟨b, (it d).2 a⟩
  have hk : ∀ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]), Continuous e → (∀ d : O.toSubgroup, t d = 1 → e d = 1) → ∀ r > 0, IsLeadApproximation T v D ζ e 0 r := fun O e c h r r0 => by
    obtain ⟨s, m⟩ := hs O
    exact ((ku p Y T v D ζ t x na cv z rt va it sm dx O e s 0 c m).2 r).2 h r0
  have nk' : ∀ c ∈ t.range, ∀ k ∈ K, c * k * c⁻¹ ∈ K := fun c m k h => nk.conj_mem ⟨k, kb (le_sup_left (a := K) h)⟩ h ⟨c, kb (le_sup_right (a := K) m)⟩
  exact ⟨zero_mem_Xn hk r, Xn_class_sub_retraction_pullback na cv z hs rt hk kt inf_le_left r, fun ξ => ⟨mem_Xn_auxiliary na cv z hs, fun h => ⟨fun μ o => kummerRoot_nr na h o, fun ξ' h' => Xn_of_mem_Xn na cv z hs h h', trace_mem_leads_of_retraction na cv z hs rt kt va dc hu U nk' r h⟩⟩⟩
theorem xa_of (h : LeadsFormGroups) : LeadingTermsFormGroups := fun p _ Y T v D ζ t x na cv z rt va it sm dx K U _ kt fk tu =>
  h p Y T v D ζ t x na cv z rt va it sm dx ⊤ K U le_top inferInstance kt fk tu
end ProPGrothendieck.CurveTowers.W
