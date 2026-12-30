import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Quotient

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Layers

open Filter Topology Polynomial NumberField AnabelianReciprocityLaw.Galois

variable {K : Type} [Field K] [NumberField K] {p g : ℕ} [hp : Fact p.Prime] {Φ : GaloisAction K p g}

section Groups

variable {E : Type} [Group E] [TopologicalSpace E]

theorem exists_quotient_dvd (c : E →ₜ* ℤ_[p]) {y : E} {u : ℕ} (hu : 1 < u) (hy : c y = u) (a : ℕ) :
    ∃ H : OpenNormalSubgroup E, (∀ x, c x = 1 → x ∈ H) ∧ ∀ m : ℤ, y ^ m ∈ H → ((p ^ a : ℕ) : ℤ) ∣ m := by
  let t := u ^ (p ^ a * (p - 1))
  let ψ := ((PadicInt.toZModPow (t + 1)).toMonoidHom.comp c.toMonoidHom).toHomUnits
  have hψ (x) : (ψ x).val = PadicInt.toZModPow (t + 1) (c x) := rfl
  have ho : IsOpen (ψ.ker : Set E) := by
    convert (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p]) (r := (p : ℝ) ^ (-((t + 1 : ℕ) : ℤ)))
      (zpow_ne_zero _ (mod_cast hp.out.ne_zero))).preimage (map_continuous c) using 1
    ext x
    rw [Set.mem_preimage, mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_one]
    exact Units.ext_iff
  refine ⟨⟨⟨ψ.ker, ho⟩, ψ.normal_ker⟩, fun x hx => Units.ext (by simp [hψ, hx]),
    fun m (hm : ψ _ = 1) => ?_⟩
  rw [map_zpow, ← orderOf_dvd_iff_zpow_eq_one] at hm
  refine (Int.natCast_dvd_natCast.2 ?_).trans hm
  have h₁ := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient (ψ y))
  rw [Nat.totient_prime_pow_succ hp.out] at h₁
  obtain ⟨_, d, hb, hd, e⟩ := exists_dvd_and_dvd_of_dvd_mul h₁
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp.out).1 hb
  rcases le_total a b with hab | hab
  · exact e ▸ (pow_dvd_pow p hab).mul_right d
  have h₂ := congrArg Units.val
    (orderOf_dvd_iff_pow_eq_one.1 (e ▸ mul_dvd_mul (pow_dvd_pow p hab) hd))
  have h₃ : ((t : ℕ) : ZMod (p ^ (t + 1))) = (1 : ℕ) := by
    rwa [Units.val_pow_eq_pow_val, hψ, hy, map_natCast, ← Nat.cast_pow, Units.val_one,
      ← Nat.cast_one (R := ZMod _)] at h₂
  have h₄ : 1 < t := Nat.one_lt_pow
    (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (Nat.sub_ne_zero_of_lt hp.out.one_lt)) hu
  have h₅ : t + 1 < p ^ (t + 1) := Nat.lt_pow_self hp.out.one_lt
  exact (h₄.ne' (((ZMod.natCast_eq_natCast_iff _ _ _).1 h₃).eq_of_lt_of_lt (by omega) (by omega))).elim

theorem exists_openSubgroup_inf_eq [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
    (c : E →ₜ* ℤ_[p]) {y : E} {u : ℕ} (hu : 1 < u) (hy : c y = u) {P N : Subgroup E} [IsProP p P]
    [N.Normal] (hc : ∀ x ∈ P, c x = 1) (hN : IsOpenIn N P) :
    ∃ R : OpenSubgroup E, y ∈ R ∧ R.toSubgroup ⊓ P = N := by
  obtain ⟨W₀, hW₀⟩ := hN.exists_openNormal
  let W := W₀.toSubgroup ⊔ N
  have hW : IsOpen (W : Set E) := Subgroup.isOpen_mono le_sup_left W₀.isOpen
  have := W.quotient_finite_of_isOpen hW
  obtain ⟨a, d, hd, had⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (y : E ⧸ W)).ne' p hp.out.ne_one
  obtain ⟨H, hH, hdvd⟩ := exists_quotient_dvd c hu hy a
  refine ⟨⟨W ⊓ H.toSubgroup ⊔ .zpowers y, Subgroup.isOpen_mono le_sup_left (hW.inter H.isOpen)⟩,
    Subgroup.mem_sup_right (Subgroup.mem_zpowers y), le_antisymm ?_ fun x hx =>
      ⟨Subgroup.mem_sup_left ⟨Subgroup.mem_sup_right hx, hH x (hc x (hN.le hx))⟩, hN.le hx⟩⟩
  rintro x ⟨hx, hxP⟩
  have hxW : x ∈ W := by
    obtain ⟨w, hw, _, ⟨m, rfl⟩, e⟩ := Subgroup.mem_sup_of_normal_left.1 hx
    obtain ⟨m, rfl⟩ := hdvd m ((H.toSubgroup.mul_mem_cancel_left hw.2).1 (e ▸ hH x (hc x hxP)))
    obtain ⟨n, hn⟩ := IsProP.exists_pow_mem (p := p) hN.isOpen ⟨x, hxP⟩
    rw [← QuotientGroup.eq_one_iff,
      ← pow_eq_one_iff_of_coprime ((hp.out.coprime_iff_not_dvd.2 hd).pow_left n)]
    refine ⟨(QuotientGroup.eq_one_iff (x ^ p ^ n)).2 (Subgroup.mem_sup_right hn), ?_⟩
    rw [← e, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff w).2 hw.1, one_mul, QuotientGroup.mk_zpow,
      ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, had]
    exact ⟨m, by push_cast; ring⟩
  obtain ⟨w, hw, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hxW
  exact N.mul_mem (hW₀ ⟨hw, (P.mul_mem_cancel_right (hN.le hn)).1 hxP⟩) hn

end Groups

def IsWeilInteger (q : ℕ) (α : PadicAlgCl p) : Prop :=
  IsIntegral ℤ α ∧ ∀ ι : PadicAlgCl p →+* ℂ, ‖ι α‖ = √(q : ℝ)

theorem pow_of_isWeilPolynomial {n q : ℕ} {A : Matrix (Fin n) (Fin n) (PadicAlgCl p)} {P : ℤ[X]}
    (hP : AnabelianReciprocityLaw.IsWeilPolynomial q P) (h : A.charpoly = P.map (algebraMap _ _)) (m : ℕ) :
    (∀ α ∈ (A ^ m).charpoly.roots, IsWeilInteger (q ^ m) α) ∧ ∃ z : ℤ, (A ^ m).trace = z := by
  have h₁ : ∀ α ∈ (A ^ m).charpoly.roots, IsWeilInteger (q ^ m) α := by
    rw [InductionTraces.roots_charpoly_pow, Multiset.forall_mem_map_iff, h]
    intro α hα
    have hα := (mem_aroots.1 hα).2
    refine ⟨.pow ⟨P, hP.1, hα⟩ m, fun ι => ?_⟩
    rw [map_pow, norm_pow, hP.2 (ι α) (mem_aroots.2 ⟨hP.1.ne_zero,
      (aeval_algHom_apply ι.toIntAlgHom α P).trans (by rw [hα, map_zero])⟩), eq_comm,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by positivity), Nat.cast_pow]
  have h₂ : IsIntegral ℤ (A ^ m).trace :=
    Matrix.trace_eq_sum_roots_charpoly (A ^ m) ▸ .multiset_sum fun α hα => (h₁ α hα).1
  obtain ⟨r, hr⟩ := InductionTraces.trace_pow_mem_range (Rat.castHom _) (A := A)
    (P := P.map (Int.castRingHom ℚ)) (by rw [h, Polynomial.map_map]; congr 1) m
  exact ⟨h₁, h₂.exists_int_iff_exists_rat.1 ⟨r, hr.symm⟩⟩

variable (Φ) in
def HasWeilPolynomials : Prop :=
  ∀ (Z : Φ.toLaw.Level) (V : Z.Layer p), ∀ᶠ w : AnabelianReciprocityLaw.Place Z.L in cofinite,
    ∃ P, AnabelianReciprocityLaw.IsWeilPolynomial w.asIdeal.absNorm P ∧ AnabelianReciprocityLaw.FrobeniusPolynomial V.ρ w P

def IsWeilElement (N : Subgroup Φ.group) (q : ℕ) (y : Φ.group) : Prop :=
  (∃ z : ℤ, homologyTrace p N y = z) ∧ ∃ s : Multiset (PadicAlgCl p),
    (∀ j : ℕ, homologyTrace p N (y ^ j) = (s.map (· ^ j)).sum) ∧ ∀ α ∈ s, IsWeilInteger q α

theorem eventually_isWeilElement (hΦ : HasWeilPolynomials Φ) {N : Subgroup Φ.group} [N.Normal]
    (hN : IsOpenIn N Φ.kernel) (c : galoisGroup K →ₜ* ℤ_[p]) {y₀ : Φ.group} {u : ℕ} (hu : 1 < u)
    (hy : c (Φ.proj y₀) = u) : ∃ R ∈ 𝓝 y₀, ∀ᶠ v : AnabelianReciprocityLaw.Place K in cofinite, ∀ y ∈ R, ∀ σ (m : ℕ),
      AnabelianReciprocityLaw.IsFrobenius v σ → Φ.proj y = σ ^ m → IsWeilElement N (v.asIdeal.absNorm ^ m) y := by
  obtain ⟨R, hR, hRN⟩ := exists_openSubgroup_inf_eq (c.comp Φ.proj) hu hy
    (fun x (hx : x ∈ Φ.kernel) => (congrArg c hx).trans c.map_one) hN
  obtain ⟨Z, rfl⟩ := Φ.toLaw.exists_level R
  obtain ⟨V⟩ := nonempty_layer (p := p) rfl Z
  have := Z.restrict.range.quotient_finite_of_isOpen Z.isOpenEmbedding_restrict.isOpen_range
  refine ⟨Z.R, Z.R.isOpen.mem_nhds hR, ?_⟩
  filter_upwards [InductionPlaces.eventually_isFrobenius (e := Z.τ.toRingEquiv) (f := Z.restrict)
    Z.restrict_apply (hΦ Z V)] with v hv y hy σ m hσ hm
  have hm := (Z.restrict_proj ⟨y, hy⟩).trans hm
  obtain ⟨w, φ, n, ⟨P, hP, hPV⟩, hφ, hn, hq⟩ := hv σ hσ m ⟨_, hm⟩
  obtain ⟨h₁, z, hz⟩ := pow_of_isWeilPolynomial (A := (extend V.ρ φ).val) hP (by
    rw [extend_apply, AnabelianReciprocityLaw.matrixOver, Matrix.charpoly_map, hPV φ hφ, Polynomial.map_map]
    exact congrArg P.map (RingHom.ext_int _ _)) n
  have htr (j : ℕ) : homologyTrace p N (y ^ j) = (((extend V.ρ φ).val ^ n) ^ j).trace := by
    have h := homologyTrace_eq_trace (X := Φ.toLaw) rfl V (N := N) hRN ((⟨y, hy⟩ : Z.R) ^ j)
    rw [SubmonoidClass.coe_pow] at h
    rw [h, ← extend_apply, map_pow, Z.restrict_injective (hm.trans hn.symm)]
    simp only [map_pow, Units.val_pow_eq_pow_val]
  exact ⟨⟨z, by simpa only [pow_one, hz] using htr 1⟩, _,
    fun j => (htr j).trans (InductionTraces.trace_pow _ j), hq ▸ h₁⟩

theorem isPrimePow_absNorm (v : AnabelianReciprocityLaw.Place K) : IsPrimePow v.asIdeal.absNorm := by
  let _ := Ideal.Quotient.field v.asIdeal
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card _

theorem dense_isWeilElement (hR : ReciprocityStep K p) (hΦ : HasWeilPolynomials Φ)
    {ρ : FullRepresentation p g (galoisGroup K)} (hρ : ρ.IsCyclotomic) {N : Subgroup Φ.group}
    [hn : N.Normal] (hN : IsOpenIn N Φ.kernel) (n : ℕ) :
    Dense {e | ∃ q : ℕ, IsPrimePow q ∧ ρ.multiplier (Φ.proj e) = q ∧
      ∀ x ∈ Φ.kernel, ∀ j ∈ Finset.Icc 1 n, IsWeilElement N (q ^ j) (x * e ^ j)} := by
  have hd (P) (hP) := (hR.dense P hP).preimage Φ.toLaw.isOpenMap_proj
  refine dense_closure.1 ((hd _ hR.cyclotomic).mono ?_)
  rintro e₀ ⟨v₀, hv₀, he₀⟩
  have hc : ρ.multiplier (Φ.proj e₀) = _ := (hρ _).trans (hv₀ _ he₀)
  have key (x : Φ.kernel) (j) (hj : j ∈ Finset.Icc 1 n) :
      ∀ᶠ z : Φ.group × AnabelianReciprocityLaw.Place K in 𝓝 e₀ ×ˢ cofinite, ∀ w ∈ N, AnabelianReciprocityLaw.IsFrobenius z.2 (Φ.proj z.1) →
        IsWeilElement N (z.2.asIdeal.absNorm ^ j) (w * (x * z.1 ^ j)) := by
    have hx : Φ.proj x = 1 := x.2
    obtain ⟨R, hR, h⟩ := eventually_isWeilElement hΦ hN ρ.multiplier (y₀ := x * e₀ ^ j)
      (Nat.one_lt_pow (Nat.pos_iff_ne_zero.1 (Finset.mem_Icc.1 hj).1) (isPrimePow_absNorm v₀).one_lt)
      (by rw [map_mul, hx, one_mul, map_pow, map_pow, hc, Nat.cast_pow])
    filter_upwards [(((by fun_prop : Continuous fun e : Φ.group => x * e ^ j).tendsto e₀).eventually_mem
      hR).prod_mk h] with z hz w hw hf
    obtain ⟨h₁, s, h₂, h₃⟩ := hz.2 _ hz.1 _ j hf (by rw [map_mul, hx, one_mul, map_pow])
    refine ⟨by rwa [homologyTrace_mul_of_mem hw], s, fun i => (homologyTrace_congr ?_).trans (h₂ i), h₃⟩
    simp [(QuotientGroup.eq_one_iff w).2 hw]
  have : CompactSpace Φ.kernel := Φ.toLaw.compactSpace_Δ
  have := (N.subgroupOf Φ.kernel).quotient_finite_of_isOpen hN.isOpen
  obtain ⟨A, hA, B, hB, h⟩ := eventually_prod_iff.1 (eventually_all.2
    fun x : Φ.kernel ⧸ N.subgroupOf Φ.kernel => (eventually_all_finset _).2 (key x.out))
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  obtain ⟨e, ⟨v, hv, he⟩, heO, heA⟩ := (hd _ (hR.cyclotomic.and hB)).inter_nhds_nonempty (inter_mem hO hA)
  refine ⟨e, heO, _, isPrimePow_absNorm v, (hρ _).trans (hv.1 _ he), fun x hx j hj => ?_⟩
  let ξ : Φ.kernel ⧸ N.subgroupOf Φ.kernel := QuotientGroup.mk ⟨x, hx⟩
  have hξ : ⟨x, hx⟩ / ξ.out ∈ N.subgroupOf Φ.kernel := QuotientGroup.eq_iff_div_mem.1 ξ.out_eq.symm
  simpa only [← mul_assoc, div_mul_cancel] using h heA hv.2 ξ j hj (x / ξ.out) hξ he

theorem hasIntegerTraces (hR : ReciprocityStep K p) (hΦ : HasWeilPolynomials Φ)
    {ρ : FullRepresentation p g (galoisGroup K)} (hρ : ρ.IsCyclotomic) {k : ℕ}
    {X : Level p g k (galoisGroup K)} (f : Φ.Surjection X) : HasIntegerTraces ρ X (f.family p) := by
  intro N _ hN n
  have hf := family_apply f N
  refine (f.surjective.denseRange.dense_image f.hom.continuous
    (dense_isWeilElement hR hΦ hρ (f.isOpenIn_comap hN) (n + 1))).mono ?_
  rintro _ ⟨e, ⟨q, hq, hc, h⟩, rfl⟩
  obtain ⟨-, s, h₁, h₂⟩ := h 1 (one_mem _) 1 (by simp)
  simp only [pow_one, one_mul] at h₁ h₂
  refine ⟨q, s, hq, by rwa [f.proj_hom], fun j => by rw [← map_pow, hf, h₁], h₂,
    f.surjective.forall.2 fun x hx j hj => ?_⟩
  rw [← map_pow, ← map_mul, hf]
  exact (h x (f.apply_mem_kernel.1 hx) j (Finset.Icc_subset_Icc_right n.le_succ hj)).1

end MainClauses.AnabelianReciprocity.Tower.Forms.Layers
