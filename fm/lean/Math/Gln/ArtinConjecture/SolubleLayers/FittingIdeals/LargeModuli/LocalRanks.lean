import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.HeightTwo
namespace ArtinSoluble.R.Setting
open Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {w : Place p}

theorem IsLarge.eq_one_of_mem_inertia_of_toT_eq_one (h : D.IsLarge S) (hc : D.CStable S) (hw : w ∈ S) (hp : w ∉ pPlaces p) {g : D.GK}
    (hg : ↑g ∈ w.I) (h1 : D.toT S g = 1) : g = 1 := by
  have hd := h.deep w hw hp
  obtain ⟨q, rfl, hq⟩ := hd.1.exists_marked D.K
  obtain ⟨F, hF, hF0⟩ := h.L1 S h.1 le_rfl q ⟨hq, hd⟩ hw _ (h.good _ hw hp).c_notMem_prime
  let f : D.GK → ℤ_[p] := fun x => (F (toCl _ S x)).toAdd
  have hf : Continuous f := continuous_toAdd.comp (F.comp (toCl _ S)).continuous
  have hm : ∀ a b, f (a * b) = f a + f b := by simp [f]
  have hu : ∀ v ∉ S, ∀ x : D.GK, ↑x ∈ v.I → f x = 0 := fun v hv x hx => by
    simp only [f, ← cl_coe, cl_eq_one_of_mem_I hv hx]; simp
  have h2 := toTor_eq_one.1 h1 (fun x => f x - f (D.cK x)) ⟨hf.sub (hf.comp D.cK.continuous),
    fun a b => by simp only [map_mul, hm]; ring, fun v hv x hx => by
      rw [hu v hv x hx, hu (D.c • v) (by rwa [(hc.isStable h.stable).smul_mem_iff D.conjugation_mem_conjugationFixedField]) _ (by simpa), sub_self],
    fun a b e => by
      obtain rfl : b = D.cK a := Subtype.ext e
      obtain ⟨n, hn⟩ : ∃ n : D.GK, D.cK (D.cK a) = n * a * n⁻¹ := ⟨⟨_, D.N_le_K D.c_sq⟩, by ext; simp [mul_assoc]⟩
      simp [hn, f]⟩
  have h3 : f (D.cK g) = 0 := by simp only [f, ← cl_coe, hF0 (D.cK g) (by simpa)]; rfl
  simp only [h3, sub_zero] at h2
  have ht1 : q.w.tame 1 = 0 := by simpa using q.w.tame_mul 1 1
  let H : Subgroup D.GK := .ofDiv {x | ↑x ∈ q.w.I ∧ q.w.tame x = f x * q.w.tame q.τ} ⟨1, q.w.I.one_mem, by simp [f, ht1]⟩
    fun a ha b hb => by
      have hab := q.w.I.mul_mem ha.1 (q.w.I.inv_mem hb.1)
      have e1 := q.w.tame_mul (a * (b : 𝔾 p)⁻¹) b
      have e2 := hm (a * b⁻¹) b
      rw [Place.eps_eq_one_of_mem_I hp hab, inv_mul_cancel_right, ha.2, hb.2, Units.val_one] at e1
      rw [inv_mul_cancel_right] at e2
      exact ⟨hab, by push_cast; linear_combination q.w.tame q.τ * e2 - e1⟩
  have hH : IsClosed (H : Set D.GK) := (q.w.isClosed_I.preimage continuous_subtype_val).inter
    (isClosed_eq (q.w.continuous_tame.comp continuous_subtype_val) (hf.mul continuous_const))
  obtain ⟨x, hx, e⟩ := hq.isTau.I_le hd.1 (H := H.map (Subgroup.subtype _))
    (D.K.isClosed.isClosedMap_subtype_val _ hH)
    ⟨⟨q.τ, hq.isTau.1.2⟩, ⟨hq.isTau.1.1, by simp only [f, ← cl_coe, hF]; simp⟩, rfl⟩ ⟨hg, g.2⟩
  obtain rfl : x = g := Subtype.ext e
  exact Subtype.ext (hd.1.tame_injOn hg q.w.I.one_mem (by rw [hx.2, h2, zero_mul]; exact ht1.symm))

theorem IsLarge.toT_tau_ne_one (h : D.IsLarge S) (hc : D.CStable S) (hw : w ∈ S) (hp : w ∉ pPlaces p) {τ : D.GK}
    (hτ : w.IsTau D.K τ) : D.toT S τ ≠ 1 := fun e => hτ.tame_ne_zero hp (by
  rw [h.eq_one_of_mem_inertia_of_toT_eq_one hc hw hp hτ.1.1 e]; simpa using w.tame_mul 1 1)

theorem _root_.ArtinSoluble.R.Moduli.exists_eps_eq_one (x y : D.GK) {C : Set D.GK} (hC : IsClosed C)
    (h : ∀ a b : ℕ, a.Coprime b → x ^ a / y ^ b ∈ C) : ∃ z ∈ C, eps p z = 1 := by
  have hc : Continuous fun z : D.GK => (eps p z : ℤ_[p]) :=
    Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)
  suffices (1 : ℤ_[p]) ∈ closure ((fun z : D.GK => (eps p z : ℤ_[p])) '' C) by
    obtain ⟨z, hz, e⟩ := (hC.isCompact.image hc).isClosed.closure_subset this
    exact ⟨z, hz, Units.ext e⟩
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hδ
  have := ZMod.isCyclic_units_of_prime_pow p Fact.out D.p_ne_two n
  let e : D.GK →* (ZMod (p ^ n))ˣ :=
    (Units.map (PadicInt.toZModPow n).toMonoidHom).comp ((eps p).toMonoidHom.comp (Subgroup.subtype _))
  obtain ⟨t, ht⟩ := IsCyclic.exists_monoid_generator (α := (ZMod (p ^ n))ˣ)
  obtain ⟨i, hi : t ^ i = _⟩ := ht (e x)
  obtain ⟨j, hj : t ^ j = _⟩ := ht (e y)
  obtain ⟨a, b, hab, ha, hb⟩ := Nat.exists_coprime j i
  have h1 : e (x ^ a / y ^ b) = 1 := by
    generalize j.gcd i = d at ha hb
    rw [map_div, map_pow, map_pow, ← hi, ← hj, ← pow_mul, ← pow_mul, div_eq_one, ha, hb]
    congr 1; ring
  refine ⟨_, ⟨_, h a b hab, rfl⟩, lt_of_le_of_lt ?_ hn⟩
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_one]
  exact (congrArg Units.val h1).symm

variable (D) in
theorem indepPair_of_mem_pPlaces (hp : w ∈ pPlaces p) :
    ∃ g₁ g₂ : D.GK, ↑g₁ ∈ w.D ⊓ epsKer p ∧ ↑g₂ ∈ w.D ⊓ epsKer p ∧ IndepPair (D.toΓ g₁) (D.toΓ g₂) := by
  obtain ⟨g, a, hg, ha⟩ := D.local_rank hp (n := 4) (by have := D.seven_le; omega)
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  have key : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → ∃ z : D.GK, ↑z ∈ w.D ⊓ epsKer p ∧ a k (D.toΓ z) = 1 ∧
      ∃ l, (l = i ∨ l = j) ∧ a l (D.toΓ z) ≠ 1 := by
    intro i j k hij hki hkj
    let N : Fin 4 → Set D.GK := fun l => {z | ‖(a l (D.toΓ z)).toAdd‖ = ‖(a l (D.toΓ (g l))).toAdd‖}
    have hN : ∀ l, IsClosed (N l) := fun l =>
      isClosed_eq (continuous_toAdd.comp ((a l).comp D.toΓ).continuous).norm continuous_const
    have hN1 : ∀ l, ∀ z ∈ N l, a l (D.toΓ z) ≠ 1 := fun l z hz e =>
      (ha l l).1 (toAdd_eq_zero.1 (norm_eq_zero.1 (hz.symm.trans (by rw [e, toAdd_one, norm_zero])))) rfl
    obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := Moduli.exists_eps_eq_one (g i) (g j)
      (C := {z : D.GK | ((z : 𝔾 p) ∈ w.D ∧ a k (D.toΓ z) = 1) ∧ (z ∈ N i ∨ z ∈ N j)})
      (((w.isClosed_D.preimage continuous_subtype_val).inter
        (isClosed_eq ((a k).comp D.toΓ).continuous continuous_const)).inter ((hN i).union (hN j))) fun m n hmn => by
        refine ⟨⟨w.I_le_D (div_mem (pow_mem (hg i) m) (pow_mem (hg j) n)), by
          simp [(ha _ _).2 hki, (ha _ _).2 hkj]⟩, ?_⟩
        simp only [N, Set.mem_setOf_eq, map_div, map_pow, (ha _ _).2 hij, (ha _ _).2 hij.symm, one_pow, div_one,
          one_div, toAdd_inv, toAdd_pow, norm_neg, nsmul_eq_mul, norm_mul]
        rcases Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) m with h | h
        · left; rw [PadicInt.norm_natCast_eq_one_iff.2 h, one_mul]
        · right; rw [PadicInt.norm_natCast_eq_one_iff.2 (hmn.coprime_dvd_left h), one_mul]
    exact ⟨z, ⟨h1, h4⟩, h2, h3.elim (fun h => ⟨i, .inl rfl, hN1 _ _ h⟩) fun h => ⟨j, .inr rfl, hN1 _ _ h⟩⟩
  obtain ⟨y, hy, -, l, hl, hly⟩ := key 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨x, hx, hlx, m, -, hm⟩ := key 2 3 l (by decide) (by omega) (by omega)
  exact ⟨x, y, hx, hy, .of_hom (not_isOfFinOrder_of_isMulTorsionFree fun e => hm (by rw [e, map_one])) (a l) hlx
    (not_isOfFinOrder_of_isMulTorsionFree hly)⟩

theorem IsLarge.indepPair (h : D.IsLarge S) (hc : D.CStable S) (hw : w ∈ S) :
    ∃ g₁ g₂ : D.GK, ↑g₁ ∈ w.D ⊓ epsKer p ∧ ↑g₂ ∈ w.D ⊓ epsKer p ∧ IndepPair (D.toT S g₁) (D.toT S g₂) := by
  by_cases hp : w ∈ pPlaces p
  · obtain ⟨a, b, ha, hb, e⟩ := D.indepPair_of_mem_pPlaces hp
    exact ⟨a, b, ha, hb, .of_map (D.TorusToGamma h.pPlaces_subset) e⟩
  obtain ⟨τ, hτ⟩ := Place.exists_isTau D.K hp
  obtain ⟨-, g, hg, hgK, hg1⟩ := h.good w hw hp
  have hd := (h.deep w hw hp).2
  exact ⟨⟨τ, hτ.1.2⟩, ⟨g, hgK⟩, ⟨w.I_le_D hτ.1.1, hd ⟨w.I_le_D hτ.1.1, hτ.1.2⟩⟩, ⟨hg, hd ⟨hg, hgK⟩⟩,
    .of_hom (not_isOfFinOrder_of_isMulTorsionFree (h.toT_tau_ne_one hc hw hp hτ)) (D.TorusToGamma h.pPlaces_subset)
      (toTor_inertia hp hτ.1.1) (not_isOfFinOrder_of_isMulTorsionFree hg1)⟩

end ArtinSoluble.R.Setting
