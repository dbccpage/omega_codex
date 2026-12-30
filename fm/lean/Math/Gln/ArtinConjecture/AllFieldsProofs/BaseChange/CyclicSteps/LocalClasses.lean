import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TowerDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.LocalFiniteGeneration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicStepsUnramified
open ArtinSoluble ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {H : Subgroup (𝔾 p)} {w : Place p}

theorem eq_one_of_clKer {M : Type} [CommGroup M] [TopologicalSpace M] [IsFiniteZpModule p M] (f : H →ₜ* M) {x : H}
    (hx : x ∈ clKer H Set.univ) : f x = 1 :=
  IsFiniteZpModule.eq_one (p := p) fun U => clKer_le_comap_open f U (IsFiniteZpModule.exists_pow_mem U) (fun _ hw => absurd trivial hw) hx

theorem eq_one_of_torsion (f : H →ₜ* Multiplicative ℤ_[p]) {x : H} (h : IsOfFinOrder (cl H Set.univ (x : 𝔾 p))) :
    f x = 1 := by
  rw [cl_coe, isOfFinOrder_iff_pow_eq_one] at h
  obtain ⟨n, hn, e⟩ := h
  rw [← map_pow] at e
  have := eq_one_of_clKer f ((QuotientGroup.eq_one_iff (N := clKer H Set.univ) _).1 e)
  rw [map_pow] at this
  have : n • (f x).toAdd = 0 := by rw [← toAdd_pow, this, toAdd_one]
  rw [smul_eq_zero] at this
  exact toAdd_eq_zero.1 (this.resolve_left hn.ne')

theorem exists_class (f : H →ₜ* Multiplicative ℤ_[p]) : ∃ η : 𝔾 p → ZMod p,
    (∀ g ∈ H, ∀ h ∈ H, η (g * h) = η g + η h) ∧ (∀ g ∈ H, IsOfFinOrder (cl H Set.univ g) → η g = 0) ∧
      ∀ g : H, η g = PadicInt.toZMod (f g).toAdd := by
  classical
  refine ⟨fun g => if h : g ∈ H then PadicInt.toZMod (f ⟨g, h⟩).toAdd else 0, fun g hg h hh => ?_, fun g hg ht => ?_, fun g => ?_⟩
  · simp only [dif_pos hg, dif_pos hh, dif_pos (H.mul_mem hg hh)]
    rw [← map_add, ← toAdd_mul, ← map_mul]; rfl
  · simp only [dif_pos hg]
    rw [eq_one_of_torsion f (x := ⟨g, hg⟩) ht, toAdd_one, map_zero]
  · simp only [dif_pos g.2]

theorem exists_padic_lift (F : Fld E) (w : Place p) {η : 𝔾 p → ZMod p}
    (mul : ∀ g ∈ w.D ⊓ F.G, ∀ h ∈ w.D ⊓ F.G, η (g * h) = η g + η h)
    (tor : ∀ g ∈ w.D ⊓ F.G, IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → η g = 0) :
    ∃ f : ↥(w.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p], ∀ g : ↥(w.D ⊓ F.G), η g = PadicInt.toZMod (f g).toAdd := by
  classical
  have := LocalFinite.zpFinite F.K w Set.univ
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (Cl (w.D ⊓ F.G) Set.univ) (p := p)
  let k : ↥(w.D ⊓ F.G) →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (η g)) fun a b =>
    (congrArg Multiplicative.ofAdd (mul a a.2 b b.2)).trans (ofAdd_add _ _)
  have hk : clKer (w.D ⊓ F.G) Set.univ ≤ k.ker := fun x hx => by
    refine congrArg Multiplicative.ofAdd (tor x x.2 ?_)
    rw [cl_coe, show toCl (w.D ⊓ F.G) Set.univ x = 1 from (QuotientGroup.eq_one_iff _).2 hx]
    exact IsOfFinOrder.one
  let K : Cl (w.D ⊓ F.G) Set.univ →* Multiplicative (ZMod p) := QuotientGroup.lift _ k hk
  have Kv : ∀ g : ↥(w.D ⊓ F.G), K (toCl (w.D ⊓ F.G) Set.univ g) = .ofAdd (η g) := fun g => rfl
  have Kt : ∀ t : CommGroup.torsion (Cl (w.D ⊓ F.G) Set.univ), K (t : Cl (w.D ⊓ F.G) Set.univ) = 1 := by
    rintro ⟨t, ht⟩
    obtain ⟨g, rfl⟩ := toCl_surjective (w.D ⊓ F.G) Set.univ t
    rw [Kv, tor g g.2 (by rw [cl_coe]; exact ht), ofAdd_zero]
  let L : (Fin n → ℤ_[p]) →+ ZMod p := AddMonoidHom.mk' (fun v => (K (e.symm (1, .ofAdd v))).toAdd) fun a b => by
    rw [← toAdd_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk, one_mul, ofAdd_add]
  let c : Fin n → ℤ_[p] := fun i => ((L (Pi.single i 1)).val : ℤ_[p])
  have hL : ∀ v, L v = ∑ i, PadicInt.toZMod (v i * c i) := fun v => by
    have hpv : ∀ u, L ((p : ℤ_[p]) • u) = 0 := fun u => by
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨r, hr⟩ : (p : ℤ_[p]) ∣ v i - ((PadicInt.toZMod (v i)).val : ℤ_[p]) := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
        map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have : Pi.single i (v i) = (PadicInt.toZMod (v i)).val • Pi.single (M := fun _ : Fin n => ℤ_[p]) i 1 +
        (p : ℤ_[p]) • Pi.single i r := by
      rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add, nsmul_one, smul_eq_mul, ← hr, add_sub_cancel]
    rw [this, map_add, hpv, add_zero, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, map_mul]
    simp only [c, map_natCast, ZMod.natCast_zmod_val]
  let P : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
    ⟨MonoidHom.mk' (fun v => .ofAdd (∑ i, v.toAdd i * c i)) fun a b => by
      rw [← ofAdd_add, ← Finset.sum_add_distrib]
      simp only [toAdd_mul, Pi.add_apply, add_mul],
      continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => (((continuous_apply i).comp continuous_toAdd).mul continuous_const))⟩
  refine ⟨(P.comp ⟨(MonoidHom.snd _ _).comp e.toMulEquiv.toMonoidHom, continuous_snd.comp e.continuous⟩).comp
    (toCl (w.D ⊓ F.G) Set.univ), fun g => ?_⟩
  set a := toCl (w.D ⊓ F.G) Set.univ g with ha
  have hd : K a = K (e.symm (1, (e a).2)) := by
    have : e a = ((e a).1, 1) * (1, (e a).2) := by simp
    conv_lhs => rw [← e.symm_apply_apply a, this, map_mul, map_mul, he, Kt, one_mul]
  have key : η g = L (e a).2.toAdd := by
    show η g = (K (e.symm (1, (e a).2))).toAdd
    rw [← hd, ha, Kv, toAdd_ofAdd]
  rw [key, hL, ← map_sum]
  rfl

theorem ramified_class (hw : w.IsDeep F.G) : ∃ η : 𝔾 p → ZMod p,
    (∀ g ∈ w.D ⊓ F.G, ∀ h ∈ w.D ⊓ F.G, η (g * h) = η g + η h) ∧
    (∀ g ∈ w.D ⊓ F.G, IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → η g = 0) ∧ w ∉ pPlaces p ∧
    ∃ g ∈ w.I ⊓ F.G, η g ≠ 0 := by
  obtain ⟨q, rfl, hq⟩ := Place.IsMoving.exists_marked hw.1 F.K
  obtain ⟨f, hτ, -⟩ := Marked.IsDeep.exists_coords (K := F.K) ⟨hq, hw⟩
  let π : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
    ⟨MonoidHom.mk' (fun x => .ofAdd x.toAdd.1) fun _ _ => rfl, continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)⟩
  obtain ⟨η, a, b, c⟩ := exists_class (H := q.w.D ⊓ F.G) (π.comp f)
  refine ⟨η, a, b, hw.1.not_mem_pPlaces, q.τ, hq.isTau.1, ?_⟩
  rw [c ⟨q.τ, q.w.I_le_D hq.isTau.1.1, hq.isTau.1.2⟩, ContinuousMonoidHom.comp_toFun, hτ _ rfl]
  change PadicInt.toZMod (1 : ℤ_[p]) ≠ 0
  rw [map_one]; exact one_ne_zero

theorem wild_class (hw : w ∈ pPlaces p) {g : F.G} (hg : ↑g ∈ w.D) (hσ : F.σ g ≠ 0) : ∃ η : 𝔾 p → ZMod p,
    (∀ g ∈ w.D ⊓ F.G, ∀ h ∈ w.D ⊓ F.G, η (g * h) = η g + η h) ∧
    (∀ g ∈ w.D ⊓ F.G, IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → η g = 0) ∧ η g = 0 ∧
    ∃ h ∈ w.D ⊓ F.G, η h ≠ 0 := by
  obtain ⟨f, hI, hφ⟩ := Place.exists_unramChar F.K w
  obtain ⟨φ, hf⟩ := w.exists_isFrob F.K
  obtain ⟨c, hc, -, red, zero, -⟩ := F.exists_cyc
  obtain ⟨cmul, ccont, -⟩ := (wildLev F).mem_homs_padic.1 (hc _)
  let g₀ : ↥(w.D ⊓ F.G) := ⟨g, hg, g.2⟩
  have hu : IsUnit (c g) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, red]; exact hσ
  obtain ⟨i, hi⟩ := hu.exists_left_inv
  let a : ℤ_[p] := (f g₀).toAdd * i
  let l : ↥(w.D ⊓ F.G) → ℤ_[p] := fun x => (f x).toAdd - a * c ⟨x, x.2.2⟩
  have lmul : ∀ x y, l (x * y) = l x + l y := fun x y => by
    have : c ⟨(x * y : ↥(w.D ⊓ F.G)), (x * y).2.2⟩ = c ⟨x, x.2.2⟩ + c ⟨y, y.2.2⟩ := cmul ⟨x, x.2.2⟩ ⟨y, y.2.2⟩
    simp only [l, map_mul, toAdd_mul, this]; ring
  have lcont : Continuous l :=
    (continuous_toAdd.comp f.continuous).sub (continuous_const.mul (ccont.comp (continuous_subtype_val.subtype_mk _)))
  have lg : l g₀ = 0 := by
    show (f g₀).toAdd - a * c g = 0
    linear_combination -(f g₀).toAdd * hi
  have ne : ∃ x, l x ≠ 0 := by
    by_cases ha : a = 0
    · refine ⟨⟨φ, hf.mem_D, hf.mem⟩, ?_⟩
      simp only [l, ha, zero_mul, sub_zero, hφ ⟨φ, hf.mem_D, hf.mem⟩ hf, toAdd_ofAdd]
      exact one_ne_zero
    · obtain ⟨u, hu⟩ : IsUnit ((p + 1 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
      obtain ⟨x, hx, hxe⟩ := exists_mem_I_eps_eq hw u
      obtain ⟨k, hk, -, hxk⟩ := F.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero x
      refine ⟨⟨x ^ k, pow_mem (w.I_le_D hx) k, hxk⟩, ?_⟩
      have : c ⟨x ^ k, hxk⟩ ≠ 0 := fun h0 => by
        have e : eps p (x ^ k) = 1 := (zero ⟨x ^ k, hxk⟩).1 h0
        rw [map_pow, hxe, ← Units.val_eq_one, Units.val_pow_eq_pow_val, hu, ← Nat.cast_pow, Nat.cast_eq_one] at e
        simp [hk.ne', NeZero.ne p] at e
      simp only [l, hI ⟨x ^ k, pow_mem (w.I_le_D hx) k, hxk⟩ (pow_mem hx k), toAdd_one, zero_sub, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
      exact ⟨ha, this⟩
  classical
  have ex : ∃ m : ℕ, ∃ x, ¬ (p : ℤ_[p]) ^ (m + 1) ∣ l x := by
    obtain ⟨x, hx⟩ := ne
    refine ⟨(l x).valuation, x, fun h => ?_⟩
    have := (PadicInt.mem_span_pow_iff_le_valuation _ hx _).1 (Ideal.mem_span_singleton.2 h)
    omega
  have dvd : ∀ x, (p : ℤ_[p]) ^ Nat.find ex ∣ l x := fun x => by
    rcases h : Nat.find ex with - | m
    · simp
    · by_contra hn
      have := Nat.find_min ex (m := m) (by omega)
      exact this ⟨x, hn⟩
  choose l' hl' using dvd
  have pne : (p : ℤ_[p]) ^ Nat.find ex ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  let L : ↥(w.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p] := ⟨MonoidHom.mk' (fun x => .ofAdd (l' x)) fun x y =>
    congrArg Multiplicative.ofAdd (show l' (x * y) = l' x + l' y from mul_left_cancel₀ pne (by rw [mul_add, ← hl', ← hl', ← hl', lmul])),
    continuous_ofAdd.comp ((Continuous.isClosedEmbedding (continuous_const_mul ((p : ℤ_[p]) ^ Nat.find ex))
      fun _ _ h => mul_left_cancel₀ pne h).continuous_iff.2 (lcont.congr hl'))⟩
  obtain ⟨η, A, B, C⟩ := exists_class L
  refine ⟨η, A, B, ?_, ?_⟩
  · rw [C g₀]
    show PadicInt.toZMod (l' g₀) = 0
    rw [(mul_eq_zero.1 ((hl' g₀).symm.trans lg)).resolve_left pne, map_zero]
  · obtain ⟨x, hx⟩ := Nat.find_spec ex
    refine ⟨x, x.2, fun h0 => hx ?_⟩
    rw [C x] at h0
    rw [pow_succ, hl' x]
    refine mul_dvd_mul_left _ ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact h0

end ArtinAllFieldsProofs.CyclicStepsUnramified
