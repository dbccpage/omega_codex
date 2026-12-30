import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Euler
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Arc
import Gln.ArtinConjecture.AllFields.BaseChange.Units.LocalPairing
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {𝔭 : Ideal S.Λ} {w : Place p}
open AuxiliaryPrimeTowers

theorem AuxiliaryPrimeTowers.exists_pow_res (le : F' ≤ F) (g : F.G) : ∃ m ≠ 0, ∃ g', Fld.res le g' = g ^ m :=
  let ⟨m, m0, _, hm⟩ := F'.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  ⟨m, m0.ne', ⟨_, hm⟩, rfl⟩

theorem AuxiliaryPrimeTowers.res_mem {A : Type} [CommRing A] (le : F' ≤ F) {η} (h : η ∈ S.homs A) : η ∘ Fld.res le ∈ (S.above le).homs A :=
  let ⟨f, hf⟩ := S.mem_homs_iff.1 h
  (Lev.mem_homs_iff _).2 ⟨f.comp (Cl.map (K := F.G) (L := F'.G) le le_rfl).toMonoidHom, fun g =>
    (hf _).trans (congrArg (fun c => (f c).toAdd) (C.map_toCl le _ g).symm)⟩

theorem collides_norm [𝔭.IsPrime] (hp : (p : S.Λ) ∈ 𝔭) (le : F' ≤ F) :
    (S.above le).Collides (𝔭.comap (norm S le)) w ↔ S.Collides 𝔭 w := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 ‹_› hp
  rw [RingHom.comap_ker, collides_ker, collides_ker, chi_norm]
  refine ⟨fun h g hg => ?_, fun h g hg => h _ hg⟩
  obtain ⟨m, m0, a, e⟩ := exists_pow_res le g
  exact chi_eq_one_of_pow m0 (by rw [← map_pow, ← e]; exact h a (show (Fld.res le a).1 ∈ w.D from e ▸ w.D.pow_mem hg m))

theorem kida (le : F' ≤ F) (hG : IsGalPExt p F.G F'.G) (hu : UnramOutside F.G F'.G S.set) :
    ∃ u : S.Λˣ, (p : S.Λ) ∣ norm S le (S.above le).zeta - u * S.zeta ^ F'.G.relIndex F.G := by
  let I := Ideal.span {(p : S.Λ)}
  have : Nontrivial (S.Λ ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top (PComplete.mem_maximalIdeal p _))
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
  have lo := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  let ρ := MatRep.ofChar (chi (Ideal.Quotient.mk I)).toHomUnits
  obtain ⟨r, e⟩ := C.selIdeal_eq (W := ℤ_[p]) (ρ := ρ) F.le S.isLevel (.id _) inferInstance fun g => MatRep.ofChar_apply ..
  have e' := (C.selIdeal_eq (W := ℤ_[p]) (ρ := ρ.res hG.le) F'.le (S.above le).isLevel (norm S le) (C.local_push (G := (S.above le).LevelClassGroup) _) fun g =>
    (MatRep.ofChar_apply ..).trans (congrArg (Ideal.Quotient.mk I) (norm_of le g).symm)).2
  have := (Selmer.selIdeal_res_pExt F.odd (.xi F.le S.isLevel) hG hu r (Ideal.Quotient.mk_singleton_self _)).symm.trans e'
  rw [e, Ideal.span_singleton_pow] at this
  obtain ⟨u, hu⟩ := Fitting.associated_of_span_eq this
  obtain ⟨u, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom _ Ideal.Quotient.mk_surjective lo u
  exact ⟨u, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (hu.symm.trans (mul_comm _ _)))⟩

variable {ψ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n : ℕ}

theorem AuxiliaryPrimeTowers.padicInt_p_pow_ne_zero (n : ℕ) : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
theorem AuxiliaryPrimeTowers.layer_of (le : F' ≤ F) (h : ∀ g : F.G, ↑g ∈ F'.G ↔ (p : ℤ_[p]) ^ n ∣ ψ g) : ∃ ψ' : F'.G → ℤ_[p], IsLayer ψ n ψ' :=
  ⟨_, le, h, fun g => ((h (Fld.res le g)).1 g.2).choose_spec.symm⟩

def AuxiliaryPrimeTowers.modHom (hψ : ψ ∈ S.homs ℤ_[p]) (n : ℕ) : F.G →* Multiplicative (ZMod (p ^ n)) :=
  .mk' (fun g => .ofAdd (UnitsAndCharacters.rd _ (ψ g))) fun a b => by rw [hψ.1, map_add]; rfl
theorem AuxiliaryPrimeTowers.mem_modHom (hψ : ψ ∈ S.homs ℤ_[p]) {g} : g ∈ (modHom hψ n).ker ↔ (p : ℤ_[p]) ^ n ∣ ψ g := by
  rw [← Nat.cast_pow]; exact UnitsAndCharacters.rd_eq_zero_iff_dvd (N := p ^ n)

theorem exists_layer (hψ : ψ ∈ S.homs ℤ_[p]) (n : ℕ) : ∃ (F' : Fld E) (ψ' : F'.G → ℤ_[p]), IsLayer ψ n ψ' :=
  have le := Subgroup.map_subtype_le (modHom hψ n).ker
  ⟨F.extend ⟨(modHom hψ n).ker.map F.G.subtype, F.K.isOpen.isOpenMap_subtype_val _
    ((isOpen_discrete {0}).preimage ((UnitsAndCharacters.continuous_padicReduction (N := p ^ n)).comp (S.mem_homs_padic.1 hψ).2.1))⟩ le,
    layer_of (by exact le) fun _ => (Subgroup.mem_map_iff_mem F.G.subtype_injective).trans (mem_modHom hψ)⟩
theorem isLayer_zero (ψ : F.G → ℤ_[p]) : IsLayer ψ 0 ψ := ⟨le_rfl, fun g => iff_of_true g.2 (by simp), fun g => by rw [pow_zero, one_mul]; rfl⟩
theorem exists_layer_of_step (h : F.IsStep F' (bar ψ)) : ∃ ψ' : F'.G → ℤ_[p], IsLayer ψ 1 ψ' :=
  layer_of h.le fun g => by rw [h.ker, pow_one]; exact Probe.toZMod_eq_zero

theorem IsLayer.trans_iff {F'' : Fld E} {ψ'' : F''.G → ℤ_[p]} {m : ℕ} (h : IsLayer ψ n ψ') : IsLayer ψ' m ψ'' ↔ IsLayer ψ (n + m) ψ'' := by
  have d (g : F'.G) : (p : ℤ_[p]) ^ (n + m) ∣ ψ (Fld.res h.le g) ↔ (p : ℤ_[p]) ^ m ∣ ψ' g := by rw [← h.eq, pow_add, mul_dvd_mul_iff_left (padicInt_p_pow_ne_zero n)]
  have i {g} (k : (p : ℤ_[p]) ^ (n + m) ∣ ψ g) := (h.mem_iff g).2 ((pow_dvd_pow _ le_self_add).trans k)
  refine ⟨fun k => ⟨k.le.trans h.le, fun g => ⟨fun a => (d ⟨g, k.le a⟩).2 ((k.mem_iff _).1 a), fun a => (k.mem_iff ⟨g, i a⟩).2 ((d _).1 a)⟩, fun g => ?_⟩,
    fun k => ⟨fun g a => i ((k.mem_iff ⟨g, k.le a⟩).1 a), fun g => (k.mem_iff (Fld.res h.le g)).trans (d g), fun g => mul_left_cancel₀ (padicInt_p_pow_ne_zero n) ?_⟩⟩
  · rw [pow_add, mul_assoc, k.eq, h.eq]; rfl
  · rw [h.eq, ← mul_assoc, ← pow_add, k.eq]; rfl

theorem IsLayer.spec (h : IsLayer ψ n ψ') (hψ : ψ ∈ S.homs ℤ_[p]) (h0 : bar ψ ≠ 0) : ψ' ∈ (S.above h.le).homs ℤ_[p] ∧ bar ψ' ≠ 0 ∧
    IsGalPExt p F.G F'.G ∧ UnramOutside F.G F'.G S.set ∧ F'.G.relIndex F.G = p ^ n := by
  obtain ⟨a, b, c⟩ := S.mem_homs_padic.1 hψ
  have su := Probe.surjective hψ h0
  refine ⟨(Lev.mem_homs_padic _).2 ⟨fun u v => mul_left_cancel₀ (padicInt_p_pow_ne_zero n) (by simp only [mul_add, h.eq, map_mul, a]), ?_,
    fun w hw g hg => mul_left_cancel₀ (padicInt_p_pow_ne_zero n) (by rw [h.eq, c w hw _ hg, mul_zero])⟩, fun z => ?_,
    ⟨F'.K.isOpen, h.le, fun g hg u hu => (h.mem_iff (⟨g, hg⟩ * ⟨u, h.le hu⟩ * ⟨g, hg⟩⁻¹)).2 ?_, n, fun g hg => (h.mem_iff (⟨g, hg⟩ ^ p ^ n)).2 ?_⟩,
    fun w hw g hg => (h.mem_iff ⟨g, hg.2⟩).2 (by rw [c w hw _ hg.1]; simp), ?_⟩
  · exact ((continuous_const_mul _).isClosedEmbedding (mul_right_injective₀ (padicInt_p_pow_ne_zero (p := p) n))).isInducing.continuous_iff.2
      ((b.comp (Fld.res h.le).continuous).congr fun g => (h.eq g).symm)
  · obtain ⟨g, hg⟩ := su (p ^ n)
    have := (mul_eq_left₀ (padicInt_p_pow_ne_zero n)).1 ((h.eq ⟨g, (h.mem_iff g).2 hg.symm.dvd⟩).trans hg)
    exact one_ne_zero (((congrArg PadicInt.toZMod this).trans (map_one _)).symm.trans (congrFun z _))
  · rw [a, a, Probe.hom_inv hψ, add_neg_cancel_comm]; exact (h.mem_iff _).1 hu
  · rw [Probe.hom_pow hψ]; simp
  · rw [Subgroup.relIndex, show F'.G.subgroupOf F.G = (modHom hψ n).ker from Subgroup.ext fun g => (h.mem_iff g).trans (mem_modHom hψ).symm,
      Subgroup.index_ker, MonoidHom.range_eq_top.2 (by exact (ZMod.ringHom_surjective (UnitsAndCharacters.rd (p ^ n))).comp su)]
    simp

namespace AuxiliaryPrimeTowers
open PowerSeries
variable {R : Type} [CommRing R] [CharP R p] (x : S.Λ →+* R) (hψ : ψ ∈ S.homs ℤ_[p])
include hψ

theorem fn_choose (k : ℕ) : S.IsFn fun g => Ring.choose (ψ g) k := by
  obtain ⟨c, rfl⟩ := Lev.isFn_of_mem hψ
  exact ⟨(mahler k).comp c, rfl⟩

theorem exists_arc : ∃ y : S.Λ →+* R⟦X⟧, ∀ μ k, coeff k (y μ) = dv x (fun g => Ring.choose (ψ g) k) μ := by
  refine ⟨.mk' ⟨⟨fun μ => .mk fun k => dv x (fun g => Ring.choose (ψ g) k) μ, ?_⟩, fun μ ν => ?_⟩ fun μ ν => ?_, fun μ k => coeff_mk k fun k => dv x (fun g => Ring.choose (ψ g) k) μ⟩ <;> ext k
  · simp [dv_one_eq_fp_bar x (fn_choose hψ k), bar, UnitsAndCharacters.additiveCharacter_one hψ.1, Ring.choose_zero_ite]
  · simp only [coeff_mul, coeff_mk]
    rw [← Finset.sum_coe_sort]
    exact dv_mul_eq_sum x (fn_choose hψ k) _ _ (fun _ => ⟨fn_choose hψ _, fn_choose hψ _⟩)
      (fun a b => by rw [hψ.1, Ring.add_choose_eq _ (.all _ _), ← Finset.sum_coe_sort]) μ ν
  · simp [dv_add_right x (fn_choose hψ k)]

omit hψ in
theorem lucas (a : ℤ_[p]) (n k : ℕ) :
    PadicInt.toZMod (Ring.choose ((p : ℤ_[p]) ^ n * a) k) = if p ^ n ∣ k then PadicInt.toZMod (Ring.choose a (k / p ^ n)) else 0 := by
  have pw (m : ℕ) : binomialSeries ℤ_[p] a ^ m = binomialSeries ℤ_[p] (m * a) := by
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, ih, add_mul]
  have fr (f : (ZMod p)⟦X⟧) : f ^ p ^ n = expand (p ^ n) (NeZero.ne _) f := by
    rw [← MvPowerSeries.map_iterateFrobenius_expand p (NeZero.ne p) f n, Subsingleton.elim (iterateFrobenius (ZMod p) p n) (.id _)]; rfl
  have := fr (map PadicInt.toZMod (binomialSeries ℤ_[p] a))
  rw [← map_pow, pw] at this
  simpa [coeff_expand] using congrArg (coeff k) this
end AuxiliaryPrimeTowers

theorem IsLayer.order (h : IsLayer ψ n ψ') (hψ : ψ ∈ S.homs ℤ_[p]) (h0 : bar ψ ≠ 0) [𝔭.IsPrime] (hp : (p : S.Λ) ∈ 𝔭) (m : ℕ) :
    (∀ k < m, (S.above h.le).zetaMul (fun g => Ring.choose (ψ' g) k) ∈ 𝔭.comap (norm S h.le)) ↔
      ∀ k < m, S.zetaMul (fun g => Ring.choose (ψ g) k) ∈ 𝔭 := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 ‹_› hp
  obtain ⟨hψ', -, g, un, ix⟩ := h.spec hψ h0
  obtain ⟨y, hy⟩ := exists_arc x hψ
  obtain ⟨y', hy'⟩ := exists_arc (x.comp (norm S h.le)) hψ'
  have e μ : y (norm S h.le μ) = (y' μ).expand (p ^ n) (NeZero.ne _) := by
    ext k
    rw [hy, ← dv_comp_norm x _ (fn_choose hψ k), PowerSeries.coeff_expand, hy']
    have L g := lucas (ψ' g) n k
    simp only [h.eq] at L
    split_ifs at L ⊢
    · exact derivative_congr _ (fn_choose (res_mem h.le hψ) k) (fn_choose hψ' _) (funext L) _
    · refine (derivative_congr _ (fn_choose (res_mem h.le hψ) k) (Lev.isFn_one.smul 0) (funext fun g => (L g).trans (by simp [bar])) _).trans ?_
      rw [dv_smul_left _ Lev.isFn_one]; simp
  obtain ⟨u, hu⟩ := kida h.le g un
  replace hu := map_dvd y hu
  rw [map_natCast, ← map_natCast (PowerSeries.C (R := Ω)), CharP.cast_eq_zero, map_zero, zero_dvd_iff, map_sub, sub_eq_zero, e] at hu
  replace hu := congrArg PowerSeries.order hu
  rw [PowerSeries.order_expand, map_mul, PowerSeries.order_mul, PowerSeries.order_zero_of_unit (u.isUnit.map y), zero_add, map_pow,
    PowerSeries.order_pow, ix, nsmul_eq_mul, nsmul_eq_mul] at hu
  replace hu := (ENat.mul_right_strictMono (NeZero.ne _) (ENat.coe_ne_top _)).injective hu
  have o (f : PowerSeries Ω) : (∀ k < m, f.coeff k = 0) ↔ m ≤ f.order :=
    ⟨f.nat_le_order m, fun h k lt => f.coeff_of_lt_order k ((Nat.cast_lt.2 lt).trans_le h)⟩
  simp only [RingHom.comap_ker, RingHom.mem_ker, zetaMul_eq _ (fn_choose hψ _), zetaMul_eq _ (fn_choose hψ' _), ← hy, ← hy', o, hu]

end ArtinAllFields.BaseChange₃
