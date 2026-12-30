import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.LocalDuality
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
namespace ArtinSoluble.R.Local
open DiscreteCohomology Setting
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {T : D.Tower} {B L : D.Layer} {v : Place p}

theorem exists_bot_dvd (hB : T.Bot B) (a : D.Γ →ₜ* Multiplicative ℤ_[p]) {c : ℤ_[p]} (hc : c ≠ 0) :
    ∃ B', T.Bot B' ∧ T.Over B B' ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ((g : 𝔾 p) ∈ B'.U ↔ c ∣ (a (D.toΓ g)).toAdd) := by
  let O : Subgroup D.Γ := (Ideal.span {c}).toAddSubgroup.toSubgroup.comap a.toMonoidHom
  have hO : ∀ x, x ∈ O ↔ c ∣ (a x).toAdd := fun x => Ideal.mem_span_singleton
  have oO : IsOpen (O : Set D.Γ) := by
    convert (isOpen_dvd hc).preimage (continuous_toAdd.comp a.continuous)
    exact Set.ext hO
  clear_value O
  let U : LimitField p := B.U ⊓ ⟨(O.comap D.toΓ.toMonoidHom).map (Subgroup.subtype _),
    D.K.isOpen.isOpenMap_subtype_val _ (oO.preimage D.toΓ.continuous)⟩
  have le : U ≤ B.U := inf_le_left
  have hU : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ((g : 𝔾 p) ∈ U ↔ D.toΓ g ∈ O) := fun g hg =>
    (and_iff_right hg).trans (Subgroup.mem_map_iff_mem (f := Subgroup.subtype _) Subtype.val_injective)
  clear_value U
  have one : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → D.toΓ g = 1 → (g : 𝔾 p) ∈ U := fun g hg h => (hU g hg).2 (h ▸ O.one_mem)
  have hc' : ∀ x, D.toΓ (D.cK x) = (D.toΓ x)⁻¹ := fun x => toTor_conj rfl
  have un : UnramOutside B.U U (pPlaces p) := fun w hw g hg => one ⟨g, B.le_K hg.2⟩ hg.2 (toTor_inertia hw hg.1)
  have cK : ∀ g ∈ D.K, ∀ x ∈ U, g * x * g⁻¹ ∈ U := fun g hg x hx =>
    (hU (⟨g, hg⟩ * ⟨x, B.le_K (le hx)⟩ * ⟨g, hg⟩⁻¹) (B.conj_mem g (D.setting_le_conjugationFixedField hg) x (le hx))).2 (by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact (hU _ (le hx)).1 hx)
  have cc : ∀ x ∈ U, D.c * x * D.c⁻¹ ∈ U := fun x hx =>
    (hU (D.cK ⟨x, B.le_K (le hx)⟩) (B.conj_mem _ D.conjugation_mem_conjugationFixedField x (le hx))).2 (by
      rw [hc']; exact O.inv_mem ((hU _ (le hx)).1 hx))
  let B' : D.Layer := ⟨U, le.trans B.le_Kω, fun x hx => one ⟨x, D.N_le_K hx⟩ (B.N_le hx) (D.map_N D.toΓ hx),
    fun g hg x hx => (D.mem_Kc.1 hg).elim (cK g · x hx) fun h => by
      convert cc _ (cK _ h x hx) using 1; group,
    fun w hw h g hg => un w hw ⟨hg.1, B.unram w hw h hg⟩⟩
  refine ⟨B', ⟨⟨⟨fun g hg h hh => ?_, fun g hg => ?_⟩, hB.bottom.clean.anti le⟩,
    fun w hw g hg => un w (T.tame w hw) ⟨hg.1, hB.unram w hw hg⟩⟩, ⟨hB, le, un⟩, fun g hg => (hU g hg).trans (hO _)⟩
  · exact one (⟨g, hg⟩ * ⟨h, hh⟩ * ⟨g, hg⟩⁻¹ * ⟨h, hh⟩⁻¹) (hB.bottom.isAnticyclotomic.abelian g hg h hh)
      (by simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel])
  · exact one (D.cK ⟨g, D.Kω_le_K hg⟩ * (⟨g, D.Kω_le_K hg⟩ : D.GK)) (hB.bottom.isAnticyclotomic.inverts g hg)
      (by rw [map_mul, hc', inv_mul_cancel])

theorem exists_char (hB : T.Bot B) (hv : v ∈ pPlaces p) :
    ∃ B₀, T.Bot B₀ ∧ B₀ ≤ B ∧ v.Split B.U B₀.U ∧ ∃ (ν : D.GK → ℤ_[p]) (t : D.GK), (t : 𝔾 p) ∈ v.D ⊓ B.U ∧
      (∀ k : ℕ, ν (t ^ k) = k) ∧ ∀ n, (fun g => PadicInt.toZModPow n (ν g)) ∈ Z1p (triv _ (p ^ n)) B₀.U ∧
        ∃ B' ≤ B₀, T.Bot B' ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ B₀.U → ((g : 𝔾 p) ∈ B'.U ↔ (p : ℤ_[p]) ^ n ∣ ν g) := by
  obtain ⟨g₀, a, hg₀, ha⟩ := D.local_rank hv (n := 1) (by have := D.seven_le; omega)
  let f : D.GK → ℤ_[p] := fun g => (a 0 (D.toΓ g)).toAdd
  have fm : ∀ g h, f (g * h) = f g + f h := by simp [f]
  have fp : ∀ g (k : ℕ), f (g ^ k) = k * f g := by simp only [f, map_pow, toAdd_pow, nsmul_eq_mul, implies_true]
  obtain ⟨t, ht, hmax⟩ := IsCompact.exists_isMaxOn (s := {g : D.GK | (g : 𝔾 p) ∈ v.D ⊓ B.U}) (f := fun g => ‖f g‖)
    ((v.isClosed_D.inter B.U.isClosed).preimage continuous_subtype_val).isCompact ⟨1, v.D.one_mem, B.U.one_mem⟩
    (continuous_toAdd.comp ((a 0).continuous.comp D.toΓ.continuous)).norm.continuousOn
  have h0 : f t ≠ 0 := by
    have h1 : ‖f (g₀ 0 ^ Nat.card B.Gal)‖ ≤ ‖f t‖ := hmax ⟨v.D.pow_mem (v.I_le_D (hg₀ 0)) _,
      B.toGal_eq_one.1 (by rw [map_pow, pow_card_eq_one'])⟩
    refine norm_pos_iff.1 (lt_of_lt_of_le (norm_pos_iff.2 ?_) h1)
    rw [fp]
    exact mul_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') fun h => (ha 0 0).1 h rfl
  have hdvd : ∀ g : D.GK, (g : 𝔾 p) ∈ v.D ⊓ B.U → f t ∣ f g := fun g hg =>
    ⟨⟨(f g : ℚ_[p]) / f t, by rw [norm_div]; exact div_le_one_of_le₀ (hmax hg) (norm_nonneg _)⟩,
      Subtype.ext (mul_div_cancel₀ _ (PadicInt.coe_ne_zero.2 h0)).symm⟩
  obtain ⟨B₀, hB₀, o, e⟩ := exists_bot_dvd hB (a 0) h0
  have sp : v.Split B.U B₀.U := fun g hg => (e ⟨g, B.le_K hg.2⟩ hg.2).2 (hdvd _ hg)
  have : ∀ g : D.GK, (g : 𝔾 p) ∈ B₀.U → ∃ x, f g = f t * x := fun g hg => (e g (o.le hg)).1 hg
  choose! ν hν using this
  refine ⟨B₀, hB₀, o.le, sp, ν, t, ht, fun k => mul_left_cancel₀ h0 ?_, fun n => ?_⟩
  · rw [← hν (t ^ k) (B₀.U.toSubgroup.pow_mem (sp ht) k), fp, mul_comm]
  obtain ⟨B', hB', o', e'⟩ := exists_bot_dvd hB₀ (a 0) (mul_ne_zero h0 (NeZero.ne ((p : ℤ_[p]) ^ n)))
  have e'' : ∀ g : D.GK, (g : 𝔾 p) ∈ B₀.U → ((g : 𝔾 p) ∈ B'.U ↔ (p : ℤ_[p]) ^ n ∣ ν g) := fun g hg => by
    rw [← mul_dvd_mul_iff_left h0, ← hν g hg]; exact e' g hg
  refine ⟨o'.mem_Z1p_of_cocycle (fun g hg => toZModPow_eq_zero.2 ((e'' g (o'.le hg)).1 hg)) fun x y hx hy => ?_,
    B', o'.le, hB', e''⟩
  have : ν (x * y) = ν x + ν y := mul_left_cancel₀ h0 (by
    rw [mul_add, ← hν x hx, ← hν y hy, ← hν (x * y) (B₀.U.mul_mem hx hy), fm])
  simp [this]

theorem dvd_relIndex (h : L ≤ B) {t : 𝔾 p} (ht : t ∈ v.D ⊓ B.U) (hn : t ∉ L.U) :
    p ∣ L.U.toSubgroup.relIndex (v.D ⊓ B.U) := by
  have hG := Layer.isGalPExt h
  have : (L.U.toSubgroup.subgroupOf (v.D ⊓ B.U)).Normal := ⟨fun u hu g => hG.conj_mem g g.2.2 u hu⟩
  obtain ⟨n, hpow⟩ := hG.pow_mem
  have hP : IsPGroup p (↥(v.D ⊓ B.U) ⧸ L.U.toSubgroup.subgroupOf (v.D ⊓ B.U)) := fun x => by
    induction x using QuotientGroup.induction_on with | H x =>
    exact ⟨n, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hpow x x.2.2⟩
  exact hP.card_eq_or_dvd.resolve_left fun h1 => hn (Subgroup.relIndex_eq_one.1 h1 ht)

theorem exists_step (hB : T.Bot B) (hv : v ∈ pPlaces p) :
    ∃ B₁ ≤ B, T.Bot B₁ ∧ (∀ w ∈ pPlaces p, p ∣ B₁.U.toSubgroup.relIndex (w.D ⊓ B.U)) ∧
      ∃ ν ∈ Z1 (triv D.K.toSubgroup (p ^ 2)) (v.D ⊓ B.U), ∃ t : D.GK, (t : 𝔾 p) ∈ v.D ⊓ B.U ∧ ν t = 1 ∧
        ((t ^ p : D.GK) : 𝔾 p) ∈ B₁.U ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ v.D ⊓ B.U → ν g = 0 → (g : 𝔾 p) ∈ B₁.U := by
  obtain ⟨B', e, hd⟩ := hB.exists_degree ((Place.isPrimeSet_prime D.Kc.toSubgroup v).mono D.setting_le_conjugationFixedField) (by
    rintro _ ⟨g, hg, rfl⟩; exact ⟨D.c * g, mul_mem D.conjugation_mem_conjugationFixedField hg, mul_smul _ _ _⟩)
  obtain ⟨B₀, -, l₀, sp, ν, t, ht, hk, hn⟩ := exists_char e.bot hv
  unfold Place.Split at sp
  rw [e.D_eq (Place.mem_prime_self _ v)] at sp ht
  obtain ⟨-, B₁, l₁, hB₁, h₁⟩ := hn 1
  simp only [pow_one] at h₁
  have t1 : ν t = 1 := by simpa using hk 1
  have l : B₁ ≤ B := l₁.trans (l₀.trans e.le)
  refine ⟨B₁, l, hB₁, fun w hw => ?_, _, Z1_anti sp (hn 2).1.1, t, ht, by simp [t1],
    (h₁ (t ^ p) (B₀.U.toSubgroup.pow_mem (sp ht) p)).2 (by rw [hk]),
    fun g hg h => (h₁ g (sp hg)).2 ((dvd_pow_self _ two_ne_zero).trans (toZModPow_eq_zero.1 h))⟩
  by_cases hz : w ∈ v.prime D.Kc
  · obtain ⟨g, hg, rfl⟩ := hz
    refine dvd_relIndex l (t := g * t * g⁻¹) ⟨Place.conj_mem_D_smul.2 ht.1, B.conj_mem g hg _ ht.2⟩ fun h => ?_
    refine (PadicInt.prime_p (p := p)).not_dvd_one (t1 ▸ (h₁ t (sp ht)).1 ?_)
    simpa [mul_assoc] using B₁.conj_mem g⁻¹ (inv_mem hg) _ h
  · exact (hd w hw hz).trans (Subgroup.relIndex_dvd_of_le_left _ (l₁.trans l₀))

end ArtinSoluble.R.Local
