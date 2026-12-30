import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part06
namespace ComplementsTheory
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace IdelicClassFields
namespace Loc
set_option linter.unusedSectionVars false
variable {M' M M'' : Type} [CommGroup M'] [CommGroup M] [CommGroup M'']
def hq (f g : M →* M) : ℚ := (g.range.relIndex f.ker : ℚ) / f.range.relIndex g.ker
lemma hq_ne {f g : M →* M} : hq f g ≠ 0 ↔ g.range.relIndex f.ker * f.range.relIndex g.ker ≠ 0 := by simp [hq]
lemma herbrandQuotient_mul (H : T.HerbrandMultiplicativity) {i : M' →* M} {p : M →* M''} {f' g' : M' →* M'} {f g : M →* M} {f'' g'' : M'' →* M''}
    (h1 : Function.Injective i) (h2 : Function.Surjective p) (h3 : i.range = p.ker) (h4 : f.comp g = 1)
    (h5 : g.comp f = 1) (h6 : i.comp f' = f.comp i) (h7 : i.comp g' = g.comp i) (h8 : p.comp f = f''.comp p)
    (h9 : p.comp g = g''.comp p) (n' : hq f' g' ≠ 0) (n'' : hq f'' g'' ≠ 0) : hq f g = hq f' g' * hq f'' g'' := by
  obtain ⟨a, -, -, b, -⟩ := H M' M M'' i p f' g' f g f'' g'' h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [hq_ne] at n' n''
  have a := (mul_ne_zero_iff.1 (a n' n'')).2
  have b := b n' n''
  rw [hq, hq, hq, div_mul_div_comm, div_eq_div_iff (by exact_mod_cast a)
    (by exact_mod_cast mul_ne_zero (mul_ne_zero_iff.1 n').2 (mul_ne_zero_iff.1 n'').2)]
  exact_mod_cast b.trans (mul_comm _ _)
lemma herbrandQuotient_of_finite (H : T.HerbrandMultiplicativity) [Finite M] {f g : M →* M} (h4 : f.comp g = 1) (h5 : g.comp f = 1) : hq f g = 1 := by
  obtain ⟨a, b⟩ := (H M M Unit (MonoidHom.id M) 1 f g f g 1 1 Function.injective_id (fun _ => ⟨1, rfl⟩) (by ext; simp)
    h4 h5 rfl rfl rfl rfl).2.2.2.2 inferInstance
  rw [hq, ← a, div_self (by exact_mod_cast b)]
lemma herbrandQuotient_eq_of_finiteIndex (H : T.HerbrandMultiplicativity) {i : M' →* M} {f' g' : M' →* M'} {f g : M →* M} (h1 : Function.Injective i)
    [i.range.FiniteIndex] (h4 : f.comp g = 1) (h5 : g.comp f = 1) (h6 : i.comp f' = f.comp i)
    (h7 : i.comp g' = g.comp i) (n' : hq f' g' ≠ 0) : hq f g = hq f' g' := by
  have a : i.range ≤ i.range.comap f := by rintro _ ⟨x, rfl⟩; exact ⟨f' x, DFunLike.congr_fun h6 x⟩
  have b : i.range ≤ i.range.comap g := by rintro _ ⟨x, rfl⟩; exact ⟨g' x, DFunLike.congr_fun h7 x⟩
  have c : hq (QuotientGroup.map _ _ f a) (QuotientGroup.map _ _ g b) = 1 := herbrandQuotient_of_finite H
    (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => congrArg QuotientGroup.mk (DFunLike.congr_fun h4 x)))
    (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => congrArg QuotientGroup.mk (DFunLike.congr_fun h5 x)))
  rw [herbrandQuotient_mul H h1 (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).symm h4 h5 h6 h7 rfl rfl n'
    (c ▸ one_ne_zero), c, mul_one]
variable {Γ : Type} [Group Γ] [Fintype Γ]
def ff (a : Γ → M →* M) (σ : Γ) : M →* M := a σ / MonoidHom.id M
def gg (a : Γ → M →* M) : M →* M := ∏ τ, a τ
lemma differenceHom_apply (a : Γ → M →* M) (σ x) : ff a σ x = a σ x / x := rfl
lemma groupNormHom_apply (a : Γ → M →* M) (x) : gg a x = ∏ τ, a τ x := by simp [gg]
lemma fg {a : Γ → M →* M} (h : ∀ s t x, a (s * t) x = a s (a t x)) (σ) : (ff a σ).comp (gg a) = 1 :=
  MonoidHom.ext fun x => by
    simp only [MonoidHom.comp_apply, differenceHom_apply, MonoidHom.one_apply, div_eq_one]
    simp only [groupNormHom_apply, map_prod, ← h]
    exact Equiv.prod_comp (Equiv.mulLeft σ) fun t => a t x
lemma gf {a : Γ → M →* M} (h : ∀ s t x, a (s * t) x = a s (a t x)) (σ) : (gg a).comp (ff a σ) = 1 :=
  MonoidHom.ext fun x => by
    simp only [MonoidHom.comp_apply, differenceHom_apply, map_div, groupNormHom_apply, ← h, MonoidHom.one_apply, div_eq_one]
    exact Equiv.prod_comp (Equiv.mulRight σ) fun t => a t x
lemma comp_differenceHom {a' : Γ → M' →* M'} {a : Γ → M →* M} {i : M' →* M} (h : ∀ s x, i (a' s x) = a s (i x)) (σ) :
    i.comp (ff a' σ) = (ff a σ).comp i := MonoidHom.ext fun x => by simp [differenceHom_apply, h]
lemma comp_groupNormHom {a' : Γ → M' →* M'} {a : Γ → M →* M} {i : M' →* M} (h : ∀ s x, i (a' s x) = a s (i x)) :
    i.comp (gg a') = (gg a).comp i := MonoidHom.ext fun x => by simp [groupNormHom_apply, h]
def ind (Γ M : Type) [Group Γ] [CommGroup M] (s : Γ) : (Γ → M) →* (Γ → M) :=
  MonoidHom.mk' (fun c t => c (s⁻¹ * t)) fun _ _ => rfl
lemma herbrandQuotient_induced {σ : Γ} (h : ∀ τ, τ ∈ Subgroup.zpowers σ) : hq (ff (ind Γ M) σ) (gg (ind Γ M)) = 1 := by
  have hm : ∀ s t x, ind Γ M (s * t) x = ind Γ M s (ind Γ M t x) := fun s t x => by
    funext u; simp [ind, mul_assoc]
  have g : ∀ c t, gg (ind Γ M) c t = ∏ s, c s := fun c t => by
    rw [groupNormHom_apply, Finset.prod_apply]
    exact Equiv.prod_comp ((Equiv.inv Γ).trans (Equiv.mulRight t)) c
  have a : (ff (ind Γ M) σ).ker ≤ (gg (ind Γ M)).range := fun c hc => by
    have : ∀ t, c (σ⁻¹ * t) = c t := fun t => div_eq_one.1 (congrFun hc t)
    have k : ∀ s t, c (s * t) = c t := fun s => Subgroup.zpowers_inv (g := σ) ▸ h s |> fun hs =>
      Subgroup.closure_induction (p := fun s _ => ∀ t, c (s * t) = c t) (by rintro _ rfl; exact this) (by simp)
        (fun a b _ _ ha hb t => by rw [mul_assoc, ha, hb]) (fun a _ ha t => by rw [← ha, mul_inv_cancel_left])
        (Subgroup.zpowers_eq_closure σ⁻¹ ▸ hs)
    exact ⟨Pi.mulSingle 1 (c 1), funext fun t => by simpa [g] using (k t 1).symm⟩
  have b : (gg (ind Γ M)).ker ≤ (ff (ind Γ M) σ).range := fun c hc => by
    have k : ∀ s c, ind Γ M s c / c ∈ (ff (ind Γ M) σ).range := fun s =>
      Subgroup.closure_induction (p := fun s _ => ∀ c, ind Γ M s c / c ∈ (ff (ind Γ M) σ).range)
        (by rintro _ rfl c; exact ⟨c, rfl⟩) (fun c => by simp [ind, one_mem])
        (fun a b _ _ ha hb c => by rw [hm, ← div_mul_div_cancel _ (ind Γ M b c)]; exact mul_mem (ha _) (hb _))
        (fun a _ ha c => by
          have := inv_mem (ha (ind Γ M a⁻¹ c))
          rw [← hm, inv_div] at this
          simpa [ind] using this)
        (Subgroup.zpowers_eq_closure σ ▸ h s)
    have e : c = ∏ s, ind Γ M s (Pi.mulSingle 1 (c s)) / Pi.mulSingle 1 (c s) := by
      have h1 : ∏ s, c s = 1 := (g c 1).symm.trans (congrFun hc 1)
      have h2 : ∀ s, ind Γ M s (Pi.mulSingle 1 (c s)) = Pi.mulSingle s (c s) := fun s => funext fun t => by
        simp [ind, Pi.mulSingle_apply, inv_mul_eq_one, eq_comm]
      have h3 : ∏ s, (Pi.mulSingle 1 (c s) : Γ → M) = 1 :=
        (map_prod (MonoidHom.mulSingle (fun _ : Γ => M) 1) c _).symm.trans (by rw [h1, map_one])
      rw [Finset.prod_div_distrib, h3, div_one]
      simp only [h2, Finset.univ_prod_mulSingle]
    exact e ▸ prod_mem fun s _ => k s _
  rw [hq, Subgroup.relIndex_eq_one.2 a, Subgroup.relIndex_eq_one.2 b]; simp
lemma herbrandQuotient_int {n : ℕ} (h : n ≠ 0) : hq (1 : Multiplicative ℤ →* _) (powMonoidHom n) = n ∧
    hq (powMonoidHom n : Multiplicative ℤ →* _) 1 = (n : ℚ)⁻¹ := by
  have a : (powMonoidHom n : Multiplicative ℤ →* _).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff _).2 (pow_left_injective h)
  have b : (powMonoidHom n : Multiplicative ℤ →* _).range.index = n := by
    have : (powMonoidHom n : Multiplicative ℤ →* _).range = (AddSubgroup.zmultiples (n : ℤ)).toSubgroup := by
      ext x
      exact ⟨fun ⟨y, e⟩ => ⟨y.toAdd, by simp [← e, mul_comm]⟩, fun ⟨y, e⟩ => ⟨.ofAdd y, by
        apply Multiplicative.toAdd.injective; simpa [mul_comm] using e⟩⟩
    rw [this, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]
  simp [hq, a, b]
end Loc
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace IdelicClassFields
namespace Loc
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
abbrev OO (v : HeightOneSpectrum (𝓞 K)) : Type := v.adicCompletionIntegers K
def odH (v : HeightOneSpectrum (𝓞 K)) : (AdicCompletionAt v)ˣ →* Multiplicative ℤ :=
  MonoidHom.mk' (fun a => .ofAdd (od a)) fun a b => by rw [localOrd_mul]; rfl
lemma ordHom_surjective : Function.Surjective (odH v) := fun n => by
  obtain ⟨π, h⟩ := ex_pi v
  exact ⟨π ^ n.toAdd, by change Multiplicative.ofAdd (od _) = _; rw [localOrd_zpow, h, mul_one]; rfl⟩
lemma range_units_eq_ker_ordHom : (LocalUnitGroup v).subtype.range = (odH v).ker := by rw [Subgroup.range_subtype]; rfl
lemma dvd_iff {a b : OO v} : a ∣ b ↔ Valued.v (b : AdicCompletionAt v) ≤ Valued.v (a : AdicCompletionAt v) :=
  (HeightOneSpectrum.adicCompletionIntegers.integers K v).dvd_iff_le
lemma card_span (a : OO v) (m : (AdicCompletionAt v)ˣ) (e : (m : AdicCompletionAt v) = a) :
    (Ideal.span {a}).toAddSubgroup.index = Ideal.absNorm v.asIdeal ^ (od m).toNat := by
  obtain ⟨π, h⟩ := ex_pi v
  have hπ := localOrd_eq_iff.1 h
  let p : OO v := ⟨π, L.localOrd_nonneg_iff.1 (by omega)⟩
  have h1 : IsLocalRing.maximalIdeal (OO v) = Ideal.span {p} := Ideal.ext fun x => by
    rw [Ideal.mem_span_singleton, dvd_iff]
    refine (Valuation.mem_maximalIdeal_iff _ _).trans ?_
    change _ ↔ _ ≤ Valued.v (π : AdicCompletionAt v)
    rw [hπ, ← WithZero.lt_mul_exp_iff_le exp_ne_zero, ← exp_add]; rfl
  have h0 : 0 ≤ od m := L.localOrd_nonneg_iff.2 (e ▸ a.2)
  have h2 : Valued.v ((p ^ (od m).toNat : OO v) : AdicCompletionAt v) = Valued.v (a : AdicCompletionAt v) := by
    change Valued.v ((π : AdicCompletionAt v) ^ _) = _
    rw [map_pow, hπ, ← e, valued_eq_exp_neg_ord, ← WithZero.exp_nsmul]; simp [h0]
  have h3 : Ideal.span {a} = IsLocalRing.maximalIdeal (OO v) ^ (od m).toNat := by
    rw [h1, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
    exact associated_of_dvd_dvd (dvd_iff.2 h2.le) (dvd_iff.2 h2.ge)
  rw [h3, ← card_res v]
  exact cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field _)
lemma ex_small (v : HeightOneSpectrum (𝓞 K)) (N : ℤ) : ∃ a : (AdicCompletionAt v)ˣ, Valued.v (a : AdicCompletionAt v) = exp N := by
  obtain ⟨π, h⟩ := ex_pi v
  exact ⟨π ^ (-N), by rw [valued_eq_exp_neg_ord, localOrd_zpow, h]; simp⟩
lemma herbrandQuotient_powMonoidHom_localUnits (H : T.HerbrandMultiplicativity) {n : ℕ} {m : (AdicCompletionAt v)ˣ} (e : (m : AdicCompletionAt v) = n) :
    hq (powMonoidHom n : LocalUnitGroup v →* _) 1 = ((Ideal.absNorm v.asIdeal ^ (od m).toNat : ℕ) : ℚ)⁻¹ := by
  have : CharZero (AdicCompletionAt v) := algebraRat.charZero _
  have n0 : n ≠ 0 := by rintro rfl; simp at e
  obtain ⟨N, E, -, h⟩ := exp_lat v
  obtain ⟨a, ha⟩ := ex_small v N
  obtain ⟨i, i1, i2, -⟩ := h (Multiplicative (OO v)) (fun c => a * (c.toAdd : AdicCompletionAt v)) (fun b c => by simp [mul_add])
    (fun b c e => Subtype.ext (mul_left_cancel₀ a.ne_zero e))
    (fun c => by rw [map_mul, ha]; exact mul_le_of_le_one_right' c.toAdd.2)
    (mem_of_superset ((open_le v N).mem_nhds (by simp)) fun x hx => ⟨.ofAdd ⟨x / a, show Valued.v (x / a) ≤ 1 by
      rw [map_div₀, ha]; exact div_le_one_of_le₀ hx zero_le⟩, mul_div_cancel₀ _ a.ne_zero⟩)
  have k : (powMonoidHom n : Multiplicative (OO v) →* _).ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).2 fun b c e => by
    have : (n : AdicCompletionAt v) * b.toAdd = n * c.toAdd := by
      simpa using congrArg (fun t : Multiplicative (OO v) => (t.toAdd : AdicCompletionAt v)) e
    exact Subtype.ext (mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) this)
  have r : (powMonoidHom n : Multiplicative (OO v) →* _).range = (Ideal.span {(n : OO v)}).toAddSubgroup.toSubgroup := by
    ext x
    change _ ↔ x.toAdd ∈ Ideal.span _
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, e⟩ => ⟨y.toAdd, by simp [← e]⟩, fun ⟨y, e⟩ => ⟨.ofAdd y, by
      apply Multiplicative.toAdd.injective; simpa using e.symm⟩⟩
  have c : hq (powMonoidHom n : Multiplicative (OO v) →* _) 1 =
      ((Ideal.absNorm v.asIdeal ^ (od m).toNat : ℕ) : ℚ)⁻¹ := by
    rw [← card_span (n : OO v) m (by simpa using e), ← AddSubgroup.index_toSubgroup, ← r]
    simp [hq, k]
  have q0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  rw [herbrandQuotient_eq_of_finiteIndex H i1 (by ext; simp) (by ext; simp) (f' := powMonoidHom n) (g' := 1) (by ext; simp) (by ext; simp)
    (by rw [c]; positivity), c]
end Loc
end IdelicClassFields
namespace IdelicClassFields
open Loc
theorem locPow (H : T.HerbrandMultiplicativity) : T.LocPow := fun k _ _ v n m e => by
  have n0 : n ≠ 0 := by rintro rfl; simp at e
  have q0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h := herbrandQuotient_mul H (LocalUnitGroup v).subtype_injective ordHom_surjective range_units_eq_ker_ordHom (f := powMonoidHom n) (g := 1)
    (f' := powMonoidHom n) (g' := 1) (f'' := powMonoidHom n) (g'' := 1) (by ext; simp) (by ext; simp)
    (by ext; simp) (by ext; simp) (by ext; simp) (by ext; simp) (by rw [herbrandQuotient_powMonoidHom_localUnits H e]; positivity)
    (by rw [(herbrandQuotient_int n0).2]; positivity)
  rw [herbrandQuotient_powMonoidHom_localUnits H e, (herbrandQuotient_int n0).2] at h
  have c : Nat.card {z : AdicCompletionAt v // z ^ n = 1} = Nat.card (powMonoidHom n : (AdicCompletionAt v)ˣ →* _).ker :=
    Nat.card_congr (Equiv.ofBijective (fun z : (powMonoidHom n : (AdicCompletionAt v)ˣ →* _).ker =>
      (⟨z.1, congrArg Units.val z.2⟩ : {z : AdicCompletionAt v // z ^ n = 1})) ⟨fun a b e =>
        Subtype.ext (Units.ext (congrArg Subtype.val e)), fun z => ⟨⟨Units.mk0 z (fun e => by
          simpa [e, n0] using z.2), Units.ext (by simpa using z.2)⟩, rfl⟩⟩).symm
  have h0 := hq_ne.1 (h.trans_ne (by positivity))
  simp only [hq, MonoidHom.range_one, MonoidHom.ker_one, Subgroup.relIndex_top_right,
    Subgroup.relIndex_bot_left, ← c] at h h0
  have h1 := (mul_ne_zero_iff.1 h0).2
  field_simp at h
  have : ((powMonoidHom n : (AdicCompletionAt v)ˣ →* _).range.index : ℚ) =
    n * Nat.card {z : AdicCompletionAt v // z ^ n = 1} * (Ideal.absNorm v.asIdeal ^ (od m).toNat : ℕ) := by linarith
  exact_mod_cast this
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace IdelicClassFields
namespace Loc
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} [Algebra (AdicCompletionAt v) (AdicCompletionAt w)]
def aU (τ : AdicCompletionAt w ≃ₐ[AdicCompletionAt v] AdicCompletionAt w) : (AdicCompletionAt w)ˣ →* (AdicCompletionAt w)ˣ := Units.map (τ : AdicCompletionAt w →* AdicCompletionAt w)
def aO (iso : ∀ (τ : AdicCompletionAt w ≃ₐ[AdicCompletionAt v] AdicCompletionAt w) b, Valued.v (τ b) = Valued.v b) (τ : AdicCompletionAt w ≃ₐ[AdicCompletionAt v] AdicCompletionAt w) : LocalUnitGroup w →* LocalUnitGroup w :=
  ((aU τ).comp (LocalUnitGroup w).subtype).codRestrict _ fun a => mem_localUnitGroup_iff_valued.2 ((iso τ _).trans (mem_localUnitGroup_iff_valued.1 a.2))
variable [ContinuousSMul (AdicCompletionAt v) (AdicCompletionAt w)] [FiniteDimensional (AdicCompletionAt v) (AdicCompletionAt w)] [IsGalois (AdicCompletionAt v) (AdicCompletionAt w)]
lemma herbrandQuotient_localUnits_eq_one (H : T.HerbrandMultiplicativity) (iso) {σ : AdicCompletionAt w ≃ₐ[AdicCompletionAt v] AdicCompletionAt w} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) :
    hq (ff (aO iso) σ) (gg (aO iso)) = 1 := by
  let _ : NontriviallyNormedField (AdicCompletionAt v) := Valued.toNontriviallyNormedField _ _
  obtain ⟨N, E, hE, h⟩ := exp_lat w
  let β := IsGalois.normalBasis (AdicCompletionAt v) (AdicCompletionAt w)
  let T := β.equivFunL.symm
  obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1 (T.continuous.continuousAt.preimage_mem_nhds (x := 0)
    ((open_le w N).mem_nhds (by simp)))
  obtain ⟨M, hM⟩ := small v (Metric.ball_mem_nhds 0 e0)
  obtain ⟨a, ha⟩ := ex_small v M
  let j : ((AdicCompletionAt w ≃ₐ[AdicCompletionAt v] AdicCompletionAt w) → Multiplicative (OO v)) → AdicCompletionAt w := fun c => T fun τ => a * ((c τ).toAdd : AdicCompletionAt v)
  have jv : ∀ c, Valued.v (j c) ≤ exp N := fun c => he (mem_ball_zero_iff.2 ((pi_norm_lt_iff e0).2 fun τ =>
    mem_ball_zero_iff.1 (hM _ (by rw [map_mul, ha]; exact mul_le_of_le_one_right' (c τ).toAdd.2))))
  obtain ⟨i, i1, i2, i3⟩ := h _ j (fun b c => by simp only [j, ← map_add]; congr 1; ext; simp [mul_add])
    (fun b c e => funext fun τ => Subtype.ext (mul_left_cancel₀ a.ne_zero (congrFun (T.injective e) τ))) jv
    (mem_of_superset (map_zero T ▸ T.toHomeomorph.isOpenMap.image_mem_nhds
      (set_pi_mem_nhds Set.finite_univ fun τ _ => (open_le v M).mem_nhds (by simp))) (by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨fun τ => .ofAdd ⟨x τ / a, show Valued.v (x τ / a) ≤ 1 by
          rw [map_div₀, ha]; exact div_le_one_of_le₀ (hx τ trivial) zero_le⟩, congrArg T (funext fun τ => ?_)⟩
        exact mul_div_cancel₀ _ a.ne_zero))
  have cm : ∀ s c, i (ind _ _ s c) = aO iso s (i c) := fun s c => Subtype.ext (Units.ext (by
    change _ = s ((i c : (AdicCompletionAt w)ˣ) : AdicCompletionAt w)
    rw [i3, i3]
    refine Eq.symm ((hE s.toRingEquiv.toRingHom s.toLinearMap.continuous_of_finiteDimensional _ (jv c)).trans
      (congrArg E ?_))
    change s (β.equivFun.symm _) = β.equivFun.symm _
    rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum, eq_comm,
      ← Equiv.sum_comp (Equiv.mulLeft s)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul s, s.commutes, IsGalois.normalBasis_apply τ, IsGalois.normalBasis_apply (Equiv.mulLeft s τ)]
    simp [ind]))
  rw [herbrandQuotient_eq_of_finiteIndex H i1 (fg (fun _ _ _ => rfl) σ) (gf (fun _ _ _ => rfl) σ) (comp_differenceHom cm σ) (comp_groupNormHom cm)
    (by rw [herbrandQuotient_induced hσ]; simp), herbrandQuotient_induced hσ]
lemma cyc_idx (H : T.HerbrandMultiplicativity) (iso : ∀ (τ : AdicCompletionAt w ≃ₐ[AdicCompletionAt v] AdicCompletionAt w) b, Valued.v (τ b) = Valued.v b)
    {σ : AdicCompletionAt w ≃ₐ[AdicCompletionAt v] AdicCompletionAt w} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) :
    (Units.map (Algebra.norm (AdicCompletionAt v) : AdicCompletionAt w →* AdicCompletionAt v)).range.index = Module.finrank (AdicCompletionAt v) (AdicCompletionAt w) := by
  have n0 := (Module.finrank_pos (R := AdicCompletionAt v) (M := AdicCompletionAt w)).ne'
  have o : ∀ (τ : AdicCompletionAt w ≃ₐ[AdicCompletionAt v] AdicCompletionAt w) a, odH w (aU τ a) = odH w a := fun τ a =>
    congrArg (fun t => Multiplicative.ofAdd (-log t)) (iso τ a)
  have h := herbrandQuotient_mul H (LocalUnitGroup w).subtype_injective ordHom_surjective range_units_eq_ker_ordHom (f := ff aU σ) (g := gg (aU (v := v)))
    (f' := ff (aO iso) σ) (g' := gg (aO iso)) (f'' := 1) (g'' := powMonoidHom (Module.finrank (AdicCompletionAt v) (AdicCompletionAt w)))
    (fg (fun _ _ _ => rfl) σ) (gf (fun _ _ _ => rfl) σ) (comp_differenceHom (by intros; rfl) σ) (comp_groupNormHom (by intros; rfl))
    (MonoidHom.ext fun a => by simp [differenceHom_apply, o])
    (MonoidHom.ext fun a => by simp [groupNormHom_apply, o, ← IsGalois.card_aut_eq_finrank])
    (by rw [herbrandQuotient_localUnits_eq_one H iso hσ]; simp) (by rw [(herbrandQuotient_int n0).1]; positivity)
  rw [herbrandQuotient_localUnits_eq_one H iso hσ, (herbrandQuotient_int n0).1, one_mul] at h
  let u : (AdicCompletionAt v)ˣ →* (AdicCompletionAt w)ˣ := Units.map (algebraMap (AdicCompletionAt v) (AdicCompletionAt w)).toMonoidHom
  have ui : Function.Injective u := Units.map_injective (algebraMap (AdicCompletionAt v) (AdicCompletionAt w)).injective
  have g : ∀ a, gg (aU (v := v)) a = u (Units.map (Algebra.norm (AdicCompletionAt v) : AdicCompletionAt w →* AdicCompletionAt v) a) := fun a =>
    Units.ext (by simp [groupNormHom_apply, u, aU, Algebra.norm_eq_prod_automorphisms])
  have : IsCyclic (AdicCompletionAt w ≃ₐ[AdicCompletionAt v] AdicCompletionAt w) := ⟨σ, hσ⟩
  have b : (gg (aU (v := v))).ker ≤ (ff aU σ).range := fun a ha => by
    have h1 := ui ((g a).symm.trans (ha.trans (map_one u).symm))
    obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ (congrArg Units.val h1)
    exact ⟨y⁻¹, Units.ext (by simp [differenceHom_apply, aU, ← hy, div_eq_mul_inv, mul_comm])⟩
  have a1 : (ff aU σ).ker = (⊤ : Subgroup _).map u := Subgroup.ext fun a => ⟨fun ha => by
      have h1 : σ a = a := congrArg Units.val (div_eq_one.1 ha)
      obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := AdicCompletionAt v) (a : AdicCompletionAt w)).2 fun τ =>
        (Subgroup.zpowers_le.2 h1 : _ ≤ MulAction.stabilizer _ (a : AdicCompletionAt w)) (hσ τ)
      exact ⟨Units.mk0 x (by rintro rfl; exact a.ne_zero (by simpa using hx.symm)), trivial, Units.ext hx⟩,
    fun ⟨x, _, e⟩ => div_eq_one.2 (e ▸ Units.ext (σ.commutes x))⟩
  have a2 : (gg (aU (v := v))).range = (Units.map (Algebra.norm (AdicCompletionAt v) : AdicCompletionAt w →* AdicCompletionAt v)).range.map u := by
    rw [MonoidHom.map_range]; exact congrArg _ (MonoidHom.ext g)
  rw [hq, Subgroup.relIndex_eq_one.2 b, a1, a2, Subgroup.relIndex_map_map_of_injective _ _ ui,
    Subgroup.relIndex_top_right] at h
  simpa using h
end Loc
end IdelicClassFields
namespace IdelicClassFields
open Loc
theorem locCyc (H : T.HerbrandMultiplicativity) : T.LocCyc := fun x y h hc => by
  obtain ⟨s, hs, hc⟩ := hc
  obtain ⟨f, hf⟩ := (ext x y h.1).exists
  obtain ⟨g, r, rs, rk, rv, -⟩ := locGal x y h.1 (fun _ a _ b => L.ab_conj h a b) f hf
  have e := (isExt_iff h.1.1).1 hf
  let _ := f.toAlgebra
  have := e.smul
  have := e.fin
  rw [localNormSubgroup_eq_range h.1 (n := Units.map (Algebra.norm x.K)) fun b => (localNorm_eq_of_isCompletionExtension h.1.1 e b).symm, ← locDeg h.1 hf]
  refine cyc_idx (v := x.v) (w := y.v) H (fun τ => by obtain ⟨g, rfl⟩ := rs τ; exact rv g) (σ := r ⟨s, hs⟩) fun τ => ?_
  obtain ⟨g, rfl⟩ := rs τ
  obtain ⟨n, hn⟩ := hc g g.2
  have := (rk (((⟨s, hs⟩ : x.D) ^ n)⁻¹ * g)).2 (by simpa using hn)
  rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at this
  exact ⟨n, this⟩
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace IdelicClassFields
namespace Loc
variable {x y z : Pt}
lemma unr_ab (h : x.FieldWithPlaceLe y) (hI : InertiaSubgroupOver x.k x.P ≤ y.D) : x.IsAbelianLocalExtension y := ⟨h, fun a ha b hb => by
  obtain ⟨M, hM, le, nm⟩ := exists_normal y.k
  have : (Gal M).Normal := ⟨fun x hx g => nm g x hx⟩
  obtain ⟨u, hu, h1⟩ := localWeilGroup_dense_in_decomposition M ha
  obtain ⟨v, hv, h2⟩ := localWeilGroup_dense_in_decomposition M hb
  have h3 : u * v * u⁻¹ * v⁻¹ ∈ InertiaSubgroupOver x.k x.P := isDeg_zero.1 (by
    simpa using (((isDeg_deg hu).mul (isDeg_deg hv)).mul (isDeg_deg hu).inv).mul (isDeg_deg hv).inv)
  rw [ab_D h]
  exact Subgroup.mem_inf.2 ⟨(ab_self x).2 a ha b hb, (mul_mem_cancel_left (inv_mem (loc_Gal (hI h3)))).1 (Gal_anti le (comm_mod h1 h2))⟩⟩
lemma unr_cyc (h : x.FieldWithPlaceLe y) (hI : InertiaSubgroupOver x.k x.P ≤ y.D) : IsCyclicQuotient x.D y.D := by
  obtain ⟨φ, hφ⟩ := ex_frob x.k x.P
  refine ⟨φ, frob_loc hφ, fun g hg => ?_⟩
  obtain ⟨u, hu, h1⟩ := localWeilGroup_dense_in_decomposition y.k hg
  have h2 : u⁻¹ * g ∈ y.D := by rw [ab_D h]; exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (localWeilGroup_le_decomposition hu)) hg, h1⟩
  exact ⟨_, by simpa [mul_assoc] using mul_mem (hI (frob_dec hφ hu)) h2⟩
lemma ab_ind (H : T.HerbrandMultiplicativity) (x : Pt) (n : ℕ) : ∀ y, x.IsAbelianLocalExtension y → y.D.relIndex x.D = n →
    (NmS x y).index ≤ n ∧ (NmS x y).index ≠ 0 := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro y h e
  by_cases hx : x.D ≤ y.D
  · have : NmS x y = ⊤ := SetLike.coe_injective
      ((coe_localNormSubgroup h.1).trans (localNormGroup_eq_univ h.1 (le_antisymm (L.D_le h.1) hx)))
    simp [this, ← e, Subgroup.relIndex_eq_one.2 hx]
  obtain ⟨s, hs, hn⟩ := SetLike.not_le_iff_exists.1 hx
  let V : Subgroup G :=
    { carrier := {g | ∃ n : ℤ, (s ^ n)⁻¹ * g ∈ y.D}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun {a b} ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by
        have := mul_mem (L.ab_conj h (inv_mem (zpow_mem hs n)) hm) hn
        rw [zpow_add]; convert this using 1; group⟩
      inv_mem' := fun {a} ⟨m, hm⟩ => ⟨-m, by
        have := L.ab_conj h (zpow_mem hs m) (inv_mem hm)
        convert this using 1; group⟩ }
  have l1 : y.D ≤ V := fun g hg => ⟨0, by simpa using hg⟩
  obtain ⟨z, hz, ez⟩ := exists_pt x (V := V) (N := y.k) (fun g ⟨n, hn⟩ =>
    (mul_mem_cancel_left (inv_mem (zpow_mem hs n))).1 (L.D_le h.1 hn)) ((ab_D h.1).ge.trans l1)
  obtain ⟨t, t1, t2, t3⟩ := ex_sup (h.1.2.symm.trans hz.2)
  rw [ez, inf_eq_left.2 l1] at t3
  have sV : s ∈ V := ⟨1, by simp⟩
  have m := Subgroup.relIndex_mul_relIndex y.D z.D x.D (ez ▸ l1) (L.D_le hz)
  have m1 : y.D.relIndex z.D ≠ 1 := fun e => hn (Subgroup.relIndex_eq_one.1 e (ez ▸ sV))
  have m0 := rel_ne h.1
  have m2 := mul_ne_zero_iff.1 (m.trans_ne m0)
  obtain ⟨i1, i2⟩ := ih (z.D.relIndex x.D) (by
    rw [← e, ← m]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero m2.2) (by omega)) z
    ⟨hz, fun a ha b hb => ez ▸ l1 (h.2 a ha b hb)⟩ rfl
  have c := locCyc H z t ⟨t2, fun a ha b hb => t3 ▸ h.2 a (L.D_le hz ha) b (L.D_le hz hb)⟩
    ⟨s, ez ▸ sV, fun g hg => by rw [ez] at hg; rw [t3]; exact hg⟩
  obtain ⟨n1, h1⟩ := exists_localNorm_monoidHom hz
  obtain ⟨n2, h2⟩ := exists_localNorm_monoidHom t2
  have e1 : NmS x y = (NmS z t).map n1 := by
    rw [localNormSubgroup_eq_range t2 h2, MonoidHom.map_range, ← localNormSubgroup_eq_range (le_tr hz t2) (n := n1.comp n2) fun b => by
      rw [MonoidHom.comp_apply, h1, h2, L.localNorm_trans hz t2]]
    apply SetLike.coe_injective
    rw [coe_localNormSubgroup h.1, coe_localNormSubgroup (le_tr hz t2)]
    exact (localNormGroup_mono (le_tr hz t2) h.1 t3.ge).antisymm (localNormGroup_mono h.1 (le_tr hz t2) t3.le)
  have d := Subgroup.index_dvd_of_le (le_sup_left : NmS z t ≤ NmS z t ⊔ n1.ker)
  rw [c, t3] at d
  rw [e1, Subgroup.index_map, ← localNormSubgroup_eq_range hz h1, ← e, ← m]
  exact ⟨Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero m2.1) d) i1,
    mul_ne_zero (ne_zero_of_dvd_ne_zero m2.1 d) i2⟩
end Loc
end IdelicClassFields
namespace IdelicClassFields
open Loc
theorem locAb (H : T.HerbrandMultiplicativity) : T.LocAb := fun x y h => ab_ind H x _ y h rfl
theorem locUnr (H : T.HerbrandMultiplicativity) : T.LocUnr := fun x y h hI u hu => by
  have c := locCyc H x y (unr_ab h hI) (unr_cyc h hI)
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow h.1 x.P
  rw [L.decomposition_relIndex_eq_ramification_mul_inertiaDeg h f0 hf, Subgroup.relIndex_eq_one.2 (show InertiaSubgroupOver x.k x.P ≤ InertiaSubgroupOver y.k x.P from fun g hg => ⟨hg.1, (hI hg).2⟩), one_mul] at c
  let V := (AddSubgroup.zmultiples (f : ℤ)).toSubgroup.comap (odH x.v)
  have i : V.index = f := by
    rw [Subgroup.index_comap_of_surjective _ ordHom_surjective, AddSubgroup.index_toSubgroup, Int.index_zmultiples,
      Int.natAbs_natCast]
  have l : NmS x y ≤ V := (Subgroup.closure_le _).2 fun a ⟨b, e⟩ =>
    ⟨od b, by change _ = od a; rw [L.ord_localNorm_eq_inertiaDeg_mul h f0 hf e]; simp [mul_comm]⟩
  have m := Subgroup.relIndex_mul_index l
  rw [c, i, mul_eq_right₀ f0.ne', Subgroup.relIndex_eq_one] at m
  rw [← coe_localNormSubgroup h]
  exact m ⟨0, by change _ = od u; rw [mem_localUnitGroup_iff_ord.1 hu]; simp⟩
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IdelicClassFields.K IsDedekindDomain NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace IdelicClassFields
namespace S
variable {k L L' : Fld} [NumberField k] {A B : Type} [CommGroup A] [CommGroup B]
lemma weakArtinPair_eq_of_ker_le (H : Hyp) {χ : Gal k →* A} {ω} {χ' : Gal k →* B} {ω'} (h : IsWeakArtinPair k χ ω) (h' : IsWeakArtinPair k χ' ω') (o : HasOpenKernelGalois χ)
    (o' : HasOpenKernelGalois χ') (l : ∀ g, χ g = 1 → χ' g = 1) {a g} (e : ω a = χ g) : ω' a = χ' g := by
  obtain ⟨μ, hμ, r⟩ := (o.prod o').art H
  obtain ⟨t, ht⟩ := r.le ⟨a, rfl⟩
  have e1 : χ t = ω a := by rw [h.uniq H (hμ.comp (MonoidHom.fst _ _))]; exact congrArg Prod.fst ht
  have e2 : χ' t = ω' a := by rw [h'.uniq H (hμ.comp (MonoidHom.snd _ _))]; exact congrArg Prod.snd ht
  have := l (t⁻¹ * g) (by rw [map_mul, map_inv, e1, e, inv_mul_cancel])
  rwa [map_mul, map_inv, inv_mul_eq_one, e2] at this
def IsReciprocityImage (L : Fld) (a : IdeleGroup₂ k) (g : Gal k) : Prop := ∀ (A : Type) [CommGroup A] (χ : Gal k →* A) (ω),
  (∀ t : Gal k, (t : G) ∈ Gal L → χ t = 1) → IsWeakArtinPair k χ ω → ω a = χ g
def ReciprocityRelation (a : IdeleGroup₂ k) (g : Gal k) : Prop := ∀ L, AbG k L → IsReciprocityImage L a g
lemma finiteReciprocity_iff_of_artinPair (H : Hyp) (hL : AbG k L) {χ : Gal k →* A} {ω} (c : Cut χ L) (h : IsArt k χ ω) {a g} :
    IsReciprocityImage L a g ↔ ω a = χ g := ⟨fun r => r A χ ω (fun t => (c t).2) (isArt_w h (c.op hL)), fun e _ _ _ _ l h' =>
  weakArtinPair_eq_of_ker_le H (isArt_w h (c.op hL)) h' (c.op hL) ⟨L, hL.2.1, l⟩ (fun t e => l t ((c t).1 e)) e⟩
lemma IsReciprocityImage.mono (l : L ≤ L') {a : IdeleGroup₂ k} {g} (h : IsReciprocityImage L' a g) : IsReciprocityImage L a g :=
  fun A _ χ ω e => h A χ ω fun t ht => e t (Gal_anti l ht)
lemma IsReciprocityImage.mul {a b : IdeleGroup₂ k} {g t} (h : IsReciprocityImage L a g) (h' : IsReciprocityImage L b t) : IsReciprocityImage L (a * b) (g * t) :=
  fun A _ χ ω e w => by rw [map_mul, map_mul, h A χ ω e w, h' A χ ω e w]
lemma IsReciprocityImage.inv {a : IdeleGroup₂ k} {g} (h : IsReciprocityImage L a g) : IsReciprocityImage L a⁻¹ g⁻¹ :=
  fun A _ χ ω e w => by rw [map_inv, map_inv, h A χ ω e w]
lemma IsReciprocityImage.congr {a : IdeleGroup₂ k} {g t} (h : IsReciprocityImage L a g) (m : ((g⁻¹ * t : Gal k) : G) ∈ Gal L) : IsReciprocityImage L a t :=
  fun A _ χ ω e w => by rw [h A χ ω e w, ← inv_mul_eq_one, ← map_inv, ← map_mul, e _ m]
lemma IsReciprocityImage.ker (H : Hyp) (hL : AbG k L) {a : IdeleGroup₂ k} {g} (h : IsReciprocityImage L a g) : (g : G) ∈ Gal L ↔ a ∈ IdelicNormGroup k L := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinPair_of_abelian H hL
  rw [← c, ← (finiteReciprocity_iff_of_artinPair H hL c w).1 h, ← n]; rfl
lemma IsReciprocityImage.uniq (H : Hyp) (hL : AbG k L) {a : IdeleGroup₂ k} {g t} (h : IsReciprocityImage L a g) (h' : IsReciprocityImage L a t) :
    ((g⁻¹ * t : Gal k) : G) ∈ Gal L := ((h.inv.mul h').ker H hL).2 (by simp [one_mem])
lemma finiteReciprocity_one_of_mem_idelicNormGroup (H : Hyp) (hL : AbG k L) {a : IdeleGroup₂ k} (h : a ∈ IdelicNormGroup k L) : IsReciprocityImage L a 1 := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinPair_of_abelian H hL
  rw [finiteReciprocity_iff_of_artinPair H hL c w, map_one, ← MonoidHom.mem_ker, n]; exact h
lemma abelian_extension_self : AbG k k := ⟨le_rfl, inferInstance, fun _ a _ b =>
  mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)⟩
lemma abelian_extension_sup (h : AbG k L) (h' : AbG k L') : AbG k (L ⊔ L') := by
  have := h.2.1; have := h'.2.1
  exact ⟨h.1.trans le_sup_left, inferInstance, fun a x b y => mem_Gal_sup.2 ⟨h.2.2 a x b y, h'.2.2 a x b y⟩⟩
lemma exists_reciprocityRelation_of_isClosed {C : Set (Gal k)} (hC : IsClosed C) {a : IdeleGroup₂ k} (h : ∀ L, AbG k L → ∃ g ∈ C, IsReciprocityImage L a g) :
    ∃ g ∈ C, ReciprocityRelation a g := by
  have : CompactSpace (Gal k) := isCompact_iff_compactSpace.1 (isClosed_Gal k).isCompact
  have : Nonempty {L // AbG k L} := ⟨⟨k, abelian_extension_self⟩⟩
  have cl : ∀ L : {L // AbG k L}, IsClosed (C ∩ {g | IsReciprocityImage L.1 a g}) := fun L => hC.inter (by
    have := L.2.2.1
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun g hg => mem_of_superset
      (((isOpen_Gal L.1).preimage (f := fun t : Gal k => ((t⁻¹ * g : Gal k) : G)) (by fun_prop)).mem_nhds
        (by simp [one_mem])) fun t ht r => hg (IsReciprocityImage.congr r ht)))
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun L : {L // AbG k L} => C ∩ {g | IsReciprocityImage L.1 a g}) (fun L L' => ⟨⟨_, abelian_extension_sup L.2 L'.2⟩,
      fun g h => ⟨h.1, h.2.mono le_sup_left⟩, fun g h => ⟨h.1, h.2.mono le_sup_right⟩⟩) (fun L => h L.1 L.2)
    (fun L => (cl L).isCompact) cl
  rw [Set.mem_iInter] at hg
  exact ⟨g, (hg ⟨k, abelian_extension_self⟩).1, fun L hL => (hg ⟨L, hL⟩).2⟩
lemma exists_reciprocityRelation (H : Hyp) (a : IdeleGroup₂ k) : ∃ g, ReciprocityRelation a g := (exists_reciprocityRelation_of_isClosed isClosed_univ fun L hL => by
  obtain ⟨A, _, _, χ, ω, s, -, c, w, -⟩ := exists_artinPair_of_abelian H hL
  obtain ⟨g, e⟩ := s (ω a)
  exact ⟨g, trivial, (finiteReciprocity_iff_of_artinPair H hL c w).2 e.symm⟩).imp fun _ h => h.2
lemma inv_mul_mem_gal_of_toAb_eq (hL : AbG k L) {g t : Gal k} (e : toAb g = toAb t) : ((g⁻¹ * t : Gal k) : G) ∈ Gal L :=
  have := hL.2.1; mem_of_toAb (N := L) inf_le_right hL.2.2 e
lemma eq_of_ab {g t : Gal k} (h : ∀ L, AbG k L → ((g⁻¹ * t : Gal k) : G) ∈ Gal L) : toAb g = toAb t := by
  rw [← inv_mul_eq_one, ← toAb_inv, ← toAb_mul]
  by_contra n
  obtain ⟨V, N, _, h1, h2, h3, h4⟩ := sep n
  obtain ⟨L, a, b, c, d⟩ := exists_fld' (k := k) le_rfl h1 h2
  exact h4 (d _ h1 inf_le_left ⟨(g⁻¹ * t).2, h L ⟨b, a, fun x hx y hy => c (h3 x hx y hy)⟩⟩)
lemma ReciprocityRelation.iff (H : Hyp) {a : IdeleGroup₂ k} {g t} (h : ReciprocityRelation a g) : toAb g = toAb t ↔ ReciprocityRelation a t :=
  ⟨fun e L hL => (h L hL).congr (inv_mul_mem_gal_of_toAb_eq hL e), fun h' => eq_of_ab fun L hL => (h L hL).uniq H hL (h' L hL)⟩
lemma ReciprocityRelation.mul {a b : IdeleGroup₂ k} {g t} (h : ReciprocityRelation a g) (h' : ReciprocityRelation b t) : ReciprocityRelation (a * b) (g * t) :=
  fun L hL => (h L hL).mul (h' L hL)
def pG (H : Hyp) (k : Fld) [NumberField k] : IdeleGroup₂ k →* Ab (Gal k) :=
  MonoidHom.mk' (fun a => toAb (exists_reciprocityRelation H a).choose) fun a b => ((exists_reciprocityRelation H _).choose_spec.iff H).2
    ((exists_reciprocityRelation H a).choose_spec.mul (exists_reciprocityRelation H b).choose_spec)
lemma globalReciprocity_eq_toAb_iff (H : Hyp) {a : IdeleGroup₂ k} {g} : pG H k a = toAb g ↔ ReciprocityRelation a g := (exists_reciprocityRelation H a).choose_spec.iff H
lemma globalReciprocity_eq_one_of_universal_norm (H : Hyp) {a : IdeleGroup₂ k} (h : ∀ L, AbG k L → a ∈ IdelicNormGroup k L) : pG H k a = 1 :=
  (globalReciprocity_eq_toAb_iff H (g := 1)).2 fun L hL => finiteReciprocity_one_of_mem_idelicNormGroup H hL (h L hL)
lemma globalReciprocity_identityComponent (H : Hyp) {a : IdeleGroup₂ k} (h : a ∈ C0 k) : pG H k a = 1 :=
  globalReciprocity_eq_one_of_universal_norm H fun L hL => B.C0_le (H.ng k L hL.2.1 (galOver_of_abelian hL)).1 h
lemma continuous_globalReciprocity (H : Hyp) : Continuous (pG H k) := continuous_of_continuousAt_one _ fun s hs => by
  rw [map_one] at hs
  obtain ⟨t, ht, l⟩ := (mem_nhds_subtype _ _ _).1 (((cont_toAb (Gal k)).tendsto' 1 1 rfl) hs)
  obtain ⟨N, hN, l'⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb t).1 ht
  let q := QuotientGroup.mk' (((Gal N).subgroupOf (Gal k)).map (QuotientGroup.mk' (commutator (Gal k)).topologicalClosure))
  obtain ⟨L, hL, c⟩ := HasOpenKernelGalois.cut (χ := q.comp (QuotientGroup.mk' _)) ⟨N, hN, fun g hg =>
    (QuotientGroup.eq_one_iff _).2 ⟨g, hg, rfl⟩⟩
  refine mem_map.2 <| mem_of_superset ((H.ng k L hL.2.1 (galOver_of_abelian hL)).1.mem_nhds (one_mem _)) fun a ha => ?_
  obtain ⟨g, e⟩ := toAb_surj (pG H k a)
  obtain ⟨u, hu, e'⟩ := (QuotientGroup.eq_one_iff _).1 ((c g).2 ((((globalReciprocity_eq_toAb_iff H).1 e L hL).ker H hL).2 ha))
  change pG H k a ∈ s
  rw [e.trans e'.symm]; exact l (a := u) (l' hu)
end S
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IdelicClassFields.K IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace IdelicClassFields
namespace S
structure Hy : Prop extends Hyp where
  lg : T.LocGlob
  rg : T.RealGlob
  ge : GlobEx
  ch : Chevalley
variable {x y z : Pt} {L : Fld}
def iD (x : Pt) : x.D →* Gal x.k := Subgroup.inclusion loc_le
def up (x : Pt) (hL : AbG x.k L) : Pt := ptP L hL.2.1 x.P x.max
lemma up_le (hL : AbG x.k L) : x.FieldWithPlaceLe (up x hL) := ⟨hL.1, rfl⟩
lemma up_D (hL : AbG x.k L) : (up x hL).D = x.D ⊓ Gal L := ab_D (up_le hL)
lemma up_ab (hL : AbG x.k L) : x.IsAbelianLocalExtension (up x hL) := ⟨up_le hL, fun a ha b hb =>
  ⟨(ab_self x).2 a ha b hb |>.1, hL.2.2 a ha.2 b hb.2⟩⟩
lemma loc_a (H : Hy) (l : x.FieldWithPlaceLe y) (hL : AbG x.k y.k) (b) : atI x.v b ∈ IdelicNormGroup x.k y.k ↔ b ∈ x.LocalNormSet y := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinPair_of_abelian H.1 hL
  rw [← n]; exact (H.lg x y l hL A χ ω c w).1 b
lemma loc_b (H : Hy) (hL : AbG x.k L) (b) : ∃ g : x.D, IsReciprocityImage L (atI x.v b) (iD x g) := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinPair_of_abelian H.1 hL
  obtain ⟨g, h, e⟩ := ((H.lg x _ (up_le hL) hL A χ ω c w).2 _).1 ⟨b, rfl⟩
  exact ⟨⟨g, h⟩, (finiteReciprocity_iff_of_artinPair H.1 hL c w).2 e.symm⟩
lemma loc_c (H : Hy) (hL : AbG x.k L) (g : x.D) : ∃ b, IsReciprocityImage L (atI x.v b) (iD x g) := by
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinPair_of_abelian H.1 hL
  obtain ⟨b, e⟩ := ((H.lg x _ (up_le hL) hL A χ ω c w).2 _).2 ⟨iD x g, g.2, rfl⟩
  exact ⟨b, (finiteReciprocity_iff_of_artinPair H.1 hL c w).2 e⟩
lemma loc_d (H : Hy) (b) : ∃ g : x.D, ReciprocityRelation (atI x.v b) (iD x g) := by
  have c : IsClosed (Dec x.P : Set G) := by
    rw [show (Dec x.P : Set G) = ⋂ a : AlgebraicIntegers₂, {g | ¬ (g • a ∈ x.P ↔ a ∈ x.P)}ᶜ from Set.ext fun g => by
      simpa using ⟨fun h a => smul_mem_iff_of_Dec h a, mem_Dec_of⟩]
    exact isClosed_iInter fun a => (isOpen_smul a fun y => ¬ (y ∈ x.P ↔ a ∈ x.P)).isClosed_compl
  obtain ⟨g, h, r⟩ := exists_reciprocityRelation_of_isClosed (C := {g : Gal x.k | (g : G) ∈ Dec x.P}) (c.preimage continuous_subtype_val)
    (a := atI x.v b) fun L hL => let ⟨g, h⟩ := loc_b H hL b; ⟨iD x g, g.2.1, h⟩
  exact ⟨⟨g, h, g.2⟩, r⟩
lemma ex_glob (H : Hy) (U : Subgroup x.Kˣ) (o : IsOpen (U : Set x.Kˣ)) (f : U.index ≠ 0) :
    ∃ L, ∃ hL : AbG x.k L, x.LocalNormSet (up x hL) ⊆ U := by
  obtain ⟨T, d, hT⟩ := H.ch x.k {x.v} {x.v} _ (Nat.pos_of_ne_zero f)
  let V : Subgroup (IdeleGroup₂ x.k) := U.comap (evI x.v) ⊓ UnitIdelesOutside {x.v} ⊓ ⨅ t ∈ T, (HigherUnitGroup t (-1)).comap (evI t)
  have oV : IsOpen (V : Set (IdeleGroup₂ x.k)) := by
    simp only [V, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ((o.preimage (continuous_ideleComponent₂ _)).inter (isOpen_unitIdelesOutside _)).inter
      (isOpen_biInter_finset fun t _ => (isOpen_higherUnitGroup t _).preimage (continuous_ideleComponent₂ t))
  have o' := Subgroup.isOpen_mono (le_sup_right : V ≤ (principalIdele₃ x.k).range ⊔ V) oV
  obtain ⟨L, hL, e⟩ := H.ge x.k _ o' (B.fin_idx o' le_sup_left) le_sup_left
  refine ⟨L, hL, fun b hb => ?_⟩
  obtain ⟨_, ⟨u, rfl⟩, c, ⟨⟨c1, c2⟩, c3⟩, ec⟩ := Subgroup.mem_sup.1 ((e _).2
    (((H.ng x.k L hL.2.1 (galOver_of_abelian hL)).2 _).1 ((loc_a H (up_le hL) hL b).2 hb)))
  have k : ∀ w, w ≠ x.v → (evI w c⁻¹ : AdicCompletionAt w) = algebraMap x.k _ u := fun w hw => by
    have := congrArg (evI w) ec
    rw [map_mul, B.ideleComponent_localIdele_of_ne hw, mul_eq_one_iff_eq_inv] at this
    rw [map_inv, ← this]; rfl
  obtain ⟨r, -, rfl⟩ := hT u (fun w hw => by
      rw [← val_alg, ← k w (by simpa using hw)]; exact mem_unitIdelesOutside_iff.1 (inv_mem c2) w (by simpa using hw))
    fun t ht => by
      rw [← val_alg, map_sub, map_one, ← k t fun e => Finset.disjoint_left.1 d ht (by simp [e]), map_inv]
      exact (inv_mem (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 c3 t) ht : evI t c ∈ HigherUnitGroup t (-1))).2.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)
  have := congrArg (evI x.v) ec
  rw [map_mul, B.ideleComponent_localIdele, map_pow, map_pow] at this
  exact this ▸ mul_mem (U.pow_index_mem _) c1
lemma localNorm_injective (l : x.FieldWithPlaceLe y) (e : y.D = x.D) : Function.Injective (x.nm y) := fun a b h => by
  obtain ⟨f, hf⟩ := (ext x y l).exists
  have d := locDeg l hf
  rw [e, Subgroup.relIndex_self] at d
  rw [localNorm_eq_of_isCompletionExtension l.1 ((isExt_iff l.1).1 hf), localNorm_eq_of_isCompletionExtension l.1 ((isExt_iff l.1).1 hf)] at h
  let _ := f.toAlgebra
  rw [← A.norm_one d a, h, A.norm_one d b]
lemma mem_localNormGroup_iff_of_decomposition_eq {x' y' : Pt} (l : x.FieldWithPlaceLe x') (e : x'.D = x.D) (l' : x'.FieldWithPlaceLe y') (ly : x.FieldWithPlaceLe y) (ey : y'.D = y.D)
    {a : x.Kˣ} {b : x'.Kˣ} (h : (a : x.K) = x.nm x' b) : a ∈ x.LocalNormSet y ↔ b ∈ x'.LocalNormSet y' :=
  ⟨fun m => let ⟨c, hc⟩ := Loc.localNormGroup_mono (Loc.le_tr l l') ly ey.ge m
    ⟨c, localNorm_injective l e (h.symm.trans (hc.trans (WeilGroupLocal.L.localNorm_trans l l' _).symm))⟩,
  fun ⟨c, hc⟩ => Loc.localNormGroup_mono ly (Loc.le_tr l l') ey.le ⟨c, by rw [h, hc, WeilGroupLocal.L.localNorm_trans l l']⟩⟩
lemma model {N : Fld} (hN : FiniteDimensional ℚ N) [(Gal N).Normal] (m : y.k ≤ N) :
    ∃ y', y.FieldWithPlaceLe y' ∧ y'.D = y.D ∧ Gal y'.k = y.D ⊔ Gal N := by
  obtain ⟨K, hK, e⟩ := fld_of_sub (y.D ⊔ Gal N) hN le_sup_right
  have h : Gal K ≤ Gal y.k := e ▸ sup_le loc_le (Gal_anti m)
  exact ⟨ptP K hK y.P y.max, ⟨fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (h hg) a ha, rfl⟩,
    le_antisymm (fun g hg => ⟨hg.1, h hg.2⟩) fun g hg => ⟨hg.1, e.ge (Subgroup.mem_sup_left hg)⟩, e⟩
lemma model_ab {N : Fld} [(Gal N).Normal] {x' y' : Pt} (h : x.IsAbelianLocalExtension y) (l : x.FieldWithPlaceLe x') (ly : y.FieldWithPlaceLe y')
    (e : Gal x'.k = x.D ⊔ Gal N) (ey : Gal y'.k = y.D ⊔ Gal N) : x'.FieldWithPlaceLe y' ∧ AbG x'.k y'.k := by
  have m : x'.k ≤ y'.k := fun a ha => mem_of_fixed fun g hg =>
    mem_Gal.1 (e.ge (sup_le_sup_right (WeilGroupLocal.L.D_le h.1) _ (ey.le hg))) a ha
  refine ⟨⟨m, l.2.symm.trans (h.1.2.trans ly.2)⟩, m, y'.fd, fun a ha b hb => ?_⟩
  obtain ⟨u, hu, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le ha)
  obtain ⟨v, hv, n', hn', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le hb)
  have := comm_mod (M := Gal N) (a := u * n) (b := v * n') (u := u) (v := v) (by simpa) (by simpa)
  simpa only [mul_inv_cancel_left] using ey.ge (mul_mem (Subgroup.mem_sup_left (h.2 u hu v hv)) (Subgroup.mem_sup_right this))
lemma ord_rev (H : Hy) (hy : x.IsAbelianLocalExtension y) (hz : x.IsAbelianLocalExtension z) (h : x.LocalNormSet z ⊆ x.LocalNormSet y) : z.D ≤ y.D := fun g hg => by
  obtain ⟨N, hN, le, nm⟩ := exists_normal (y.k ⊔ z.k)
  have : (Gal N).Normal := ⟨fun x hx g => nm g x hx⟩
  obtain ⟨x', x1, x2, x3⟩ := model hN (hy.1.1.trans (le_sup_left.trans le))
  obtain ⟨y', y1, y2, y3⟩ := model (y := y) hN (le_sup_left.trans le)
  obtain ⟨z', z1, z2, z3⟩ := model (y := z) hN (le_sup_right.trans le)
  obtain ⟨y4, y5⟩ := model_ab hy x1 y1 x3 y3
  obtain ⟨z4, z5⟩ := model_ab hz x1 z1 x3 z3
  obtain ⟨b, r⟩ := loc_c H (abelian_extension_sup y5 z5) ⟨g, x2.ge (WeilGroupLocal.L.D_le hz.1 hg)⟩
  obtain ⟨n, hn⟩ := exists_localNorm_monoidHom x1
  have m := (loc_a H z4 z5 b).1 (((r.mono le_sup_right).ker H.1 z5).1 (z2.ge hg).2)
  have m' := (mem_localNormGroup_iff_of_decomposition_eq x1 x2 y4 hy.1 y2 (hn b)).1 (h ((mem_localNormGroup_iff_of_decomposition_eq x1 x2 z4 hz.1 z2 (hn b)).2 m))
  exact y2.le ⟨(y1.2.symm.trans (hy.1.2.symm.trans hz.1.2)).symm ▸ hg.1,
    ((r.mono le_sup_left).ker H.1 y5).2 ((loc_a H y4 y5 b).2 m')⟩
lemma glob (H : Hy) (hy : x.IsAbelianLocalExtension y) : ∃ L, ∃ hL : AbG x.k L, (up x hL).D = y.D := by
  obtain ⟨L, hL, h⟩ := ex_glob H (NmS x y) (Loc.coe_localNormSubgroup hy.1 ▸ Loc.isOpen_localNormGroup hy.1) (locAb herbrand_holds x y hy).2
  have l := ord_rev H hy (up_ab hL) (Loc.coe_localNormSubgroup hy.1 ▸ h)
  obtain ⟨A, _, _, χ, -, c⟩ := ex_char hL
  let q := QuotientGroup.mk' ((y.D.subgroupOf (Gal x.k)).map χ)
  obtain ⟨L', hL', c'⟩ := ((c.op hL).comp q).cut
  refine ⟨L', hL', le_antisymm (fun g hg => ?_) fun g hg => ?_⟩
  · rw [up_D] at hg
    obtain ⟨d, hd, e⟩ := (QuotientGroup.eq_one_iff _).1 ((c' ⟨g, hg.1.2⟩).2 hg.2)
    have := (c (d⁻¹ * ⟨g, hg.1.2⟩)).1 (by rw [map_mul, map_inv, e, inv_mul_cancel])
    simpa using mul_mem (show (d : G) ∈ y.D from hd) (l ((up_D hL).ge
      ⟨x.D.mul_mem (x.D.inv_mem (WeilGroupLocal.L.D_le hy.1 hd)) hg.1, this⟩))
  · have m := WeilGroupLocal.L.D_le hy.1 hg
    exact (up_D hL').ge ⟨m, (c' ⟨g, m.2⟩).1 ((QuotientGroup.eq_one_iff _).2 ⟨⟨g, m.2⟩, hg, rfl⟩)⟩
end S
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IdelicClassFields.K IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace IdelicClassFields
namespace S
variable {x y : Pt}
lemma toAb_eq_iff_reciprocityRelation_local (H : Hy) {b} {g t : x.D} (h : ReciprocityRelation (atI x.v b) (iD x g)) : toAb g = toAb t ↔ ReciprocityRelation (atI x.v b) (iD x t) := by
  refine ⟨fun e L hL => (h L hL).congr ((up_D hL).le (ab_mem (up_ab hL) e)).2, fun h' => ?_⟩
  rw [← inv_mul_eq_one, ← toAb_inv, ← toAb_mul]
  by_contra n
  obtain ⟨y, hy, m⟩ := exists_abelian_not_mem_of_toAb_ne_one n
  obtain ⟨L, hL, e⟩ := glob H hy
  exact m (e.le ((up_D hL).ge ⟨(g⁻¹ * t).2, (h L hL).uniq H.1 hL (h' L hL)⟩))
def pL (H : Hy) (x : Pt) : x.Kˣ →* Ab x.D :=
  MonoidHom.mk' (fun b => toAb (loc_d H b).choose) fun a b => (toAb_eq_iff_reciprocityRelation_local H (loc_d H _).choose_spec).2 (by
    rw [map_mul, map_mul]; exact (loc_d H a).choose_spec.mul (loc_d H b).choose_spec)
lemma localReciprocity_eq_toAb_iff (H : Hy) {b} {g : x.D} : pL H x b = toAb g ↔ ReciprocityRelation (atI x.v b) (iD x g) := toAb_eq_iff_reciprocityRelation_local H (loc_d H b).choose_spec
lemma localReciprocity_isLocalArtinMap (H : Hy) (x : Pt) : IsPhiL x (pL H x) := by
  refine ⟨fun π g hπ e => ?_, fun y hy => ?_⟩
  · have := x.max
    obtain ⟨φ, hφ⟩ := ex_frob x.k x.P
    have hD : φ ∈ x.D := frob_loc hφ
    refine frob_iff.2 ((isDeg_iff hφ).2 ⟨mem_Ine.2 fun a => ?_, (Gal x.k).mul_mem ((Gal x.k).inv_mem (zpow_mem hφ.1 _)) g.2.2⟩)
    let V : Subgroup G :=
      { carrier := {d | d ∈ x.D ∧ d • a - a ∈ x.P}
        one_mem' := ⟨one_mem _, by simp⟩
        mul_mem' := fun {c d} hc hd => ⟨mul_mem hc.1 hd.1, by
          have := add_mem ((smul_mem_iff_of_Dec hc.1.1 _).2 hd.2) hc.2
          rwa [smul_sub, sub_add_sub_cancel, ← mul_smul] at this⟩
        inv_mem' := fun {c} hc => ⟨inv_mem hc.1, by
          have := neg_mem ((smul_mem_iff_of_Dec (inv_mem hc.1.1) _).2 hc.2)
          rwa [smul_sub, inv_smul_smul, neg_sub] at this⟩ }
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(a : Qb)}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    obtain ⟨y, l, ey⟩ := exists_pt x (V := V) (N := IntermediateField.adjoin ℚ {(a : Qb)}) (fun _ h => h.1)
      fun d hd => ⟨hd.1, by
        rw [show d • a = a from Subtype.ext (mem_Gal_adjoin.1 hd.2), sub_self]; exact zero_mem _⟩
    have i : InertiaSubgroupOver x.k x.P ≤ y.D := fun d hd => ey.ge ⟨(weil.le x).2 ((weil.le x).1 hd), hd.1 a⟩
    obtain ⟨L, hL, eL⟩ := glob H (Loc.unr_ab l i)
    obtain ⟨A, _, _, χ, ω, -, -, c, w, -⟩ := exists_artinPair_of_abelian H.1 hL
    have h1 := w.2 x.v x.P x.max x.ov (fun d hd => (c d).2 ((up_D hL).le (eL.ge (i ⟨hd, d.2⟩))).2) ⟨φ, hφ.1⟩ hφ π
    rw [(finiteReciprocity_iff_of_artinPair H.1 hL c w).1 ((localReciprocity_eq_toAb_iff H).1 e L hL), localOrd_eq_iff.2 hπ, ← inv_mul_eq_one, ← inv_inj, mul_inv_rev, inv_inv,
      inv_one, ← map_zpow, ← map_inv, ← map_mul, c] at h1
    exact (ey.le (eL.le ((up_D hL).ge ⟨x.D.mul_mem (x.D.inv_mem (zpow_mem hD _)) g.2, h1⟩))).2
  · obtain ⟨L, hL, e⟩ := glob H hy
    refine ⟨fun a g h => ?_, fun g => ?_⟩
    · rw [← e, up_D, Set.Subset.antisymm (Loc.localNormGroup_mono (up_le hL) hy.1 e.ge) (Loc.localNormGroup_mono hy.1 (up_le hL) e.le),
        ← loc_a H (up_le hL) hL]
      exact (and_iff_right g.2).trans (((localReciprocity_eq_toAb_iff H).1 h L hL).ker H.1 hL)
    · obtain ⟨b, r⟩ := loc_c H hL g
      obtain ⟨t, ht⟩ := loc_d H b
      exact ⟨b, t, (localReciprocity_eq_toAb_iff H).2 ht, e.le ((up_D hL).ge ⟨(t⁻¹ * g).2, (ht L hL).uniq H.1 hL r⟩)⟩
lemma phi_uniq {φ ψ} (h : IsPhiL x φ) (h' : IsPhiL x ψ) : φ = ψ := by
  have := x.max
  have u : ∀ π, od π = 1 → φ π = ψ π := fun π e => by
    obtain ⟨g, eg⟩ := toAb_surj (φ π)
    obtain ⟨t, et⟩ := toAb_surj (ψ π)
    rw [eg, et]
    exact WeilGroupLocal.L.toAb_eq_of_isDeg_eq h (fun z hz m => ((h'.2 z hz).1 π t et).2 (((h.2 z hz).1 π g eg).1 m)) one_pos
      (frob_iff.1 (h.1 π g (localOrd_eq_iff.1 e) eg)) (frob_iff.1 (h'.1 π t (localOrd_eq_iff.1 e) et))
  obtain ⟨π, hπ⟩ := ex_pi x.v
  ext a
  have := u (a * π ^ (1 - od a)) (by rw [localOrd_mul, localOrd_zpow, hπ]; ring)
  rwa [map_mul, map_mul, map_zpow, map_zpow, u π hπ, mul_left_inj] at this
theorem locRec (H : Hy) : LocRec := fun x => ⟨_, localReciprocity_isLocalArtinMap H x, fun _ h => phi_uniq h (localReciprocity_isLocalArtinMap H x)⟩
lemma localArtinMap_eq_localReciprocity (H : Hy) (x : Pt) : localArtinMap x = pL H x := phi_uniq (phi_spec (locRec H) x) (localReciprocity_isLocalArtinMap H x)
theorem locEx (H : Hy) : LocEx := fun x U => by
  refine ⟨fun ⟨y, hy, e⟩ => ⟨e ▸ Loc.isOpen_localNormGroup hy.1, ⟨?_⟩⟩, fun ⟨o, f⟩ => ?_⟩
  · rw [show U = NmS x y from SetLike.coe_injective (e.trans (Loc.coe_localNormSubgroup hy.1).symm)]
    exact (locAb herbrand_holds x y hy).2
  obtain ⟨L, hL, h⟩ := ex_glob H U o f.1
  obtain ⟨A, _, _, χ, ω, -, -, c, w, n⟩ := exists_artinPair_of_abelian H.1 hL
  let V := (((U.map (ω.comp (atI x.v))).comap (χ.comp (iD x))).map x.D.subtype)
  have := hL.2.1
  have l : x.D ⊓ Gal L ≤ V := fun g hg => ⟨⟨g, hg.1⟩, ⟨1, one_mem _, by
    rw [map_one]; exact ((c _).2 hg.2).symm⟩, rfl⟩
  obtain ⟨y, ly, e⟩ := exists_pt x (V := V) (Subgroup.map_subtype_le _) l
  have hy : x.IsAbelianLocalExtension y := ⟨ly, fun a ha b hb => e.ge (l ((up_D hL).le ((up_ab hL).2 a ha b hb)))⟩
  refine ⟨y, hy, Set.ext fun a => ?_⟩
  obtain ⟨g, r⟩ := loc_d H a
  have r' := (finiteReciprocity_iff_of_artinPair H.1 hL c w).1 (r L hL)
  rw [← ((localReciprocity_isLocalArtinMap H x).2 y hy).1 a g ((localReciprocity_eq_toAb_iff H).2 r), e]
  refine ⟨fun m => ⟨g, ⟨a, m, r'⟩, rfl⟩, fun ⟨t, ⟨b, m, eb⟩, et⟩ => ?_⟩
  obtain rfl : t = g := Subtype.ext et
  have : b⁻¹ * a ∈ U := h ((loc_a H (up_le hL) hL _).1 (n.le (show ω (atI x.v (b⁻¹ * a)) = 1 by
    rw [map_mul, map_inv, map_mul, map_inv, r', inv_mul_eq_one]; exact eb)))
  simpa using mul_mem m this
variable {k : Fld} [NumberField k]
lemma neg_split (v : {w : InfinitePlace k // w.IsReal}) {b : ℝˣ} (h : (b : ℝ) < 0) :
    ∃ c ∈ C0 k, atR v b = atR v (-1) * c := ⟨atR v (-b), B.realIdele_mem_identityComponent v (by simpa), by rw [← map_mul]; simp⟩
lemma globalReciprocity_isGlobalArtinMap (H : Hy) : IsPhiG k (pG H.1 k) := by
  refine ⟨continuous_globalReciprocity _, fun v P hP ho b a g h e => ?_, fun v b => ⟨fun h => globalReciprocity_identityComponent _ (B.realIdele_mem_identityComponent v h), fun h c hc => ?_⟩,
    fun z => globalReciprocity_identityComponent _ ⟨rfl, fun _ => by simp⟩⟩
  · rw [localArtinMap_eq_localReciprocity H, localReciprocity_eq_toAb_iff] at e
    rw [isLocalIdeleAt_unique h (isLocalIdeleAt_localIdele v b)]
    exact (globalReciprocity_eq_toAb_iff _).2 e
  · obtain ⟨t, ht, e⟩ := neg_split v h
    change pG H.1 k (atR v b) = _
    rw [e, map_mul, globalReciprocity_identityComponent _ ht, mul_one, globalReciprocity_eq_toAb_iff]
    intro L hL
    obtain ⟨A, _, _, χ, ω, -, -, c', w, -⟩ := exists_artinPair_of_abelian H.1 hL
    exact (finiteReciprocity_iff_of_artinPair H.1 hL c' w).2 (H.rg k L hL A χ ω c' w v c hc)
lemma globalArtinMap_unique {φ ψ} (h : IsPhiG k φ) (h' : IsPhiG k ψ) : φ = ψ := MonoidHom.ext fun a => by
  change a ∈ φ.eqLocus ψ
  rw [idele_eq_real_mul_complex_mul_finite a]
  refine mul_mem (mul_mem (prod_mem fun v _ => ?_) ((h.2.2.2 _).trans (h'.2.2.2 _).symm))
    ((isClosed_eq h.1 h'.1).mem_of_tendsto (tends_prod a) (.of_forall fun S =>
      (prod_mem fun v _ => ?_ : _ ∈ φ.eqLocus ψ)))
  · rcases lt_or_gt_of_ne (a.1.1 v).ne_zero with l | l
    · obtain ⟨f, h0⟩ := exists_ext k v.1.embedding
      obtain ⟨c, hc⟩ := exists_conj f
      have e : IsConjAt k v.1 c := ⟨f, by
        rw [show f.comp (algebraMap k Qb) = v.1.embedding from RingHom.ext h0, InfinitePlace.mk_embedding], hc⟩
      exact ((h.2.2.1 v _).2 l ⟨c, WeilGroupLocal.B.conj_mem v.2 e⟩ e).trans ((h'.2.2.1 v _).2 l ⟨c, _⟩ e).symm
    · exact ((h.2.2.1 v _).1 l).trans ((h'.2.2.1 v _).1 l).symm
  · obtain ⟨g, e⟩ := toAb_surj (localArtinMap (ptV k v) (evI v a))
    exact (h.2.1 v _ (ptV k v).max (ptV k v).ov _ _ g (isLocalIdeleAt_localIdele v _) e).trans
      (h'.2.1 v _ (ptV k v).max (ptV k v).ov _ _ g (isLocalIdeleAt_localIdele v _) e).symm
theorem globRec (H : Hy) : GlobRec := fun k _ => by
  have e : globalArtinMap k = pG H.1 k := globalArtinMap_unique (Classical.epsilon_spec ⟨_, globalReciprocity_isGlobalArtinMap H⟩) (globalReciprocity_isGlobalArtinMap H)
  rw [e]
  refine ⟨⟨_, globalReciprocity_isGlobalArtinMap H, fun _ h => globalArtinMap_unique h (globalReciprocity_isGlobalArtinMap H)⟩, fun u => globalReciprocity_eq_one_of_universal_norm _ fun L _ =>
    Subgroup.mem_sup_right ⟨u, rfl⟩, fun L hL => ⟨fun a g h => ?_, fun g => ?_⟩⟩
  · rw [← (H.ng k L hL.2.1 (galOver_of_abelian hL)).2]; exact ((globalReciprocity_eq_toAb_iff _).1 h L hL).ker H.1 hL
  · obtain ⟨A, _, _, χ, ω, -, s, c, w, -⟩ := exists_artinPair_of_abelian H.1 hL
    obtain ⟨a, ea⟩ := s (χ g)
    obtain ⟨t, ht⟩ := exists_reciprocityRelation H.1 a
    exact ⟨a, t, (globalReciprocity_eq_toAb_iff _).2 ht, (ht L hL).uniq H.1 hL ((finiteReciprocity_iff_of_artinPair H.1 hL c w).2 ea)⟩
end S
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField
noncomputable section
namespace IdelicClassFields
namespace K
variable {k : Fld} {n : ℕ}
def Fix (n : ℕ) (Δ : Subgroup kˣ) (g : G) : Prop := ∀ d ∈ Δ, ∀ y : Qb, y ^ n = ((d : k) : Qb) → g y = y
lemma fix_mu (hμ : ContainsRootsOfUnity k n) {g : G} (hg : g ∈ Gal k) {z : Qb} (h : z ^ n = 1) : g z = z := mem_Gal.1 hg z (hμ z h)
lemma root_ne (hn : 0 < n) {d : kˣ} {y : Qb} (h : y ^ n = ((d : k) : Qb)) : y ≠ 0 := by
  rintro rfl; rw [zero_pow hn.ne'] at h; exact d.ne_zero (by exact_mod_cast h.symm)
lemma root_eq (hn : 0 < n) (hμ : ContainsRootsOfUnity k n) {g : G} (hg : g ∈ Gal k) {y y' : Qb} (h0 : y ≠ 0) (h : y' ^ n = y ^ n) :
    g y' / y' = g y / y := by
  have h1 : y' ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at h; exact pow_ne_zero _ h0 h.symm
  have := fix_mu hμ hg (z := y' / y) (by rw [div_pow, h, div_self (pow_ne_zero _ h0)])
  rw [map_div₀, div_eq_div_iff (by simpa) h0] at this
  rw [div_eq_div_iff h1 h0, this, mul_comm]
lemma root_mu (hn : 0 < n) {g : G} (hg : g ∈ Gal k) {d : kˣ} {y : Qb} (h : y ^ n = ((d : k) : Qb)) :
    (g y / y) ^ n = 1 := by
  rw [div_pow, ← map_pow, h, mem_Gal.1 hg _ (d : k).2, ← h, div_self (pow_ne_zero _ (root_ne hn h))]
lemma ex_pair (hn : 0 < n) (hμ : ContainsRootsOfUnity k n) : ∃ χ : Gal k →* kˣ →* Qbˣ,
    ∀ g d y, y ^ n = (((d : kˣ) : k) : Qb) → (χ g d : Qb) = (g : G) y / y := by
  choose r hr using fun d : kˣ => IsAlgClosed.exists_pow_nat_eq ((d : k) : Qb) hn
  have r0 := fun d => root_ne hn (hr d)
  let c : Gal k → kˣ → Qbˣ := fun g d => Units.mk0 ((g : G) (r d) / r d) (by simp [r0])
  have hc : ∀ g d y, y ^ n = (((d : kˣ) : k) : Qb) → (c g d : Qb) = (g : G) y / y := fun g d y e =>
    root_eq hn hμ g.2 (root_ne hn e) ((hr d).trans e.symm)
  refine ⟨MonoidHom.mk' (fun g => MonoidHom.mk' (c g) fun a b => Units.ext ?_) fun g h => ?_, hc⟩
  · rw [hc g _ (r a * r b) (by simp [mul_pow, hr]), map_mul, mul_div_mul_comm]; rfl
  · ext d
    have := fix_mu hμ g.2 (root_mu hn h.2 (hr d))
    rw [map_div₀, div_eq_iff (by simp [r0])] at this
    change (g : G) ((h : G) (r d)) / r d = (g : G) (r d) / r d * ((h : G) (r d) / r d)
    rw [this]; ring
lemma pair_idx {Γ D : Type} [Group Γ] [CommGroup D] (χ : Γ →* D →* Qbˣ) (h : χ.ker.index ≠ 0) :
    χ.flip.ker.index ≤ χ.ker.index := by
  rw [Subgroup.index_ker] at h
  have : Finite χ.range := Nat.finite_of_card_ne_zero h
  have : NeZero (Monoid.exponent χ.range) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have e := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity χ.range Qb
  have : Finite (χ.range →* Qbˣ) := Nat.finite_of_card_ne_zero (e ▸ h)
  have e' : χ.flip.ker = χ.range.subtype.flip.ker := Subgroup.ext fun d =>
    ⟨fun h => MonoidHom.ext (by rintro ⟨_, g, rfl⟩; exact DFunLike.congr_fun h g),
      fun h => MonoidHom.ext fun g => DFunLike.congr_fun h ⟨_, g, rfl⟩⟩
  rw [e', Subgroup.index_ker, Subgroup.index_ker χ, ← e]
  exact Subgroup.card_le_card_group _
lemma exists_kummer_field [NumberField k] (hn : 0 < n) (hμ : ContainsRootsOfUnity k n) {Δ P : Subgroup kˣ} (h0 : P.relIndex Δ ≠ 0)
    (hP : ∀ d ∈ Δ, d ∈ P ↔ ∃ z, z ^ n = d) : ∃ K, AbG k K ∧ (∀ g ∈ Gal k, g ∈ Gal K ↔ Fix n Δ g) ∧
      (∀ g ∈ Gal k, g ^ n ∈ Gal K) ∧ P.relIndex Δ ≤ (Gal K).relIndex (Gal k) := by
  obtain ⟨κ, hκ⟩ := ex_pair hn hμ
  choose r hr using fun d : kˣ => IsAlgClosed.exists_pow_nat_eq ((d : k) : Qb) hn
  have r0 := fun d => root_ne hn (hr d)
  let χ : Gal k →* Δ →* Qbˣ := (MonoidHom.compHom' Δ.subtype).comp κ
  have hχ : ∀ g (d : Δ), χ g d = κ g d := fun _ _ => rfl
  have h1 : ∀ g d y, y ^ n = (((d : kˣ) : k) : Qb) → (κ g d = 1 ↔ (g : G) y = y) := fun g d y e => by
    rw [← Units.val_eq_one, hκ g d y e, div_eq_one_iff_eq (root_ne hn e)]
  have hk : χ.flip.ker = P.subgroupOf Δ := Subgroup.ext fun d => by
    rw [Subgroup.mem_subgroupOf, hP d d.2]
    refine ⟨fun h => ?_, fun ⟨z, e⟩ => MonoidHom.ext fun g =>
      (h1 g d (z : k) (by simp [← e])).2 (mem_Gal.1 g.2 _ (z : k).2)⟩
    have : r d ∈ k := mem_of_fixed fun g hg => (h1 ⟨g, hg⟩ d _ (hr d)).1 (DFunLike.congr_fun h ⟨g, hg⟩)
    exact ⟨Units.mk0 ⟨_, this⟩ (fun e => r0 d (congrArg Subtype.val e)), Units.ext (Subtype.ext (by simpa using hr d))⟩
  have : Finite (Δ ⧸ P.subgroupOf Δ) := Nat.finite_of_card_ne_zero h0
  have op : HasOpenKernelGalois χ := by
    let s : Set Qb := Set.range fun q : Δ ⧸ P.subgroupOf Δ => r q.out
    have : Finite s := Set.finite_range _
    refine ⟨IntermediateField.adjoin ℚ s, IntermediateField.finiteDimensional_adjoin fun _ _ =>
      Algebra.IsIntegral.isIntegral _, fun g hg => MonoidHom.ext fun d => ?_⟩
    obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul (P.subgroupOf Δ) d
    have e := (h1 g _ _ (hr _)).2 (mem_Gal.1 hg _ (IntermediateField.subset_adjoin ℚ s ⟨d, rfl⟩))
    rw [← hχ, hp, map_mul, show χ g p = 1 from DFunLike.congr_fun (hk.ge p.2) g, mul_one] at e
    exact e
  obtain ⟨K, hK, c⟩ := op.cut
  have e : χ.ker = (Gal K).subgroupOf (Gal k) := Subgroup.ext c
  refine ⟨K, hK, fun g hg => (c ⟨g, hg⟩).symm.trans ⟨fun h d hd y e => (h1 ⟨g, hg⟩ d y e).1
    (DFunLike.congr_fun h ⟨d, hd⟩), fun h => MonoidHom.ext fun d => (h1 _ _ _ (hr d)).2 (h d d.2 _ (hr d))⟩,
    fun g hg => (c (⟨g, hg⟩ ^ n)).1 (MonoidHom.ext fun d => Units.ext ?_), ?_⟩
  · rw [map_pow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, hχ, hκ _ _ _ (hr d)]
    exact root_mu hn hg (hr d)
  · have := hK.2.1
    have := finiteIndex_gal K
    rw [Subgroup.relIndex, Subgroup.relIndex, ← hk, ← e]
    exact pair_idx χ (e ▸ Subgroup.FiniteIndex.index_ne_zero)
lemma fix_unr [NumberField k] (hn : 0 < n) {v : Pl k} {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (hv : (n : 𝓞 k) ∉ v.asIdeal) {d : kˣ} (hd : v.valuation k (d : k) = 1)
    {y : Qb} (hy : y ^ n = ((d : k) : Qb)) {g : G} (hg : g ∈ Gal k) (hI : g ∈ Ine P) : g y = y := by
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) _ hd.le
  have hb : (b : 𝓞 k) ∉ v.asIdeal := b.2
  obtain ⟨b, hb'⟩ := b
  have ha : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := k)] at hb ⊢
    have h2 := congrArg (v.valuation k) hab
    rw [map_mul, hd] at h2
    exact h2.symm.trans ((one_mul _).trans hb)
  replace hb : b ∉ v.asIdeal := hb
  rw [← ho] at ha hb hv
  set A := algebraMap (𝓞 k) AlgebraicIntegers₂ a
  set B := algebraMap (𝓞 k) AlgebraicIntegers₂ b
  have hq : ((d : k) : Qb) * (B : Qb) = A := congrArg (fun x : k => (x : Qb)) hab
  have hY : ((B : Qb) * y) ^ n = ((B ^ (n - 1) * A : AlgebraicIntegers₂) : Qb) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change _ = (B : Qb) ^ (s.succ - 1) * (A : Qb)
    rw [← hq, mul_pow, hy]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  have hint : IsIntegral ℤ ((B : Qb) * y) := IsIntegral.of_pow hn (hY ▸ (B ^ (n - 1) * A).2)
  let Y : AlgebraicIntegers₂ := ⟨_, hint⟩
  have hY' : Y ^ n = B ^ (n - 1) * A := NumberField.RingOfIntegers.ext hY
  have hgB : g • B = B := smul_alg hg _
  have hgA : g • A = A := smul_alg hg _
  have key : g • Y = Y := kummer_eq (P := P) (mt (nat_mem_under k P n).2 hv) (fun h => by
      rcases hP.isPrime.mem_or_mem (hY' ▸ P.pow_mem_of_mem h n hn) with h | h
      exacts [hb (hP.isPrime.mem_of_pow_mem _ h), ha h])
    (by rw [← smul_pow', hY', smul_mul', smul_pow', hgB, hgA]) (hI Y)
  have e : g ((B : Qb) * y) = B * y := congrArg (fun x : AlgebraicIntegers₂ => (x : Qb)) key
  rw [map_mul, show g (B : Qb) = B from congrArg (fun x : AlgebraicIntegers₂ => (x : Qb)) hgB] at e
  exact mul_left_cancel₀ (fun h => hb (by
    rw [Ideal.mem_comap, show algebraMap (𝓞 k) AlgebraicIntegers₂ b = 0 from NumberField.RingOfIntegers.ext h]; exact zero_mem _)) e
lemma ex_prim (hn : 0 < n) (hμ : ContainsRootsOfUnity k n) : ∃ ζ : k, IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  exact ⟨⟨ζ, hμ ζ hζ.pow_eq_one⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap k Qb) hζ Subtype.val_injective⟩
lemma root_k (hn : 0 < n) (hμ : ContainsRootsOfUnity k n) {E : Type} [Field E] (f : k →+* E) {a b : E} (h : a ^ n = b ^ n)
    (h0 : b ≠ 0) : ∃ z, a = f z * b := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hn hμ
  obtain ⟨i, -, e⟩ := (hζ.map_of_injective f.injective).eq_pow_of_pow_eq_one (ξ := a / b)
    (by rw [div_pow, h, div_self (pow_ne_zero _ h0)])
  exact ⟨ζ ^ i, by rw [map_pow, e, div_mul_cancel₀ _ h0]⟩
lemma fix_real [NumberField k] (hn : 0 < n) (hμ : ContainsRootsOfUnity k n) {v : {w : InfinitePlace k // w.IsReal}} {c : G}
    (hc : IsConjAt k v.1 c) {d : kˣ} {z : ℝˣ} (hd : z ^ n = (principalIdele₃ k d).1.1 v) {y : Qb}
    (hy : y ^ n = ((d : k) : Qb)) : c y = y := by
  obtain ⟨φ, h1, h2⟩ := hc
  obtain ⟨v, hv⟩ := v
  obtain rfl : _ = v := h1
  have hr := InfinitePlace.isReal_mk_iff.1 hv
  have e : ∀ a : k, φ a = (InfinitePlace.embedding_of_isReal hv a : ℝ) := fun a => by
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hr]; rfl
  obtain ⟨u, hu⟩ := root_k hn hμ (φ.comp (algebraMap k Qb)) (a := φ y) (b := (z : ℝ))
    (by rw [← map_pow, hy, e, ← Complex.ofReal_pow, ← Units.val_pow_eq_pow_val, hd]; rfl) (by simp)
  refine φ.injective ((h2 y).trans ?_)
  rw [hu, show (φ.comp (algebraMap k Qb)) u = _ from e u, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
lemma fix_loc (H : T.LocGal) {x : Pt} (hn : 0 < n) (hμ : ContainsRootsOfUnity x.k n) {K : Fld} (hK : AbG x.k K) {d : x.kˣ} {z : x.Kˣ}
    (hd : z ^ n = evI x.v (principalIdele₃ x.k d)) {y : Qb} (hy : y ^ n = ((d : x.k) : Qb)) (hyK : y ∈ K) {g : G}
    (hg : g ∈ x.D) : g y = y := by
  let X := ptP K hK.2.1 x.P x.max
  have l : x.FieldWithPlaceLe X := ⟨hK.1, rfl⟩
  obtain ⟨f, hf, -⟩ := ext x X l
  let _ := f.toAlgebra
  obtain ⟨-, r, -, -, -, h⟩ := H x X l (fun a ha b hb => ⟨mul_mem (mul_mem ha.1 hb.1) ((Dec _).inv_mem ha.1),
    (galOver_of_abelian hK).2 a ha.2 b hb.2⟩) f hf
  have hgy : g y ∈ K := mem_of_fixed fun s hs => by
    have := mem_Gal.1 ((galOver_of_abelian hK).2 _ ((Gal _).inv_mem hg.2) s hs) y hyK
    rw [inv_inv] at this
    simpa using congrArg g this
  obtain ⟨u, hu⟩ := root_k hn hμ (f.comp (algebraMap x.k x.K)) (a := algebraMap X.k X.K ⟨y, hyK⟩) (b := f z)
    (by rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hd]
        exact (hf.2 d _ (by simp [hy])).symm) (by simp)
  have e := h ⟨g, hg⟩ ⟨y, hyK⟩ ⟨_, hgy⟩ rfl
  rw [hu, RingHom.comp_apply, ← map_mul, show r _ (f _) = f _ from AlgEquiv.commutes _ _, map_mul] at e
  exact congrArg Subtype.val ((algebraMap X.k X.K).injective (e.symm.trans hu.symm))
end K
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField
noncomputable section
namespace IdelicClassFields
namespace K
lemma idx_key {M D : Type} [CommGroup M] [CommGroup D] (f : D →* M) (U C : Subgroup M) (h : f.range ⊔ U = ⊤) :
    (f.range ⊔ C ⊓ U).index * ((C ⊓ U).comap f).relIndex (U.comap f) = C.relIndex U := by
  have e : (f.range ⊔ C ⊓ U) ⊓ U = f.range ⊓ U ⊔ C ⊓ U := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, sup_comm]
  have e' : f.range ⊔ C ⊓ U ⊔ U = ⊤ := by rw [sup_assoc, sup_eq_right.2 (inf_le_right : C ⊓ U ≤ U), h]
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq, ← Subgroup.relIndex_top_right, ← e',
    Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right (f.range ⊔ C ⊓ U), e,
    ← Subgroup.relIndex_sup_right (f.range ⊓ U), mul_comm,
    Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right (sup_le inf_le_right inf_le_right), Subgroup.inf_relIndex_right]
abbrev PowerSubgroup (n : ℕ) (M : Type) [CommGroup M] : Subgroup M := (powMonoidHom n : M →* M).range
lemma idx_comap {M D : Type} [Group M] [Group D] (f : D →* M) {H : Subgroup M} (h : H.index ≠ 0) :
    (H.comap f).index ≠ 0 ∧ (H.comap f).index ≤ H.index := by
  rw [Subgroup.index_comap, ← Subgroup.relIndex_top_right] at *
  exact ⟨fun e => h (Subgroup.relIndex_eq_zero_of_le_right le_top e), Subgroup.relIndex_le_of_le_right le_top h⟩
lemma idx_real {n : ℕ} (hn : 0 < n) : (PowerSubgroup n ℝˣ).index ≠ 0 ∧ (PowerSubgroup n ℝˣ).index ≤ n := by
  have p : ∀ b : ℝˣ, 0 < (b : ℝ) → b ∈ PowerSubgroup n ℝˣ := fun b hb =>
    ⟨Units.mk0 ((b : ℝ) ^ (n : ℝ)⁻¹) (by positivity), Units.ext (by simpa using Real.rpow_inv_natCast_pow hb.le hn.ne')⟩
  have h : (PowerSubgroup n ℝˣ).index ∣ 2 := Subgroup.index_dvd_two_iff.2 ⟨-1, fun b =>
    (lt_or_gt_of_ne b.ne_zero).imp (fun h => p _ (by simpa)) (p b)⟩
  refine ⟨fun e => by simp [e] at h, ?_⟩
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · exact (Subgroup.index_eq_one.2 (MonoidHom.range_eq_top.2 fun b => ⟨b, by simp⟩)).le
  · exact (Nat.le_of_dvd two_pos h).trans h2
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def nu (hn : 0 < n) (v : Pl k) : (AdicCompletionAt v)ˣ := evI v (principalIdele₃ k (Units.mk0 n (by simpa using hn.ne')))
lemma nu_val (hn : 0 < n) (v : Pl k) : (nu hn v : AdicCompletionAt v) = n := map_natCast (algebraMap k (AdicCompletionAt v)) n
lemma idx_fin (H : IdelicClassFields.T.LocPow) (hn : 0 < n) (v : Pl k) : (PowerSubgroup n (AdicCompletionAt v)ˣ).index ≠ 0 ∧
    (PowerSubgroup n (AdicCompletionAt v)ˣ).index ≤ n ^ 2 * Ideal.absNorm v.asIdeal ^ (od (nu hn v)).toNat := by
  have : NeZero n := ⟨hn.ne'⟩
  let e : {z : AdicCompletionAt v // z ^ n = 1} ≃ rootsOfUnity n (AdicCompletionAt v) :=
    (Equiv.subtypeEquivRight fun z => (Polynomial.mem_nthRoots hn).symm).trans (rootsOfUnityEquivNthRoots _ _).symm
  rw [H k v n _ (nu_val hn v), Nat.card_congr e]
  exact ⟨mul_ne_zero (mul_ne_zero hn.ne' Nat.card_pos.ne') (pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)),
    Nat.mul_le_mul_right _ (sq n ▸ Nat.mul_le_mul_left _ (card_rootsOfUnity _ _))⟩
lemma prod_norm (hn : 0 < n) (S : Finset (Pl k)) :
    ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ (od (nu hn v)).toNat ≤ n ^ Module.finrank ℚ k := by
  rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
  refine Nat.le_of_dvd (by rw [Ideal.absNorm_span_natCast]; positivity) ?_
  simp only [← map_pow, ← map_prod]
  refine Ideal.absNorm_dvd_absNorm_of_le ?_
  rw [← HeightOneSpectrum.inf_pow_eq_prod S _ (fun v => v) fun _ _ _ _ h => h]
  refine Finset.le_inf fun v _ => (Ideal.span_singleton_le_iff_mem _).2 ?_
  have e : Valued.v (nu hn v : AdicCompletionAt v) = v.intValuation n := by
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := k), ← val_alg, nu_val]; simp
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, Int.toNat_of_nonneg
    (L.localOrd_nonneg_iff.2 (e ▸ v.intValuation_le_one _)), ← valued_eq_exp_neg_ord, e]
def evR (w : {w : InfinitePlace k // w.IsReal}) : IdeleGroup₂ k →* ℝˣ :=
  (Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))
def IdelePowerConditionSubgroup (n : ℕ) (S : Finset (Pl k)) (T : Set (Pl k)) (R : Set {w : InfinitePlace k // w.IsReal}) : Subgroup (IdeleGroup₂ k) :=
  (⨅ v : S, (if v.1 ∈ T then PowerSubgroup n _ else ⊤).comap (evI v.1)) ⊓ ⨅ w, (if w ∈ R then PowerSubgroup n _ else ⊤).comap (evR w)
variable {S : Finset (Pl k)} {T : Set (Pl k)} {R : Set {w : InfinitePlace k // w.IsReal}}
lemma mem_CC {a : IdeleGroup₂ k} : a ∈ IdelePowerConditionSubgroup n S T R ↔
    (∀ v ∈ S, v ∈ T → evI v a ∈ PowerSubgroup n _) ∧ ∀ w ∈ R, a.1.1 w ∈ PowerSubgroup n _ := by
  simp only [IdelePowerConditionSubgroup, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, Subtype.forall]
  refine and_congr (forall₂_congr fun v _ => ?_) (forall₂_congr fun w _ => ?_) <;> split_ifs <;> simp [*, evR]
lemma CC_idx (H : IdelicClassFields.T.LocPow) (hn : 0 < n) (T R) : (IdelePowerConditionSubgroup n S T R).index ≠ 0 ∧ (IdelePowerConditionSubgroup n S T R).index ≤
    (∏ v ∈ S, if v ∈ T then n ^ 2 * Ideal.absNorm v.asIdeal ^ (od (nu hn v)).toNat else 1) *
      ∏ w, if w ∈ R then n else 1 := by
  have a : ∀ v : S, (if v.1 ∈ T then PowerSubgroup n (AdicCompletionAt v.1)ˣ else ⊤).index ≠ 0 := fun v => by
    split_ifs; exacts [(idx_fin H hn _).1, by simp]
  have b : ∀ w, (if w ∈ R then PowerSubgroup n ℝˣ else ⊤).index ≠ 0 := fun v => by
    split_ifs; exacts [(idx_real hn).1, by simp]
  refine ⟨Subgroup.index_inf_ne_zero (Subgroup.index_iInf_ne_zero fun v => (idx_comap _ (a v)).1)
    (Subgroup.index_iInf_ne_zero fun v => (idx_comap _ (b v)).1), Subgroup.index_inf_le.trans (Nat.mul_le_mul
    ((Subgroup.index_iInf_le _).trans ?_) ((Subgroup.index_iInf_le _).trans ?_))⟩
  · rw [← Finset.prod_coe_sort S]
    refine Finset.prod_le_prod' fun v _ => (idx_comap _ (a v)).2.trans ?_
    split_ifs; exacts [(idx_fin H hn _).2, by simp]
  · refine Finset.prod_le_prod' fun v _ => (idx_comap _ (b v)).2.trans ?_
    split_ifs; exacts [(idx_real hn).2, by simp]
lemma CC_mul (H : IdelicClassFields.T.LocPow) (hn : 0 < n) : (IdelePowerConditionSubgroup n S T R).index * (IdelePowerConditionSubgroup n S Tᶜ Rᶜ).index ≤
    n ^ (S.card + Fintype.card (InfinitePlace k)) * n ^ (S.card + Fintype.card (InfinitePlace k)) := by
  refine (Nat.mul_le_mul (CC_idx H hn T R).2 (CC_idx H hn Tᶜ Rᶜ).2).trans ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl (g := fun v => n ^ 2 * Ideal.absNorm v.asIdeal ^ (od (nu hn v)).toNat)
      fun v _ => by by_cases h : v ∈ T <;> simp [h],
    Finset.prod_congr (s₂ := Finset.univ) rfl (g := fun _ => n) fun v _ => by by_cases h : v ∈ R <;> simp [h],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (prod_norm hn S))).trans_eq ?_
  rw [← InfinitePlace.card_add_two_mul_card_eq_rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    Finset.card_univ, ← Nat.card_eq_fintype_card, show InfinitePlace.nrRealPlaces k = Nat.card _ from Fintype.card_eq_nat_card]
  ring
lemma ex_gen (H : Hyp) (S₀ : Finset (Pl k)) : ∃ S : Finset (Pl k), S₀ ⊆ S ∧ (principalIdele₃ k).range ⊔ UnitIdelesOutside S = ⊤ := by
  let Z := (principalIdele₃ k).range ⊔ UnitIdelesOutside (k := k) ∅
  have := (H.os k Z (Subgroup.isOpen_mono le_sup_right (isOpen_unitIdelesOutside _))).2.2.1 le_sup_left
  have : ∀ a : IdeleGroup₂ k, {v | ¬ Valued.v (evI v a : AdicCompletionAt v) = 1}.Finite := fun a =>
    Filter.eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2
  let S := (Set.finite_iUnion fun q : IdeleGroup₂ k ⧸ Z => this q.out).toFinset
  refine ⟨S₀ ∪ S, Finset.subset_union_left, eq_top_iff.2 fun a _ => ?_⟩
  obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul Z a
  rw [← mul_mem_cancel_right ((sup_le_sup_left (fun b hb => mem_unitIdelesOutside_iff.2 fun v _ => mem_unitIdelesOutside_iff.1 hb v (by simp)) _ :
    Z ≤ _) p.2), ← hp]
  refine Subgroup.mem_sup_right (mem_unitIdelesOutside_iff.2 fun v hv => by_contra fun h => hv ?_)
  exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 (Set.mem_iUnion.2 ⟨_, h⟩))
end K
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField
noncomputable section
namespace IdelicClassFields
namespace K
variable {k : Fld} [NumberField k] {n : ℕ} {S : Finset (Pl k)}
lemma mem_O {d : kˣ} : d ∈ (UnitIdelesOutside (S : Set (Pl k))).comap (principalIdele₃ k) ↔ ∀ v ∉ S, v.valuation k (d : k) = 1 :=
  mem_unitIdelesOutside_iff.trans (forall₂_congr fun v _ => by rw [← val_alg]; rfl)
lemma realIdele_mem_idelicNormGroup {K : Fld} {w : {w : InfinitePlace k // w.IsReal}} (h : ∀ c, IsConjAt k w.1 c → c ∈ Gal K) (b) :
    atR w b ∈ IdelicNormGroup k K := by
  refine Subgroup.mem_sup_left (Subgroup.subset_closure ⟨fun v P hP ho y l _ => ?_, fun v c hc hn => ?_⟩)
  · obtain ⟨N, hN⟩ := exists_localNorm_monoidHom l
    exact ⟨1, (hN 1).symm ▸ (congrArg Units.val (map_one N)).symm⟩
  · have : v ≠ w := by rintro rfl; exact hn (h c hc)
    simp [atR, Pi.mulSingle_eq_of_ne this]
lemma localIdele_mem_idelicNormGroup_of_unramified (H : Hyp) {K : Fld} (hK : AbG k K) {v : Pl k} {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (hI : InertiaSubgroupOver k P ≤ Gal K) {b : (AdicCompletionAt v)ˣ} (h : TC9.loc k P ≤ Gal K ∨ od b = 0) :
    atI v b ∈ IdelicNormGroup k K := by
  obtain ⟨A, _, _, χ, ω, -, -, c, a, e⟩ := exists_artinPair_of_abelian H hK
  obtain ⟨g, hg⟩ := ex_deg k P (od b)
  rw [← e, MonoidHom.mem_ker, isArt_deg a hP ho (fun g h => (c g).2 (hI ⟨h, g.2⟩)) g b hg, c]
  exact h.elim (fun h => h (localWeilGroup_le_decomposition (mem_localWeilGroup_iff.2 ⟨_, hg⟩))) fun h => hI (isDeg_zero.1 (h ▸ hg))
lemma pow_mem_idelicNormGroup (H : Hyp) {K : Fld} (hK : AbG k K) (h : ∀ g ∈ Gal k, g ^ n ∈ Gal K) (a : IdeleGroup₂ k) : a ^ n ∈ IdelicNormGroup k K := by
  obtain ⟨A, _, _, χ, ω, s, -, c, -, e⟩ := exists_artinPair_of_abelian H hK
  obtain ⟨g, hg⟩ := s (ω a)
  rw [← e, MonoidHom.mem_ker, map_pow, ← hg, ← map_pow, c]
  exact h g g.2
lemma B_le (H : Hyp) {K : Fld} (hK : AbG k K) (h : ∀ g ∈ Gal k, g ^ n ∈ Gal K) {T R}
    (h1 : ∀ v ∉ S, ∀ u ∈ LocalUnitGroup v, atI v u ∈ IdelicNormGroup k K) (h2 : ∀ v ∈ S, v ∉ T → ∀ b, atI v b ∈ IdelicNormGroup k K)
    (h3 : ∀ w ∉ R, atR w (-1) ∈ IdelicNormGroup k K) : (principalIdele₃ k).range ⊔ IdelePowerConditionSubgroup n S T R ⊓ UnitIdelesOutside S ≤ IdelicNormGroup k K := by
  have ho := H.os k _ (H.ng k K hK.2.1 (galOver_of_abelian hK)).1
  refine sup_le le_sup_right fun a ha => ho.2.2.2 a (fun v => ?_) fun w => ?_
  · by_cases hv : v ∈ S
    · by_cases hT : v ∈ T
      · obtain ⟨z, e⟩ := (mem_CC.1 ha.1).1 v hv hT
        rw [← e, powMonoidHom_apply, map_pow]; exact pow_mem_idelicNormGroup H hK h _
      · exact h2 v hv hT _
    · exact h1 v hv _ (mem_localUnitGroup_iff_valued.2 (mem_unitIdelesOutside_iff.1 ha.2 v hv))
  · by_cases hw : w ∈ R
    · obtain ⟨z, e⟩ := (mem_CC.1 ha.1).2 w hw
      rw [← e, powMonoidHom_apply, map_pow]; exact pow_mem_idelicNormGroup H hK h _
    · have p : ∀ b : ℝˣ, 0 < (b : ℝ) → atR w b ∈ IdelicNormGroup k K := fun b hb => ho.1 ⟨rfl, fun v => by
        by_cases e : v = w
        · subst e; simpa [atR] using hb
        · simp [atR, Pi.mulSingle_eq_of_ne e]⟩
      rcases lt_or_gt_of_ne (a.1.1 w).ne_zero with e | e
      · rw [← mul_mem_cancel_left (h3 w hw), ← map_mul]; exact p _ (by simpa using e)
      · exact p _ e
def Spl (S : Finset (Pl k)) (T : Set (Pl k)) (R : Set {w : InfinitePlace k // w.IsReal}) (K : Fld) : Prop :=
  (∀ v ∈ S, v ∉ T → ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → TC9.loc k P ≤ Gal K) ∧
  ∀ w ∉ R, ∀ c, IsConjAt k w.1 c → c ∈ Gal K
lemma half (H : Hyp) (LG : T.LocGal) (hn : 0 < n) (hμ : ContainsRootsOfUnity k n) (hS : ∀ v ∉ S, (n : 𝓞 k) ∉ v.asIdeal)
    (h0 : (((UnitIdelesOutside (S : Set (Pl k))).comap (principalIdele₃ k)).map (powMonoidHom n)).relIndex ((UnitIdelesOutside S).comap (principalIdele₃ k)) ≠ 0) (T R) :
    ∃ K, AbG k K ∧ Spl S T R K ∧ (principalIdele₃ k).range ⊔ IdelePowerConditionSubgroup n S T R ⊓ UnitIdelesOutside S ≤ IdelicNormGroup k K ∧
    (((UnitIdelesOutside (S : Set (Pl k))).comap (principalIdele₃ k)).map (powMonoidHom n)).relIndex
      ((IdelePowerConditionSubgroup n S Tᶜ Rᶜ ⊓ UnitIdelesOutside S).comap (principalIdele₃ k)) ≤ (IdelicNormGroup k K).index := by
  obtain ⟨K, hK, h1, h2, h3⟩ := exists_kummer_field hn hμ (Δ := (IdelePowerConditionSubgroup n S Tᶜ Rᶜ ⊓ UnitIdelesOutside S).comap (principalIdele₃ k))
    (fun e => h0 (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.comap_mono inf_le_right) e)) fun d hd =>
    ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, mem_O.2 fun v hv => by
      have := mem_O.1 hd.2 v hv
      rw [← e, Units.val_pow_eq_pow_val, map_pow] at this
      exact (pow_eq_one_iff_left hn.ne').1 this, e⟩⟩
  have sp : Spl S T R K := ⟨fun v hv hT P hP ho g hg => (h1 g hg.2).2 fun d hd y hy => by
      obtain ⟨z, e⟩ := (mem_CC.1 hd.1).1 v hv hT
      exact fix_loc LG (x := ⟨k, inferInstance, v, P, hP, ho⟩) hn hμ hK e hy
        (mem_of_fixed fun s hs => (h1 s (Gal_anti hK.1 hs)).1 hs d hd y hy) hg,
    fun w hw c hc => (h1 c (B.conj_mem w.2 hc)).2 fun d hd y hy => by
      obtain ⟨z, e⟩ := (mem_CC.1 hd.1).2 w hw
      exact fix_real hn hμ hc e hy⟩
  refine ⟨K, hK, sp, B_le H hK h2 (fun v hv u hu => ?_) (fun v hv hT b => ?_) fun w hw => realIdele_mem_idelicNormGroup (sp.2 w hw) _,
    idelicNormGroup_index_eq_relIndex H hK ▸ h3⟩
  · obtain ⟨P, hP, ho⟩ := exists_over k v
    exact localIdele_mem_idelicNormGroup_of_unramified H hK hP ho (fun g hg => (h1 g hg.2).2 fun d hd y hy =>
      fix_unr hn hP ho (hS v hv) (mem_O.1 hd.2 v hv) hy hg.2 hg.1) (.inr hu)
  · obtain ⟨P, hP, ho⟩ := exists_over k v
    exact localIdele_mem_idelicNormGroup_of_unramified H hK hP ho (inertiaSubgroupOver_le_decomposition.trans (sp.1 v hv hT P hP ho)) (.inl (sp.1 v hv hT P hP ho))
lemma arith {N m m' b b' c c' d d' e e' : ℕ} (h1 : c * b * e = m) (h2 : c' * b' * e' = m') (h3 : d * e = N)
    (h4 : d' * e' = N) (h5 : d' ≤ b) (h6 : d ≤ b') (h7 : m * m' ≤ N * N) (m0 : m ≠ 0) (m0' : m' ≠ 0) : c = 1 := by
  subst h1 h2
  simp only [ne_eq, mul_eq_zero, not_or] at m0 m0'
  have h8 : c * c' * (b * b' * (e * e')) ≤ 1 * (b * b' * (e * e')) := calc
    _ = c * b * e * (c' * b' * e') := by ring
    _ ≤ d * e * (d' * e') := by rw [h3, h4]; exact h7
    _ = d' * d * (e * e') := by ring
    _ ≤ _ := by rw [one_mul]; gcongr
  have := Nat.le_of_mul_le_mul_right h8 (by simp [Nat.pos_iff_ne_zero, m0, m0'])
  have := Nat.mul_le_mul_left c (Nat.pos_of_ne_zero m0'.1.1)
  have := m0.1.1
  omega
lemma key (H : Hyp) (LG : T.LocGal) (LP : T.LocPow) (SU : T.SUnitPowerIndex) (hn : 0 < n) (hμ : ContainsRootsOfUnity k n) (S₀ : Finset (Pl k)) :
    ∃ S, S₀ ⊆ S ∧ ∀ T R, ∃ K, AbG k K ∧ Spl S T R K ∧ IdelicNormGroup k K ≤ (principalIdele₃ k).range ⊔ IdelePowerConditionSubgroup n S T R ⊓ UnitIdelesOutside S := by
  obtain ⟨S₁, h1⟩ := ex_S (K := k) hn.ne'
  obtain ⟨S, h2, h3⟩ := ex_gen H (S₀ ∪ S₁)
  refine ⟨S, Finset.subset_union_left.trans h2, fun T R => ?_⟩
  have hS : ∀ v ∉ S, (n : 𝓞 k) ∉ v.asIdeal := fun v hv e => hv (h2 (Finset.mem_union_right _ ((h1 v).2 e)))
  have su := SU k S n _ hn hμ fun u => mem_O
  have h0 := su.trans_ne (pow_pos hn _).ne'
  obtain ⟨K, hK, sp, le, ix⟩ := half H LG hn hμ hS h0 T R
  obtain ⟨K', hK', -, le', ix'⟩ := half H LG hn hμ hS h0 Tᶜ Rᶜ
  rw [compl_compl, compl_compl] at ix'
  have e : ∀ T R, (((UnitIdelesOutside (S : Set (Pl k))).comap (principalIdele₃ k)).map (powMonoidHom n)) ≤
      (IdelePowerConditionSubgroup n S T R ⊓ UnitIdelesOutside S).comap (principalIdele₃ k) := fun T R => by
    rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_comap, powMonoidHom_apply, map_pow]
    exact ⟨mem_CC.2 ⟨fun v _ _ => ⟨_, (map_pow _ _ _).symm⟩, fun w _ => ⟨_, rfl⟩⟩, (UnitIdelesOutside _).pow_mem hz n⟩
  have i : ∀ T R, (IdelePowerConditionSubgroup n S T R).relIndex (UnitIdelesOutside S) ≠ 0 ∧ (IdelePowerConditionSubgroup n S T R).relIndex (UnitIdelesOutside S) ≤ (IdelePowerConditionSubgroup n S T R).index :=
    fun T R => idx_comap _ (CC_idx LP hn T R).1
  refine ⟨K, hK, sp, Subgroup.relIndex_eq_one.1 (arith
    ((congrArg (· * _) (Subgroup.relIndex_mul_index le)).trans (idx_key _ _ _ h3))
    ((congrArg (· * _) (Subgroup.relIndex_mul_index le')).trans (idx_key _ _ _ h3))
    ((Subgroup.relIndex_mul_relIndex _ _ _ (e T R) (Subgroup.comap_mono inf_le_right)).trans su)
    ((Subgroup.relIndex_mul_relIndex _ _ _ (e _ _) (Subgroup.comap_mono inf_le_right)).trans su) ix ix'
    ((Nat.mul_le_mul (i _ _).2 (i _ _).2).trans (CC_mul LP hn)) (i _ _).1 (i _ _).1)⟩
theorem kummerExistence_of_hypotheses (H : Hyp) (LG : T.LocGal) (LP : T.LocPow) (SU : T.SUnitPowerIndex) : T.KummerExistence := fun k _ n hn hμ U ho hp hU => by
  obtain ⟨h1, ⟨S₀, h2⟩, -, h4⟩ := H.os k U ho
  obtain ⟨S, hS, h⟩ := key H LG LP SU hn hμ S₀
  obtain ⟨K, hK, -, le⟩ := h Set.univ Set.univ
  refine ⟨K, hK, le.trans (sup_le hp fun a ha => h4 a (fun v => ?_) fun w => ?_)⟩
  · by_cases hv : v ∈ S
    · obtain ⟨z, e⟩ := (mem_CC.1 ha.1).1 v hv trivial
      rw [← e, powMonoidHom_apply, map_pow]; exact hU _
    · refine h2 _ (isLocalIdeleAt_localIdele _ _).1 (fun w => ?_) fun w hw => (isLocalIdeleAt_localIdele _ _).ne fun e => hv (hS (e ▸ hw))
      by_cases e : w = v
      · subst e; rw [(isLocalIdeleAt_localIdele _ _).self]; exact mem_localUnitGroup_iff_valued.2 (mem_unitIdelesOutside_iff.1 ha.2 w hv)
      · rw [(isLocalIdeleAt_localIdele _ _).ne e]; exact one_mem _
  · obtain ⟨z, e⟩ := (mem_CC.1 ha.1).2 w trivial
    rw [← e, powMonoidHom_apply, map_pow]; exact hU _
theorem second_kummer_of_hypotheses (H : Hyp) (LG : T.LocGal) (LP : T.LocPow) (SU : T.SUnitPowerIndex) : T.KummerExtensionLocalProperties := fun k L _ n hn hμ hL he => by
  have := hL.2.1
  obtain ⟨m, m0, hm⟩ := ram_finite L
  obtain ⟨S₀, h0⟩ := ex_S (K := k) m0
  have unr : ∀ S : Finset (Pl k), S₀ ⊆ S → ∀ v ∉ S, ∀ u ∈ LocalUnitGroup v, atI v u ∈ IdelicNormGroup k L := fun S hS v hv u hu => by
    obtain ⟨P, hP, ho⟩ := exists_over k v
    exact localIdele_mem_idelicNormGroup_of_unramified H hL hP ho (inf_le_left.trans (hm P fun e => hv (hS ((h0 v).2 (ho ▸ (nat_mem_under k P m).2 e)))))
      (.inr hu)
  refine ⟨fun v P hP ho hv => ?_, fun w c hc hw => ?_⟩
  · obtain ⟨S, hS, h⟩ := key H LG LP SU hn hμ (insert v S₀)
    obtain ⟨K, hK, sp, le⟩ := h {v}ᶜ Set.univ
    exact (sp.1 v (hS (Finset.mem_insert_self _ _)) (by simp) P hP ho).trans (gal_le H hK hL (le.trans
      (B_le H hL he (unr S ((Finset.subset_insert _ _).trans hS))
        (fun v' _ e => by obtain rfl : v' = v := by simpa using e
                          exact hv) (by simp))))
  · obtain ⟨S, hS, h⟩ := key H LG LP SU hn hμ S₀
    obtain ⟨K, hK, sp, le⟩ := h Set.univ {w}ᶜ
    exact gal_le H hK hL (le.trans (B_le H hL he (unr S hS) (by simp) (by simpa))) (sp.2 w (by simp) c hc)
end K
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField
noncomputable section
namespace IdelicClassFields
namespace K
variable {k L F : Fld} [NumberField k] {A : Type} [CommGroup A] {χ : Gal k →* A} {ω : IdeleGroup₂ k →* A}
lemma ex_cyc {n : ℕ} (hn : 0 < n) : ∃ θ : G →* (ZMod n)ˣ, ∀ g, θ g = 1 ↔ g ∈ Gal (TC9.cyc n) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  refine ⟨hζ.autToPow ℚ, fun g => ?_⟩
  have e := hζ.autToPow_spec ℚ g
  have e1 : ζ ^ ((1 : (ZMod n)ˣ) : ZMod n).val = ζ := by simpa using hζ.autToPow_spec ℚ 1
  rw [mem_Gal_cyc]
  refine ⟨fun h z hz => ?_, fun h => ?_⟩
  · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← e, h, e1]
  · exact Units.ext (ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (e.trans ((h ζ hζ.pow_eq_one).trans e1.symm))))
omit [NumberField k] in
lemma mu_of {n : ℕ} (h : Gal k ≤ Gal (TC9.cyc n)) : ContainsRootsOfUnity k n := fun z hz =>
  mem_of_fixed fun _ hg => mem_Gal_cyc.1 (h hg) z hz
lemma up_kill [NumberField F] {h : k ≤ F} {n} (hn : T.IsIdelicNorm h n) {v : Pl k} {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (hv : ∀ b, ω (atI v b) = 1) (b) : ω (n (atI (TB9.placeUnderMaximalIdeal₂ F P) b)) = 1 := by
  obtain ⟨a, e, -⟩ := exists_idelicNorm_localIdele_isDeg hn hP ho (w := TB9.placeUnderMaximalIdeal₂ F P) rfl b
  rw [e, hv]
lemma split_p (H : Hyp) (K2 : T.KummerExtensionLocalProperties) {p : ℕ} (hp : p.Prime) (o : HasOpenKernelGalois χ) (hω : IsWeakArtinPair k χ ω) {v : Pl k} {P : Ideal AlgebraicIntegers₂}
    (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) (hv : ∀ b, ω (atI v b) = 1)
    (hD : ∀ g : Gal k, (g : G) ∈ Dec P → χ g ^ p = 1) (g : Gal k) (hg : (g : G) ∈ Dec P) : χ g = 1 := by
  have := Fact.mk hp
  obtain ⟨θ, hθ⟩ := ex_cyc hp.pos
  have o' : HasOpenKernelGalois (θ.comp (Gal k).subtype) := ⟨_, fd_cyc hp.pos, fun g => (hθ g).2⟩
  obtain ⟨E, hE, c⟩ := ((o.comp (powMonoidHom p)).prod o').cut
  have := hE.2.1
  have := nf E
  obtain ⟨n, hn⟩ := H.ni k E hE.1
  obtain ⟨L, hL, c'⟩ := (o.res hE.1).cut
  have sp := (hω.norm H hn).spec H hL c'
  have := (K2 E L p hp.pos (mu_of fun s hs => (hθ s).1 (congrArg Prod.snd ((c ⟨s, Gal_anti hE.1 hs⟩).2 hs))) hL
    fun s hs => (c' (⟨s, hs⟩ ^ p)).1 ((map_pow _ _ _).trans
      (congrArg Prod.fst ((c ⟨s, Gal_anti hE.1 hs⟩).2 hs)))).1 (TB9.placeUnderMaximalIdeal₂ E P) P hP rfl
      fun b => sp.2.1.le (up_kill hn hP ho hv b)
  have m : ((g ^ (p - 1) : Gal k) : G) ∈ Gal E := (c _).1 (Prod.ext (hD _ ((Dec P).pow_mem hg _))
    ((map_pow _ _ _).trans (ZMod.units_pow_card_sub_one_eq_one p _)))
  have e : χ (g ^ (p - 1)) = 1 := (c' ⟨_, m⟩).2 (this ⟨(Dec P).pow_mem hg _, m⟩)
  have e' := hD g hg
  rwa [← Nat.sub_add_cancel hp.pos, pow_succ, ← map_pow, e, one_mul] at e'
lemma split_m (H : Hyp) (K2 : T.KummerExtensionLocalProperties) {v : Pl k} {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (m : ℕ) : m ≠ 0 → ∀ {χ : Gal k →* A} {ω}, HasOpenKernelGalois χ → IsWeakArtinPair k χ ω → (∀ b, ω (atI v b) = 1) →
    (∀ g : Gal k, (g : G) ∈ Dec P → χ g ^ m = 1) → ∀ g : Gal k, (g : G) ∈ Dec P → χ g = 1 := by
  induction m using Nat.recOnMul with
  | zero => simp
  | one => exact fun _ _ _ _ _ _ h => by simpa using h
  | prime p hp => exact fun _ _ _ o hω => split_p H K2 hp o hω hP ho
  | mul a b ha hb => exact fun h χ ω o hω hv hD => ha (left_ne_zero_of_mul h) o hω hv (hb (right_ne_zero_of_mul h)
      (o.comp (powMonoidHom a)) (hω.comp _) (fun b => by simp [hv]) fun g hg => (pow_mul _ _ _).symm.trans (hD g hg))
lemma split_f (H : Hyp) (K2 : T.KummerExtensionLocalProperties) (o : HasOpenKernelGalois χ) (hω : IsWeakArtinPair k χ ω) {v : Pl k} {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (hv : ∀ b, ω (atI v b) = 1) (g : Gal k) (hg : (g : G) ∈ Dec P) : χ g = 1 := by
  obtain ⟨L, hL, c⟩ := o.cut
  have := hL.2.1
  have := finiteIndex_gal L
  have e : χ.ker = (Gal L).subgroupOf (Gal k) := Subgroup.ext c
  exact split_m H K2 hP ho χ.ker.index (e ▸ Subgroup.FiniteIndex.index_ne_zero) o hω hv
    (fun g _ => (map_pow _ _ _).symm.trans (χ.ker.pow_index_mem g)) g hg
omit [NumberField k] in
lemma real_up (h : k ≤ F) {v : {w : InfinitePlace k // w.IsReal}} {c : G} (hc : IsConjAt k v.1 c) (hF : c ∈ Gal F) :
    ∃ w : {w : InfinitePlace F // w.IsReal}, IsConjAt F w.1 c ∧ reBelow h w = v := by
  obtain ⟨φ, h1, h2⟩ := hc
  refine ⟨⟨.mk (φ.comp (algebraMap F Qb)), InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2
    (RingHom.ext fun a => (h2 a).symm.trans (congrArg φ (mem_Gal.1 hF _ a.2))))⟩, ⟨φ, rfl, h2⟩, Subtype.ext ?_⟩
  rw [← h1]; exact InfinitePlace.comap_mk _ _
omit [NumberField k] in
lemma chi_sq (χ : Gal k →* A) {v} {c : Gal k} (hc : IsConjAt k v c) : χ c * χ c = 1 := by
  obtain ⟨φ, -, h⟩ := hc
  have : c * c = 1 := Subtype.ext (AlgEquiv.ext fun z => φ.injective (by simp [h]))
  rw [← map_mul, this, map_one]
omit [NumberField k] in
lemma pow_cut {m : ℕ} (h : k ≤ F) (c : Cut ((powMonoidHom m).comp χ) F) (c' : Cut (res h χ) L) :
    ∀ s ∈ Gal F, s ^ m ∈ Gal L := fun s hs =>
  (c' (⟨s, hs⟩ ^ m)).1 ((map_pow _ _ _).trans ((c ⟨s, Gal_anti h hs⟩).2 hs))
lemma split_r (H : Hyp) (K2 : T.KummerExtensionLocalProperties) (o : HasOpenKernelGalois χ) (hω : IsWeakArtinPair k χ ω) {v} {c : Gal k} (hc : IsConjAt k v.1 c)
    (hv : ω (atR v (-1)) = 1) : χ c = 1 := by
  obtain ⟨E, hE, ce⟩ := (o.comp (powMonoidHom 2)).cut
  have := hE.2.1
  have := nf E
  have m : (c : G) ∈ Gal E := (ce c).1 ((sq _).trans (chi_sq χ hc))
  obtain ⟨w, hw, rfl⟩ := real_up hE.1 hc m
  obtain ⟨n, hn⟩ := H.ni k E hE.1
  obtain ⟨L, hL, c'⟩ := (o.res hE.1).cut
  have sp := (hω.norm H hn).spec H hL c'
  have mu : ContainsRootsOfUnity E 2 := fun z hz => by
    rcases sq_eq_one_iff.1 hz with rfl | rfl
    exacts [one_mem _, neg_mem (one_mem _)]
  have h1 : atR w (-1) ∈ (ω.comp n).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hn.2.2.2.1, hv]
  exact (c' ⟨_, m⟩).2 ((K2 E L 2 two_pos mu hL
    (pow_cut hE.1 ce c')).2 w c hw
      (sp.2.1.le h1))
theorem realGlob (H : Hyp) (K2 : T.KummerExtensionLocalProperties) : T.RealGlob := fun k L _ hL A _ χ ω c a v s hs => by
  have o := Cut.op c hL
  have hω := isArt_w a o
  let q := QuotientGroup.mk' (Subgroup.zpowers (χ s))
  obtain ⟨E, hE, ce⟩ := (o.comp q).cut
  have := hE.2.1
  have := nf E
  obtain ⟨w, -, rfl⟩ := real_up hE.1 hs ((ce s).1 ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)))
  obtain ⟨n, hn⟩ := H.ni k E hE.1
  have h1 := ((hω.comp q).spec H hE ce).2.1.ge (idelicNorm_mem_idelicNormGroup hn (galOver_of_abelian hE) (atR w (-1)))
  rw [hn.2.2.2.1] at h1
  obtain ⟨i, hi⟩ := (QuotientGroup.eq_one_iff _).1 h1
  have h2 : χ s ^ (2 : ℤ) = 1 := (zpow_two _).trans (chi_sq χ hs)
  rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
  · simp only [zpow_mul, h2, one_zpow] at hi
    rw [← hi, split_r H K2 o hω hs hi.symm]
  · simpa only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] using hi.symm
lemma idelicNorm_localIdele_of_le {x y : Pt} (l : x.FieldWithPlaceLe y) {n} (hn : T.IsIdelicNorm l.1 n) {a : x.Kˣ} {b : y.Kˣ} (e : (a : x.K) = x.nm y b) :
    n (atI y.v b) = atI x.v a := idelicNorm_localIdele_eq hn x.max x.ov (l.2 ▸ y.ov) e
lemma comm_mem {Γ : Type} [Group Γ] {D : Subgroup Γ} {a b : Γ} (ha : a ∈ D) (hb : b ∈ D) : a * b * a⁻¹ * b⁻¹ ∈ D :=
  mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
lemma loc_range (H : Hyp) (K2 : T.KummerExtensionLocalProperties) (o : HasOpenKernelGalois χ) (hω : IsWeakArtinPair k χ ω) {v : Pl k} {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) : (ω.comp (atI v)).range = ((Dec P).subgroupOf (Gal k)).map χ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨b, rfl⟩
    let q := QuotientGroup.mk' (((Dec P).subgroupOf (Gal k)).map χ)
    obtain ⟨E, hE, ce⟩ := (o.comp q).cut
    have hD : TC9.loc k P ≤ Gal E := fun g hg =>
      (ce ⟨g, hg.2⟩).1 ((QuotientGroup.eq_one_iff _).2 ⟨⟨g, hg.2⟩, hg.1, rfl⟩)
    exact (QuotientGroup.eq_one_iff _).1 (((hω.comp q).spec H hE ce).2.1.ge
      (localIdele_mem_idelicNormGroup_of_unramified H hE hP ho (inertiaSubgroupOver_le_decomposition.trans hD) (.inl hD)))
  · rintro _ ⟨g, hg, rfl⟩
    let q := QuotientGroup.mk' (ω.comp (atI v)).range
    exact (QuotientGroup.eq_one_iff _).1 (split_f H K2 (o.comp q) (hω.comp q) hP ho
      (fun b => (QuotientGroup.eq_one_iff _).2 ⟨b, rfl⟩) g hg)
lemma eq_of_idx {Γ : Type} [Group Γ] {U V : Subgroup Γ} (h : U ≤ V) (h0 : U.index ≠ 0) (h1 : U.index ≤ V.index) :
    V ≤ U := by
  rw [← Subgroup.relIndex_mul_index h] at h0 h1
  have := Nat.le_of_mul_le_mul_right (h1.trans_eq (one_mul _).symm) (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))
  have := left_ne_zero_of_mul h0
  exact Subgroup.relIndex_eq_one.1 (by omega)
lemma card_map {Γ : Type} [Group Γ] {K D N : Subgroup Γ} (χ : K →* A) (c : ∀ g, χ g = 1 ↔ (g : Γ) ∈ N) :
    Nat.card ((D.subgroupOf K).map χ) = (D ⊓ K ⊓ N).relIndex (D ⊓ K) := by
  rw [← Subgroup.relIndex_ker, show χ.ker = N.subgroupOf K from Subgroup.ext c, Subgroup.inf_relIndex_left,
    ← Subgroup.inf_subgroupOf_right D, Subgroup.relIndex_subgroupOf inf_le_right]
theorem locGlob (H : Hyp) (K2 : T.KummerExtensionLocalProperties) (LN : T.LocalNormSubgroupOpen) (LA : T.LocAb) : T.LocGlob := fun x y l hL A _ χ ω c a => by
  have o := Cut.op c hL
  have hω := isArt_w a o
  have e := loc_range H K2 o hω x.max x.ov
  refine ⟨fun b => ?_, fun z => (SetLike.ext_iff.1 e z).trans
    ⟨fun ⟨g, m, h⟩ => ⟨g, ⟨m, g.2⟩, h⟩, fun ⟨g, m, h⟩ => ⟨g, m.1, h⟩⟩⟩
  have ab : x.IsAbelianLocalExtension y := ⟨l, fun a ha b hb => (ab_D l).ge ⟨comm_mem ha hb, hL.2.2 a ha.2 b hb.2⟩⟩
  obtain ⟨n, hn⟩ := H.ni x.k y.k l.1
  have le : NmS x y ≤ (ω.comp (atI x.v)).ker := (Subgroup.closure_le _).2 fun a ⟨b, h⟩ => by
    have := (hω.spec H hL c).2.1.ge (idelicNorm_mem_idelicNormGroup hn (galOver_of_abelian hL) (atI y.v b))
    rwa [idelicNorm_localIdele_of_le l hn h] at this
  have ix : (ω.comp (atI x.v)).ker.index = y.D.relIndex x.D := by
    rw [Subgroup.index_ker, e, ab_D l]; exact card_map χ c
  have h3 := eq_of_idx le (LA x y ab).2 ((LA x y ab).1.trans ix.ge)
  rw [← (LN x y l).1]
  exact ⟨fun h => h3 h, fun h => le h⟩
end K
end IdelicClassFields
end
end
end ComplementsTheory
