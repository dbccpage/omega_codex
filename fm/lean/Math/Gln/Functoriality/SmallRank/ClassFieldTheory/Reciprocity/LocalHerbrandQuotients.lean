import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HerbrandQuotients
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.FieldTheory.Galois.NormalBasis
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace ClassFieldsTheory.Loc
set_option linter.unusedSectionVars false
variable {M' M M'' : Type} [CommGroup M'] [CommGroup M] [CommGroup M'']
def hq (f g : M →* M) : ℚ := (g.range.relIndex f.ker : ℚ) / f.range.relIndex g.ker
lemma hq_ne {f g : M →* M} : hq f g ≠ 0 ↔ g.range.relIndex f.ker * f.range.relIndex g.ker ≠ 0 := by simp [hq]
lemma herbrandQuotient_mul_of_exact₂ (H : T.HerbrandQuotientMultiplicativity) {i : M' →* M} {p : M →* M''} {f' g' : M' →* M'} {f g : M →* M} {f'' g'' : M'' →* M''}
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
lemma herbrandQuotient_eq_one_of_finite₂ (H : T.HerbrandQuotientMultiplicativity) [Finite M] {f g : M →* M} (h4 : f.comp g = 1) (h5 : g.comp f = 1) : hq f g = 1 := by
  obtain ⟨a, b⟩ := (H M M Unit (MonoidHom.id M) 1 f g f g 1 1 Function.injective_id (fun _ => ⟨1, rfl⟩) (by ext; simp)
    h4 h5 rfl rfl rfl rfl).2.2.2.2 inferInstance
  rw [hq, ← a, div_self (by exact_mod_cast b)]
lemma herbrandQuotient_eq_of_finiteIndex₂ (H : T.HerbrandQuotientMultiplicativity) {i : M' →* M} {f' g' : M' →* M'} {f g : M →* M} (h1 : Function.Injective i)
    [i.range.FiniteIndex] (h4 : f.comp g = 1) (h5 : g.comp f = 1) (h6 : i.comp f' = f.comp i)
    (h7 : i.comp g' = g.comp i) (n' : hq f' g' ≠ 0) : hq f g = hq f' g' := by
  have a : i.range ≤ i.range.comap f := by rintro _ ⟨x, rfl⟩; exact ⟨f' x, DFunLike.congr_fun h6 x⟩
  have b : i.range ≤ i.range.comap g := by rintro _ ⟨x, rfl⟩; exact ⟨g' x, DFunLike.congr_fun h7 x⟩
  have c : hq (QuotientGroup.map _ _ f a) (QuotientGroup.map _ _ g b) = 1 := herbrandQuotient_eq_one_of_finite₂ H
    (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => congrArg QuotientGroup.mk (DFunLike.congr_fun h4 x)))
    (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => congrArg QuotientGroup.mk (DFunLike.congr_fun h5 x)))
  rw [herbrandQuotient_mul_of_exact₂ H h1 (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).symm h4 h5 h6 h7 rfl rfl n'
    (c ▸ one_ne_zero), c, mul_one]
variable {Γ : Type} [Group Γ] [Fintype Γ]
def ff (a : Γ → M →* M) (σ : Γ) : M →* M := a σ / MonoidHom.id M
def gg (a : Γ → M →* M) : M →* M := ∏ τ, a τ
lemma coboundaryHom_apply (a : Γ → M →* M) (σ x) : ff a σ x = a σ x / x := rfl
lemma groupNormHom_apply₂ (a : Γ → M →* M) (x) : gg a x = ∏ τ, a τ x := by simp [gg]
lemma fg {a : Γ → M →* M} (h : ∀ s t x, a (s * t) x = a s (a t x)) (σ) : (ff a σ).comp (gg a) = 1 :=
  MonoidHom.ext fun x => by
    simp only [MonoidHom.comp_apply, coboundaryHom_apply, MonoidHom.one_apply, div_eq_one]
    simp only [groupNormHom_apply₂, map_prod, ← h]
    exact Equiv.prod_comp (Equiv.mulLeft σ) fun t => a t x
lemma gf {a : Γ → M →* M} (h : ∀ s t x, a (s * t) x = a s (a t x)) (σ) : (gg a).comp (ff a σ) = 1 :=
  MonoidHom.ext fun x => by
    simp only [MonoidHom.comp_apply, coboundaryHom_apply, map_div, groupNormHom_apply₂, ← h, MonoidHom.one_apply, div_eq_one]
    exact Equiv.prod_comp (Equiv.mulRight σ) fun t => a t x
lemma comp_coboundaryHom_of_equivariant {a' : Γ → M' →* M'} {a : Γ → M →* M} {i : M' →* M} (h : ∀ s x, i (a' s x) = a s (i x)) (σ) :
    i.comp (ff a' σ) = (ff a σ).comp i := MonoidHom.ext fun x => by simp [coboundaryHom_apply, h]
lemma comp_groupNormHom_of_equivariant {a' : Γ → M' →* M'} {a : Γ → M →* M} {i : M' →* M} (h : ∀ s x, i (a' s x) = a s (i x)) :
    i.comp (gg a') = (gg a).comp i := MonoidHom.ext fun x => by simp [groupNormHom_apply₂, h]
def ind (Γ M : Type) [Group Γ] [CommGroup M] (s : Γ) : (Γ → M) →* (Γ → M) :=
  MonoidHom.mk' (fun c t => c (s⁻¹ * t)) fun _ _ => rfl
lemma herbrandQuotient_induced_eq_one {σ : Γ} (h : ∀ τ, τ ∈ Subgroup.zpowers σ) : hq (ff (ind Γ M) σ) (gg (ind Γ M)) = 1 := by
  have hm : ∀ s t x, ind Γ M (s * t) x = ind Γ M s (ind Γ M t x) := fun s t x => by
    funext u; simp [ind, mul_assoc]
  have g : ∀ c t, gg (ind Γ M) c t = ∏ s, c s := fun c t => by
    rw [groupNormHom_apply₂, Finset.prod_apply]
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
lemma herbrandQuotient_int₂ {n : ℕ} (h : n ≠ 0) : hq (1 : Multiplicative ℤ →* _) (powMonoidHom n) = n ∧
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
end ClassFieldsTheory.Loc
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace ClassFieldsTheory.Loc
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
abbrev OO (v : HeightOneSpectrum (𝓞 K)) : Type := v.adicCompletionIntegers K
def odH (v : HeightOneSpectrum (𝓞 K)) : (FinitePlaceCompletion v)ˣ →* Multiplicative ℤ :=
  MonoidHom.mk' (fun a => .ofAdd (od a)) fun a b => by rw [completion_ord_mul]; rfl
lemma orderHom_surjective : Function.Surjective (odH v) := fun n => by
  obtain ⟨π, h⟩ := ex_pi v
  exact ⟨π ^ n.toAdd, by change Multiplicative.ofAdd (od _) = _; rw [completion_ord_zpow, h, mul_one]; rfl⟩
lemma range_localUnits_eq_ker_orderHom : (CompletionUnits v).subtype.range = (odH v).ker := by rw [Subgroup.range_subtype]; rfl
lemma dvd_iff {a b : OO v} : a ∣ b ↔ Valued.v (b : FinitePlaceCompletion v) ≤ Valued.v (a : FinitePlaceCompletion v) :=
  (HeightOneSpectrum.adicCompletionIntegers.integers K v).dvd_iff_le
lemma card_span (a : OO v) (m : (FinitePlaceCompletion v)ˣ) (e : (m : FinitePlaceCompletion v) = a) :
    (Ideal.span {a}).toAddSubgroup.index = Ideal.absNorm v.asIdeal ^ (od m).toNat := by
  obtain ⟨π, h⟩ := ex_pi v
  have hπ := completion_ord_eq_iff.1 h
  let p : OO v := ⟨π, L.ord_nonneg_iff₂.1 (by omega)⟩
  have h1 : IsLocalRing.maximalIdeal (OO v) = Ideal.span {p} := Ideal.ext fun x => by
    rw [Ideal.mem_span_singleton, dvd_iff]
    refine (Valuation.mem_maximalIdeal_iff _ _).trans ?_
    change _ ↔ _ ≤ Valued.v (π : FinitePlaceCompletion v)
    rw [hπ, ← WithZero.lt_mul_exp_iff_le exp_ne_zero, ← exp_add]; rfl
  have h0 : 0 ≤ od m := L.ord_nonneg_iff₂.2 (e ▸ a.2)
  have h2 : Valued.v ((p ^ (od m).toNat : OO v) : FinitePlaceCompletion v) = Valued.v (a : FinitePlaceCompletion v) := by
    change Valued.v ((π : FinitePlaceCompletion v) ^ _) = _
    rw [map_pow, hπ, ← e, completion_valued_eq_exp_neg_ord₂, ← WithZero.exp_nsmul]; simp [h0]
  have h3 : Ideal.span {a} = IsLocalRing.maximalIdeal (OO v) ^ (od m).toNat := by
    rw [h1, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
    exact associated_of_dvd_dvd (dvd_iff.2 h2.le) (dvd_iff.2 h2.ge)
  rw [h3, ← card_res v]
  exact cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field _)
lemma ex_small (v : HeightOneSpectrum (𝓞 K)) (N : ℤ) : ∃ a : (FinitePlaceCompletion v)ˣ, Valued.v (a : FinitePlaceCompletion v) = exp N := by
  obtain ⟨π, h⟩ := ex_pi v
  exact ⟨π ^ (-N), by rw [completion_valued_eq_exp_neg_ord₂, completion_ord_zpow, h]; simp⟩
lemma herbrandQuotient_powMonoidHom_localUnits₂ (H : T.HerbrandQuotientMultiplicativity) {n : ℕ} {m : (FinitePlaceCompletion v)ˣ} (e : (m : FinitePlaceCompletion v) = n) :
    hq (powMonoidHom n : CompletionUnits v →* _) 1 = ((Ideal.absNorm v.asIdeal ^ (od m).toNat : ℕ) : ℚ)⁻¹ := by
  have : CharZero (FinitePlaceCompletion v) := algebraRat.charZero _
  have n0 : n ≠ 0 := by rintro rfl; simp at e
  obtain ⟨N, E, -, h⟩ := exp_lat v
  obtain ⟨a, ha⟩ := ex_small v N
  obtain ⟨i, i1, i2, -⟩ := h (Multiplicative (OO v)) (fun c => a * (c.toAdd : FinitePlaceCompletion v)) (fun b c => by simp [mul_add])
    (fun b c e => Subtype.ext (mul_left_cancel₀ a.ne_zero e))
    (fun c => by rw [map_mul, ha]; exact mul_le_of_le_one_right' c.toAdd.2)
    (mem_of_superset ((open_le v N).mem_nhds (by simp)) fun x hx => ⟨.ofAdd ⟨x / a, show Valued.v (x / a) ≤ 1 by
      rw [map_div₀, ha]; exact div_le_one_of_le₀ hx zero_le⟩, mul_div_cancel₀ _ a.ne_zero⟩)
  have k : (powMonoidHom n : Multiplicative (OO v) →* _).ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).2 fun b c e => by
    have : (n : FinitePlaceCompletion v) * b.toAdd = n * c.toAdd := by
      simpa using congrArg (fun t : Multiplicative (OO v) => (t.toAdd : FinitePlaceCompletion v)) e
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
  rw [herbrandQuotient_eq_of_finiteIndex₂ H i1 (by ext; simp) (by ext; simp) (f' := powMonoidHom n) (g' := 1) (by ext; simp) (by ext; simp)
    (by rw [c]; positivity), c]
end ClassFieldsTheory.Loc
namespace ClassFieldsTheory
open Loc
theorem locPow (H : T.HerbrandQuotientMultiplicativity) : T.LocPow := fun k _ _ v n m e => by
  have n0 : n ≠ 0 := by rintro rfl; simp at e
  have q0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h := herbrandQuotient_mul_of_exact₂ H (CompletionUnits v).subtype_injective orderHom_surjective range_localUnits_eq_ker_orderHom (f := powMonoidHom n) (g := 1)
    (f' := powMonoidHom n) (g' := 1) (f'' := powMonoidHom n) (g'' := 1) (by ext; simp) (by ext; simp)
    (by ext; simp) (by ext; simp) (by ext; simp) (by ext; simp) (by rw [herbrandQuotient_powMonoidHom_localUnits₂ H e]; positivity)
    (by rw [(herbrandQuotient_int₂ n0).2]; positivity)
  rw [herbrandQuotient_powMonoidHom_localUnits₂ H e, (herbrandQuotient_int₂ n0).2] at h
  have c : Nat.card {z : FinitePlaceCompletion v // z ^ n = 1} = Nat.card (powMonoidHom n : (FinitePlaceCompletion v)ˣ →* _).ker :=
    Nat.card_congr (Equiv.ofBijective (fun z : (powMonoidHom n : (FinitePlaceCompletion v)ˣ →* _).ker =>
      (⟨z.1, congrArg Units.val z.2⟩ : {z : FinitePlaceCompletion v // z ^ n = 1})) ⟨fun a b e =>
        Subtype.ext (Units.ext (congrArg Subtype.val e)), fun z => ⟨⟨Units.mk0 z (fun e => by
          simpa [e, n0] using z.2), Units.ext (by simpa using z.2)⟩, rfl⟩⟩).symm
  have h0 := hq_ne.1 (h.trans_ne (by positivity))
  simp only [hq, MonoidHom.range_one, MonoidHom.ker_one, Subgroup.relIndex_top_right,
    Subgroup.relIndex_bot_left, ← c] at h h0
  have h1 := (mul_ne_zero_iff.1 h0).2
  field_simp at h
  have : ((powMonoidHom n : (FinitePlaceCompletion v)ˣ →* _).range.index : ℚ) =
    n * Nat.card {z : FinitePlaceCompletion v // z ^ n = 1} * (Ideal.absNorm v.asIdeal ^ (od m).toNat : ℕ) := by linarith
  exact_mod_cast this
end ClassFieldsTheory
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace ClassFieldsTheory.Loc
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} [Algebra (FinitePlaceCompletion v) (FinitePlaceCompletion w)]
def aU (τ : FinitePlaceCompletion w ≃ₐ[FinitePlaceCompletion v] FinitePlaceCompletion w) : (FinitePlaceCompletion w)ˣ →* (FinitePlaceCompletion w)ˣ := Units.map (τ : FinitePlaceCompletion w →* FinitePlaceCompletion w)
def aO (iso : ∀ (τ : FinitePlaceCompletion w ≃ₐ[FinitePlaceCompletion v] FinitePlaceCompletion w) b, Valued.v (τ b) = Valued.v b) (τ : FinitePlaceCompletion w ≃ₐ[FinitePlaceCompletion v] FinitePlaceCompletion w) : CompletionUnits w →* CompletionUnits w :=
  ((aU τ).comp (CompletionUnits w).subtype).codRestrict _ fun a => mem_completionUnits_iff_valued.2 ((iso τ _).trans (mem_completionUnits_iff_valued.1 a.2))
variable [ContinuousSMul (FinitePlaceCompletion v) (FinitePlaceCompletion w)] [FiniteDimensional (FinitePlaceCompletion v) (FinitePlaceCompletion w)] [IsGalois (FinitePlaceCompletion v) (FinitePlaceCompletion w)]
lemma herbrandQuotient_localUnits_eq_one₂ (H : T.HerbrandQuotientMultiplicativity) (iso) {σ : FinitePlaceCompletion w ≃ₐ[FinitePlaceCompletion v] FinitePlaceCompletion w} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) :
    hq (ff (aO iso) σ) (gg (aO iso)) = 1 := by
  let _ : NontriviallyNormedField (FinitePlaceCompletion v) := Valued.toNontriviallyNormedField _ _
  obtain ⟨N, E, hE, h⟩ := exp_lat w
  let β := IsGalois.normalBasis (FinitePlaceCompletion v) (FinitePlaceCompletion w)
  let T := β.equivFunL.symm
  obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1 (T.continuous.continuousAt.preimage_mem_nhds (x := 0)
    ((open_le w N).mem_nhds (by simp)))
  obtain ⟨M, hM⟩ := small v (Metric.ball_mem_nhds 0 e0)
  obtain ⟨a, ha⟩ := ex_small v M
  let j : ((FinitePlaceCompletion w ≃ₐ[FinitePlaceCompletion v] FinitePlaceCompletion w) → Multiplicative (OO v)) → FinitePlaceCompletion w := fun c => T fun τ => a * ((c τ).toAdd : FinitePlaceCompletion v)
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
    change _ = s ((i c : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)
    rw [i3, i3]
    refine Eq.symm ((hE s.toRingEquiv.toRingHom s.toLinearMap.continuous_of_finiteDimensional _ (jv c)).trans
      (congrArg E ?_))
    change s (β.equivFun.symm _) = β.equivFun.symm _
    rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum, eq_comm,
      ← Equiv.sum_comp (Equiv.mulLeft s)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul s, s.commutes, IsGalois.normalBasis_apply τ, IsGalois.normalBasis_apply (Equiv.mulLeft s τ)]
    simp [ind]))
  rw [herbrandQuotient_eq_of_finiteIndex₂ H i1 (fg (fun _ _ _ => rfl) σ) (gf (fun _ _ _ => rfl) σ) (comp_coboundaryHom_of_equivariant cm σ) (comp_groupNormHom_of_equivariant cm)
    (by rw [herbrandQuotient_induced_eq_one hσ]; simp), herbrandQuotient_induced_eq_one hσ]
lemma cyc_idx (H : T.HerbrandQuotientMultiplicativity) (iso : ∀ (τ : FinitePlaceCompletion w ≃ₐ[FinitePlaceCompletion v] FinitePlaceCompletion w) b, Valued.v (τ b) = Valued.v b)
    {σ : FinitePlaceCompletion w ≃ₐ[FinitePlaceCompletion v] FinitePlaceCompletion w} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) :
    (Units.map (Algebra.norm (FinitePlaceCompletion v) : FinitePlaceCompletion w →* FinitePlaceCompletion v)).range.index = Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w) := by
  have n0 := (Module.finrank_pos (R := FinitePlaceCompletion v) (M := FinitePlaceCompletion w)).ne'
  have o : ∀ (τ : FinitePlaceCompletion w ≃ₐ[FinitePlaceCompletion v] FinitePlaceCompletion w) a, odH w (aU τ a) = odH w a := fun τ a =>
    congrArg (fun t => Multiplicative.ofAdd (-log t)) (iso τ a)
  have h := herbrandQuotient_mul_of_exact₂ H (CompletionUnits w).subtype_injective orderHom_surjective range_localUnits_eq_ker_orderHom (f := ff aU σ) (g := gg (aU (v := v)))
    (f' := ff (aO iso) σ) (g' := gg (aO iso)) (f'' := 1) (g'' := powMonoidHom (Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w)))
    (fg (fun _ _ _ => rfl) σ) (gf (fun _ _ _ => rfl) σ) (comp_coboundaryHom_of_equivariant (by intros; rfl) σ) (comp_groupNormHom_of_equivariant (by intros; rfl))
    (MonoidHom.ext fun a => by simp [coboundaryHom_apply, o])
    (MonoidHom.ext fun a => by simp [groupNormHom_apply₂, o, ← IsGalois.card_aut_eq_finrank])
    (by rw [herbrandQuotient_localUnits_eq_one₂ H iso hσ]; simp) (by rw [(herbrandQuotient_int₂ n0).1]; positivity)
  rw [herbrandQuotient_localUnits_eq_one₂ H iso hσ, (herbrandQuotient_int₂ n0).1, one_mul] at h
  let u : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion w)ˣ := Units.map (algebraMap (FinitePlaceCompletion v) (FinitePlaceCompletion w)).toMonoidHom
  have ui : Function.Injective u := Units.map_injective (algebraMap (FinitePlaceCompletion v) (FinitePlaceCompletion w)).injective
  have g : ∀ a, gg (aU (v := v)) a = u (Units.map (Algebra.norm (FinitePlaceCompletion v) : FinitePlaceCompletion w →* FinitePlaceCompletion v) a) := fun a =>
    Units.ext (by simp [groupNormHom_apply₂, u, aU, Algebra.norm_eq_prod_automorphisms])
  have : IsCyclic (FinitePlaceCompletion w ≃ₐ[FinitePlaceCompletion v] FinitePlaceCompletion w) := ⟨σ, hσ⟩
  have b : (gg (aU (v := v))).ker ≤ (ff aU σ).range := fun a ha => by
    have h1 := ui ((g a).symm.trans (ha.trans (map_one u).symm))
    obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ (congrArg Units.val h1)
    exact ⟨y⁻¹, Units.ext (by simp [coboundaryHom_apply, aU, ← hy, div_eq_mul_inv, mul_comm])⟩
  have a1 : (ff aU σ).ker = (⊤ : Subgroup _).map u := Subgroup.ext fun a => ⟨fun ha => by
      have h1 : σ a = a := congrArg Units.val (div_eq_one.1 ha)
      obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := FinitePlaceCompletion v) (a : FinitePlaceCompletion w)).2 fun τ =>
        (Subgroup.zpowers_le.2 h1 : _ ≤ MulAction.stabilizer _ (a : FinitePlaceCompletion w)) (hσ τ)
      exact ⟨Units.mk0 x (by rintro rfl; exact a.ne_zero (by simpa using hx.symm)), trivial, Units.ext hx⟩,
    fun ⟨x, _, e⟩ => div_eq_one.2 (e ▸ Units.ext (σ.commutes x))⟩
  have a2 : (gg (aU (v := v))).range = (Units.map (Algebra.norm (FinitePlaceCompletion v) : FinitePlaceCompletion w →* FinitePlaceCompletion v)).range.map u := by
    rw [MonoidHom.map_range]; exact congrArg _ (MonoidHom.ext g)
  rw [hq, Subgroup.relIndex_eq_one.2 b, a1, a2, Subgroup.relIndex_map_map_of_injective _ _ ui,
    Subgroup.relIndex_top_right] at h
  simpa using h
end ClassFieldsTheory.Loc
namespace ClassFieldsTheory
open Loc
theorem locCyc (H : T.HerbrandQuotientMultiplicativity) : T.LocCyc := fun x y h hc => by
  obtain ⟨s, hs, hc⟩ := hc
  obtain ⟨f, hf⟩ := (ext x y h.1).exists
  obtain ⟨g, r, rs, rk, rv, -⟩ := locGal x y h.1 (fun _ a _ b => L.ab_conj h a b) f hf
  have e := (isExt_iff h.1.1).1 hf
  let _ := f.toAlgebra
  have := e.smul
  have := e.fin
  rw [localNormSubgroup_eq_range₂ h.1 (n := Units.map (Algebra.norm x.K)) fun b => (localNorm_eq₂ h.1.1 e b).symm, ← locDeg h.1 hf]
  refine cyc_idx (v := x.v) (w := y.v) H (fun τ => by obtain ⟨g, rfl⟩ := rs τ; exact rv g) (σ := r ⟨s, hs⟩) fun τ => ?_
  obtain ⟨g, rfl⟩ := rs τ
  obtain ⟨n, hn⟩ := hc g g.2
  have := (rk (((⟨s, hs⟩ : x.D) ^ n)⁻¹ * g)).2 (by simpa using hn)
  rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at this
  exact ⟨n, this⟩
end ClassFieldsTheory
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace ClassFieldsTheory.Loc
variable {x y z : Pt}
lemma unr_ab (h : x.IsLocalExtension y) (hI : LocalInertiaGroup x.k x.P ≤ y.D) : x.Ab y := ⟨h, fun a ha b hb => by
  obtain ⟨M, hM, le, nm⟩ := exists_normal y.k
  have : (Gal M).Normal := ⟨fun x hx g => nm g x hx⟩
  obtain ⟨u, hu, h1⟩ := exists_mem_weilGroup_inv_mul_mem_gal M ha
  obtain ⟨v, hv, h2⟩ := exists_mem_weilGroup_inv_mul_mem_gal M hb
  have h3 : u * v * u⁻¹ * v⁻¹ ∈ LocalInertiaGroup x.k x.P := isDeg_zero.1 (by
    simpa using (((isDeg_deg hu).mul (isDeg_deg hv)).mul (isDeg_deg hu).inv).mul (isDeg_deg hv).inv)
  rw [ab_D h]
  exact Subgroup.mem_inf.2 ⟨(ab_self x).2 a ha b hb, (mul_mem_cancel_left (inv_mem (loc_Gal (hI h3)))).1 (Gal_anti le (comm_mod h1 h2))⟩⟩
lemma unr_cyc (h : x.IsLocalExtension y) (hI : LocalInertiaGroup x.k x.P ≤ y.D) : IsCyclicQuotient₂ x.D y.D := by
  obtain ⟨φ, hφ⟩ := ex_frob x.k x.P
  refine ⟨φ, frob_loc hφ, fun g hg => ?_⟩
  obtain ⟨u, hu, h1⟩ := exists_mem_weilGroup_inv_mul_mem_gal y.k hg
  have h2 : u⁻¹ * g ∈ y.D := by rw [ab_D h]; exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (weilGroup_le_loc hu)) hg, h1⟩
  exact ⟨_, by simpa [mul_assoc] using mul_mem (hI (frob_dec hφ hu)) h2⟩
lemma ab_ind (H : T.HerbrandQuotientMultiplicativity) (x : Pt) (n : ℕ) : ∀ y, x.Ab y → y.D.relIndex x.D = n →
    (NmS x y).index ≤ n ∧ (NmS x y).index ≠ 0 := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro y h e
  by_cases hx : x.D ≤ y.D
  · have : NmS x y = ⊤ := SetLike.coe_injective
      ((coe_localNormSubgroup₂ h.1).trans (localNorms_eq_univ h.1 (le_antisymm (L.D_le h.1) hx)))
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
  obtain ⟨n1, h1⟩ := exists_localNorm_hom hz
  obtain ⟨n2, h2⟩ := exists_localNorm_hom t2
  have e1 : NmS x y = (NmS z t).map n1 := by
    rw [localNormSubgroup_eq_range₂ t2 h2, MonoidHom.map_range, ← localNormSubgroup_eq_range₂ (le_tr hz t2) (n := n1.comp n2) fun b => by
      rw [MonoidHom.comp_apply, h1, h2, L.localNorm_trans₂ hz t2]]
    apply SetLike.coe_injective
    rw [coe_localNormSubgroup₂ h.1, coe_localNormSubgroup₂ (le_tr hz t2)]
    exact (localNorms_mono (le_tr hz t2) h.1 t3.ge).antisymm (localNorms_mono h.1 (le_tr hz t2) t3.le)
  have d := Subgroup.index_dvd_of_le (le_sup_left : NmS z t ≤ NmS z t ⊔ n1.ker)
  rw [c, t3] at d
  rw [e1, Subgroup.index_map, ← localNormSubgroup_eq_range₂ hz h1, ← e, ← m]
  exact ⟨Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero m2.1) d) i1,
    mul_ne_zero (ne_zero_of_dvd_ne_zero m2.1 d) i2⟩
end ClassFieldsTheory.Loc
namespace ClassFieldsTheory
open Loc
theorem locAb (H : T.HerbrandQuotientMultiplicativity) : T.LocAb := fun x y h => ab_ind H x _ y h rfl
theorem locUnr (H : T.HerbrandQuotientMultiplicativity) : T.LocUnr := fun x y h hI u hu => by
  have c := locCyc H x y (unr_ab h hI) (unr_cyc h hI)
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ h.1 x.P
  rw [L.relIndex_eq_inertia_relIndex_mul h f0 hf, Subgroup.relIndex_eq_one.2 (show LocalInertiaGroup x.k x.P ≤ LocalInertiaGroup y.k x.P from fun g hg => ⟨hg.1, (hI hg).2⟩), one_mul] at c
  let V := (AddSubgroup.zmultiples (f : ℤ)).toSubgroup.comap (odH x.v)
  have i : V.index = f := by
    rw [Subgroup.index_comap_of_surjective _ orderHom_surjective, AddSubgroup.index_toSubgroup, Int.index_zmultiples,
      Int.natAbs_natCast]
  have l : NmS x y ≤ V := (Subgroup.closure_le _).2 fun a ⟨b, e⟩ =>
    ⟨od b, by change _ = od a; rw [L.ord_localNorm h f0 hf e]; simp [mul_comm]⟩
  have m := Subgroup.relIndex_mul_index l
  rw [c, i, mul_eq_right₀ f0.ne', Subgroup.relIndex_eq_one] at m
  rw [← coe_localNormSubgroup₂ h]
  exact m ⟨0, by change _ = od u; rw [mem_completionUnits_iff_ord.1 hu]; simp⟩
end ClassFieldsTheory
end
end
