import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Spanning
import Gln.AnabelianGeometry.CoveringTowers.Exact.Translation.Transvection

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Translation

open First

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L]

section Complex

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T] [Algebra (Reduced p T) L]
  [IsFractionRing (Reduced p T) L] {K : Crowell p T} (P : K.Fibre (genericPoint p T L))

local notation "φ" => genericPoint p T L

omit [IsFree p T] in
theorem exists_map_eq_smul (v : Fin (K.rank - 2) → L) : ∃ d m, φ d ≠ 0 ∧ P.map m = φ d • v := by
  induction (P.span_eq_top.ge trivial : v ∈ _) using Submodule.span_induction with
  | mem _ h => obtain ⟨m, rfl⟩ := h; exact ⟨1, m, by simp⟩
  | zero => exact ⟨1, 0, by simp⟩
  | add v v' _ _ h h' =>
    obtain ⟨⟨d, m, hd, e⟩, d', m', hd', e'⟩ := And.intro h h'
    exact ⟨d * d', d' • m + d • m', by simp [hd, hd'], by simp [e, e']; module⟩
  | smul z v _ h =>
    obtain ⟨⟨d, m, hd, e⟩, d', a, hd', e'⟩ := And.intro h (exists_genericPoint_mul p T z)
    exact ⟨d * d', a • m, by simp [hd, hd'], by simp [e, ← e']; module⟩

omit [IsFree p T] [IsFractionRing (Reduced p T) L] in
theorem exists_dual_map (l : Module.Dual (Iwasawa p T) K.module) :
    ∃ f : Module.Dual L (Fin (K.rank - 2) → L), ∀ v, φ (l v) = f (P.map v) :=
  P.exists_lift ((φ).toSemilinearMap.comp l)

omit [IsFree p T] in
theorem map_eq_zero_iff_nsmul {m : K.module} : P.map m = 0 ↔ ∃ w : K.module, m = p • w := by
  simp only [← Nat.cast_smul_eq_nsmul (Iwasawa p T)]
  refine ⟨fun h => K.exists_eq_smul_of_dvd fun l => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_dual_map P l
    exact genericPoint_eq_zero.1 ((hf m).trans (by simp [h]))
  · rintro ⟨w, rfl⟩
    rw [map_smulₛₗ, genericPoint_eq_zero.2 dvd_rfl, zero_smul]

omit [IsFree p T] in
theorem exists_extension {q : ℕ} (hq : q ≠ 0) (f : K.module →+ Fin (K.rank - 2) → L)
    (hf : ∀ (a : Iwasawa p T) m, f (a ^ q • m) = φ a ^ q • f m) :
    ∃ D : Module.End ℤ (Fin (K.rank - 2) → L), (∀ m, D (P.map m) = f m) ∧
      ∀ (a : L) v, D (a ^ q • v) = a ^ q • D v := by
  have congr {m m'} (h : P.map m = P.map m') : f m = f m' := by
    obtain ⟨w, hw⟩ := (map_eq_zero_iff_nsmul P (m := m - m')).1 (by simp [h])
    rw [← sub_eq_zero, ← map_sub, hw, map_nsmul, ← Nat.cast_smul_eq_nsmul L, ← map_natCast φ,
      genericPoint_eq_zero.2 dvd_rfl, zero_smul]
  have H (v) : ∃ d m, φ d ≠ 0 ∧ P.map m = φ d ^ q • v := by
    obtain ⟨d, m, hd, e⟩ := exists_map_eq_smul P v
    exact ⟨d, d ^ (q - 1) • m, hd, by simp [e, smul_smul, pow_sub_one_mul hq]⟩
  choose d m hd hm using H
  obtain ⟨D, hD⟩ : ∃ D : _ → Fin (K.rank - 2) → L, ∀ v, f (m v) = φ (d v) ^ q • D v :=
    ⟨fun v => (φ (d v) ^ q)⁻¹ • f (m v), fun v => (smul_inv_smul₀ (pow_ne_zero _ (hd v)) _).symm⟩
  have key {v w} (c n) (hc : φ c ≠ 0) (e : P.map n = φ c ^ q • v) (e' : f n = φ c ^ q • w) : D v = w := by
    have : f (c ^ q • m v) = f (d v ^ q • n) := congr (by simp [hm, e]; module)
    rwa [hf, hf, hD, e', smul_comm, smul_right_inj (pow_ne_zero _ (hd v)),
      smul_right_inj (pow_ne_zero _ hc)] at this
  refine ⟨(AddMonoidHom.mk' D fun v w => ?_).toIntLinearMap, fun n => key 1 n (by simp) (by simp) (by simp),
    fun z v => ?_⟩
  · exact key (d v * d w) (d w ^ q • m v + d v ^ q • m w) (by simp [hd]) (by simp [hm]; module)
      (by simp [hf, hD]; module)
  · obtain ⟨c, a, hc, e⟩ := exists_genericPoint_mul p T z
    exact key (w := z ^ q • D v) (c * d v) (a ^ q • m v) (by simp [hc, hd]) (by simp [hm, ← e]; module)
      (by simp [hf, hD, ← e]; module)

variable [IsTopologicalGroup T]

variable (p T L) in
theorem exists_involution : ∃ ι : L →+* L, (∀ a, φ (Iwasawa.map p (.inv T) a) = ι (φ a)) ∧
    (∀ z, ι (ι z) = z) ∧ HasDenominators ι (φ).range := by
  have hσ (a : Iwasawa p T) : Iwasawa.map p (.inv T) (Iwasawa.map p (.inv T) a) = a := by
    rw [Iwasawa.map_map, show (ContinuousMonoidHom.inv T).comp (.inv T) = .id T from
      DFunLike.ext _ _ inv_inv, Iwasawa.map_id]
    rfl
  let σ : Reduced p T →+* Reduced p T := Ideal.quotientMap _ (Iwasawa.map p (.inv T)).toRingHom
    ((Ideal.span_singleton_le_iff_mem _).2 (by simp))
  have : Function.Involutive σ := Ideal.Quotient.mk_surjective.forall.2 fun a => congrArg (reduce p T) (hσ a)
  obtain ⟨ι, hι⟩ : ∃ ι : L →+* L, ∀ a, φ (Iwasawa.map p (.inv T) a) = ι (φ a) :=
    ⟨IsFractionRing.map this.injective, fun a => (IsLocalization.map_eq (g := σ) _ (reduce p T a)).symm⟩
  have hιι (z) : ι (ι z) = z := by
    obtain ⟨d, a, hd, e⟩ := exists_genericPoint_mul p T z
    have := congrArg (fun x => ι (ι x)) e
    simp only [map_mul, ← hι, hσ] at this
    exact mul_left_cancel₀ hd (this.trans e.symm)
  refine ⟨ι, hι, hιι, fun _ ⟨a, e⟩ => ⟨_, e ▸ hι a⟩, fun z => ?_⟩
  obtain ⟨d, a, hd, e⟩ := exists_genericPoint_mul p T z
  exact ⟨ι (φ d) * φ d, mul_mem ⟨_, hι d⟩ ⟨d, rfl⟩, by simpa, by simp [hιι, mul_comm],
    mul_assoc _ _ z ▸ mul_mem ⟨_, hι d⟩ ⟨a, e.symm⟩⟩

variable {ι : L →+* L} (hι : ∀ a, genericPoint p T L (Iwasawa.map p (.inv T) a) = ι (genericPoint p T L a))
  (hιι : ∀ z, ι (ι z) = z) {B : K.module →+ K.module →+ Iwasawa p T}

omit [IsFree p T]

include hι hιι in
theorem exists_imaginary (h₂ : (2 : L) ≠ 0) {x : T} (hx : ¬(p : Iwasawa p T) ∣ Iwasawa.of p x - 1) :
    ∃ w ≠ 0, ι w = -w := by
  have h₁ : φ (Iwasawa.of p x) * ι (φ (Iwasawa.of p x)) = 1 := by
    rw [← hι, Iwasawa.map_of, ← map_mul, ← map_mul]
    simp
  refine ⟨φ (Iwasawa.of p x) - ι (φ (Iwasawa.of p x)), fun e => h₂ ?_, by simp [hιι]⟩
  have : φ (Iwasawa.of p x + 1) = 0 := mul_left_cancel₀ (mt genericPoint_eq_zero.1 hx) (by
    simp only [map_add, map_sub, map_one]
    linear_combination h₁ + φ (Iwasawa.of p x) * e)
  rw [← map_ofNat φ 2, genericPoint_eq_zero]
  simpa [one_add_one_eq_two, map_ofNat] using map_dvd (algebraMap ℤ_[p] (Iwasawa p T))
    (map_dvd (Iwasawa.augmentation p T) (genericPoint_eq_zero.1 this))

include hι hιι in
theorem exists_form (hB : ∀ (a : Iwasawa p T) v w, B (a • v) w = a * B v w)
    (skew : ∀ v w, B w v = -Iwasawa.map p (.inv T) (B v w)) :
    ∃ β : (Fin (K.rank - 2) → L) →ₗ[L] (Fin (K.rank - 2) → L) →ₛₗ[ι] L,
      (∀ v w, φ (B v w) = β (P.map v) (P.map w)) ∧ ∀ v w, β w v = -ι (β v w) := by
  have hl (v) : ∃ l : (Fin (K.rank - 2) → L) →ₛₗ[ι] L, ∀ w, l (P.map w) = φ (B v w) := by
    obtain ⟨f, hf⟩ := exists_dual_map P ⟨(B.flip v).toAddHom, fun a w => hB a w v⟩
    refine ⟨-ι.toSemilinearMap.comp f, fun w => ?_⟩
    rw [skew w v, map_neg, hι]
    exact congrArg (-ι ·) (hf w).symm
  choose l hl using hl
  let l' : K.module →ₛₗ[φ] (Fin (K.rank - 2) → L) →ₛₗ[ι] L :=
    { toFun := l
      map_add' _ _ := LinearMap.ext_on_range P.span_eq_top fun _ => by simp [hl]
      map_smul' _ _ := LinearMap.ext_on_range P.span_eq_top fun _ => by simp [hl, hB] }
  obtain ⟨β, hβ⟩ := P.exists_lift l'
  replace hβ (v w) : φ (B v w) = β (P.map v) (P.map w) := by rw [← hβ, ← hl]; rfl
  refine ⟨β, hβ, fun v w => ?_⟩
  obtain ⟨d, m, hd, e⟩ := exists_map_eq_smul P v
  obtain ⟨d', m', hd', e'⟩ := exists_map_eq_smul P w
  have := congrArg φ (skew m m')
  simp [hι, hβ, e, e', hιι] at this
  exact mul_left_cancel₀ (mul_ne_zero ((map_ne_zero ι).2 hd) hd') (by linear_combination this)

omit [IsTopologicalGroup T]

include hιι in
theorem exists_form_eq (hB : ∀ l : Module.Dual (Iwasawa p T) K.module, ∃ w, ∀ v, B v w = l v)
    {β : (Fin (K.rank - 2) → L) →ₗ[L] (Fin (K.rank - 2) → L) →ₛₗ[ι] L}
    (hβ : ∀ v w, φ (B v w) = β (P.map v) (P.map w)) (f : Module.Dual L (Fin (K.rank - 2) → L)) :
    ∃ w, ∀ v, β v w = f v := by
  have : RingHomSurjective ι := ⟨fun z => ⟨_, hιι z⟩⟩
  suffices LinearMap.range β.flip = ⊤ by
    obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 this f
    exact ⟨w, fun _ => rfl⟩
  refine (Submodule.span_eq _).symm.trans (Submodule.span_eq_top_of_ne_zero fun v hv => ?_)
  by_contra! hn
  obtain ⟨d, m, hd, e⟩ := exists_map_eq_smul P v
  obtain ⟨w, rfl⟩ := K.exists_eq_smul_of_dvd (a := p) (v := m) fun l => by
    obtain ⟨w, hw⟩ := hB l
    rw [← hw, ← genericPoint_eq_zero (L := L), hβ, e]
    simpa [hd] using hn _ ⟨P.map w, rfl⟩
  exact smul_ne_zero hd hv (e ▸ (map_eq_zero_iff_nsmul P).2 ⟨w, Nat.cast_smul_eq_nsmul ..⟩)

theorem linearIndependent_map {u : Fin 2 → K.module} (h : ∀ (a : Fin 2 → Iwasawa p T) (w : K.module),
    ∑ i, a i • u i = p • w → ∀ i, (p : Iwasawa p T) ∣ a i) :
    LinearIndependent L ![P.map (u 0), P.map (u 1)] := by
  refine LinearIndependent.pair_iff.2 fun z z' hz => ?_
  obtain ⟨d, a, hd, e⟩ := exists_genericPoint_mul p T z
  obtain ⟨d', a', hd', e'⟩ := exists_genericPoint_mul p T z'
  obtain ⟨w, hw⟩ := (map_eq_zero_iff_nsmul P (m := ∑ i, ![d' * a, d * a'] i • u i)).1 (by
    simp [← e, ← e']
    linear_combination (norm := module) (φ d * φ d') • hz)
  simpa [← genericPoint_eq_zero (L := L), ← e, ← e', hd, hd'] using h _ w hw

end Complex

variable {g : ℕ} {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {Φ : Extension (SurfaceGroup p g) G}
  [Algebra (Reduced p (Layer Φ.kernel)) L] [IsFractionRing (Reduced p (Layer Φ.kernel)) L] {M : Model Φ}

local notation "φ" => genericPoint p (Layer (Extension.kernel Φ)) L

theorem exists_isUnitarySpace (hp : p ≠ 2) (B : M.Pairing ρ) (P : M.complex.Fibre φ) {ι : L →+* L}
    (hι : ∀ a, φ (Iwasawa.map p (.inv _) a) = ι (φ a)) (hιι : ∀ z, ι (ι z) = z) :
    ∃ β : (Fin (M.complex.rank - 2) → L) →ₗ[L] (Fin (M.complex.rank - 2) → L) →ₛₗ[ι] L,
      (∀ v w, φ (B.form v w) = β (P.map v) (P.map w)) ∧ IsUnitarySpace β := by
  have : CharP L p := IsFractionRing.charP_of_isFractionRing (Reduced p (Layer Φ.kernel)) p
  have h₂ : (2 : L) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq L p])
  obtain ⟨β, hβ, skew⟩ := exists_form P hι hιι B.smul_left B.skew
  obtain ⟨u, hu, hind⟩ := B.isotropic
  have h (i j) : β (P.map (u i)) (P.map (u j)) = 0 := by rw [← hβ, hu, map_zero]
  exact ⟨β, hβ, h₂, hιι, exists_imaginary hι hιι h₂ (M.not_dvd_param ⟨0, M.complex.rank_pos⟩), skew,
    exists_form_eq P hιι (fun l => (B.perfect l).exists) hβ,
    _, _, linearIndependent_map P hind, h 0 0, h 1 1, h 0 1⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Translation
