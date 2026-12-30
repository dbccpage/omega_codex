import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open IsLocalRing Function LocalRingUniversalProperty
variable {T B R : Type} [CommRing T] [CommRing B] [IsLocalRing B] [CommRing R] {w r : T} {J K 𝔮 : Ideal T} {γ : T →+* B} {I : ℕ → Ideal T} {m : ℕ}

theorem eq_sat (h : IsRibbon w I J) (l : K ≤ I m) (pw : w ^ m ∈ K) (gen : J ≤ sat (K ⊔ .span {w}) J) : I m = sat K J := by
  have key (k) (le : k ≤ m) (r) (mr : r ∈ I m) : ∃ u ∉ J, ∃ s, u * r - w ^ k * s ∈ K := by
    induction k with
    | zero => exact ⟨1, h.prime.one_notMem, r, by simp⟩
    | succ k ih =>
      obtain ⟨u, nu, s, e⟩ := ih (by omega)
      obtain ⟨v, nv, t, f⟩ := (sat_sup h.prime).1 (gen (h.one.le ((h.pow_mul k 1 s).1 (h.anti le (of_eq (sub_mem (Ideal.mul_mem_left _ u mr) (l e)))))))
      exact ⟨v * u, h.prime.mul_notMem nv nu, t, of_eq (add_mem (K.mul_mem_left v e) (K.mul_mem_left (w ^ k) f))⟩
  ext r; rw [mem_sat h.prime]
  exact ⟨fun k => (key m le_rfl r k).imp fun u ⟨n, s, e⟩ => ⟨n, of_eq (add_mem e (K.mul_mem_right s pw))⟩, fun ⟨u, n, e⟩ => h.cancel _ _ u n (l e)⟩

theorem le_sat_of_sq [IsNoetherianRing (T ⧸ K)] (q : J.IsPrime) (le : K ≤ J) (l : J ≤ sat (K ⊔ J ^ 2) J) : J ≤ sat K J := by
  have q' := Ideal.isPrime_map_quotientMk_of_isPrime le
  let A := Localization.AtPrime (J.map (Ideal.Quotient.mk K))
  let φ := (algebraMap (T ⧸ K) A).comp (Ideal.Quotient.mk K)
  have mx : J.map φ = maximalIdeal A := by rw [← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal]
  have z : J.map φ = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (J.map φ) _ (IsNoetherian.noetherian _) (Ideal.map_le_iff_le_comap.2 fun r m => by
    obtain ⟨u, n, e⟩ := (mem_sat q).1 (l m)
    have := Ideal.mem_map_of_mem φ e
    rw [Ideal.map_sup, show K.map φ = ⊥ by simp [φ, ← Ideal.map_map], bot_sup_eq, Ideal.map_pow, sq, map_mul] at this
    exact Ideal.mem_comap.2 ((Ideal.unit_mul_mem_iff_mem _ ((IsLocalization.AtPrime.isUnit_to_map_iff A _ _).2 (mt (Ideal.mem_quotient_iff_mem le).1 n))).1 this))
    (mx.trans_le (maximalIdeal_le_jacobson _))
  intro r m
  obtain ⟨⟨⟨u⟩, n⟩, e⟩ := (IsLocalization.map_eq_zero_iff (J.map (Ideal.Quotient.mk K)).primeCompl A (Ideal.Quotient.mk K r)).1 (z.le (Ideal.mem_map_of_mem φ m))
  exact (mem_sat q).2 ⟨u, fun k => n (Ideal.mem_map_of_mem _ k), Ideal.Quotient.eq_zero_iff_mem.1 e⟩

variable (w J 𝔮 γ) in
structure IsChart : Prop where
  prime : 𝔮.IsPrime
  unit {r : T} : IsUnit (γ r) ↔ r ∉ 𝔮
  max : 𝔮.map γ = maximalIdeal B
  res (x) : ∃ a, ∃ b ∉ 𝔮, γ b * x - γ a ∈ maximalIdeal B
  par : Prime (γ w)
  dvd {r : T} : γ w ∣ γ r ↔ r ∈ J
  ff {K : Ideal T} {r : T} : J ≤ K → γ r ∈ K.map γ → r ∈ sat K 𝔮

variable (w γ) in
def ribbonData (m : ℕ) : Ideal T := (Ideal.span {γ w ^ m}).comap γ

theorem mem_rib_iff_pow_dvd : r ∈ ribbonData w γ m ↔ γ w ^ m ∣ γ r := Ideal.mem_span_singleton

namespace IsChart
variable [IsDomain B] (h : IsChart w J 𝔮 γ)
include h

theorem flat_of (H : ∀ k r x, γ r = γ w ^ k * x → ∃ a, ∃ b ∉ 𝔮, γ w ∣ γ b * x - γ a) : FlatAt w (ribbonData w γ) 𝔮 := fun m r k => by
  simp only [mem_rib_iff_pow_dvd] at k ⊢
  rcases m with _ | m; exact ⟨1, h.prime.one_notMem, by simp⟩
  induction m with
  | zero => exact ⟨1, h.prime.one_notMem, 0, by simpa using k⟩
  | succ m ih =>
    obtain ⟨u, nu, s, x, e⟩ := ih
    obtain ⟨a, b, nb, y, f⟩ := H _ _ _ e
    refine ⟨b * u, h.prime.mul_notMem nb nu, b * s + w ^ m * a, y, ?_⟩
    simp only [map_sub, map_mul, map_add, map_pow] at e ⊢
    linear_combination γ b * e + γ w ^ (m + 1) * f

theorem map_eq : J.map γ = .span {γ w} := le_antisymm (Ideal.map_le_iff_le_comap.2 fun _ m => Ideal.mem_span_singleton.2 (h.dvd.2 m))
  ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ (h.dvd.1 dvd_rfl)))

omit h in
theorem ribbon (h : IsChart w J J γ) : IsRibbon w (ribbonData w γ) J where
  prime := h.prime
  zero := by simp [ribbonData]
  one := Ideal.ext fun r => by rw [mem_rib_iff_pow_dvd, pow_one, h.dvd]
  anti _ _ l _ m := mem_rib_iff_pow_dvd.2 ((pow_dvd_pow _ l).trans (mem_rib_iff_pow_dvd.1 m))
  mul m r := by rw [mem_rib_iff_pow_dvd, mem_rib_iff_pow_dvd, map_mul, pow_succ', mul_dvd_mul_iff_left h.par.1]
  cancel m r u n := by rw [mem_rib_iff_pow_dvd, mem_rib_iff_pow_dvd, map_mul]; exact h.par.pow_dvd_of_dvd_mul_left _ (mt h.dvd.1 n)
  flat := h.flat_of fun _ _ x _ => by simpa only [← h.max, h.map_eq, Ideal.mem_span_singleton] using h.res x

theorem eq_rib_of_isRibbon (i : IsRibbon w I J) (l : I ≤ ribbonData w γ) : I = ribbonData w γ := l.antisymm fun m r k => by
  induction m with
  | zero => exact i.zero.ge trivial
  | succ m ih =>
    obtain ⟨u, nu, s, e⟩ := (sat_sup i.prime).1 (i.le_sat i.flat i.prime m (m + 1) (ih (mem_rib_iff_pow_dvd.2 ((pow_dvd_pow _ m.le_succ).trans (mem_rib_iff_pow_dvd.1 k)))))
    have := sub_mem (Ideal.mul_mem_left _ u k) (l _ e)
    rw [sub_sub_cancel, mem_rib_iff_pow_dvd, map_mul, map_pow, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ h.par.1), h.dvd] at this
    exact i.cancel _ _ u nu (of_eq (add_mem e ((i.pow_mul m 1 s).2 (i.one.ge this))))

theorem flat (i : IsRibbon w (ribbonData w γ) J) : FlatAt w (ribbonData w γ) 𝔮 := h.flat_of fun k r x e => by
  obtain ⟨u, nu, s, f⟩ := (sat_sup i.prime).1 (i.le_sat i.flat i.prime k (k + 1) (mem_rib_iff_pow_dvd.2 ⟨x, e⟩))
  rw [mem_rib_iff_pow_dvd, map_sub, map_mul, map_mul, map_pow, e, mul_left_comm, ← mul_sub, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ h.par.1)] at f
  obtain ⟨b, nb, a, g⟩ := (sat_sup (w := u) (r := s) h.prime).1 (h.ff le_sup_left (by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, mem_sup, h.map_eq]; exact ⟨x, Ideal.mem_span_singleton.2 (dvd_sub_comm.1 f)⟩))
  exact ⟨a, b, nb, (h.par.2.2 (γ u) _ (((f.mul_left (γ b)).add (h.dvd.2 g)).trans (Eq.dvd (by simp only [map_sub, map_mul]; ring)))).resolve_left (mt h.dvd.1 nu)⟩

theorem exists_dense [𝔮.IsPrime] : ∃ Γ : Localization.AtPrime 𝔮 →+* B, (∀ r, Γ (algebraMap _ _ r) = γ r) ∧ ∀ (n : ℕ) x, ∃ a, x - Γ a ∈ maximalIdeal B ^ n := by
  obtain ⟨Γ, e⟩ : ∃ Γ : Localization.AtPrime 𝔮 →+* B, ∀ r, Γ (algebraMap _ _ r) = γ r := ⟨_, IsLocalization.lift_eq fun u : 𝔮.primeCompl => h.unit.2 u.2⟩
  refine ⟨Γ, e, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    intro x
    choose c hc using ih
    obtain ⟨a, b, nb, m⟩ := h.res x
    obtain ⟨d, k⟩ := (IsLocalization.map_units (Localization.AtPrime 𝔮) (⟨b, nb⟩ : 𝔮.primeCompl)).dvd (a := algebraMap _ _ a)
    rw [← e a, k, map_mul, e, ← mul_sub, Ideal.unit_mul_mem_iff_mem _ (h.unit.2 nb), ← h.max] at m
    obtain ⟨N, y, z, s⟩ := Submodule.mem_span_set'.1 m
    choose t mt et using fun i => (z i).2
    refine ⟨d + ∑ i, c (y i) * algebraMap _ _ (t i), ?_⟩
    rw [map_add, ← sub_sub, ← s, map_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => of_eq (Ideal.mul_mem_mul (hc (y i)) (h.max.le (Ideal.mem_map_of_mem γ (mt i)))) (by simp [e, et, sub_mul])

variable [IsNoetherianRing B] (fl : FlatAt w (ribbonData w γ) 𝔮) (g : T →+* R) (un : ∀ u ∉ 𝔮, IsUnit (g u)) (dv : ∀ m, ∀ r ∈ ribbonData w γ m, g w ^ m ∣ g r)
include fl un dv

theorem factor_nil {k : ℕ} (z : 𝔮 ^ k ≤ RingHom.ker g) : ∃! f : B →+* R, ∀ r, f (γ r) = g r := by
  obtain ⟨c, ar⟩ := (maximalIdeal B).exists_pow_inf_eq_pow_smul (Ideal.span {γ w})
  replace ar (N x) (m : γ w * x ∈ maximalIdeal B ^ (N + c)) : x ∈ maximalIdeal B ^ N := by
    obtain ⟨y, m, e⟩ := Ideal.mem_mul_span_singleton.1 (Submodule.smul_mono le_rfl inf_le_right
      ((ar (N + c) le_add_self).le (Submodule.mem_inf.2 ⟨by simpa using m, Ideal.mem_span_singleton.2 (dvd_mul_right _ x)⟩)))
    rwa [Nat.add_sub_cancel, mul_left_cancel₀ h.par.1 ((mul_comm ..).trans e)] at m
  have cont (j : ℕ) : ∃ N : ℕ, ∀ r, γ r ∈ maximalIdeal B ^ N → g w ^ j ∣ g r := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨N, ih⟩ := ih
      obtain ⟨M, l₁, l₂, l₃⟩ : ∃ M, N + c ≤ M ∧ k ≤ M ∧ j + 1 ≤ M := ⟨N + c + k + j + 1, by omega⟩
      have pw : (𝔮 ^ M).map γ = maximalIdeal B ^ M := by rw [Ideal.map_pow, h.max]
      refine ⟨M, fun r m => ?_⟩
      obtain ⟨u, nu, e⟩ := (mem_sat h.prime).1 (h.ff le_sup_left (Ideal.map_mono le_sup_right (pw.ge m)))
      obtain ⟨i, mi, q, mq, e⟩ := Submodule.mem_sup.1 e
      obtain ⟨v, nv, s, f⟩ := fl M i (by rwa [mem_rib_iff_pow_dvd, pow_one, h.dvd])
      obtain rfl := eq_sub_of_add_eq e
      have a := ih s (ar _ _ (Ideal.pow_le_pow_right l₁ (of_eq (sub_mem (Ideal.mul_mem_left _ (γ v) (sub_mem (Ideal.mul_mem_left _ (γ u) m) (pw.le (Ideal.mem_map_of_mem γ mq))))
        (Ideal.mem_of_dvd _ (mem_rib_iff_pow_dvd.1 f) (Ideal.pow_mem_pow h.par.2.1 M))) (by simp))))
      have := ((pow_dvd_pow _ l₃).trans (dv _ _ f)).add ((pow_succ' ..).dvd.trans (mul_dvd_mul_left (g w) a))
      simpa [RingHom.mem_ker.1 (z (Ideal.pow_le_pow_right l₂ mq)), (un u nu).dvd_mul_left, (un v nv).dvd_mul_left] using this
  obtain ⟨N, cont⟩ := cont k
  simp only [← map_pow, RingHom.mem_ker.1 (z (Ideal.pow_mem_pow (not_not.1 (mt h.unit.2 h.par.2.1)) k)), zero_dvd_iff] at cont
  have := h.prime
  obtain ⟨Γ, e, dense⟩ := h.exists_dense
  obtain ⟨G, eG⟩ : ∃ G : Localization.AtPrime 𝔮 →+* R, ∀ r, G (algebraMap _ _ r) = g r := ⟨_, IsLocalization.lift_eq fun u : 𝔮.primeCompl => un u u.2⟩
  refine existsUnique_of_exists_of_unique ?_ fun f f' a b => RingHom.ext fun x => ?_
  · let π := (Ideal.Quotient.mk (maximalIdeal B ^ N)).comp Γ
    have su : Surjective π := Ideal.Quotient.mk_surjective.forall.2 fun x => (dense N x).imp fun a m => (Ideal.Quotient.eq.2 m).symm
    refine ⟨(π.liftOfSurjective su ⟨G, fun x m => ?_⟩).comp (Ideal.Quotient.mk _), fun r => by rw [← e, ← eG]; exact π.liftOfSurjective_comp_apply su _ _⟩
    obtain ⟨r, u, nu, k⟩ := (germ_bot this).surj x
    have := cont r (by rw [← e, ← k, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.Quotient.eq_zero_iff_mem.1 m))
    rwa [← eG, ← k, map_mul, eG, (un u nu).mul_right_eq_zero] at this
  obtain ⟨y, m⟩ := dense k x
  rw [← h.max, ← Ideal.map_pow] at m
  have k (f : B →+* R) (a : ∀ r, f (γ r) = g r) : f x = G y := ((RingHom.sub_mem_ker_iff f).1 ((Ideal.map_le_iff_le_comap (f := γ) (K := RingHom.ker f)).2 (fun r m => (a r).trans (z m)) m)).trans
    (RingHom.congr_fun (IsLocalization.ringHom_ext 𝔮.primeCompl (j := f.comp Γ) (k := G) (RingHom.ext (by simp [e, a, eG]))) y)
  rw [k f a, k f' b]

theorem factor [ArtinSoluble.CA.IsCNL R] (lo : 𝔮 ≤ (maximalIdeal R).comap g) : ∃ f : B →+* R, f.comp γ = g := by
  choose f e u using fun k : ℕ => h.factor_nil fl ((Ideal.Quotient.mk (maximalIdeal R ^ k)).comp g) (fun u n => (un u n).map (Ideal.Quotient.mk _))
    (fun m r o => map_dvd (Ideal.Quotient.mk _) (dv m r o)) fun r m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_comap_pow g k (Ideal.pow_right_mono lo k m))
  refine ⟨IsAdicComplete.liftRingHom _ f fun l => u _ _ fun r => congrArg (Ideal.Quotient.factorPow _ l) (e _ r), DFunLike.coe_injective (IsHausdorff.funext' (maximalIdeal R) fun k r => ?_)⟩
  rw [RingHom.comp_apply, IsAdicComplete.mk_liftRingHom]; exact e k r
end IsChart

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
