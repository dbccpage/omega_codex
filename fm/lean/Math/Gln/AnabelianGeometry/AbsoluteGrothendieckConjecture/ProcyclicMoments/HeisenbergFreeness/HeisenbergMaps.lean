import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.HeisenbergFreeness.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.FromPresentations

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.HeisenbergFreeness
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fr_dvd_iff {n : ℕ} {a : ℤ_[p]} : PadicInt.toZModPow n a = 0 ↔ (p : ℤ_[p]) ^ n ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem fr_add_one {U : Subgroup F} {M : Type} [AddCommGroup M] {f : F → M}
    (hf : ∀ y ∈ U, ∀ z ∈ U, f (y * z) = f y + f z) : f 1 = 0 := by
  have := hf 1 U.one_mem 1 U.one_mem
  simpa using this

theorem fr_add_pow {U : Subgroup F} {M : Type} [AddCommGroup M] {f : F → M}
    (hf : ∀ y ∈ U, ∀ z ∈ U, f (y * z) = f y + f z) {a : F} (ha : a ∈ U) (m : ℕ) :
    f (a ^ m) = m • f a := by
  induction m with
  | zero => simp [fr_add_one hf]
  | succ m ih => rw [pow_succ, hf _ (U.pow_mem ha m) _ ha, ih, succ_nsmul]

theorem fr_add_list {U : Subgroup F} {M : Type} [AddCommGroup M] {f : F → M}
    (hf : ∀ y ∈ U, ∀ z ∈ U, f (y * z) = f y + f z) :
    ∀ L : List F, (∀ a ∈ L, a ∈ U) → L.prod ∈ U ∧ f L.prod = (L.map f).sum
  | [], _ => ⟨U.one_mem, by simp [fr_add_one hf]⟩
  | a :: L, hL => by
    have ha : a ∈ U := hL a (by simp)
    obtain ⟨h1, h2⟩ := fr_add_list hf L (fun b hb => hL b (by simp [hb]))
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons]; exact U.mul_mem ha h1
    · rw [List.prod_cons, hf a ha _ h1, h2, List.map_cons, List.sum_cons]

theorem fr_add_fin {U : Subgroup F} {M : Type} [AddCommGroup M] {f : F → M}
    (hf : ∀ y ∈ U, ∀ z ∈ U, f (y * z) = f y + f z) {h : ℕ} (b : Fin h → F) (hb : ∀ i, b i ∈ U) :
    ((List.finRange h).map b).prod ∈ U ∧ f ((List.finRange h).map b).prod = ∑ i, f (b i) := by
  have hL : ∀ a ∈ (List.finRange h).map b, a ∈ U := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact hb i
  obtain ⟨h1, h2⟩ := fr_add_list hf _ hL
  refine ⟨h1, ?_⟩
  rw [h2, List.map_map, Fin.sum_univ_def]
  rfl

theorem fr_fact {U : Subgroup F} (hU : HasAbelianisationCoordinates p U) {n : ℕ} (t : F → ZMod (p ^ n))
    (htl : IsLocallyConstant (fun y : U => t y))
    (hta : ∀ y ∈ U, ∀ z ∈ U, t (y * z) = t y + t z) :
    ∃ (h : ℕ) (π : Fin h → F → ℤ_[p]) (e : Fin h → F), (∀ i, IsHom p U (π i)) ∧
      (∀ i, e i ∈ U) ∧ ∀ y ∈ U, t y = ∑ i, t (e i) * PadicInt.toZModPow n (π i y) := by
  classical
  obtain ⟨⟨h, π, hπ, hsurj, hrep⟩, hkill⟩ := hU
  choose e he hpe using fun i : Fin h => hsurj (fun j => if j = i then 1 else 0)
  have hrep' : ∀ lam, IsHom p U lam → ∀ x ∈ U,
      lam x = ∑ i, lam ((fun i => (⟨e i, he i⟩ : U)) i) * π i x := by
    intro lam hlam x hx
    obtain ⟨c, hc⟩ := hrep lam hlam
    have hce : ∀ i, lam (e i) = c i := by
      intro i
      rw [hc _ (he i)]
      simp [hpe]
    rw [hc x hx]
    simp only [hce]
  refine ⟨h, π, e, hπ, he, fun y hy => ?_⟩
  let N : Fin h → ℕ := fun i => (PadicInt.toZModPow n (π i y)).val
  have hb : ∀ i, e i ^ N i ∈ U := fun i => U.pow_mem (he i) _
  obtain ⟨hPU, htP⟩ := fr_add_fin hta (fun i => e i ^ N i) hb
  set P := ((List.finRange h).map (fun i => e i ^ N i)).prod with hP
  have hπP : ∀ j, π j P = N j := by
    intro j
    rw [(fr_add_fin (hπ j).2 (fun i => e i ^ N i) hb).2]
    simp [isHom_map_pow₂ p (hπ j) (he _), hpe]
  have hzU : y * P⁻¹ ∈ U := U.mul_mem hy (U.inv_mem hPU)
  have hzN : y * P⁻¹ ∈ NN p n U := by
    refine mem_levelSubgroup_of_norm_coord_le p π hrep' n _ hzU fun i => ?_
    rw [← toZModPow_eq_zero_iff_norm_le, (hπ i).2 _ hy _ (U.inv_mem hPU), isHom_map_inv₃ p (hπ i) hPU, hπP i,
      map_add, map_neg, map_natCast]
    simp [N]
  let tt : U →* Multiplicative (ZMod (p ^ n)) :=
    { toFun := fun y => Multiplicative.ofAdd (t y)
      map_one' := by simp [fr_add_one hta]
      map_mul' := fun a b => by
        simp only [Subgroup.coe_mul, hta _ a.2 _ b.2, ofAdd_add] }
  have httl : IsLocallyConstant tt := by
    show IsLocallyConstant (fun y : U => Multiplicative.ofAdd (t y))
    exact htl.comp _
  have htz : t (y * P⁻¹) = 0 := by
    have := hkill n tt httl ⟨_, hzU⟩ hzN
    exact Multiplicative.ofAdd.injective (by simpa [tt] using this)
  have hy' : y = y * P⁻¹ * P := by group
  rw [hy', hta _ hzU _ hPU, htz, zero_add, htP]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fr_add_pow hta (he i), nsmul_eq_mul, mul_comm]
  simp [N]

theorem fr_lc_restr {V W : Subgroup F} (hWV : W ≤ V) {Y : Type} {T : F → Y}
    (h : IsLocallyConstant (fun y : V => T y)) : IsLocallyConstant (fun y : W => T y) :=
  h.comp_continuous (f := fun y : W => (⟨y, hWV y.2⟩ : V)) (continuous_subtype_val.subtype_mk _)

theorem fr_lc_hom {W : Subgroup F} {H : F → ℤ_[p]} (hH : IsHom p W H) (n : ℕ) :
    IsLocallyConstant (fun y : W => PadicInt.toZModPow n (H y)) :=
  (isLocallyConstant_toZModPow₄ p n).comp_continuous hH.1.domRestrict

end Group
end
end AbsoluteGrothendieck.ScaledProcyclicMoments.HeisenbergFreeness
