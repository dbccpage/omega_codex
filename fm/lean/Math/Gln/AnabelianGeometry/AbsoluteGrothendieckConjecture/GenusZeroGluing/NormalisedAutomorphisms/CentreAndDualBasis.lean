import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.NormalisedAutomorphisms.BasisCentraliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.FoxCalculus.FoxDerivatives

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem isHom_one_parameter_linear {F : Type} [Group F] [TopologicalSpace F] (lam : F → ℤ_[l]) (hl : IsHom l ⊤ lam)
    (e : Multiplicative ℤ_[l] →* F) (he : Continuous e) (u : ℤ_[l]) :
    lam (e (Multiplicative.ofAdd u)) = u * lam (e (Multiplicative.ofAdd 1)) := by
  let φ : ℤ_[l] →+ ℤ_[l] := AddMonoidHom.mk' (fun v => lam (e (Multiplicative.ofAdd v))) (fun v w => by
    simp only [ofAdd_add, map_mul]; exact hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _))
  have hc : Continuous φ := by
    show Continuous (fun v => lam (e (Multiplicative.ofAdd v)))
    exact hl.1.comp_continuous (he.comp continuous_ofAdd) (fun _ => Subgroup.mem_top _)
  have h := (PadicInt.denseRange_intCast (p := l)).equalizer (g := φ) (h := fun v => v * φ 1) hc
    (continuous_id.mul continuous_const) (funext fun n => by
      simp only [Function.comp_apply]
      rw [← zsmul_one, map_zsmul, smul_one_mul])
  exact congrFun h u

theorem exists_isHom_basis_values {F : Type} [Group F] [TopologicalSpace F] {r : ℕ} {b : Fin r → F} (hF : Fre l b)
    (a : Fin r → ℤ_[l]) : ∃ lam : F → ℤ_[l], IsHom l ⊤ lam ∧ ∀ i, lam (b i) = a i := by
  have hnz : ∀ k : ℕ, l ^ k ≠ 0 := fun k => pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hex : ∀ k : ℕ, ∃! t : F →* Multiplicative (ZMod (l ^ k)), IsLocallyConstant t ∧
      ∀ i, t (b i) = Multiplicative.ofAdd (PadicInt.toZModPow k (a i)) := fun k => by
    haveI : NeZero (l ^ k) := ⟨hnz k⟩
    refine hF.2 (Multiplicative (ZMod (l ^ k))) ?_ _
    exact IsPGroup.of_card (n := k) (by
      rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (l ^ k)) ≃ ZMod (l ^ k)), Nat.card_zmod])
  choose t ht hu using hex
  have hcomp : ∀ k x, ((Multiplicative.toAdd (t (k + 1) x)).cast : ZMod (l ^ k)) = Multiplicative.toAdd (t k x) := by
    intro k x
    haveI : NeZero (l ^ k) := ⟨hnz k⟩
    let c : ZMod (l ^ (k + 1)) →+ ZMod (l ^ k) :=
      (ZMod.castHom (pow_dvd_pow l k.le_succ) (ZMod (l ^ k))).toAddMonoidHom
    let s : F →* Multiplicative (ZMod (l ^ k)) := (AddMonoidHom.toMultiplicative c).comp (t (k + 1))
    have hs : s = t k := hu k s ⟨(ht (k + 1)).1.comp _, fun i => by
      simp only [s, c, MonoidHom.comp_apply, (ht (k + 1)).2 i]
      exact congrArg Multiplicative.ofAdd (PadicInt.cast_toZModPow _ _ k.le_succ (a i))⟩
    have := congrArg (fun φ => Multiplicative.toAdd (φ x)) hs
    simpa [s, c] using this
  obtain ⟨L, hL⟩ := AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus.exists_padicInt_of_compatible_toZModPow l (fun k x => Multiplicative.toAdd (t k x)) hcomp
  refine ⟨L, ⟨?_, fun x _ y _ => ?_⟩, fun i => ?_⟩
  · refine (AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus.continuous_of_isLocallyConstant_toZModPow l L fun k => ?_).continuousOn
    have : (fun v => PadicInt.toZModPow k (L v)) = fun v => Multiplicative.toAdd (t k v) :=
      funext fun v => hL k v
    rw [this]; exact (ht k).1.comp _
  · refine PadicInt.ext_of_toZModPow.1 fun k => ?_
    rw [map_add, hL, hL, hL, map_mul, toAdd_mul]
  · refine PadicInt.ext_of_toZModPow.1 fun k => ?_
    rw [hL, (ht k).2 i, toAdd_ofAdd]

theorem free_centralisers_centre_dual_basis : Cen_Cut l := by
  intro F _ _ _ _ _ _ r b hF
  have hc : ∀ (i : Fin (r + 2)) (g : F), g * b i = b i * g → ∃ u : ℤ_[l], IsPadicPower₂ l (b i) u g := by
    intro i g hg
    obtain ⟨e, he, he1⟩ := AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.proPPadicPowers_holds l F (b i) hF.1
    obtain ⟨u, hu⟩ := eq_padic_power_of_commute_basis hF i e he he1 hg
    exact ⟨u, e, he, he1, hu⟩
  refine ⟨hc, ?_, exists_isHom_basis_values hF⟩
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  rw [Subgroup.mem_center_iff] at hg
  obtain ⟨u, e0, he0, overlapIso_one_tmul, hu⟩ := hc 0 g (hg (b 0)).symm
  obtain ⟨v, e1, he1, he11, hv⟩ := hc 1 g (hg (b 1)).symm
  obtain ⟨lam, hl, hlb⟩ := exists_isHom_basis_values hF (fun i => if i = 0 then 1 else 0)
  have h0 : lam g = u := by
    rw [hu, isHom_one_parameter_linear lam hl e0 he0, overlapIso_one_tmul, hlb]; simp
  have h1 : lam g = 0 := by
    rw [hv, isHom_one_parameter_linear lam hl e1 he1, he11, hlb]; simp
  rw [hu, ← h0, h1, ofAdd_zero, map_one]

end
end AbsoluteGrothendieck.GenusZeroProLGluing
