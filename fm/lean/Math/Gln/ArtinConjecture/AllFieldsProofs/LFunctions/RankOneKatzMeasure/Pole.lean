import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.PoleMoments
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.RankOneKatzPole₂
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C ArtinSoluble.C.Zeta Iwasawa ArtinAllFieldsProofs.C

theorem pole_katz {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {E : ImagQuad p} {K : LimitField p} {T : Set (Place p)}
    (H : Zeta.HasCochains (.katz B star)) (h : Fits B star E) {W : Type} [CommRing W] [CA.IsCNL W]
    [PComplete p W] [Algebra ℤ_[p] W] {x : W →+* Ultra ℂ_[p]} (inj : Function.Injective x) (lt : ∀ a, ¬ IsUnit a → ‖x a‖ < 1)
    (consts : ∀ c : ℕ → WittSubring p, ∃ b, Ultra.HasLim (fun m => (c m : ℂ_[p])) (x b)) {π : ℕ → Form} (z01 : RankOneKatzMeasure B)
    (s : Seq1 B K π T) (a : ∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1) {θ : Iwasawa W (Cl K.toSubgroup T)}
    (m : B.IsMeas star π T x 1 (toCl K.toSubgroup T) θ) : Pole E θ := by
  classical
  have hT := s.level
  have := Lev.zpFinite hT.toIsPrimeSet
  have hK : K ≤ E.E := fun g hg => (h.field g).2 (s.le_E g hg)
  obtain ⟨r, w, P, u, hw, u1, pole⟩ := H.hasPole (Typ.good_katz B star) s.le_E hT fun k =>
    have := (IsBalanced.xi hK hT).lower E.nonempty_Pbar.some_mem
    this.2 ((above_conn h).le (k this.1))
  have reps : IsReps K.toSubgroup (T \ E.P) w := above_conn h ▸
    { mem := hw.mem, surj := fun v hv => (hw.bij v hv).exists
      inj := fun i j g hg k => (hw.bij _ (hw.mem j)).unique ⟨g, hg, k⟩ ((w j).mem_prime_self _) }
  obtain ⟨v, hv⟩ := lead_xi W h hK hT hw P
  choose c hc gal using hv
  have fn := MeasureMoments.isLimFn (unrOut_toCl (S := T) (L := K))
  have mom (l n) := coeff_ser lt unrOut_toCl l n z01 s m
  have lead (l) : Expansion.Lead r ((ser (Iwasawa.aug W _) l θ).map x) (u * ofZp p (c l)) := by
    convert pole l (fun _ ⟨_, k, _⟩ => ((Typ.mixed_katz B star).le k).elim) using 1
    · ext n
      rw [PowerSeries.coeff_map, mom, ← zero_katz H z01 s a (fn l n)]; simp [Typ.thetaZeroSeries]
    · rw [hc, ← Algebra.algebraMap_eq_smul_one]; rfl
  have top (l) := (PowerSeries.coeff_map _ _ _).symm.trans (lead l).coeff
  obtain ⟨b, hb⟩ : ∃ b : Wˣ, ∀ l, u * ofZp p (c l) = x b * ofZp p (c l) := by
    by_cases! hz : ∀ l, c l = 0
    · exact ⟨1, by simp [hz]⟩
    obtain ⟨l, hz⟩ := hz
    obtain ⟨F, F1, F2, F3⟩ := exists_closed_subfield_integers_eq p
    obtain ⟨S, hS⟩ := exists_set s
    obtain ⟨f, e, hf, hW⟩ := (fn l r).exists_seq' s.field hS
      (fun g _ => algebraMap ℚ_[p] ℂ_[p] (Ring.choose (l (toCl _ T g)).toAdd r : ℤ_[p])) fun g => .const _
    obtain ⟨y, lim, hy⟩ : ∃ y : ℕ → ℂ_[p], Ultra.HasLim y u ∧ ∀ᶠ m in NatHyperfilter, y m ∈ F := by
      have lim := (hasLim z01 s star (fn l r).cont hS e hf).mul (.const (algebraMap ℚ_[p] ℂ_[p] (c l))⁻¹)
      rw [← mom, top, map_inv₀, show ofZp p (c l) = algebraMap ℂ_[p] _ (algebraMap ℚ_[p] ℂ_[p] (c l)) from rfl,
        mul_inv_cancel_right₀ ((map_ne_zero _).2 ((map_ne_zero _).2 (PadicInt.coe_ne_zero.2 hz)))] at lim
      refine ⟨_, lim, ?_⟩
      filter_upwards [hf, a, ae_le s, modulus s star hS, s.rank] with m hf a le mod n1
      refine F.mul_mem (z01.rational star _ _ n1 le mod F F1 F2 (fun v _ => ⟨(trivial_euler a v).1, fun i => ?_⟩) _ hf
        fun g _ => (hW m g).elim fun _ e => e ▸ algebraMap_mem_wittSubring _) (F.inv_mem (F2 (algebraMap_mem_wittSubring _)))
      rw [show (π m).H B.ι v = (1 - .X : Polynomial F).map F.subtype by simp [Form.H, (trivial_euler a v).2], Polynomial.coeff_map]
      exact Subtype.prop _
    have int : ∀ᶠ m in NatHyperfilter, y m ∈ WittSubring p := by
      filter_upwards [hy, (lim.tendsto_norm.const_mul ‖(p : ℂ_[p])‖).eventually_lt_const (u := 1)
        (by rw [u1, mul_one]; exact WittSubring.norm_p)] with m hy k
      rw [← norm_mul] at k
      obtain ⟨d, hd⟩ := (WittSubring.dvd_iff (x := ⟨_, F3 _ (F.mul_mem (natCast_mem F p) hy) k.le⟩)).2 k
      rw [show y m = d from mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (congrArg Subtype.val hd)]
      exact d.2
    obtain ⟨b, hb⟩ := consts fun m => if h : y m ∈ WittSubring p then ⟨_, h⟩ else 0
    obtain rfl := (hb.congr (int.mono fun m h => by rw [dif_pos h])).unique lim
    exact ⟨IsUnit.unit (by_contra fun k => (lt b k).ne u1), fun _ => rfl⟩
  rw [Pole, nPrimes_eq reps, Fintype.card_fin, Nat.add_sub_cancel]
  refine ⟨b * v⁻¹, fun l => ⟨_, gal l, ?_⟩⟩
  obtain ⟨q, hq⟩ : PowerSeries.X ^ r ∣ ser (Iwasawa.aug W _) l θ := PowerSeries.X_pow_dvd_iff.2 fun n hn => inj <| by
    rw [← PowerSeries.coeff_map, map_zero]
    exact PowerSeries.X_pow_dvd_iff.1 ((lead l).imp fun _ h => h.1) n hn
  refine ⟨q, hq, inj ?_⟩
  rw [← Expansion.Lead.coeff ⟨q, hq, rfl⟩, top, hb, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, map_mul, MeasureMoments.map_algebraMap_padicInt lt]

end ArtinAllFieldsLemmas.RankOneKatzPole₂

theorem ArtinAllFieldsProofs.C.rankOneKatzPole_holds : ArtinAllFieldsProofs.C.RankOneKatzPole := by
  unfold ArtinAllFieldsProofs.C.RankOneKatzPole
  intro p hp B star E K T H h W _ _ _ _ x inj lt consts π z s a θ m
  exact ArtinAllFieldsLemmas.RankOneKatzPole₂.pole_katz H h inj lt consts z s a m
