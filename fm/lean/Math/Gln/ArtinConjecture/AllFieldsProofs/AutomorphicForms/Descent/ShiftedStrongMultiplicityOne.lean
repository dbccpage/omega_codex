import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.IndependentDescentStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.UnitarySumParameters
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.MatchingRelations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.Desc.Desc26G
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGaloisProofs.b1_b91

theorem sc_cancel' {c : ℝ} (hc : 0 < c) (x : ℝ) (z : ℂ) :
    z * ((c ^ x : ℝ) : ℂ) * ((c ^ (-x) : ℝ) : ℂ) = z := by
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero,
    Complex.ofReal_one, mul_one]

section rts
variable {p n : ℕ} [Fact p.Prime] {ι : DworkFamily.St.Ql p ≃+* ℂ} {r : DworkFamily.St.Rep p n}

theorem residueCard_eq_of_place_eq {F : Fld} [NumberField F] {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (e : pl F Q hQ = pl F P hP) : GaloisComparison.qq F Q = GaloisComparison.qq F P := by
  have : Q.under (𝓞 F) = P.under (𝓞 F) := congrArg HeightOneSpectrum.asIdeal e
  unfold GaloisComparison.qq
  rw [this]

theorem residueCard_place (F : Fld) [NumberField F] {Q : Ideal Zb} (hQ : Q.IsMaximal) : RamanujanSelberg.q (pl F Q hQ) = (GaloisComparison.qq F Q : ℝ) := rfl

theorem rpow_comm {c : ℝ} (hc : 0 ≤ c) (x : ℝ) (f : ℕ) : (c ^ x) ^ f = (c ^ f) ^ x := by
  rw [← Real.rpow_natCast (c ^ x) f, ← Real.rpow_natCast c f, ← Real.rpow_mul hc, ← Real.rpow_mul hc, mul_comm]

def sc (F : Fld) (Q : Ideal Zb) (x : ℝ) : ℂ := (((GaloisComparison.qq F Q : ℝ) ^ x : ℝ) : ℂ)

def RtS (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (x : ℝ) (F : Fld) (Q : Ideal Zb) (g : G) : Multiset ℂ :=
  (FrobeniusParameters ι r g).map (· * sc F Q x)

theorem shiftedRoots_pow {L F E : Fld} (hr : DworkFamily.St.IsRep L r) {g : G} (hg : g ∈ Gal L) (x : ℝ) {Q : Ideal Zb} (k : ℕ)
    (hq : GaloisComparison.qq E Q = GaloisComparison.qq F Q ^ k) : RtS ι r x E Q (g ^ k) = (RtS ι r x F Q g).map (· ^ k) := by
  unfold RtS sc
  rw [frobeniusParameters_pow hr hg k, hq, Nat.cast_pow, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [mul_pow, ← Complex.ofReal_pow, rpow_comm (Nat.cast_nonneg _)]

theorem shiftedRoots_conj {L F : Fld} (hr : DworkFamily.St.IsRep L r) {g h : G} (hg : g ∈ Gal L) (hh : h ∈ Gal L) (x : ℝ)
    {Q Q' : Ideal Zb} (e : GaloisComparison.qq F Q' = GaloisComparison.qq F Q) : RtS ι r x F Q' (h * g * h⁻¹) = RtS ι r x F Q g := by
  unfold RtS sc
  rw [frobeniusParameters_conj hr hg hh, e]

theorem shiftedRoots_frobenius_eq {L : Fld} [NumberField L] (hr : DworkFamily.St.IsRep L r) {P : Ideal Zb} [P.IsMaximal]
    (hu : RegularReciprocity.St.UnrAt L P r) {g g' : G} (h : IsFrob L P g) (h' : IsFrob L P g') (x : ℝ) :
    RtS ι r x L P g = RtS ι r x L P g' := by
  unfold RtS
  rw [frobeniusParameters_eq_of_isFrob hr hu h h']

def MtS (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (x : ℝ) (K : Fld) [NumberField K] (M : Multiset (Cl K))
    (Q : Ideal Zb) : Prop := RegularReciprocity.St.UnrAt K Q r ∧
  ∀ hQ : Q.IsMaximal, GoodM M (pl K Q hQ) ∧ ∀ g, IsFrob K Q g → P M (pl K Q hQ) = RtS ι r x K Q g

theorem shiftedMatch_of_frobenius {K : Fld} [NumberField K] {x : ℝ} {M : Multiset (Cl K)} {Q : Ideal Zb} (hr : DworkFamily.St.IsRep K r)
    (hQ : Q.IsMaximal) (hu : RegularReciprocity.St.UnrAt K Q r) (hg : GoodM M (pl K Q hQ)) {g : G} (h : IsFrob K Q g)
    (e : P M (pl K Q hQ) = RtS ι r x K Q g) : MtS ι r x K M Q :=
  ⟨hu, fun _ => ⟨hg, fun g' h' => by haveI := hQ; exact e.trans (shiftedRoots_frobenius_eq hr hu h h' x)⟩⟩

theorem shiftedMatch_of_eq_zero_or_shift_eq {K : Fld} [NumberField K] {x x' : ℝ} {M : Multiset (Cl K)} {Q : Ideal Zb}
    (hm : MtS ι r x' K M Q) (h : M = 0 ∨ x' = x) : MtS ι r x K M Q := by
  rcases h with rfl | rfl
  · refine ⟨hm.1, fun hQ => ⟨(hm.2 hQ).1, fun g hg => ?_⟩⟩
    have h0 : FrobeniusParameters ι r g = 0 := by
      have := ((hm.2 hQ).2 g hg).symm
      simpa [RtS, P] using this
    simp [RtS, P, h0]
  · exact hm

theorem scaledRoots_map_unscale {F : Fld} [NumberField F] (x : ℝ) {Q : Ideal Zb} (hQ : Q.IsMaximal) (g : G) :
    (RtS ι r x F Q g).map (· * ((RamanujanSelberg.q (pl F Q hQ) ^ (-x) : ℝ) : ℂ)) = FrobeniusParameters ι r g := by
  haveI := hQ
  unfold RtS sc
  rw [residueCard_place, Multiset.map_map]
  exact (Multiset.map_congr rfl fun z _ => sc_cancel' (Nat.cast_pos.2 (lt_trans zero_lt_one (WeilDeligneTheory.one_lt_residueCard₁₃ F Q))) x z).trans (Multiset.map_id' _)

end rts

section shift
variable {F : Type} [Field F] [NumberField F]

theorem q_pos (v : RamanujanSelberg.Pl F) : 0 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero fun x => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 x)

theorem sc_cancel (v : RamanujanSelberg.Pl F) (x : ℝ) (z : ℂ) :
    z * ((RamanujanSelberg.q v ^ x : ℝ) : ℂ) * ((RamanujanSelberg.q v ^ (-x) : ℝ) : ℂ) = z := by
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (q_pos v), add_neg_cancel, Real.rpow_zero,
    Complex.ofReal_one, mul_one]

theorem map_scale_map_unscale (v : RamanujanSelberg.Pl F) (x : ℝ) (a : Multiset ℂ) :
    (a.map (· * ((RamanujanSelberg.q v ^ x : ℝ) : ℂ))).map (· * ((RamanujanSelberg.q v ^ (-x) : ℝ) : ℂ)) = a := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun z _ => sc_cancel v x z).trans (Multiset.map_id' _)

theorem multiset_map_finset_sum₁₁ {ι : Type} (s : Finset ι) (f : ι → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := map_sum (Multiset.mapAddMonoidHom g) f s

theorem satake_parameter_shift {S : RamanujanSelberg.RealIsobaricSum F} {x : ℝ} (hx : Shift S x) (h : ∀ i, Sph (S.f i).φ) {v : RamanujanSelberg.Pl F}
    {a : Multiset ℂ} (hs : IsobaricHasSatakeParameter S v a) : GoodM (cls S h) v ∧ P (cls S h) v = a.map (· * ((RamanujanSelberg.q v ^ x : ℝ) : ℂ)) := by
  obtain ⟨b, hb, rfl⟩ := hs
  have key : ∀ i, Good (mk (S.f i) (h i)) v ∧ par (mk (S.f i) (h i)) v = b i := fun i => by
    obtain ⟨ψ, h1, h2, h3⟩ := hb i
    exact satake_good_and_param_eq_of_mem_span (h i) h1 h2 h3
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hc
    exact (key i).1
  · rw [sum_eq_P, multiset_map_finset_sum₁₁]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(key i).2, hx i, Multiset.map_map]
    refine ((Multiset.map_congr rfl fun z _ => ?_).trans (Multiset.map_id' _)).symm
    have := sc_cancel v (-x) z
    rwa [neg_neg] at this

def shiftedIsobaricSum (M : Multiset (Cl F)) (x : ℝ) : RamanujanSelberg.RealIsobaricSum F where
  r := M.toList.length
  f i := (M.toList.get i).rep.1
  x _ := x

theorem shiftedIsobaricSum_shift (M : Multiset (Cl F)) (x : ℝ) : Shift (shiftedIsobaricSum M x) x := fun _ => rfl

theorem shiftedIsobaricSum_sph (M : Multiset (Cl F)) (x : ℝ) : ∀ i, Sph ((shiftedIsobaricSum M x).f i).φ := fun i => (M.toList.get i).rep.2

theorem shiftedIsobaricSum_cls (M : Multiset (Cl F)) (x : ℝ) : cls (shiftedIsobaricSum M x) (shiftedIsobaricSum_sph M x) = M := toIsobaricSum_cls M

theorem P_list (M : Multiset (Cl F)) (v : RamanujanSelberg.Pl F) : P M v = ∑ i, par (M.toList.get i) v := by
  have e := sum_eq_P (toIsobaricSum M) (fun i => (M.toList.get i).rep.2) v
  rw [toIsobaricSum_cls] at e
  rw [e]
  exact Finset.sum_congr rfl fun i _ => by rw [show mk ((toIsobaricSum M).f i) _ = M.toList.get i from rep_mk _]

theorem shiftedIsobaricSum_satake {M : Multiset (Cl F)} {x : ℝ} {v : RamanujanSelberg.Pl F} (h : GoodM M v) :
    IsobaricHasSatakeParameter (shiftedIsobaricSum M x) v ((P M v).map (· * ((RamanujanSelberg.q v ^ (-x) : ℝ) : ℂ))) := by
  refine ⟨fun i => par (M.toList.get i) v, fun i => ⟨_, Submodule.subset_span ⟨(M.toList.get i).rep.2,
    ((shiftedIsobaricSum M x).f i).cusp, Eventually.of_forall fun _ _ h => h⟩, ((shiftedIsobaricSum M x).f i).cusp.ne,
    satakeParams_sat (h _ (Multiset.mem_toList.1 (M.toList.get_mem i)))⟩, ?_⟩
  rw [P_list, multiset_map_finset_sum₁₁]
  rfl

theorem satake_shiftedIsobaricSum_iff {M : Multiset (Cl F)} {x : ℝ} {v : RamanujanSelberg.Pl F} (h : GoodM M v) (a : Multiset ℂ) :
    IsobaricHasSatakeParameter (shiftedIsobaricSum M x) v a ↔ a = (P M v).map (· * ((RamanujanSelberg.q v ^ (-x) : ℝ) : ℂ)) := by
  refine ⟨fun hs => ?_, fun e => e ▸ shiftedIsobaricSum_satake h⟩
  have e := (satake_parameter_shift (shiftedIsobaricSum_shift M x) (shiftedIsobaricSum_sph M x) hs).2
  rw [shiftedIsobaricSum_cls] at e
  rw [e, map_scale_map_unscale]

theorem P_ne_zero {M : Multiset (Cl F)} {v : RamanujanSelberg.Pl F} (h : GoodM M v) (hM : M ≠ 0) : P M v ≠ 0 := by
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hM
  intro e
  have hle : par c v ≤ P M v := by rw [P_eq_bind]; exact Multiset.le_bind _ hc
  rw [e, Multiset.le_zero] at hle
  have := par_card (h c hc)
  rw [hle, Multiset.card_zero] at this
  exact (cl_n_pos c).ne' this.symm

end shift

theorem strong_multiplicity_one_shift {K : Fld} [NumberField K] (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (M M' : Multiset (Cl K)) (x x' : ℝ)
    (h : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, (P M v).map (· * ((RamanujanSelberg.q v ^ (-x) : ℝ) : ℂ)) =
      (P M' v).map (· * ((RamanujanSelberg.q v ^ (-x') : ℝ) : ℂ))) : M = M' ∧ (M = 0 ∨ x = x') := by
  have zero : ∀ (N N' : Multiset (Cl K)) (y y' : ℝ), N = 0 → (∀ᶠ v : RamanujanSelberg.Pl K in cofinite,
      (P N v).map (· * ((RamanujanSelberg.q v ^ (-y) : ℝ) : ℂ)) = (P N' v).map (· * ((RamanujanSelberg.q v ^ (-y') : ℝ) : ℂ))) → N' = 0 := by
    intro N N' y y' hN hv
    by_contra hN'
    obtain ⟨v, e, g⟩ := (hv.and (eventually_good_multiset N')).exists
    subst hN
    have : P N' v = 0 := by simpa [P] using e.symm
    exact P_ne_zero g hN' this
  by_cases hM : M = 0
  · have := zero M M' x x' hM h
    exact ⟨hM.trans this.symm, Or.inl hM⟩
  by_cases hM' : M' = 0
  · exact absurd (zero M' M x' x hM' (h.mono fun _ e => e.symm)) hM
  obtain ⟨e, he⟩ := ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.main (shiftedIsobaricSum M x) (shiftedIsobaricSum M' x') (shiftedIsobaricSum_sph M x) (shiftedIsobaricSum_sph M' x') (by
    filter_upwards [eventually_good_multiset M, eventually_good_multiset M', h] with v a b ev
    intro c
    rw [satake_shiftedIsobaricSum_iff a, satake_shiftedIsobaricSum_iff b, ev])
  have hl : 0 < M.toList.length := by
    rw [Multiset.length_toList]; exact Multiset.card_pos.2 hM
  have hx : x = x' := (he ⟨0, hl⟩).2.1
  subst hx
  refine ⟨strong_multiplicity_one_multiset hs M M' (h.mono fun v ev => ?_), Or.inr rfl⟩
  exact Multiset.map_injective (mul_left_injective₀ (by
    have := Real.rpow_pos_of_pos (q_pos v) (-x)
    exact_mod_cast this.ne')) ev

end ThetaMeasures.Desc.Desc26G
