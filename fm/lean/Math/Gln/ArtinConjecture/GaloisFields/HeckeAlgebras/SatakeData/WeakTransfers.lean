import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakTransferDataEquality
open ArtinGalois.Pair ArtinGalois.Aut

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ps_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (m : ℕ) : ps (∑ i ∈ s, a i) m = ∑ i ∈ s, ps (a i) m :=
  map_sum ({ toFun := fun t => ps t m, map_zero' := by simp [ps], map_add' := fun x y => by simp [ps] } :
    Multiset ℂ →+ ℂ) a s

theorem zero_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (h : ∀ i ∈ s, (0 : ℂ) ∉ a i) :
    (0 : ℂ) ∉ ∑ i ∈ s, a i := fun e => by
  obtain ⟨i, hi, hm⟩ := Multiset.mem_sum.1 e
  exact h i hi hm

def tot (S : RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) : Multiset ℂ := ∑ i, sat (S.f i).φ v

theorem sumDatum_eq_powerSum_total {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) (v : RamanujanSelberg.Pl F) (m : ℕ) : isobaricSumDatum S v m = ps (tot S v) m := by
  rw [tot, ps_sum]
  simp [isobaricSumDatum, cuspFormDatum, hU _]

theorem isobaric_satake_iff {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) :
    S.HasIsobaricSatakeParameters v a ↔ (∀ i, ∃ b, RamanujanSelberg.Sat v (S.f i).φ b) ∧ a = tot S v := by
  have e : ∀ i (b : Multiset ℂ), b.map (fun z : ℂ => z * (RamanujanSelberg.q v ^ (-S.x i) : ℝ)) = b := fun i b => by simp [hU i]
  refine ⟨fun ⟨b, hb, ha⟩ => ⟨fun i => ⟨b i, hb i⟩, ?_⟩, fun ⟨hb, ha⟩ =>
    ⟨fun i => sat (S.f i).φ v, fun i => sat_spec (hb i), ?_⟩⟩
  · rw [ha, tot]
    exact Finset.sum_congr rfl fun i _ => by rw [e, sat_eq _ (hb i)]
  · simp only [e]; exact ha

theorem zero_tot {S : RamanujanSelberg.RealIsobaricSum F} {v : RamanujanSelberg.Pl F} (h : ∀ i, ∃ b, RamanujanSelberg.Sat v (S.f i).φ b) : (0 : ℂ) ∉ tot S v :=
  zero_sum _ _ fun i _ => sat_zero (S.f i).cusp.ne (sat_spec (h i))

theorem card_tot {S : RamanujanSelberg.RealIsobaricSum F} {v : RamanujanSelberg.Pl F} (h : ∀ i, ∃ b, RamanujanSelberg.Sat v (S.f i).φ b) : (tot S v).card = S.rank := by
  rw [tot, Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => (sat_spec (h i)).1

theorem sph_all {S : RamanujanSelberg.RealIsobaricSum F} (h : ∀ i, Sph (S.f i).φ) : ∀ᶠ v in cofinite, ∀ i, ∃ b, RamanujanSelberg.Sat v (S.f i).φ b :=
  eventually_all.2 h

theorem under_ae {p : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, p (w.under (𝓞 F)) := by
  refine eventually_cofinite.2 (((eventually_cofinite.1 h).biUnion fun v _ => RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).subset ?_)
  intro w hw
  exact Set.mem_biUnion (x := w.under (𝓞 F)) hw rfl

theorem deg_pos (w : RamanujanSelberg.Pl K) : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos _ _

def inducedSatakeParameter (b : RamanujanSelberg.Pl K → Multiset ℂ) (v : RamanujanSelberg.Pl F) : Multiset ℂ :=
  ∑ w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset, (b w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))

theorem under_eq {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (h : w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset) : w.under (𝓞 F) = v :=
  (Set.Finite.mem_toFinset (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v)).1 h

theorem finsum_eq_inducedSatakeParameter (b : RamanujanSelberg.Pl K → Multiset ℂ) (v : RamanujanSelberg.Pl F) :
    (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}, (b w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))) = inducedSatakeParameter b v :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem ind_eq (f : RamanujanSelberg.Form K) (v : RamanujanSelberg.Pl F) (m : ℕ) : ind F (cuspFormDatum f) v m = ps (inducedSatakeParameter (sat f.φ) v) m := by
  rw [inducedSatakeParameter, ps_sum, ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ps_bind (deg_pos w)]
  rfl

theorem res_eq (f : RamanujanSelberg.Form F) (w : RamanujanSelberg.Pl K) (m : ℕ) :
    res K (cuspFormDatum f) w m = ps ((sat f.φ (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) m := by
  simp [res, cuspFormDatum, ps, Multiset.map_map, ← pow_mul]

theorem good_ae (f : RamanujanSelberg.Form K) (hf : Sph f.φ) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl K,
    w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ ∃ a, RamanujanSelberg.Sat w f.φ a :=
  RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ ((RamanujanSelberg.CuspFormVectorClauses.e_ae (F := F) (K := K)).and hf)

theorem ind_sum {f : RamanujanSelberg.Form K} {S : RamanujanSelberg.RealIsobaricSum F} (h : WeakInd f S) : IsSum S := by
  obtain ⟨hf, hU, -, hev⟩ := h
  refine ⟨hU, fun i => ?_⟩
  filter_upwards [hev, good_ae (F := F) f hf] with v hv hg
  exact ((isobaric_satake_iff hU v _).1 (hv (sat f.φ) fun w hw => ⟨(hg w hw).1, sat_spec (hg w hw).2⟩)).1 i

theorem isSum_of_weakBaseChange₂ {f : RamanujanSelberg.Form F} {S : RamanujanSelberg.RealIsobaricSum K} (h : WeakBC f S) : IsSum S := by
  obtain ⟨hf, hU, -, hev⟩ := h
  refine ⟨hU, fun i => ?_⟩
  filter_upwards [hev, under_ae (K := K) hf] with w hw hg
  obtain ⟨a, ha⟩ := hg
  exact ((isobaric_satake_iff hU w _).1 (hw a ha)).1 i

theorem ind_iff (f : RamanujanSelberg.Form K) (S : RamanujanSelberg.RealIsobaricSum F) (hf : Sph f.φ) (hS : IsSum S) :
    WeakInd f S ↔ EqAtAlmostAllPlaces (isobaricSumDatum S) (ind F (cuspFormDatum f)) := by
  refine ⟨fun ⟨_, _, _, hev⟩ => ?_, fun hAE => ?_⟩
  · show ∀ᶠ v in cofinite, _
    filter_upwards [hev, good_ae (F := F) f hf] with v hv hg
    intro m _
    have h : S.HasIsobaricSatakeParameters v (inducedSatakeParameter (sat f.φ) v) := by
      rw [← finsum_eq_inducedSatakeParameter]
      exact hv (sat f.φ) fun w hw => ⟨(hg w hw).1, sat_spec (hg w hw).2⟩
    rw [sumDatum_eq_powerSum_total hS.1, ind_eq, ((isobaric_satake_iff hS.1 v _).1 h).2]
  · have key : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, (∀ i, ∃ b, RamanujanSelberg.Sat v (S.f i).φ b) ∧
        (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ ∃ a, RamanujanSelberg.Sat w f.φ a) ∧
        tot S v = inducedSatakeParameter (sat f.φ) v := by
      filter_upwards [hAE, sph_all hS.2, good_ae (F := F) f hf] with v hv hs hg
      refine ⟨hs, hg, eq_of_ps (zero_tot hs) (zero_sum _ _ fun w hw => ?_) fun m hm => ?_⟩
      · exact zero_bind (deg_pos w) (sat_zero f.cusp.ne (sat_spec (hg w (under_eq hw)).2))
      · rw [← sumDatum_eq_powerSum_total hS.1, ← ind_eq]; exact hv m hm
    obtain ⟨v, hs, hg, he⟩ := key.exists
    refine ⟨hf, hS.1, ?_, ?_⟩
    · rw [← card_tot hs, he, inducedSatakeParameter, Multiset.card_sum, ← RamanujanSelberg.CuspFormVectorClauses.sum_f v fun w hw => (hg w hw).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [card_bind (deg_pos w), (sat_spec (hg w (under_eq hw)).2).1, mul_comm]
    · filter_upwards [key] with u hu
      obtain ⟨hs', -, he'⟩ := hu
      intro b hb
      refine (isobaric_satake_iff hS.1 u _).2 ⟨hs', ?_⟩
      refine (finsum_eq_inducedSatakeParameter b u).trans ?_
      rw [he', inducedSatakeParameter, inducedSatakeParameter]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [sat_eq f (hb w (under_eq hw)).2]

theorem weakBaseChange_iff_ae (f : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum K) (hf : Sph f.φ) (hS : IsSum S) :
    WeakBC f S ↔ EqAtAlmostAllPlaces (isobaricSumDatum S) (res K (cuspFormDatum f)) := by
  refine ⟨fun ⟨_, _, _, hev⟩ => ?_, fun hAE => ?_⟩
  · show ∀ᶠ w in cofinite, _
    filter_upwards [hev, under_ae (K := K) hf] with w hw hg
    intro m _
    rw [sumDatum_eq_powerSum_total hS.1, res_eq, ((isobaric_satake_iff hS.1 w _).1 (hw _ (sat_spec hg))).2]
  · have key : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, (∀ i, ∃ b, RamanujanSelberg.Sat w (S.f i).φ b) ∧
        (∃ a, RamanujanSelberg.Sat (w.under (𝓞 F)) f.φ a) ∧
        tot S w = (sat f.φ (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
      filter_upwards [hAE, sph_all hS.2, under_ae (K := K) hf] with w hw hs hg
      refine ⟨hs, hg, eq_of_ps (zero_tot hs) (fun h0 => ?_) fun m hm => ?_⟩
      · obtain ⟨z, hz, h0⟩ := Multiset.mem_map.1 h0
        exact sat_zero f.cusp.ne (sat_spec hg) ((pow_eq_zero_iff (deg_pos w).ne').1 h0 ▸ hz)
      · rw [← sumDatum_eq_powerSum_total hS.1, ← res_eq]; exact hw m hm
    obtain ⟨w, hs, hg, he⟩ := key.exists
    refine ⟨hf, hS.1, ?_, ?_⟩
    · rw [← card_tot hs, he, Multiset.card_map, (sat_spec hg).1]
    · filter_upwards [key] with u hu
      obtain ⟨hs', -, he'⟩ := hu
      intro a ha
      refine (isobaric_satake_iff hS.1 u _).2 ⟨hs', ?_⟩
      rw [he', sat_eq f ha]

end ArtinGaloisProofs.WeakTransferDataEquality

namespace ArtinGalois.Pair

theorem weakTransferIffDataEq_holds : WeakTransferIffDataEq := fun _ _ _ _ _ _ _ =>
  ⟨fun f S => ArtinGaloisProofs.WeakTransferDataEquality.ind_iff f S, fun f S => ArtinGaloisProofs.WeakTransferDataEquality.weakBaseChange_iff_ae f S,
    fun _ _ h => ArtinGaloisProofs.WeakTransferDataEquality.ind_sum h, fun _ _ h => ArtinGaloisProofs.WeakTransferDataEquality.isSum_of_weakBaseChange₂ h⟩

end ArtinGalois.Pair
