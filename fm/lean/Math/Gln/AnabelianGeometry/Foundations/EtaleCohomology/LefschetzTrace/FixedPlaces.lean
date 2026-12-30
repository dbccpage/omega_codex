import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.ChosenPlaces

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section PlC

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {a : ℕ} {dg : X.I → ℕ} {gF : X.I → X.G}

def fixedPlacesOver (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)) (γ : X.G) (v0 : ValuationSubring X.F) :
    Set (HPlace (kF (K := K) p) L) :=
  {V | CurveTraceFormula.phFix (rs γ) V ∧ ∃ w : ValuationSubring (HE.Cl K),
    w.comap (algebraMap L (HE.Cl K)) = V.1 ∧ w.comap (algebraMap X.F (HE.Cl K)) = v0}

def conjFrobeniusPlace (h : GeometricFunctionFieldClauses p l X L S rs) (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G) (v : X.I) (i : ℕ) :
    HPlace (kF (K := K) p) L :=
  placeUnderClosure h (HE.act (g0 ^ i).1 (frobeniusPlaceOver hFz v)) (comap_act_frobeniusPlaceOver_ne_top hFz g0 v i)

theorem card_fixedPlaces (h : GeometricFunctionFieldClauses p l X L S rs) (hOK : X.IsAdmissibleCurve p a) (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (γ : X.G) (k : ℕ)
    (hk : 1 ≤ k) (hγ : ∀ c ∈ HE.kSet (K := K) p, γ.1 c = c ^ p ^ (a * k)) (v : X.I) :
    (fixedPlacesOver rs γ v.1).ncard = if dg v ∣ k then dg v else 0 :=
  (h.2.2.2.2.2.2.2.2.2.2 a hOK).2.2 dg gF hFz γ k v hk hγ

theorem group_pow_apply_constant (g0 : X.G) (hg0 : ∀ c ∈ HE.kSet (K := K) p, g0.1 c = c ^ p ^ a) (k : ℕ) :
    ∀ c ∈ HE.kSet (K := K) p, (g0 ^ k).1 c = c ^ p ^ (a * k) :=
  pow_apply_constant g0.1 a hg0 k

theorem restriction_preserves_towerBase (h : GeometricFunctionFieldClauses p l X L S rs) (γ : X.G) (k : ℕ) (hk : 1 ≤ k)
    (hγ : ∀ c ∈ HE.kSet (K := K) p, γ.1 c = c ^ p ^ k) (y : L) :
    ∃ z : L, rs γ (algebraMap L _ y) = algebraMap L _ z :=
  (h.2.2.2.2.2.2.2.2.2.1 γ k hk hγ).2.1 y

theorem place_fixed_pow (γ : X.G) (hpres : ∀ y : L, ∃ z : L, rs γ (algebraMap L _ y) = algebraMap L _ z)
    (x : HPlace (kF (K := K) p) L) (hx : CurveTraceFormula.phFix (rs γ) x) (k : ℕ) : CurveTraceFormula.phFix (rs (γ ^ k)) x := by
  induction k with
  | zero =>
    intro a b hab
    rw [pow_zero, map_one] at hab
    rw [(algebraMap L (twT (kF (K := K) p) L (HE.Cl K) l S)).injective hab]
  | succ k ih =>
    intro a b hab
    obtain ⟨c, hc⟩ := hpres a
    rw [pow_succ, map_mul] at hab
    change rs (γ ^ k) (rs γ (algebraMap L _ a)) = _ at hab
    rw [hc] at hab
    exact (hx a c hc).trans (ih c b hab)

theorem fixedPlacesOver_notS (h : GeometricFunctionFieldClauses p l X L S rs) (w : ValuationSubring (HE.Cl K))
    (hv : w.comap (algebraMap X.F (HE.Cl K)) ≠ ⊤) (hS : w.comap (algebraMap X.F (HE.Cl K)) ∉ X.S)
    (V : HPlace (kF (K := K) p) L) (hV : w.comap (algebraMap L (HE.Cl K)) = V.1) : V ∉ S := by
  rw [h.2.2.2.2.2.1 w V hV, not_not]
  refine ⟨fun e => hv ?_, hS⟩
  rw [e]; ext y; simp

end PlC

section PlC2

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {a : ℕ} {dg : X.I → ℕ} {gF : X.I → X.G}

theorem chosenPlace_mem_fixedPlaces (h : GeometricFunctionFieldClauses p l X L S rs) (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G)
    (hg0 : ∀ c ∈ HE.kSet (K := K) p, g0.1 c = c ^ p ^ a) {n : ℕ} {v : X.I} (hd : dg v ∣ n) (i : ℕ) :
    conjFrobeniusPlace h hFz g0 v i ∈ fixedPlacesOver rs (g0 ^ n) v.1 ∧ conjFrobeniusPlace h hFz g0 v i ∉ S := by
  refine ⟨⟨towerPlace_phFix _ _ _ _ (towerPlaceUnderClosure_lies_placeUnderClosure h _ _) (conjFrobenius_keeps h hFz g0 hg0 hd i),
    HE.act (g0 ^ i).1 (frobeniusPlaceOver hFz v), rfl, by rw [comap_act_eq_of_mem_group, (frobeniusPlaceOver_spec hFz v).1]⟩, ?_⟩
  refine fixedPlacesOver_notS h _ (comap_act_frobeniusPlaceOver_ne_top hFz g0 v i) ?_ _ rfl
  rw [comap_act_eq_of_mem_group, (frobeniusPlaceOver_spec hFz v).1]; exact v.2.2

theorem chosenPlace_injective (h : GeometricFunctionFieldClauses p l X L S rs) (hOK : X.IsAdmissibleCurve p a) (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G)
    (hg0 : ∀ c ∈ HE.kSet (K := K) p, g0.1 c = c ^ p ^ a) (v : X.I) {i i' : ℕ} (hii : i < i') (hi' : i' < dg v) :
    conjFrobeniusPlace h hFz g0 v i ≠ conjFrobeniusPlace h hFz g0 v i' := by
  intro heq
  have ha : 1 ≤ a := hOK.2.2.1
  set e := i' - i with he_def
  have he1 : 1 ≤ e := by omega
  have he : e < dg v := by omega
  set w := frobeniusPlaceOver hFz v
  have eq1 : ∀ c : L, algebraMap L (HE.Cl K) c ∈ HE.act (g0 ^ i).1 w ↔ algebraMap L (HE.Cl K) c ∈ HE.act (g0 ^ i').1 w := by
    intro c
    have := congrArg (fun V : HPlace (kF (K := K) p) L => c ∈ V.1) heq
    simpa [conjFrobeniusPlace, placeUnderClosure, ValuationSubring.mem_comap] using this
  have hx : conjFrobeniusPlace h hFz g0 v i ∈ fixedPlacesOver rs (g0 ^ e) v.1 := by
    refine ⟨fun a' b hab => ?_, HE.act (g0 ^ i).1 w, rfl, by rw [comap_act_eq_of_mem_group, (frobeniusPlaceOver_spec hFz v).1]⟩
    have hb : algebraMap L (HE.Cl K) b = (g0 ^ e).1 (algebraMap L (HE.Cl K) a') := by
      have := congrArg (fun t : twT (kF (K := K) p) L (HE.Cl K) l S => (t : HE.Cl K)) hab
      rw [h.2.2.2.2.2.2.1] at this
      exact this.symm
    change algebraMap L (HE.Cl K) a' ∈ HE.act (g0 ^ i).1 w ↔ algebraMap L (HE.Cl K) b ∈ HE.act (g0 ^ i).1 w
    rw [eq1 b, hb]
    simp only [HE.act, ValuationSubring.mem_comap]
    rw [show i' = e + i by omega, pow_add]
    change _ ↔ (g0 ^ i).1.symm ((g0 ^ e).1.symm ((g0 ^ e).1 (algebraMap L (HE.Cl K) a'))) ∈ w
    rw [AlgEquiv.symm_apply_apply]
    exact Iff.rfl
  have hpres := restriction_preserves_towerBase h (g0 ^ e) (a * e) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    (group_pow_apply_constant g0 hg0 e)
  have hsub : fixedPlacesOver rs (g0 ^ e) v.1 ⊆ fixedPlacesOver rs (g0 ^ (e * dg v)) v.1 := by
    rintro V ⟨hV, hw⟩
    refine ⟨?_, hw⟩
    rw [pow_mul]
    exact place_fixed_pow _ hpres V hV _
  have norms_le_uniformBound := card_fixedPlaces h hOK hFz (g0 ^ (e * dg v)) (e * dg v) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    (group_pow_apply_constant g0 hg0 _) v
  rw [if_pos (Dvd.intro_left e rfl)] at norms_le_uniformBound
  have hfin : (fixedPlacesOver rs (g0 ^ (e * dg v)) v.1).Finite := Set.finite_of_ncard_pos (by omega)
  have hsmall := card_fixedPlaces h hOK hFz (g0 ^ e) e he1 (group_pow_apply_constant g0 hg0 e) v
  rw [if_neg (Nat.not_dvd_of_pos_of_lt he1 he)] at hsmall
  have := (Set.ncard_eq_zero (hfin.subset hsub)).1 hsmall
  rw [this] at hx; exact hx

end PlC2

end AffineCurveCorrespondences
end G
end PadicSections
