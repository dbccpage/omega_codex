import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Uniqueness

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace GenusZeroFamilyPoints

open B ProjectiveLineFamily

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

structure GenusZeroFamilyHypotheses (F : MarkedFamilyData p l n π) (PL : Set (ValuationSubring (HE.Cl K))) : Prop where
  hn : 3 ≤ n
  hp : p.Prime
  hl : l.Prime
  hpl : p ≠ l
  hc : CharP (HE.Cl K) p
  hnn : F.Fm.n = n
  hPL : F.Fm.PL = PL
  ha0 : ∀ u ∈ PL, ∀ i, F.Fm.a u (Fin.cast hnn.symm i) = Option.map Subtype.val (F.aK u i)
  ha : ∀ (g : HE.GK K) u, u ∈ PL → ∀ i, F.Fm.a (HE.act g u) i = Option.map (⇑g) (F.Fm.a u i)
  hN : ∀ u ∈ PL, PtNorm (F.aK u)
  hmem : ∀ (g : HE.GK K) u, u ∈ PL → HE.act g u ∈ PL
  fixes_primePowRootsOfUnity : ∀ m b (g : HE.GK K), g ∈ F.Fm.Gla m b → ∀ z : HE.Cl K, z ^ (l ^ b) = 1 → g z = z
  hze : ∀ b u, 1 ≤ b → u ∈ PL → IsPrimitiveRoot (F.Fm.ze b u) (l ^ b)

variable (F : MarkedFamilyData p l n π)
  (hP : ∀ s c, ∃ V : B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK s c) V)
  (hS : ∀ s, Set.range (fun c => placeOverPoint (F.aK s c) (hP s c)) = ptS (F.aK s))
  (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p)

theorem cusp_over (s : ValuationSubring (HE.Cl K)) (i : Fin n) :
    OverPt (F.aK s i) ((gOf F hP hS hk).S s i) := (hP s i).choose_spec

theorem place_off_cusps_over_finite_point {s : ValuationSubring (HE.Cl K)} {V : HPlace (kF (K := K) p) (RatFunc (kF (K := K) p))}
    {y : kF (K := K) p} (hV : OverPt (some y) V) (hy : ∀ i, F.aK s i ≠ some y) :
    PtQ (gOf F hP hS hk) s V.1 := by
  refine ⟨V.2.2, V.2.1, fun i h => hy i ?_⟩
  have hV' : V = (gOf F hP hS hk).S s i := Subtype.ext h
  rw [hV'] at hV
  exact RationalPlacesOverPoints.over_inj (cusp_over F hP hS hk s i) hV

def hpl {s : ValuationSubring (HE.Cl K)} {V : ValuationSubring (RatFunc (kF (K := K) p))}
    (hV : PtQ (gOf F hP hS hk) s V) : HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)) :=
  ⟨V, hV.2.1, hV.1⟩

theorem pt_fin {PL : Set (ValuationSubring (HE.Cl K))} (H : GenusZeroFamilyHypotheses F PL) {s : ValuationSubring (HE.Cl K)}
    (hs : s ∈ PL) {V : ValuationSubring (RatFunc (kF (K := K) p))} (hV : PtQ (gOf F hP hS hk) s V) :
    ∃ y : kF (K := K) p, OverPt (some y) (hpl F hP hS hk hV) ∧ ∀ i, F.aK s i ≠ some y := by
  haveI := FrobeniusFixedConstants.isAlgClosed_constantField (K := K) H.hp H.hc
  obtain ⟨x, hx⟩ := RationalPlacesOverPoints.over_all (hpl F hP hS hk hV)
  cases x with
  | none =>
    exfalso
    have hn := H.hn
    let i2 : Fin n := ⟨2, by omega⟩
    have h2 : F.aK s i2 = none := ((H.hN s hs).2 i2).2.2 rfl
    have hc2 := cusp_over F hP hS hk s i2
    rw [h2] at hc2
    exact hV.2.2 i2 (congrArg Subtype.val (place_over_point_unique _ none _ _ hx hc2))
  | some y =>
    refine ⟨y, hx, fun i hi => hV.2.2 i ?_⟩
    have hc2 := cusp_over F hP hS hk s i
    rw [hi] at hc2
    exact congrArg Subtype.val (place_over_point_unique _ _ _ _ hx hc2)

theorem aK_map_kEq_of_fixed {PL : Set (ValuationSubring (HE.Cl K))} (H : GenusZeroFamilyHypotheses F PL) {σ : HE.GK K}
    {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL) (hσ : HE.act σ s = s) (i : Fin n) :
    (F.aK s i).map (kEq hk σ) = F.aK s i := by
  have h1 := H.ha σ s hs (Fin.cast H.hnn.symm i)
  rw [hσ, H.ha0 s hs i] at h1
  apply Option.map_injective Subtype.val_injective
  rw [h1, Option.map_map, Option.map_map]
  rfl

theorem placeOffCusps_ptq_compat {PL : Set (ValuationSubring (HE.Cl K))} (H : GenusZeroFamilyHypotheses F PL) {s : ValuationSubring (HE.Cl K)}
    (hs : s ∈ PL) (θ : kF (K := K) p ≃+* kF (K := K) p) (hθ : ∀ i, (F.aK s i).map θ = F.aK s i)
    {V : ValuationSubring (RatFunc (kF (K := K) p))} (hV : PtQ (gOf F hP hS hk) s V) :
    PtQ (gOf F hP hS hk) s (V.comap (RatFuncPlaceTransport.tT θ).symm.toRingHom) := by
  obtain ⟨y, hy, hyc⟩ := pt_fin F hP hS hk H hs hV
  have ho := RatFuncPlaceTransport.tPl_over θ hy
  refine place_off_cusps_over_finite_point F hP hS hk (V := RatFuncPlaceTransport.tPl θ (hpl F hP hS hk hV)) ho fun i hi => hyc i ?_
  have h1 := hθ i
  rw [hi] at h1 ⊢
  simp only [Option.map_some, Option.some.injEq] at h1 ⊢
  exact θ.injective h1

theorem placeOffCusps_ptq_compat_aux {PL : Set (ValuationSubring (HE.Cl K))} {s : ValuationSubring (HE.Cl K)}
    (θ : kF (K := K) p ≃+* kF (K := K) p) (hθ : ∀ i, (F.aK s i).map θ = F.aK s i)
    {V : ValuationSubring (RatFunc (kF (K := K) p))}
    (hV : PtQ (gOf F hP hS hk) s (V.comap (RatFuncPlaceTransport.tT θ).symm.toRingHom)) : PtQ (gOf F hP hS hk) s V := by
  refine ⟨fun h => hV.1 ?_, fun c => ?_, fun i h => hV.2.2 i ?_⟩
  · rw [h]; ext x
    change (RatFuncPlaceTransport.tT θ).symm x ∈ (⊤ : ValuationSubring (RatFunc (kF (K := K) p))) ↔ x ∈ (⊤ : ValuationSubring (RatFunc (kF (K := K) p)))
    exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => ValuationSubring.mem_top _⟩
  · have := hV.2.1 (θ c)
    change (RatFuncPlaceTransport.tT θ).symm (algebraMap _ (RatFunc (kF (K := K) p)) (θ c)) ∈ V at this
    change algebraMap _ (RatFunc (kF (K := K) p)) c ∈ V
    rwa [RatFuncPlaceTransport.tT_symm_C, RingEquiv.symm_apply_apply] at this
  · have ho := RatFuncPlaceTransport.tPl_over θ (cusp_over F hP hS hk s i)
    rw [hθ i] at ho
    have he := place_over_point_unique _ _ _ _ ho (cusp_over F hP hS hk s i)
    rw [h]
    exact congrArg Subtype.val he

variable {PL : Set (ValuationSubring (HE.Cl K))} {Gla : ℕ → ℕ → Subgroup (HE.GK K)} {m b : ℕ}

theorem offCusps_iff_map_frobenius_pow (H : GenusZeroFamilyHypotheses F PL) (w : FrobeniusWitness (gOf F hP hS hk) PL Gla m b) (j : ℕ) :
    ∀ V, PtQ (gOf F hP hS hk) w.s V ↔
      PtQ (gOf F hP hS hk) w.s (valuationSubringMapEquiv ((gOf F hP hS hk).tr (w.g ^ j) w.s w.s (w.hpow j)) V) := by
  intro V
  have hθ := aK_map_kEq_of_fixed F hk H w.hs (w.hpow j)
  exact ⟨placeOffCusps_ptq_compat F hP hS hk H w.hs _ hθ, placeOffCusps_ptq_compat_aux F hP hS hk (PL := PL) _ hθ⟩

theorem frobeniusOnPoints_val (H : GenusZeroFamilyHypotheses F PL) (w : FrobeniusWitness (gOf F hP hS hk) PL Gla m b) (d' : ℕ) (V : PtG w) :
    (frG w d' V).1 = V.1.comap (RatFuncPlaceTransport.tT (kEq hk (w.g ^ (d' / w.d)))).symm.toRingHom := by
  unfold frG
  rw [dif_pos (offCusps_iff_map_frobenius_pow F hP hS hk H w (d' / w.d))]
  rfl

theorem frobeniusOnPoints_fixed (H : GenusZeroFamilyHypotheses F PL) (w : FrobeniusWitness (gOf F hP hS hk) PL Gla m b) (d' : ℕ) (V : PtG w)
    {y : kF (K := K) p} (hy : OverPt (some y) (hpl F hP hS hk V.2)) :
    frG w d' V = V ↔ kEq hk (w.g ^ (d' / w.d)) y = y := by
  constructor
  · intro h
    have ho := RatFuncPlaceTransport.tPl_over (kEq hk (w.g ^ (d' / w.d))) hy
    have he : RatFuncPlaceTransport.tPl (kEq hk (w.g ^ (d' / w.d))) (hpl F hP hS hk V.2) = hpl F hP hS hk V.2 :=
      Subtype.ext ((frobeniusOnPoints_val F hP hS hk H w d' V).symm.trans (congrArg Subtype.val h))
    rw [he] at ho
    exact Option.some_injective _ (RationalPlacesOverPoints.over_inj ho hy)
  · intro h
    have ho := RatFuncPlaceTransport.tPl_over (kEq hk (w.g ^ (d' / w.d))) hy
    change OverPt (some (kEq hk (w.g ^ (d' / w.d)) y)) _ at ho
    rw [h] at ho
    have he := place_over_point_unique _ _ _ _ ho hy
    apply Subtype.ext
    rw [frobeniusOnPoints_val F hP hS hk H w d' V]
    exact congrArg Subtype.val he

theorem kEq_pow (H : GenusZeroFamilyHypotheses F PL) (w : FrobeniusWitness (gOf F hP hS hk) PL Gla m b) {j : ℕ} (hj : 1 ≤ j)
    (y : kF (K := K) p) : ((kEq hk (w.g ^ j) y : kF (K := K) p) : HE.Cl K) = (y : HE.Cl K) ^ (p ^ (w.d * j)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  haveI := H.hc
  haveI : Fact p.Prime := ⟨H.hp⟩
  exact FrobeniusOnClosureConstants.frobenius_apply_constantField H.hp H.hc (frobenius_pow_succ w.hFr k) y

end GenusZeroFamilyPoints
end HR
end G
end PadicSections
