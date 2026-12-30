import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.Statements
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.GaloisActionOnPlaces

noncomputable section

namespace PadicSections
namespace G
namespace OrbitRepresentativeChoice

open B HR FrobeniusDatumAction GaloisActionValuationRings
open Classical

variable {p l n g : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* HE.GK K} {c : Fin n → π.ker} {S₀ : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))}

theorem stable (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (g₁ : HE.GK K) {s : ValuationSubring (HE.Cl K)}
    (hs : s ∈ PL) : HE.act g₁ s ∈ PL :=
  hy.2.2.2.2.2.2.2.2.2.1.2.1 g₁ s hs

theorem stable_iff (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (g₁ : HE.GK K) (s : ValuationSubring (HE.Cl K)) :
    HE.act g₁ s ∈ PL ↔ s ∈ PL :=
  ⟨fun h => by simpa [act_inv] using stable hy g₁⁻¹ h, stable hy g₁⟩

theorem surj (hy : AllGeneraHypotheses p l n g π c PL ka S₀) : Function.Surjective π := hy.2.2.2.2.2.1

theorem nonempty (hy : AllGeneraHypotheses p l n g π c PL ka S₀) : ∃ u, u ∈ PL := by
  obtain ⟨u, hu, -⟩ := hy.2.2.2.2.2.2.2.2.2.1.2.2 ⊤ isOpen_univ Subgroup.normal_top 1 ∅ Set.finite_empty
  exact ⟨u, hu⟩

def orb (s : ValuationSubring (HE.Cl K)) : Set (ValuationSubring (HE.Cl K)) := {t | ∃ g₁ : HE.GK K, HE.act g₁ s = t}

theorem orb_act (g₁ : HE.GK K) (s : ValuationSubring (HE.Cl K)) : orb (HE.act g₁ s) = orb s := by
  ext t
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k * g₁, act_mul _ _ _⟩
  · rintro ⟨k, rfl⟩; exact ⟨k * g₁⁻¹, by rw [act_mul, act_inv]⟩

theorem self_mem_orb (s : ValuationSubring (HE.Cl K)) : s ∈ orb s := ⟨1, act_one s⟩

def rp (s : ValuationSubring (HE.Cl K)) : ValuationSubring (HE.Cl K) :=
  @Classical.epsilon _ ⟨s⟩ (fun t => t ∈ orb s)

theorem representative_mem_orb (s : ValuationSubring (HE.Cl K)) : rp s ∈ orb s :=
  @Classical.epsilon_spec _ (fun t => t ∈ orb s) ⟨s, self_mem_orb s⟩

theorem orbitRepresentative_act₂ (g₁ : HE.GK K) (s : ValuationSubring (HE.Cl K)) : rp (HE.act g₁ s) = rp s := by
  unfold rp; rw [orb_act]

def rep (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (s : ValuationSubring (HE.Cl K)) : PL :=
  if hs : s ∈ PL then ⟨rp s, by
      obtain ⟨k, hk⟩ := representative_mem_orb s
      rw [← hk]; exact stable hy k hs⟩
  else ⟨(nonempty hy).choose, (nonempty hy).choose_spec⟩

theorem rep_act (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (g₁ : HE.GK K) (s : ValuationSubring (HE.Cl K)) :
    rep hy (HE.act g₁ s) = rep hy s := by
  unfold rep
  by_cases hs : s ∈ PL
  · rw [dif_pos ((stable_iff hy g₁ s).2 hs), dif_pos hs]
    exact Subtype.ext (orbitRepresentative_act₂ g₁ s)
  · rw [dif_neg (fun h => hs ((stable_iff hy g₁ s).1 h)), dif_neg hs]

theorem rep_eq (hy : AllGeneraHypotheses p l n g π c PL ka S₀) {g₁ : HE.GK K} {s s' : ValuationSubring (HE.Cl K)}
    (h : HE.act g₁ s = s') : rep hy s = rep hy s' := by
  rw [← h, rep_act]

theorem rep_ex (hy : AllGeneraHypotheses p l n g π c PL ka S₀) {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL) :
    ∃ k : HE.GK K, HE.act k (rep hy s).1 = s := by
  obtain ⟨k, hk⟩ := representative_mem_orb s
  refine ⟨k⁻¹, ?_⟩
  unfold rep; rw [dif_pos hs]
  show HE.act k⁻¹ (rp s) = s
  rw [← hk, act_inv]

def gs (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (s : ValuationSubring (HE.Cl K)) : HE.GK K :=
  if hs : s ∈ PL then (rep_ex hy hs).choose else 1

theorem act_orbitRepresentative_eq (hy : AllGeneraHypotheses p l n g π c PL ka S₀) {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL) :
    HE.act (gs hy s) (rep hy s).1 = s := by
  unfold gs; rw [dif_pos hs]; exact (rep_ex hy hs).choose_spec

def es (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (s : ValuationSubring (HE.Cl K)) : E :=
  (surj hy (gs hy s)).choose

theorem proj_es_eq_gs (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (s : ValuationSubring (HE.Cl K)) :
    π (es hy s) = gs hy s := (surj hy (gs hy s)).choose_spec

theorem hmem (hy : AllGeneraHypotheses p l n g π c PL ka S₀) {g₁ : HE.GK K} {s s' : ValuationSubring (HE.Cl K)}
    (hs : s ∈ PL) (h : HE.act g₁ s = s') :
    HE.act ((gs hy s')⁻¹ * g₁ * gs hy s) (rep hy s).1 = (rep hy s).1 := by
  have hs' : s' ∈ PL := h ▸ stable hy g₁ hs
  rw [act_mul, act_mul, act_orbitRepresentative_eq hy hs, h]
  have e1 : HE.act (gs hy s')⁻¹ s' = HE.act (gs hy s')⁻¹ (HE.act (gs hy s') (rep hy s').1) := by
    rw [act_orbitRepresentative_eq hy hs']
  rw [e1, act_inv, rep_eq hy h]

theorem dat_ne (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (u : ValuationSubring (HE.Cl K)) (hu : u ∈ PL) :
    Nonempty (Dat p l n g π c u) := by
  obtain ⟨d, hD, L, A, fL, fA, aL, aA, S, hC, al, hM, ph, hF, hK, e, hFr, hR⟩ :=
    hy.2.2.2.2.2.2.2.2.2.2 u hu
  exact ⟨@Dat.mk p l n g K _ E _ _ _ π c u d L A fL fA aL aA S hC al hM ph hF hK e hFr hR hD⟩

def dat (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (r : PL) : Dat p l n g π c r.1 :=
  Classical.choice (dat_ne hy r.1 r.2)

def curveCastEquiv (hy : AllGeneraHypotheses p l n g π c PL ka S₀) {r r' : PL} (e : r = r') : (dat hy r).L ≃+* (dat hy r').L := by
  subst e; exact RingEquiv.refl _

theorem curveCastEquiv_self (hy : AllGeneraHypotheses p l n g π c PL ka S₀) {r : PL} (e : r = r) (x : (dat hy r).L) :
    curveCastEquiv hy e x = x := rfl

theorem curveCastEquiv_algebraMap (hy : AllGeneraHypotheses p l n g π c PL ka S₀) {r r' : PL} (e : r = r') (z : kF (K := K) p) :
    curveCastEquiv hy e (algebraMap _ _ z) = algebraMap _ _ z := by
  subst e; rfl

theorem curveCastEquiv_curveCastEquiv (hy : AllGeneraHypotheses p l n g π c PL ka S₀) {r r' r'' : PL} (e : r = r') (e' : r' = r'')
    (e'' : r = r'') (x : (dat hy r).L) : curveCastEquiv hy e' (curveCastEquiv hy e x) = curveCastEquiv hy e'' x := by
  subst e; subst e'; rfl

end OrbitRepresentativeChoice
end G
end PadicSections
