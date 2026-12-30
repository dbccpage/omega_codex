import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Axis
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open R hiding Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

variable (D) in
@[ext] structure Lev where
  S : Set (Place p)
  level : IsLevel D.K.toSubgroup S
  cStable : D.CStable S
  good : ∀ w ∈ S, w ∉ pPlaces p → D.Good w ∧ w.IsDeep D.K

namespace Lev

instance : SemilatticeSup (Lev D) where
  __ := PartialOrder.lift Lev.S fun _ _ => Lev.ext
  sup a b := ⟨a.S ∪ b.S, a.level.union b.level.1, fun w => Or.imp (a.cStable w) (b.cStable w), fun w h => h.elim (a.good w) (b.good w)⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset

theorem cStable_pPlaces (D : Setting p) : D.CStable (pPlaces p) := (isLevel_pPlaces ⊤).stable _ trivial

instance : OrderBot (Lev D) where
  bot := ⟨pPlaces p, isLevel_pPlaces _, cStable_pPlaces D, fun _ h k => (k h).elim⟩
  bot_le a := a.level.2

instance (S : Lev D) : IsFiniteZpModule p (D.T S.S) := D.zpFinite_T S.level.1

theorem exists_hom_of_isAnticyclotomic {S} {h : D.GK → ℚ_[p]} (H : IsAnticyclotomicChar D.K.toSubgroup D.c S h) :
    ∃ l : D.T S →ₜ* Multiplicative ℚ_[p], ∀ g, l (D.toT S g) = .ofAdd (h g) := by
  refine BaseAux.descend (H := Multiplicative ℚ_[p]) (D.toT S) toTor_surjective ⟨.mk' (fun g => .ofAdd (h g)) H.map_mul, H.continuous⟩ fun g e => ?_
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn H.continuous.continuousOn
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (show (1 : ℝ) < p from mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨k, hk⟩ : ∃ k : D.GK → ℤ_[p], ∀ g, k g = p ^ n * h g := ⟨fun g => ⟨p ^ n * h g, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ ((hb g trivial).trans hn.le) (by positivity)⟩, fun _ => rfl⟩
  have := toTor_eq_one.mp e k ⟨continuous_induced_rng.mpr ((H.continuous.const_mul _).congr fun g => (hk g).symm),
    fun a b => PadicInt.ext (by simp [hk, H.map_mul, mul_add]), fun w a g b => PadicInt.ext (by simp [hk, H.unram w a g b]),
    fun a b e => PadicInt.ext (by simp [hk, H.conj a b e])⟩
  exact show h g = 0 by simpa [this, NeZero.ne p] using hk g

instance hasEll (S : Lev D) : D.B.HasEll (L := D.K) (D.toT S.S) := by
  have n : D.c ∉ D.B.LimitFieldOfE := by rw [← D.E_eq]; exact D.c_notMem_E
  obtain ⟨l, e⟩ := exists_hom_of_isAnticyclotomic (D := D) (S := S.S) (h := (D.B.ell ·)) ⟨(D.B.ellRestrict D.K).continuous, map_mul (D.B.ellRestrict D.K),
    fun w h _ => D.B.ell_unr (h <| S.level.2 ·), fun g h e => by simp [e, D.B.ell_conj, Base.sign, n]⟩
  exact D.B.hasEll_mk l e

abbrev edge (S : Lev D) : Edge p (D.T S.S) := D.B.edge (L := D.K) (D.toT S.S)

variable {S S' : Lev D}

theorem isHom (h : S ≤ S') : S'.edge.IsHom S.edge (Tor.map _ D.c (show S.S ⊆ S'.S from h)) := by
  refine ⟨fun _ m => (iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.mpr fun g hg =>
    Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨g, hg, rfl⟩) : S'.edge.D ≤ S.edge.D.comap (Tor.map _ D.c (show S.S ⊆ S'.S from h)).toMonoidHom) m,
    toTor_surjective.forall.mpr fun g _ => ?_⟩
  exact ((S.hasEll.ellOn_apply g).trans (S'.hasEll.ellOn_apply g).symm).congr_left

variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]

abbrev res (h : S ≤ S') : S'.edge.𝔸 Λ →+* S.edge.𝔸 Λ := Edge.map (isHom h) (.id Λ)

variable (S S') in
def eulerFactorSubmonoid : Submonoid (Iwasawa Λ (D.T S.S)) := .closure
  {x | ∃ w ∈ S'.S \ S.S, ∃ (φ : D.GK) (P : Polynomial Λ), w.IsFrob D.K φ ∧ P.coeff 0 = 1 ∧ x = P.aeval (Iwasawa.of Λ (D.toT S.S φ))}

end Lev
end ArtinSoluble.L.LagrangianBundles
