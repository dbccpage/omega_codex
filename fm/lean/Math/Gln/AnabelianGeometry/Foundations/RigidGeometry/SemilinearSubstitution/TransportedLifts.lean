import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.TransportedLiftsStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.DiscPermutation
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section ExistsTransportedLifts
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem existsTransportedLifts_red_pow (M : GaussModel b F) (i : Fin M.n) {x : F} (hx : x ∈ M.V i) (n : ℕ) :
    M.red i (x ^ n) = M.red i x ^ n := by
  unfold GaussModel.red
  rw [dif_pos (pow_mem hx n), dif_pos hx, ← map_pow]
  rfl

theorem existsTransportedLifts_val_pow {Q : HPlace Ω F} {a : F} {c : Ω} (h : Val Q a c) (n : ℕ) : Val Q (a ^ n) (c ^ n) := by
  show Q.1.valuation (a ^ n - algebraMap Ω F (c ^ n)) < 1
  have hc : algebraMap Ω F c ∈ Q.1 := Q.2.1 c
  have h1 : a - algebraMap Ω F c ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 (le_of_lt h)
  have ha : a ∈ Q.1 := by simpa using Q.1.add_mem _ _ h1 hc
  have hs : (∑ i ∈ Finset.range n, a ^ i * algebraMap Ω F c ^ (n - 1 - i)) ∈ Q.1 :=
    Q.1.sum_mem fun i _ => Q.1.mul_mem _ _ (Q.1.pow_mem ha _) (Q.1.pow_mem hc _)
  have hs' := (Q.1.valuation_le_one_iff _).2 hs
  have h' : Q.1.valuation (a - algebraMap Ω F c) < 1 := h
  rw [map_pow, ← geom_sum₂_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hs') h'

theorem existsTransportedLifts_val_inv (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (hs : OnK s g) (Q : HPlace Ω F) {x : F} {c : Ω}
    (h : Val (HPlace.push s Q) x c) : Val Q (s.σ.symm x) (g.symm c) := by
  show Q.1.valuation (s.σ.symm x - algebraMap Ω F (g.symm c)) < 1
  have e : s.σ.symm x - algebraMap Ω F (g.symm c) = s.σ.symm (x - algebraMap Ω F c) := by
    rw [map_sub]; congr 1
    rw [RingEquiv.eq_symm_apply, hs (g.symm c), RingEquiv.apply_symm_apply]
  rw [e]
  have h' : (HPlace.push s Q).1.valuation (x - algebraMap Ω F c) < 1 := h
  have h2 := (HPlace.push_lt_iff s Q (x - algebraMap Ω F c) 1).1 (by rw [map_one]; exact h')
  rwa [map_one, map_one] at h2

theorem preservesIntegralConstants_of_onK_of_iso (M : GaussModel b F) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l) (hs : OnK s g)
    (hg : ∀ c, b.j (g c) = σ (b.j c)) (hσ : Iso σ) (ht : s.σ M.t = M.t) : PreservesIntegralConstants b M.t s.σ :=
  preservesIntegralConstants_of_kAut b M.t s (fun c => ⟨g c, hs c, by rw [b.ok.2.2.1, b.ok.2.2.1, hg, hσ (b.j c)]⟩) ht

end ExistsTransportedLifts

section U5Lx2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem existsTransportedLifts_part (X : ModelInDiscsAtInfinity M τ C) (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) {i i' : Fin M.n}
    (hV : ∀ z, z ∈ M.V i' ↔ s.σ z ∈ M.V i) (j : Fin (r + 1)) (hj : (X.w j).1 = i') :
    (X.w (ImageDisc X he j)).1 = i := by
  apply M.ff.2.2.1
  ext a
  constructor
  · intro ha
    have h1 := mem_valuationRing_of_map_mem_imageDisc X he j (s.σ.symm a) (by simpa using ha)
    rw [hj, hV] at h1
    simpa using h1
  · intro ha
    have h1 : s.σ.symm a ∈ M.V (X.w j).1 := by rw [hj, hV]; simpa using ha
    simpa using map_mem_valuationRing_imageDisc X he j _ h1

theorem existsTransportedLifts_reg (X : ModelInDiscsAtInfinity M τ C) (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (j : Fin (r + 1)) (x : F)
    (hx : ∀ n < (0 : ℤ), C.co (X.ex x) (ImageDisc X he j) n = 0) (N : ℕ) :
    ∀ n < (0 : ℤ), C.co (X.ex (s.σ.symm x ^ N)) j n = 0 := by
  apply ((X.xp.2.2 _).2.2.2 j).2.1.1
  intro P hP
  have h1 := ((X.xp.2.2 x).2.2.2 _).2.1.2 hx _ (push_place_over_imageDisc X s he j P hP)
  have h2 : s.σ.symm x ∈ P.1 := h1
  exact P.1.pow_mem h2 N

theorem existsTransportedLifts_val (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {x : F} (hreg : ∀ n < (0 : ℤ), C.co (X.ex x) j n = 0)
    {w : Ω} (hw : ‖b.j w‖ < 1) : ∃ c, Val (X.Q j w) x c ∧ b.j c = C.ev (X.ex x) j (b.j w) := by
  have : IsAlgClosed Ω := b.ok.1.1
  have hmem : x ∈ (X.Q j w).1 := ((X.xp.2.2 x).2.2.2 j).2.1.2 hreg _ ((((X.pt j w hw).1 (X.Q j w)).1 rfl).1)
  obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex M.ff.1 (X.Q j w) hmem
  exact ⟨c, hc, (X.pt j w hw).2.2.1 x c hreg hc⟩

end U5Lx2

theorem existsTransportedLifts_holds : ExistsTransportedLifts := by
  intro l f r _ k ρ R Ω κ F _ _ _ _ _ P b a M τ S X s g σ m i i' Φ hΦa hs hg hσ ht hV hred v x y hv hreg
  have he := preservesIntegralConstants_of_onK_of_iso M s g σ hs hg hσ ht
  have hmem : ∀ z, z ∈ M.V i → s.σ.symm z ^ l ^ m ∈ M.V i' := fun z hz =>
    pow_mem ((hV _).2 (by simpa using hz)) _
  have hr : ∀ z, z ∈ M.V i → M.red i' (s.σ.symm z ^ l ^ m) = Φ (M.red i z) := fun z hz => by
    rw [existsTransportedLifts_red_pow M i' ((hV _).2 (by simpa using hz)), hred]
  have hpart := fun j hj => existsTransportedLifts_part X s he hV j hj
  refine ⟨⟨hmem x hv.1, hmem y hv.2.1, ?_⟩, fun j hj => ?_, ?_⟩
  · rw [hr x hv.1, hr y hv.2.1]; exact coords_legendrePointMap Φ hΦa hv.2.2
  · have hp := hpart j hj
    exact fun n hn => ⟨existsTransportedLifts_reg X s he j x (fun n hn => (hreg _ hp n hn).1) _ n hn,
      existsTransportedLifts_reg X s he j y (fun n hn => (hreg _ hp n hn).2) _ n hn⟩
  · intro j j1 z z1 hj hz hz1 hQ
    have hp := hpart j hj
    have hov := push_place_over_imageDisc X s he j _ ((((X.pt j z hz).1 (X.Q j z)).1 rfl).1)
    rw [hQ] at hov
    have hj1 : ImageDisc X he j = j1 := disc_eq_of_place_over X _ ((((X.pt j1 z1 hz1).1 (X.Q j1 z1)).1 rfl).1) hov
    subst hj1
    have key : ∀ w : F, (∀ n < (0 : ℤ), S.C.co (X.ex w) (ImageDisc X he j) n = 0) →
        S.C.ev (X.ex (s.σ.symm w ^ l ^ m)) j (b.j z) =
          σ.symm (S.C.ev (X.ex w) (ImageDisc X he j) (b.j z1)) ^ l ^ m := by
      intro w hwr
      obtain ⟨c1, hc1, hb1⟩ := existsTransportedLifts_val X _ hwr hz1
      have hv1 := existsTransportedLifts_val_inv s g hs (X.Q j z) (by rw [hQ]; exact hc1)
      have hv2 := existsTransportedLifts_val_pow hv1 (l ^ m)
      rw [← (X.pt j z hz).2.2.1 _ _ (existsTransportedLifts_reg X s he j w hwr _) hv2, map_pow, ← hb1]
      congr 1
      rw [RingEquiv.eq_symm_apply, ← hg, RingEquiv.apply_symm_apply]
    exact ⟨hp, key x (fun n hn => (hreg _ hp n hn).1), key y (fun n hn => (hreg _ hp n hn).2)⟩

end PadicSections.G.LocalCurveModels
