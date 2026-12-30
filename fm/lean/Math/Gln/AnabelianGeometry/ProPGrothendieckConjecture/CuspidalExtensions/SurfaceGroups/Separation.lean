import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.SeparatingCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.TwistedTripleProduct

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem exists_symplectic_sum_eq {R : Type} [Field R] {g : ℕ} (x y : Fin g → R) (h : ∃ i, x i ≠ 0 ∨ y i ≠ 0) (r : R) :
    ∃ u v : Fin g → R, ∑ i, (x i * v i - y i * u i) = r := by
  obtain ⟨i, h | h⟩ := h
  · refine ⟨0, Pi.single i (r / x i), ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp; field_simp
  · refine ⟨Pi.single i (-r / y i), 0, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp; field_simp

theorem centralExtensionSplitsIndexP_of_basicProperties (hK : SurfaceGroupBasicProperties) : CentralExtensionSplitsIndexP := by
  intro p _ g Q _ _ _ S e D D' _ _ _ π z t he he1 hD hπ hz hzp hk ht
  obtain ⟨ζ, hζ⟩ := exists_zmod_hom_apply_eq_of_pow_eq_one (p := p) (⟨z, hz⟩ : Subgroup.center D) (Subtype.ext hzp) (ofAdd 1) (by simp)
  have hc : ∀ k : ℤ, centralCharacter ζ (k : ZMod p) = z ^ k := fun k => by
    have : ofAdd (k : ZMod p) = ofAdd (1 : ZMod p) ^ k := by rw [← ofAdd_zsmul]; simp
    rw [centralCharacter, this, map_zpow, hζ]; rfl
  have hπc : ∀ r, π (centralCharacter ζ r) = 1 := fun r => by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
    rw [hc, ← MonoidHom.mem_ker, hk]; exact Subgroup.zpow_mem_zpowers z k
  choose σ hσ using hπ
  have h1 : rel (fun i => σ (t (S.a i))) (fun i => σ (t (S.b i))) (fun i : Fin 0 => σ (t (S.c i (ofAdd 1)))) ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_surface_relator₄]
    simp only [hσ]
    rw [← map_surface_relator₄, S.one, map_one]
  rw [hk] at h1
  obtain ⟨k, hk1⟩ := Subgroup.mem_zpowers_iff.1 h1
  have h2 : ∃ i, toAdd (e (S.a i)) ≠ 0 ∨ toAdd (e (S.b i)) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact he1 (closed_surface_locallyConstant_hom_ext hK.1 S e 1 he (IsLocallyConstant.const 1) (fun i => (hn i).1) (fun i => (hn i).2))
  obtain ⟨u, v, huv⟩ := exists_symplectic_sum_eq _ _ h2 ((-k : ℤ) : ZMod p)
  have : Finite (TwistedTripleGroup ζ) := Finite.of_equiv _ (twistedTripleEquivProd ζ).symm
  have hG : IsPGroup p (TwistedTripleGroup ζ) := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hD
    refine IsPGroup.of_card (n := n + 2) ?_
    rw [Nat.card_congr (twistedTripleEquivProd ζ), Nat.card_prod, Nat.card_prod, Nat.card_zmod, hn]; ring
  obtain ⟨T, ⟨hT, ha, hb, -⟩, -⟩ := S.univ (TwistedTripleGroup ζ) hG (fun i => ⟨σ (t (S.a i)), toAdd (e (S.a i)), u i⟩)
    (fun i => ⟨σ (t (S.b i)), toAdd (e (S.b i)), v i⟩) (fun _ => 1) (by
      rw [twistedTripleGroup_relator ζ _ _ _ (fun i : Fin 0 => σ (t (S.c i (ofAdd 1))))]
      simp only [huv, hc, ← hk1]
      simp [twistedTripleGroup_one_def])
  let p1 : TwistedTripleGroup ζ →* D' := MonoidHom.mk' (fun x => π x.d) fun x y => by simp [twistedTripleGroup_mul_def, hπc]
  let p2 : TwistedTripleGroup ζ →* Multiplicative (ZMod p) := MonoidHom.mk' (fun x => ofAdd x.e) fun x y => rfl
  have e1 := closed_surface_locallyConstant_hom_ext hK.1 S (p1.comp T) t (hT.comp p1) ht (fun i => by simp [p1, ha, hσ]) (fun i => by simp [p1, hb, hσ])
  have e2 := closed_surface_locallyConstant_hom_ext hK.1 S (p2.comp T) e (hT.comp p2) he (fun i => by simp [p2, ha]) (fun i => by simp [p2, hb])
  have h0 : ∀ x : e.ker, (T x).e = 0 := fun x => by
    have h3 : e x = 1 := x.2
    rw [← DFunLike.congr_fun e2 (x : Q)] at h3
    exact h3
  refine ⟨MonoidHom.mk' (fun x => (T x).d) fun x y => ?_, ?_, fun x => DFunLike.congr_fun e1 (x : Q)⟩
  · simp [twistedTripleGroup_mul_def, h0, centralCharacter_zero]
  · exact (hT.comp TwistedTripleGroup.d).comp_continuous continuous_subtype_val
end ProPGrothendieck.CuspidalExtension
