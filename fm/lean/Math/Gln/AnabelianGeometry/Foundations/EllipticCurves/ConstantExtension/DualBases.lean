import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.Pullback
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ConstantExtensionPoints
section T
variable {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem exists_placeMap_classMap (hX1 : X1) (hXt : IsConstantFieldExtension₄ l κ F K L) : ∃ (ψ : Pic κ F →+ Pic K L) (Wp : HPlace κ F → HPlace K L),
    (∀ W, (Wp W).1.comap (algebraMap F L) = W.1) ∧
    (∀ Q : HPlace K L, Q.1.comap (algebraMap F L) ≠ ⊤ → ∃ W, Wp W = Q) ∧
    (∀ W t, IsUnif W t → IsUnif (Wp W) (algebraMap F L t)) ∧
    (∀ W, ψ (QuotientAddGroup.mk (Finsupp.single W 1)) = QuotientAddGroup.mk (Finsupp.single (Wp W) 1)) := by
  obtain ⟨⟨ψ, -, hW⟩, -, -⟩ := hX1 l κ F K L hXt
  have hx := hXt.2.2.2.2.2.2.2.2
  let Wp : HPlace κ F → HPlace K L := fun W => (hW W).1.exists.choose
  have hWp : ∀ W, (Wp W).1.comap (algebraMap F L) = W.1 := fun W => (hW W).1.exists.choose_spec
  refine ⟨ψ, Wp, hWp, fun Q hQ => ?_, fun W t ht => ((hW W).2 (Wp W) (hWp W)).1 t ht,
    fun W => ((hW W).2 (Wp W) (hWp W)).2⟩
  let W : HPlace κ F := ⟨Q.1.comap (algebraMap F L), fun c => by
    rw [ValuationSubring.mem_comap, hx]; exact Q.2.1 _, hQ⟩
  exact ⟨W, (hW W).1.unique (hWp W) rfl⟩

theorem classMap_mem_degree_zero (ψ : Pic κ F →+ Pic K L) (Wp : HPlace κ F → HPlace K L)
    (hψ : ∀ W, ψ (QuotientAddGroup.mk (Finsupp.single W 1)) = QuotientAddGroup.mk (Finsupp.single (Wp W) 1)) :
    ∀ y ∈ P0 κ F, ψ y ∈ P0 K L := by
  intro y hy
  have : (P0 κ F).map ψ ≤ P0 K L := by
    rw [P0, AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨Q, Q', rfl⟩, rfl⟩
    apply AddSubgroup.subset_closure
    refine ⟨Wp Q, Wp Q', ?_⟩
    unfold df
    rw [QuotientAddGroup.mk_sub, map_sub, hψ, hψ, ← QuotientAddGroup.mk_sub]
  exact this ⟨y, hy, rfl⟩

def pushforwardHom₂ (hE2 : E2) {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (a : K) (hL : IsFunField K L) (ha : IsLegendreParameter a) :
    PtL a L →+ (Pic K L →+ Pt a) :=
  AddMonoidHom.mk' (pu a) (fun u v => (hE2 K L a hL ha u).2.1 v)


omit [Algebra κ F] [Algebra K L] [Algebra F L] in
theorem constantPoint_nsmul (a : κ) (c : ℕ) (P : Pt a) : (ct a (c • P) : PtL a K) = c • (ct a P : PtL a K) :=
  map_nsmul (AddMonoidHom.mk' (fun P : Pt a => (ct a P : PtL a K)) (fun P Q => ct_add₂ P Q)) c P

theorem x2e_X2 (hT0 : T0) (hT1 : T1) (hX1 : X1) (hE2 : E2) (hE3 : E3) : X2 := by
  intro l κ F K L _ _ _ _ _ _ _ _ a ε n N u u' φ hXt hS hφ hDb
  obtain ⟨-, -, hκ, -, hK, hF, hL, hE, hx⟩ := id hXt
  have := hκ; have := hK
  obtain ⟨ψ, Wp, hWp, hsurj, hU, hψ⟩ := exists_placeMap_classMap hX1 hXt
  have ha : IsLegendreParameter a := hS.1
  have haK : IsLegendreParameter (algebraMap κ K a) := ok_algebraMap_of_ok₂ a ha
  obtain ⟨hN, hDu, hD3⟩ := hDb
  have hrt : ∀ v0, HasCoordsIn₂ (Set.range (algebraMap F L)) (φ v0) := fun v0 => by rw [hφ]; exact hasCoordsIn_range_image _ (hx a) v0
  have hnc : ∀ v0, IsNonconstantPoint a v0 → IsNonconstantPoint (algebraMap κ K a) (φ v0) := fun v0 h => by rw [hφ]; exact isNonconstantPoint_image hx hE a v0 h
  have hpu : ∀ v0 x, pu _ (φ v0) (ψ x) = ct a (pu a v0 x) := fun v0 x => by
    rw [hφ]; exact pushforward_image_eq_constPoint hx hE2 hF hL a ha ψ Wp hWp hψ v0 x
  have hpl : ∀ i P, pl _ (φ (u i)) (ct a P) = ψ (pl a (u i) P) := fun i P => by
    rw [hφ]; exact pullback_class_constantExtension hx hE3 hF hL hE a ha ψ Wp hWp hsurj hU hψ (u i) (hDu i).2.2.1 P
  have hadd : ∀ v w, φ (v + w) = φ v + φ w := fun v w => by rw [hφ, hφ, hφ]; exact LtL_existsEquivariantCorrespondence_im_add _ (hx a) v w
  have hct : ∀ c, φ (ct a c) = ct _ (ct a c : PtL a K) := fun c => by rw [hφ]; exact image_constPoint hx a c
  let ΦH : PtL a F →+ PtL (algebraMap κ K a) L := AddMonoidHom.mk' φ hadd
  refine ⟨hN, fun i => ⟨hrt _, hrt _, hnc _ (hDu i).2.2.1, ?_⟩, ?_⟩
  · intro j P
    obtain ⟨r, hr⟩ := (hT1 l κ F K L hXt a ε hS _ (hrt (u' i))).1 _ (hrt (u j)) (hnc _ (hDu j).2.2.1)
    have hcP : ∀ {M : Type} [AddCommMonoid M] (Q : M), (if i = j then N • Q else 0) = (if i = j then N else 0) • Q := by
      intro M _ Q; split_ifs <;> simp
    have hval : ∀ P0 : Pt a, pu _ (φ (u' i)) (pl _ (φ (u j)) (ct a P0)) = (if i = j then N else 0) • (ct a P0 : PtL a K) := by
      intro P0; rw [hpl, hpu, (hDu i).2.2.2 j P0, hcP, constantPoint_nsmul]
    have e1 : ∀ X : Pt (algebraMap κ K a), ((show AddMonoid.End (Pt (algebraMap κ K a)) from l ^ r • (pu _ (φ (u' i))).comp (pl _ (φ (u j)))) -
        (l ^ r * (if i = j then N else 0)) • (1 : AddMonoid.End (Pt (algebraMap κ K a)))) X =
        l ^ r • pu _ (φ (u' i)) (pl _ (φ (u j)) X) - (l ^ r * (if i = j then N else 0)) • X := fun X => rfl
    have hz := eq_zero_of_apply_constPoint_eq_zero hT0 a ha _ ((isRationalEndomorphism_sub_mul_surjective hT0 a haK).2 _ _ hr (isRationalEndomorphism_nsmul_one₂ hT0 a haK (l ^ r * (if i = j then N else 0)))).1
      (fun P0 => by rw [e1, hval, ← smul_smul, sub_self])
    have hQ := DFunLike.congr_fun hz P
    rw [e1, show (0 : AddMonoid.End (Pt (algebraMap κ K a))) P = 0 from rfl, sub_eq_zero, ← smul_smul] at hQ
    simp only [Function.comp_apply]
    rw [hcP]; exact pow_smul_injective_of_supersingular hS r _ _ hQ
  · intro v hv x hx0
    simp only [Function.comp_apply]
    obtain ⟨v0, rfl⟩ : ∃ v0, v = φ v0 := by
      obtain ⟨v0, e⟩ := exists_eq_image_of_hasCoordsIn_range (algebraMap F L) (hx a) v hv; exact ⟨v0, by rw [e, hφ]⟩
    have hT1v := hT1 l κ F K L hXt a ε hS _ (hrt v0)
    choose r hr using fun i => hT1v.1 _ (hrt (u i)) (hnc _ (hDu i).2.2.1)
    have hRe : ∀ i, IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K))
        (show AddMonoid.End (Pt (algebraMap κ K a)) from (l ^ (∑ k, r k)) • (pu _ (φ v0)).comp (pl _ (φ (u i)))) := by
      intro i
      have hle : r i ≤ ∑ k, r k := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have e : (show AddMonoid.End (Pt (algebraMap κ K a)) from (l ^ (∑ k, r k)) • (pu _ (φ v0)).comp (pl _ (φ (u i)))) =
          ((l ^ (∑ k, r k - r i)) • (1 : AddMonoid.End (Pt (algebraMap κ K a)))) *
            (show AddMonoid.End (Pt (algebraMap κ K a)) from (l ^ r i) • (pu _ (φ v0)).comp (pl _ (φ (u i)))) := by
        refine DFunLike.ext _ _ (fun Q => ?_)
        show l ^ (∑ k, r k) • pu _ (φ v0) (pl _ (φ (u i)) Q) = l ^ (∑ k, r k - r i) • (l ^ r i • pu _ (φ v0) (pl _ (φ (u i)) Q))
        rw [smul_smul, ← pow_add, Nat.sub_add_cancel hle]
      rw [e]; exact ((isRationalEndomorphism_sub_mul_surjective hT0 a haK).2 _ _ (isRationalEndomorphism_nsmul_one₂ hT0 a haK _) (hr i)).2.1
    choose w hwRt hw using fun i => (hT1 l κ F K L hXt a ε hS _ (hrt (u' i))).2 _ (hRe i)
    choose w0 hw0 using fun i => exists_eq_image_of_hasCoordsIn_range (algebraMap F L) (hx a) (w i) (hwRt i)
    have hw0' : ∀ i, w i = φ (w0 i) := fun i => by rw [hw0 i, hφ]
    set R := ∑ k, r k with hR
    let W0 : PtL a F := (l ^ R * N) • v0 - ∑ i, w0 i
    let puK := pushforwardHom₂ hE2 (algebraMap κ K a) hL haK
    have hpuW : ∀ x ∈ P0 K L, pu _ (φ W0) x = (l ^ R) • pu _ (φ v0) (N • x - ∑ i, pl _ (φ (u i)) (pu _ (φ (u' i)) x)) := by
      intro x hx
      have e0 : φ W0 = (l ^ R * N) • φ v0 - ∑ i, w i := by
        show ΦH W0 = _
        rw [map_sub, map_nsmul, map_sum]; simp only [hw0']; rfl
      have e2 : pu _ (φ W0) = puK (φ W0) := rfl
      have e3 : ∀ i, puK (w i) x = l ^ R • pu _ (φ v0) (pl _ (φ (u i)) (pu _ (φ (u' i)) x)) := fun i => hw i x hx
      rw [e2, e0, map_sub, map_nsmul, map_sum, AddMonoidHom.sub_apply, AddMonoidHom.finsetSum_apply]
      simp only [e3]
      rw [map_sub, map_nsmul, map_sum, smul_sub, Finset.smul_sum, smul_smul]
      rfl
    have hncW : ¬ IsNonconstantPoint a W0 := (hE2 κ F a hF ha W0).2.2.mpr (fun y hy => by
      apply point_image_injective (algebraMap κ K) rfl
      show ct a (pu a W0 y) = (ct a 0 : PtL a K)
      rw [constPoint_zero, ← hpu W0 y, hpuW _ (classMap_mem_degree_zero ψ Wp hψ y hy)]
      simp only [hpu, hpl]
      rw [← map_nsmul ψ, ← map_sum ψ, ← map_sub ψ, hpu, hD3 v0 (fun _ _ _ => ⟨trivial, trivial⟩) y hy, constPoint_zero, smul_zero])
    obtain ⟨c0, hc0⟩ : W0 ∈ Set.range (ct a) := not_not.mp hncW
    have hncL : ¬ IsNonconstantPoint (algebraMap κ K a) (φ W0) := fun h => h ⟨ct a c0, by rw [← hc0, hct]⟩
    have hz := (hE2 K L _ hL haK (φ W0)).2.2.mp hncL x hx0
    rw [hpuW x hx0] at hz
    exact pow_smul_injective_of_supersingular hS R _ 0 (by rw [hz, smul_zero])

end T
end ConstantExtensionPoints

theorem X2_of (hT0 : T0) (hT1 : T1) (hX1 : X1) (hE2 : E2) (hE3 : E3) : X2 := ConstantExtensionPoints.x2e_X2 hT0 hT1 hX1 hE2 hE3

end PadicSections.G.LocalCurveModels
