import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.TensorWithDihedral
section
variable {F : Type} [Field F] [NumberField F]

theorem aut_sum (D : DecompositionFacts F) (l : List (Fam F)) : (∀ d ∈ l, IsCuspidalFamily d) → Aut l.sum := by
  induction l with
  | nil => intro _; simpa using D.zero
  | cons e m ih =>
    intro h
    rw [List.sum_cons]
    exact D.add _ _ (D.ofCusp _ (h e (by simp))) (ih fun x hx => h x (by simp [hx]))

theorem self_pos (L : SatakeFamilyIdentities₂ F) (D : DecompositionFacts F) (P : Pairing F) {Y : Fam F} {n : ℕ} (hY : Aut Y) (hn : 0 < n)
    (hr : Rank Y n) : 1 ≤ homPoleOrder Y Y := by
  obtain ⟨l, hl, hi⟩ := D.list Y hY
  cases l with
  | nil =>
    exfalso
    have h0 : Rank (0 : Fam F) n := L.rankI _ _ n (by simpa using hi) hr
    have h1 : Rank (0 : Fam F) 0 := Eventually.of_forall fun v => by simp
    have := D.rankU _ _ _ h0 h1
    omega
  | cons d m =>
    have hd := hl d (by simp)
    have hm := aut_sum D m fun x hx => hl x (by simp [hx])
    have hda := D.ofCusp d hd
    rw [List.sum_cons] at hi
    rw [P.iso Y Y (d + m.sum) (d + m.sum) hi hi, P.addL _ _ _ hda hm (D.add _ _ hda hm),
      P.addR _ _ _ hda hda hm, P.cusp d d hd hd, if_pos (L.refl d)]
    omega

theorem tw_inv {μ : Pl F → ℂ} (hz : ∀ᶠ v in cofinite, μ v ≠ 0) (x : Fam F) : Iso (tw μ⁻¹ (tw μ x)) x := by
  filter_upwards [hz] with v hv
  simp [tw, Multiset.map_map, inv_mul_cancel_left₀ hv]

theorem gal_two {F K : Type} [Field F] [Field K] [Algebra F K] (h2 : Module.finrank F K = 2)
    (σ : Gal(K/F)) (hσ : σ ≠ 1) : IsGalois F K ∧ ∀ x : Gal(K/F), x = 1 ∨ x = σ := by
  haveI : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  have hle : Fintype.card Gal(K/F) ≤ 2 := by
    rw [← h2]
    exact AlgEquiv.card_le
  have hge : 2 ≤ Fintype.card Gal(K/F) := by
    have := Finset.card_le_univ ({1, σ} : Finset Gal(K/F))
    rwa [Finset.card_pair hσ.symm] at this
  refine ⟨IsGalois.of_card_aut_eq_finrank F K (by rw [Nat.card_eq_fintype_card, h2]; omega), fun x => ?_⟩
  by_contra h
  push_neg at h
  have := Finset.card_le_univ ({1, σ, x} : Finset Gal(K/F))
  rw [Finset.card_eq_three.2 ⟨1, σ, x, hσ.symm, h.1.symm, h.2.symm, rfl⟩] at this
  omega

end
end TransferCuspidality.TensorWithDihedral
namespace TransferCuspidality

theorem tenDih : CuspidalityInputs → AdjunctionInExtensions → PrimeCyclicExtensions → DihedralTensorCuspCriterion := by
  intro k A Y0 F K _ _ _ _ _ adm h2 σ hσ a μ ha hμ
  obtain ⟨hgal, hx⟩ := TensorWithDihedral.gal_two h2 σ hσ
  have hp : (Module.finrank F K).Prime := by rw [h2]; exact Nat.prime_two
  obtain ⟨c1, c6, -, -⟩ := Y0 F K adm hgal hp
  have AD : Adj F K := A F K
  have LK : SatakeFamilyIdentities₂ K := k.l0 K
  have LF : SatakeFamilyIdentities₂ F := k.l0 F
  have L1 : BaseChangeSatakeIdentities F K := k.l1 F K
  have L2 : GaloisConjugateSatakeIdentities F K := k.l2 F K
  have DF : DecompositionFacts F := k.dec F
  have DK : DecompositionFacts K := k.dec K
  have PF : Pairing F := k.pr F
  have PK : Pairing K := k.pr K
  obtain ⟨-, -, hO⟩ := k.ops K
  have hO' := hO
  obtain ⟨-, -, -, hz⟩ := hO _ hμ
  have hz' : ∀ᶠ w in cofinite, μ w ≠ 0 := by
    filter_upwards [hz] with w hw h0
    exact hw.1 (by simp [h0])
  have hμi : IsUnitaryHeckeCharacter₂ μ⁻¹ := (DK.chr μ hμ).2.1
  have hb : Aut (bc K a) := AD.bc c6 a (DF.ofCusp a ha)
  set Y : Fam K := tw μ (bc K a) with hYdef
  have hY : Aut Y := DK.twA _ μ hμ hb
  have hAY : Aut (automorphicInductionSatake F Y) := AD.ai c1 Y hY
  have hT : tensorSatake a (automorphicInductionSatake F fun w => {μ w}) = automorphicInductionSatake F Y := by
    rw [LF.comm, L1.proj, hYdef, LK.twE]
    rfl
  rw [hT]
  obtain ⟨n, hn, hr⟩ := DF.rankC a ha
  have hrY : Rank Y n := by
    have := LK.rank_tensorSatake _ _ 1 n (LK.rankS μ) (L1.rank_baseChangeSatake a n hr)
    rw [one_mul, ← LK.twE] at this
    exact this
  have h1 : 1 ≤ homPoleOrder Y Y := TensorWithDihedral.self_pos LK DK PK hY hn hrY
  choose c hc using fun s => L2.ex s Y
  have hc1 : Iso Y (c 1) := (L2.one _ _).1 (hc 1)
  have hcσ : Aut (c σ) := ((AD.conj σ Y _ (hc σ)).1 hY)
  have hsum : homPoleOrder (automorphicInductionSatake F Y) (automorphicInductionSatake F Y) = homPoleOrder Y Y + homPoleOrder Y (c σ) := by
    rw [AD.gal hgal Y Y c hY hY hc, Fintype.sum_eq_add 1 σ hσ.symm
      (fun x h => absurd (hx x) (by tauto)), PK.iso Y (c 1) Y Y (LK.refl Y) (LK.symm _ _ hc1)]
  constructor
  · intro hC
    have e1 := (PF.crit _ hAY).1 hC
    have hYY : homPoleOrder Y Y = 1 := by omega
    have hYc : homPoleOrder Y (c σ) = 0 := by omega
    have hCY : IsCuspidalFamily Y := (PK.crit Y hY).2 hYY
    refine ⟨DK.isoC _ _ (TensorWithDihedral.tw_inv hz' _) ((hO' Y hCY).2.2.1 _ hμi), fun hcon => ?_⟩
    have hi : Iso (c σ) Y := ((L2.uniq σ Y (c σ) Y (hc σ)).1 hcon)
    have := PK.iso Y (c σ) Y Y (LK.refl Y) hi
    omega
  · rintro ⟨hCb, hnc⟩
    have hCY : IsCuspidalFamily Y := (hO' _ hCb).2.2.1 _ hμ
    have hCc : IsCuspidalFamily (c σ) := (AD.conj σ Y _ (hc σ)).2 hCY
    have hYY : homPoleOrder Y Y = 1 := (PK.crit Y hY).1 hCY
    have hni : ¬ Iso Y (c σ) := fun h =>
      hnc ((L2.uniq σ Y (c σ) Y (hc σ)).2 (LK.symm _ _ h))
    have hYc : homPoleOrder Y (c σ) = 0 := by rw [PK.cusp _ _ hCY hCc, if_neg hni]
    exact (PF.crit _ hAY).2 (by omega)

end TransferCuspidality
