import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.Versality.DualArrowCount

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YVersal1
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {ρ : MatRep F.G ι k}
  {M : MatRep F.G κ k} {M' : MatRep F.G κ' k}

def dbl (P : (κ' → k) →ₗ[k] κ → k) : (κ' ⊕ κ' → k) →ₗ[k] κ ⊕ κ → k where
  toFun x := Sum.elim (P (x ∘ Sum.inl)) (P (x ∘ Sum.inr))
  map_add' x y := by
    rw [show (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl, show (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr from rfl,
      map_add, map_add]
    ext (i | i) <;> rfl
  map_smul' c x := by
    rw [show (c • x) ∘ Sum.inl = c • (x ∘ Sum.inl) from rfl, show (c • x) ∘ Sum.inr = c • (x ∘ Sum.inr) from rfl, map_smul, map_smul]
    ext (i | i) <;> rfl

theorem dbl_comm {ξ : F.G → k} (h : ∀ g g', ξ (g * g') = ξ g + ξ g') {P : (κ' → k) →ₗ[k] κ → k}
    (hP : ∀ g x, P (M' g *ᵥ x) = M g *ᵥ P x) (g : F.G) (x : κ' ⊕ κ' → k) :
    dbl P (thick M' ξ g *ᵥ x) = thick M ξ g *ᵥ dbl P x := by
  show Sum.elim _ _ = _ *ᵥ Sum.elim _ _
  rw [thick_elim h, thick_inl h, thick_inr h, map_add, map_smul, hP, hP]

set_option maxHeartbeats 1000000 in
theorem eventually_versal (hρ : ρ.IsRep A S.set) (pl : Plain ρ) (hF : F.F1) (hS : S.L1)
    (h0 : ∀ v ∈ S.primes, localInv ρ.lin v.place = ⊥ ∧ localInv ρ.dual.lin v.place = ⊥) :
    ∀ᶠ T in big F, S ≤ T → (∀ w ∈ T.primes \ S.primes, (ρ (frob w) - 1).det ≠ 0) →
      IsVersal A T ρ {g | ∃ v ∈ S.primes, g ∈ Dec v} := by
  have hs := sigma_mem (k := k) S
  have g1 : Gone ρ S := gone_of fun v hv => (h0 v hv).1
  have g2 : Gone ρ.dual S := gone_of fun v hv => (h0 v hv).2
  have := finiteDimensional_selmerCocycles₂ hρ (S.set \ E.P)
  let Wd : Submodule k (F.G → ι → k) := LinearMap.range ((Arr A ρ S).subtype ∘ₗ down (A := A) (M := ρ) (S := S) hs.1)
  have hR : LinearMap.range (cobd ρ.lin) ≤ Wd := by
    rintro _ ⟨x, rfl⟩
    exact cobd_mem_range hs hρ x
  have hW : Wd ≤ Arr A ρ S := by
    rintro _ ⟨f, rfl⟩
    exact (down hs.1 f).2
  have := Submodule.finiteDimensional_of_le hW
  obtain ⟨nb, β, hnb, βind⟩ := exists_rel_basis hR
  obtain ⟨na, α, hna, αind⟩ := exists_rel_basis hW
  choose u hu using fun x => (β x).2
  have hWd : finrank k Wd = finrank k (LinearMap.range (down (A := A) (M := ρ) (S := S) hs.1)) := by
    exact (LinearEquiv.ofEq _ _ (LinearMap.range_comp _ _)).finrank_eq.trans (Submodule.finrank_map_subtype_eq _ _)
  have cR := finrank_range_cobd g1
  have c1 := finrank_levelArrows hρ g1
  have hr2 := thick_isRep hρ hs
  have c2 := finrank_levelArrows hr2 (thick_gone hs.1 g1)
  have c3 := finrank_thick hs hρ g1
  rw [Fintype.card_sum] at c2
  set M := Blk ρ hs.1 na nb with hMdef
  have hM : M.IsRep A S.set := tw_isRep hρ hs
  have gM : Gone M S := tw_gone g1
  have gM' : Gone M.dual S := by rw [hMdef, Blk, tw_dual]; exact tw_gone g2
  let bb : F.G → ι × Idx na nb → k := fun g => ∑ s, singleCopyEmbedding s ((α s).1 g) + ∑ x, doubleCopyEmbedding x ((u x).1 g)
  have hbb : bb ∈ Arr A M S := by
    have e : bb = ∑ s, (fun g => singleCopyEmbedding s ((α s).1 g)) + ∑ x, (fun g => doubleCopyEmbedding x ((u x).1 g)) := by
      funext g; simp [bb, Finset.sum_apply]
    rw [e]
    exact add_mem (sum_mem fun s _ => push _ (singleCopyEmbedding_mulVec s) (α s).2) (sum_mem fun x _ => push _ (doubleCopyEmbedding_mulVec x) (u x).2)
  have bu : ∀ x g, (u x).1 g ∘ Sum.inr = (β x).1 g := fun x g => congrFun (hu x) g
  have bi : ∀ (a : Idx na nb → k) (m : ι → k),
      (∀ g, F.ε g = 1 → ∀ i, ∑ s, a s * bb g (i, s) = (ρ g *ᵥ m - m) i) → a = 0 := by
    intro a m h
    have αlaw : ∀ s g g', (α s).1 (g * g') = (α s).1 g + ρ g *ᵥ (α s).1 g' := fun s g g' => (α s).2.1.mul g g'
    have βlaw : ∀ x g g', (β x).1 (g * g') = (β x).1 g + ρ g *ᵥ (β x).1 g' := fun x g g' => (hW (β x).2).1.mul g g'
    have ulaw : ∀ x g g', (u x).1 (g * g') ∘ Sum.inl =
        (u x).1 g ∘ Sum.inl + (ρ g *ᵥ ((u x).1 g' ∘ Sum.inl) + sigma F k g • (ρ g *ᵥ (β x).1 g')) := fun x g g' => by
      rw [(u x).2.1.mul g g', ← bu x g', ← thick_inl hs.1]
      rfl
    let w : F.G → ι → k := fun g => ∑ s, a (.inl s) • (α s).1 g + ∑ x, a (.inr (.inl x)) • ((u x).1 g ∘ Sum.inl) +
      ∑ x, a (.inr (.inr x)) • (β x).1 g - (ρ g *ᵥ m - m)
    let v : F.G → ι → k := fun g => ∑ x, a (.inr (.inl x)) • (β x).1 g
    have hv : ∀ g g', v (g * g') = v g + ρ g *ᵥ v g' := fun g g' => by
      simp only [v, βlaw, smul_add, Finset.sum_add_distrib, mulVec_sum, mulVec_smul]
    have hw : ∀ g g', w (g * g') = w g + ρ g *ᵥ w g' + sigma F k g • (ρ g *ᵥ v g') := fun g g' => by
      simp only [w, v, αlaw, βlaw, ulaw, smul_add, Finset.sum_add_distrib, mulVec_sum, mulVec_smul, mulVec_add, mulVec_sub,
        mulVec_mulVec, map_mul, Finset.smul_sum, smul_comm (sigma F k g)]
      abel
    have hw0 : ∀ γ, F.ε γ = 1 → w γ = 0 := fun γ hγ => by
      refine sub_eq_zero.2 (funext fun i => ?_)
      rw [← h γ hγ i]
      simp [Fintype.sum_sum_type, bb, singleCopyEmbedding, doubleCopyEmbedding, Finset.sum_apply, ← bu, add_assoc]
    obtain ⟨y, hy⟩ := bottom_cobd pl hv hw hw0
    have a1 : (fun x => a (.inr (.inl x))) = 0 := βind _ ⟨y, funext fun g => by
      rw [Finset.sum_apply]; exact (hy g).symm⟩
    have v0 : ∀ g, v g = 0 := fun g => Finset.sum_eq_zero fun x _ => by rw [show a (.inr (.inl x)) = 0 from congrFun a1 x, zero_smul]
    have wz := zero_of_gamma pl (h := w) (fun g g' => by rw [hw, v0, mulVec_zero, smul_zero, add_zero]) hw0
    have e : ∑ s, a (.inl s) • ((α s : F.G → ι → k)) + ∑ x, a (.inr (.inr x)) • ((β x : F.G → ι → k)) = cobd ρ.lin m :=
      funext fun g => sub_eq_zero.1 <| by
        rw [← wz g]
        simp [w, Finset.sum_apply, show ∀ x, a (.inr (.inl x)) = 0 from congrFun a1]
    have a0 : (fun s => a (.inl s)) = 0 := αind _ <| by
      rw [eq_sub_of_add_eq e]
      exact Wd.sub_mem (hR ⟨m, rfl⟩) (sum_mem fun x _ => Wd.smul_mem _ (β x).2)
    have a2 : (fun x => a (.inr (.inr x))) = 0 := βind _ ⟨m, by
      rw [← e]
      simp [show ∀ s, a (.inl s) = 0 from congrFun a0]⟩
    funext s
    rcases s with s | s | s
    exacts [congrFun a0 s, congrFun a1 s, congrFun a2 s]
  have := finiteDimensional_selmerCocycles₂ hM.dual (S.set \ (S.set \ E.P))
  obtain ⟨r, c, hr, cind⟩ := exists_rel_basis (hM.dual.range_cobd_le (A := A) (S.set \ (S.set \ E.P)))
  have hcount : r = selmerCorank A S ρ ^ 2 + nb ^ 2 := by
    have d1 := finrank_range_cobd gM'
    have d2 := finrank_dual hM gM gM'
    have d3 : finrank k (Arr A M S) = na * finrank k (Arr A ρ S) + nb * finrank k (Arr A (thick ρ (sigma F k)) S) :=
      finrank_blk hρ hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at d1
    rw [d1, d2, d3] at hr
    have ha : na + nb = selmerCorank A S ρ := by omega
    have ht : selmerCorank A S (thick ρ (sigma F k)) = selmerCorank A S ρ + nb := by omega
    rw [c1, c2, ht, ← ha] at hr
    rw [← ha]
    nlinarith [hr]
  have hpair : ∀ i, ∀ v ∈ S.primes, pairAt A bb (c i).1 v = 0 := fun i v hv =>
    pair_zero hM le_rfl (ξ := 0) (b := fun _ => 0) (by simp) (push topMap (topMap_comm (by simp)) hbb) hv (fun _ _ => rfl) (c i).2
  have H := Plain.eventually_moves (A := A) hρ pl hF hS (r := Fin r) hM
    (fun g hg => tw_eq_of_zero (eps_sigma hg)) hbb.1 bi (c := fun i => (c i).1) (fun i => (c i).2.1) cind hpair
  filter_upwards [H] with T hT le hreg
  obtain ⟨ξ, inj, hξ⟩ := hT le
  have gT := gone_up g1 hreg
  have eT1 : selmerCorank A T ρ = selmerCorank A S ρ := finrank_selmerCorank_up hρ g1 le hreg
  have eT2 : selmerCorank A T (thick ρ (sigma F k)) = selmerCorank A S (thick ρ (sigma F k)) :=
    finrank_selmerCorank_up hr2 (thick_gone hs.1 g1) le (thick_reg hs.1 hreg)
  refine ⟨selmerCorank A S ρ, nb, LinearMap.range ξ, eT1, by omega, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; exact (hξ a).1
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hcount]
  · rintro _ ⟨a, rfl⟩ g ⟨v, hv, hg⟩; exact (hξ a).2.1 v hv g hg
  rintro _ ⟨a, rfl⟩ hm hm'
  obtain ⟨hhom, hzero, hunr, hlift⟩ := hξ a
  choose α' hα using fun s => exists_lift hhom (hρ.mono le) gT (hm.trans (by rw [eT1]))
    (show (α s).1 ∈ Arr A ρ T by rw [levelArrows_eq_of_regular hρ le hreg]; exact (α s).2)
  choose u' hu' using fun x => exists_lift hhom (hr2.mono le) (thick_gone hs.1 gT) (by omega)
    (show (u x).1 ∈ Arr A (thick ρ (sigma F k)) T by rw [levelArrows_eq_of_regular hr2 le (thick_reg hs.1 hreg)]; exact (u x).2)
  let b' : F.G → ι × Idx na nb → k := fun g => ∑ s, singleCopyEmbedding s (α' s g) + ∑ x, doubleCopyEmbedding x (u' x g)
  have hb' : (fun g => Sum.elim (b' g) (bb g)) ∈ Arr A (thick M (ξ a)) T := by
    have e : (fun g => Sum.elim (b' g) (bb g)) = ∑ s, (fun g => dbl (singleCopyEmbedding s) (Sum.elim (α' s g) ((α s).1 g))) +
        ∑ x, (fun g => dbl (doubleCopyEmbedding x) (Sum.elim (u' x g) ((u x).1 g))) := by
      funext g j
      rcases j with j | j <;> simp [b', bb, dbl, Finset.sum_apply]
    rw [e]
    exact add_mem (sum_mem fun s _ => push _ (dbl_comm hhom.1 (singleCopyEmbedding_mulVec s)) (hα s))
      (sum_mem fun x _ => push _ (dbl_comm hhom.1 (doubleCopyEmbedding_mulVec x)) (hu' x))
  have hl : IsLift A M bb (ξ a) (regPrimes S ρ T) b' := by
    refine ⟨fun g g' => ?_, IsCont.map hb'.1.cont (LinearMap.funLeft A k Sum.inl), fun g hg => ⟨?_, hunr g hg⟩⟩
    · have e := congrArg (· ∘ Sum.inl) (hb'.1.mul g g')
      simp only [MatRep.lin_apply, thick_elim hhom.1, Sum.elim_comp_inl] at e
      rw [e]
      funext j
      simp [mulVec_add, mulVec_smul, b']
      try abel
    · have hξg := hunr g hg
      obtain ⟨w, hw, hg⟩ := hg
      have hwS : w ∉ S.set := fun h => hw (Or.inl (prime_mem h))
      have e : Sum.elim (b' g) (bb g) = 0 := by
        by_cases hT : w ∈ T.set
        swap; exact hb'.1.unr g ⟨w, hT, hg⟩
        obtain ⟨x, hx⟩ := hb'.2 w ⟨hT, fun h => hwS (S.isLevel.pPlaces_subset (E.P_subset h))⟩
        refine (hx g (Place.I_le_D _ hg)).trans ?_
        rw [MatRep.lin_apply, thick_apply hhom.1, hM.unr g ⟨w, hwS, hg⟩, hξg, zero_smul, fromBlocks_one, one_mulVec, sub_self]
      exact funext fun j => congrFun e (Sum.inl j)
  have az : a = 0 := funext fun i => by
    rw [← hlift b' hl i, Pi.zero_apply]
    exact Finset.sum_eq_zero fun v hv => pair_zero hM le hhom.1 hb' hv (hzero v hv) (c i).2
  rw [az, map_zero]

end ArtinAllFieldsProofs.YVersal1
