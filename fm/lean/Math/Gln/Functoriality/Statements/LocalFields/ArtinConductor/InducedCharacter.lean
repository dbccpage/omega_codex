import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.Statements.LocalFields.ArtinConductor.Defs
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.InducedCharacterConductor

lemma sum_conj (I A : Subgroup G) (c : G) (h1 : ∀ g ∈ I, c⁻¹ * g * c ∈ I) (h2 : ∀ g ∈ I, c * g * c⁻¹ ∈ I)
    (h3 : ∀ g ∈ I ⊓ A, c⁻¹ * g * c ∈ A) (h4 : ∀ g ∈ I ⊓ A, c * g * c⁻¹ ∈ A)
    (F : G → ℂ) (hF : ∀ g ∈ I, ∀ h ∈ I ⊓ A, F (g * h) = F g) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, F (c⁻¹ * (q.out : G) * c) = ∑ᶠ q : I ⧸ A.subgroupOf I, F (q.out : G) := by
  let e : I ⧸ A.subgroupOf I → I ⧸ A.subgroupOf I :=
    fun q => QuotientGroup.mk ⟨c⁻¹ * (q.out : G) * c, h1 _ q.out.2⟩
  refine finsum_eq_of_bijective e ⟨?_, ?_⟩ fun q => ?_
  · intro a b hab
    have h5 := QuotientGroup.eq.1 hab
    rw [Subgroup.mem_subgroupOf] at h5
    have h6 : (c⁻¹ * (a.out : G) * c)⁻¹ * (c⁻¹ * (b.out : G) * c) ∈ I :=
      I.mul_mem (I.inv_mem (h1 _ a.out.2)) (h1 _ b.out.2)
    have h7 := h4 _ ⟨h6, by simpa using h5⟩
    have h8 : c * ((c⁻¹ * (a.out : G) * c)⁻¹ * (c⁻¹ * (b.out : G) * c)) * c⁻¹ = (a.out : G)⁻¹ * b.out := by group
    rw [h8] at h7
    rw [← a.out_eq', ← b.out_eq']
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using h7
  · intro q
    refine ⟨QuotientGroup.mk ⟨c * (q.out : G) * c⁻¹, h2 _ q.out.2⟩, ?_⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) (⟨c * (q.out : G) * c⁻¹, h2 _ q.out.2⟩ : I)
    have hA : ((h : I) : G) ∈ A := Subgroup.mem_subgroupOf.1 h.2
    have hI : ((h : I) : G) ∈ I := (h : I).2
    have h5 := h3 _ ⟨I.inv_mem hI, A.inv_mem hA⟩
    simp only [e]
    rw [hh]
    refine Eq.trans (QuotientGroup.eq.2 ?_) (QuotientGroup.out_eq' q)
    rw [Subgroup.mem_subgroupOf]
    convert h5 using 1
    push_cast
    group
  · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) (⟨c⁻¹ * (q.out : G) * c, h1 _ q.out.2⟩ : I)
    simp only [e]
    rw [hh]
    exact (hF _ (h1 _ q.out.2) _ ⟨(h : I).2, Subgroup.mem_subgroupOf.1 h.2⟩).symm

lemma sum_sub (I J A : Subgroup G) (hJ : J ≤ I) (F : G → ℂ)
    (hF : ∀ g ∈ I, ∀ h ∈ I ⊓ A, F (g * h) = F g) (hz : ∀ g ∈ I, g ∉ J → F g = 0) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, F (q.out : G) = ∑ᶠ q : J ⧸ A.subgroupOf J, F (q.out : G) := by
  let e : J ⧸ A.subgroupOf J → I ⧸ A.subgroupOf I := fun q => QuotientGroup.mk ⟨q.out, hJ q.out.2⟩
  have inj : Function.Injective e := by
    intro a b hab
    have h5 := QuotientGroup.eq.1 hab
    rw [Subgroup.mem_subgroupOf] at h5
    rw [← a.out_eq', ← b.out_eq']
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using h5
  have val : ∀ q, F ((e q).out : G) = F (q.out : G) := fun q => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) (⟨q.out, hJ q.out.2⟩ : I)
    simp only [e]
    rw [hh]
    exact hF _ (hJ q.out.2) _ ⟨(h : I).2, Subgroup.mem_subgroupOf.1 h.2⟩
  have h1 := finsum_mem_range (f := fun q : I ⧸ A.subgroupOf I => F (q.out : G)) inj
  simp only [val] at h1
  rw [← h1, ← finsum_mem_univ]
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext q
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Function.mem_support, Set.mem_range]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have hq : (q.out : G) ∈ J := by
    by_contra h'
    exact h (hz _ q.out.2 h')
  refine ⟨QuotientGroup.mk ⟨q.out, hq⟩, ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf J) (⟨q.out, hq⟩ : J)
  simp only [e]
  rw [hh]
  refine Eq.trans (QuotientGroup.eq.2 ?_) (QuotientGroup.out_eq' q)
  rw [Subgroup.mem_subgroupOf]
  simpa using A.inv_mem (Subgroup.mem_subgroupOf.1 h.2)

structure InductionSubgroupSetting (I J A W V : Subgroup G) (θ : G → ℂ) : Prop where
  JLeI : J ≤ I
  IInfALeJ : I ⊓ A ≤ J
  IW : I ≤ W
  c1 : ∀ c ∈ W, ∀ g ∈ I, c * g * c⁻¹ ∈ I
  c2 : ∀ c ∈ W, ∀ g ∈ I ⊓ A, c * g * c⁻¹ ∈ A
  IInterVSubsetJ : ∀ g ∈ I, g ∈ V → g ∈ J
  off : ∀ g, g ∉ V → θ g = 0
  fac : ∀ g ∈ J, ∀ h ∈ J ⊓ A, θ (g * h) = θ g

variable {I J A W V : Subgroup G} {θ : G → ℂ}

lemma InductionSubgroupSetting.inv (S : InductionSubgroupSetting I J A W V θ) (g : G) (hg : g ∈ I) (h : G) (hh : h ∈ I ⊓ A) : θ (g * h) = θ g := by
  have hJ := S.IInfALeJ hh
  by_cases hgJ : g ∈ J
  · exact S.fac g hgJ h ⟨hJ, hh.2⟩
  · have h1 : g ∉ V := fun h' => hgJ (S.IInterVSubsetJ g hg h')
    have h2 : g * h ∉ V := fun h' => hgJ (by
      have := S.IInterVSubsetJ _ (I.mul_mem hg hh.1) h'
      simpa using J.mul_mem this (J.inv_mem hJ))
    rw [S.off _ h1, S.off _ h2]

lemma InductionSubgroupSetting.c1' (S : InductionSubgroupSetting I J A W V θ) {c : G} (hc : c ∈ W) {g : G} (hg : g ∈ I) : c⁻¹ * g * c ∈ I := by
  simpa using S.c1 _ (W.inv_mem hc) g hg

lemma InductionSubgroupSetting.c2' (S : InductionSubgroupSetting I J A W V θ) {c : G} (hc : c ∈ W) {g : G} (hg : g ∈ I ⊓ A) : c⁻¹ * g * c ∈ A := by
  simpa using S.c2 _ (W.inv_mem hc) g hg

lemma ind_apply (g : G) (hg : g ∈ W) : induceCharacter W V θ g =
    ∑ᶠ x : W ⧸ V.subgroupOf W, θ ((x.out : G)⁻¹ * g * (x.out : G)) := by
  simp [induceCharacter, subgroupExtendByZero₃, hg]

lemma InductionSubgroupSetting.facInd (S : InductionSubgroupSetting I J A W V θ) (g : G) (hg : g ∈ I) (h : G) (hh : h ∈ I ⊓ A) :
    induceCharacter W V θ (g * h) = induceCharacter W V θ g := by
  rw [ind_apply _ (W.mul_mem (S.IW hg) (S.IW hh.1)), ind_apply _ (S.IW hg)]
  refine finsum_congr fun x => ?_
  have hc := (x.out).2
  have e : ((x.out : G))⁻¹ * (g * h) * (x.out : G) =
      ((x.out : G)⁻¹ * g * (x.out : G)) * ((x.out : G)⁻¹ * h * (x.out : G)) := by group
  rw [e]
  exact S.inv _ (S.c1' hc hg) _ ⟨S.c1' hc hh.1, S.c2' hc hh⟩

lemma InductionSubgroupSetting.sumInd (S : InductionSubgroupSetting I J A W V θ) [Finite (I ⧸ A.subgroupOf I)] [Finite (W ⧸ V.subgroupOf W)]
    (i : G → ℕ) (i1 : ∀ c ∈ W, ∀ g ∈ I, i (c⁻¹ * g * c) = i g)
    (i2 : ∀ g ∈ I, ∀ h ∈ I ⊓ A, i (g * h) = i g) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * induceCharacter W V θ (q.out : G) =
      (V.relIndex W : ℂ) * ∑ᶠ q : J ⧸ A.subgroupOf J, (i (q.out : G) : ℂ) * θ (q.out : G) := by
  let _ := Fintype.ofFinite (I ⧸ A.subgroupOf I)
  let _ := Fintype.ofFinite (W ⧸ V.subgroupOf W)
  let F : G → ℂ := fun g => (i g : ℂ) * θ g
  have hF : ∀ g ∈ I, ∀ h ∈ I ⊓ A, F (g * h) = F g := fun g hg h hh => by
    simp only [F]; rw [i2 g hg h hh, S.inv g hg h hh]
  have hz : ∀ g ∈ I, g ∉ J → F g = 0 := fun g hg hJ => by
    simp only [F]; rw [S.off g fun h' => hJ (S.IInterVSubsetJ g hg h'), mul_zero]
  have h1 : ∀ x : W ⧸ V.subgroupOf W, ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) *
      θ ((x.out : G)⁻¹ * (q.out : G) * (x.out : G)) = ∑ᶠ q : J ⧸ A.subgroupOf J, F (q.out : G) := fun x => by
    have hc := (x.out).2
    rw [← sum_sub I J A S.JLeI F hF hz, ← sum_conj I A (x.out : G) (fun g hg => S.c1' hc hg)
      (fun g hg => S.c1 _ hc g hg) (fun g hg => S.c2' hc hg) (fun g hg => S.c2 _ hc g hg) F hF]
    refine finsum_congr fun q => ?_
    simp only [F]
    rw [i1 _ hc _ q.out.2]
  have h2 : ∀ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * induceCharacter W V θ (q.out : G) =
      ∑ x : W ⧸ V.subgroupOf W, (i (q.out : G) : ℂ) * θ ((x.out : G)⁻¹ * (q.out : G) * (x.out : G)) := fun q => by
    rw [ind_apply _ (S.IW q.out.2), finsum_eq_sum_of_fintype, Finset.mul_sum]
  simp only [h2]
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  simp only [← finsum_eq_sum_of_fintype, h1]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rfl

lemma ind_one [Finite (W ⧸ V.subgroupOf W)] : induceCharacter W V θ 1 = (V.relIndex W : ℂ) * θ 1 := by
  let _ := Fintype.ofFinite (W ⧸ V.subgroupOf W)
  rw [ind_apply _ W.one_mem, finsum_eq_sum_of_fintype]
  simp only [mul_one, inv_mul_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  rfl

lemma sum_split (I A : Subgroup G) [Finite (I ⧸ A.subgroupOf I)] (i : G → ℕ) (θ : G → ℂ) (t : ℂ) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * (t - θ (q.out : G)) =
      ((∑ᶠ q : I ⧸ A.subgroupOf I, i (q.out : G) : ℕ) : ℂ) * t -
        ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * θ (q.out : G) := by
  let _ := Fintype.ofFinite (I ⧸ A.subgroupOf I)
  simp only [finsum_eq_sum_of_fintype, mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_mul]

lemma card_quot (I J A : Subgroup G) (hJ : J ≤ I) (hA : I ⊓ A ≤ J) :
    Nat.card (I ⧸ A.subgroupOf I) = Nat.card (J ⧸ A.subgroupOf J) * J.relIndex I := by
  have h1 : Nat.card (I ⧸ A.subgroupOf I) = A.relIndex I := rfl
  have h2 : Nat.card (J ⧸ A.subgroupOf J) = A.relIndex J := rfl
  have h3 : A ⊓ J = A ⊓ I := le_antisymm (inf_le_inf_left _ hJ) fun g hg => ⟨hg.1, hA ⟨hg.2, hg.1⟩⟩
  rw [h1, h2, ← Subgroup.inf_relIndex_right A I, ← Subgroup.inf_relIndex_right A J, h3,
    ← h3, Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right hJ, h3]

end WeilDeligneDictionary.EpsilonArtinConductor.InducedCharacterConductor
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh induceCharacter chQ nrm deligneEpsilon psi sd nPsi cond ptV ptP subgroupExtendByZero₃ ch)
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor
namespace InducedCharacterConductor

lemma gal_anti' {a b : Fld} (h : a ≤ b) : Gal b ≤ Gal a := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg z (h hz)

lemma conj_mem_inertia_of_mem_decomposition₇ {P : Ideal Zb} {g y : G} (hg : g ∈ Dec P) (hy : y ∈ Ine P) : g * y * g⁻¹ ∈ Ine P := by
  intro a
  have h1 := hy (g⁻¹ • a)
  have hg' : g • P = P := hg
  have : g • (y • (g⁻¹ • a) - g⁻¹ • a) ∈ g • P := Ideal.smul_mem_pointwise_smul_iff.2 h1
  rw [hg', smul_sub, smul_smul, smul_smul, smul_inv_smul] at this
  simpa [mul_smul] using this

lemma inRam_mul {N : Fld} {P : Ideal Zb} {i : ℕ} {g h : G} (hh : h ∈ Gal N) :
    InRam N P i (g * h) ↔ InRam N P i g := by
  have e : ∀ z : 𝓞 N, (g * h) ((z : N) : Qb) = g ((z : N) : Qb) := fun z => by
    rw [AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (z : N).2]
  simp only [InRam, e]

lemma iOf_mul {N : Fld} {P : Ideal Zb} {g h : G} (hh : h ∈ Gal N) : iOf N P (g * h) = iOf N P g := by
  simp only [iOf, inRam_mul hh]

lemma iOf_conj (R : RamificationGroupProperties₂) {x : Pt} {N : Fld} (hN : Lev x N) {c g : G} (hc : c ∈ x.D) (hg : g ∈ LocalInertiaGroup x.k x.P) :
    iOf N x.P (c⁻¹ * g * c) = iOf N x.P g := by
  have key : ∀ i, InRam N x.P i (c⁻¹ * g * c) ↔ InRam N x.P i g := fun i => by
    obtain ⟨H, h1, -, h3⟩ := R.grp x N i hN
    have hI : c⁻¹ * g * c ∈ LocalInertiaGroup x.k x.P := by
      refine ⟨?_, ?_⟩
      · simpa using conj_mem_inertia_of_mem_decomposition₇ (Subgroup.inv_mem _ hc.1) hg.1
      · exact (Gal x.k).mul_mem ((Gal x.k).mul_mem ((Gal x.k).inv_mem hc.2) hg.2) hc.2
    constructor
    · intro h
      have := h3 c hc _ ((h1 _).2 ⟨hI, h⟩)
      have e : c * (c⁻¹ * g * c) * c⁻¹ = g := by group
      rw [e] at this
      exact ((h1 _).1 this).2
    · intro h
      have := h3 c⁻¹ (x.D.inv_mem hc) _ ((h1 _).2 ⟨hg, h⟩)
      rw [inv_inv] at this
      exact ((h1 _).1 this).2
  simp only [iOf, key]

lemma inductionSubgroupSetting_of_level {x y : Pt} {N : Fld} {n : ℕ} {θ : G → ℂ} (hle : x.IsLocalExtension y) (hy : y.k ≤ N) (hN : Lev x N)
    (hθ : IsCh y.k y.P n θ) (hf : Fac y N θ) :
    InductionSubgroupSetting (LocalInertiaGroup x.k x.P) (LocalInertiaGroup y.k y.P) (Gal N) x.W y.W θ where
  JLeI := fun g hg => ⟨by rw [hle.2]; exact hg.1, gal_anti' hle.1 hg.2⟩
  IInfALeJ := fun g hg => ⟨by rw [← hle.2]; exact hg.1.1, gal_anti' hy hg.2⟩
  IW := (WeilDeligneTheory.weil.le x).1
  c1 := fun c hc g hg => by
    have h := (WeilDeligneTheory.weil.le x).2 hc
    exact ⟨conj_mem_inertia_of_mem_decomposition₇ h.1 hg.1, (Gal x.k).mul_mem ((Gal x.k).mul_mem h.2 hg.2) ((Gal x.k).inv_mem h.2)⟩
  c2 := fun c hc g hg => hN.2.2 c ((WeilDeligneTheory.weil.le x).2 hc).2 g hg.2
  IInterVSubsetJ := fun g hg hV => ⟨by rw [← hle.2]; exact hg.1, ((WeilDeligneTheory.weil.le y).2 hV).2⟩
  off := fun g hg => by
    obtain ⟨ρ, -, rfl⟩ := hθ
    simp [ch, subgroupExtendByZero₃, hg]
  fac := hf

end InducedCharacterConductor
open InducedCharacterConductor

theorem aIndOf : AIndOf := fun R hb x y N n θ f hle hy hN hq hθ hf => by
  have S := inductionSubgroupSetting_of_level hle hy hN hθ hf
  refine ⟨fun g hg h hh => S.facInd g hg h hh, ?_⟩
  obtain ⟨-, f', hf0, hq', -, hfi, hrel⟩ := WeilDeligneTheory.weil.sub x y hle
  have hff : f' = f := Nat.pow_right_injective (WeilDeligneTheory.weil.phi x).2.2.1 (hq'.symm.trans hq)
  subst hff
  have hfd := hN.1
  have hfi' := WeilDeligneTheory.gal_fi hfd
  have _fx : Finite (InertiaQuotient x N) := Subgroup.finite_quotient_of_finiteIndex
  have _fy : Finite (InertiaQuotient y N) := Subgroup.finite_quotient_of_finiteIndex
  have _fw : Finite (x.W ⧸ y.W.subgroupOf x.W) := Subgroup.finite_quotient_of_finiteIndex
  have hiy : ∀ g, iOf N y.P g = iOf N x.P g := fun g => by rw [hle.2]
  have hT := S.sumInd (iOf N x.P) (fun c hc g hg => iOf_conj R hN ((WeilDeligneTheory.weil.le x).2 hc) hg)
    (fun g _ h hh => iOf_mul hh.2)
  have h1 := ind_one (W := x.W) (V := y.W) (θ := θ)
  have h2 : θ 1 = n := by
    obtain ⟨ρ, -, rfl⟩ := hθ
    have e : ch ρ 1 = (ρ 1).trace := dif_pos y.W.one_mem
    rw [e, map_one, Matrix.trace_one]
    simp
  have hc := card_quot _ _ (Gal N) S.JLeI S.IInfALeJ
  have hx : nPsi (ptP N hfd x.P x.max) (psi (ptP N hfd x.P x.max)) =
      Nat.card (InertiaQuotient x N) * nPsi x (psi x) + dSum x N := hb x _ ⟨hN.2.1, rfl⟩ hN.2
  have hz : nPsi (ptP N hfd x.P x.max) (psi (ptP N hfd x.P x.max)) =
      Nat.card (InertiaQuotient y N) * nPsi y (psi y) + dSum y N :=
    hb y _ ⟨hy, hle.2.symm⟩ ⟨hy, fun g hg h hh => hN.2.2 g (gal_anti' hle.1 hg) h hh⟩
  have ax : artin x N (induceCharacter x.W y.W θ) = ((dSum x N : ℂ) * induceCharacter x.W y.W θ 1 -
      (y.W.relIndex x.W : ℂ) * ∑ᶠ q : InertiaQuotient y N, (iOf N x.P (q.out : G) : ℂ) * θ (q.out : G)) /
        Nat.card (InertiaQuotient x N) := by
    rw [← hT]
    exact congrArg (· / _) (sum_split _ (Gal N) (iOf N x.P) _ _)
  have ay : artin y N θ = ((dSum y N : ℂ) * θ 1 -
      ∑ᶠ q : InertiaQuotient y N, (iOf N x.P (q.out : G) : ℂ) * θ (q.out : G)) / Nat.card (InertiaQuotient y N) := by
    simp only [artin, dSum, hiy]
    exact congrArg (· / _) (sum_split _ (Gal N) (iOf N x.P) _ _)
  have hb0 : (Nat.card (InertiaQuotient y N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have ha0 : (Nat.card (InertiaQuotient x N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hcc : (Nat.card (InertiaQuotient x N) : ℂ) = Nat.card (InertiaQuotient y N) * ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) := by
    exact_mod_cast hc
  have he0 : ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) ≠ 0 := fun h => ha0 (by rw [hcc, h, mul_zero])
  have key : (dSum x N : ℂ) - dSum y N = Nat.card (InertiaQuotient y N) * (nPsi y (psi y) : ℂ) -
      Nat.card (InertiaQuotient y N) * ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) * (nPsi x (psi x) : ℂ) := by
    have := hx.symm.trans hz
    have h3 : ((Nat.card (InertiaQuotient x N) * nPsi x (psi x) + dSum x N : ℤ) : ℂ) =
      ((Nat.card (InertiaQuotient y N) * nPsi y (psi y) + dSum y N : ℤ) : ℂ) := congrArg _ this
    push_cast at h3
    rw [hcc] at h3
    linear_combination h3
  have hbb : (Nat.card (InertiaQuotient y N) : ℂ) * (Nat.card (InertiaQuotient y N) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hee : ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) * ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ he0
  rw [ax, ay, h1, h2, hcc, hrel]
  push_cast
  generalize (Nat.card (InertiaQuotient y N) : ℂ) = b at *
  generalize ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) = e at *
  generalize (∑ᶠ q : InertiaQuotient y N, (iOf N x.P (q.out : G) : ℂ) * θ (q.out : G)) = T at *
  generalize (dSum x N : ℂ) = D at *
  generalize (dSum y N : ℂ) = D' at *
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination ((f' : ℂ) * n * b⁻¹) * key +
    ((f' : ℂ) * n * (nPsi y (psi y) : ℂ) - f' * n * e * (nPsi x (psi x) : ℂ)) * hbb +
    ((f' : ℂ) * (D * n - T) * b⁻¹) * hee

end WeilDeligneDictionary.EpsilonArtinConductor
end
end
