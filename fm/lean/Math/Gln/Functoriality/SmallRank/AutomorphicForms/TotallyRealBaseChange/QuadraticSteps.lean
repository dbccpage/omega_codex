import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Quartering
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

section
variable {k M k₁ L : Fld} [NumberField k] [NumberField M] [NumberField k₁] [NumberField L]
  {s : G} {σ : M ≃+* M} {η : Hecke k}

theorem cyc_up (C : CycExt k M 2 s σ η) (hk : k ≤ k₁)
    (hL : Gal L = Gal M ⊓ Gal k₁) (hk₁L : k₁ ≤ L) {t : G} (ht1 : t ∈ Gal k₁) (htM : t ∉ Gal M) :
    ∃ τ : L ≃+* L, CycExt k₁ L 2 t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hk η) := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  obtain ⟨χ, hχ, hη⟩ := C.eta
  have inc := CharactersWithLocalConditions.Gal_anti hk
  have htk : t ∈ Gal k := inc ht1
  have hG : GalOver k₁ L := by
    have g1 := AutomorphicTensorProduct.galOver_of_cyc C
    refine ⟨hk₁L, fun g hg h hh => ?_⟩
    rw [hL] at hh ⊢
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
    exact Subgroup.mem_inf.2 ⟨g1.2 g (inc hg) h h1, (Gal k₁).mul_mem ((Gal k₁).mul_mem hg h2) ((Gal k₁).inv_mem hg)⟩
  let τ : L ≃+* L :=
    { toFun := fun a => ⟨t a, ClassFieldsTheory.I.map_mem hG ⟨t, ht1⟩ a⟩
      invFun := fun a => ⟨t⁻¹ a, ClassFieldsTheory.I.map_mem hG ⟨t, ht1⟩⁻¹ a⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  refine ⟨τ, hk₁L, ht1, fun a => rfl, ⟨ξ.comp (Subgroup.inclusion inc), fun g => ?_, ?_⟩,
    ⟨χ.comp (Subgroup.inclusion inc), fun g => ?_, AutomorphicTensorProduct.isArt_res hk (AutomorphicTensorProduct.chi_cont hχ) hη⟩⟩
  · rw [MonoidHom.comp_apply, hξ, hL]
    exact ⟨fun h => ⟨h, g.2⟩, fun h => h.1⟩
  · have : ξ ⟨t, htk⟩ ≠ 1 := fun e => htM ((hξ _).1 e)
    show ξ ⟨t, htk⟩ = _
    generalize ξ ⟨t, htk⟩ = z at this
    revert z; decide
  · rw [MonoidHom.comp_apply, hχ, hL]
    exact ⟨fun h => ⟨h, g.2⟩, fun h => h.1⟩
end

variable {F : Fld} [NumberField F]

theorem pm (x : ℂˣ) (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have : (x : ℂ) * x = 1 := by simpa using congrArg Units.val h
  rcases mul_self_eq_one_iff.1 this with e | e
  · exact .inl (Units.ext e)
  · exact .inr (Units.ext (by simpa using e))

theorem ex_L (Q : QuadraticTowerSquare F) (q : ∀ a, Q.χ₂.χ a ^ 2 = 1) :
    ∃ (L : Fld) (_ : NumberField L) (s : G) (σ : L ≃+* L), CycExt F L 2 s σ Q.χ₂ ∧ Gal Q.k = Gal Q.E ⊓ Gal L := by
  obtain ⟨χG, N, hN, hk, ha⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.exists_artinCharacter_of_finite_order LocalCoefficients.wlf Q.χ₂ two_pos q
  have fG : ClassFieldsTheory.D.HasFiniteLevel₄ χG := ⟨N, hN, hk⟩
  have a1 := AutomorphicTensorProduct.isArt_res Q.C₁.le fG.cont ha
  obtain ⟨χ', hχ', ha'⟩ := Q.C₂.eta
  have f' : ClassFieldsTheory.D.HasFiniteLevel₄ χ' := ⟨Q.k, inferInstance, fun g hg => (hχ' g).2 hg⟩
  have e := eq_of_hecke_eq_of_finite_level (fG.res (CharactersWithLocalConditions.Gal_anti Q.C₁.le)) f' fun a => (a1 a).symm.trans (ha' a)
  have inv : χG = χG⁻¹ := eq_of_hecke_eq_of_finite_level fG fG.inv fun a => by
    rw [ClassFieldsTheory.D.hecke_inv fG, MonoidHom.inv_apply, ← ha a]
    exact eq_inv_of_mul_eq_one_left (by rw [← sq]; exact q a)
  obtain ⟨L, hL, c⟩ := ClassFieldsTheory.K.Op.cut (χ := χG) ⟨N, hN, hk⟩
  have lL : F ≤ L := hL.1
  have fL : FiniteDimensional ℚ L := hL.2.1
  have nL := nf L
  obtain ⟨ξ₂, hξ₂, hs₂⟩ := Q.C₂.hom
  have s₂k : Q.s₂ ∉ Gal Q.k := fun m => by
    have := (hξ₂ ⟨Q.s₂, Q.C₂.mem⟩).2 m
    rw [hs₂] at this
    exact absurd this (by decide)
  have hE : ∀ g : Gal Q.E, χG ⟨g, CharactersWithLocalConditions.Gal_anti Q.C₁.le g.2⟩ = 1 ↔ (g : G) ∈ Gal Q.k := fun g => by
    rw [← hχ', ← e]; rfl
  have sF : Q.s₂ ∈ Gal F := CharactersWithLocalConditions.Gal_anti Q.C₁.le Q.C₂.mem
  have sn : χG ⟨Q.s₂, sF⟩ ≠ 1 := fun m => s₂k ((hE ⟨Q.s₂, Q.C₂.mem⟩).1 m)
  have sq1 : ∀ g, χG g * χG g = 1 := fun g => by
    have := congrArg (fun f : Gal F →* ℂˣ => f g) inv
    simp only [MonoidHom.inv_apply] at this
    exact mul_eq_one_iff_eq_inv.2 this
  have idx : (Gal L).relIndex (Gal F) = 2 := by
    rw [Subgroup.relIndex, Subgroup.index_eq_two_iff]
    refine ⟨⟨Q.s₂, sF⟩, fun b => ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, ← c, ← c]
    have hb : (χG b : ℂˣ) = 1 ∨ χG b = -1 := pm _ (sq1 b)
    have hs : χG ⟨Q.s₂, sF⟩ = -1 := (pm _ (sq1 _)).resolve_left sn
    have e1 : χG (b * ⟨Q.s₂, sF⟩) = χG b * -1 := by rw [map_mul, hs]
    have n1 : (-1 : ℂˣ) ≠ 1 := fun e => by
      have := congrArg (Units.val) e
      norm_num at this
    rcases hb with hb | hb
    · rw [e1, hb]; simp [n1]
    · rw [e1, hb]; simp [n1]
  obtain ⟨s, σ, η, C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) lL idx
  refine ⟨L, nL, s, σ, ⟨C.le, C.mem, C.res, C.hom, χG, c, ha⟩, ?_⟩
  ext g
  simp only [Subgroup.mem_inf]
  constructor
  · intro m
    have mE := CharactersWithLocalConditions.Gal_anti Q.C₂.le m
    exact ⟨mE, (c ⟨g, CharactersWithLocalConditions.Gal_anti Q.C₁.le mE⟩).1 ((hE ⟨g, mE⟩).2 m)⟩
  · rintro ⟨mE, mL⟩
    exact (hE ⟨g, mE⟩).1 ((c ⟨g, CharactersWithLocalConditions.Gal_anti Q.C₁.le mE⟩).2 mL)

end TotallyRealFunctoriality.QuadraticStepLifting
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La AutomorphicTensorProduct

section
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem under_tr (h : k ≤ k') {w : AutomorphicTensorProduct.Pl k'} {P : Ideal Zb} (e : P.under (𝓞 k') = w.asIdeal) :
    P.under (𝓞 k) = (und h w).asIdeal := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have e1 := (AutomorphicTensorProduct.placeBelow_eq_iff₃ h w (AutomorphicTensorProduct.und h w)).1 rfl
  rw [← e1, ← e]
  ext x
  rfl

theorem rf (h : k ≤ k') : k.relfinrank k' = (Gal k').relIndex (Gal k) :=
  (CharactersWithLocalConditions.relfinrank_eq h).1

theorem wit {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} (h : ¬ η.Unr v) :
    ∃ (P : Ideal Zb) (_ : P.IsMaximal) (g : G), P.under (𝓞 k) = v.asIdeal ∧ g ∈ Ine P ∧ g ∈ Gal k ∧ g ∉ Gal k' := by
  by_contra c
  push Not at c
  exact h ((V4.unr_iff C v).2 (V4.unrIn_of C.le v fun P hP e g hg => c P hP g e hg.1 hg.2))

theorem complexConj_notMem_gal_of_isCMField [IsCMField k] {c : G} (hc : IsCx c) : c ∉ Gal k := by
  obtain ⟨Fp, hFp⟩ := ex_plus (k := k) inferInstance (Or.inr inferInstance)
  exact AutomorphicRepresentationsGL.La.P.complexConj_not_mem_gal_of_isCMField hFp inferInstance hc

theorem up_mem {M Fk FM : Fld} [IsCMField k] (hk : Plus Fk k) (hM : Plus FM M) {c : G} (hc : IsCx c) (l : k ≤ M) {g : G}
    (hg : g ∈ Gal FM) (gk : g ∈ Gal k) : g ∈ Gal M := by
  by_contra gM
  have a := Gal_anti l (AutomorphicRepresentationsGL.La.P.two hM hc hg gM)
  exact complexConj_notMem_gal_of_isCMField (k := k) hc (((Gal k).mul_mem_cancel_left gk).1 a)

theorem split_up [IsCMField k] [IsCMField k'] (l : k ≤ k') (x : AutomorphicTensorProduct.Pl k') (hs : AutomorphicTensorProduct.Split (und l x)) : AutomorphicTensorProduct.Split x := by
  obtain ⟨Fk, hFk⟩ := ex_plus (k := k) inferInstance (Or.inr inferInstance)
  obtain ⟨FM, hFM⟩ := ex_plus (k := k') inferInstance (Or.inr inferInstance)
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k' x
  haveI := hP
  refine (BaseChangeAndInduction.Q.split_iff hFM hc x e).2 fun g hg => ?_
  have a : g ∈ Gal Fk := Gal_anti (BaseChangeAndInduction.Q.le_plus hFk hFM l) hg.2
  exact up_mem hFk hFM hc l hg.2 ((BaseChangeAndInduction.Q.split_iff hFk hc (und l x) (under_tr l e)).1 hs ⟨hg.1, a⟩)

theorem unr_up [IsCMField k] [IsCMField k'] (l : k ≤ k') (u : AutomorphicTensorProduct.IsUnramifiedCMField k) : AutomorphicTensorProduct.IsUnramifiedCMField k' := by
  obtain ⟨Fk, hFk⟩ := ex_plus (k := k) inferInstance (Or.inr inferInstance)
  obtain ⟨FM, hFM⟩ := ex_plus (k := k') inferInstance (Or.inr inferInstance)
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  refine (BaseChangeAndInduction.Q.unramifiedCM_iff_inertia_le hFM).2 fun P hP g hg => ?_
  have a : g ∈ Gal Fk := Gal_anti (BaseChangeAndInduction.Q.le_plus hFk hFM l) hg.2
  exact up_mem hFk hFM hc l hg.2 ((BaseChangeAndInduction.Q.unramifiedCM_iff_inertia_le hFk).1 u P hP ⟨hg.1, a⟩)
end

section
variable {F E K M : Fld} [NumberField F] [NumberField E] [NumberField K] [NumberField M]

theorem spl_up (a : F ≤ E) (b : F ≤ K) (c : K ≤ M) (G' : Gal E ⊓ Gal K ≤ Gal M) {v : AutomorphicTensorProduct.Pl F} {w : AutomorphicTensorProduct.Pl K}
    (hs : SplitIn a v) (hw : und b w = v) : SplitIn c w := by
  refine (BaseChangeAndInduction.Q.splitIn_iff c w).2 fun P hP e g hg => G' ⟨?_, hg.2⟩
  exact (BaseChangeAndInduction.Q.splitIn_iff a v).1 hs P hP (by rw [under_tr b e, hw]) ⟨hg.1, Gal_anti b hg.2⟩

theorem unr_up' {s t : G} {σ : E ≃+* E} {τ : M ≃+* M} {η : Hecke F} {η' : Hecke K} (C : CycExt F E 2 s σ η)
    (C' : CycExt K M 2 t τ η') (b : F ≤ K) (G' : Gal E ⊓ Gal K ≤ Gal M) {v : AutomorphicTensorProduct.Pl F} {w : AutomorphicTensorProduct.Pl K}
    (hs : η.Unr v) (hw : und b w = v) : η'.Unr w := by
  refine (V4.unr_iff C' w).2 (V4.unrIn_of C'.le w fun P hP e g hg => G' ⟨?_, hg.2⟩)
  haveI := hP
  exact BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn C.le ((V4.unr_iff C v).1 hs) (by rw [under_tr b e, hw]) ⟨hg.1, Gal_anti b hg.2⟩

theorem not_unramified_of_inertia_notMem {t : G} {τ : M ≃+* M} {η' : Hecke K} (C' : CycExt K M 2 t τ η') (G' : Gal M ≤ Gal E) {P : Ideal Zb}
    [P.IsMaximal] {g : G} (h1 : g ∈ Ine P) (h2 : g ∈ Gal K) (h3 : g ∉ Gal E) : ¬ η'.Unr (placeUnderMaximalIdeal₃ K P) := fun h =>
  h3 (G' (BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn C'.le ((V4.unr_iff C' _).1 h) rfl ⟨h1, h2⟩))
end

theorem und_plc_eq_of_under_eq {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (P : Ideal Zb) [P.IsMaximal] {v : AutomorphicTensorProduct.Pl k}
    (e : P.under (𝓞 k) = v.asIdeal) : und h (placeUnderMaximalIdeal₃ k' P) = v :=
  HeightOneSpectrum.ext ((under_tr h (w := placeUnderMaximalIdeal₃ k' P) rfl).symm.trans e)

theorem ex_B₀ (F K : Fld) [NumberField F] [NumberField K] : ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ (v : AutomorphicTensorProduct.Pl F), v ∉ B₀ →
    ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal → Ine P ≤ Gal K := by
  obtain ⟨A, A0, hA⟩ := V4.exists_A K
  have fin : {v : AutomorphicTensorProduct.Pl F | v.asIdeal ∣ Ideal.span {(A : 𝓞 F)}}.Finite :=
    Ideal.finite_factors (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast A0.ne')
  refine ⟨fin.toFinset, fun v hv P hP e => hA P hP fun m => hv ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton, ← e]
  exact (nat_mem_under F P A).2 m

theorem sq_up {F K : Fld} [NumberField F] [NumberField K] (tK : IsTotallyRealOrCM₂ K) (h : F ≤ K) :
    ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ (B : Finset (AutomorphicTensorProduct.Pl F)) (Q : QuadraticTowerSquare F), B₀ ⊆ B → Pair B Q.χ₁ Q.χ₂ →
    ∃ Q' : QuadraticTowerSquare K, Q'.k = K ⊔ Q.k ∧ Q.k.relfinrank Q'.k = F.relfinrank K ∧
      (∀ w, Q.Spl {und h w} → Q'.Spl {w}) ∧
      ∀ B' : Finset (AutomorphicTensorProduct.Pl K), (∀ w ∈ B', und h w ∈ B) → Pair B' Q'.χ₁ Q'.χ₂ := by
  obtain ⟨B₀, hB₀⟩ := ex_B₀ F K
  refine ⟨B₀, fun B Q hB hp => ?_⟩
  obtain ⟨q, tr, p₁, n₁, p₂, n₂, r₁, u₁, u₂, r₂⟩ := hp
  obtain ⟨L, nL, s, σ, CL, GkL⟩ := ex_L Q fun x => (q x).2
  obtain ⟨P₁, hP₁, g₁, e₁, gI₁, gF₁, gn₁⟩ := wit Q.C₁ r₁
  obtain ⟨P₂, hP₂, g₂, e₂, gI₂, gF₂, gn₂⟩ := wit CL r₂
  haveI := hP₁
  haveI := hP₂
  have gK₁ : g₁ ∈ Gal K := hB₀ p₁ (fun m => n₁ (hB m)) P₁ hP₁ e₁ gI₁
  have gK₂ : g₂ ∈ Gal K := hB₀ p₂ (fun m => n₂ (hB m)) P₂ hP₂ e₂ gI₂
  have gE₂ : g₂ ∈ Gal Q.E := BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn Q.C₁.le ((V4.unr_iff Q.C₁ p₂).1 u₂) e₂ ⟨gI₂, gF₂⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Fld, E' = K ⊔ Q.E := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fld, L' = K ⊔ L := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k' : Fld, k' = K ⊔ Q.k := ⟨_, rfl⟩
  have fE : FiniteDimensional ℚ E' := hE' ▸ inferInstance
  have fL : FiniteDimensional ℚ L' := hL' ▸ inferInstance
  have fk : FiniteDimensional ℚ k' := hk' ▸ inferInstance
  have nE := nf E'
  have nL' := nf L'
  have nk := nf k'
  have GE : Gal E' = Gal Q.E ⊓ Gal K := by rw [hE', Gal_sup, inf_comm]
  have G₂ : Gal L' = Gal L ⊓ Gal K := by rw [hL', Gal_sup, inf_comm]
  have Gk : Gal k' = Gal Q.k ⊓ Gal K := by rw [hk', Gal_sup, inf_comm]
  have lK : K ≤ E' := hE' ▸ le_sup_left
  have lKL : K ≤ L' := hL' ▸ le_sup_left
  have lEE : Q.E ≤ E' := hE' ▸ le_sup_right
  have lkk : Q.k ≤ k' := hk' ▸ le_sup_right
  have lE : E' ≤ k' := by
    rw [hE', hk']; exact sup_le_sup_left Q.C₂.le K
  obtain ⟨τ₁, C₁⟩ := cyc_up Q.C₁ h GE lK gK₁ gn₁
  obtain ⟨τ₂, C₂⟩ := cyc_up CL h G₂ lKL gK₂ gn₂
  have GkL' : Gal k' = Gal L' ⊓ Gal E' := by
    rw [Gk, GkL, G₂, GE]; ext g; simp only [Subgroup.mem_inf]; tauto
  have gE' : g₂ ∈ Gal E' := by rw [GE]; exact ⟨gE₂, gK₂⟩
  obtain ⟨τ, C₃⟩ := V4.exists_cycExt_two_of_disjoint (L := k') C₂ C₁ GkL' lE gE' (fun m => gn₂ (by rw [G₂] at m; exact m.1))
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  have gK := V4.good_F K tK
  have gE : V4.Good E' := hE' ▸ gK.sup (V4.good_F Q.E (.inr inferInstance))
  have gk : V4.Good k' := hk' ▸ gK.sup (V4.good_F Q.k (.inr inferInstance))
  have cE : IsCMField E' := V4.cm_of_good E' gE hc fun m => complexConj_notMem_gal_of_isCMField (k := Q.E) hc (Gal_anti lEE m)
  have ck : IsCMField k' := V4.cm_of_good k' gk hc fun m => complexConj_notMem_gal_of_isCMField (k := Q.k) hc (Gal_anti lkk m)
  have base : AutomorphicTensorProduct.Base k' := by
    obtain ⟨u, E₀, i, l, ⟨m, x, ns, xk, ex⟩, r⟩ := Q.base
    exact ⟨unr_up lkk u, E₀, i, l.trans lkk, ⟨m, x, ns, lkk xk, ex⟩, r⟩
  let Q' : QuadraticTowerSquare K := { E := E', k := k', nE := nE, nk := nk, cE := cE, ck := ck, s₁ := g₁, σ₁ := τ₁, χ₁ := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h Q.χ₁,
                                       χ₂ := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h Q.χ₂, C₁ := C₁, s₂ := g₂, σ₂ := τ, C₂ := C₃, base := base }
  refine ⟨Q', hk', ?_, fun w hs => ?_, fun B' hB' => ⟨fun a => ⟨V4.eta_sq C₁ a, V4.eta_sq C₂ a⟩, fun w hw => ⟨?_, ?_⟩,
    placeUnderMaximalIdeal₃ K P₁, ?_, placeUnderMaximalIdeal₃ K P₂, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have a1 := BaseChangeAndInduction.Q.cyc_idx Q.C₁ Nat.prime_two
    have a2 := BaseChangeAndInduction.Q.cyc_idx Q.C₂ Nat.prime_two
    have a3 := BaseChangeAndInduction.Q.cyc_idx C₁ Nat.prime_two
    have a4 := BaseChangeAndInduction.Q.cyc_idx C₃ Nat.prime_two
    show Q.k.relfinrank k' = _
    rw [rf lkk, rf h]
    have b1 := Subgroup.relIndex_mul_relIndex (Gal k') (Gal Q.k) (Gal F) (Gal_anti lkk) (Gal_anti Q.le)
    have b2 := Subgroup.relIndex_mul_relIndex (Gal Q.k) (Gal Q.E) (Gal F) (Gal_anti Q.C₂.le) (Gal_anti Q.C₁.le)
    have b3 := Subgroup.relIndex_mul_relIndex (Gal k') (Gal K) (Gal F) (Gal_anti (lK.trans lE)) (Gal_anti h)
    have b4 := Subgroup.relIndex_mul_relIndex (Gal k') (Gal E') (Gal K) (Gal_anti lE) (Gal_anti lK)
    rw [a2, a1] at b2
    rw [a3, a4] at b4
    rw [← b2, ← b3, ← b4] at b1
    omega
  · obtain ⟨s1, s2, s3⟩ := hs _ (Finset.mem_singleton_self _)
    refine fun w' hw' => ?_
    obtain rfl := Finset.mem_singleton.1 hw'
    refine ⟨spl_up Q.C₁.le h C₁.le (by rw [GE]) s1 rfl, fun y hy => ?_, fun x hx => ?_⟩
    · refine spl_up Q.C₂.le lEE C₃.le (fun g m => ?_) (s2 (und lEE y) ?_) rfl
      · rw [Gk]; exact ⟨m.1, (by rw [GE] at m; exact m.2.2)⟩
      · rw [← BaseChangeAndInduction.placeUnder_trans₂ Q.C₁.le lEE y, show Q.C₁.le.trans lEE = h.trans C₁.le from rfl, BaseChangeAndInduction.placeUnder_trans₂ h C₁.le y]
        exact congrArg _ hy
    · refine split_up lkk x (s3 _ ?_)
      rw [← BaseChangeAndInduction.placeUnder_trans₂ Q.le lkk x, show Q.le.trans lkk = h.trans Q'.le from rfl, BaseChangeAndInduction.placeUnder_trans₂ h Q'.le x]
      exact congrArg _ hx
  · exact (V4.triv_iff C₁ w).2 (spl_up Q.C₁.le h C₁.le (by rw [GE]) ((V4.triv_iff Q.C₁ _).1 (tr _ (hB' w hw)).1) rfl)
  · exact (V4.triv_iff C₂ w).2 (spl_up CL.le h C₂.le (by rw [G₂]) ((V4.triv_iff CL _).1 (tr _ (hB' w hw)).2) rfl)
  · exact fun m => n₁ (und_plc_eq_of_under_eq h P₁ e₁ ▸ hB' _ m)
  · exact fun m => n₂ (und_plc_eq_of_under_eq h P₂ e₂ ▸ hB' _ m)
  · exact not_unramified_of_inertia_notMem C₁ (by rw [GE]; exact inf_le_left) gI₁ gK₁ gn₁
  · exact unr_up' CL C₂ h (by rw [G₂]) u₁ (und_plc_eq_of_under_eq h P₁ e₁)
  · exact unr_up' Q.C₁ C₁ h (by rw [GE]) u₂ (und_plc_eq_of_under_eq h P₂ e₂)
  · exact not_unramified_of_inertia_notMem C₂ (by rw [G₂]; exact inf_le_left) gI₂ gK₂ gn₂

end TotallyRealFunctoriality.QuadraticStepLifting

namespace TotallyRealFunctoriality

theorem square_lift : SqUp := by
  intro F K _ _ h _ tK
  obtain ⟨B₀, H⟩ := QuadraticStepLifting.sq_up tK h
  refine ⟨B₀, fun B Q hB hs hp => ?_⟩
  obtain ⟨Q', e, r, a, b⟩ := H B Q hB hp
  refine ⟨Q', e, r, fun B' hB' => ⟨fun w hw => ?_, b B' hB'⟩⟩
  have : Q.Spl {AutomorphicTensorProduct.und h w} := fun v hv => by
    obtain rfl := Finset.mem_singleton.1 hv
    exact hs _ (hB' w hw)
  exact a w this w (Finset.mem_singleton_self _)

end TotallyRealFunctoriality
end
end
