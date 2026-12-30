import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Main
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace TameRootsOfUnity

theorem tame_N {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (l : ℕ) [Fact l.Prime] :
    ∃ N, 0 < N ∧ ∀ χ : Fv v → Ql l, IsTameChar v χ → ∀ y : Fv v, Valued.v y = 1 → χ y ^ N = 1 := by
  have hfin : Finite (ResidueField (v.adicCompletionIntegers K)) := by
    apply Nat.finite_of_card_ne_zero
    rw [AutomorphyLiftingStatement.card_res]
    exact fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have := Fintype.ofFinite (ResidueField (v.adicCompletionIntegers K))
  have hc : 1 < Fintype.card (ResidueField (v.adicCompletionIntegers K)) := Fintype.one_lt_card
  refine ⟨_, Nat.sub_pos_of_lt hc, fun χ hχ y hy => ?_⟩
  let r : v.adicCompletionIntegers K := ⟨y, by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hy]⟩
  have hr : residue _ r ≠ 0 := by
    rw [Ne, AutomorphyLiftingStatement.nonunit_iff]; exact not_lt.2 hy.ge
  have h1 := FiniteField.pow_card_sub_one_eq_one _ hr
  have h2 : residue _ (r ^ (Fintype.card (ResidueField (v.adicCompletionIntegers K)) - 1) - 1) = 0 := by
    rw [map_sub, map_pow, h1, map_one, sub_self]
  rw [AutomorphyLiftingStatement.nonunit_iff] at h2
  rw [← CgF.tame_pow_eq hχ hy]
  exact hχ.2.2 _ (by simpa [r] using h2)

variable {l : ℕ} [Fact l.Prime] {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)}

theorem S_le {Γ : Type} [Group Γ] {U : Subgroup Γ} (D : Fac F L T a Γ U) (Δ : Subgroup Γ) {ι : Type} [Fintype ι]
    [DecidableEq ι] {A : Type} [CommRing A] (τ : Γ → Matrix ι ι A) (Q : Finset (TameTaylorWilesSystems.Pl L))
    (b : TameTaylorWilesSystems.Pl L → Fin a → ℕ) {χ χ' : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → A}
    (h : ∀ w ∈ Q, ∀ j y, Valued.v y = 1 → χ w j y = χ' w j y) : D.S Δ τ Q b χ ≤ D.S Δ τ Q b χ' :=
  IwahoriLevelPoints₂.algebraicForms_antitone_level le_rfl fun u hu => by
    congr 1
    refine Finset.prod_congr rfl fun w hw => Finset.prod_congr rfl fun j _ => h w hw j _ ?_
    have hp : D.p w u⁻¹ ∈ Par w (b w) := by
      rw [map_inv]; exact inv_mem ((CgF.mem_lev D).1 hu |>.2 w hw)
    rw [ParahoricHeckeTheory.par_eq] at hp
    exact ParahoricHeckeTheory.valued_blockDet_eq_one hp _

theorem exists_cut {E : Cf l} {Q : Finset (TameTaylorWilesSystems.Pl L)} {b : TameTaylorWilesSystems.Pl L → Fin a → ℕ}
    {χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ)
    (hm : ∀ w ∈ Q, ∀ j y, Valued.v y = 1 → χ w j y ∈ OE E) :
    ∃ χo : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → OE E, Adm F T Q b χo ∧
      ∀ w ∈ Q, ∀ j y, Valued.v y = 1 → (χo w j y : Ql l) = χ w j y := by
  refine ⟨fun w j y => if h : w ∈ Q ∧ Valued.v y = 1 then ⟨χ w j y, hm w h.1 j y h.2⟩ else 1,
    ⟨fun w hw => ?_, hQ.2⟩, fun w hw j y hy => by simp [hw, hy]⟩
  obtain ⟨g, mo, lt, ht⟩ := hQ.1 w hw
  refine ⟨g, mo, lt, fun j => ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩⟩
  · have h1 : Valued.v (1 : Fv w) = 1 := map_one _
    simp only [hw, h1, and_self, dite_true]
    exact Subtype.ext (ht j).1
  · have hxy : Valued.v (x * y) = 1 := by rw [map_mul, hx, hy, one_mul]
    simp only [hw, hx, hy, hxy, and_self, dite_true]
    exact Subtype.ext ((ht j).2.1 x y hx hy)
  · by_cases hv : Valued.v x = 1
    · simp only [hw, hv, and_self, dite_true]
      exact Subtype.ext ((ht j).2.2 x hx)
    · simp [hv]

theorem root_one (hN : RankTwoModularityLifting.T.Nil) (hl : a + 1 < l) (M : Matrix (Fin a) (Fin a) (Ol l))
    (hI : tyI (fun _ : Fin a => 1) (fun _ => (1 : Ol l)) M ≤ Ideal.span {(l : Ol l) ^ (2 - 1)})
    {α : Ql l} {m : ℕ} (hα : α ^ l ^ m = 1)
    (hr : (M.map (algebraMap (Ol l) (Ql l))).charpoly.IsRoot α) : α = 1 := by
  have hn : ‖α‖ = 1 := RootOfUnityCharacter₂.norm_root (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) hα
  obtain ⟨o, rfl⟩ : ∃ o : Ol l, (o : Ql l) = α := ⟨⟨α, mem_padicClosureIntegers_iff_norm_le_one₂.2 hn.le⟩, rfl⟩
  have hd : C (l : Ol l) ∣ M.charpoly - (X - 1) ^ a := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => Ideal.mem_span_singleton.1 ?_
    have := hI (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
    simpa using this
  obtain ⟨h, hh⟩ := hd
  have h0 : M.charpoly.eval o = 0 := by
    apply Subtype.ext
    have e : (M.map (algebraMap (Ol l) (Ql l))).charpoly = M.charpoly.map (algebraMap (Ol l) (Ql l)) :=
      Matrix.charpoly_map _ _
    rw [Polynomial.IsRoot, e] at hr
    have := Polynomial.eval_map_apply (p := M.charpoly) (algebraMap (Ol l) (Ql l)) o
    exact this.symm.trans hr |>.trans rfl
  have h1 : (o - 1) ^ a = -((l : Ol l) * h.eval o) := by
    have := congrArg (Polynomial.eval o) hh
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_C, h0, zero_sub] at this
    rw [← this, neg_neg]
  refine (hN l a a (fun _ => 1) 1 (fun _ => rfl) (by simp)).2.2 _ m hα hl ?_
  have h2 : ((o : Ql l) - 1) ^ a = -((l : Ql l) * ((h.eval o : Ol l) : Ql l)) := by
    exact_mod_cast congrArg Subtype.val h1
  rw [← norm_pow, h2, norm_neg, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (mem_padicClosureIntegers_iff_norm_le_one₂.1 (h.eval o).2)

end TameRootsOfUnity

theorem ty0 : T.IwahoriInertiaDiagonal := by
  intro l a _ E F L _ T Γ _ U Δ D n _ _ τ 𝒜 Q b χ w P x hQ hwQ hov hbw hne hχ1 hq hocc
  obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif w
  have hb : ∀ i, b w i < a := (hQ.1 w hwQ).2.2.1
  obtain ⟨hgd, -, -, hχ⟩ := hQ.1 w hwQ
  have hq' : (Ideal.absNorm w.asIdeal : kl l) = 1 := by
    have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
    simpa using (CharP.natCast_eq_natCast (kl l) l).2 hq
  obtain ⟨f, hfV, hf0, hfI, u, hu⟩ := HeckeEigensystems.iwahori_heckeOp_eigenvector D TameTaylorWilesSystems.T.formsFreeBaseChange_holds TameTaylorWilesSystems.h1 ParahoricCharacters.blkIw 𝒜 hQ hwQ hb hχ1 hq' hϖ x hocc
  have e : (fun i => χ w ⟨b w i, hb i⟩) = χ w := funext fun i => congrArg _ (Fin.ext (congrFun hbw i))
  rw [e] at hfI hu
  obtain ⟨X, hX, -⟩ := 𝒜.ps x w P ϖ (fun i => i.val) (fun i => i.2) (χ w) u hgd hov hϖ (fun _ _ h => h) hχ
    (fun i j h => hne i j fun e => h (congrArg _ e)) ((Submodule.ne_bot_iff _).2 ⟨f, ⟨hfV, hfI⟩, hf0⟩) f
    ⟨hfV, hfI⟩ hf0 hu
  exact ⟨X, hX⟩

theorem g4 (hU : T.Up) (hR : T.Root) (hN : T.Nil) : T.G4 := by
  intro l a _ E F L _ Ts ρb Γ _ U Δ D n _ _ τ 𝒜 Q b χ w P x σ hCM hfd hl hT hOv hIrr hQ hwQ hov hbw hχw hq
    htriv hocc hσ hIso g hg
  have hFL : F ≤ L := hCM.le
  set Q₁ := Q.erase w with hQ₁
  have hsub : ∀ w' ∈ Q₁, w' ∈ Q := fun _ h => Finset.mem_of_mem_erase h
  choose pr hpr using fun w' : TameTaylorWilesSystems.Pl L => S1.exists_liesOver₂ w'
  set T' := Ts ∪ Q₁.image pr with hT'
  have hOut : ∀ P' : Ideal Zb, P'.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T' P' →
      PolarisedDeformation.GreenbergWilesCohomology.Out F Ts P' ∧ ∀ w' ∈ Q₁, ¬ Ov w' P' := fun P' _ h =>
    ⟨fun P'' h' => h P'' (Finset.mem_union_left _ h'), fun w' hw' o =>
      h (pr w') (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw'))
        (TaylorWilesLevels.same_mono hFL (TaylorWilesLevels.same_of_over (hpr w') o))⟩
  have hgdw : Gd F T' w := fun P' o => by
    obtain ⟨h1, h2⟩ := (hQ.1 w hwQ).1 P' o
    refine ⟨fun P'' h => ?_, h2⟩
    rcases Finset.mem_union.1 h with h | h
    · exact h1 P'' h
    · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 h
      exact hQ.2 w' (hsub w' hw') w hwQ (Finset.ne_of_mem_erase hw') _ _ (hpr w') o
  choose M hM0 hMr using fun w' : TameTaylorWilesSystems.Pl L => TameRootsOfUnity.tame_N w' l
  obtain ⟨E', hEE', hfd', hmem⟩ := PolarisedDeformation.th3.exists_finiteDimensional_ge_mem E hfd (Q₁.biUnion fun w' => nthRootsFinset (M w') (1 : Ql l))
  have hAdm₁ : Adm F Ts Q₁ b χ := ⟨fun w' h => hQ.1 w' (hsub w' h),
    fun w' h w'' h' => hQ.2 w' (hsub _ h) w'' (hsub _ h')⟩
  have hm : ∀ w' ∈ Q₁, ∀ j y, Valued.v y = 1 → χ w' j y ∈ OE E' := fun w' h j y hy => by
    have ht := (hAdm₁.1 w' h).2.2.2 j
    exact mem_coefficientRing_iff.2 ⟨hmem _ (Finset.mem_biUnion.2 ⟨w', h, (mem_nthRootsFinset (hM0 w') 1).2
      (hMr w' _ ht y hy)⟩), (CgF.norm_tame ht hy).le⟩
  obtain ⟨χo, hAo, hco⟩ := TameRootsOfUnity.exists_cut hAdm₁ hm
  obtain ⟨D', hD'⟩ := hU l a E F L Ts T' Γ U Δ D n τ 𝒜 Q₁ b hFL (fun w' h => (hAdm₁.1 w' h).1) hOut
  obtain ⟨τ', 𝒜', e, -, hr, hx⟩ := hD' E' χo hEE' hAo
  have hAw : Adm F T' {w} b (1 : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l) := by
    refine ⟨fun w' h => ?_, fun w' h w'' h' hne => ?_⟩
    · rw [Finset.mem_singleton] at h; subst h
      obtain ⟨-, mo, lt, -⟩ := hQ.1 w' hwQ
      exact ⟨hgdw, mo, lt, fun _ => ⟨rfl, fun _ _ _ _ => (mul_one 1).symm, fun _ _ => rfl⟩⟩
    · rw [Finset.mem_singleton] at h h'; exact absurd (h.trans h'.symm) hne
  obtain ⟨-, -, hiff⟩ := hx {w} b 1 hAw
  have hex : e (e.symm x) = x := e.apply_symm_apply x
  have hcb : cb Q₁ b b = b := funext fun w' => by unfold cb; split_ifs <;> rfl
  have hun : Q₁ ∪ {w} = Q := by
    ext y; by_cases hy : y = w
    · simp [hy, hwQ]
    · simp [hQ₁, hy]
  have hval : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → χ w' j y =
      cb Q₁ (fun w j y => (χo w j y : Ql l)) (1 : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l) w' j y := fun w' h j y hy => by
    unfold cb
    split_ifs with h1
    · exact (hco w' h1 j y hy).symm
    · have : w' = w := by
        by_contra hne; exact h1 (Finset.mem_erase.2 ⟨hne, h⟩)
      subst this; exact hχw j y
  have hocc' : 𝒜'.OccursAtLevel₂ {w} b 1 (e.symm x) := by
    rw [hiff, hex, hcb, hun]
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hocc
    exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, TameRootsOfUnity.S_le D Δ _ Q b hval hf.2⟩, hf0⟩
  have hIso' : AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen (𝒜'.r (e.symm x))) := by rw [hr, hex]; exact hIso
  have hlP : (l : Zb) ∉ P := hT P hov.1 ((hQ.1 w hwQ).1 P hov).1
  have hty := TameTaylorWilesSystems.interpolationModPower_holds l a E' F L T' ρb Γ (D.lev Q₁ b) Δ D' n τ' 𝒜' w P b 2 1 (e.symm x) σ hCM hfd'
    (fun P' h1 h2 => hT P' h1 (hOut P' h1 h2).1)
    ⟨hOv.1, hOv.2.1, fun g hg i j => PolarisedDeformation.th3.residue_range_mono_coeff hEE' (hOv.2.2 g hg i j)⟩ hIrr hAw hov hq
    (by rw [pow_one]; omega) hocc' hσ hIso' g hg
  have hcount : (fun j : Fin a => (Finset.univ.filter fun i => b w i = j).card) = fun _ => 1 := by
    funext j
    refine Finset.card_eq_one.2 ⟨j, ?_⟩
    ext i
    simp [hbw, Fin.ext_iff]
  rw [hcount] at hty
  have hroots := (hR a l L P σ hov.1 hlP ⟨fun x hx y hy => hσ.1.1 x hx.2 y hy.2,
    hσ.1.2.mono fun _ h => h.2⟩ fun g hg => (hσ.2 g hg.2).trans (htriv g hg)).1 g hg
  refine (hN l a a (fun _ => 1) _ (fun _ => rfl) (by simp)).2.1 fun α hα => ?_
  obtain ⟨m, hm'⟩ := hroots α hα
  exact TameRootsOfUnity.root_one hN hl (σ g).val hty hm' hα

end RankTwoModularityLifting
