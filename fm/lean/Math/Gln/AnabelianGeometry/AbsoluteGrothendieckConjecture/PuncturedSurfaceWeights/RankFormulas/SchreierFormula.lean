import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.FreeIndexP.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IndexPInduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank
namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section core
open AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.FreeIndexP

theorem card_schreier_index_set {h : ℕ} (i0 : Fin h) :
    Nat.card {q : Fin h × ZMod p // q.1 ≠ i0 ∨ q.2 = -1} + (p - 1) = h * p := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc : (Finset.univ.filter (fun q : Fin h × ZMod p => ¬ (q.1 ≠ i0 ∨ q.2 = -1))).card = p - 1 := by
    have e : Finset.univ.filter (fun q : Fin h × ZMod p => ¬ (q.1 ≠ i0 ∨ q.2 = -1)) =
        ({i0} : Finset (Fin h)) ×ˢ (Finset.univ.erase (-1 : ZMod p)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_erase, and_true, not_or, not_not, ne_eq]
    rw [e, Finset.card_product, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, one_mul]
  rw [← hc, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, ZMod.card]

theorem exists_freeSys_ker_rank {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {U U' : Subgroup F} {h : ℕ} (x : Fin h → U) (hx : FreeSys p U h x)
    (e : U →* Multiplicative (ZMod p))
    (he : IsLocallyConstant e) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1) (hle : U' ≤ U)
    (i0 : Fin h) (ha : e (x i0) = Multiplicative.ofAdd 1) :
    ∃ (h' : ℕ) (a' : Fin h' → U'), FreeSys p U' h' a' ∧ h' + (p - 1) = h * p := by
  classical
  let ι := {q : Fin h × ZMod p // q.1 ≠ i0 ∨ q.2 = -1}
  let y : ι → U' := fun q => ⟨_, schreierElement_mem e (x i0) hmem ha (x q.1.1) q.1.2⟩
  have hcard : Fintype.card ι + (p - 1) = h * p := by
    rw [← Nat.card_eq_fintype_card]; exact card_schreier_index_set p i0
  suffices H : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : ι → P,
      ∃! t : U' →* P, IsLocallyConstant t ∧ ∀ q, t (y q) = α q by
    let σ := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun i => y (σ.symm i), fun P _ _ hP α => ?_, hcard⟩
    obtain ⟨t, ⟨htl, hty⟩, hu⟩ := H P hP (fun q => α (σ q))
    refine ⟨t, ⟨htl, fun i => by simpa using hty (σ.symm i)⟩, fun t' ht' => ?_⟩
    exact hu t' ⟨ht'.1, fun q => by simpa using ht'.2 (σ q)⟩
  intro P _ _ hP α
  have hEq : ∀ t1 t2 : U' →* P, IsLocallyConstant t1 → IsLocallyConstant t2 →
      (∀ q, t1 (y q) = t2 (y q)) → t1 = t2 := by
    intro t1 t2 h1 h2 h12
    have hIx : ∀ i, cyclicWreathInducedHom e (x i0) hmem ha t1 (x i) = cyclicWreathInducedHom e (x i0) hmem ha t2 (x i) := by
      intro i
      refine cyclicWreath_ext (fun j => ?_) rfl
      rw [Ind_fst, Ind_fst]
      by_cases hq : i ≠ i0 ∨ j = -1
      · exact h12 ⟨(i, j), hq⟩
      · push Not at hq
        obtain ⟨hi, hj⟩ := hq
        have hz : ((x i0 ^ j.val * x i * (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val)⁻¹ : U) : F)
            = ((1 : U') : F) := by
          rw [hi, schreierElement_self_eq_one e (x i0) ha j hj]; rfl
        rw [monoidHom_mk_eq_of_coe_eq t1 _ hz, monoidHom_mk_eq_of_coe_eq t2 _ hz, map_one, map_one]
    have hI : cyclicWreathInducedHom e (x i0) hmem ha t1 = cyclicWreathInducedHom e (x i0) hmem ha t2 :=
      (hx (cyclicWreath p P) (isPGroup_cyclicWreath hP) (fun i => cyclicWreathInducedHom e (x i0) hmem ha t1 (x i))).unique
        ⟨isLocallyConstant_cyclicWreathInducedHom e (x i0) hmem ha t1 h1 he, fun i => rfl⟩
        ⟨isLocallyConstant_cyclicWreathInducedHom e (x i0) hmem ha t2 h2 he, fun i => (hIx i).symm⟩
    ext w
    rw [← cyclicWreathInducedHom_fst_zero e (x i0) hmem ha hle t1 w, ← cyclicWreathInducedHom_fst_zero e (x i0) hmem ha hle t2 w, hI]
  let β : Fin h → ZMod p → P := fun i j => if hq : i ≠ i0 ∨ j = -1 then α ⟨(i, j), hq⟩ else 1
  let γ : Fin h → cyclicWreath p P := fun i => (β i, Multiplicative.toAdd (e (x i)))
  obtain ⟨T, ⟨hTl, hTx⟩, -⟩ := hx (cyclicWreath p P) (isPGroup_cyclicWreath hP) γ
  have hT2 : ∀ g, (T g).2 = Multiplicative.toAdd (e g) := by
    have h3 : cyclicWreathSnd.comp T = e :=
      (hx (Multiplicative (ZMod p)) isPGroup_Z (fun i => e (x i))).unique
        ⟨by rw [MonoidHom.coe_comp]; exact hTl.comp _, fun i => by
          show Multiplicative.ofAdd (T (x i)).2 = e (x i)
          rw [hTx]; rfl⟩ ⟨he, fun i => rfl⟩
    intro g
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h3 g)
  have hpow : ∀ k : ℕ, k < p → (T (x i0 ^ k)).1 0 = 1 :=
    cyclicWreath_hom_pow_fst e (x i0) ha T hT2 (fun k hk => by
      rw [hTx]
      show β i0 (k : ZMod p) = 1
      simp [β, ne_neg_one k hk])
  obtain ⟨t, htl, hty⟩ : ∃ t : U' →* P, IsLocallyConstant t ∧ ∀ q, t (y q) = α q := by
    refine ⟨cyclicWreathRestriction e hmem hle T hT2, isLocallyConstant_cyclicWreathRestriction e hmem hle T hT2 hTl, fun q => ?_⟩
    obtain ⟨⟨i, j⟩, hq⟩ := q
    have hzm : Multiplicative.toAdd
        (e (x i0 ^ j.val * x i * (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val)⁻¹)) = 0 :=
      (mem_iff_toAdd_character_eq_zero e hmem _).1 (schreierElement_mem e (x i0) hmem ha (x i) j)
    have key : T (x i0 ^ j.val * x i * (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val)⁻¹) *
        T (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val) = T (x i0 ^ j.val) * T (x i) := by
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]
    have k1 := congrArg (fun w : cyclicWreath p P => w.1 0) key
    simp only [cyclicWreath_mul_fst] at k1
    rw [hT2, hzm, zero_add, hpow _ (ZMod.val_lt _), mul_one, hT2, toAdd_character_pow_eq_natCast e (x i0) ha,
      ZMod.natCast_zmod_val, zero_add, hpow _ (ZMod.val_lt _), one_mul, hTx] at k1
    show (T (x i0 ^ j.val * x i * (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val)⁻¹)).1 0 = _
    rw [k1]
    show β i j = _
    simp only [β, dif_pos hq]
  exact ⟨t, ⟨htl, hty⟩, fun t' ht' => hEq t' t ht'.1 htl (fun q => (ht'.2 q).trans (hty q).symm)⟩

theorem exists_freeSys_rank_of_idxP {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (U U' : Subgroup F) {h : ℕ} (x : Fin h → U) (hx : FreeSys p U h x)
    (hI : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p U U') :
    ∃ (h' : ℕ) (a' : Fin h' → U'), FreeSys p U' h' a' ∧ h' + (p - 1) = h * p := by
  obtain ⟨hle, ch, hchl, hchs, hchm⟩ := hI
  have hex : ∃ i0, ch (x i0) ≠ 1 := by
    by_contra hc
    push Not at hc
    have h1 : ch = 1 := (hx (Multiplicative (ZMod p)) isPGroup_Z (fun _ => 1)).unique
      ⟨hchl, hc⟩ ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
    obtain ⟨g, hg⟩ := hchs (Multiplicative.ofAdd 1)
    rw [h1, MonoidHom.one_apply] at hg
    have h2 := congrArg Multiplicative.toAdd hg
    rw [toAdd_one, toAdd_ofAdd] at h2
    exact zero_ne_one h2
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨c, hcdef⟩ : ∃ c, c = Multiplicative.toAdd (ch (x i0)) := ⟨_, rfl⟩
  have hc : c ≠ 0 := by
    rintro rfl
    apply hi0
    rw [← ofAdd_toAdd (ch (x i0)), ← hcdef]
    rfl
  let e : U →* Multiplicative (ZMod p) := (powMonoidHom (c⁻¹).val).comp ch
  have he_apply : ∀ g, Multiplicative.toAdd (e g) = c⁻¹ * Multiplicative.toAdd (ch g) := by
    intro g
    show Multiplicative.toAdd (ch g ^ (c⁻¹).val) = _
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  refine exists_freeSys_ker_rank p x hx e (hchl.comp _) (fun g => ?_) hle i0 ?_
  · rw [hchm g]
    constructor
    · intro h1
      apply Multiplicative.toAdd.injective
      rw [he_apply, h1, toAdd_one, mul_zero]
    · intro h1
      have h2 := congrArg Multiplicative.toAdd h1
      rw [he_apply, toAdd_one] at h2
      have h3 : Multiplicative.toAdd (ch g) = 0 := (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hc)
      apply Multiplicative.toAdd.injective
      rw [h3]; rfl
  · apply Multiplicative.toAdd.injective
    rw [he_apply, toAdd_ofAdd, ← hcdef, inv_mul_cancel₀ hc]

end core

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem finrank_hc_eq_of_freeSys (V : Subgroup F) (hV : IsOpen (V : Set F)) {h : ℕ} (a : Fin h → V)
    (ha : FreeSys p V h a) : Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p V) = h := by
  classical
  let L : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] (Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : V → ℂ_[p]) (a i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_zero_of_free V hV a ha _ f.2 (fun i => congrFun hf i)
  have hsingle : ∀ j, ∃ f : ContinuousPadicComplexHoms p V, L f = Pi.single j 1 := by
    intro j
    obtain ⟨l, hl, hlv⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_free p ha)
      (fun i => if i = j then (1 : ℤ_[p]) else 0)
    refine ⟨⟨fun z => AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.padicIntToPadicComplex₅ p (l z), AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.isHom_padicIntToPadicComplex_comp p V l hl⟩, funext fun s => ?_⟩
    show AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.padicIntToPadicComplex₅ p (l ((a s : V) : F)) = (Pi.single j (1 : ℂ_[p]) : Fin h → ℂ_[p]) s
    rw [hlv s, Pi.single_apply]
    split_ifs <;> simp
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin h)).span_eq,
      Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨f, hf⟩ := hsingle j
    exact ⟨f, by rw [hf, Pi.basisFun_apply]⟩
  rw [(LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

theorem schreier_exists_freeSys_rank (hP : ProP p F) {h : ℕ} (a : Fin h → (⊤ : Subgroup F)) (ha : FreeSys p ⊤ h a)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ (h' : ℕ) (a' : Fin h' → V), FreeSys p V h' a' ∧ h' + V.index = 1 + V.index * h := by
  have key := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p) F hP (fun V => ∃ (h' : ℕ) (a' : Fin h' → V),
      FreeSys p V h' a' ∧ h' + V.index = 1 + V.index * h) ⟨h, a, ha, by rw [Subgroup.index_top]; ring⟩
    (by
      rintro U U' - ⟨h1, a1, ha1, he⟩ hI
      obtain ⟨h2, a2, ha2, e2⟩ := exists_freeSys_rank_of_idxP p U U' a1 ha1 hI
      refine ⟨h2, a2, ha2, ?_⟩
      rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.index_eq_mul_of_idxP p U U' hI]
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      have e3 : h1 * p + U.index * p = p + U.index * h * p := by
        have := congrArg (· * p) he
        simp only [add_mul] at this
        linarith
      have e4 : p - 1 + 1 = p := Nat.sub_add_cancel hp1
      nlinarith) V hV
  exact key
end

theorem riemann_hurwitz_free : RiemannHurwitzFree p := by
  intro F _ _ _ _ _ _ hP hFr V hV
  obtain ⟨h, a, ha⟩ := hFr
  obtain ⟨h', a', ha', he⟩ := schreier_exists_freeSys_rank p hP a ha V hV
  rw [finrank_hc_eq_of_freeSys p V hV a' ha', finrank_hc_eq_of_freeSys p ⊤ isOpen_univ a ha]
  exact he

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas
