import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.Word
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.WeightParameters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
open scoped ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
variable {p : ℕ} [Fact p.Prime] {W W₀ R L : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R] [Field L]
  {D : Setting p} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {𝔞 : LevelAlphabet 𝔱 S}
  [Module.Finite W₀ W] [IsLocalRing R] [Algebra R L] [IsLocalHom (algebraMap R L)] (σ : EdgeLemmas.Site 𝒪 𝔰 ν) (s : Seed b 𝔶 S 𝔰) (U : IsUnobstructed₃ 𝔶 S)

theorem cells (kz : 𝔞.HasKatz 𝒪 S) : Cells 𝔱.𝔫 𝒪 (Sh.lim ν.Λ) (EdgeLemmas.lift ν) ((𝔱.fr n S).polys (𝔞.set n)).toSubmonoid := by
  refine ⟨funext fun i => (Sh.Oper.pushHom (ν.st i.1).toRingHom le_rfl).map_one, fun a b => funext fun i => (Sh.Oper.pushHom (ν.st i.1).toRingHom le_rfl).map_mul (a i) (b i),
    fun U => QuotientGroup.mk_surjective.forall.2 fun g => ?_⟩
  obtain ⟨l, h⟩ := kz U g
  obtain ⟨la, ap, e⟩ := h n
  refine ⟨𝔞.op n l, Subring.subset_closure (.inl ⟨l, rfl⟩), push_cell 𝔱.𝔫 𝒪 (fun i => (ν.st i.1).toRingHom) (fun i a => ?_)
    (Sh.isSt_st fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)) ν.oo ν.ultrapowerMap_lim ap e⟩
  exact ((ν.st i.1).commutes (algebraMap W₀ _ a)).trans (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1))
    ((congrArg (algebraMap (𝔱.fr n S).Λ ν.Λ) (IsScalarTower.algebraMap_apply W₀ W _ a)).trans (IsScalarTower.algebraMap_apply W _ _ _).symm))

theorem kills_of {Ω : Type*} [Ring Ω] (X : Ex.OrdinaryComplexParts R Ω) {𝔐 : Subring Ω} {a : 𝔐 →* End X.X} {θ : 𝔐 →* L} {j I t} (top : EdgeLemmas.RankOnePolynomial.Top (MC.GeneralisedEigenspace₂.hm j) a θ I t) (ha : ∀ T, a T = X.op T.1)
    {χ : Ω → R} (res : ∀ T : 𝔐, algebraMap R L (χ T.1) = θ T) {k} (m : k ∈ I) : ∃ z, Ex.Unital 𝔐 χ z ∧ ∀ x, k • (HomologicalComplex.homologyMap (X.act z) j).hom x = 0 := by
  obtain ⟨w, ne, z⟩ := top.kill
  obtain ⟨ι, _, c, T, e⟩ := EdgeLemmas.RankOnePolynomial.exists_sum w
  refine ⟨∑ i, .single (T i).1 (c i), ⟨(Finsupp.supported R R (𝔐 : Set Ω)).sum_mem fun i _ => Finsupp.single_mem_supported _ _ (T i).2, ?_⟩, fun x => ?_⟩
  · refine IsUnit.of_map (algebraMap R L) (Finsupp.linearCombination R χ _) (Ne.isUnit ?_)
    simpa [e, res, Algebra.smul_def] using ne
  · have : X.act (∑ i, .single (T i).1 (c i)) = EdgeLemmas.RankOnePolynomial.pol a w := by
      rw [e]; exact (map_sum (Finsupp.linearCombination R X.op) ..).trans (Finset.sum_congr rfl fun i _ => by rw [ha, Finsupp.linearCombination_single])
    rw [this]; exact LinearMap.congr_fun ((map_smul (MC.GeneralisedEigenspace₂.hm j) ..).symm.trans (z k m)) x

theorem kills_frame {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {Z : Set (𝔣.Ops 𝔫)} {g : 𝕋 (OO W) D.K n →+* R} {ρ} (e : g.comp 𝔣.ι = ρ) {θ : 𝔣.polys Z →* L} {j I t}
    (top : EdgeLemmas.RankOnePolynomial.Top (MC.GeneralisedEigenspace₂.hm j) (EdgeLemmas.opP Z g) θ I t) {χ : _ → R} (res : ∀ T : 𝔣.polys Z, algebraMap R L (χ T.1) = θ T) {k} (m : k ∈ I) :
    ∃ z, Ex.Unital (𝔣.polys Z) χ z ∧ ∀ x, k • (HomologicalComplex.homologyMap ((𝔣.cxR (𝔣.ord 𝔫) ρ).act z) j).hom x = 0 := by
  have : 𝔣.cxR (𝔣.ord 𝔫) ρ = ⟨𝔣.cx (𝔣.ord 𝔫) g, 𝔣.op _ g⟩ := by subst e; rfl
  rw [this]
  exact kills_of ⟨𝔣.cx (𝔣.ord 𝔫) g, 𝔣.op _ g⟩ top (fun _ => rfl) res m

theorem side_le {K : Ideal σ.B} : Sh.PatchedCrossing.fam σ.x (side C.edge (C.c' = 0)) ≤ K ↔ ∀ a ∈ S.U, σ.f (uu ν C a) ∈ K := Sh.PatchedCrossing.fam_le.trans <| forall₂_congr fun a _ => by
  have cc := EdgeLemmas.cut_cases C
  have v := Summands₂.sh_val (show C.c' + C.k' ≤ n by omega)
  have e (i : Fin (n + 1)) : side C.edge (C.c' = 0) i ↔ C.c' ≤ i ∧ i ≤ C.c' + C.k' := by unfold side; split_ifs <;> simp <;> omega
  have : ∏ i : Fin (C.k' + 1), (ν.y.st.δ (sh C.c' i) a).1 = ∏ k, (ν.y.st.δ k (if side C.edge (C.c' = 0) k then a else 1)).1 := by
    refine Fintype.prod_of_injective (sh C.c') (fun i k h => by have := v i; have := v k; omega) _ _ (fun k h => ?_) fun i => by rw [if_pos ((e _).2 (by rw [v]; omega))]
    rw [if_neg fun c => h (by rw [e] at c; exact ⟨⟨k - C.c', by omega⟩, Fin.ext ((v _).trans (Nat.add_sub_cancel' c.1))⟩), map_one, Units.val_one]
  rw [Ideal.Quotient.mk_eq_one_iff_sub_mem, uu, this, map_prod, ← Sh.PerfectComplexOperators.under_chr σ.under, map_sub, map_one]; rfl

include s U
theorem exists_u : ∃ a ∈ S.U, σ.γ (σ.f (uu ν C a)) ∉ σ.I b ∅ ∧ σ.γ (σ.f (uu ν C a)) ∈ σ.I b {C.edge} ∧ ∀ Q ≤ (σ.I b {C.edge}).comap σ.γ, Q.IsPrime →
    (Pat.real 𝒪.κ).toEnds.hat (Sh.endsAt (C.edge + 1) false) σ.x ≤ Q → ¬ 𝒪.Th.sheet σ.x ≤ Q → σ.f (uu ν C a) ∈ Q := by
  have lt : C.edge < n := by have := EdgeLemmas.cut_cases C; omega
  have e (m c j) : side m c j ≠ side m c (j + 1) ↔ j = m := by unfold side; split_ifs <;> simp <;> omega
  have key (Z) := (side_le σ (C := C)).symm.trans (σ.fam_le (K := σ.I b Z))
  simp only [e, σ.t_mem s U] at key
  obtain ⟨a, m, off⟩ := not_forall₂.1 fun h => (key ∅).1 h ⟨_, lt⟩ rfl
  refine ⟨a, m, off, (key {C.edge}).2 (fun _ => id) a m, fun Q le _ on off => ?_⟩
  rw [show Sh.endsAt (C.edge + 1) false = fun _ => true from Function.update_eq_self_iff.2 rfl, ← σ.hat₀_eq] at on
  exact (side_le σ).1 (on_side σ.x 𝒪.real σ.chain.large σ.chain.seed on off (fun J l j ne => (σ.t_mem s U j).1 (σ.fam_le.1 (l.trans le) j ne)) _) a m

theorem exists_params : ∃ l, (𝔱.fr n S).weightIdeal₂ (blk D b) = .ofList l ∧ .ofList (l.map (σ.γ.comp (σ.f.comp ν.oo))) = σ.I b ∅ ∧ AlongRegularLocalRings ⊥ (l.map (σ.γ.comp (σ.f.comp ν.oo))) ∧
    ∀ Z, Along (Param ((σ.I b Z).comap (σ.γ.comp (σ.f.comp ν.oo)))) ⊥ ((𝔱.fr n S).wInLimitRing :: l) := by
  obtain ⟨l, e, h⟩ := exists_list (𝔱.fr n S) U (blk D b)
  have ker := (σ.domain s U).2
  have pr := σ.prime s U
  have z := (Ideal.map_eq_bot_iff_le_ker _).2 σ.ker
  have mp : ((𝔱.fr n S).weightIdeal₂ (blk D b)).map (σ.u.comp (toU _)) = σ.I b ∅ := by
    have : (zer D b ∅).all (OO W) n S = Cond.all (OO W) n {} S ⊔ (relWt _ n (blk D b)).map (data (OO W) D.K n).toRingHom :=
      (congrArg (_ ⊔ ·) (Ex.SheetLemmas.ideal_wt (blk D b).wt)).trans (sup_assoc ..).symm
    rw [EdgeLemmas.Site.I, this, Ideal.map_sup, z, bot_sup_eq, Ideal.map_map]
    exact map_wtsR_eq_map_relWt _ (f := σ.u.comp (data (OO W) D.K n).toRingHom) (fun _ m => ker.ge (Ex.SheetLemmas.rel₀_le U m)) _
  have N (Z) : Nice (Cond.locus {} 𝔶 S) ((σ.I b Z).comap σ.u) 𝔶 :=
    s.nice ⟨inferInstance, ker.ge.trans (Ideal.ker_le_comap _), (Ideal.comap_mono (le_maximalIdeal (pr Z).ne_top)).trans σ.centre.le⟩
  replace h (Z) := h _ (N Z) (by rw [Ideal.mem_comap, map_natCast]; exact σ.p_notMem s U Z) (by rw [Ideal.comap_comap]; exact Ideal.le_comap_of_map_le (mp.le.trans (σ.I_mono (Set.empty_subset Z))))
  rw [e, Ideal.map_ofList] at mp
  rw [show σ.γ.comp (σ.f.comp ν.oo) = σ.u.comp (toU _) from RingHom.ext σ.gamma_ultrapowerMap]
  refine ⟨l, e, mp, ?_, fun Z => ?_⟩
  · have := (σ.regular s U EdgeLemmas.nil_std ((sheet_le_all _).trans (s.zero_condition_all_le ∅))).1
    rw [z] at this
    have := ArtinAllFields.RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ (σ.G ⧸ (⊥ : Ideal σ.G))
    have : IsCM σ.G := .of_equiv (RingEquiv.quotientBot σ.G)
    rw [RingHom.coe_comp, ← List.map_map] at mp ⊢
    exact regular_sequence_map_of_isPrime (col_iff.2 fun I I' a y le => col_iff.1 (.of_lift σ.ker σ.flatG) I I' a y ((σ.ker.trans ker.le).trans le)) ker.ge mp (U.regAt (Ex.SheetLemmas.at_sheet U) (N _)) (h _)
  have w : toU _ (𝔱.fr n S).wInLimitRing ∈ Cond.locus {} 𝔶 S := ker.le ((σ.gamma_ultrapowerMap _).symm.trans σ.γ_w)
  rw [← Ideal.comap_comap]
  exact ⟨param_w _ (((σ.I b Z).comap σ.u).comap (data (OO W) D.K n).toRingHom) ((N Z).ge w),
    along_comap (h Z) (Ideal.map_le_of_le_comap (sup_le bot_le ((Ideal.span_singleton_le_iff_mem _).2 w)))⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
