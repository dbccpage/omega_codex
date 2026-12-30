import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.CohomologyClass
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.GammaFactor
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Frames
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.RayClassPullback
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Koszul

namespace ArtinSoluble.C.Zeta.Flip
open Z PadicHodge Rec
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {G : Subgroup GQ} {ι : Type} [Fintype ι]

namespace GlobalMeasure
open Filter Topology
variable {F : IntermediateField ℚ Qb} [NumberField F]

theorem smul_one (c : ℤ_[p]) : c • (1 : ℂ_[p]) = algebraMap ℚ_[p] _ c := by
  have : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) := ⟨fun a => uniformContinuous_const_smul (a : ℚ_[p])⟩
  exact (UniformSpace.Completion.coe_smul c (1 : Qp p)).symm.trans (congrArg _ (Algebra.algebraMap_eq_smul_one c).symm)

theorem exists_root (mu : ∀ a ∈ grp F, ‖cyc p a - 1‖ < 1) : ∃ ζ : F, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  refine ⟨⟨ζ, (InfiniteGalois.fixedField_fixingSubgroup F).le fun a => ?_⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  refine (cyclotomicCharacter.spec p (n := 1) a.1.toRingEquiv ζ (by simpa using h.1)).trans ?_
  have k := mu a a.2
  rw [cyc] at k
  generalize (cyclotomicCharacter Qb p a.1.toRingEquiv).1 = c at k ⊢
  obtain ⟨d, e⟩ := (PadicInt.norm_lt_one_iff_dvd (c - 1)).1 <| by
    rwa [GlobalMeasure.smul_one, ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap'] at k
  have z : (p : ZMod (p ^ 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by simp)
  rw [eq_add_of_sub_eq e, map_add, map_mul, map_natCast, z, zero_mul, zero_add, map_one,
    ZMod.val_one'' (by simpa using (Fact.out : p.Prime).ne_one), pow_one]

theorem exists_ord (S : Finset (Pl F)) (n : Pl F → ℤ) : ∃ γ : Fˣ, ∀ v ∈ S, ord v γ.1 = n v := by
  choose x hx using fun v => HeckeSeries₂.ord_surj v (n v)
  obtain ⟨y, h, -⟩ := HeckeSeries₂.approx' S.finite_toSet (fun v => v.1.valuation F (x v)) (by simp) fun v => x v
  refine ⟨TateFactors.un y, fun v m => ?_⟩
  have e := Valuation.map_eq_of_sub_lt _ (h ⟨v, m⟩)
  rw [TateFactors.coe_toUnit_of_ne_zero (by rintro rfl; simpa using e.symm), ord, e]; exact hx v

theorem bij_out : Function.Bijective fun a : GQ ⧸ grp F => Zeta.emb F a.out :=
  ⟨fun a b e => by simpa using QuotientGroup.eq.2 ((emb_eq_iff F).1 e),
    (emb_onto F).forall.2 fun a => ⟨a, (emb_eq_iff F).2 (QuotientGroup.eq.1 (Quotient.out_eq _))⟩⟩

theorem dual (L : Leg p) {χ g} {ψ : Rec.Char p L.𝒢} (h : ∀ s : L.K.fixingSubgroup, ψ.toC (L.A.gal s) = (cyc p / χ) (B.loc g s))
    (s : L.K.fixingSubgroup) : Rec.Char.toC (L.A.eps / ψ) (L.A.gal s) = χ (B.loc g s) := by
  have e : cyc p (B.loc g s) = L.A.eps.toC (L.A.gal s) := by
    have : cyclotomicCharacter Qb p (toAbsoluteGalois p (B.dec g s)).toRingEquiv = _ := B.eps_dec g s
    rw [B.toAbsoluteGalois_decomposition_eq_local] at this
    change _ = algebraMap (Qp p) ℂ_[p] (L.A.eps _)
    rw [cyc, this, L.A.eps_gal, GlobalMeasure.smul_one]; rfl
  have d : Rec.Char.toC (L.A.eps / ψ) (L.A.gal s) = L.A.eps.toC (L.A.gal s) / ψ.toC (L.A.gal s) :=
    (congrArg (algebraMap (Qp p) ℂ_[p]) (Units.val_div_eq_div_val (L.A.eps _) (ψ _))).trans (map_div₀ ..)
  rw [d, h, Pi.div_apply, e, div_div_cancel₀ ((Group.isUnit _).map _).ne_zero]

theorem pair_sum {A : Type} [Fintype A] {m : ι → ℕ} {μ : A → (∀ i, Rec.Pole p (Fin (m i))) → ℂ_[p]} (α) {C : ℝ} (h : ∀ a x, ‖μ a x‖ ≤ C) :
    pair (fun x => ∑ a, μ a x) α = ∑ a, pair (μ a) α := by
  classical
  simp only [pair, Finset.smul_sum]
  refine Summable.tsum_finsetSum fun a _ => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Tendsto.zero_mul_isBoundedUnder_le ?_ (isBoundedUnder_of ⟨C, h a⟩))
  have null (i) : Tendsto (α i) cofinite (𝓝 0) := by simpa [cocompact_eq_cofinite] using zero_at_infty (α i)
  rw [← coprodᵢ_cofinite, Filter.coprodᵢ, tendsto_iSup]
  intro i
  simp only [Fintype.prod_eq_mul_prod_compl i]
  exact ((null i).comp tendsto_comap).zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨∏ j ∈ {i}ᶜ, ‖α j‖, fun x =>
    (norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => (α j).toBCF.norm_coe_le_norm _)⟩)

variable {d : ℕ} {σ : Fin d → GQ} {k : GQ → ℤ} (h : t.Good) (le : grp F ≤ t.k) (e : t.IsEnum (grp F) σ) (c : t.Crit k)
include h le e c

omit le in
theorem exists_nat_weights₂ (i) : ∃ a b : ℕ, k (σ i) = (a + 1 : ℕ) ∧ k (Qb.conj * σ i) = -b := by
  have := (c _).2 (e.mem i)
  have := (c (Qb.conj * σ i)).not.2 (by simp [h.conj_mem, e.mem])
  exact ⟨(k (σ i) - 1).toNat, (-k (Qb.conj * σ i)).toNat, by omega, by omega⟩

theorem invMon_eq {κ : (F →+* ℂ) → ℤ} (hκ : ∀ g, κ (Zeta.emb F g) = k g) (x : F) :
    invMon (Zeta.emb F ∘ σ) (fun i => (k (σ i) - 1).toNat) (fun i => (-k (Qb.conj * σ i)).toNat) x = ∏ τ : F →+* ℂ, τ x ^ (-κ) τ := by
  rw [← (h.bijective F le e).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨a, b, ha, hb⟩ := exists_nat_weights₂ h e c i
  simp only [Sum.elim_inl, Sum.elim_inr, NumberField.ComplexEmbedding.conjugate_coe_eq]
  simp only [Pi.neg_apply, Function.comp_apply, TateFactors.conj_emb, hκ, ha, hb, neg_neg, zpow_neg, zpow_natCast]
  simp [inv_mul_eq_div]

theorem per_eq (inv : ∀ a, ∀ b ∈ grp F, k (a * b) = k a) : TateFactors.per t (grp F) k = ∏ i, (k (σ i) - 1).toNat.factorial /
    t.Ω (σ i) ^ ((k (σ i) - 1).toNat + 1) * (B.ι (2 * Real.pi * Complex.I) / t.Ω (σ i)) ^ (-k (Qb.conj * σ i)).toNat := by
  choose g q using fun i => QuotientGroup.mk_out_eq_mul (grp F) (σ i)
  rw [← finprod_eq_prod_of_fintype, ← finprod_mem_univ]
  refine (finprod_mem_eq_of_bijOn (t := {c : GQ ⧸ grp F | c.out ∈ t.Φ}) (fun i => (σ i : GQ ⧸ grp F))
    ⟨fun i _ => ?_, fun i _ j _ q => Sum.inl_injective ((h.bijective_mk le e).1 q), fun c m => ?_⟩ fun i _ => ?_).symm
  · rw [Set.mem_setOf_eq, q]; exact (h.mul_mem _ _ (le (g i).2)).2 (e.mem i)
  · obtain ⟨i, q, -⟩ := e.bij _ m
    exact ⟨i, trivial, (QuotientGroup.eq.2 q).trans c.out_eq'⟩
  obtain ⟨a, b, ha, hb⟩ := exists_nat_weights₂ h e c i
  simp only [q, ← mul_assoc, inv _ _ (g i).2, h.Ω_mul _ _ (le (g i).2), ha, hb, neg_neg, zpow_neg, zpow_natCast]
  simp [div_eq_mul_inv]

end GlobalMeasure

set_option maxHeartbeats 800000 in
open Classical in
theorem exists_global (h : IsFlip t star) (hG : IsOpen (G : Set GQ)) (le : G ≤ t.k) (mu : ∀ a ∈ G, ‖cyc p a - 1‖ < 1) (g : ι → GQ)
    (mem : ∀ i, B.inducedPlace (g i) ∈ t.mixed) (bij : ∀ v ∈ t.mixed, ∃! i, v ∈ primeOf G (B.inducedPlace (g i))) (z : P.Roots p) :
    ∃ (L : ι → Leg p) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] E) (u : (GQ → ℤ) → ℂ_[p]),
      (∀ i, (L i).IsAt t star G (g i)) ∧ Mix.IsWtUnit u ∧ ∀ S, IsLev p G S →
      ∃ μ : (∀ i, Rec.Pole p (Fin (L i).m)) → (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
        (∀ a f, IsFn G S f → (∀ r : ℝ, (∀ x ∈ G, ‖f x‖ ≤ r) → ‖μ a f‖ ≤ r) ∧ ((∀ x ∈ G, f x ∈ CompletedUnramifiedIntegers p E) → μ a f ∈ CompletedUnramifiedIntegers p E)) ∧
        ∀ χ k (ψ : ∀ i, Rec.Char p (L i).𝒢) (l : ∀ i, Emb p (L i).K → ℤ) (j : ι → ℤ), Z.IsChar G S χ → IsAlg B G χ k → t.Crit k →
          (∀ i (s : (L i).K.fixingSubgroup), (ψ i).toC ((L i).A.gal s) = (if B.inducedPlace (g i) ∈ B.P star then cyc p / χ else χ) (B.loc (g i) s)) →
          (∀ i, (L i).Crit (ψ i) (l i)) →
          pair (μ · χ) (fun i => (L i).vec z (ψ i) (l i) (j i)) = u k * t.val G S (B.P star) χ := by
  obtain ⟨F, _, rfl⟩ := exists_field hG
  have good := Join.good h
  have := good.isTotallyComplex F le
  obtain ⟨n, σ, -, hσ⟩ := good.exists_enum le hG
  replace bij (v) (m : v ∈ t.mixed) : ∃! i, pl F v = pl F (B.inducedPlace (g i)) :=
    (existsUnique_congr fun i => eq_comm.trans (place_eq_iff_exists_smul F)).2 (bij v m)
  obtain ⟨L, e, E, fd, u, μ, hL, he, hu, H⟩ := exists_class F h le (GlobalMeasure.exists_root mu) hσ g mem bij z
  refine ⟨L, E, fd, u, hL, hu, fun T hT => ?_⟩
  have fP (s) : IsFinitePlaceSet (grp F) (B.P s) := Dist.conn_fin (Typ.good_katz B s) (le.trans good.le_E)
  have fC := Dist.conn_fin good le
  have fX : IsFinitePlaceSet (grp F) t.mixed := ⟨fun a m v k => ⟨fC.1 a m v k.1, (Dist.conn_fin good.bar le).1 a m v k.2⟩,
    fC.2.subset (Set.image_mono Set.inter_subset_left)⟩
  have dif {X} (f : IsFinitePlaceSet (grp F) X) (Y) : pl F '' (Y \ X) = pl F '' Y \ pl F '' X := by
    rw [← Set.image_diff_preimage]; congr 2; ext; exact (Dist.place_mem_image_iff f).symm
  obtain ⟨S, hS⟩ := (finite_place_image F hT.finite).exists_finset_coe
  obtain ⟨P, hP⟩ := (finite_place_image F (fP star).finite).exists_finset_coe
  let w : ι ↪ Pl F := ⟨fun i => pl F (B.inducedPlace (g i)), fun i j q => (bij _ (mem i)).unique rfl q⟩
  obtain ⟨X, hw⟩ : ∃ X, Finset.univ.map w = X := ⟨_, rfl⟩
  have wX (i) : w i ∈ X := by simp [← hw]
  have hX : X = pl F '' t.mixed := Set.Subset.antisymm (by rw [← hw, Finset.coe_map]; exact Set.image_subset_iff.2 fun i _ => ⟨_, mem i, rfl⟩)
    (Set.forall_mem_image.2 fun v m => (bij v m).exists.elim fun i q => q ▸ wX i)
  have pp : {v : QPlace | v.char = p} = B.P star ∪ B.P !star := Set.ext fun v => ⟨fun k => by
    obtain ⟨a, rfl⟩ := B.exists_inducedPlace k; cases star <;> simp [Join.mem_P, _root_.em, em'],
    fun k => k.elim (Dist.char_of_conn (t := .katz B _)) (Dist.char_of_conn (t := .katz B _))⟩
  have ab : ↑P ∪ pl F '' B.P (!star) ⊆ (S : Set (Pl F)) := by rw [hP, ← Set.image_union, ← pp, hS]; exact Set.image_mono hT.above
  have XP : (X : Set (Pl F)) ⊆ P ∪ pl F '' B.P !star := by
    rw [hP, ← Set.image_union, ← pp, hX]; exact Set.image_mono fun v k => Dist.char_of_conn k.1
  have mP (v) : pl F v ∈ (P : Set (Pl F)) ↔ v ∈ B.P star := by rw [hP, Dist.place_mem_image_iff (fP _)]
  have dj : ∀ v ∈ pl F '' B.P !star, v ∉ P := Set.forall_mem_image.2 fun v k => (mP v).not.2 ((Join.isMod le_rfl star).ConjugatePlaces_subset k).2
  have PS : (P : Set (Pl F)) ⊆ S := fun v m => ab (.inl m)
  have XS : X ⊆ S := fun v m => ab (XP m)
  rw [dif fX, dif fX, dif fC, ← Join.conn_eq h, pp, Set.image_union, Set.image_union, ← hP, ← hX, Set.union_diff_right] at H
  obtain ⟨R, hR⟩ := exists_classes S.finite_toSet
  replace H (a f) (hf : IsFn (grp F) T f) := H _ (TateFactors.isCts_back (S' := S \ X) a PS hT.1 hf
    (fun v => by have := @XS v; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff]; clear * - this; tauto)
    (fun v => and_congr_right fun m => (Finset.mem_sdiff.trans (and_iff_right (PS m))).symm)
    fun v m => ⟨fun k => m.2 (.inl k), Finset.mem_sdiff.2 ⟨ab m.1, fun k => m.2 (.inr k)⟩⟩)
  have bd (a α f) (hf : IsFn (grp F) T f) (r : ℝ) (k : ∀ x ∈ grp F, ‖f x‖ ≤ r) :=
    ((H a f hf).1 α).1 r (TateFactors.back_mem _ _ _ _ (s := {x | ‖x‖ ≤ r}) (by simpa using (norm_nonneg _).trans (k 1 (one_mem _))) k)
  refine ⟨fun α => ∑ a : R, μ α ∘ₗ TateFactors.back P S (S \ X) a, ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  refine ⟨fun α f hf => ⟨fun r k => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (k 1 (one_mem _)))
    fun a _ => bd a α f hf r k, fun k => sum_mem fun a _ => ((H a f hf).1 α).2 (TateFactors.back_mem (F := F) (f := f) P S (S \ X) a (s := {x | x ∈ CompletedUnramifiedIntegers p E}) (CompletedUnramifiedIntegers p E).zero_mem k)⟩,
    fun χ k ψ l j hχ alg crit hψ hl => ?_⟩
  obtain ⟨η, κ, av, al, hκ⟩ := TateFactors.exists_hecke alg
  obtain ⟨r, gen⟩ := TateFactors.exists_gen good alg crit av
  have unr : ∀ v ∉ S, η.Unr v := (place_surjective_of_field F).forall.2 fun v n =>
    have n : v ∉ T := fun m => n (hS.ge ⟨v, m, rfl⟩)
    (av.unr_iff (mt (hT.above v) n)).2 (hχ.unr v n)
  obtain ⟨γ, hγ⟩ := GlobalMeasure.exists_ord S (Function.extend w (fun i => if B.inducedPlace (g i) ∈ B.P star then j i else -j i) 0)
  have γ1 (v) (m : v ∈ S \ X) : v.valuation F γ = 1 := (HeckeSeries₂.ord_eq_zero v γ.ne_zero).1 <| by
    rw [Finset.mem_sdiff] at m
    exact (hγ v m.1).trans (Function.extend_apply' _ _ _ fun ⟨i, q⟩ => m.2 (q ▸ wX i))
  have inv (a) : ∀ b ∈ grp F, k (a * b) = k a := fun b m => by
    rw [← hκ, ← hκ, (emb_eq_iff F (g := a) (h := a * b)).2 (by rwa [inv_mul_cancel_left])]
  have mon := GlobalMeasure.invMon_eq good le hσ crit hκ
  have key (a : R) := (H a χ hχ.isFn).2 k ψ l j γ (TateFactors.testElement η P S ((HeckeSeries₂.dv γ).filter (· ∉ S) + a)) crit inv (fun i => (hl i).1)
    (fun i s => by
      have := hψ i
      split_ifs at this ⊢
      · have a := ((isAlg_cyc.res le_top hG).mul (alg.zpow (-1))).congr (ψ := cyc p / χ) (by simp [div_eq_mul_inv])
        simpa [sub_eq_add_neg] using (TateFactors.hasWts_iff (hL i).field this a).1 (hl i).1 s
      · exact (TateFactors.hasWts_iff (hL i).field this alg).1 (hl i).1 s)
    (fun v m => γ1 v (Finset.mem_sdiff.2 ⟨ab m.1, m.2⟩))
    (fun i => ((TateFactors.compl (hL i).field (he i)).norm_eq (L i).U γ.ne_zero).trans (congrArg _ ((hγ _ (XS (wX i))).trans (w.2.extend_apply _ _ i))))
    (TateFactors.isTest_heckeTestFunction η _ PS) (fun x k v m => by simpa [TateFactors.sel, dj v m] using (ite_ne_right_iff.1 k).1.2 v (ab (.inr m)))
    (fun x y hx => by
      obtain ⟨x, rfl⟩ : IsUnit x := by
        obtain ⟨_, τ, -, q⟩ := (Typ.good_katz B !star).exists_enum (le.trans good.le_E) hG
        exact ((Valuation.ne_zero_iff _).1 (ne_zero_of_eq_one (hx _ ⟨_, Join.mem_P.2 (q.mem 0), rfl⟩))).isUnit
      refine .trans (congrArg _ ?_) ((TateFactors.testFunction_product_formula a.1 av al unr ((emb_onto F).forall.2 fun a => hS.ge ⟨_, hT.above _ (B.char_inducedPlace a),
        (TateFactors.plOf_emb_eq_pl_inducedPlace a).symm⟩) XS (hR.prime a a.2) γ1 x y fun v m => ?_).trans (congrArg _ ?_))
      · rw [← hw, Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ => ?_
        have := hψ i
        rw [TateFactors.avatar_art_eq_rs_mul_algAt av al, TateFactors.place_lift, show w i = pl F (B.inducedPlace (g i)) from rfl, ← TateFactors.avatar_art_eq_rs_mul_algAt av al]
        simp only [mP]
        split_ifs at this ⊢
        · exact TateFactors.on_artin_eq (hL i).field (he i) (GlobalMeasure.dual _ this) (γ * y.1)
        · exact TateFactors.on_artin_eq (hL i).field (he i) this (γ * x)
      · unfold TateFactors.sel; split_ifs with q; exacts [y.2 v q, hx v ((XP m).resolve_left q)]
      · rw [← finprod_eq_prod_of_fintype]
        refine (finprod_eq_of_bijective _ GlobalMeasure.bij_out fun a => ?_).symm
        simp only [hκ, TateFactors.plOf_emb_eq_pl_inducedPlace, mP, show B.inducedPlace a.out ∈ B.P star ↔ a.out ∈ B.type star from Join.mem_P]
        split_ifs <;> rfl)
    fun b m => by rw [mon]; exact TateFactors.smul_pull_testFunction_eq _ al unr b m
  choose y hy val using key
  obtain ⟨C, hC⟩ := (Subgroup.isClosed_of_isOpen _ hG).isCompact.exists_bound_of_continuousOn hχ.cont
  rw [TateFactors.val_eq alg av, ← hS, ← hP, TateFactors.bracket_zero_eq_sum_hecke al unr PS gen hR (by simp +contextual) mon hy, GlobalMeasure.per_eq good le hσ crit inv,
    GlobalMeasure.pair_sum _ fun (a : R) α => bd a α χ hχ.isFn C hC, map_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (val a).trans ((mul_right_comm ..).trans (mul_assoc ..))

end ArtinSoluble.C.Zeta.Flip
