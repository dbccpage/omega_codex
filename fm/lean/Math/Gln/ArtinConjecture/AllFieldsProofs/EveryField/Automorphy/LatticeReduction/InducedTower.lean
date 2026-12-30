import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.LocalModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.PrincipalSeriesTriangle
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
open Filter Topology

namespace ArtinAllFieldsProofs.EfAuto.fa
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble.L ArtinSoluble.L.Loc

namespace S1TowerP2

section rows'
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {L : PField p} [FiniteDimensional ℚ_[p] L] {R : Type} [CommRing R]
  (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R)

def rho' (x : GL (Fin N) L) : Matrix (∀ σ, (𝒲 σ).d) (∀ σ, (𝒲 σ).d) (NormalClosureIntegers L) :=
  .of fun u v => ∏ σ, (𝒲 σ).ρ (x.val.map (integralEmbedding σ)) (u σ) (v σ)

omit [NeZero N] in
theorem rows'_A (x : GL (Fin N) L) :
    (LocalMonoidModule.rows' 𝒲 k j).A x = j (normUnitPart (x.val.det ^ k)) • ((rho' 𝒲 x).map j).vecMulLinear := rfl

omit [NeZero N] in
theorem one_map_integralEmbedding (σ : Emb p L) : (1 : GL (Fin N) L).val.map (integralEmbedding σ) = 1 := by
  refine Matrix.map_injective Subtype.val_injective (Matrix.ext fun a b => ?_)
  simp only [Matrix.map_apply]
  rw [coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 (one_mem _) a b), Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [NeZero N] in
theorem mul_map_integralEmbedding (σ : Emb p L) {x y : GL (Fin N) L} (hx : x ∈ intg L N) (hy : y ∈ intg L N) :
    (x * y).val.map (integralEmbedding σ) = x.val.map (integralEmbedding σ) * y.val.map (integralEmbedding σ) := by
  have key {z} (h : z ∈ intg L N) : (NormalClosureIntegers L).subtype.mapMatrix (z.val.map (integralEmbedding σ)) = σ.toRingHom.mapMatrix z.val :=
    Matrix.ext fun a b => coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 h a b)
  refine Matrix.map_injective (f := (NormalClosureIntegers L).subtype) Subtype.val_injective ?_
  change (NormalClosureIntegers L).subtype.mapMatrix _ = (NormalClosureIntegers L).subtype.mapMatrix _
  rw [key (mul_mem hx hy), Units.val_mul, map_mul, map_mul, key hx, key hy]

omit [NeZero N] in
theorem rho'_one : rho' 𝒲 (1 : GL (Fin N) L) = 1 := by
  unfold rho'; ext u v
  simp only [one_map_integralEmbedding, map_one, Matrix.of_apply, Matrix.one_apply, Finset.prod_boole, funext_iff, Finset.mem_univ, true_implies]

omit [NeZero N] in
theorem rho'_mul {x y : GL (Fin N) L} (hx : x ∈ intg L N) (hy : y ∈ intg L N) :
    rho' 𝒲 (x * y) = rho' 𝒲 x * rho' 𝒲 y := by
  unfold rho'; ext u v
  simp only [mul_map_integralEmbedding _ hx hy, map_mul, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem isAct_rows' : IsAct (intg L N) fun g => (LocalMonoidModule.rows' 𝒲 k j).A g := by
  refine IsAct.eps k j (A := fun g => ((rho' 𝒲 g).map j).vecMulLinear) ?_
  refine ⟨iwahori_le_monoid.trans mon_le, fun _ => map_add _, fun v => ?_, fun x a y b v => ?_⟩
  · simp [rho'_one]
  · simp [rho'_mul 𝒲 a b]

theorem smooth_rows' (nil : IsNilpotent (p : R)) : ∀ᶠ g in 𝓝 1, (LocalMonoidModule.rows' 𝒲 k j).A g = 1 := by
  have := fun (σ : Emb p L) a b => LocalMonoidModule.near_eq j nil (f := fun g : GL (Fin N) L => integralEmbedding σ (g a b))
    (σ.toLinearMap.continuous_of_finiteDimensional.comp (Units.continuous_val.matrix_elem a b))
    fun g m => coe_integralEmbedding σ ((mem_iwahori_iff₆.1 m).1.1 a b)
  simp only [← eventually_all] at this
  filter_upwards [LocalMonoidModule.near_eps (N := N) k j nil, this] with g a b
  have e (σ) : ((𝒲 σ).ρ (g.val.map (integralEmbedding σ))).map j = ((𝒲 σ).ρ ((1 : GL (Fin N) L).val.map (integralEmbedding σ))).map j := by
    rw [Weight.map_ρ, Weight.map_ρ]; exact congrArg _ (Matrix.ext (b σ))
  have : (rho' 𝒲 g).map j = (rho' 𝒲 1).map j := Matrix.ext fun u v =>
    (map_prod j ..).trans (.trans (Finset.prod_congr rfl fun σ _ => congrFun₂ (e σ) (u σ) (v σ)) (map_prod j ..).symm)
  rw [rows'_A, a, this, rho'_one, one_smul, Matrix.map_one _ (map_zero j) (map_one j)]; exact LinearMap.ext fun x => Matrix.vecMul_one x

omit [NeZero N] in
theorem free_rows' : Module.Free R (LocalMonoidModule.rows' 𝒲 k j).M :=
  inferInstanceAs (Module.Free R ((∀ σ, (𝒲 σ).d) → R))

end rows'

section ind
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R : Type} [Field K] [NumberField K] [CommRing R] (V : Places p K)
  {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)}

theorem isMod_ind (h : V.Good M) (free : ∀ u, Module.Free R (M u).M) : Sh.IsMod V.set (V.ind M) :=
  have : Module.Free R (V.rep M) := Module.Free.of_basis (Basis.piTensorProduct fun u => Module.Free.chooseBasis R (M u).M)
  V.isCompactOpenSubgroupAt_J.isMod h.isSm_rep

end ind


theorem isSt_quot {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (m : ¬ IsUnit (p : A)) (j : ℕ) :
    Sh.IsSt p (A ⧸ IsLocalRing.maximalIdeal A ^ (j + 1)) := by
  have nil {a : A} (h : ¬ IsUnit a) : IsNilpotent (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ (j + 1)) a) :=
    ⟨j + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow h _⟩
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.pow_le_self (Nat.add_one_ne_zero j)))
  have k : ∀ x : A ⧸ IsLocalRing.maximalIdeal A ^ (j + 1), IsNilpotent x ↔ ¬ IsUnit x :=
    Ideal.Quotient.mk_surjective.forall.2 fun a => ⟨IsNilpotent.not_isUnit, fun n => nil fun u => n (u.map _)⟩
  obtain ⟨_, l⟩ := ((Ring.krullDimLE_zero_and_isLocalRing_tfae (A ⧸ IsLocalRing.maximalIdeal A ^ (j + 1))).out 1 3).2 k
  exact ⟨l, IsNoetherianRing.isArtinianRing_of_krullDimLE_zero, nil m⟩

open Sh in
theorem isLocallyConstant_adelicCharacters_part {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (𝔫 : Num F) {S : F.Lev} {N : ℕ} {A : Type} [CommRing A] [IsLocalRing A]
    (y : Datum N A S) (st : ∀ j, IsSt p (TruncatedStageRing A j)) (small : y.Small) (i : StageIndex₂) (n : Fin N) :
    IsLocallyConstant (𝔫.stageCharacter₂ y.st i n ∘ ArtinAllFields.Cx.part (𝔫.lev S i.2)) := by
  obtain ⟨e, he⟩ := FixedFieldPlaces.exists_exponent (st i.1)
  have nil {a : A} (h : ¬ IsUnit a) : IsNilpotent (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ (i.1 + 1)) a) :=
    ⟨i.1 + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow h _⟩
  have he' (a) : (y.st.at_ i).δ n a ^ p ^ e = 1 := Units.ext (he _ (nil (small.δ n a)))
  have ord : ∃ e : ℕ, ∀ a, 𝔫.stageCharacter₂ y.st i n a ^ p ^ e = 1 := by
    unfold Num.stageCharacter₂ Num.chr
    split_ifs with h
    · exact h.choose_spec.order.imp fun _ o a => DFunLike.congr_fun o a
    · exact ⟨e, fun a => he' _⟩
  obtain ⟨e, he⟩ := ord
  exact FixedFieldPlaces.smooth_part (𝔫.isLev S i.2).finite he

set_option maxHeartbeats 800000 in
theorem isTower_psi {p : ℕ} [Fact p.Prime] {D : ArtinAllFields.EF.Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) {S : D.K.Lev}
    {δ : ArtinAllFields.EF.EveryFieldAutomorphy.Chars D (PadicAlgCl p)} {ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)}
    {η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p} (L : V.Lift S δ ρ η) (𝒱' : Weight D.N) :
    Sh.IsTower (ArtinAllFields.Cx.wild p 𝔫.K)
      ((𝔫.blkWild L.y.st V.blk).obj fun i => ArtinAllFieldsProofs.EfAuto.πΨ V 𝒱' L (Sh.TruncatedStageRing L.B i.1) (algebraMap _ _)) := by
  have unit : ¬ IsUnit (p : L.B) := fun h => by
    obtain ⟨c, hc⟩ := h.exists_left_inv
    have e := congrArg L.b.f hc
    rw [map_mul, map_natCast, map_one] at e
    have n := congrArg norm e
    rw [norm_mul, norm_one] at n
    exact (mul_lt_one_of_nonneg_of_lt_one_right (L.b.le c) (norm_nonneg _)
      ((Pow.norm_p p (PadicAlgCl p)).trans_lt (Pow.inv_p_lt p))).ne n
  have st (j : ℕ) : Sh.IsSt p (Sh.TruncatedStageRing L.B j) := isSt_quot unit j
  refine ⟨⟨0, fun i k l => ?_⟩, fun i k => ?_⟩
  · exact (Sh.par 𝔫.X _ _ _).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))
  have fin := (𝔫.isLev S 0).finite.subset (𝔫.isLev S 0).wild
  have nil := (st i.1).nil
  have sm (n) : IsLocallyConstant (𝔫.stageCharacter₂ L.y.st i n ∘ ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K)) := by
    simpa only [Function.comp_def, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (𝔫.isLev S i.2).wild] using
      (isLocallyConstant_adelicCharacters_part 𝔫 L.y st L.small i n).comp_continuous (ArtinAllFields.Cx.Lc.continuous_part (T := ArtinAllFields.Cx.wild p 𝔫.K))
  refine Sh.isMod_par 𝔫.X fin nil sm V.set_le ?_
  have mods (i' : Sh.StageIndex₂) : Sh.IsMod V.set (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i'.1)).comp (L.j u))) := by
    let j := fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i'.1)).comp (L.j u)
    have good : V.Good (V.alg' 𝒱' j) :=
      ⟨fun u => have h := isAct_rows' (fun σ => if side σ = V.s u then V.𝒱 else 𝒱') (V.k u) (j u)
        ⟨iwahori_le_monoid, h.add, h.one, fun x a y b => h.mul x (mon_le a) y (mon_le b)⟩,
       fun u => basis_lev.mem_iff.1 (smooth_rows' _ _ _ (st i'.1).nil)⟩
    exact isMod_ind V.toPlaces good fun u => free_rows' (fun σ => if side σ = V.s u then V.𝒱 else 𝒱') (V.k u) (j u)
  exact (RankInduction₂.InductionComplexes.isTower_one mods).mod i k

end S1TowerP2

theorem S1Tower_holds : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.S1Tower :=
  fun _ _ _ _ V _ _ _ L _ _ _ 𝒱' => S1TowerP2.isTower_psi V L 𝒱'

end ArtinAllFieldsProofs.EfAuto.fa
