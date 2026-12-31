import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ConstituentModules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.OperatorAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.FiniteSubalgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {𝔞 : LevelAlphabet 𝔱 S} {M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L}
namespace TowerConstituents

structure Model (𝔣 : Frame W n S) {𝔫 : Sh.Num D.K} (τ : 𝔣.Tower 𝔫) where
  Y : ArtinAllFields.OperatorCalculus.Cx (OO 𝔣.Λ)
  op : 𝔣.Ops 𝔫 →+* End Y
  perf : Sh.Perf (p : OO 𝔣.Λ) Y
  bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)
  smul : ∀ a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ), op (fun i => a i • 1) = Sh.lim 𝔣.Λ a • op 1
  iso : ∀ {R : Type} [CommRing R] (g : 𝕋 (OO W) D.K n →+* R), ∃ e : (ArtinAllFields.OperatorCalculus.tens (g.comp 𝔣.ι)).cx.obj Y ≅ 𝔣.cx τ g,
    ∀ T, (ArtinAllFields.OperatorCalculus.tens (g.comp 𝔣.ι)).cx.map (op T) ≫ e.hom = e.hom ≫ 𝔣.op τ g T

theorem cones_zero {R ι G : Type} [CommRing R] [Group G] {b : ℤ} (Z : Sh.Kos ι (Rep.{0} R G)) (h : ∀ i > b, Limits.IsZero (Z.C.X i)) :
    ∀ l, ∀ i > b, Limits.IsZero (((Sh.Kos.cones l).obj Z).C.X i)
  | [] => h
  | _ :: l => fun i k => (CochainComplex.mappingCone.isZero_X_iff ..).2 ⟨cones_zero Z h l _ (by omega), cones_zero Z h l _ k⟩

section
variable {R : Type} [CommRing R] {B : ℕ → Type} [∀ j, CommRing (B j)] (𝔫 : Sh.Num D.K) (x : Sh.StageRingProduct B →+* R) (V : Sh.Tower n 𝔫.K B)

theorem above (y : Sh.Datum n (Sh.StageRingProduct B) S) (h : ∀ i, Sh.Within b (V i)) : ∀ k > (b : ℤ), Subsingleton (((𝔫.cx S x ⊥).obj ((𝔫.sharp y).obj V)).X k) :=
  have (i : StageIndex₂) : ∀ k > (b : ℤ), Limits.IsZero (((𝔫.sharp y).obj V i).X k) :=
    cones_zero ((Sh.Kos.ofNat _ (𝔫.symAt_comm y i) fun a => y.s a.1 a.2 i).obj (V i))
      (fun k l => (MonoidalCategory.tensorRight (𝔫.chartMod y i)).map_isZero (h i k (by omega))) _
  Sh.patch_above _ _ _ _ _ this

theorem op_smul (a : Sh.StageRingProduct B) : (𝔫.op x ⊥ (fun i => a i • 1 : 𝔫.Ops n S B)).app V = x a • (𝔫.op x ⊥ (1 : 𝔫.Ops n S B)).app V := by
  have : 𝔫.op x ⊥ (fun i => a i • 1 : 𝔫.Ops n S B) = x a • 𝔫.op x ⊥ (1 : 𝔫.Ops n S B) := Sh.patchOp_smul ..
  rw [this, NatTrans.app_smul]
end
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp

theorem nonempty_model (dp : S.IsDeep) {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {τ : 𝔣.Tower 𝔫} {u} (h : 𝔫.IsFin 𝔣.y.st u τ) : Nonempty (Model 𝔣 τ) := by
  have ok := 𝔣.small.ok dp fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)
  have ae : Sh.FactorsThroughGerm (Sh.lim 𝔣.Λ) := Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)) (Sh.Tot.isLim 𝔣.Λ)
  obtain ⟨f, e⟩ := InductionComplexes.opHom S 𝔫 (Sh.lim 𝔣.Λ) ((𝔫.sharp 𝔣.y.st).obj τ)
  obtain ⟨b, w⟩ := (h.isTower ok).within
  refine ⟨⟨_, f, h.perf ok ae (.inl rfl), ⟨b, above _ _ _ _ w⟩, fun a => ?_, fun g => ?_⟩⟩ <;> rw [e]
  exacts [op_smul .., InductionComplexes.point S 𝔫 _ _ (g.comp 𝔣.ι) (g.comp 𝔣.x) (RingHom.comp_assoc ..).symm]

variable (𝔱) in
theorem model (dp : S.IsDeep) (o n b) : Nonempty (Model (𝔱.fr n S) (tower 𝔱 o n b S)) := by
  have ord : Nonempty (Model (𝔱.fr n S) ((𝔱.fr n S).ord 𝔱.𝔫)) := nonempty_model dp .ord
  cases o
  · rw [tower, cond_false]
    by_cases h : b + D.N ≤ n + 1
    · exact (InductionComplexes.fin_comp 𝔱 dp h).elim fun _ => nonempty_model dp
    · rwa [ComplexChoices.comp, ComplexChoices.onBlock, dif_neg h]
  · exact ord

scoped instance (𝔣 : Frame W n S) : IsNoetherianRing (OO 𝔣.Λ) := inferInstanceAs (IsNoetherianRing (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)))

variable (𝔞 n) in
abbrev push : Pol (OO (𝔱.fr n S).Λ) (𝔞.L ⊕ HIx S) →+* Pol (𝕋 (OO W) D.K n) 𝔞.L := toPol (𝔱.fr n S).ι fun a => (uT _ _ n).rev a.1.1 a.2

namespace Model
variable {τ : (𝔱.fr n S).Tower 𝔱.𝔫} (m : Model (𝔱.fr n S) τ)

theorem sub_iff (s : M.Simple) : Sub ((𝔱.fr n S).cx τ M.g) (fun l => (𝔱.fr n S).op τ M.g (𝔞.ops n l)) (M.full S) ↔
    ∀ f, Null (p : OO (𝔱.fr n S).Λ) (ev (.id (OO (𝔱.fr n S).Λ)) (fun l => m.op (𝔞.ops n l)) f : End m.Y) → push n 𝔞 f ∈ M.ker := by
  obtain ⟨e, h⟩ := m.iso M.g
  refine (sub_congr e fun l => h (𝔞.ops n l)).trans ((Purity₃.sub_iff (M := ⟨M.k, M.V, M.g.comp (𝔱.fr n S).ι, M.full S⟩) m.perf m.bd (fun l => m.op (𝔞.ops n l))
    (top_unique (Eq.trans_le s.symm (Algebra.adjoin_mono (Set.range_subset_iff.2 fun l => ⟨.inl l, rfl⟩)))) (by rw [map_natCast]; exact NeZero.ne _)).trans
    (forall_congr' fun f => imp_congr_right fun _ => ?_))
  exact (RingHom.congr_fun (ev_toPol M.g M.ρ _ _) f).symm.congr_left

include m in
theorem exists_ann (𝔞 : LevelAlphabet 𝔱 S) {I} (l : rel₀ (OO W) n S ≤ I) : ∃ N : Ideal (Pol (𝕋 (OO W) D.K n) 𝔞.L), N.IsTwoSided ∧ Module.Finite (𝕋 (OO W) D.K n) (_ ⧸ N) ∧
    IsNoetherianRing (_ ⧸ centre N) ∧ ∀ M : GeometricPointModule _ 𝔞.L, M.Simple →
      (I ≤ RingHom.ker M.g ∧ Sub ((𝔱.fr n S).cx τ M.g) (fun l => (𝔱.fr n S).op τ M.g (𝔞.ops n l)) (M.full S) ↔ N ≤ M.ker) := by
  let Φ (N : Ideal (Pol (𝕋 (OO W) D.K n) 𝔞.L)) := N.IsTwoSided ∧ I ≤ centre N ∧
    ∀ f, Null (p : OO (𝔱.fr n S).Λ) (ev (.id (OO (𝔱.fr n S).Λ)) (fun l => m.op (𝔞.ops n l)) f : End m.Y) → push n 𝔞 f ∈ N
  obtain ⟨N, ⟨tw, c, z⟩, mi⟩ : ∃ N, Φ N ∧ ∀ N', Φ N' → N ≤ N' := ⟨⨅ N : Subtype Φ, N.1, ⟨⟨fun x h => Ideal.mem_iInf.2 fun N => N.2.1.1 x (Ideal.mem_iInf.1 h N)⟩,
    fun _ h => Ideal.mem_comap.2 (Ideal.mem_iInf.2 fun N => N.2.2.1 h), fun f h => Ideal.mem_iInf.2 fun N => N.2.2.2 f h⟩, fun N h => iInf_le_of_le ⟨N, h⟩ le_rfl⟩
  let := (𝔱.fr n S).ι.toAlgebra
  obtain ⟨fin, B, fg, hB⟩ := finite_quot m.perf _ _ N z
  obtain ⟨e, he⟩ := (𝔱.fr n S).exists_equiv
  refine ⟨N, tw, fin, ?_, fun M s => ?_⟩
  · obtain _ | _ := subsingleton_or_nontrivial (_ ⧸ centre N)
    · infer_instance
    refine noeth_of_vars _ (fun a => ⟨_, he a⟩) fg fun i => ?_
    have k {a x} (h : (𝔱.fr n S).ι a - x ∈ rel₀ (OO W) n S) : Ideal.Quotient.mk (centre N) x ∈ B := Ideal.Quotient.eq.2 (c (l h)) ▸ B.algebraMap_mem a
    by_cases q : ∀ v j, i = .a v j → v.1 ∈ S.primes
    · exact ((𝔱.fr n S).exists_var q).elim fun _ => k
    simp only [not_forall] at q
    obtain ⟨v, j, rfl, hv⟩ := q
    refine ThetaCoefficients.a_mem B.toSubring (P := (uT (OO W) D.K n).map (Ideal.Quotient.mk (centre N))) (v := v) (fun i => ?_) j
    rw [← Fr.map_rev (Ideal.Quotient.mk (centre N)) (P := uT (OO W) D.K n) fun _ => rfl]; exact hB (⟨v, hv⟩, _)
  · rw [m.sub_iff s, ← centre_ker]
    exact ⟨fun h => mi _ ⟨inferInstance, h⟩, fun h => ⟨c.trans (Ideal.comap_mono h), fun f k => h (z f k)⟩⟩

end Model
end TowerConstituents
end ArtinAllFields.EF.RankInduction₂.Purity₃
