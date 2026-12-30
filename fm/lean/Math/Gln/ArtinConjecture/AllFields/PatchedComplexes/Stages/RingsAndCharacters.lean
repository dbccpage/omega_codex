import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Units
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.HigmanCriterion
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

theorem IsSt.U_le {r : ℕ} {b : Fin (r + 1) → S.H} (h : S.IsUBasis b) (V : Subgroup S.H) (c : IsClosed (V : Set S.H)) (m : ∀ a, b a ∈ V) : S.U ≤ V := by
  obtain ⟨e, e0, e1⟩ := h
  suffices ∀ x y, (e (.ofAdd (x, y))).1 ∈ V from fun a i => by simpa using this (e.symm ⟨a, i⟩).toAdd.1 (e.symm ⟨a, i⟩).toAdd.2
  refine ZMod.intCast_surjective.forall.2 fun x y => ?_
  refine (DenseRange.piMap fun _ : Fin r => PadicInt.denseRange_intCast (p := p)).induction_on y
    (c.preimage (continuous_subtype_val.comp (e.continuous.comp (continuous_ofAdd.comp (.prodMk_right _))))) fun y => ?_
  rw [show ((x : ZMod F.q), Pi.map (fun _ => (Int.cast : ℤ → ℤ_[p])) y) = x • (1, 0) + ∑ a, y a • (0, Pi.single a 1) by
    refine Prod.ext ?_ (funext fun a => ?_) <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  let V' := (V.comap (S.U.subtype.comp e.toMonoidHom)).toAddSubgroup'
  exact V'.add_mem (V'.zsmul_mem ((congrArg (· ∈ V) e0).mp (m 0)) _) (V'.sum_mem fun a _ => V'.zsmul_mem ((congrArg (· ∈ V) (e1 a)).mp (m _)) _)

theorem UBasis.isStage (B : UBasis S) (h : S.Ample) {δ : S.Tor (n + 1) →ₜ* Γ} (par : IsPar δ) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
    Zeta.IsStage (F.side i.2) (S.st i.2) (chr W δ i) (chrCl W (δ.comp (S.glob (Fin.last n))) i) (B.u i.2) fun a => S.stageCharacter (B.τ a) i.2 := by
  obtain ⟨ρ, ret⟩ := par
  have emb_apply (i j : Fin (n + 1)) (a : S.H) : S.emb i a j = if j = i then a else 1 := Pi.mulSingle_apply i a j
  let σ (a : Fin (B.r + 1)) := (B.τ a).comp ((Pi.evalMonoidHom _ (Fin.last n)).comp ρ.toMonoidHom)
  have ker (a : Fin (B.r + 1)) := eventually_powerSubgroup_le ⟨(σ a).ker, ((B.τ_smooth a).comp_continuous ((continuous_apply (Fin.last n)).comp ρ.continuous)).isOpen_fiber 1⟩
  have lift : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ x : StageIdeles F i, ∃ g : S.H, toH S i (ArtinAllFields.Cx.part (S.st i.2) x) = g ∧ Pat.toCl S i (ArtinAllFields.Cx.part (S.st i.2) x) = S.art g ∧
      ∀ a, S.stageCharacter (B.τ a) i.2 (ArtinAllFields.Cx.part (S.st i.2) x) = B.τ a g := StageUltrafilter₃.of_forall fun j => los fun x => by
    let y : F.IdeleSequence := fun m => ArtinAllFields.Cx.part (S.st m) (x m)
    filter_upwards [(isCharacter_toFiniteTorus S j).lim y, (isChr_toCl S j).lim y, eventually_all.2 fun a => (S.isChrH (B.τ_smooth a)).lim y] with m a b c
    rw [S.isRecCl.unram y (.of_forall fun m v n => by simp only [y, ArtinSoluble.Z.K.Ad.val, Valuation.comap_apply, ArtinAllFields.Cx.Lc.ev_part, if_neg n, map_one])] at b
    exact ⟨_, a, b, c⟩
  have bas : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ a, toH S i (princ (B.u i.2 a)) = (S.localArtinSymbol fun m => princ (B.u m a)) :=
    StageUltrafilter₃.of_forall fun j => eventually_all.2 fun a => (isCharacter_toFiniteTorus S j).lim fun m => princ (B.u m a)
  have root : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ x : StageIdeles F i, toH S i x = 1 → ∃ y, y ^ p ^ (i.1 + 1) = ArtinAllFields.Cx.part (S.st i.2) x := StageUltrafilter₃.of_forall fun j => los fun x => by
    filter_upwards [(isCharacter_toFiniteTorus S j).lim x, eventually_imp_distrib_left.2 (S.exists_pow_eq_localArtinSymbol_iff (j + 1) x).1] with m a b e
    exact b ((QuotientGroup.eq_one_iff (N := (pw S.H j).toSubgroup) _).1 (a.symm.trans e))
  filter_upwards [eventually_all.2 ker, lift, bas, root, eventually_le F.d, StageUltrafilter₃.of_forall (P := fun i => ArtinAllFields.Cx.deg (F.StageField i.2) = F.d) fun _ => F.deg_st]
    with i ker lift bas root le deg
  let c (k : Fin (n + 1)) := (Qt.map i.1 (δ.comp (S.emb k))).comp (toH S i)
  refine ⟨isChar W δ i, isClassFn_chrCl W _ i, fun x => ?_, fun a => ?_, fun D _ pg inj ϱ e => ?_⟩
  · obtain ⟨g, a, b, -⟩ := lift x
    let I := ParameterIdeal (Zeta.params (S.st i.2) (chr W δ i (.last n)) (B.u i.2))
    let f : Qt S.H i.1 →* StageRing W Γ i.1 ⧸ I := (Ideal.Quotient.mk I).toMonoidHom.comp ((Units.coeHom _).comp ((StageRing.of W).comp (Qt.map i.1 (δ.comp (S.emb (.last n))))))
    have U := IsSt.U_le B.basis (f.ker.comap (QuotientGroup.mk' _))
      (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (QuotientGroup.le_comap_mk' _ _) (pw S.H i.1).isOpen)) fun a =>
      (congrArg f (bas a)).symm.trans ((Ideal.Quotient.mk_eq_one_iff_sub_mem (I := I) _).2 (Ideal.subset_span ⟨a, by rw [Zeta.params, chr_part]; rfl⟩))
    have : f g = f (S.sec (S.art g)) := (f.comp (QuotientGroup.mk' _)).eq_iff.2 (U (S.art.toMonoidHom.eq_iff.1 ((Fld.Lev.Ample.hypU h).artin_section _).symm))
    refine (Ideal.Quotient.eq (I := I)).1 (((congrArg f a).trans this).trans ?_)
    simp only [Pat.chrCl, MonoidHom.comp_apply, b]; rfl
  · obtain ⟨D, aug, e⟩ := IsSt.exists_coact (k := W ⧸ Ideal.span {(p : W) ^ (i.1 + 1)}) (QuotientGroup.lift (pw Γ i.1).toSubgroup (σ a) (ker a))
    refine ⟨D, aug, fun k x => (e (c k _)).trans (congrArg (MonoidAlgebra.single · _) ?_)⟩
    obtain ⟨g, u, -, v⟩ := lift x
    rw [MonoidHom.comp_apply, u, v]
    change B.τ a (ρ (δ (S.emb k g)) (.last n)) = _
    simp only [ret, emb_apply, apply_ite (B.τ a), map_one, eq_comm (a := k)]
  let ψ : Qt Γ i.1 →* Fin n → Qt S.H i.1 := Pi.monoidHom fun k => Qt.map i.1 (.comp ⟨Pi.evalMonoidHom _ k.castSucc, continuous_apply _⟩ ρ)
  have co (k : Fin (n + 1)) (x : StageIdeles F i) (l : Fin n) : ψ (c k x) l = if l.castSucc = k then toH S i x else 1 := by
    obtain ⟨g, e⟩ := QuotientGroup.mk_surjective (toH S i x)
    rw [MonoidHom.comp_apply, ← e]
    change ((ρ (δ (S.emb k g)) l.castSucc : S.H) : Qt S.H i.1) = _
    rw [ret, emb_apply]; split_ifs <;> rfl
  let c' (k : Fin n) : StageIdeles F i →* Qt Γ i.1 := (c k.castSucc / (Qt.map i.1 (δ.comp (S.glob (.last n)))).comp (Pat.toCl S i)).comp (ArtinAllFields.Cx.part (S.st i.2))
  have co' (k l : Fin n) (x : StageIdeles F i) : ψ (c' k x) l = if l = k then toH S i x else 1 := by
    have : ∀ g, ψ (Qt.map i.1 (δ.comp (S.glob (.last n))) g) l = 1 := QuotientGroup.forall_mk.2 fun g => by
      change ((ρ (δ (S.emb (.last n) (S.sec g))) l.castSucc : S.H) : Qt S.H i.1) = _
      rw [ret, emb_apply, if_neg (by simp)]; rfl
    simp only [c', MonoidHom.comp_apply, MonoidHom.div_apply, map_div, Pi.div_apply, this, co, div_one, Fin.castSucc_inj]
    exact if_congr .rfl ((isCharacter_toFiniteTorus S i.1).part i.2 x) rfl
  let θ : D →* Qt Γ i.1 := .mk' (fun t => ∏ k, c' k (t.1 k)) (by simp [Finset.prod_mul_distrib])
  refine IsSt.vanishes_quot (k := W ⧸ Ideal.span {(p : W) ^ (i.1 + 1)}) θ ψ
    ((injective_iff_map_eq_one _).2 fun t z => Subtype.ext (inj t t.2 fun k => ?_)) p (fun a => c (.last n) (ArtinAllFields.Cx.part (S.st i.2) (princ (B.u i.2 a))))
    (fun a => funext (by simp [co])) _ rfl ϱ fun t x => (e t _).trans (congrArg (fun a : StageRing W Γ i.1 => Ideal.Quotient.mk _ (a * show StageRing W Γ i.1 from x))
      (show _ = (StageRing.of W (θ t)).val by rw [show θ t = ∏ k, c' k (t.1 k) from rfl, map_prod, Units.coe_prod]; exact Finset.prod_congr rfl fun k _ => congrArg Units.val (map_div (StageRing.of W) _ _).symm))
  obtain ⟨y, a⟩ := root (t.1 k) (by simpa [θ, co'] using congrFun z k)
  obtain ⟨s, b⟩ := pg t
  replace b : t.1 k ^ p ^ s = 1 := congrArg (·.1 k) b
  refine ArtinAllFields.Cx.Lc.idele_ext fun v => ?_
  rw [ArtinAllFields.Cx.Lc.evalUnits_part, map_one, ite_eq_right_iff]
  intro m
  replace a := congrArg (ArtinAllFields.Cx.Lc.evU v) a
  rw [ArtinAllFields.Cx.Lc.evalUnits_part, if_pos ((S.isLev_st _).wild ((F.side i.2).nonempty.2.1 m)), map_pow] at a
  exact a.symm.trans (IsSt.root_bound (c := i.1 + 1 + s) _ m (by rw [pow_add, pow_mul, a, ← map_pow, b, map_one]) (by omega))

end ArtinAllFields.Pat
