import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.CyclicBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.CyclicBaseChange
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.EF.MC.TupleDescent.GlobalBaseChange
open NumberField Filter
open CharactersWithLocalConditions (Fld Gal)
open ArtinSoluble.X.CyclicBaseChange₂.Tower (exists_exact)
variable {K L : Fld}

theorem solStep {e} (h : ArtinGalois.Data.CycExt e K L) : CharactersWithLocalConditions.SolStep K L := by
  obtain ⟨le, fd, -, st, σ, m, gen⟩ := h
  have N : ((Gal L).subgroupOf (Gal K)).Normal := ⟨fun a h g x =>
    (congrArg g.1 (h ⟨_, st _ g⁻¹.2 _ x.2⟩)).trans (g.1.apply_symm_apply x)⟩
  have pow (a : Gal K ⧸ (Gal L).subgroupOf (Gal K)) : ∃ k : ℕ, a = (QuotientGroup.mk ⟨σ, m⟩) ^ k := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    refine (gen g g.2).imp fun k h => ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq]
    exact fun x => g.1.symm_apply_eq.2 (h x x.2).symm
  refine ⟨le, fd, N, isSolvable_of_comm fun a b => ?_⟩
  obtain ⟨i, rfl⟩ := pow a
  obtain ⟨j, rfl⟩ := pow b
  exact pow_mul_comm ..

variable [NumberField K]

theorem twN {m t} (h : ThetaMeasures.Desc.Cyc K m t) : ∃ k, SolubleTowers.PrimeCyclicTowerLe k K (t m) := by
  induction m with
  | zero => exact ⟨0, h.1.symm ▸ .refl 0 K⟩
  | succ m ih =>
    obtain ⟨k, a⟩ := ih ⟨h.1, fun i lt => h.2 i (by omega)⟩
    obtain ⟨e, -, c⟩ := h.2 m m.lt_succ_self
    have F := SolubleTowers.twF.1 _ _ _ a
    obtain ⟨l, b⟩ := SolubleTowers.twF.2.1 _ _ (F.2.1 inferInstance) (solStep c)
    exact ⟨_, F.2.2.2.1 _ _ b⟩

variable [NumberField L] {n : ℕ} (le : K ≤ L)

theorem flat_down {A : AutomorphicTensorProduct.Isob K} {B : AutomorphicTensorProduct.Isob L} (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit B) (e : TotallyRealFunctoriality.IsWeilRestriction A B) {v w} (o : AutomorphicTensorProduct.und le w = v)
    (h : ∀ a ∈ LocalLanglandsCorrespondence.isobaricParamAtPlace B w, a.1.2 = 0) : ∀ a ∈ LocalLanglandsCorrespondence.isobaricParamAtPlace A v, a.1.2 = 0 := fun a m => by
  rw [ArtinSoluble.X.CyclicBaseChange₂.Tower.par_fin u u' e o] at h
  obtain ⟨c, k⟩ := Multiset.exists_mem_of_ne_zero (CyclicBaseChange.ExponentsOverExtension.restriction_irreducible_ne_zero (LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator (BaseChangeAndInduction.mem_placesOver₆.2 o)) a.1)
  have := h (c, a.2) (Multiset.mem_bind.2 ⟨a, m, Multiset.mem_map.2 ⟨c, k, rfl⟩⟩)
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 k
  exact this

variable [IsTotallyComplex K]

theorem auxComplex : CyclicBaseChange.C.TCx K := (CyclicBaseChange.C.SolubleTransferFields.totallyComplex_iff_isTotallyComplex K).2 ‹_›

theorem totCx : ArtinGalois.Data.IsTotallyComplexField K := fun c ⟨φ, h⟩ => by
  by_contra! k
  exact IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap K _)) (RingHom.ext fun x => (h x).symm.trans (congrArg φ (k x x.2)))

theorem single {k} (t : SolubleTowers.PrimeCyclicTowerLe k K L) {A : AutomorphicTensorProduct.Isob K} (u : AutomorphicTensorProduct.Unit A) {τ : AutomorphicRepresentationsGL.Cusp L (Fin (n + 1))} (h : ∀ B, AutomorphicTensorProduct.WBC le A B → B = {AutomorphicTensorProduct.cf τ n.succ_pos}) :
    ∃ σ, A = {AutomorphicTensorProduct.cf σ n.succ_pos} := by
  obtain ⟨B, w, c⟩ : ∃ B, AutomorphicTensorProduct.WBC le A B ∧ A.card ≤ B.card := by
    clear h
    induction A using Multiset.induction with
    | empty => exact ⟨0, .of_forall fun _ => rfl, le_rfl⟩
    | cons σ A ih =>
      obtain ⟨a, u⟩ := Multiset.forall_mem_cons.1 u
      obtain ⟨B, w, c⟩ := ih u
      obtain ⟨C, -, z, -⟩ := exists_exact t le {σ} auxComplex fun _ m => Multiset.mem_singleton.1 m ▸ a
      have : 0 < C.card := Multiset.card_pos.2 fun e => σ.2.ne (by simpa [e, AutomorphicTensorProduct.rank] using BaseChangeAndInduction.rank_eq_of_weakBaseChange BaseChangeAndInduction.Main.glob z)
      refine ⟨C + B, ?_, by simp; omega⟩
      filter_upwards [w, z] with v w z
      simpa [AutomorphicTensorProduct.satI] using congrArg₂ (· + ·) z w
  obtain rfl := h B w
  have rk := BaseChangeAndInduction.rank_eq_of_weakBaseChange BaseChangeAndInduction.Main.glob w
  obtain ⟨⟨⟨m, σ⟩, pos⟩, rfl⟩ := Multiset.card_eq_one.1 (c.antisymm (Multiset.card_pos.2 fun e => by simp [e, AutomorphicTensorProduct.rank] at rk))
  obtain rfl : n + 1 = m := rk
  exact ⟨σ, rfl⟩

end ArtinAllFields.EF.MC.TupleDescent.GlobalBaseChange
