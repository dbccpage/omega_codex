import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.HidaEigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.WeightEigenvalues
open CategoryTheory MonoidalCategory Filter Topology _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {L : Type} [Field L]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

theorem lim_wild (a : ℕ → (Af D.K)ˣ) : D.lim S (fun m => part (wild p D.K) (a m)) = S.part {v | Gal.Wild v.1} (D.lim S a) := by
  rw [D.lim_part S fun _ => wild p D.K]; simp only [(D.stagePlace_wild _ _).1, eventually_const]

theorem wildPartLimit_mem_of_isSUnit (P : Submonoid S.H) (h : ∀ w ∈ ArtinSoluble.pPlaces p, ∀ g ∈ w.I ⊓ F.G, S.loc w g ∈ P) {x} (u : IsSUnit ∅ x) : D.toH S x ∈ P := by
  obtain ⟨y, hy, e⟩ : ∃ y : F.IdeleSequence, (∀ m, IsSUnit ∅ (y m)) ∧ D.lim S (fun _ => x) = S.localArtinSymbol y :=
    ⟨fun m => if IsSUnit ∅ (FixedFieldPlaces.up F D.fld m x) then FixedFieldPlaces.up F D.fld m x else 1, fun m => by dsimp only; split_ifs with h; exacts [h, by simp [IsSUnit]],
      FixedFieldPlaces.lim_eq_of D S ((FixedFieldPlaces.ae_same D).mono fun m s => (if_pos (by simpa only [Set.image_empty] using (s.isSUnit_image_iff ∅ x).2 u)).symm)⟩
  rw [FixedFieldPlaces.wildPartLimit_apply, lim_wild D fun _ => x, e, StageFunctoriality.localArtinSymbol_eq_prod, map_prod]
  refine prod_mem fun v hv => ?_
  obtain ⟨g, hg, q⟩ := (S.image_inertia v.place).ge ⟨y, hy, rfl⟩
  rw [← q.trans (StageFunctoriality.localArtinSymbol_part_singleton S (v := v) (by simp) y)]
  have k := StageFunctoriality.localArtinSymbol_part_singleton S (v := v) (w := v.st) (.of_forall fun _ => rfl) y
  have r := q.trans (StageFunctoriality.localArtinSymbol_part_singleton S (v := v) (by simp) y)
  rw [← r, S.localArtinSymbol_part] at k
  have one (w : S.primes) (ne : w.1 ≠ v) : S.proj w (S.loc v.place g) = 1 := by
    rw [← k, S.proj_part, if_neg]; exact fun m => ne ((F.existsUnique_prime v.st).unique m (.of_forall fun _ => rfl))
  rw [show S.part {v | Gal.Wild v.1} (S.loc v.place g) = if Gal.Wild v then S.loc v.place g else 1 from S.ext_proj fun w => by
    rw [S.proj_part, apply_ite (S.proj w)]
    by_cases e : w.1 = v
    · simp [e]
    · simp [one w e]]
  split_ifs with c
  exacts [h _ c g hg, one_mem _]

theorem units_mem_nhds {K : Type} [Field K] [NumberField K] : {x : (Af K)ˣ | IsSUnit ∅ x} ∈ 𝓝 1 :=
  mem_of_superset ((Submonoid.isOpen_units (U := (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).toSubmonoid) ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂).mem_nhds (one_mem _)) fun _ h => by
    apply Lc.isSUnit_of_mem; exacts [h.1, h.2]

variable {y : Datum N (StageRingProduct R) S} (ok : y.Ok) (η : y.η = 0)
include ok η

theorem stage_iso {A} (hA : A = ∅ ∨ A = .univ) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Nonempty ((tot (chains D.X (D.lev S i.2) (idRel N _ (D.lev S i.2)) A)).obj ((D.charted y).obj (D.ordWild y) i) ≅
    functionChainComplex D.X (wild p D.K) (D.X.principalSeriesAt (R i.1) (wild p D.K) (D.stageCharacter₂ y i)) A) := (D.isChart ok).mono fun i c => by
  have st := ok.ring i.1
  have lev := D.isLev S i.2
  obtain ⟨e₁⟩ : Nonempty (D.chartMod y i ≅ lat N (R i.1) (D.lev S i.2 \ wild p D.K)) := by
    rw [D.lev_diff]; exact (c.zero (N := N) D.X.odd (funext fun v => by simp [Datum.poly, Datum.map, η])).nonempty
  have m := isMod_ps D.X (δ := D.stageCharacter₂ y i) (isLev_wild (p := p)).finite st.nil fun k => by
    simpa only [Function.comp_def, part_part, Set.inter_eq_right.2 lev.wild] using ((D.isChar ok i).smooth k).comp_continuous (Lc.continuous_part (wild p D.K))
  exact ⟨(tot _).mapIso ((HomologicalComplex.singleMapHomologicalComplex (tensorRight (D.chartMod y i)) (.up ℤ) 0).app _) ≪≫ ((totOne _).app _).symm ≪≫
    (chains D.X (D.lev S i.2) (idRel N _ (D.lev S i.2)) A).mapIso (whiskerLeftIso (ps D.X (wild p D.K) (D.stageCharacter₂ y i)) e₁) ≪≫
    (ExactFreeChains.same_lat D.X _ isLev_wild lev.wild hA ⟨m.1, m.3⟩).iso ≪≫ (ExactFreeChains.same_ind D.X (ExactFreeChains.off_ps D.X _) hA _).iso ≪≫ (ExactFreeChains.same_ps _ D.X _ A _).iso⟩

theorem finite_order [∀ j, CharP (R j) p] (triv : ∀ k a, IsSUnit ∅ a → y.δ k (D.toH S a) = 1) {x : StageRingProduct R →+* L} (ae : FactorsThroughGerm x) {𝒜} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {n}
    (occ : ¬ ((D.cx S x 𝒜).obj ((D.charted y).obj (D.ordWild y))).ExactAt n) (k a) : IsOfFinOrder (x (y.δ k (S.part {v | Gal.Wild v.1} a))) := by
  obtain ⟨A, hA, rfl⟩ : ∃ A : Set (Pos D.K), (A = ∅ ∨ A = .univ) ∧ 𝒜 = fun _ => A := h𝒜.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  obtain ⟨l, z⟩ := hida N D.X hA units_mem_nhds n
  obtain ⟨a, rfl⟩ := D.lim_surjective S a
  rw [← lim_wild]
  obtain ⟨c, hc⟩ : ∃ c : StageRingProduct R, c = (l.map fun b => (y.δ k (D.lim S fun m => part (wild p D.K) (a m)) : StageRingProduct R) ^ b.factorial - 1).prod := ⟨_, rfl⟩
  suffices x c = 0 by
    rw [hc, map_list_prod, List.prod_eq_zero_iff, List.map_map, List.mem_map] at this
    obtain ⟨b, -, e⟩ := this
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, b.factorial_pos, by simpa [sub_eq_zero] using e⟩
  have key {Y : ArtinAllFields.OperatorCalculus.Cx L} {c : L} (h : ArtinAllFields.OperatorCalculus.RankAt (.id L) (c • 𝟙 Y) n 0) (ne : c ≠ 0) : Y.ExactAt n := by
    obtain ⟨u, hu, a, b, s, t, e⟩ := h.of_smul (.mk0 c ne)
    rw [show RingHom.ker (RingHom.id L) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, show s = 0 by ext _ i; exact i.elim0] at e
    rw [Y.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro (v : Y.X n) (z : (Y.d n (n + 1)).hom v = 0)
    have : u • v = (Y.d (n - 1) n).hom (a.hom v) := by simpa [z, sub_eq_zero] using congr($(e).hom v)
    exact ⟨u⁻¹ • a.hom v, show (Y.d (n - 1) n).hom (u⁻¹ • a.hom v) = v by rw [map_smul, ← this, inv_smul_smul₀ (show u ≠ 0 from hu.ne_zero)]⟩
  have pat {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Nonempty (Y i ≅ functionChainComplex D.X (wild p D.K) (D.X.principalSeriesAt (R i.1) (wild p D.K) (D.stageCharacter₂ y i)) A)) :
      ArtinAllFields.OperatorCalculus.RankAt (.id L) (x c • 𝟙 ((patchingFunctor x).obj Y)) n 0 := by
    rw [← patF_map_scalar]
    apply ae.map_rankAt
    filter_upwards [h, D.chrs_eq_delta_lim ok fun i => part (wild p D.K) (a i.2)] with i ⟨e⟩ q
    have := ((z (R i.1) (D.stageCharacter₂ y i) (fun k a u => by simp [D.stageCharacter_part_wild ok, Datum.map, triv k a u]) k (a i.2)).precomp e.hom).postcomp e.inv
    rw [q, Linear.comp_smul, Linear.smul_comp, Category.comp_id, e.hom_inv_id] at this
    rw [hc, Pi.list_prod_apply, List.map_map]
    exact this
  exact not_not.1 fun ne => occ (key (pat (stage_iso D ok η hA)) ne)
end ArtinAllFields.EF.Sh.WeightEigenvalues
