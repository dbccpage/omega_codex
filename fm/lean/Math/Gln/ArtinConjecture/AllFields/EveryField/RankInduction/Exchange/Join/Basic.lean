import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapLemmas.CyclicResolutions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal Ex Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]

namespace Ex.OrdinaryComplexParts
variable {Ω : Type*} {X Y Y' : OrdinaryComplexParts B Ω} {e : Ω →₀ B} {𝔐 : Set Ω} {θ : Ω → B}

open ArtinAllFields.CyclicPatchedModules ArtinAllFields.CyclicPatchedModules.Compression₂ in
theorem vec_retract {P Y : CyclicPatchedModules.Cx B} {ι : P ⟶ Y} {π E j} (a : ArtinAllFields.OperatorCalculus.Htpy (ι ≫ π) (𝟙 _)) (b : ArtinAllFields.OperatorCalculus.Htpy (π ≫ ι) E) (top : ∀ {i}, j < i → ∀ x : P.X i, x = 0)
    {ε : P.X j →ₗ[B] B} (z : ∀ x ∈ boundary₂ P ⊥ j, ε x = 0) {v} (o : ε v = 1) {s} (hs : dif P (j - 1) j ∘ₗ s = LinearMap.id - ε.smulRight v) :
    ∃ c : Vec Y j, c.IsProj E ∧ ∀ F F', ArtinAllFields.OperatorCalculus.Htpy (ι ≫ F ≫ π) F' → c.val F = ε ((F'.f j).hom v) := by
  have cy : v ∈ cyc P ⊥ j := cyc_bot.2 (top (lt_add_one j) _)
  have key {F F' : P ⟶ P} (h : ArtinAllFields.OperatorCalculus.Htpy F F') : ε ((F.f j).hom v) = ε ((F'.f j).hom v) := by simpa [sub_eq_zero] using z _ (map_cyc (htpy h ⊥ j) cy)
  have out {i} (u : Y.X i ⟶ Y.X i) (h : (E.f i).hom - u.hom ∈ nulls Y Y ⊥ i i) : ∃ a b, E.f i = u + a ≫ Y.d (i - 1) i + Y.d i (i + 1) ≫ b := by
    obtain ⟨a, b, k⟩ := h
    rw [Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_sub, sub_eq_zero, ← add_assoc] at k
    exact ⟨ModuleCat.ofHom a, ModuleCat.ofHom b, ModuleCat.hom_ext k⟩
  refine ⟨⟨(ι.f j).hom v, ε ∘ₗ (π.f j).hom, cyc_bot.1 (hom_cyc ι cy), LinearMap.ext fun x => z _ (hom_apply_mem_boundaries₃ π (mem_boundaries_bot_iff₄.2 ⟨x, rfl⟩)), (key a).trans o⟩,
    ⟨fun i lt => ?_, out _ ?_⟩, fun _ _ h => key h⟩
  · have t (x) := top lt ((π.f i).hom x)
    obtain ⟨a, b, k⟩ := out (i := i) 0 (by ent neg_mem (htpy b ⊥ i) with [t, ModuleCat.hom_zero])
    exact ⟨1, by simp, a, b, 0, 0, by simp [k]⟩
  · have m : LinearMap.id - ε.smulRight v ∈ nulls P P ⊥ j j := ⟨s, 0, by simp [hs]⟩
    ent sub_mem (post ι (pre π m)) (htpy b ⊥ j) with [ModuleCat.hom_ofHom, LinearMap.smulRight_apply]

variable [IsLocalRing B]
theorem Resolves.vec {j I val} (a : X.Resolves e j I val) {f : B →+* B'} (l : I ≤ RingHom.ker f) {Y} (h : (X.bc f).Eqv Y) :
    ∃ c : Vec Y.X j, c.IsProj (Y.act (emap f e)) ∧ ∀ T, c.val (Y.op T) = f (val T) := by
  obtain ⟨m, R, hv⟩ := a
  obtain ⟨ε, v, au⟩ := GoodMapLemmas.exists_aug R
  obtain ⟨ε', k, z⟩ := exists_form f ε fun z b => l (au.co z b)
  obtain ⟨ι, π, a, b, c⟩ := h.retract (m.part_homotopic_baseChange f).1 (m.part_homotopic_baseChange f).2
  have top {i} (lt : j < i) (x : ((ArtinAllFields.OperatorCalculus.tens f).cx.obj m.P).X i) : x = 0 := up_ind ⊥ (fun x => by rw [(R.bd i lt).elim x 0, map_zero]; exact zero_mem _) x
  have o : f (ε v) = 1 := (f.map_one.symm.trans ((RingHom.sub_mem_ker_iff f).1 (l au.one))).symm
  obtain ⟨s, hs⟩ := R.lift (CyclicPatchedModules.dif m.P (j - 1) j) (LinearMap.id - ε.smulRight v) fun x => mem_boundaries_bot_iff₄.1 (au.gen x)
  obtain ⟨w, pr, hw⟩ := vec_retract a b top z ((k v).trans o) (s := CyclicPatchedModules.coefficientEntry _ s) (up_ext fun x => by
    rw [LinearMap.comp_apply, cent_tens_apply_up, dif_up, hs]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, k, map_sub, LinearMap.map_smulₛₗ])
  refine ⟨w, pr, fun T => ?_⟩
  have d := hw _ _ (c (.single T 1))
  rw [act_single, act_single] at d
  refine d.trans ((k (((m.ι ≫ X.op T ≫ m.π).f j).hom v)).trans ?_)
  simpa [o, sub_eq_zero] using l (au.co _ (hv T v (cyc_bot.2 ((R.bd _ (lt_add_one j)).elim _ _))))
end Ex.OrdinaryComplexParts

theorem Ex.cones_above {𝒞 : Type 1} [Category.{0} 𝒞] [Abelian 𝒞] {ι : Type} (Z : Sh.Kos ι 𝒞) {b : ℤ} (h : ∀ i > b, Limits.IsZero (Z.C.X i)) :
    ∀ l : List ι, ∀ i > b, Limits.IsZero (((Sh.Kos.cones l).obj Z).C.X i)
  | [] => h
  | _ :: l => fun i lt => (CochainComplex.mappingCone.isZero_X_iff _ i).2 ⟨cones_above Z h l _ (by omega), cones_above Z h l _ lt⟩

section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] (𝔫 : Sh.Num D.K) (x : Sh.StageRingProduct R →+* B)
theorem Ex.sharp_above (y : Sh.Datum n (Sh.StageRingProduct R) S) {V : Sh.Tower n 𝔫.K R} (h : ∃ b, ∀ i, Sh.Within b (V i)) :
    ∃ b, ∀ i > b, Subsingleton (((𝔫.cx S x ⊥).obj ((𝔫.sharp y).obj V)).X i) := by
  obtain ⟨b, h⟩ := h
  refine ⟨b, Sh.patch_above _ _ _ _ _ fun i => cones_above _ (fun k l => ?_) _⟩
  exact (MonoidalCategory.tensorRight (𝔫.chartMod y i)).map_isZero (h i k (by omega))

theorem Ex.op_smul (V) (a : Sh.StageRingProduct R) (T : 𝔫.Ops n S R) : (𝔫.op x ⊥ (fun i => a i • T i)).app V = x a • (𝔫.op x ⊥ T).app V := by
  have h : 𝔫.op x ⊥ (fun i => a i • T i) = x a • 𝔫.op x ⊥ T := Sh.patchOp_smul ..
  generalize 𝔫.op (N := n) (S := S) x ⊥ = f at *
  generalize 𝔫.cx (N := n) S x ⊥ = Φ at *
  exact NatTrans.congr_app h V
end

theorem Frame.cxR_eq (𝔣 : Frame W n S) {𝔫} (τ : 𝔣.Tower 𝔫) (g : _ →+* B) : 𝔣.cxR τ (g.comp 𝔣.ι) = ⟨𝔣.cx τ g, 𝔣.op τ g⟩ :=
  congrArg (fun x => (⟨(𝔫.cx S x ⊥).obj ((𝔫.sharp 𝔣.y.st).obj τ), fun T => (𝔫.op x ⊥ T).app _⟩ : OrdinaryComplexParts B (𝔣.Ops 𝔫))) (RingHom.comp_assoc .. : _ = g.comp 𝔣.x)

theorem Frame.exists_over (𝔣 : Frame W n S) (ρ : OO 𝔣.Λ →+* B) : ∃ g : _ →+* B, g.comp 𝔣.ι = ρ :=
  let ⟨κ, a, _⟩ := 𝔣.exists_retr
  ⟨ρ.comp κ, by rw [RingHom.comp_assoc, a, RingHom.comp_id]⟩

theorem Frame.cxR_baseChange (𝔣 : Frame W n S) {𝔫} (τ : 𝔣.Tower 𝔫) (ρ : OO 𝔣.Λ →+* B) (f : B →+* B') : ((𝔣.cxR τ ρ).bc f).Eqv (𝔣.cxR τ (f.comp ρ)) := by
  obtain ⟨g, rfl⟩ := 𝔣.exists_over ρ
  obtain ⟨e, k⟩ := 𝔣.exists_iso τ g f
  rw [← RingHom.comp_assoc, cxR_eq, cxR_eq]; exact InductionComplexes.Eqv.iso e k
theorem Frame.exists_ringHom_cxR_op (𝔣 : Frame W n S) {𝔫} (τ : 𝔣.Tower 𝔫) (ρ : OO 𝔣.Λ →+* B) : ∃ f : 𝔣.Ops 𝔫 →+* CategoryTheory.End (𝔣.cxR τ ρ).X, ⇑f = (𝔣.cxR τ ρ).op := by
  obtain ⟨g, rfl⟩ := 𝔣.exists_over ρ
  rw [cxR_eq]; exact 𝔣.exists_opHom τ g
theorem Frame.isFin_cxR (𝔣 : Frame W n S) (dp : S.IsDeep) {𝔫 u} {τ : 𝔣.Tower 𝔫} (h : 𝔫.IsFin 𝔣.y.st u τ) (ρ : OO 𝔣.Λ →+* B) (up : IsUnit (p : B)) : (𝔣.cxR τ ρ).IsFin := 
  ⟨⟨_, up, h.perf (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) ((Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)) (Sh.isLim_lim 𝔣.Λ)).comp ρ) (.inl rfl)⟩,
    Ex.sharp_above 𝔫 _ _ (h.isTower (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp)).within, (𝔣.exists_ringHom_cxR_op τ ρ).elim fun f e => ⟨f.toMonoidHom, e⟩⟩

theorem Frame.cxR_op_smul (𝔣 : Frame W n S) {𝔫} (τ : 𝔣.Tower 𝔫) (ρ : OO 𝔣.Λ →+* B) (a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) (T : 𝔣.Ops 𝔫) :
    (𝔣.cxR τ ρ).op (fun i => a i • T i) = ρ (Sh.lim _ a) • (𝔣.cxR τ ρ).op T := Ex.op_smul 𝔫 (ρ.comp (Sh.lim _)) _ a T

theorem ComplexChoices.cxR_triangle (𝔱 : ComplexChoices W D) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) {ρ : _ →+* B} (up : IsUnit (p : B)) (wt : (𝔱.fr n S).weightIdeal₂ (blk D b) ≤ RingHom.ker ρ)
    (w : ρ (𝔱.fr n S).wInLimitRing = 0) : InductionComplexes.Tri ((𝔱.fr n S).cxR ((𝔱.fr n S).ord 𝔱.𝔫) ρ).op ((𝔱.fr n S).cxR (𝔱.crit n b S) ρ).op ((𝔱.fr n S).cxR (𝔱.comp n b S) ρ).op := by
  obtain ⟨κ, a, z, k⟩ := (𝔱.fr n S).exists_retr
  have e : (ρ.comp κ).comp (𝔱.fr n S).ι = ρ := by rw [RingHom.comp_assoc, a, RingHom.comp_id]
  rw [← e, Frame.cxR_eq, Frame.cxR_eq, Frame.cxR_eq]
  exact 𝔱.triangle dp hb (ρ.comp κ) up (sup_le (fun r m => (congrArg ρ (z m)).trans ρ.map_zero) fun r m => wt (k _ ▸ Ideal.mem_map_of_mem κ m))
    (by rwa [← (𝔱.fr n S).iota_wR, ← RingHom.comp_apply, e])

end ArtinAllFields.EF.RankInduction₂
