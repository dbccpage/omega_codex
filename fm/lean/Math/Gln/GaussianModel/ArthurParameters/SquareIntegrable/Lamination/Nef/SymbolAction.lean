import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.Operators
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Action

noncomputable section

namespace RamanujanBound.Variety.Covering

open CategoryTheory GrMod Theta Filter Topology LeafTransversalData TensorProduct

variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K] {X Y : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {Ω : Type}
  [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {f : Map Y X} {D : LenCat K} {p : ℕ} [Fact p.Prime] [CharP k p] {𝔽 : Fld p}

namespace Laminates

variable (L : C.Laminates 𝒞 𝔽) (hD : D.Over 𝔽) (n : ℕ)

variable (D) in
structure Scaled where
  sym : L.Symbols L.c ((algebraMap k K).comp (iterateFrobeniusEquiv k p n).symm.toRingHom) D 𝔽
  cats : LenCat K
  scale : LenFunctor K D cats (((p : ℝ) ^ n) ^ X.dim)⁻¹
  op (W : Coloured 𝒞 D) : sym.R →+ (scale.obj W.obj ⟶ scale.obj W.obj)
  op_smul (W r) (c : k) : op W (c ^ p ^ n • r) = algebraMap k K c • op W r
  op_col (W B) : op W (sym.col B) = scale.map (W.e B)
  op_map {γ : Γ} {W W' : Coloured 𝒞 D} {u} (h : W.IsMap γ W' u) (r) : op W r ≫ scale.map u = scale.map u ≫ op W' (sym.move γ r)

include hD in
theorem nonempty_scaled : Nonempty (L.Scaled D n) := by
  obtain ⟨S⟩ := L.symbols ((algebraMap k K).comp (iterateFrobeniusEquiv k p n).symm.toRingHom) D hD
  obtain ⟨D', ⟨T⟩⟩ : ∃ D' : LenCat K, Nonempty (LenFunctor K S.D' D' (((p : ℝ) ^ n) ^ X.dim)⁻¹) :=
    ⟨S.D'.rescale _ (inv_pos.2 (Frames.card_pos (p := p) n X.dim)), ⟨LenCat.toRescale ..⟩⟩
  exact ⟨S, D', S.T.comp T (one_mul _), fun W => (T.toFunctor.mapAddHom.comp (S.ρ W).toAddMonoidHom :),
    fun W r c => .trans (T.toFunctor.congr_map ((map_smulₛₗ (S.ρ W) ..).trans
      (congrArg (algebraMap k K · • _) ((iterateFrobeniusEquiv k p n).symm_apply_apply c)))) (T.toFunctor.map_smul ..),
    fun W B => T.toFunctor.congr_map (S.ρ_col W B), fun h r => (T.map_comp ..).symm.trans ((T.toFunctor.congr_map (S.natural r h)).trans (T.map_comp ..))⟩

def sym := (L.nonempty_scaled hD n).some.sym

def cats : LenCat K := (L.nonempty_scaled hD n).some.cats

def scale : LenFunctor K D (L.cats hD n) (((p : ℝ) ^ n) ^ X.dim)⁻¹ := (L.nonempty_scaled hD n).some.scale

def op (W : Coloured 𝒞 D) : (L.sym hD n).R →+ ((L.scale hD n).obj W.obj ⟶ (L.scale hD n).obj W.obj) := (L.nonempty_scaled hD n).some.op W

theorem op_smul (W r) (c : k) : L.op hD n W (c ^ p ^ n • r) = algebraMap k K c • L.op hD n W r := Scaled.op_smul ..

theorem op_col (W B) : L.op hD n W ((L.sym hD n).col B) = (L.scale hD n).map (W.e B) := Scaled.op_col ..

theorem op_map {γ : Γ} {W W' : Coloured 𝒞 D} {u} (h : W.IsMap γ W' u) (r) :
    L.op hD n W r ≫ (L.scale hD n).map u = (L.scale hD n).map u ≫ L.op hD n W' ((L.sym hD n).move γ r) := Scaled.op_map _ h r

attribute [irreducible] sym cats scale op

variable (c : C.ColChart 𝒞 f D) {c' : C.ColChart 𝒞 f D}

def endo (r : (L.sym hD n).R) : c.M.map (L.scale hD n).toFunctor ⟶ c.M.map (L.scale hD n).toFunctor where
  app b := L.op hD n (c.S.obj b) r
  comm a b x := .trans (congrArg _ (by simpa using L.op_map hD n (Coloured.Hom.isMap (𝟙 (c.S.obj b))) r))
    (L.op_map hD n (Coloured.Hom.isMap (c.S.act a b x)) r).symm

variable [IsNoetherianRing Y.A]

abbrev chart : RootChart (L.cats hD n) f (L.sym hD n).R C p n where
  P := c.P
  M := c.M.map (L.scale hD n).toFunctor
  carries := ⟨saturated_mod c.saturated _ _, fun m h =>
    smul_element_eq_zero (fun a b => ((L.scale hD n).toFunctor.congr_map (c.kills a b _ h)).trans (Functor.map_zero ..)) m⟩
  α.ρ := .mk' (fun r => (L.endo hD n c r).el.hom) fun r s => by rw [← modMap_add]; congr 2; exact hom_ext fun _ => map_add ..
  α.ρ_mem r := (L.endo hD n c r).el.map_mem
  α.ρ_smul a r m := by
    induction m using mod_induction with
    | add _ _ a b => simp only [map_add, smul_add, a, b]
    | of b w =>
      simp only [AddMonoidHom.mk'_apply, modMap_of]
      rw [← of_act _ _ (a := b) (b := b) (by simpa using f.map_mem (SetLike.algebraMap_mem_graded X.deg a)), ← ModuleCat.comp_apply, ← Functor.map_comp]
      congr 4
      change L.op hD n _ _ = L.op hD n _ r ≫ (L.scale hD n).map (c.S.act b b _).f
      simp [op_smul, c.scalar, -algebraMap_smul]
  comm _ r m := (modMap_op _ _ (L.endo hD n c r) m).symm

variable {c} in
theorem isMap {u} (h : c.IsMap c' u) : (L.chart hD n c).IsMap (L.sym hD n).τ (L.chart hD n c') ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map u) := by
  obtain ⟨γ, t, j, h⟩ := h
  refine ⟨γ, _, t, j, fun r m => ?_, (L.sym hD n).τ_shift γ⟩
  have : L.endo hD n c r ≫ (mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map u = (mapCoefficientsFunctor _ _).map u ≫ L.endo hD n c' _ := hom_ext fun b => L.op_map hD n (h b) r
  have := congr(modMap (FreydMitchellEmbedding _) $this)
  rw [modMap_comp, modMap_comp] at this
  exact congr($this m)

variable [X.Projective] {M N : Y.Sheaf D} (𝔄 : C.Atlas 𝒞 f M) {𝔅 : C.Atlas 𝒞 f N}

theorem exists_ops : ∃ O : RootOps f (p ^ n) (M.map (L.scale hD n).toFunctor) L.letters.U (L.c.deg - L.letters.deg),
    ∀ c j, 𝔄.Knows c j → O.Obeys (L.sym hD n).τ (L.chart hD n c) ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map j) := by
  refine (exists_rootOps (L.sym hD n).τ_mem (fun i => L.chart hD n (𝔄.chart i)) (fun i => (mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map (𝔄.j i)) (𝔄.inj _)
    fun b m d h => 𝔄.lift _ b m d fun i i' u a e => h i i' _ (L.isMap hD n a) (by rw [← Functor.map_comp, e])).imp fun O o c j h => ?_
  have add (c : C.ColChart 𝒞 f D) (j j' : M ⟶ c.M) (u) (φ : roots f (p ^ n) (M.map (L.scale hD n).toFunctor)) (z : X.A) :
      letI v (j : M ⟶ c.M) := (L.chart hD n c).α.value c.P (push ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map j) φ).1 (z • (L.sym hD n).τ u)
      v (j + j') = v j + v j' := by
    refine .trans ?_ ((L.chart hD n c).α.add_value (IsSum.linear (Subtype.prop _)) (L.chart hD n c).carries (IsSum.linear (Subtype.prop _))
      ((Patch.has_of_mem ((L.sym hD n).τ_mem u)).smul z))
    beta_reduce; rw [Functor.map_add]; congr 1; ext x; exact congr($(modMap_add ..) _)
  induction h with
  | chart i => exact o i
  | comp _ h o => rw [Functor.map_comp]; exact o.comp (L.sym hD n).τ_mem (L.isMap hD n h)
  | @zero c =>
    refine fun u φ z => .trans ?_ (left_eq_add.1 (add_zero (0 : M ⟶ c.M) ▸ add c 0 0 u φ z :)).symm
    rw [Functor.map_zero]; exact congr($(modMap_zero ..) _)
  | add _ _ a b => exact fun u φ z => .trans (by rw [Functor.map_add]; exact congr($(modMap_add ..) _)) (congr($(a u φ z) + $(b u φ z)).trans (add ..).symm)

theorem value_colour {B : 𝒞} {t : X.A} {v} (h : t • L.e B - C.toGerms (L.letters.q v) ∈ C.vanish _ c.P.T (c.P.J.map (X.frobenius p n).ring)) {φ}
    (r : f.RootLinear (p ^ n) φ) (x : X.A) : (L.chart hD n c).α.value c.P φ (x • (L.sym hD n).τ.liftBaseChange X.A v) =
      ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map (c.e B)).el (φ (L.c.val * t * x)) := by
  have fr : c.P.Frac p n ((L.sym hD n).τ.liftBaseChange X.A v) 1 (t • L.c.val ⊗ₜ (L.sym hD n).col B) := by
    have := neg_mem (bind_mem_vanish (L.sym hD n).σ h)
    rw [map_sub, map_smul, bind_toGerms, (L.sym hD n).σ_e, ← (L.sym hD n).lift_τ, neg_sub, ← map_smul] at this
    rwa [Patch.Frac, one_pow, one_smul]
  have := (L.chart hD n c).α.smul_value r (L.chart hD n c).carries (fun y => ⟨1, y.ideal.one_notMem, _, fr.smul x⟩) (fr.smul x)
  rw [map_one, one_smul, smul_tmul', smul_tmul', RootAction.word_tmul _ r] at this
  have e : L.endo hD n c ((L.sym hD n).col B) = (mapCoefficientsFunctor _ _).map (c.e B) := hom_ext fun _ => L.op_col ..
  rw [this, ← e, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm t]; rfl

end Laminates

end RamanujanBound.Variety.Covering
