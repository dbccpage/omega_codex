import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FlagsOfPairs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical
open Matrix Module
namespace ArtinAllFields.Cx.Side
open Ch Lc
variable {p N₁ N₂ g : ℕ} {K R W J Γ B M : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [Group Γ] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M] {X : Side p K} {σ : Shape N₁ N₂ K R} {c c' : Ker N₁ N₂ K R} {A A₀ : Set (Pos K)} {𝒮 : Submodule R (GA K N₁ → W)} {Ψ : Sys R Γ J B}
  {q : Γ →* GeneralLinearOver K N₂} {π : J → SubspaceFlagVertex K N₂} {k : B → Pt N₁ N₂ K → W} {ℓ : J → Pt N₁ N₂ K → Set (GA K N₁)} {Ψ₁ : OrdinaryCoefficientSystem N₁ K R W}

namespace IsOver
variable (h : X.IsOver σ 𝒮 Ψ q π Ψ₁)
include h

theorem pairUp_act (γ) (r : List (FibreVertex₂ K N₁ × J)) : ((r.map ((X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).act γ)).map (Prod.map id π)).map pairUp =
    ((r.map (Prod.map id π)).map pairUp).map (Tr.movePairVertex (γ.1, q γ.2)) := by
  simp only [List.map_map]
  exact List.map_congr_left fun v _ => (congrArg (fun b => pairUp (γ.1 • v.1, b)) (h.act γ.2 v.2)).trans (Tr.pairUp_act (γ.1, q γ.2) _ _)

theorem forget_act (γ v) : forget ((X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).act γ v) = Ψ₁.act γ.1 (forget v) := by
  rw [h.act₁]; exact Tr.forget_act γ.1 v.1 v.2 (Ψ.act γ.2 v.2)

theorem slices_act {V : List (SubspaceFlagVertex K N₁) → Submodule R (GA K N₁ → W)} (hV : ∀ γ s, ∀ a ∈ V s, Ψ₁.ρ γ a ∈ V (s.map (Ψ₁.act γ))) (γ r x)
    (m : x ∈ slices (Tr.supp X σ π r) (V (r.map forget))) : (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).ρ γ x ∈
      slices (Tr.supp X σ π (r.map ((X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).act γ))) (V ((r.map ((X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).act γ)).map forget)) := by
  intro y hy
  rw [Tr.supp, h.pairUp_act] at hy
  have := hV γ.1 _ _ (m (X.mvMat (γ.1, q γ.2)⁻¹ y) fun F sh => by
    simpa only [Prod.fst_inv, Prod.snd_inv, Tr.move_inv] using h.shape.st (γ.1, q γ.2)⁻¹ _ _
      (hy (CoordSubspace.move γ.1 F.1, CoordSubspace.move (q γ.2) F.2) (List.forall_mem_map.2 fun v m => ⟨F, sh v m, rfl⟩)))
  simp only [List.map_map, Function.comp_def, h.forget_act, h.ρ₁, ← map_inv] at this ⊢
  exact Submodule.smul_mem _ (σ.fac _) this

theorem valid : (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).Valid where
  act_one v := Prod.ext (one_smul _ v.1) (h.base.act_one v.2)
  act_mul _ _ v := Prod.ext (mul_smul _ _ v.1) (h.base.act_mul _ _ v.2)
  free γ v e := Prod.ext (mul_eq_right.1 congr($(e).1.g)) (h.base.free _ v.2 congr($(e).2))
  lin γ := ⟨fun _ _ => funext fun _ => smul_add _ _ _, fun r x => funext fun _ => smul_comm _ r (x _)⟩
  ρ_one x := by simp [correspondenceSystemOf, -Prod.inv_mk, Prod.mk_one_one, h.shape.one, Tr.mv_one]
  ρ_mul γ γ' x := by simp only [correspondenceSystemOf, Prod.fst_mul, Prod.snd_mul, map_mul, ← Prod.mk_mul_mk, h.shape.mul, _root_.mul_inv_rev, Tr.mv_mul, mul_smul]
  sub_anti t s ne le x m := ⟨m.1, fun y hy => h.target.sub_anti (by simpa) (List.map_subset _ le) (m.2 y (Tr.supp_mono le hy))⟩
  null_anti t s ne le x m y hy := h.target.null_anti (by simpa) (List.map_subset _ le) (m y (Tr.supp_mono le hy))
  null_act := h.slices_act h.target.null_act
  sub_act γ r x m := by
    obtain ⟨s, mem⟩ := Tr.mem_testsOn_iff_isSch.1 m.1
    let e := Tr.mvHomeo X (γ.1, q γ.2)
    refine ⟨Tr.mem_testsOn_iff_isSch.2 ⟨?_, fun y => ?_⟩, h.slices_act h.target.sub_act γ r x m.2⟩
    · exact ((s.precomp e.symm.isClosedEmbedding).comp (fun f a => σ.fac (γ.1, q γ.2) • f (X.emb γ.1⁻¹ * a)) (by ext; simp)).mono
        fun y hy => e.apply_symm_apply y ▸ h.shape.dom (γ.1, q γ.2) _ hy
    · have := 𝒮.smul_mem (σ.fac (γ.1, q γ.2)) (h.stable γ.1 _ (mem (e.symm y)))
      rwa [← map_inv] at this

theorem isCap (hc : (X.site' σ).IsCochain c) : (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).IsCap Ψ₁ Prod.fst forget g fun r => push c (r.map (Prod.map id π)) := by
  have sch {r x} (m : x ∈ (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).sub r) := (Tr.mem_testsOn_iff_isSch.1 m.1).1
  have pt {r x} (m : x ∈ (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).sub r) (a) : IsSch σ.dom fun y => x (a, y) := (sch m).comp (· a) rfl
  refine ⟨h.forget_act, fun t _ => ⟨fun x m x' m' => funext fun a => integ_add (hc.dist _ trivial) (pt m a) (pt m' a),
    fun r x m => funext fun a => integ_smul (hc.dist _ trivial) (pt m a) r⟩, fun γ t _ x m => funext fun a => ?_,
    fun s t le _ x m => Tr.push_mem hc (sch m) le m.2, fun s t le _ x m => Tr.push_mem hc (sch m) le⟩
  let e := Tr.mvHomeo X (γ.1, q γ.2)
  simp only [push, h.pairUp_act, h.ρ₁, ← map_inv]
  generalize (t.map (Prod.map id π)).map pairUp = u
  change (integ _ fun y => σ.fac (γ.1, q γ.2) • x (X.emb γ.1⁻¹ * a, e.symm y)) = _
  have d := (hc.dist (u.map (Tr.movePairVertex (γ.1, q γ.2))) trivial).image (O := σ.dom) e (h.shape.dom _)
  rw [← integ_image e.surjective]
  simp only [e.symm_apply_apply]
  rw [integ_smul d (pt m _), ← integ_mul_left (μ := fun U => c _ (e '' U)) d.empty (pt m _)]
  exact integ_congr (pt m _) fun U hU _ => hc.sym _ ⟨(γ.1, q γ.2), rfl⟩ u U trivial hU

theorem isCocycle (hc : (X.site' σ).IsCocycle g c) : (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).IsCocycle Ψ₁ Prod.fst forget g fun r => push c (r.map (Prod.map id π)) :=
  ⟨h.isCap hc.1, fun s t _ _ x m => by
    have s := (Tr.mem_testsOn_iff_isSch.1 m.1).1
    rw [Tr.cob_push hc.1 s, integ_eq_zero s fun U hU _ => hc.closed _ U trivial hU]
    exact Submodule.zero_mem _⟩
end IsOver

theorem correspondenceSystemOf_sys : X.correspondenceSystemOf σ 𝒮 Ψ q π (X.sys 𝒮 A) = X.shapeCorrespondenceOver σ A 𝒮 Ψ q π := by
  refine congrArg₂ (Sys.mk _ _) (funext fun r => inf_eq_left.2 fun x m y _ => (Tr.mem_testsOn_iff_isSch.1 m).2 y) (funext fun r => Submodule.ext fun x => ?_)
  rw [shapeCorrespondence_null, show (r.map (Prod.map id π)).map forget = r.map forget from List.map_map]
  exact ⟨fun m z hz => m z.2 hz.2 z.1 hz.1, fun m y hy a ha => m (a, y) ⟨ha, hy⟩⟩

variable (X σ 𝒮 Ψ q π k ℓ Ψ₁) in
structure IsTr : Prop extends X.IsOver σ 𝒮 Ψ q π Ψ₁ where
  pull : (fib K N₁ N₂).IsPull X.latAct X.good Ψ (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁) (fun γ => X.mv (γ.1, q γ.2)) k ℓ

theorem IsTransfer'.isOver (h : X.IsTransfer' σ A 𝒮 Ψ q π k ℓ) : X.IsOver σ 𝒮 Ψ q π (X.sys 𝒮 A) :=
  ⟨h.shape, h.base, h.valid, h.act, rfl, rfl, fun γ => h.valid.sub_act γ []⟩

theorem IsTransfer'.isTr (h : X.IsTransfer' σ A 𝒮 Ψ q π k ℓ) : X.IsTr σ 𝒮 Ψ q π k ℓ (X.sys 𝒮 A) := by
  have ne {s} {r : List (FibreVertex₂ K N₁ × J)} (n : r ≠ []) (le : r.map Prod.snd ⊆ s) : s ≠ [] := by rintro rfl; simp [n] at le
  refine ⟨h.isOver, h.base, h.isOver.valid, fun _ => rfl, by simp [Prod.mk_one_one, Tr.mv_one], by simp [← Tr.mv_mul], fun γ z => ?_, h.lin, fun γ => h.eqv γ.1 γ.2,
    fun j b m z n => (h.lat j b m z n).imp_right fun e γ => e γ.1 γ.2, h.fin, fun s b m a r n _ le => ?_, fun s b m l r n ok le o y hy a ha => ?_⟩
  · exact ⟨.smulOfUnit (MonoidHom.toHomUnits ⟨⟨σ.fac, h.shape.one⟩, h.shape.mul⟩ (γ.1, q γ.2)), fun x => by
      simp only [correspondenceSystemOf, ← Tr.mv_mul, inv_mul_cancel, Tr.mv_one]; rfl⟩
  · rw [correspondenceSystemOf_sys]; exact h.sub s (ne n le) b m a
  refine Set.indicator_apply_eq_zero.2 fun _ => ?_
  obtain ⟨F, o⟩ | o := o
  · by_contra nz
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil s (ne n le)
    have := h.bd j b (h.base.sub_anti (by simp) (by simpa) m) _ nz F
    obtain ⟨n, sh⟩ | ⟨n, sh⟩ := o
    · obtain ⟨al, st⟩ := Tr.of_shares ha hy (F := F) (G := ⊥) (by simpa) (by simp)
      exact n ((this al).1 st)
    · obtain ⟨al, st⟩ := Tr.of_shares ha hy (F := F) (G := ⊤) (by simpa) (by simp)
      exact n ((this al).2 st)
  · exact h.null s (ne n le) b m o _ fun G sh => Tr.partner ha hy ok le G sh h.shape

theorem IsTransfer'.isPull (h : X.IsTransfer' σ A 𝒮 Ψ q π k ℓ) :
    (fib K N₁ N₂).IsPull X.latAct X.good Ψ (X.shapeCorrespondenceOver σ A 𝒮 Ψ q π) (fun γ => X.mv (γ.1, q γ.2)) k ℓ := by
  rw [← correspondenceSystemOf_sys]; exact h.isTr.pull

theorem transfer_eq_pull (η : _ → (GA K N₁ → W) → M) : X.transfer g c π ℓ η = (fib K N₁ N₂).pull (dimX K N₁) (X.fund N₁ N₂) ℓ
    (cup g (fun r => η (r.map forget)) fun r => push c (r.map (Prod.map id π))) := by
  unfold transfer cup
  simp only [List.length_map, List.map_take, List.map_drop, List.map_map]; rfl

namespace IsTr
variable (h : X.IsTr σ 𝒮 Ψ q π k ℓ Ψ₁)
include h

theorem top : X.IsTr σ ⊤ Ψ q π k ℓ Ψ₁ :=
  have o : X.IsOver σ ⊤ Ψ q π Ψ₁ := { h.toIsOver with stable := fun _ _ _ => trivial }
  ⟨o, { h.pull with
    valid := o.valid
    sub := fun s b m a r n ok le => And.imp_left (fun m => Tr.mem_testsOn_iff_isSch.2 ⟨(Tr.mem_testsOn_iff_isSch.1 m).1, fun _ => trivial⟩) (h.pull.sub s b m a r n ok le) }⟩

theorem diff {Z Z₁} (h₀ : X.IsTr σ 𝒮 { Ψ with null := Z } q π k ℓ { Ψ₁ with null := Z₁ }) :
    X.IsTr σ 𝒮 { Ψ with sub := fun s => Ψ.sub s ⊓ Z s } q π k ℓ { Ψ₁ with sub := fun s => Ψ₁.sub s ⊓ Z₁ s } := by
  have v {Γ J B : Type} [Group Γ] [AddCommGroup B] [Module R B] {Ψ : Sys R Γ J B} {Z} (v : Ψ.Valid) (w : Sys.Valid { Ψ with null := Z }) :
      Sys.Valid { Ψ with sub := fun s => Ψ.sub s ⊓ Z s } := { v with
    sub_anti := fun _ _ n le => inf_le_inf (v.sub_anti n le) (w.null_anti n le)
    sub_act := fun γ s a m => ⟨v.sub_act γ s a m.1, w.null_act γ s a m.2⟩ }
  have o : X.IsOver σ 𝒮 _ q π _ := ⟨h.shape, v h.base h₀.base, v h.target h₀.target, h.act, h.act₁, h.ρ₁, h.stable⟩
  have P := h.pull
  exact ⟨o, o.base, o.valid, P.act, P.mv_one, P.mv_mul, P.ρ, fun s n => ⟨fun a m b m' => (P.lin s n).add a m.1 b m'.1, fun r a m => (P.lin s n).smul r a m.1⟩,
    fun γ j b m => P.eqv γ j b m.1, fun j b m => P.lat j b m.1, fun s n b m => P.fin s n b m.1,
    fun s b m a r n ok le => And.imp_right (fun e y hy => ⟨e y hy, h₀.pull.null s b m.1 a r n ok le (.inr m.2) y hy⟩) (P.sub s b m.1 a r n ok le),
    fun s b m => P.null s b m.1⟩

variable [Fact p.Prime] [NeZero N₁] [NeZero N₂]

theorem isCo (hc : (X.site' σ).IsCochain c) {η : _ → _ → M} (hη : Ψ₁.IsCo η) : Ψ.IsCo fun s b => X.transfer g c π ℓ η s (k b) := by
  rw [transfer_eq_pull]
  exact h.pull.isCo_pull (X.isFund N₁ N₂).1 ((h.isCap hc).isCo h.valid h.target hη)

theorem eq_comp (hc : (X.site' σ).IsCochain c) : (Ψ.desc fun s b => X.transfer g c π ℓ Ψ₁.of s (k b)) =
    ((X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).cap Ψ₁ forget g fun r => push c (r.map (Prod.map id π))) ∘ₗ
      Ψ.desc fun s b => (fib K N₁ N₂).pull (dimX K N₁) (X.fund N₁ N₂) ℓ (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).of s (k b) := by
  rw [transfer_eq_pull]
  exact (h.pull.isCo (X.isFund N₁ N₂).1 ((h.isCap hc).isCo h.valid h.target Ψ₁.isCo_of)).2

theorem desc_eq (hc : (X.site' σ).IsCochain c) {η : _ → _ → M} (hη : Ψ₁.IsCo η) :
    (Ψ.desc fun s b => X.transfer g c π ℓ η s (k b)) = Ψ₁.desc η ∘ₗ Ψ.desc fun s b => X.transfer g c π ℓ Ψ₁.of s (k b) := by
  have co := (h.isCap (g := g) hc).isCo h.valid h.target hη
  rw [h.eq_comp hc, transfer_eq_pull, (h.pull.isCo (X.isFund N₁ N₂).1 co).2, ← LinearMap.comp_assoc]
  congr 1
  exact Sys.hom_ext fun s _ a m => (co.desc_of m).trans ((h.isCap hc).desc_cap h.valid h.target hη m).symm

theorem isHom (hc : (X.site' σ).IsCocycle g c) : IsHom (dimX K N₁ - g : ℤ) (Ψ.desc fun s b => X.transfer g c π ℓ Ψ₁.of s (k b)) := by
  rw [h.eq_comp hc.1, LinearMap.coe_comp]
  exact ((h.isCocycle hc).isHom h.valid h.target).comp (h.pull.isHom (X.isFund N₁ N₂).1)

theorem linear (hc : (X.site' σ).IsCochain c) (hc' : (X.site' σ).IsCochain c') (r : R) : (Ψ.desc fun s b => X.transfer g (r • c + c') π ℓ Ψ₁.of s (k b)) =
    r • (Ψ.desc fun s b => X.transfer g c π ℓ Ψ₁.of s (k b)) + Ψ.desc fun s b => X.transfer g c' π ℓ Ψ₁.of s (k b) := by
  have hs : (X.site' σ).IsCochain (r • c + c') := ⟨by simp [hc.nil, hc'.nil], fun s a => ((hc.dist s a).smul r).add (hc'.dist s a),
    fun s U a t d => by simp [hc.supp s U a t d, hc'.supp s U a t d], fun g m s U a t => by simp [← hc.sym g m s U a t, ← hc'.sym g m s U a t]; ring⟩
  rw [h.eq_comp hc, h.eq_comp hc', h.eq_comp hs, ← LinearMap.smul_comp, ← LinearMap.add_comp]
  congr 1
  refine Sys.hom_ext fun s _ x m => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, (h.isCap hc).cap_of h.valid h.target m, (h.isCap hc').cap_of h.valid h.target m, (h.isCap hs).cap_of h.valid h.target m]
  obtain e | ⟨n, l⟩ := CapAux.faces g s
  · rw [e]; simp
  have a := (h.isCap hc).mem_take h.target m n (List.Subset.refl _) l
  have b := (h.isCap hc').mem_take h.target m n (List.Subset.refl _) l
  have sch := (Tr.mem_testsOn_iff_isSch.1 m.1).1
  obtain ⟨L, hL⟩ := sch.exists_linear (R := R)
  have e {c} (hc : (X.site' σ).IsCochain c) (t) := (Tr.push_eq hc sch t).trans (hL _ (hc.dist _ trivial).empty)
  rw [← (Ψ₁.isCo_of.lin _).smul r _ a, ← (Ψ₁.isCo_of.lin _).add _ (Submodule.smul_mem _ r a) _ b, e hc, e hc', e hs, ← map_smul, ← map_add]; rfl

theorem htpy_zero (hc : (X.site' σ).IsCochain c) (ex : (X.site' σ).IsExact c) :
    Htpy R (dimX K N₁ - g : ℤ) (Ψ.desc fun s b => X.transfer g c π ℓ Ψ₁.of s (k b)) 0 := by
  obtain ⟨b, hb, e⟩ := ex
  have e {s x} (m : x ∈ (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).sub s) (t : List (FibreVertex₂ K N₁ × J)) :
      push c (t.map (Prod.map id π)) x = cob (fun t => push b (t.map (Prod.map id π)) x) t := by
    have sch := (Tr.mem_testsOn_iff_isSch.1 m.1).1
    rw [Tr.cob_push hb sch, Tr.push_eq hc sch]
    exact integ_congr sch fun U hU _ => e _ U trivial hU
  have zero {C} (hC : (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).IsCap Ψ₁ Prod.fst forget g C) (z : ∀ s, ∀ x ∈ (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).sub s, ∀ t, t.length = g + 1 → C t x = 0) :
      (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).cap Ψ₁ forget g C = 0 := Sys.hom_ext fun s _ x m => by
    rw [hC.cap_of h.valid h.target m]
    obtain e | ⟨n, l⟩ := CapAux.faces g s
    · rw [e]; simp
    · simp [z s x m _ l]
  rw [h.eq_comp hc, LinearMap.coe_comp]
  refine Htpy.right (g' := 0) (h.pull.isHom (X.isFund N₁ N₂).1) ?_
  cases g with
  | zero =>
    rw [zero (h.isCap hc) fun s x m t l => ?_]
    · exact .refl _
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 l
      rw [e m]; ext; simp [ArtinSoluble.Z.K.cob_cons, push, hb.nil, integ]
  | succ g =>
    have h0 : (X.correspondenceSystemOf σ 𝒮 Ψ q π Ψ₁).IsCap Ψ₁ Prod.fst forget (g + 1) fun _ _ => 0 :=
      ⟨h.forget_act, fun _ _ => ⟨by simp, by simp⟩, fun γ _ _ _ _ => (h.target.lin γ.1).map_zero.symm, by simp, by simp⟩
    have := (h.isCap hb).htpy (h.isCap hc) h0 h.valid h.target fun s t _ _ x m => by simp [e m]
    rwa [zero h0 (by simp)] at this
end ArtinAllFields.Cx.Side.IsTr
