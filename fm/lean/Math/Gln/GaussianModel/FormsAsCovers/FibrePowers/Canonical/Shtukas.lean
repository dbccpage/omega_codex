import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Points
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology
open Grand.Far Grand.𝔸 Matrix Points Shtuka Joint
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)
open FormsAsCovers.Graph (base)
open Grand.Count

variable {L : Lin} [World L] [Arith L] {n u : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {p : Dense L n} {G : Ground L n}

def IsPower (p : Dense L n) (P : G.Power u) : Prop := IsFree p.emb P.top.one (P.copy · |>.emb)

theorem IsCanonical.isPower (h : IsCanonical p) (G : Ground L n) (u) : IsPower p (G.tower p u) := by
  induction u with
  | zero => exact IsFree.zero
  | succ u ih =>
    rw [Ground.tower]
    generalize G.tower p u = P at ih
    have e : ((P.succ p).copy · |>.emb) = Fin.cons ((P.top.one.upow p.𝒲).comp p.emb) fun j => (udiag p.𝒲 P.top.F).comp (P.copy j).emb := funext (Fin.cases rfl fun _ => rfl)
    rw [IsPower, e]; exact IsFree.succ ih h.uniform

theorem IsCanonical.independent (h : IsCanonical p) (G : Ground L n) (𝓖 : Setting L n) (two : 2 ≤ frank n) (u) : (G.tower p (u + 1)).Independent :=
  have ⟨_, x, all⟩ := G.exists_point 𝓖 two u; all p (h.above x)

variable (L n) in
abbrev least : Ground L n where
  F := Sht (matrices L) (base n)
  const := Sht.const _ _
  φ := Sht.scaling _ _
  into := let y := rankOne L n ⟨hyperfilter ℕ, _, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩; ⟨_, y.emb, y.emb_const⟩
  one := .id _
  one_const _ := rfl
  one_flow _ _ := rfl

section
variable (P : G.Power u)

abbrev coreField : SubField P.top.F := generated P.emb (P.copy · |>.emb)

theorem coreField_le (t : ℝ) : coreField P ≤ (coreField P).preimage (P.top.φ.emb t) :=
  sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.sup_left ((SitedFieldEmbedding.range_apply _).2 ⟨_, P.flow X t⟩))
    (iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.sup_right (SubField.mem_iSup j ((SitedFieldEmbedding.range_apply _).2 ⟨_, (P.copy j).flow X t⟩)))

def coreFlow (t : ℝ) : SitedFieldEmbedding (coreField P).lin (coreField P).lin :=
  ((P.top.φ.emb t).comp (coreField P).incl).codRestrict _ fun _ _ X => coreField_le P t (SubField.incl_mem _ X)

@[simp] theorem incl_coreFlow (t) (X : Lin.Sub _ ι) : (coreField P).incl (coreFlow P t X) = P.top.φ.emb t ((coreField P).incl X) := SitedFieldEmbedding.incl_codRestrict ..

variable {P} in
theorem core_ext {X Y : (coreField P).lin.Sub ι} (e : (coreField P).incl X = (coreField P).incl Y) : X = Y := (coreField P).incl.isometry.injective e

abbrev coreGround : Ground L n where
  F := (coreField P).lin
  const := (genBase ..).comp G.const
  φ.emb := coreFlow P
  φ.emb_one X := core_ext (by rw [incl_coreFlow, Scaling.emb_one])
  φ.emb_mul p q X := core_ext (by simp only [incl_coreFlow, Scaling.emb_mul _ p q])
  φ.emb_const := by
    rintro _ _ t _ ⟨C, -, rfl⟩
    exact core_ext (by rw [incl_coreFlow, SitedFieldEmbedding.comp_apply, incl_genBase, ← P.flow, G.φ.emb_const _ (SitedFieldEmbedding.range_self ..)])
  into := have ⟨_, σ, e⟩ := P.top.into; ⟨_, σ.comp (coreField P).incl, fun C => by simp only [SitedFieldEmbedding.comp_apply, incl_genBase, P.const, e]⟩
  one := (genBase ..).comp G.one
  one_const _ := by simp only [SitedFieldEmbedding.comp_apply, G.one_const]
  one_flow X t := core_ext (by simp only [SitedFieldEmbedding.comp_apply, incl_coreFlow, incl_genBase, G.one_flow, P.flow])

abbrev core : G.Power u where
  top := coreGround P
  emb := genBase ..
  const _ := rfl
  flow X t := core_ext (by simp only [incl_coreFlow, incl_genBase, P.flow])
  one _ := rfl
  points := have ⟨_, σ, e⟩ := P.points; ⟨_, σ.comp (coreField P).incl, fun C => by simp only [SitedFieldEmbedding.comp_apply, incl_genBase, e]⟩
  copy j := ⟨genCopy _ _ j, fun C => core_ext (by simp only [SitedFieldEmbedding.comp_apply, incl_genBase, incl_genCopy, P.const, (P.copy j).const]),
    fun X t => core_ext (by simp only [incl_coreFlow, incl_genCopy, (P.copy j).flow]), fun z => by
      constructor <;> exact core_ext (by simp only [SitedFieldEmbedding.comp_apply, incl_genBase, incl_genCopy, P.one, (P.copy j).legs z])⟩

variable {P} in
theorem independent_core (h : P.Independent) : (core P).Independent := by
  have down {k₀ : SubField (coreField P).lin} {k : SubField P.top.F} (le : ∀ C : Lin.Sub _ Unit, k₀ C → k ((coreField P).incl C)) {X : ℕ → _} {e} :
      Fast k (P.all <| X ·) e → Fast k₀ ((core P).all <| X ·) e := fun ⟨η, z, b, big⟩ => ⟨η, z, b, big.mono fun a l => l.trans <| by
    have : P.all (X a) = sysMap (coreField P).incl ((core P).all (X a)) := by
      rw [← (X a).sys_source]; simp only [Ground.Power.all, map_prod, sysMap_sys, incl_genCopy]
    dsimp only
    rw [this, ← ((core P).all (X a)).sys_source]
    simp only [Shtuka.above, sysMap_sys, Sys.hull_sys, Emb.excess_hom_eq]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (le_rawHull fun C m => ?_) (exc_nonneg ..)) (Real.exp_nonneg _)
    simpa only [Emb.excess_hom_eq] using rawHull_le (N := (coreField P).incl ((core P).all (X a)).source) (A := (coreField P).incl ((core P).all (X a)).kernel)
      (Real.exp_nonneg (e * a + b)) (le C m)⟩
  obtain ⟨V, v, q, q1, a, b⟩ := h
  refine ⟨V, v, q, q1, down ?_ a, down ?_ b⟩ <;> rintro _ ⟨C, -, rfl⟩
  exacts [⟨C, trivial, ((incl_genBase _).trans (P.const C)).symm⟩, ⟨C, trivial, (incl_genBase _).symm⟩]

end

structure IsSymmetry (P : (least L n).Power u) (π : Equiv.Perm (Fin u)) (g : Fin u → GA (frank n) (Fld n)) (d : GL (Fin (base n)) 𝔸) (σ : SitedFieldEmbedding P.top.F P.top.F) : Prop where
  base {ι : Type} [Finite ι] (C : Lin.Sub _ ι) : σ (P.emb C) = P.emb (Sht.act _ d C)
  copy {ι : Type} [Finite ι] (j) (X : Lin.Sub _ ι) : σ ((P.copy j).emb X) = (P.copy (π j)).emb (Sht.act _ (resGL n (g j)) X)
  flow {ι : Type} [Finite ι] (t) (A : Lin.Sub _ ι) : σ (P.top.φ.emb t A) = P.top.φ.emb t (σ A)

theorem IsPower.exists_symmetry {P : (least L n).Power u} (h : IsPower p P) (c : IsCanonical p) (π) {g : Fin u → _} {d} (det : ∀ j, detGL n (g j) = d) :
    ∃ σ, IsSymmetry (core P) π g d σ := by
  rw [IsPower, show P.top.one = P.emb from SitedFieldEmbedding.ext fun _ _ X => (P.one X).symm] at h
  obtain ⟨σ, all⟩ := IsFree.exists_action h π (α := fun j => Sht.act _ (resGL n (g j))) (β := Sht.act _ d) (fun j => det j ▸ c.keeps (g j))
    fun C => ⟨_, Sht.act_act_inv C d⟩
  refine ⟨σ, fun _ => all.1 _, fun _ _ => all.2 .., fun t A => ?_⟩
  have base {ι : Type} [Finite ι] (C : Lin.Sub _ ι) : coreFlow P t (genBase _ _ C) = genBase _ _ (Sht.flow _ _ t.log C) := ((core P).flow C t).symm
  have copy {ι : Type} [Finite ι] (j) (X : Lin.Sub _ ι) : coreFlow P t (genCopy _ _ j X) = genCopy _ _ j (Sht.flow _ _ t.log X) := (((core P).copy j).flow X t).symm
  exact congrArg (fun f : SitedFieldEmbedding _ _ => f A) (generated_ext (σ := σ.comp (coreFlow P t)) (τ := (coreFlow P t).comp σ)
    (fun C => by simp only [SitedFieldEmbedding.comp_apply, base, all.1, Sht.act_flow]) fun j X => by simp only [SitedFieldEmbedding.comp_apply, copy, all.2, Sht.act_flow])

end FormsAsCovers.Powers.Canonical
