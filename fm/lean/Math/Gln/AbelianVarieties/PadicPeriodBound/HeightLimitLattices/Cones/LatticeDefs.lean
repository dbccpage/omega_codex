import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Statement
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.Existence

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open WF FiniteLengthSystem
namespace Gr

structure LengthPreservingMonotoneMap (L : Type u) (L' : Type v) [RkLat L] [RkLat L'] where
  f : L →o L'
  hv : ∀ x, val (f x) = val x
  ht : f ⊤ = ⊤
namespace LengthPreservingMonotoneMap
variable {L : Type u} {L' : Type v} [RkLat L] [RkLat L']
def fil (e : LengthPreservingMonotoneMap L L') (x : Fil L) : Fil L' := Fil.mapVal e.f e.hv e.ht x
theorem fil_step (e : LengthPreservingMonotoneMap L L') (x a) : (e.fil x).step a = e.f (x.step a) := rfl
def Inf (e : LengthPreservingMonotoneMap L L') : Prop := ∀ x y, e.f (x ⊓ y) = e.f x ⊓ e.f y
theorem lip (e : LengthPreservingMonotoneMap L L') : LipschitzWith 1 e.fil := Fil.mapVal_lip e.f e.hv e.ht
theorem smul (e : LengthPreservingMonotoneMap L L') (c : ℝ≥0) (x) : e.fil (c • x) = c • e.fil x := Fil.mapVal_smul e.f e.hv e.ht c x
theorem iso {e : LengthPreservingMonotoneMap L L'} (h : e.Inf) : Iso e.fil :=
  have i : Isometry e.fil := Fil.isometry_mapVal e.f e.hv e.ht h
  ⟨i, e.smul, fun x y => map_box e.lip e.smul (i.dist_eq x y)⟩
def comp {L'' : Type*} [RkLat L''] (e' : LengthPreservingMonotoneMap L' L'') (e : LengthPreservingMonotoneMap L L') : LengthPreservingMonotoneMap L L'' :=
  ⟨e'.f.comp e.f, fun x => (e'.hv _).trans (e.hv x), (congrArg e'.f e.ht).trans e'.ht⟩
def ofIso (e : L ≃o L') (hv : ∀ x, val (e x) = val x) : LengthPreservingMonotoneMap L L' := ⟨⟨e, e.monotone⟩, hv, e.map_top⟩
end LengthPreservingMonotoneMap

section Ultra
variable {𝒰 : Ultrafilter ℕ} {T T' : ℕ → Type} [∀ j, RkLat (T j)] [∀ j, RkLat (T' j)] {N N' : Type} [RkLat N] [RkLat N']
  (U : RkLat.IsUltra 𝒰 T N) (U' : RkLat.IsUltra 𝒰 T' N') (e : ∀ j, LengthPreservingMonotoneMap (T j) (T' j))
theorem exists_ultraproductMap : ∃ F : LengthPreservingMonotoneMap N N', ∀ x, F.f (U.cls x) = U'.cls fun j => (e j).f (x j) := by
  obtain ⟨F, hF, -⟩ := U.exists_map U' (fun j => (e j).f) 1
    (.of_forall fun j => ⟨(e j).f.monotone, fun a b _ => by rw [(e j).hv, (e j).hv, one_mul]⟩)
  refine ⟨⟨F, U.surj.forall.2 fun x => ?_, ?_⟩, hF⟩
  · rw [hF, U.val_cls, U'.val_cls]; simp only [LengthPreservingMonotoneMap.hv]
  · rw [← U.cls_top, hF, ← U'.cls_top]; exact congrArg _ (funext fun j => (e j).ht)
def um : LengthPreservingMonotoneMap N N' := (exists_ultraproductMap U U' e).choose
theorem ultraproductMap_class (x) : (um U U' e).f (U.cls x) = U'.cls fun j => (e j).f (x j) := (exists_ultraproductMap U U' e).choose_spec x
theorem ultraproductMap_inf (h : ∀ j, (e j).Inf) : (um U U' e).Inf := U.surj.forall₂.2 fun x y => by
  rw [← InfHomClass.map_inf, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class, ← InfHomClass.map_inf]
  exact congrArg _ (funext fun j => h j _ _)
theorem ultraproductMap_lim {x} (h : Fil.UniformlySquareIntegrable 𝒰 x) : Fil.UniformlySquareIntegrable 𝒰 (fun j => (e j).fil (x j)) ∧
    (um U U' e).fil (U.lim x) = U'.lim fun j => (e j).fil (x j) :=
  ⟨h.of_law (.of_forall fun _ => Fil.law_mapVal _ _ _ _),
    U.lim_mapVal U' (fun j => (e j).f) (fun j => (e j).hv) (fun j => (e j).ht) _ _ _ (ultraproductMap_class U U' e) h⟩

structure Grad (𝒰 : Ultrafilter ℕ) (T : ℕ → Type) [∀ j, RkLat (T j)] where
  Low : ℝ → ∀ j, Set (T j)
  ends : ∃ C, ∀ᶠ j in (𝒰 : Filter ℕ), ⊤ ∈ Low C j ∧ ⊥ ∈ Low C j
  lat : ∀ C C', ∃ C'', ∀ᶠ j in (𝒰 : Filter ℕ), ∀ x ∈ Low C j, ∀ y ∈ Low C' j, x ⊔ y ∈ Low C'' j ∧ x ⊓ y ∈ Low C'' j
def Grad.K (g : Grad 𝒰 T) (U : RkLat.IsUltra 𝒰 T N) : Sublattice N where
  carrier := {z | ∃ (x : ∀ j, T j) (C : ℝ), U.cls x = z ∧ ∀ᶠ j in (𝒰 : Filter ℕ), x j ∈ g.Low C j}
  supClosed' := by
    rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
    obtain ⟨C, h⟩ := g.lat c c'
    exact ⟨x ⊔ y, C, SupHomClass.map_sup _ _ _, by filter_upwards [h, hx, hy] with j h a b using (h _ a _ b).1⟩
  infClosed' := by
    rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
    obtain ⟨C, h⟩ := g.lat c c'
    exact ⟨x ⊓ y, C, InfHomClass.map_inf _ _ _, by filter_upwards [h, hx, hy] with j h a b using (h _ a _ b).2⟩
theorem Grad.top (g : Grad 𝒰 T) : ⊤ ∈ g.K U := let ⟨C, h⟩ := g.ends; ⟨⊤, C, U.cls_top, h.mono fun _ a => a.1⟩
theorem Grad.bot (g : Grad 𝒰 T) : ⊥ ∈ g.K U := let ⟨C, h⟩ := g.ends; ⟨⊥, C, U.cls_bot, h.mono fun _ a => a.2⟩
theorem Grad.cn (g : Grad 𝒰 T) : IsClosedUnderAddSmul (St (g.K U)) :=
  ⟨fun a => by rw [Fil.zero_step]; split_ifs; exacts [ValLat.subset_cl _ (g.top U), ValLat.subset_cl _ (g.bot U)],
    fun c _ h => St_smul (g.top U) (g.bot U) c h, fun _ h _ h' => St_box (g.top U) (g.bot U) h h'⟩
theorem St_map {K : Sublattice N} {K' : Sublattice N'} (F : LengthPreservingMonotoneMap N N') (h : ∀ x ∈ K, F.f x ∈ K') {x} (hx : x ∈ St K) :
    F.fil x ∈ St K' := fun a ε hε =>
  let ⟨b, hb, hd⟩ := hx a ε hε
  ⟨F.f b, h b hb, (ValLat.d1_map_le F.f.monotone F.hv _ _).trans_lt hd⟩

def weightAux (P : Type) [Fintype P] [Nonempty P] : {c : ℝ // 0 < c} := ⟨(card P : ℝ)⁻¹, inv_pos.2 (Nat.cast_pos.2 card_pos)⟩
variable (P : ℕ → Type) [∀ j, Fintype (P j)] [∀ j, Nonempty (P j)]
abbrev MeanLengthFamily (T : ℕ → Type) (j : ℕ) := FamT (weightAux (P j)) (P j) (T j)
def Grad.fam (g : Grad 𝒰 T) : Grad 𝒰 (MeanLengthFamily P T) where
  Low C j := {x | ∀ p, x p ∈ g.Low C j}
  ends := g.ends.imp fun _ h => h.mono fun _ a => ⟨fun _ => a.1, fun _ => a.2⟩
  lat C C' := (g.lat C C').imp fun _ h => h.mono fun _ a _ hx _ hy =>
    ⟨fun p => (a _ (hx p) _ (hy p)).1, fun p => (a _ (hx p) _ (hy p)).2⟩
def diag (T : ℕ → Type) [∀ j, RkLat (T j)] (j : ℕ) : LengthPreservingMonotoneMap (T j) (MeanLengthFamily P T j) where
  f := ⟨fun x _ => x, fun _ _ h _ => h⟩
  hv x := by
    have : (card (P j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    change (card (P j) : ℝ)⁻¹ * ∑ _p : P j, val x = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ this]
  ht := rfl
variable {P}
def famV (e : ∀ j, P j → LengthPreservingMonotoneMap (T j) (T' j)) (j : ℕ) : LengthPreservingMonotoneMap (MeanLengthFamily P T j) (MeanLengthFamily P T' j) where
  f := ⟨fun x p => (e j p).f (x p), fun _ _ h p => (e j p).f.monotone (h p)⟩
  hv x := congrArg (fun a => (weightAux (P j)).1 * a) (Finset.sum_congr rfl fun p _ => (e j p).hv (x p))
  ht := funext fun p => (e j p).ht
def tf (x : ∀ j, P j → Fil (T j)) (j : ℕ) : Fil (MeanLengthFamily P T j) := FamT.toFil _ (x j)
def Rep (x : ∀ j, P j → Fil (T j)) (y : (∀ j, P j) → Fil N) : Prop :=
  Fil.UniformlySquareIntegrable 𝒰 (tf x) ∧ ∀ p : ∀ j, P j, Fil.UniformlySquareIntegrable 𝒰 (fun j => x j (p j)) ∧ U.lim (fun j => x j (p j)) = y p

variable (P)
structure Pack (g : Grad 𝒰 T) where
  N : Type
  [rk : RkLat N]
  UF : RkLat.IsUltra 𝒰 (MeanLengthFamily P T) N
  φ : FamSys (∀ j, P j) (St (g.K U)) (Fil N)
  low : ∀ y, φ.In y → φ.fam y ∈ St ((g.fam P).K UF)
  rep : ∀ y, φ.In y → ∃ x, Rep U x y ∧ φ.fam y = UF.lim (tf x)
  const : ∀ x, φ.fam (fun _ => x) = (um U UF (diag P T)).fil x
  mv : ∀ (e : ∀ j, P j → LengthPreservingMonotoneMap (T j) (T j)) y, φ.In y →
    (∀ C, ∃ C', ∀ᶠ j in (𝒰 : Filter ℕ), ∀ p, ∀ x ∈ g.Low C j, (e j p).f x ∈ g.Low C' j) →
    φ.In (fun p => (um U U fun j => e j (p j)).fil (y p)) ∧
    φ.fam (fun p => (um U U fun j => e j (p j)).fil (y p)) = (um UF UF (famV e)).fil (φ.fam y)
  red₀ : ∀ (W : Type) [RkLat W] (r : LengthPreservingMonotoneMap N W), (∀ x ∈ (g.fam P).K UF, ∀ y ∈ (g.fam P).K UF, r.f (x ⊓ y) = r.f x ⊓ r.f y) →
    ∃ ψ : FamSys (∀ j, P j) (St (g.K U)) (Fil W), ψ.In = φ.In ∧ ∀ y, ψ.fam y = r.fil (φ.fam y)
  red₁ : ∀ (W : Type 1) [RkLat W] (r : LengthPreservingMonotoneMap N W), (∀ x ∈ (g.fam P).K UF, ∀ y ∈ (g.fam P).K UF, r.f (x ⊓ y) = r.f x ⊓ r.f y) →
    ∃ ψ : FamSys (∀ j, P j) (St (g.K U)) (Fil W), ψ.In = φ.In ∧ ∀ y, ψ.fam y = r.fil (φ.fam y)
attribute [instance] Pack.rk
end Ultra

def ConeLatticeDataStatement : Prop := ∀ {𝒰 : Ultrafilter ℕ} {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 T N)
  (P : ℕ → Type) [∀ j, Fintype (P j)] [∀ j, Nonempty (P j)] (g : Grad 𝒰 T), (𝒰 : Filter ℕ) ≤ atTop → Nonempty (Pack U P g)

section Model
variable {F : Type} [Field F] (W : LeveledPartitionPartyModel F) (σ : Type) [Fintype σ] [Nonempty σ]
abbrev Tm := FamT (weightAux σ) Unit (W.M.Sub σ)
variable {W σ}
theorem val_eq_inv_card_mul_length (x : Tm W σ) : val x = (card σ : ℝ)⁻¹ * lg (x ()) := by
  rw [FamT.val_def, Finset.univ_unique, Finset.sum_singleton]; rfl
theorem length_map_of_isUnit [DecidableEq σ] {t : Matrix σ σ F} (h : IsUnit t) (S : W.M.Sub σ) : lg (S.map t : W.M.Sub σ) = lg S := by
  obtain ⟨s, hs⟩ := h.exists_left_inv
  refine le_antisymm (length_map_le₆ _ _) ?_
  have := length_map_le₆ (M := W.M) s (S.map t)
  rwa [PP.Sub.map_map, hs, PP.Sub.map_one] at this
open Classical in
def un [DecidableEq σ] (t : Matrix σ σ F) : Matrix σ σ F := if IsUnit t then t else 1
omit [Nonempty σ] in
theorem isUnit_invertibleReplacement [DecidableEq σ] (t : Matrix σ σ F) : IsUnit (un t) := by unfold un; split_ifs with h; exacts [h, isUnit_one]
omit [Nonempty σ] in
theorem invertibleReplacement_eq_of_isUnit [DecidableEq σ] {t : Matrix σ σ F} (h : IsUnit t) : un t = t := if_pos h
variable (W) in
def mvV [DecidableEq σ] (g : GG Name) (t : Matrix σ σ F) : LengthPreservingMonotoneMap (Tm W σ) (Tm W σ) :=
  have hv : ∀ x : Tm W σ, val (show Tm W σ from fun _ => ((W.act.hom g).app σ (x ())).map (un t)) = val x := fun x => by
    rw [val_eq_inv_card_mul_length, val_eq_inv_card_mul_length, length_map_of_isUnit (isUnit_invertibleReplacement t), W.act_length]
  { f := ⟨fun x _ => ((W.act.hom g).app σ (x ())).map (un t), fun _ _ h _ =>
      PP.Sub.map_mono _ (OrderHomClass.mono ((W.act.hom g).app σ) (h ()))⟩
    hv := hv
    ht := RkLat.eq_top_of_val (hv ⊤).ge }
structure MLaws (W : LeveledPartitionPartyModel F) (σ : Type) [Fintype σ] [Nonempty σ] [DecidableEq σ] : Prop where
  inf : ∀ g (t : Matrix σ σ F), (mvV W g t).Inf
  one : ∀ x, (mvV W 1 (1 : Matrix σ σ F)).f x = x
  mul : ∀ g g' (t t' : Matrix σ σ F), IsUnit t → IsUnit t' → ∀ x, (mvV W (g * g') (t * t')).f x = (mvV W g t).f ((mvV W g' t').f x)
  ds : ∃ d : LengthPreservingMonotoneMap (FamT (weightAux σ) σ (W.M.Sub Unit)) (Tm W σ), d.Inf ∧ ∀ x, d.f x () = HarderNarasimhan.directSumSub x
  ren : ∀ g (x : σ → W.M.Sub Unit), (W.act.hom g).app σ (HarderNarasimhan.directSumSub x) = HarderNarasimhan.directSumSub fun s => (W.act.hom g).app Unit (x s)
end Model
def ConeLatticeAuxiliaryStatement : Prop := ∀ (F : Type) [Field F] (W : LeveledPartitionPartyModel F) (σ : Type) [Fintype σ] [Nonempty σ] [DecidableEq σ], MLaws W σ

variable {A : Arith} (dg : Degree A) (R : Reg)
abbrev T0 (A : Arith) (R : Reg) (j : ℕ) := Tm A.toLeveledPartitionPartyModel (R.σ j)
structure Lat0 where
  N : Type
  [rk : RkLat N]
  U : RkLat.IsUltra R.U (T0 A R) N
  g : Grad R.U (T0 A R)
  low : ∀ C j x, x ∈ g.Low C j ↔ A.Word (x ()) ∧ -dg.deg (x ()) ≤ C * (R.H₀ j * card (R.σ j))
  ds : ∀ j, LengthPreservingMonotoneMap (FamT (weightAux (R.σ j)) (R.σ j) (A.M.Sub Unit)) (T0 A R j)
  ds_eq : ∀ j x, (ds j).f x () = HarderNarasimhan.directSumSub x
  partition_uniformIntegrable : ∀ z, Reg.Par z → Fil.UniformlySquareIntegrable R.U fun j => (ds j).fil (FamT.toFil _ (z j))
  par_mem : ∀ z, Reg.Par z → U.lim (fun j => (ds j).fil (FamT.toFil _ (z j))) ∈ St (g.K U)
  mv_low : ∀ {P : ℕ → Type} (t : ∀ j, P j → Matrix (R.σ j) (R.σ j) ℤ), Reg.IsInvertibleOfBoundedSize t → ∀ C, ∃ C', ∀ᶠ j in (R.U : Filter ℕ), ∀ p,
    IsUnit (intCastMatrix₂ ℚ (t j p)) ∧ ∀ k, ∀ x ∈ g.Low C j, (mvV A.toLeveledPartitionPartyModel k (intCastMatrix₂ ℚ (t j p))).f x ∈ g.Low C' j
  mv_iso : ∀ j k t, (mvV A.toLeveledPartitionPartyModel (σ := R.σ j) k t).Inf
  mv_one : ∀ (k : ℕ → GG Name) (t : ∀ j, Matrix (R.σ j) (R.σ j) ℚ), (∀ᶠ j in (R.U : Filter ℕ), k j = 1 ∧ t j = 1) → ∀ x,
    (um U U fun j => mvV A.toLeveledPartitionPartyModel (k j) (t j)).fil x = x
  mv_mul : ∀ (k k' : ℕ → GG Name) (t t' : ∀ j, Matrix (R.σ j) (R.σ j) ℚ), Reg.RationalMatrixSequenceCondition t → Reg.RationalMatrixSequenceCondition t' → ∀ x,
    (um U U fun j => mvV A.toLeveledPartitionPartyModel ((k * k') j) ((t * t') j)).fil x =
      (um U U fun j => mvV A.toLeveledPartitionPartyModel (k j) (t j)).fil ((um U U fun j => mvV A.toLeveledPartitionPartyModel (k' j) (t' j)).fil x)
  mv_mem : ∀ (k : ℕ → GG Name) (t : ∀ j, Matrix (R.σ j) (R.σ j) ℤ), Reg.IsInvertibleOfBoundedSize (P := fun _ => Unit) (fun j _ => t j) → ∀ x,
    (um U U fun j => mvV A.toLeveledPartitionPartyModel (k j) (intCastMatrix₂ ℚ (t j))).fil x ∈ St (g.K U) ↔ x ∈ St (g.K U)
attribute [instance] Lat0.rk
variable {dg R}
abbrev Lat0.zero (Z : Lat0 dg R) : Zero A R where
  X := Fil Z.N
  K := St (Z.g.K Z.U)
  closed := St_closed
  cn := Z.g.cn Z.U
  par z := Z.U.lim fun j => (Z.ds j).fil (FamT.toFil _ (z j))
  par_mem := Z.par_mem
  mv k t := (um Z.U Z.U fun j => mvV A.toLeveledPartitionPartyModel (k j) (t j)).fil
  mv_iso _ _ _ := LengthPreservingMonotoneMap.iso (ultraproductMap_inf _ _ _ fun j => Z.mv_iso j _ _)
  mv_one := Z.mv_one
  mv_mul := Z.mv_mul
  mv_mem := Z.mv_mem

def BarGoal : Prop := ∀ {A : Arith} {dg : Degree A} {R : Reg} (Z : Lat0 dg R), Nonempty (Bar Z.zero)
def LookGoal : Prop := ∀ {A : Arith} {dg : Degree A} {R : Reg} (Z : Lat0 dg R), ∃ (W : LimitConeOverField A R.tower)
  (io : Z.zero.X → W.X), IsoOn Z.zero.K io ∧ (∀ x ∈ Z.zero.K, io x ∈ W.K) ∧ ∀ S : R.tower.Sight, (∀ j, R.H₀ j ≤ S.s.et j) →
    Nonempty (Look W S Z.zero.K io fun k t => Z.zero.mv (fun j => R.π j (k j)⁻¹) fun j => intCastMatrix₂ ℚ (t j))
def SpanGoal : Prop := ∀ {𝒰 : Ultrafilter ℕ} {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 T N)
  (W : Type 1) [RkLat W] (Φ Ψ : LengthPreservingMonotoneMap N W) (n : ℕ) (e : ∀ j, (Fin n → ℤ) → LengthPreservingMonotoneMap (T j) (T j)) (ϱ ϱ' : ℕ → ℕ) (x : ∀ j, Fil (T j)),
  (∀ j a, (e j a).Inf) → (∀ j a b z, (e j (a + b)).f z = (e j a).f ((e j b).f z)) → (∀ j z, (e j 0).f z = z) →
  Tendsto (fun j => ((ϱ j : ℝ) + 1) / (ϱ' j + 1)) 𝒰 (𝓝 0) → Fil.UniformlySquareIntegrable 𝒰 x →
  (∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), ∀ a : Fin n → ℤ, (∀ i, |a i| ≤ ϱ' j) → dist ((e j a).fil (x j)) (x j) ≤ ε) →
  (∀ s z : ∀ j, T j, (∀ j (a : Fin n → ℤ), (∀ i, |a i| ≤ ϱ j) → (e j a).f (s j) ≤ z j) → Φ.f (U.cls s) ≤ Ψ.f (U.cls z)) →
  Φ.fil (U.lim x) = Ψ.fil (U.lim x)

end Gr
end HeightLimitLattices
