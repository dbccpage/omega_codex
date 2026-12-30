import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.PullbackSplitting
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Shapiro
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowPresentation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFieldsProofs.DiscComplexOpenFace.EndsSplit2X
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)}

abbrev PadicIntModP (p : ℕ) [Fact p.Prime] : Type := ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}

theorem dummy (lev : IsLev p S) (pos : n ≠ 0) (pos' : n' ≠ 0) :
    IsStep (R := PadicIntModP p) (W := PadicIntModP p) X S (Face.ind X S ⊥) (⊥ : Submodule (PadicIntModP p) (LeviGroup n n' (Af K) → PadicIntModP p)) :=
  ⟨lev, ⟨1, by rw [pow_one, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl⟩, pos, pos', rfl⟩

variable (X S π) in
def IndCl : Prop := ∀ f ∈ coef S (cong p K (n + n')) π, ∀ Y : Set (GA K (n + n')), (∀ g, Keeps X S g → ∀ a, a * g ∈ Y ↔ a ∈ Y) →
  (∀ᶠ x in 𝓝 1, ∀ a, x * a ∈ Y ↔ a ∈ Y) → Y.indicator f ∈ coef S (cong p K (n + n')) π

theorem exists_cut (lev : IsLev p S) (ind : IndCl X S π) (E E') (P P' : ArtinAllFields.Ch.CoordSubspace K (n + n') → Prop) {f} (hf : f ∈ coef S (cong p K _) π) :
    let Z := {a | ∀ F, P F → X.Allows (X.allow S (types n n' E)) F a}
    let Z' := {a | ∀ F, P' F → X.Allows (X.allow S (types n n' E')) F a}
    (∀ a ∈ Z, a ∈ Z' → f a = 0) → ∃ f' ∈ coef S (cong p K _) π, (∀ a ∈ Z, f' a = 0) ∧ ∀ a ∈ Z', f' a = f a := by
  intro Z Z' z
  have cl (E) (P : ArtinAllFields.Ch.CoordSubspace K (n + n') → Prop) : IsClosed {a | ∀ F, P F → X.Allows (X.allow S (types n n' E)) F a} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun F => isClosed_iInter fun _ => X.isClosed_allows lev.finite (X.isSupp_allow lev) F
  have k {g} (k : Keeps X S g) (a) : a * g ∈ Z ↔ a ∈ Z := forall₂_congr fun F _ => k E F a
  have k' {g} (k : Keeps X S g) (a) : a * g ∈ Z' ↔ a ∈ Z' := forall₂_congr fun F _ => k E' F a
  obtain ⟨C, L, c, -, hL, dec, -⟩ := X.exists_chart (N := n + n') lev
  obtain ⟨V, hV, o, one⟩ := eventually_nhds_iff.1 hf.2.2.1
  obtain ⟨V', nh, sep⟩ := compact_open_separated_mul_left ((c.inter_right (cl E' P')).diff (o.mul_right (t := Z ∩ Z'))) (cl E P).isOpen_compl
    fun a m m' => m.2 ⟨1, one, a, ⟨m', m.1.2⟩, one_mul a⟩
  obtain ⟨q, q0, le⟩ := hasBasis_cong.mem_iff.1 nh
  refine ⟨_, ind _ hf {a | ∀ x ∈ cong q K _, x * a ∉ Z} (fun g m a => forall₂_congr fun x _ => by rw [← mul_assoc, k m])
    (Filter.mem_of_superset (hasBasis_cong.mem_of_mem q0) fun y hy a => (Equiv.mulRight y).forall_congr fun x => ?_),
    fun a m => Set.indicator_of_notMem (by exact fun e => e 1 (one_mem _) (by rwa [one_mul])) _, fun a m => Set.indicator_apply_eq_self.2 fun e => ?_⟩
  · simp only [Equiv.coe_mulRight, mul_assoc, mul_mem_cancel_right (H := cong q K _) hy]
  obtain ⟨c, hc, g, hg, rfl⟩ : ∃ c ∈ C, ∃ g, Keeps X S g ∧ c * g = a := by
    obtain ⟨⟨l, c⟩, ⟨x, t, tr, u, -, rfl⟩, -⟩ := dec a
    refine ⟨c, c.2, _, keeps lev fun v hv => ?_, mul_inv_cancel_left _ _⟩
    have : evG v l.1 = 1 := by simpa [hv] using congrArg (evG v) (hL _ l.2)
    have e1 : evG v (c.1⁻¹ * (l.1 * c.1 * part S x * part Sᶜ u)) = evG v x := by
      simp [hv, this, map_mul, mul_assoc]
    show (bl (evG v (c.1⁻¹ * (l.1 * c.1 * part S x * part Sᶜ u)))).toBlocks₂₁ = 0
    rw [e1]
    exact Matrix.ext fun i j => (ArtinAllFields.Cx.End.tri_of_isTri tr).map (ev v) (i := .natAdd n i) (j := .castAdd n' j) (Nat.lt_add_right _ j.2)
  obtain ⟨x, hx, c, hz, rfl⟩ : c ∈ V * (Z ∩ Z') := not_not.1 fun n => e fun x hx => by
    rw [← mul_assoc, k hg]; exact sep (Set.mul_mem_mul (le hx) ⟨⟨hc, (k' hg c).1 m⟩, n⟩)
  rw [mul_assoc, hV x hx]
  exact z _ ((k hg c).2 hz.1) ((k' hg c).2 hz.2)

theorem exists_endPart (lev : IsLev p S) (pos : n ≠ 0) (pos' : n' ≠ 0) (ind : IndCl X S π) (b) {s f} (ne : s ≠ []) (hf : f ∈ (ends X S π E).sub s) :
    ∃ f' ∈ (endPart X S b π).sub s, ∀ a ∈ X.alive (X.allow S (types n n' {b})) s, f' a = f a := by
  have h := dummy (X := X) lev pos pos'
  obtain ⟨f', m, z, e⟩ := exists_cut lev ind {!b} {b} (Shares s) (Shares s) hf.1 fun a m m' => hf.2 a <| not_not.1 fun k => by
    obtain ⟨_, rfl, -, x⟩ := h.exists_std m k
    obtain ⟨_, rfl, -, y⟩ := h.exists_std m' k
    simpa using h.end_unique ne x y
  exact ⟨f', ⟨m, z⟩, e⟩

theorem bijective_endPart (lev : IsLev p S) (pos : n ≠ 0) (pos' : n' ≠ 0) (ind : IndCl X S π) (b) :
    Bijective ((endPart X S b π).map (ends X S π {b}) id id) := by
  have h := dummy (X := X) lev pos pos'
  refine ⟨?_, fun x => LinearMap.mem_range.1 ?_⟩
  · rw [← LinearMap.ker_eq_bot, isMap_ends.ker X.valid_rel X.valid_rel, Submodule.span_eq_bot]
    rintro _ ⟨s, f, m, z, rfl⟩
    exact Sys.of_eq_zero (or_iff_not_imp_left.2 fun ne => .inr fun a ha => (h.mem_alive_or_mem_alive_not b ne ha).elim (z a) (m.2 a))
  · refine Sys.Ch.ind' (zero_mem _) (fun s ne f hf => ?_) (fun _ _ => add_mem) x
    obtain ⟨f', m, e⟩ := exists_endPart lev pos pos' ind b ne hf
    have := (isMap_ends (E := {b})).sub s ne f' m
    refine ⟨_, (isMap_ends.map_of m).trans ?_⟩
    rw [List.map_id] at this ⊢
    exact ArtinAllFields.Cx.End.of_congr this hf fun a ha => sub_eq_zero.2 (e a ha)


section Sys
variable {n : ℕ} {π : Submodule R (GA K (n + 1) → W)}

theorem isMap_high_high {E E' : Set Bool} (le : E ⊆ E') : (high X S π E').IsMap (high X S π E) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ z => by
    rw [List.map_id]; exact fun a m => z a fun F s => (m F s).imp_right (.imp_right (allow_mono le ·))⟩

theorem isMap_ends_high : (ends X S π E).IsMap (high X S π E) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ z => by rwa [List.map_id]⟩

theorem comm_res (b : Bool) (x) : (high X S π .univ).map (high X S π {b}) id id ((endPart X S b π).map (high X S π .univ) id id x) =
    (ends X S π {b}).map (high X S π {b}) id id ((endPart X S b π).map (ends X S π {b}) id id x) := by
  induction x using Sys.Ch.ind' with
  | zero => simp only [map_zero]
  | of s ne f hf =>
    have m₁ : f ∈ (high X S π .univ).sub s := by
      simpa using (isMap_high (X := X) (S := S) (b := b) (π := π) (E := .univ)).sub s ne f hf
    have m₂ : f ∈ (ends X S π {b}).sub s := by
      simpa using (isMap_ends (X := X) (S := S) (b := b) (π := π) (E := {b})).sub s ne f hf
    rw [isMap_high.map_of hf, isMap_ends.map_of hf]
    simp only [List.map_id, id]
    rw [(isMap_high_high (Set.subset_univ {b})).map_of m₁, isMap_ends_high.map_of m₂]
  | add x y a c => simp only [map_add, a, c]

theorem restrictionToEnd_kernel_system (lev : IsLev p S) (pos : n ≠ 0) (ind : IndCl X S π) (b : Bool) :
    (∀ z, (high X S π .univ).map (high X S π {!b}) id id z = 0 → (high X S π .univ).map (high X S π {b}) id id z = 0 → z = 0) ∧
    ∀ w, (high X S π {b}).map (high X S π ∅) id id w = 0 → ∃ z, (high X S π .univ).map (high X S π {!b}) id id z = 0 ∧
      (high X S π .univ).map (high X S π {b}) id id z = w ∧ ∀ j, w ∈ DifferentialGrading.X j → z ∈ DifferentialGrading.X j := by
  obtain ⟨hiu, -, -, exu, -⟩ := X.exact_rel (S := S) (U := cong p K (n + 1)) (π := π) (allow_mono (X := X) (S := S) (n := n) (n' := 1) (Set.subset_univ {!b}))
  obtain ⟨hib, -, injb, exb, -⟩ := X.exact_rel (S := S) (U := cong p K (n + 1)) (π := π) (allow_mono (X := X) (S := S) (n := n) (n' := 1) (Set.empty_subset {b}))
  have bij := bijective_endPart (X := X) (π := π) lev pos one_ne_zero ind b
  have he : IsHom 0 ((endPart X S b π).map (ends X S π {b}) id id) := isMap_ends.isHom X.valid_rel X.valid_rel
  refine ⟨fun z h₁ hb => ?_, fun w hw => ?_⟩
  · obtain ⟨x, rfl⟩ := (exu z).1 h₁
    rw [comm_res] at hb
    have : (endPart X S b π).map (ends X S π {b}) id id x = 0 := injb (hb.trans (map_zero _).symm)
    rw [bij.1 (this.trans (map_zero _).symm), map_zero]
  · obtain ⟨y, rfl⟩ := (exb w).1 hw
    obtain ⟨x, rfl⟩ := bij.2 y
    refine ⟨(endPart X S b π).map (high X S π .univ) id id x, exu.apply_apply_eq_zero x, comm_res b x, fun j m => ?_⟩
    have m₁ : (endPart X S b π).map (ends X S π {b}) id id x ∈ DifferentialGrading.X j :=
      ArtinAllFields.EF.Sh.PatchedKunneth.Row.mem_of_inj (R := R) (A := R) (F := (ends X S π {b}).Ch →ₗ[R] (high X S π {b}).Ch) X.valid_rel.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂
        ((ends X S π {b}).map (high X S π {b}) id id) hib.deg injb m
    have m₂ : x ∈ DifferentialGrading.X j :=
      ArtinAllFields.EF.Sh.PatchedKunneth.Row.mem_of_inj (R := R) (A := R) (F := (endPart X S b π).Ch →ₗ[R] (ends X S π {b}).Ch) X.valid_rel.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂
        ((endPart X S b π).map (ends X S π {b}) id id) he.deg bij.1 m₁
    simpa using hiu.deg m₂
end Sys

section Tot
open CategoryTheory
variable {A : Type} [CommRing A] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {Φ Ψ₁ Ψb Ψ₀ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A} [Φ.Additive] [Ψ₁.Additive]
  [Ψb.Additive] [Ψ₀.Additive]

def totalSplittingData (T₁ : Φ ⟶ Ψ₁) (Tb : Φ ⟶ Ψb) (T₀ : Ψb ⟶ Ψ₀) (V : CochainComplex 𝒞 ℤ) (k : ℤ)
    (d : ∀ a c, a + c = k → KernelSplittingData ((T₁.app (V.X a)).f c) ((Tb.app (V.X a)).f c) ((T₀.app (V.X a)).f c)) :
    KernelSplittingData (((totMap T₁).app V).f k) (((totMap Tb).app V).f k) (((totMap T₀).app V).f k) where
  s₁ := totDesc Ψ₁ k fun a c => if h : a + c = k then (d a c h).s₁ ≫ totOf Φ V a c k else 0
  s₀ := totDesc Ψ₀ k fun a c => if h : a + c = k then (d a c h).s₀ ≫ totOf Ψb V a c k else 0
  θ := totDesc Ψb k fun a c => if h : a + c = k then (d a c h).θ ≫ totOf Φ V a c k else 0
  h₁ := tot_ext fun a c h => by
    rw [totOf_desc_assoc h, dif_pos h, Category.assoc, totOf_totMap, ← Category.assoc, (d a c h).h₁, Category.id_comp, Category.comp_id]
  h₀ := tot_ext fun a c h => by
    rw [totOf_desc_assoc h, dif_pos h, Category.assoc, totOf_totMap, ← Category.assoc, (d a c h).h₀, Category.id_comp, Category.comp_id]
  i := tot_ext fun a c h => by
    have e := congrArg (· ≫ totOf Ψ₁ V a c k) (d a c h).i
    simp only [Preadditive.sub_comp, Category.assoc, Category.id_comp, Limits.zero_comp] at e
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp, Category.comp_id, Limits.comp_zero,
      totOf_totMap_assoc, totOf_desc_assoc h, totOf_desc h, dif_pos h, totOf_totMap]
    exact e
  ii := tot_ext fun a c h => by
    have e := congrArg (· ≫ totOf Ψb V a c k) (d a c h).ii
    simp only [Preadditive.sub_comp, Category.assoc, Category.id_comp] at e
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp, Category.comp_id,
      totOf_totMap_assoc, totOf_desc_assoc h, totOf_desc h, dif_pos h, totOf_totMap]
    exact e
  iii := tot_ext fun a c h => by
    have e := congrArg (· ≫ totOf Φ V a c k) (d a c h).iii
    simp only [Preadditive.sub_comp, Category.assoc, Category.id_comp] at e
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp, Category.comp_id,
      totOf_totMap_assoc, totOf_desc_assoc h, totOf_desc h, dif_pos h, totOf_totMap]
    exact e
end Tot

section Par
variable {n M : ℕ}

theorem keeps_par (lev : IsLev p S) {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} {B : Blk (n + 1) M K} (hB : ∀ v, B.o v + M ≤ n)
    {b} (hb : b ∈ parRel X S δ B) : Keeps (n' := 1) X S (part S b.1) := by
  obtain ⟨t, tr, -⟩ := hb
  refine keeps lev fun v _ => Matrix.ext fun i j => (Par.isTri_iff.1 tr v).1 (Par.lab_lt_lab_iff.2 ⟨?_, fun h => ?_⟩)
  · show (j : ℕ) < n + (i : ℕ)
    omega
  · have h2 : n + (i : ℕ) < B.o v + M := h.1.2.2
    have := hB v
    omega

theorem indCl_par (lev : IsLev p S) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (B : Blk (n + 1) M K) (hB : ∀ v, B.o v + M ≤ n)
    (V : Rep.{0} R (GA K M)) : IndCl (n' := 1) X S (indSub (parRel X S δ B) V) := by
  intro f hf Y r l
  obtain ⟨hπ, hu, hsm, C, hC, hz⟩ := hf
  refine ⟨fun x => ?_, fun u hu' a => ?_, (hsm.and l).mono fun y h a => ?_, C, hC, fun a h => Set.indicator_apply_eq_zero.2 fun _ => hz a h⟩
  · obtain ⟨ha, hb, C', hC', hz'⟩ := hπ x
    refine ⟨fun b m g => ?_, ?_, C', hC', fun g h => Set.indicator_apply_eq_zero.2 fun _ => hz' g h⟩
    · have e := ha b m g
      simp only at e
      have k := r _ (keeps_par lev hB m) (x * part S g)
      show b.2.2 • V.ρ b.2.1 (Y.indicator f (x * part S (g * b.1))) = Y.indicator f (x * part S g)
      rw [(part S).map_mul, ← mul_assoc] at e ⊢
      by_cases hm : x * part S g ∈ Y
      · rw [Set.indicator_of_mem (k.2 hm), Set.indicator_of_mem hm]; exact e
      · rw [Set.indicator_of_notMem (fun h => hm (k.1 h)), Set.indicator_of_notMem hm, map_zero, smul_zero]
    · have t : Tendsto (fun y => x * part S y * x⁻¹) (𝓝 1) (𝓝 1) :=
        ((continuous_const.mul (continuous_part S)).mul continuous_const).tendsto' _ _ (by simp)
      refine (t.eventually (hsm.and l)).mono fun y h g => ?_
      have e : x * part S (y * g) = (x * part S y * x⁻¹) * (x * part S g) := by simp [mul_assoc]
      simp only
      rw [e]
      by_cases hm : x * part S g ∈ Y
      · rw [Set.indicator_of_mem ((h.2 _).2 hm), Set.indicator_of_mem hm, h.1]
      · rw [Set.indicator_of_notMem (fun k => hm ((h.2 _).1 k)), Set.indicator_of_notMem hm]
  · have k := r (part Sᶜ u) (keeps lev fun v hv => (Face.exists_rad_levi_iff (b := true)).1 ⟨0, 1, by simp [hv]⟩) a
    by_cases hm : a ∈ Y
    · rw [Set.indicator_of_mem (k.2 hm), Set.indicator_of_mem hm, hu u hu' a]
    · rw [Set.indicator_of_notMem (fun h => hm (k.1 h)), Set.indicator_of_notMem hm]
  · by_cases hm : a ∈ Y
    · rw [Set.indicator_of_mem ((h.2 a).2 hm), Set.indicator_of_mem hm, h.1 a]
    · rw [Set.indicator_of_notMem (fun k => hm ((h.2 a).1 k)), Set.indicator_of_notMem hm]
end Par

section Glue
open CategoryTheory
variable {n M : ℕ} {H : Type} [Group H] {𝔅 : Set (GA K (n + 1) × H × R)}

theorem val_chMap (V : Rep.{0} R H) {A A' : Set (Pos K)} (le : A' ⊆ A) (c : ℤ) (z) :
    (X.valid_sys (S := S) (U := cong p K (n + 1)) (π := indSub 𝔅 V) (A := A')).isDifferentialGraded₂.val c (((chMap X S 𝔅 (𝟙 V) le).f c).hom z) =
      (X.sys (coef S (cong p K (n + 1)) (indSub 𝔅 V)) A).map (X.sys (coef S (cong p K (n + 1)) (indSub 𝔅 V)) A') id id
        ((X.valid_sys (S := S) (U := cong p K (n + 1)) (π := indSub 𝔅 V) (A := A)).isDifferentialGraded₂.val c z) :=
  IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S 𝔅 (𝟙 V) le) z

theorem chMap_comp' (V : Rep.{0} R H) {A A' A'' : Set (Pos K)} (a : A' ⊆ A) (b : A'' ⊆ A') (c : ℤ) (z) :
    ((chMap X S 𝔅 (𝟙 V) b).f c).hom (((chMap X S 𝔅 (𝟙 V) a).f c).hom z) = ((chMap X S 𝔅 (𝟙 V) (b.trans a)).f c).hom z := by
  have e : chMap X S 𝔅 (𝟙 V) a ≫ chMap X S 𝔅 (𝟙 V) b = chMap X S 𝔅 (𝟙 V) (b.trans a) := by
    rw [← chMap_comp, Category.comp_id]
  exact congrArg (fun t => (t.f c).hom z) e

theorem restrictionToEnd_kernel_component (lev : IsLev p S) (pos : n ≠ 0) (V : Rep.{0} R H) (ind : IndCl (n' := 1) X S (indSub 𝔅 V)) (b : Bool) (c : ℤ) :
    (∀ z, ((chMap X S 𝔅 (𝟙 V) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {!b}))).f c).hom z = 0 →
      ((chMap X S 𝔅 (𝟙 V) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {b}))).f c).hom z = 0 → z = 0) ∧
    ∀ w, ((chMap X S 𝔅 (𝟙 V) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.empty_subset {b}))).f c).hom w = 0 →
      ∃ z, ((chMap X S 𝔅 (𝟙 V) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {!b}))).f c).hom z = 0 ∧
        ((chMap X S 𝔅 (𝟙 V) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {b}))).f c).hom z = w := by
  obtain ⟨h1, h2⟩ := restrictionToEnd_kernel_system (X := X) (π := indSub 𝔅 V) lev pos ind b
  refine ⟨fun z e1 eb => ?_, fun w e0 => ?_⟩
  · have q1 := val_chMap (X := X) (S := S) V (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {!b})) c z
    have qb := val_chMap (X := X) (S := S) V (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {b})) c z
    rw [e1, map_zero] at q1
    rw [eb, map_zero] at qb
    exact IsDifferentialGraded.val_injective _ ((h1 _ q1.symm qb.symm).trans (map_zero _).symm)
  · have q0 := val_chMap (X := X) (S := S) V (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.empty_subset {b})) c w
    rw [e0, map_zero] at q0
    obtain ⟨z', e1, eb, deg⟩ := h2 _ q0.symm
    have hz : z' ∈ DifferentialGrading.X (-c) := deg _ (IsDifferentialGraded.val_mem _ w)
    let z : (functionChainComplex X S (indSub 𝔅 V) (X.allow S (Face.types n 1 .univ))).X c := ⟨z', by exact hz⟩
    refine ⟨z, IsDifferentialGraded.val_injective _ ?_, IsDifferentialGraded.val_injective _ ?_⟩
    · exact (val_chMap (X := X) (S := S) V _ c z).trans (e1.trans (map_zero _).symm)
    · exact (val_chMap (X := X) (S := S) V _ c z).trans eb
end Glue

section Final
open CategoryTheory
variable {n M : ℕ}

theorem restrictionToEnd_kernel_total (lev : IsLev p S) (pos : n ≠ 0) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (B : Blk (n + 1) M K) (hB : ∀ v, B.o v + M ≤ n)
    (𝒱 : CochainComplex (Rep.{0} R (GA K M)) ℤ)
    (split : ∀ {𝔈 𝔈' : Set Bool} (h : 𝔈 ⊆ 𝔈') (a c : ℤ), IsSplitEpi ((chMap X S (parRel X S δ B) (𝟙 (𝒱.X a)) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S h)).f c))
    (b : Bool) (k : ℤ) :
    (∀ z, (((totMap (chainsRestrict X S (parRel X S δ B) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {!b})))).app 𝒱).f k).hom z = 0 →
      (((totMap (chainsRestrict X S (parRel X S δ B) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {b})))).app 𝒱).f k).hom z = 0 → z = 0) ∧
    ∀ w, (((totMap (chainsRestrict X S (parRel X S δ B) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.empty_subset {b})))).app 𝒱).f k).hom w = 0 →
      ∃ z, (((totMap (chainsRestrict X S (parRel X S δ B) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {!b})))).app 𝒱).f k).hom z = 0 ∧
        (((totMap (chainsRestrict X S (parRel X S δ B) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {b})))).app 𝒱).f k).hom z = w := by
  have d : ∀ a c, a + c = k → KernelSplittingData
      (((chainsRestrict X S (parRel X S δ B) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {!b}))).app (𝒱.X a)).f c)
      (((chainsRestrict X S (parRel X S δ B) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {b}))).app (𝒱.X a)).f c)
      (((chainsRestrict X S (parRel X S δ B) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.empty_subset {b}))).app (𝒱.X a)).f c) := fun a c _ =>
    have P := restrictionToEnd_kernel_component (X := X) (S := S) (𝔅 := parRel X S δ B) lev pos (𝒱.X a) (indCl_par lev δ B hB (𝒱.X a)) b c
    Classical.choice (kernelSplittingData_of _ _ _ ((chMap X S (parRel X S δ B) (𝟙 (𝒱.X a)) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.empty_subset {!b}))).f c)
      (fun z => by
        exact (congrArg (· = 0) ((chMap_comp' (X := X) (S := S) (𝔅 := parRel X S δ B) (𝒱.X a) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {b})) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.empty_subset {b})) c z).trans
          (chMap_comp' (X := X) (S := S) (𝔅 := parRel X S δ B) (𝒱.X a) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.subset_univ {!b})) (ArtinAllFields.EF.BlockStep₂.allow_le (n := n) X S (Set.empty_subset {!b})) c z).symm)).to_iff)
      (split (Set.subset_univ {!b}) a c) (split (Set.empty_subset {b}) a c) P.1 P.2)
  have D := totalSplittingData _ _ _ 𝒱 k d
  exact ⟨fun z => D.inj z, fun w => D.surj w⟩
end Final

end ArtinAllFieldsProofs.DiscComplexOpenFace.EndsSplit2X
