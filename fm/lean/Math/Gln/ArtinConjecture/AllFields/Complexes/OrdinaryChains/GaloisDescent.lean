import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EmbeddingLemmas
noncomputable section
open Matrix NumberField Topology Function IsDedekindDomain
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem val_eq)
namespace ArtinAllFields.Cx
open Ch FieldEmbedding
local notation "𝐯" => ArtinSoluble.Z.K.Ad.val
variable {N : ℕ} {K L : Type} [Field K] [Field L] (i : K →+* L) (T : Set (Pl K)) (C : Type) [Group C] [MulSemiringAction C L]

structure IsFixed : Prop where
  faithful : FaithfulSMul C L
  range : ∀ x : L, x ∈ Set.range i ↔ ∀ σ : C, σ • x = x

def IsUnram (S : Set (Pl L)) : Prop := ∀ w ∉ S, ∀ σ : C, (∀ x : 𝓞 L, RingOfIntegers.mapRingHom (gal L σ) x - x ∈ w.asIdeal) → σ = 1

variable {i C}

namespace FieldEmbedding
variable {A B R : Type} [CommRing A] [CommRing B] [Monoid R]

theorem exists_det [Fintype C] (P : Ideal B) [P.IsPrime] (χ : C → R →* B) (inj : ∀ σ τ, (∀ y, χ σ y - χ τ y ∈ P) → σ = τ)
    (c : C → GL (Fin N) B) : ∃ y : Fin N → R, det (∑ σ, (c σ).val * diagonal fun k => χ σ (y k)) ∉ P := by
  classical
  obtain ⟨k, _, π, hπ⟩ : ∃ (k : Type) (_ : Field k) (π : B →+* k), ∀ x, x ∈ P ↔ π x = 0 :=
    ⟨P.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero.symm⟩
  simp only [hπ, map_sub, sub_eq_zero] at inj ⊢
  have sp : Submodule.span k (Set.range fun y σ => π (χ σ y)) = ⊤ := span_flip_eq_top_iff_linearIndependent.2
    ((linearIndependent_monoidHom R k).comp (fun σ => π.toMonoidHom.comp (χ σ)) fun σ τ e => inj σ τ (DFunLike.congr_fun e))
  let Φ := (detRowAlternating (R := k)).toMultilinearMap.compLinearMap fun l => Fintype.linearCombination k fun σ j => π ((c σ).val j l)
  have hΦ (f : Fin N → C → k) (X : Matrix (Fin N) (Fin N) B) (e : ∀ j l, π (X j l) = ∑ σ, π ((c σ).val j l) * f l σ) : Φ f = π X.det := by
    rw [π.map_det, ← det_transpose]
    exact congrArg detRowAlternating (funext₂ fun l j => by simp [e, Fintype.linearCombination_apply, mul_comm])
  by_contra! H
  have z : Φ = 0 := MultilinearMap.ext_of_span_eq_top (fun _ => sp) fun y =>
    (hΦ _ _ fun j l => by simp [Matrix.sum_apply]).trans (H y)
  exact ((c 1).det.isUnit.map π).ne_zero ((hΦ (fun _ σ => if σ = 1 then 1 else 0) (c 1).val (by simp)).symm.trans (by rw [z]; rfl))

omit [Group C] in
theorem gl_range {f : A →+* B} (inj : Injective f) {ρ : C → B →+* B} (h : ∀ x, x ∈ Set.range f ↔ ∀ σ, ρ σ x = x) (x : GL (Fin N) B) :
    x ∈ Set.range (GeneralLinearGroup.map f) ↔ ∀ σ, GeneralLinearGroup.map (ρ σ) x = x := by
  constructor
  · rintro ⟨y, rfl⟩ σ
    exact GeneralLinearGroup.ext fun k l => (h _).1 ⟨y k l, rfl⟩ σ
  have H (x : GL (Fin N) B) (e : ∀ σ, GeneralLinearGroup.map (ρ σ) x = x) : ∃ y, f.mapMatrix y = x.val := by
    choose y hy using fun k l => (h (x k l)).2 fun σ => congrArg (· k l) (e σ)
    exact ⟨.of y, Matrix.ext hy⟩
  intro e
  obtain ⟨y, hy⟩ := H x e
  obtain ⟨z, hz⟩ := H x⁻¹ fun σ => by rw [map_inv, e]
  have inj : Injective (f.mapMatrix (m := Fin N)) := Matrix.map_injective inj
  exact ⟨⟨y, z, inj (by rw [map_mul, hy, hz, map_one, Units.mul_inv]), inj (by rw [map_mul, hy, hz, map_one, Units.inv_mul])⟩, Units.ext hy⟩

variable [NumberField K] [NumberField L]

theorem val_det_congr {w : Pl L} {x y : Mat L N N} (e : ∀ k l, ev w (x k l) = ev w (y k l)) : 𝐯 w x.det = 𝐯 w y.det := by
  rw [val_eq, val_eq, RingHom.map_det, RingHom.map_det, show (ev w).mapMatrix x = (ev w).mapMatrix y from Matrix.ext e]

theorem val_le_of_below {u : (Af L)ˣ} {x y : Af L} (hx : u * x ∈ Set.range (finiteAdeleEmbeddingMap i)) (hy : u * y ∈ Set.range (finiteAdeleEmbeddingMap i))
    {w w' : Pl L} (e : below i w = below i w') (h : 𝐯 w x ≤ 𝐯 w y) : 𝐯 w' x ≤ 𝐯 w' y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have H (w : Pl L) : 𝐯 w x ≤ 𝐯 w y ↔ 𝐯 (below i w) a ≤ 𝐯 (below i w) b := by
    rw [← val_le_iff, ha, hb, map_mul, map_mul, mul_le_mul_iff_right₀ (zero_lt_iff.2 (u.isUnit.map (𝐯 w)).ne_zero)]
  rwa [H, ← e, ← H]

variable (C) in
def avg [Fintype C] (a : GA L N) (y : Fin N → L) : Mat L N N :=
  ∑ σ : C, (a⁻¹ * adelicGeneralLinearMap (gal L σ) a).val * diagonal fun k => algebraMap L _ (σ • y k)

end FieldEmbedding

namespace IsFixed
variable (h : IsFixed i C)
include h

theorem comp (σ : C) : (gal L σ).comp i = i := RingHom.ext fun x => (h.range _).1 ⟨x, rfl⟩ σ

theorem below_gal (σ : C) (w : Pl L) : below i (below (gal L σ) w) = below i w := congrArg (below · w) (h.comp σ)

theorem gk (x : GeneralLinearOver L N) : x ∈ Set.range (generalLinearEmbeddingMap i) ↔ ∀ σ : C, generalLinearEmbeddingMap (gal L σ) x = x := gl_range i.injective h.range x

variable [NumberField L]

theorem finite : Finite C := .of_injective (gal L) fun _ _ e => h.faithful.1 (RingHom.congr_fun e)

theorem subsp {F : CoordSubspace L N} (st : ∀ σ : C, subspaceBaseChange (gal L σ) F ≤ F) : subspaceBaseChange i (subspaceComap i F) = F := by
  classical
  have := h.finite
  have := Fintype.ofFinite C
  refine le_antisymm ((subspaceBaseChange_le i).2 le_rfl) fun v hv => ?_
  have sp : Submodule.span L (Set.range fun (y : L) (σ : C) => σ • y) = ⊤ := span_flip_eq_top_iff_linearIndependent.2
    ((linearIndependent_monoidHom L L).comp (fun σ : C => (gal L σ).toMonoidHom) fun σ τ e => h.faithful.1 (DFunLike.congr_fun e))
  suffices H : ⊤ ≤ (subspaceBaseChange i (subspaceComap i F)).comap (Fintype.linearCombination L fun σ : C => σ • v) by
    simpa using H (Submodule.mem_top (x := Pi.single 1 1))
  rw [← sp, Submodule.span_le, Set.range_subset_iff]
  intro y
  choose x hx using fun k => (h.range (∑ σ : C, σ • (y * v k))).2 fun τ => by
    simp only [Finset.smul_sum, ← mul_smul]; exact Fintype.sum_equiv (.mulLeft τ) _ _ fun _ => rfl
  have e : i ∘ x = ∑ σ : C, (σ • y) • σ • v := by ext k; simp [hx]
  exact Submodule.subset_span ⟨x, show i ∘ x ∈ F from e ▸ F.sum_mem fun σ _ => F.smul_mem _ (st σ (Submodule.subset_span ⟨v, hv, rfl⟩)), e⟩

theorem bx (x : SubspaceFlagVertex L N) : x ∈ Set.range (vertexEmbeddingMap i) ↔ ∀ σ : C, vertexEmbeddingMap (gal L σ) x = x := by
  constructor
  · rintro ⟨y, rfl⟩ σ
    exact Vx.ext ((h.gk _).1 ⟨_, rfl⟩ σ) (by simp [vertexEmbeddingMap, Set.image_image, ← subspaceBaseChange_comp, h.comp])
  intro e
  have := h.finite
  obtain ⟨g, hg⟩ := (h.gk x.g).2 fun σ => congrArg Vx.g (e σ)
  refine ⟨x.map (fun _ => g) ⟨subspaceComap i, fun _ _ => Submodule.comap_mono⟩, Vx.ext hg
    ((Set.image_image _ _ _).trans (Set.EqOn.image_eq_self fun F hF => h.subsp fun σ => ?_))⟩
  have mem (σ : C) : subspaceBaseChange (gal L σ) F ∈ x.fl := (congrArg Vx.fl (e σ)).subset ⟨F, hF, rfl⟩
  obtain ⟨τ, hτ⟩ := Set.finite_univ.exists_maximalFor (fun σ : C => subspaceBaseChange (gal L σ) F) _ Set.univ_nonempty
  have := (subspaceBaseChange (gal L τ⁻¹)).mono ((x.chain.total (mem (τ * σ)) (mem τ)).elim id (hτ.2 trivial))
  simpa only [← subspaceBaseChange_comp, ← gal_mul, inv_mul_cancel_left, inv_mul_cancel, gal_one, subspaceBaseChange_id] using this

theorem hilbert90 (c : C → GeneralLinearOver L N) (co : ∀ σ τ, c (σ * τ) = c σ * generalLinearEmbeddingMap (gal L σ) (c τ)) : ∃ g, ∀ σ, generalLinearEmbeddingMap (gal L σ) g = g * c σ := by
  have := h.finite
  have := Fintype.ofFinite C
  obtain ⟨y, hy⟩ := exists_det (⊥ : Ideal L) (fun σ : C => (gal L σ).toMonoidHom) (fun σ τ e => h.faithful.1 fun y => sub_eq_zero.1 (e y)) c
  refine ⟨(GeneralLinearGroup.mkOfDetNeZero _ hy)⁻¹, fun σ => ?_⟩
  rw [map_inv, eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul]
  refine Units.ext (?_ : ∑ τ, _ = (c σ).val * (gal L σ).mapMatrix (∑ τ, _))
  rw [map_sum, Finset.mul_sum]
  refine (Fintype.sum_equiv (.mulLeft σ) _ _ fun τ => ?_).symm
  rw [map_mul, ← mul_assoc, Equiv.coe_mulLeft, co]
  exact congrArg₂ _ rfl (by simp [mul_smul])

variable [NumberField K]

theorem trace_mem [Fintype C] (x : Af L) : ∑ σ : C, finiteAdeleEmbeddingMap (gal L σ) x ∈ Set.range (finiteAdeleEmbeddingMap i) := by
  refine ArtinSoluble.Z.K.Ad.denseRange_algebraMap.induction_on x ((closed i).isClosed_range.preimage (by fun_prop)) fun y => ?_
  obtain ⟨z, hz⟩ := (h.range (∑ σ : C, σ • y)).2 fun τ => by
    simp only [Finset.smul_sum, ← mul_smul]; exact Fintype.sum_equiv (.mulLeft τ) _ _ fun _ => rfl
  exact ⟨algebraMap _ _ z, by simp [hz]⟩

theorem af (x : Af L) : x ∈ Set.range (finiteAdeleEmbeddingMap i) ↔ ∀ σ : C, finiteAdeleEmbeddingMap (gal L σ) x = x := by
  refine ⟨by rintro ⟨y, rfl⟩ σ; rw [← RingHom.comp_apply, ← finiteAdeleEmbeddingMap_comp, h.comp], fun e => ?_⟩
  have := h.finite
  have := Fintype.ofFinite C
  convert h.trace_mem (algebraMap L _ (Fintype.card C : L)⁻¹ * x) using 1
  simp only [map_mul, e, finiteAdeleEmbeddingMap_algebraMap, map_inv₀, map_natCast, ← Finset.sum_mul, ← map_sum]
  simp

theorem ga (x : GA L N) : x ∈ Set.range (adelicGeneralLinearMap i) ↔ ∀ σ : C, adelicGeneralLinearMap (gal L σ) x = x := gl_range (finiteAdeleEmbeddingMap_injective i) h.af x

theorem avg_mem [Fintype C] (a : GA L N) (y : Fin N → L) (k l : Fin N) : (a.val * avg C a y) k l ∈ Set.range (finiteAdeleEmbeddingMap i) := by
  convert h.trace_mem (a.val k l * algebraMap L _ (y l)) using 1
  simp only [avg, Finset.mul_sum, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Matrix.sum_apply, mul_diagonal, map_mul, finiteAdeleEmbeddingMap_algebraMap]
  rfl

theorem det_avg_mem [Fintype C] (a : GA L N) (y : Fin N → L) : (GeneralLinearGroup.det a).val * (avg C a y).det ∈ Set.range (finiteAdeleEmbeddingMap i) := by
  choose b hb using h.avg_mem a y
  exact ⟨det (.of b), ((finiteAdeleEmbeddingMap i).map_det _).trans ((congrArg det (Matrix.ext hb)).trans (det_mul _ _))⟩

theorem glue (a : GA L N) (H : Pl K → Mat L N N) (fix : ∀ v k l, (a.val * H v) k l ∈ Set.range (finiteAdeleEmbeddingMap i))
    (ne : ∀ w, 𝐯 w (H (below i w)).det ≠ 0)
    (ae : ∀ᶠ w in .cofinite, (∀ k l, 𝐯 w (H (below i w) k l) ≤ 1) ∧ 𝐯 w (H (below i w)).det = 1) :
    ∃ b, ∀ w k l, ev w ((a⁻¹ * adelicGeneralLinearMap i b).val k l) = ev w (H (below i w) k l) := by
  obtain ⟨x, hx⟩ : ∃ x : Mat L N N, ∀ w k l, ev w (x k l) = ev w (H (below i w) k l) :=
    ⟨.of fun k l => ⟨fun w => ev w (H (below i w) k l), ae.mono fun w h => h.1 k l⟩, fun _ _ _ => rfl⟩
  obtain ⟨x, rfl⟩ := (isUnit_iff_isUnit_det x).2 (isUnit_of_val (fun w => (val_det_congr (hx w)).trans_ne (ne w))
    (ae.mono fun w h => (val_det_congr (hx w)).trans h.2))
  have E w k l : ev w ((a * x).val k l) = ev w ((a.val * H (below i w)) k l) := by simp only [Units.val_mul, mul_apply, map_sum, map_mul, hx]
  obtain ⟨b, hb⟩ := (h.ga (a * x)).2 fun σ => GeneralLinearGroup.ext fun k l => ev_ext fun w => by
    rw [GeneralLinearGroup.map_apply, ev_finiteAdeleEmbeddingMap, E, ← ev_finiteAdeleEmbeddingMap, (h.af _).1 (fix _ k l), h.below_gal, E]
  exact ⟨b, by rwa [hb, inv_mul_cancel_left]⟩

theorem glue_on [Fintype C] {S : Set (Pl L)} (e : below i ⁻¹' T = S) (a : GA L N) (y : Pl K → Fin N → L)
    (ne : ∀ w ∈ S, 𝐯 w (avg C (part S a) (y (below i w))).det ≠ 0)
    (ae : ∀ᶠ w in .cofinite, w ∈ S → (∀ k l, 𝐯 w (avg C (part S a) (y (below i w)) k l) ≤ 1) ∧ 𝐯 w (avg C (part S a) (y (below i w))).det = 1) :
    open Classical in
    ∃ b : GA K N, ∀ w k l, ev w ((part S (a⁻¹ * adelicGeneralLinearMap i b)).val k l) = ev w ((if w ∈ S then avg C (part S a) (y (below i w)) else 1) k l) := by
  classical
  have mem w : below i w ∈ T ↔ w ∈ S := e ▸ Iff.rfl
  have P (x : GA L N) w k l : ev w ((part S x).val k l) = ev w ((if w ∈ S then x.val else 1) k l) := by
    by_cases hw : w ∈ S <;> simp [part, val_mix, ev_idem, hw]
  have off {w} (hw : w ∉ S) k l : ev w ((idem Sᶜ • (1 : Mat L N N)) k l) = ev w ((1 : Mat L N N) k l) := by simp [ev_idem, hw]
  obtain ⟨b, hb⟩ := h.glue (part S a) (fun v => if v ∈ T then avg C (part S a) (y v) else idem Sᶜ • 1)
    (fun v k l => by
      split_ifs
      · exact h.avg_mem _ _ k l
      refine ⟨idem Tᶜ * (1 : Mat K N N) k l, ev_ext fun w => ?_⟩
      rw [map_mul, map_idem, Set.preimage_compl, e]
      by_cases hw : w ∈ S <;> simp [P, ev_idem, hw, one_apply, apply_ite (ev w)])
    (fun w => by
      simp only [mem]
      split_ifs with hw
      exacts [ne w hw, by rw [val_det_congr (off hw)]; simp])
    (ae.mono fun w ae => by
      simp only [mem]
      split_ifs with hw
      exacts [ae hw, ⟨fun k l => by rw [val_eq, off hw, one_apply]; split_ifs <;> simp, by rw [val_det_congr (off hw)]; simp⟩])
  refine ⟨b, fun w k l => ?_⟩
  rw [P]
  split_ifs with hw
  · simpa only [← map_inv, mem, Units.val_mul, mul_apply, map_sum, map_mul, P, if_pos hw] using hb w k l
  · rfl

omit [NumberField K] in
theorem avg_part [Fintype C] {S : Set (Pl L)} (e : below i ⁻¹' T = S) (a : GA L N) (y : Fin N → L) (k l : Fin N) :
    avg C (part S a) y k l = ∑ σ : C, (part S (a⁻¹ * adelicGeneralLinearMap (gal L σ) a)).val k l * algebraMap L _ (σ • y l) := by
  have (σ : C) : adelicGeneralLinearMap (gal L σ) (part S a) = part S (adelicGeneralLinearMap (gal L σ) a) := by
    simp [part, adelicGeneralLinearMap_mix, ← e, Set.preimage_preimage, h.below_gal]
  simp only [avg, this, map_mul, map_inv, Matrix.sum_apply, mul_diagonal]

theorem lattice {S : Set (Pl L)} (e : below i ⁻¹' T = S) (u : IsUnram C S) {a : GA L N}
    (st : ∀ σ : C, part Sᶜ (a⁻¹ * adelicGeneralLinearMap (gal L σ) a) ∈ cong 1 L N) : ∃ b, part Sᶜ (a⁻¹ * adelicGeneralLinearMap i b) ∈ cong 1 L N := by
  have := h.finite
  have := Fintype.ofFinite C
  have e' : below i ⁻¹' Tᶜ = Sᶜ := congrArg (·ᶜ) e
  choose c _ hc using st
  let χ (σ : C) : 𝓞 L →+* integralFiniteAdeles₈ L := (((algebraMap L (Af L)).comp (algebraMap (𝓞 L) L)).codRestrict _ ArtinSoluble.Z.K.Ad.alg_mem).comp
    (RingOfIntegers.mapRingHom (gal L σ))
  have hχ σ y : (χ σ y).1 = algebraMap L _ (σ • (y : L)) := rfl
  let X (y : Fin N → 𝓞 L) := ∑ σ, (c σ).val * diagonal fun k => χ σ (y k)
  have hX y k l : avg C (part Sᶜ a) (fun k => (y k : 𝓞 L)) k l = (integralFiniteAdeles₈ L).subtype (X y k l) := by
    simp only [h.avg_part _ e', ← hc, X, Matrix.sum_apply, mul_diagonal, map_sum]; rfl
  have hdet y : (avg C (part Sᶜ a) fun k => (y k : 𝓞 L)).det = (X y).det.1 :=
    (congrArg det (Matrix.ext (hX y))).trans ((integralFiniteAdeles₈ L).subtype.map_det _).symm
  have one (w : Pl L) (hw : w ∉ S) : ∃ y, 𝐯 w (X y).det.1 = 1 := by
    let f : integralFiniteAdeles₈ L →+* w.adicCompletionIntegers L := (ev w).restrict _ _ fun x hx => hx w
    have hP (x : integralFiniteAdeles₈ L) : x ∈ (IsLocalRing.maximalIdeal _).comap f ↔ 𝐯 w x.1 < 1 := Valuation.mem_maximalIdeal_iff _ Valued.v
    obtain ⟨y, hy⟩ := exists_det ((IsLocalRing.maximalIdeal _).comap f) (fun σ => (χ σ).toMonoidHom)
      (fun σ τ H => mul_inv_eq_one.1 (u w hw _ fun x => by
        rw [← w.valuation_lt_one_iff_mem (K := L), ← ArtinSoluble.Z.K.Ad.val_alg]
        refine lt_of_eq_of_lt (congrArg _ ?_) ((hP _).1 (H (RingOfIntegers.mapRingHom (gal L τ⁻¹) x)))
        change algebraMap L _ ((σ * τ⁻¹) • (x : L) - x) = algebraMap L _ (σ • τ⁻¹ • (x : L)) - algebraMap L _ (τ • τ⁻¹ • (x : L))
        rw [map_sub, mul_smul, smul_inv_smul])) c
    exact ⟨y, eq_of_le_of_not_lt ((X y).det.2 w) (mt (hP _).2 hy)⟩
  choose! y hy using one
  choose up hup using exists_above i
  have all (w : Pl L) (hw : w ∉ S) : 𝐯 w (X (y (up (below i w)))).det.1 = 1 := by
    refine le_antisymm (Subtype.prop (p := (· ∈ integralFiniteAdeles₈ L)) _ w) ((hy w hw).ge.trans ?_)
    refine val_le_of_below (hdet _ ▸ h.det_avg_mem _ _) (hdet _ ▸ h.det_avg_mem _ _) (hup _) ?_
    rw [hy _ (by simpa [← e, hup] using hw)]
    exact (X _).det.2 _
  have int (y : Fin N → 𝓞 L) w k l : 𝐯 w (avg C (part Sᶜ a) (fun k => (y k : 𝓞 L)) k l) ≤ 1 := hX y k l ▸ (X y k l).2 w
  simp only [← hdet] at all
  obtain ⟨b, hb⟩ := h.glue_on _ e' a (fun v k => y (up v) k) (fun w hw => ne_zero_of_eq_one (all w hw))
    (.of_forall fun w hw => ⟨int _ w, all w hw⟩)
  have one (k l : Fin N) : (1 : Mat L N N) k l ∈ integralFiniteAdeles₈ L := by rw [one_apply]; split_ifs <;> simp
  refine ⟨b, mem_cong.2 ⟨fun w => ?_, fun k l => ⟨_, sub_mem (x := (part Sᶜ (a⁻¹ * adelicGeneralLinearMap i b)).val k l) (fun w => ?_) (one k l),
    by rw [Nat.cast_one, one_mul]; rfl⟩⟩⟩
  · rw [val_det_congr (hb w)]
    split_ifs with hw
    exacts [all w hw, by simp]
  · rw [val_eq, hb]
    split_ifs
    exacts [int _ w k l, one k l w]

theorem flag {S : Set (Pl L)} (e : below i ⁻¹' T = S) (fin : T.Finite) {a : GA L N}
    (st : ∀ σ : C, (part S (a⁻¹ * adelicGeneralLinearMap (gal L σ) a)).val.BlockTriangular id) : ∃ b, (part S (a⁻¹ * adelicGeneralLinearMap i b)).val.BlockTriangular id := by
  have := h.finite
  have := Fintype.ofFinite C
  have one (w : Pl L) : ∃ y, 𝐯 w (avg C (part S a) y).det ≠ 0 :=
    exists_det (𝐯 w).supp (fun σ : C => ((algebraMap L (Af L)).comp (gal L σ)).toMonoidHom) (fun σ τ H => h.faithful.1 fun y => by
      have : 𝐯 w (algebraMap L _ (σ • y) - algebraMap L _ (τ • y)) = 0 := H y
      rwa [← map_sub, ArtinSoluble.Z.K.Ad.val_alg, map_eq_zero, sub_eq_zero] at this) _
  choose y hy using one
  choose up hup using exists_above i
  obtain ⟨b, hb⟩ := h.glue_on _ e a (y ∘ up)
    (fun w _ z => hy (up (below i w)) (by
      simpa using val_le_of_below (y := 0) (h.det_avg_mem _ _) ⟨0, by simp⟩ (hup _).symm (z.trans_le zero_le)))
    (((tendsto_below i).eventually fin.eventually_cofinite_notMem).mono fun w n hw => (n (e.superset hw)).elim)
  refine ⟨b, fun k l lt => ev_ext fun w => (hb w k l).trans (congrArg _ ?_)⟩
  split_ifs
  · rw [h.avg_part _ e]; exact Finset.sum_eq_zero fun σ _ => by rw [st σ lt, zero_mul]
  · exact one_apply_ne lt.ne'

end ArtinAllFields.Cx.IsFixed
