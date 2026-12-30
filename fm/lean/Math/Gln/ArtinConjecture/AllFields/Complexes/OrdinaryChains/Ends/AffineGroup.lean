import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.CellTrace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
noncomputable section
open scoped Classical
open Matrix Function Topology
namespace ArtinAllFields.Cx.EndMap
open Ch Lc Blk End
variable {p n N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S T : Set (Pl K)) (b : Bool)

variable (n K) in
def lq : par (endSub n K b) →* LeviBlockGroup n K := .mk' (fun γ => (split b γ.1).2) fun γ δ => split_mul_snd γ.2 δ.2

theorem lq_apply (γ) : lq n K b γ = (split b γ.1).2 := rfl

theorem lq_surjective : Surjective (lq n K b) := fun m => ⟨⟨_, levi_mem_par b m⟩, by simp [lq_apply]⟩

def em : LeviBlockGroup n K →* LeviBlockGroup n (Af K) := X.emb.prodMap X.emb

variable (R) in
def wtHom : LeviBlockGroup n (Af K) →* R := (Units.coeHom R).comp <|
  (eps p (if b then X.P ∪ Sᶜ else X.P) R).comp (X.cls.comp (.snd _ _) ^ n / X.cls.comp (.fst _ _))

theorem wtHom_apply (m : LeviBlockGroup n (Af K)) : wtHom R X S b m = X.cellWt R S b m := rfl

def diagonalOnPlaces : (Fin n → K) →+ supportedOnPlaces (Fin n) T := (toSupportedOnPlaces _).toAddMonoidHom.comp ArtinSoluble.Z.K.Ad.diag

def aff (γ : par (endSub n K b)) (w : supportedOnPlaces (Fin n) T) : supportedOnPlaces (Fin n) T := toSupportedOnPlaces _ (split b (rat γ.1 * rad b w.1)).1

theorem aff_eq (γ : par (endSub n K b)) (w) : aff T b γ w = diagonalOnPlaces T (split b γ.1).1 + rat (ad b (lq n K b γ)) • w := by
  conv_lhs => rw [aff, ← split_spec γ.2, split_rat, map_add, toSupportedOnPlaces_mulVec, toPl_val_eq_self]
  rfl

theorem aff_one (w : supportedOnPlaces (Fin n) T) : aff T b 1 w = w := by simp [aff]

theorem aff_mul (γ δ : par (endSub n K b)) (w) : aff T b (γ * δ) w = aff T b γ (aff T b δ w) := by
  simp only [aff_eq, map_mul, mul_smul, smul_add, ← add_assoc]
  conv_lhs => rw [Subgroup.coe_mul, ← split_spec γ.2, ← split_spec δ.2, par_mul, split_eq, map_add]
  rw [add_left_inj, add_right_inj]
  exact .trans (congrArg (toSupportedOnPlaces _) (funext (RingHom.map_mulVec (algebraMap K (Af K)) _ _))) (toSupportedOnPlaces_mulVec (rat (ad b (lq n K b γ))) _)

theorem continuous_aff (γ : par (endSub n K b)) : Continuous (aff T b γ) := by
  rw [funext (aff_eq T b γ)]; exact continuous_const.add (continuous_const_smul _)

theorem emb_cell (γ : par (endSub n K b)) (w m) :
    X.emb γ.1 * X.cell b w m = X.cell b (split b (rat γ.1 * rad b w)).1 (em X (lq n K b γ) * m) := by
  rw [← split_spec γ.2, emb_mul_cell, split_rat]; rfl

def radKer : Multiplicative (Fin n → K) ≃* (lq n K b).ker where
  toFun w := ⟨⟨rad b w.toAdd, rad_mem_par b _⟩, by simp [lq_apply]⟩
  invFun γ := .ofAdd (split b γ.1.1).1
  left_inv w := by simp
  right_inv γ := Subtype.ext <| Subtype.ext <| by
    have := split_spec γ.1.2
    rwa [← lq_apply, γ.2, map_one, mul_one] at this
  map_mul' _ _ := Subtype.ext (Subtype.ext (rad_add b _ _))

instance : IsMulCommutative (lq n K b).ker := ⟨⟨(radKer b).surjective.forall₂.2 fun x y => by rw [← map_mul, ← map_mul, mul_comm]⟩⟩

theorem isDense : IsDense p fun γ : (lq n K b).ker => diagonalOnPlaces T ((radKer b).symm γ).toAdd := by
  refine ⟨?_, fun _ _ => by rw [map_mul, toAdd_mul, map_add], Dense.mono ?_ denseRange_toPl_algebraMap⟩
  · have : Bijective fun w : Fin n → K => p • w := by
      simpa only [Nat.cast_smul_eq_nsmul] using (NeZero.ne (p : K)).isUnit.smul_bijective (β := Fin n → K)
    have : Bijective fun w : Multiplicative (Fin n → K) => w ^ p := this
    simpa only [comp_def, map_pow, MulEquiv.apply_symm_apply] using ((radKer b).bijective.comp this).comp (radKer b).symm.bijective
  · rintro _ ⟨w, rfl⟩
    exact ⟨radKer b (.ofAdd w), by simp only [MulEquiv.symm_apply_apply]; rfl⟩

def lat (m : LeviBlockGroup n (Af K)) : AddSubgroup (Fin n → Af K) := Subgroup.toAddSubgroup' <|
  ((cong p K _).map (part Sᶜ)).comap (((MulAut.conj (levi m)).symm.toMonoidHom.comp X.nat).comp (.mk' (fun w => rad b w.toAdd) fun _ _ => rad_add b _ _))

variable {X S b} {m m' : LeviBlockGroup n (Af K)} {w w' : Fin n → Af K}

theorem mem_lat : w ∈ lat X S b m ↔ ∃ u ∈ cong p K _, part Sᶜ u = (levi m)⁻¹ * X.nat (rad b w) * levi m := Iff.rfl

theorem mem_lat_cell (w') : w ∈ lat X S b m ↔ ∃ u ∈ cong p K _, X.cell b (w' + w) m = X.cell b w' m * part Sᶜ u := by
  simp only [mem_lat, Side.cell, rad_add, map_mul, mul_assoc, mul_right_inj, eq_inv_mul_iff_mul_eq, eq_comm (a := levi m * _)]

theorem lat_tame (h : w ∈ lat X S b m) {T} (le : T ⊆ S) : idem T • w = 0 := by
  obtain ⟨u, -, e⟩ := mem_lat.1 h
  have := congrArg (part T) e
  rw [part_part, ← Set.diff_eq, Set.diff_eq_empty.2 le, part_empty, map_mul, map_mul, map_inv, mul_assoc, eq_inv_mul_iff_mul_eq, mul_one,
    right_eq_mul, ← X.nat_part, part_rad] at this
  refine rad_injective b ?_
  rw [← X.nat_nat (rad b _), this, map_one, rad_zero]

theorem lat_bdd : ∃ C, IsCompact C ∧ (lat X S b m : Set (Fin n → Af K)) ⊆ C := by
  obtain ⟨C, _, hC, -, h⟩ := par_proper b ((isCompact_cong (p := p) (K := K) (N := n + 1)).image
    ((continuous_nat X).comp' (((continuous_part Sᶜ).const_mul (levi m)).mul_const (levi m)⁻¹)))
  refine ⟨C, hC, fun w hw => (h w 1 ?_).1⟩
  obtain ⟨u, hu, e⟩ := mem_lat.1 hw
  exact ⟨u, hu, by simp only [e, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, map_one, mul_one, X.nat_nat]⟩

theorem lat_mul (γ : LeviBlockGroup n K) (h : w ∈ lat X S b m) : (rat (ad b γ)).val *ᵥ w ∈ lat X S b (em X γ * m) := by
  obtain ⟨u, hu, e⟩ := (mem_lat_cell 0).1 h
  have := congrArg (X.emb (rad b 0 * levi γ) * ·) e
  simp only [← mul_assoc, emb_mul_cell, mulVec_add, ← add_assoc] at this
  exact (mem_lat_cell _).2 ⟨u, hu, this⟩

theorem levi_mem (h : m.1 ∈ cong p K n) (h' : m.2 ∈ cong p K 1) : levi m ∈ cong p K _ := by
  rw [mem_cong] at h h' ⊢
  rw [← map_inv]
  constructor <;> intro i j <;> cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [Matrix.sub_apply, levi_cc, levi_cl, levi_lc, levi_last_last, zero_mem]
  · exact h'.1 0 0
  · exact h.1 _ _
  · simpa using h'.2 0 0
  · simp [(Fin.castSucc_lt_last _).ne']
  · simp
  · rename_i i j; simpa [Matrix.one_apply] using h.2 i j

variable (p S) in
def latOf (a : GA K N) : GA K N ⧸ cong p K N := part Sᶜ a

theorem lat_le (h : latOf p S m.1 = latOf p S m'.1) (h' : latOf p S m.2 = latOf p S m'.2) : lat X S b m ≤ lat X S b m' := fun w hw => by
  obtain ⟨u, hu, e⟩ := mem_lat.1 hw
  obtain ⟨x, rfl⟩ := mul_left_surjective m m'
  simp only [latOf, QuotientGroup.eq, Prod.fst_mul, Prod.snd_mul, map_mul, inv_mul_cancel_left] at h h'
  have k : part Sᶜ (levi x) ∈ cong p K _ := by rw [part_levi]; exact levi_mem h h'
  refine mem_lat.2 ⟨_, mul_mem (mul_mem (inv_mem k) hu) k, .trans (b := (levi x)⁻¹ * part Sᶜ u * levi x) ?_ ?_⟩
  · exact ga_ext fun v => by by_cases hv : v ∈ S <;> simp [hv]
  · simp only [e, map_mul, _root_.mul_inv_rev, mul_assoc]

omit [Algebra ℤ_[p] R] in
theorem coef_split {π : Submodule R (GA K N → W)} {f} (h : f ∈ coef S (cong p K N) π) :
    ∃ (t : Finset (GA K N ⧸ cong p K N)) (e : _ → GA K N → W), f = ∑ c ∈ t, e c ∧ ∀ c, e c ∈ coef S (cong p K N) π ∧ ∀ a, e c a ≠ 0 → latOf p S a = c := by
  obtain ⟨t, ht⟩ := coef_finite h (isOpen_cong (p := p))
  refine ⟨t.image QuotientGroup.mk, fun c a => if latOf p S a = c then f a else 0, funext fun a => ?_, fun c => ⟨?_, by simp +contextual⟩⟩
  · rw [Finset.sum_apply, Finset.sum_ite_eq, left_eq_ite_iff]
    exact not_imp_comm.1 fun ne => Finset.mem_image.2 ((ht a ne).imp fun x hx => ⟨hx.1, QuotientGroup.eq.2 hx.2⟩)
  refine coef_pointwise h (fun a x => if latOf p S a = c then x else 0) (by simp) (fun u hu a => ?_) ?_ fun x g hg => ?_
  · have : latOf p S (a * part Sᶜ u) = latOf p S a := by
      rw [latOf, map_mul]; exact QuotientGroup.mk_mul_of_mem _ (part_mem_cong _ (part_mem_cong _ hu))
    simp only [this]
  · have := QuotientGroup.discreteTopology (isOpen_cong (p := p) (K := K) (N := N))
    filter_upwards [((stabilizer_isOpen (GA K N) c).preimage (continuous_part Sᶜ)).mem_nhds (x := 1) (by simp)] with x (hx : part Sᶜ x • c = c) a
    have : latOf p S (x * a) = c ↔ latOf p S a = c := by
      rw [← smul_left_cancel_iff (part Sᶜ x) (x := latOf p S a), hx, latOf, map_mul]; rfl
    simp only [this]
  · have this (a) : latOf p S (x * part S a) = latOf p S x := by simp [latOf, part_part]
    simp only [this]
    split_ifs
    exacts [hg, π.zero_mem]
end ArtinAllFields.Cx.EndMap
