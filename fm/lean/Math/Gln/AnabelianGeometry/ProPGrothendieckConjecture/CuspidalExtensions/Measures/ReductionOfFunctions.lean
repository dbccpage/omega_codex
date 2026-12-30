import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

def w0_red (s : X → ℤ_[p]) (hs : Continuous s) (j : ℕ) : LocallyConstant X (ZMod (p ^ j)) :=
  ⟨fun t => PadicInt.toZModPow j (s t), (isLocallyConstant_toZModPow₉ j).comp_continuous hs⟩

omit [CompactSpace X] in
theorem w0_int (μ : TestFunctionFunctional p X) (hμ : IsPadicMeasure₂ μ) (s : X → ℤ_[p]) (hs : Continuous s) :
    ∃ y : ℤ_[p], ∀ j, PadicInt.toZModPow j y = μ j (w0_red s hs j) :=
  exists_padicInt_of_compatible_residues₂ _ fun k _ hk => (hμ.2 _ _ (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))).toAddMonoidHom _ _
    fun t => (PadicInt.cast_toZModPow _ _ hk (s t)).symm).symm

def w0_st (f : X → ℕ) (hf : IsLocallyConstant f) : OpenSubgroup G where
  carrier := {x | ∀ t, f (x • t) = f t}
  mul_mem' := fun {a b} ha hb t => by rw [mul_smul, ha, hb]
  one_mem' := fun t => by rw [one_smul]
  inv_mem' := fun {a} ha t => by rw [← ha, smul_inv_smul]
  isOpen' := by
    have h1 : IsLocallyConstant fun z : G × X => (f (z.1 • z.2), f z.2) :=
      (hf.comp_continuous continuous_smul).prodMk (hf.comp_continuous continuous_snd)
    have h2 := isClosedMap_fst_of_compactSpace (X := G) (Y := X) _ (h1 {q | q.1 = q.2}).isClosed_compl
    rw [← isClosed_compl_iff]
    convert h2 using 1
    ext x
    simp

omit [CompactSpace X] in
theorem w0_lift {l : ℕ} (Φ : LocallyConstant X (ZMod (p ^ l))) (o : X → ℤ_[p]ˣ) (ho : Continuous o) :
    ∃ (f : X → ℕ) (_ : IsLocallyConstant f) (hs : Continuous fun t => (f t : ℤ_[p]) * o t), w0_red _ hs l = Φ ∧
      ∀ t t', Φ t * PadicInt.toZModPow l ((o t)⁻¹ : ℤ_[p]ˣ) = Φ t' * PadicInt.toZModPow l ((o t')⁻¹ : ℤ_[p]ˣ) → f t = f t' := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 : IsLocallyConstant fun t => (Φ t * PadicInt.toZModPow l ((o t)⁻¹ : ℤ_[p]ˣ)).val :=
    (Φ.isLocallyConstant.mul ((isLocallyConstant_toZModPow₉ l).comp_continuous (Units.continuous_val.comp ho.inv))).comp ZMod.val
  refine ⟨_, h1, ((h1.comp (Nat.cast : ℕ → ℤ_[p])).continuous).mul (Units.continuous_val.comp ho), ?_, fun t t' h => by simp only [h]⟩
  ext t
  change PadicInt.toZModPow l _ = _
  rw [map_mul, map_natCast, ZMod.natCast_zmod_val, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]

omit [Pf G] in
theorem w0_fix {χ : G →* ℤ_[p]ˣ} {W : Type} {J : W → Subgroup G} {e : ℕ} {m : G → TestFunctionFunctional p X} (hA : ArithmeticCharacterCondition χ J)
    (hC : IsTwistedMeasureCocycle (fun x => (χ x : ℤ_[p]) ^ e) (fun x => (x • ·)) m)
    (hw : ∀ w, ∃ a, IsPadicMeasure₂ a ∧ ∀ x ∈ J w, Bd ((χ x : ℤ_[p]) ^ e) (x • ·) (m x) a)
    (ω : X → ℤ_[p]ˣ) (hω : Continuous ω) (hx : ∀ (x : G) t, ω (x • t) = χ x * ω t)
    {l : ℕ} (Φ : LocallyConstant X (ZMod (p ^ l))) (c : G) (hc : χ c = 1) (hΦ : ∀ t, Φ (c • t) = Φ t) : m c l Φ = 0 := by
  obtain ⟨f, hf, hs, h1, h2⟩ := w0_lift Φ (fun t => (ω t ^ e)⁻¹) (hω.pow e).inv
  have hT : ∀ x : w0_st (G := G) f hf, ∀ j, IsScaledPullback ((χ x.1 : ℤ_[p]) ^ e) (x.1 • ·) (w0_red _ hs j) (w0_red _ hs j) := by
    intro x j t
    change PadicInt.toZModPow j _ = _ * PadicInt.toZModPow j _
    rw [← map_mul]
    congr 1
    simp only [x.2 t, hx, mul_pow, mul_inv, Units.val_mul]
    rw [mul_left_comm, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
  choose y hy using fun x => w0_int (m x) (hC.1 x) _ hs
  let ψ : w0_st (G := G) f hf →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun x => ofAdd (y x.1)) fun a b => by
    rw [← ofAdd_add]
    congr 1
    refine PadicInt.ext_of_toZModPow.1 fun j => ?_
    rw [map_add, hy, hy, hy]
    exact hC.2.2 _ _ _ _ _ (hT a j)
  have hyc : Continuous y := continuous_of_isLocallyConstant_toZModPow₂ _ fun j => by simp only [hy]; exact hC.2.1 _ _
  have h3 := hA.2.2 _ ψ (continuous_ofAdd.comp (hyc.comp continuous_subtype_val)) fun w g hg => by
    obtain ⟨a, -, ha⟩ := hw w
    change ofAdd (y g.1) = ofAdd 0
    congr 1
    refine PadicInt.ext_of_toZModPow.1 fun j => ?_
    rw [hy, ha _ hg j _ _ (hT g j), sub_self, map_zero]
  have h4 : y c = 0 := DFunLike.congr_fun h3 ⟨c, fun t => h2 _ _ (by rw [hΦ, hx, hc, one_mul])⟩
  rw [← h1, ← hy, h4, map_zero]

theorem W0_of : ProfiniteActionLemma3 → W0 := by
  intro hOW p _ G X _ _ _ _ _ _ _ _ _ χ W J w₀ e m hA hF hC hw h0 x k φ
  obtain ⟨ω, hω, hx⟩ := hOW p G X χ hA.1 hF
  obtain ⟨f, hf, hs, h1, -⟩ := w0_lift φ (fun t => ω t * (ω t ^ e)⁻¹) (hω.mul (hω.pow e).inv)
  obtain ⟨u, hu, hu'⟩ := hA.2.1 w₀
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (w0_st (G := G) f hf).isOpen (one_mem _)
  have hfin : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have hr := N.toSubgroup.pow_index_mem u
  have hi : N.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hv := (J w₀).pow_mem hu N.toSubgroup.index
  have hne : (χ (u ^ N.toSubgroup.index) : ℤ_[p]) ≠ 1 := fun h =>
    hu' (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero hi, by rw [← map_pow]; exact Units.ext h⟩)
  generalize u ^ N.toSubgroup.index = v at hr hv hne
  have hT : ∀ z ∈ N.toSubgroup, ∀ j, IsScaledPullback ((χ z : ℤ_[p]) ^ e) (z • ·) (w0_red _ hs j)
      ((w0_red _ hs j).map (AddMonoidHom.mulLeft (PadicInt.toZModPow j (χ z : ℤ_[p])))) := by
    intro z hz j t
    change _ * PadicInt.toZModPow j _ = _ * PadicInt.toZModPow j _
    rw [← map_mul, ← map_mul]
    congr 1
    have : f (z • t) = f t := hN hz t
    have h5 : ((χ z : ℤ_[p]) ^ e) * ((χ z ^ e)⁻¹ : ℤ_[p]ˣ) = 1 := by rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
    simp only [this, hx, mul_pow, mul_inv, Units.val_mul]
    linear_combination (-(χ z : ℤ_[p]) * f t * ω t * ((ω t ^ e)⁻¹ : ℤ_[p]ˣ)) * h5
  obtain ⟨y, hy⟩ := w0_int (m x) (hC.1 x) _ hs
  have hc : x * v * x⁻¹ * v⁻¹ ∈ N.toSubgroup := mul_mem (N.isNormal'.conj_mem _ hr x) (inv_mem hr)
  have hc1 : χ (x * v * x⁻¹ * v⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    rw [mul_comm (χ x), mul_inv_cancel_right, mul_inv_cancel]
  have key : y = χ v * y := by
    refine PadicInt.ext_of_toZModPow.1 fun j => ?_
    have hi : ∀ t, w0_red _ hs j ((x * v * x⁻¹ * v⁻¹) • t) = w0_red _ hs j t := fun t => by
      simpa [hc1] using (hT _ hc j t).symm
    have a1 := hC.2.2 x v j (w0_red _ hs j) (((w0_red _ hs j).comap ⟨(x • ·), continuous_const_smul x⟩).map
      fun r => PadicInt.toZModPow j ((χ x : ℤ_[p]) ^ e) * r) fun _ => rfl
    have a2 := hC.2.2 (x * v * x⁻¹ * v⁻¹) (v * x) j (w0_red _ hs j) (w0_red _ hs j) fun t => by
      simp only [hc1, hi, Units.val_one, one_pow, map_one, one_mul]
    rw [w0_fix hA hC hw ω hω hx _ _ hc1 hi, hC.2.2 v x j _ _ (hT v hr j), h0 v hv,
      (hC.1 x).2 _ _ (AddMonoidHom.mulLeft (PadicInt.toZModPow j (χ v : ℤ_[p]))) (w0_red _ hs j) ((w0_red _ hs j).map (AddMonoidHom.mulLeft (PadicInt.toZModPow j (χ v : ℤ_[p])))) fun _ => rfl, show x * v * x⁻¹ * v⁻¹ * (v * x) = x * v by group, a1, h0 v hv] at a2
    rw [map_mul, hy]
    simpa using a2
  have : y = 0 := by
    by_contra h
    exact hne (mul_right_cancel₀ h (key.symm.trans (one_mul y).symm))
  rw [← h1, ← hy, this, map_zero]
end ProPGrothendieck.CuspidalExtension
