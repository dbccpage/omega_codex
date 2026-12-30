import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.TwistedCuspForm
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

def DetFamily : Fam ka K k →* (P ka K → Kˣ) where
  toFun g V := Matrix.GeneralLinearGroup.det (g V)
  map_one' := by funext V; simp
  map_mul' g h := by funext V; simp

theorem detFamily_mem_ideles {g : Fam ka K k} (hg : IsAdelicFamily g) : DetFamily g ∈ FunctionFieldLFunctionRoots.Ide ka K :=
  Set.Finite.subset hg fun _ hV H => hV (valuation_det_eq_one_of_mem_Kx H)

def CharacterOfDet (χ : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ) (g : Fam ka K k) : Om :=
  if h : DetFamily g ∈ FunctionFieldLFunctionRoots.Ide ka K then (χ ⟨_, h⟩ : Om) else 0

theorem characterOfDet_eq_mul_of_detFamily_eq (χ : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ) {g h : Fam ka K k} (hg : IsAdelicFamily g) (x : FunctionFieldLFunctionRoots.Ide ka K) (e : DetFamily h = x.1 * DetFamily g) :
    CharacterOfDet χ h = χ x * CharacterOfDet χ g := by
  have hh : DetFamily h ∈ FunctionFieldLFunctionRoots.Ide ka K := e ▸ mul_mem x.2 (detFamily_mem_ideles hg)
  unfold CharacterOfDet
  rw [dif_pos hh, dif_pos (detFamily_mem_ideles hg), ← Units.val_mul, ← map_mul]
  congr 2
  exact Subtype.ext e

theorem isCuspForm_twist_character {N₀ N : B.HDiv ka K} {φ : Fam ka K k → Om} {χ : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ} (hφ : IsFiniteOrderCuspForm N₀ φ) (hN : 0 ≤ N)
    (hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K k)) (hR : IsRayClassHom N χ) (ho : IsOfFinOrder χ) : IsFiniteOrderCuspForm (N₀ + N) fun g => CharacterOfDet χ g * φ g := by
  refine isFiniteOrderCuspForm_twist hφ hN (fun g hg γ => ?_) (fun g h hg hh => ?_) ?_ fun n g hn => ?_
  · rw [characterOfDet_eq_mul_of_detFamily_eq χ hg ⟨_, detFamily_mem_ideles (hc γ)⟩ (map_mul _ _ _), hR.1 _ ⟨Matrix.GeneralLinearGroup.det γ, fun _ => rfl⟩]
    simp
  · rw [characterOfDet_eq_mul_of_detFamily_eq χ hg ⟨_, detFamily_mem_ideles (ad_of_forall_mem_Kx fun V => (hh V).1)⟩ ((map_mul _ _ _).trans (mul_comm _ _)),
      hR.2 _ (fun V => valuation_det_eq_one_of_mem_Kx (hh V).1) fun V t ht => by
        rw [Finsupp.neg_apply, neg_neg]; exact valuation_det_sub_one_le_of_cong (hh V) t ht]
    simp
  · obtain ⟨M, hM, e⟩ := isOfFinOrder_iff_pow_eq_one.1 ho
    refine ⟨M, hM, fun g z hg hz => ?_⟩
    rw [characterOfDet_eq_mul_of_detFamily_eq χ hg (⟨_, detFamily_mem_ideles hz⟩ ^ M) (by rw [map_mul, map_pow]; rfl), map_pow, ← MonoidHom.pow_apply, e]
    simp
  · have : DetFamily n = 1 := funext fun V => Units.ext (hn V)
    have e : DetFamily (n * g) = DetFamily g := by rw [map_mul, this, one_mul]
    unfold CharacterOfDet
    rw [e]

theorem character_eq_one_of_ry {N : B.HDiv ka K} {χ : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ} (hR : IsRayClassHom N χ) (x : FunctionFieldLFunctionRoots.Ide ka K) (h1 : ∀ v : P ka K, v.1.valuation (x.1 v : K) = 1)
    (h2 : ∀ v, N v ≠ 0 → x.1 v = 1) : χ x = 1 := by
  refine hR.2 x h1 fun v t _ => ?_
  by_cases h : N v = 0
  · rw [Finsupp.neg_apply, h]
    simp only [neg_zero, zpow_zero]
    exact Valuation.map_sub_le _ (h1 v).le (map_one _).le
  · simp [h2 v h]

theorem eigAt_characterOfDet_mul {N : B.HDiv ka K} {φ : Fam ka K k → Om} {χ : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ} {pi : P ka K → Kˣ} (hR : IsRayClassHom N χ) {V : P ka K}
    (hp : B.IsUnif V (pi V : K)) (hV : N V = 0) {sq : Om} {A : Multiset Om} (h : EigAt sq φ V A) :
    EigAt sq (fun g => CharacterOfDet χ g * φ g) V (A.map ((χ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : Om) * ·)) := by
  refine ⟨by rw [Multiset.card_map, h.1], fun n t ht g hg => ?_⟩
  have key : ∀ c : GL (Fin k) K, V.1.valuation c.val.det = V.1.valuation t ^ n →
      CharacterOfDet χ (g * Pi.mulSingle V c) = (χ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : Om) ^ n * CharacterOfDet χ g := by
    intro c hc
    have ha : IsAdelicFamily (Pi.mulSingle V c : Fam ka K k) := (Set.finite_singleton V).subset fun W hW => by
      by_contra H
      exact hW (by rw [Pi.mulSingle_eq_of_ne H]; exact one_mem _)
    rw [characterOfDet_eq_mul_of_detFamily_eq χ hg ⟨_, detFamily_mem_ideles ha⟩ ((map_mul _ _ _).trans (mul_comm _ _)), ← Units.val_pow_eq_pow_val, ← map_pow]
    congr 2
    rw [← div_eq_one, ← map_div]
    have off : ∀ v, v ≠ V → ((⟨_, detFamily_mem_ideles ha⟩ / FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1) ^ n : FunctionFieldLFunctionRoots.Ide ka K)).1 v = 1 := fun v hv => by
      simp [DetFamily, FunctionFieldLFunctionRoots.piE, hv]
    refine character_eq_one_of_ry hR _ (fun v => ?_) fun v hv => off v (by rintro rfl; exact hv hV)
    by_cases hv : v = V
    · subst hv
      have : v.1.valuation t = v.1.valuation (pi v : K) := le_antisymm (hp.2 _ ht.1) (ht.2 _ hp.1)
      simp [DetFamily, FunctionFieldLFunctionRoots.piE, hc, this]
    · rw [off v hv]; simp
  have := h.2 n t ht g hg
  rw [hC_map_mul]
  calc _ = _ := ?_
    _ = ((χ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : Om) ^ n * CharacterOfDet χ g) * _ := congrArg _ this
    _ = _ := by ring
  rw [mul_finsum]
  refine finsum_congr fun c => ?_
  rw [finsum_eq_if, finsum_eq_if]
  split_ifs with hc
  · exact congrArg (· * _) (key _ hc.2)
  · simp

theorem isDeg_eq_of_valuation_det_eq {g h : Fam ka K k} (e : ∀ V : P ka K, V.1.valuation (h V).val.det = V.1.valuation (g V).val.det) : IsDeg h = IsDeg g := by
  funext d
  simp only [IsDeg, e]

theorem isDeg_mul_of_mem_Kx (g : Fam ka K k) {h : Fam ka K k} (hh : ∀ V, h V ∈ Kx k V) : IsDeg (g * h) = IsDeg g :=
  isDeg_eq_of_valuation_det_eq fun V => by rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, map_mul, valuation_det_eq_one_of_mem_Kx (hh V), mul_one]

theorem isCuspForm_twist_degree {N₀ : B.HDiv ka K} {φ : Fam ka K k → Om} {c : Om} (hφ : IsFiniteOrderCuspForm N₀ φ) (ho : ∃ M : ℕ, 1 ≤ M ∧ c ^ M = 1)
    (g1 : ∀ g h : Fam ka K k, IsAdelicFamily g → IsAdelicFamily h → IsAdelicFamily (g * h⁻¹) ∧ (∃! d, IsDeg g d) ∧ ∀ d e, IsDeg g d → IsDeg h e → IsDeg (g * h⁻¹) (d - e))
    (g2 : ∀ γ, IsAdelicFamily (cst γ : Fam ka K k) ∧ IsDeg (cst γ : Fam ka K k) 0) : IsFiniteOrderCuspForm N₀ fun g => c ^ dg g * φ g := by
  have sp : ∀ g : Fam ka K k, IsAdelicFamily g → IsDeg g (dg g) := fun g hg => epsilon_spec (g1 g g hg hg).2.1.exists
  have un : ∀ g : Fam ka K k, IsAdelicFamily g → ∀ d, IsDeg g d → dg g = d := fun g hg d hd => (g1 g g hg hg).2.1.unique (sp g hg) hd
  have ad : ∀ g h : Fam ka K k, IsAdelicFamily g → IsAdelicFamily h → dg (g * h) = dg g + dg h := fun g h hg hh => by
    have := (g1 _ h (adelic_mul hg hh) hh).2.2 _ _ (sp _ (adelic_mul hg hh)) (sp h hh)
    rw [mul_inv_cancel_right] at this
    rw [un g hg _ this]; ring
  obtain ⟨M, hM, e⟩ := ho
  have c0 : c ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at e; exact zero_ne_one e
  have := isFiniteOrderCuspForm_twist (N := 0) (ω := fun g => c ^ dg g) hφ le_rfl (fun g hg γ => ?_) (fun g h hg hh => ?_) ⟨M, hM, fun g z hg hz => ?_⟩ fun n g hn => ?_
  · rwa [add_zero] at this
  · simp only [ad _ _ (g2 γ).1 hg, un _ (g2 γ).1 _ (g2 γ).2, zero_add]
  · simp only [dg, isDeg_mul_of_mem_Kx g fun V => (hh V).1]
  · have : ∀ n : ℕ, dg (z ^ n * g) = n * dg z + dg g := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, ad _ _ hz (adelic_mul (adelic_pow hz n) hg), ih]; push_cast; ring
    simp only [this, zpow_add₀ c0, zpow_mul, zpow_natCast, e, one_zpow, one_mul]
  · have : IsDeg (n * g) = IsDeg g := isDeg_eq_of_valuation_det_eq fun V => by rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, hn V, one_mul]
    simp only [dg, this]

open Pointwise in
theorem eigenvalue_eq_one_of_ms_ne_zero (hM : DoubleCosetMass.M0) {G : Type} [Group G] [CharZero Om] (Γ J : Subgroup G) (f : G → Om) (y : G) (a : Om) (hi : DoubleCosetMass.IsBiInvariant₂ Γ J f)
    (hf : ∀ g, f g ≠ 0 → Finite (DoubleCosetMass.DoubleCosetStabilizer Γ J g)) (hJ : MulAut.conj y • J = J) (e : ∀ g, f (g * y) = a * f g) (h0 : DoubleCosetMass.ms Γ J f ≠ 0) : a = 1 := by
  have hs : DoubleCosetMass.HasFiniteDoubleCosetSupport Γ J f := by
    refine ⟨hi, ?_, hf⟩
    by_contra H
    refine h0 (finsum_of_infinite_support (Set.Infinite.mono (fun c hc => ?_) H))
    have := hf _ hc
    have : Nonempty (DoubleCosetMass.DoubleCosetStabilizer Γ J (Quot.out c)) := ⟨⟨1, by simp⟩⟩
    exact div_ne_zero hc (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨-, -, h1, h2⟩ := hM G Om Γ J f f hs
  have h3 := (h2 1 y).2
  have : (fun g => f (1⁻¹ * g * y)) = a • f := funext fun g => by simp [e]
  rw [map_one, one_smul, hJ, this, h1] at h3
  exact mul_right_cancel₀ h0 (h3.trans (one_mul _).symm)
end PadicSections.G.FunctionFieldLanglands.B2
