import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Twists
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.GramDeterminant
namespace ArtinSoluble.R.Nine
open Polynomial

variable {p : ℕ} [Fact p.Prime] (D : Setting p)

theorem mem_closure_frob {S : Set (Place p)} (hS : IsLevel D.K S) {g : D.GK} (hg : eps p g = 1) :
    g ∈ closure {φ : D.GK | ∃ w ∉ S, D.Good w ∧ w.IsDeep D.K ∧ w.IsFrob D.K φ} := by
  rw [mem_closure_iff]
  rintro _ ⟨O, hO, rfl⟩ hgO
  have nb : ∀ (O : Set (𝔾 p)) (g), IsOpen O → g ∈ O → ∃ U : LimitField p, ∀ x ∈ U, g * x ∈ O := fun O g hO hg => by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hO.preimage (continuous_const_mul g)) (by simpa)
    exact ⟨U.toOpenSubgroup, fun x hx => hU hx⟩
  obtain ⟨U, hU⟩ := nb O g hO hgO
  obtain ⟨x, hxU, hx1, hxe, hx⟩ := D.exists_goodElt g.2 U
  obtain ⟨V, hV⟩ := nb _ (g * x) (hO.inter D.isOpen_goodElt) ⟨hU x hxU, hx⟩
  obtain ⟨q, hq, -, -, hqS, -, he, -, hM⟩ := chebotarev hS.toIsPrimeSet hx.1 (Set.countable_singleton V)
  have h := hV _ (hM V rfl).2
  rw [mul_inv_cancel_left] at h
  have hp := hq.moving.not_mem_pPlaces
  exact ⟨⟨q.φ, hq.isFrob.mem⟩, h.1, q.w, by simpa using hqS 1, (D.good_iff hp hq.isFrob).mpr h.2,
    (hq.isFrob.isDeep_iff hp).mpr (by rw [he, map_mul, hg, hxe, one_mul]), hq.isFrob⟩

theorem exists_ξ_eq_pow : ∃ γ : D.W, γ ≠ 1 ∧ ∀ n : ZMod p → ℕ, ∃ g : D.GK, ↑g ∈ D.K1 ∧ eps p g = 1 ∧ ∀ j, D.ξ j g = γ ^ n j := by
  have : Nonempty (Fin D.d) := ⟨⟨0, by have := D.le_d; have := D.seven_le; omega⟩⟩
  obtain ⟨γ, hγ⟩ := exists_ne (1 : D.W)
  obtain ⟨m, hm⟩ := D.ξ_open
  refine ⟨γ ^ p ^ m, fun h => hγ ((pow_eq_one_iff_left (NeZero.ne _)).mp h), fun n => ?_⟩
  obtain ⟨g, h1, h2, h3⟩ := hm fun j => γ ^ n j
  exact ⟨⟨g, (D.mem_Kω.mp (D.K1_le_Kω h1)).1⟩, h1, h2, fun j => (h3 j).trans (pow_right_comm _ _ _)⟩

theorem span_V {κ : Type} [Field κ] {θ : D.W →* κˣ} (hθ : Function.Injective θ) :
    Submodule.span κ (Set.range fun g : {g : D.GK // eps p g = 1 ∧ ↑g ∈ D.Kω} => D.V θ g) = ⊤ := by
  rw [eq_top_iff, ← (Matrix.stdBasis κ (ZMod p) (ZMod p)).span_eq, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  obtain ⟨γ, hγ, h⟩ := exists_ξ_eq_pow D
  obtain ⟨g, h1, h2, h3⟩ := h (Pi.single j 1)
  obtain ⟨l, hl, hr, he⟩ := (Setting.Layer.isAnticyclotomic_top (D := D)).abelian.exists_rot (i - j)
  obtain ⟨hlK, hω⟩ := D.mem_Kω.mp hl
  have hact : D.act l j = i := by simp [Setting.act, hr, hω]
  have hne : (θ (D.ξ j l) : κ) * (θ γ - 1) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (sub_ne_zero.mpr fun h => hγ (hθ (by simpa using h)))
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ hne, Matrix.stdBasis_eq_single,
    show _ • _ = D.V θ (⟨l, hlK⟩ * g) - D.V θ ⟨l, hlK⟩ from ?_]
  · exact sub_mem (Submodule.subset_span ⟨⟨⟨l, hlK⟩ * g, by simp [he, h2], D.Kω.mul_mem hl (D.K1_le_Kω h1)⟩, rfl⟩)
      (Submodule.subset_span ⟨⟨⟨l, hlK⟩, he, hl⟩, rfl⟩)
  ext a b
  rw [map_mul, D.V_K1 θ h1, Matrix.sub_apply, Matrix.mul_diagonal, h3, D.V_apply]
  by_cases hb : b = j
  · subst hb
    by_cases ha : a = i
    · simp [hact, ha, mul_sub]
    · simp [hact, ha, Ne.symm ha]
  · simp [hb, Ne.symm hb]

theorem exists_gram_V₀ : ∃ g : ZMod p × ZMod p → D.GK, (∀ i, eps p (g i) = 1) ∧
    (Matrix.of fun i k => (D.V₀ (g i * g k)).trace).det ≠ 0 := by
  have : IsDomain (MvPowerSeries (Fin D.d) (ZMod p)) := NoZeroDivisors.to_isDomain _
  obtain ⟨κ, _, f, hf⟩ : ∃ (κ : Type) (_ : Field κ) (f : MvPowerSeries (Fin D.d) (ZMod p) →+* κ), Function.Injective f :=
    ⟨FractionRing (MvPowerSeries (Fin D.d) (ZMod p)), inferInstance, _, IsFractionRing.injective _ _⟩
  obtain ⟨g, hg⟩ := Gram.exists_det_ne_zero _ (span_V D (θ := (Units.map f.toMonoidHom).comp D.θ₀)
    ((Units.map_injective (f := f.toMonoidHom) hf).comp D.θ₀_injective))
  refine ⟨fun i => g i, fun i => (g i).2.1, fun h => hg ?_⟩
  rw [← f.map_zero, ← h, f.map_det, ← D.V_map]
  congr 1; ext i k
  simp [Gram.gram, AddMonoidHom.map_trace, Matrix.map_mul]

theorem exists_separating : ∃ g : D.GK, ↑g ∈ D.K1 ∧ eps p g = 1 ∧ Function.Injective fun j => D.ξ j g := by
  obtain ⟨γ, hγ, h⟩ := exists_ξ_eq_pow D
  obtain ⟨g, h1, h2, h3⟩ := h ZMod.val
  refine ⟨g, h1, h2, ?_⟩
  simp only [h3]
  exact (injective_pow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder_of_isMulTorsionFree hγ)).comp (ZMod.val_injective p)

theorem exists_separating_frob : ∃ g : D.GK, (↑g ∈ D.K1 ∧ Function.Injective fun j => D.ξ j g) ∧
    ∃ w ∉ D.pR, D.Good w ∧ w.IsDeep D.K ∧ w.IsFrob D.K g := by
  obtain ⟨g, h1, h2, h3⟩ := exists_separating D
  refine (Filter.Eventually.and_frequently (.and ?_ ?_)
    (mem_closure_iff_frequently.mp (mem_closure_frob D D.isGoodModulus_basePlaces.toIsLevel h2))).exists
  · exact (D.K1.isOpen.preimage continuous_subtype_val).mem_nhds h1
  · refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    have hc : ∀ j, Continuous fun g : D.GK => D.ξ j g := fun j => (D.ξ_continuousOn j).comp_continuous continuous_subtype_val (·.2)
    filter_upwards [(isOpen_ne_fun (hc i) (hc j)).mem_nhds (x := g) (h3.ne h)] with x hx e using (hx e).elim

theorem charpolyRev_dvd_of_pow {R ν : Type} [CommRing R] [Fintype ν] [DecidableEq ν] {M : Matrix ν ν R} {k : ℕ} (h : M ^ k = 1) :
    M.charpolyRev ∣ (1 - X ^ k) ^ Fintype.card ν := by
  have := _root_.map_dvd Matrix.detMonoidHom (one_sub_dvd_one_sub_pow ((X : R[X]) • (C : R →+* R[X]).mapMatrix M) k)
  rwa [_root_.smul_pow, ← map_pow, h, map_one, show (1 - X ^ k • 1 : Matrix ν ν R[X]) = (1 - X ^ k : R[X]) • 1 by rw [sub_smul, one_smul],
    Matrix.coe_detMonoidHom, Matrix.det_smul, Matrix.det_one, mul_one] at this

theorem permutationModuleBar_K1 (κ : Type) [CommRing κ] {g : D.GK} (h : ↑g ∈ D.K1) : D.PermutationModuleBar κ g = 1 := by
  rw [Setting.PermutationModuleBar, D.V_K1 _ h]; simp

theorem charpolyRev_permutationModuleBar_dvd (κ : Type) [Field κ] [CharP κ p] (g : D.GK) :
    ∃ a b : ℕ, (D.PermutationModuleBar κ g).charpolyRev ∣ (1 - X) ^ a * (1 - C ((D.ω g : ℤ) : κ) * X) ^ b := by
  have hF : (g : 𝔾 p) ∈ D.F := D.K_le_F g.2
  have key : ∀ k : ℕ, D.ω g ^ k = 1 → D.rot ((g : 𝔾 p) ^ k) = 0 → D.PermutationModuleBar κ g ^ k = 1 := fun k h1 h2 => by
    rw [← map_pow, permutationModuleBar_K1 D κ (D.mem_K1.mpr ⟨D.mem_Kω.mpr ⟨(g ^ k).2, by rwa [Subgroup.coe_pow, map_pow]⟩, h2⟩)]
  rcases Int.units_eq_one_or (D.ω g) with h | h
  · have hr : ∀ k : ℕ, D.rot ((g : 𝔾 p) ^ k) = k * D.rot g := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', D.rot_mul _ hF _ (pow_mem hF k), ih, h]; push_cast; ring
    refine ⟨p * p, 0, ?_⟩
    simpa [pow_mul, sub_pow_char] using charpolyRev_dvd_of_pow (key p (by simp [h]) (by simp [hr]))
  · refine ⟨p, p, (charpolyRev_dvd_of_pow (key 2 (by simp [h]) (by simp [pow_two, D.rot_mul _ hF _ hF, h]))).trans (dvd_of_eq ?_)⟩
    rw [← mul_pow, ZMod.card, h]; congr 1; simp; ring

end ArtinSoluble.R.Nine
