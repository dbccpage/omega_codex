import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.BoundaryVector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Stage
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Op.OperatorSummands
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ auxiliaryObject₂)
open Loc AdelicRules
open ZetaEigenvalues (bd)
variable {p : ℕ} [Fact p.Prime] {Γ δ : Type} [CommGroup Γ] [Fintype Γ] [Fintype δ] [DecidableEq δ]

section
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {S T : Set (RamanujanSelberg.Pl K)} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {κ : U →* Γ}

theorem IsNebentypus.mono (h : IsNebentypus p S κ) (le : S ⊆ T) : IsNebentypus p T κ := { h with
  full a m := by
    have := h.full (part (tame p K \ T) a) fun w => by rw [cpt_part]; split_ifs; exacts [m w, one_mem _]
    rwa [part_part, Set.inter_eq_right.2 (Set.diff_subset_diff_right le)] at this }

theorem IsCoc.map {R A : Type} [CommRing R] [CommRing A] {L : Level K N R δ} {k} (h : IsCoc L k) (y : R →+* A) :
    IsCoc (lev L y) fun t a a' => y.mapMatrix (k t a a') := by
  refine ⟨⟨fun t n => by ext; simp [h.1.deg t n], fun t n => by ext; simp [h.1.rel t n], fun _ _ _ _ => by rw [h.1.left], fun u u' t a a' => ?_⟩, ?_⟩
  · have := congrArg y.mapMatrix (h.1.right u u' t a a')
    rwa [map_mul, map_mul] at this
  · funext t a a'
    have := congrFun₃ h.2 t a a'
    rw [Z.K.cob_apply, Z.K.cob_apply] at this ⊢
    rw [← Z.K.map_cob, this]; exact map_zero _

theorem map_tame (e : FiniteAdeles₈ K →+* ℂ_[p]) (c : Continuous e) : e (ind (tame p K)) = 0 := by
  obtain ⟨M, hM⟩ := Z.K.Ad.isCompact_integral_finiteAdeles.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨q, hq⟩ : ∃ q : FiniteAdeles₈ K, p * q = 1 := by
    simpa using ((Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero).isUnit.map (algebraMap K (FiniteAdeles₈ K))).exists_right_inv
  have lt : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  refine tendsto_const_nhds_iff.1 (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).zero_mul_isBoundedUnder_le (g := fun n => e (q ^ n * ind (tame p K)))
    (isBoundedUnder_of ⟨M, fun n => hM _ fun w => ?_⟩)).congr fun n => ?_)
  · by_cases m : w ∈ tame p K
    · have := congrArg (Z.K.Ad.val w) hq
      rw [map_mul, ZetaOperatorConstruction.val_nat m, one_mul] at this
      simp [this, ZetaOperatorConstruction.val_ind, m]
    · simp [ZetaOperatorConstruction.val_ind, m]
  · rw [← map_natCast e, ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, hq, one_pow, one_mul]

theorem lat_tame {ι k O} {V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]} (h : ArtinGalois.Z.IsLat ι k O V) (a) : V (part (tame p K) a) = V 1 := by
  obtain ⟨-, -, d, ξ, e, X, Y, -, c, -, -, h⟩ := h
  have E (σ) (a : FiniteAdelicGeneralLinear₂ K N) : GeneralLinearGroup.map (e σ) (part (tame p K) a) = 1 := by
    ext i j; simp [adelicProj_apply, map_tame _ (c σ).1, Matrix.one_apply]
  simp only [h, map_inv, E, map_one]

theorem scalars {L : Level K N ℂ_[p] δ} {x : FiniteAdelicGeneralLinear₂ K N} (hx : ∀ y, y * x = x * y) {ζ θ η} {a b c d s : ℂ_[p]} (h₁ : ζ - a • θ ∈ bd L) (h₂ : θ - b • η ∈ bd L)
    (h₃ : ZetaEigenvalues.tr x η - c • η ∈ bd L) (e : d * (a * (b * c)) = s) : d • ZetaEigenvalues.tr x ζ - s • η ∈ bd L := by
  simpa only [← e, LinearMap.map_sub, LinearMap.map_smul, smul_sub, sub_add_sub_cancel, mul_smul] using
    (bd L).smul_mem d (add_mem (ZetaEigenvalues.tr_mem hx h₁) ((bd L).smul_mem a (add_mem (ZetaEigenvalues.tr_mem hx h₂) ((bd L).smul_mem b h₃))))

theorem Conj.exists_level {δ' : Type} [Fintype δ'] [DecidableEq δ'] {b} {V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]} {ρ : FiniteAdelicGeneralLinear₂ K N → Matrix δ' δ' ℂ_[p]} (c : Conj b V ρ)
    (le : ∀ u ∈ U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N) (ϰ : U →* ℂ_[p]ˣ) (σ' : U →* Matrix δ' δ' ℂ_[p]) (e : ∀ u, σ' u = (ϰ u : ℂ_[p]) • ρ u) :
    ∃ σ : U →* Matrix δ δ ℂ_[p], (∀ u, σ u = (ϰ u : ℂ_[p]) • (V u.1⁻¹)ᵀ) ∧ ∀ u : U, c.A * σ' u * c.A' = c.e u • σ u := by
  refine ⟨⟨⟨fun u => (c.e u)⁻¹ • (c.A * σ' u * c.A'), by simp [c.inv]⟩, fun u v => ?_⟩, fun u => (inv_smul_eq_iff₀ (c.e_ne u)).2 ?_,
    fun u => (smul_inv_smul₀ (c.e_ne u) _).symm⟩
  · have (M : Matrix δ' δ ℂ_[p]) : c.A' * (c.A * M) = M := by rw [← Matrix.mul_assoc, c.inv', Matrix.one_mul]
    simp [Matrix.mul_assoc, this, mul_smul]
  · rw [e, Matrix.mul_smul, Matrix.smul_mul, c.eq _ (le _ u.2)]; exact smul_comm _ _ _

end

theorem exists_scalar {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ_[p] A] (f : Γ →* A) : ∃ γ : Γ →* ℂ_[p]ˣ, ∀ c, algebraMap ℂ_[p] A (γ c) = f c := by
  have key (x : A) (s : Finset ℂ_[p]) (e : ∏ z ∈ s, (x - algebraMap _ A z) = 0) : ∃ z, algebraMap ℂ_[p] A z = x := by
    classical
    obtain ⟨z, m, n⟩ := not_forall₂.1 (IsUnit.prod_iff.not.1 fun u => u.ne_zero e)
    rw [← s.mul_prod_erase _ m] at e
    refine ⟨z, (sub_eq_zero.1 ((IsUnit.mul_left_eq_zero (IsUnit.prod_iff.2 fun w hw => ?_)).1 e)).symm⟩
    refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add ?_).resolve_left ((IsUnit.neg_iff _).not.2 n)
    simpa using (sub_ne_zero.2 (Finset.ne_of_mem_erase hw).symm).isUnit.map (algebraMap _ A)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (Fintype.card Γ)
  choose γ e using fun c => key (f c) (Polynomial.nthRootsFinset (Fintype.card Γ) 1) <| by
    have := congrArg (Polynomial.aeval (f c)) (Polynomial.X_pow_sub_one_eq_prod Fintype.card_pos hζ).symm
    simpa [show f c ^ Fintype.card Γ = 1 by rw [← map_pow, pow_card_eq_one, map_one]] using this
  have inj := (algebraMap ℂ_[p] A).injective
  exact ⟨MonoidHom.toHomUnits ⟨⟨γ, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩, e⟩

theorem exists_space {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) (C : Fam.Coef p) {J A : Type} [Finite J] {c : ℕ}
    {a : J → A → E.𝔸 C.Br} (h : ∀ j, Bdry.Null c (a j)) : ∃ (M : Submodule C.Br (Chars G ℂ_[p] → ℂ_[p])) (Θ : M → E.𝔸 C.Br), (∀ m, (Θ m).IsOver) ∧
      (E.Far fun n d => ∀ (z : Roots p ℂ_[p]) m, E.val C.Br.subtype (Θ m) (E.θ z n * d) = m.1 (E.θ z n * d)) ∧
      ∀ j g (x : A → Witt p), ∃ m : M, ∀ χ, m.1 χ = χ g * ∑' α, x α * E.val C.Br.subtype (a j α) χ := by
  obtain ⟨_, _, U, hU, h⟩ := exists_pairing E C h
  let M := Submodule.span C.Br (.range fun (i : J × G × (A → Witt p)) (χ : Chars G ℂ_[p]) => χ i.2.1 * ∑' α, i.2.2 α * E.val C.Br.subtype (a i.1 α) χ)
  have (m : M) : ∃ Θ : E.𝔸 C.Br, Θ.IsOver ∧ ∀ χ ∈ U, E.val C.Br.subtype Θ χ = m.1 χ := by
    obtain ⟨f, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m.2
    obtain ⟨Θ, o, v⟩ := h f.support (·.1.1) (·.1.2.1) fun i α => f i * ⟨_, witt_le C (i.1.2.2 α).2⟩
    refine ⟨Θ, o.isOver, fun χ m => ?_⟩
    rw [v χ m, ← e, Finsupp.sum, ← f.support.sum_coe_sort]
    simp only [Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul, Subring.coe_mul, mul_assoc, tsum_mul_left, mul_left_comm (χ _).val]
  choose Θ o v using this
  exact ⟨M, Θ, o, (Fam.far_of_near (E := E) hU).mono fun n d _ h z m => v m _ (h z), fun j g x => ⟨⟨_, Submodule.subset_span ⟨(j, g, x), rfl⟩⟩, fun _ => rfl⟩⟩

theorem unit_eq (ε : ℤˣ) (z t : ℂ_[p]ˣ) (l u : ℂ_[p]) (e : ℕ) {q : ℕ} (h : (q : ℂ_[p]) ≠ 0) :
    ((-ε * q ^ e : ℤ) : ℂ_[p]) * t * ((ε : ℤ) * (-(z * t)⁻¹.val / q ^ e * l) * (u⁻¹ * z)) = l / u := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;> push_cast <;> field_simp

end ArtinSoluble.L.Op.OperatorSummands
