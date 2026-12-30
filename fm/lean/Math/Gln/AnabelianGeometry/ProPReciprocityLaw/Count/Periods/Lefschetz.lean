import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Tensors
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Steps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.FrameCocycle
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.KrasnerField
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Periods
open Matrix Module MumfordTateTateForms.LG
open MumfordTateTateForms (StandardAlternatingMatrix₂ slotwiseTensorAction)

variable {K₀ K : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact l.Prime] [Fact p.Prime]

def HasExponent {ρ : ℕ} (B : ℕ) (X : Set (Fin ρ → ℤ_[l])) : Prop :=
  ∃ c : ℕ, l ^ c ≤ B ∧ ∀ v : Fin ρ → ℤ_[l], (l : ℤ_[l]) ^ c • v ∈ Submodule.span ℤ_[l] X

theorem HasExponent.of_subset_span {ρ B : ℕ} {X Y : Set (Fin ρ → ℤ_[l])} (h : HasExponent B X)
    (le : X ⊆ Submodule.span ℤ_[l] Y) : HasExponent B Y :=
  h.imp fun _ k => ⟨k.1, fun v => Submodule.span_le.2 le (k.2 v)⟩

theorem HasExponent.mono {ρ B : ℕ} {X Y : Set (Fin ρ → ℤ_[l])} (h : HasExponent B X) (le : X ⊆ Y) :
    HasExponent B Y := h.of_subset_span (le.trans Submodule.subset_span)

theorem exists_subspace {T : Type} (ι : ℂ ≃+* ℂ_[p]) (E : IntermediateField ℚ ℂ_[p]) (V : Submodule ℚ ℂ)
    [FiniteDimensional ℚ V] (v : T → ℂ_[p]) (hv : ∀ s, ι.symm (v s) ∈ V) :
    ∃ U : Submodule E (T → E), finrank E U ≤ finrank ℚ V ∧
      v ∈ Submodule.span ℂ_[p] ((fun w s => (w s : ℂ_[p])) '' (U : Set (T → E))) := by
  let b := finBasis ℚ V
  let u (i) (s : T) : E := (b.repr ⟨_, hv s⟩ i : ℚ)
  refine ⟨.span E (Set.range u), (finrank_range_le_card u).trans (by simp), ?_⟩
  have : v = ∑ i, ι (b i) • fun s => (u i s : ℂ_[p]) := funext fun s => by
    have e := congrArg (fun c : V => ι c) (b.sum_repr ⟨_, hv s⟩).symm
    simpa [u, Rat.smul_def, mul_comm, -Basis.sum_repr] using e
  rw [this]
  exact sum_mem fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨u i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)

def transport (Φ : Raw K₀ n g) (ι : ℂ ≃+* ℂ_[p]) (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) : Mx g ℂ :=
  (LevelRing.Jm Φ ι.toRingHom z x).map ι.symm * Φ.per z

variable {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g} {c : Fin g → ℕ} {ι : ℂ ≃+* ℂ_[p]} {z : Fin n → ℂ}
  {x : Fin n → ℂ_[p]}

omit [Fact l.Prime] in
theorem same_of_fixes (h : MumfordTateTateForms.LG.Std Φ K l) (hz : z ∈ Φ.T) (good : Φ.Good ι.toRingHom z)
    (near : Φ.Near ι.toRingHom z x) {σ : ℂ_[p] → ℂ_[p]} (hσ : ∀ c ∈ Φ.Kx ι.toRingHom K z x, σ c = c) :
    LevelRing.C.Same Φ K (fun F => σ (Φ.val ι.toRingHom z x F)) (Φ.val ι.toRingHom z x) := fun G hG => by
  obtain ⟨ψ, k⟩ := val_reg h ι.toRingHom hz good near
  refine hσ _ ?_
  rw [← val_res h.fam _ hz, ← (k ⟨_, hG⟩).1]
  exact (k _).2.2

variable (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l)
include hS hF

theorem legendre (y) (hy : y ∈ Φ.T) : MumfordTateTateForms.AH.Leg ((2 * Real.pi * Complex.I : ℂ) • Φ.per y) :=
  ((LevelRing.preRow _ _ _ Φ Z _ l hS hF).1.dom.2.2 y hy).2

section
variable (hz : z ∈ Φ.T) (good : Φ.Good ι.toRingHom z) (near : Φ.Near ι.toRingHom z x)
include hz good near

theorem transport_similitude : (transport Φ ι z x)ᵀ * StandardAlternatingMatrix₂ ℂ g * transport Φ ι z x =
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • StandardAlternatingMatrix₂ ℂ g := by
  have sp := congrArg (Matrix.map · ι.symm.toRingHom) (LevelRing.C.frameMatrix_isSymplectic hF (legendre hS hF) hz good near)
  simp only [Matrix.map_mul, LevelRing.Z.map_standardSymplectic, transpose_map] at sp
  have leg := legendre hS hF z hz
  rw [MumfordTateTateForms.AH.Leg, Matrix.mul_smul, smul_right_inj Complex.two_pi_I_ne_zero, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, ← eq_inv_smul_iff₀ Complex.two_pi_I_ne_zero] at leg
  conv_rhs => rw [← leg, ← sp]
  simp only [transport, transpose_mul, Matrix.mul_assoc]
  rfl

theorem isUnit_det_transport : IsUnit (transport Φ ι z x).det :=
  isUnit_det_of_similitude (inv_ne_zero Complex.two_pi_I_ne_zero).isUnit
    (transport_similitude hS hF hz good near)

theorem value_deRham_raise {δ t : ℕ} (ψ : Fin t → Fin δ → Mx g ℤ) (s) :
    ι.symm (Φ.val ι.toRingHom z x (Φ.deRhamFormOfTensor (raise ψ) s)) =
      raise (fun b a => transport Φ ι z x * (ψ b a).map (Int.cast : ℤ → ℂ) * (transport Φ ι z x)⁻¹) s := by
  have e := tensorAction_raise_of_similitude (inv_ne_zero Complex.two_pi_I_ne_zero).isUnit
    (transport_similitude hS hF hz good near) ψ
  rw [inv_pow, eq_inv_smul_iff₀ (pow_ne_zero _ Complex.two_pi_I_ne_zero)] at e
  obtain ⟨C, slow⟩ := good.2.2.2
  rw [← e, (hF.value_deRham_eq_tensorPower hz slow near _ s).2, transport, tensorPower_mul₃, ← LevelRing.Z.tensorProdAction_smul, slotwiseTensorAction, slotwiseTensorAction, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_prod]
  exact congrArg (_ * ·) (ι.symm_apply_apply _)

theorem similitude_of_mem_gal [FiniteDimensional ℚ K] (le : K₀ ≤ K) {γ : Mx g ℤ_[l]}
    (hγ : γ ∈ Φ.Gal ι.toRingHom K z x) : ∃ χ : ℤ_[l], IsUnit χ ∧ γᵀ * StandardAlternatingMatrix₂ ℤ_[l] g * γ = χ • StandardAlternatingMatrix₂ ℤ_[l] g := by
  obtain ⟨σ, sends⟩ := hγ
  have h : MumfordTateTateForms.LG.Std Φ K l := ⟨hF, le, ‹_›⟩
  have pt := LevelRing.C.pt_val h (LevelRing.C.g0 hz good) near
  obtain ⟨γ', χ, k⟩ := LevelRing.C.lemA h pt (pt.map σ.toRingEquiv.toRingHom)
    (same_of_fixes h hz good near fun c hc => σ.commutes ⟨c, hc⟩)
  obtain rfl := (k.uniq γ).1 sends
  exact ⟨χ, k.uχ, by simpa only [hS.E_eq, MumfordTateTateForms.symplecticForm_map_intCast] using k.sim⟩

end

theorem bound_lefschetz (bound : Bound.PeriodBound) (seed : LevelRing.Seed) (hg : 0 < g) (hz : LevelRing.Alg Φ z)
    (good : Φ.Good ι.toRingHom z) (near : Φ.Near ι.toRingHom z x) (hx : ∀ i, IsAlgebraic ℚ_[p] (x i))
    (A : Bound.Approximation x) {d : ℕ}
    (hd : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ d) (Θ : ℕ) :
    ∃ C : ℕ, ∀ (δ t : ℕ) (ψ : Fin t → Fin δ → Mx g ℤ), (∀ b a, LevelRing.Hom Φ z z (ψ b a)) →
      ∃ K ≥ K₀, FiniteDimensional ℚ K ∧ ∀ (ρ : ℕ)
        (q : ((Fin δ → Fin (g + g) × Fin (g + g)) → ℤ_[l]) →ₗ[ℤ_[l]] Fin ρ → ℤ_[l]) (V : Submodule ℚ ℂ),
        FiniteDimensional ℚ V → (∀ u, tensor (fun b a =>
          transport Φ ι z x * (ψ b a).map (Int.cast : ℤ → ℂ) * (transport Φ ι z x)⁻¹) u ∈ V) →
        (∀ᶠ j in A.filter, HasExponent (A.scale j ^ (Θ * (δ + 1)))
          ((fun γ : Mx g ℤ_[l] => q (tensor fun b a => γ * (ψ b a).map (Int.cast : ℤ → ℤ_[l]) * γ⁻¹)) ''
            Φ.Gal ι.toRingHom K z (A.point j))) →
        ρ ≤ C * (δ + 1) ^ d * finrank ℚ V := by
  obtain ⟨C, hC⟩ := bound K₀ n g l Φ hF hg p ι.toRingHom z x A d Θ good near hd
  refine ⟨C, fun δ t ψ hψ => ?_⟩
  obtain ⟨K₁, _, seeded⟩ := seed _ _ _ Φ Z c l hS hF δ z _ hz (isLefschetzClass_raise hψ)
  obtain ⟨K₂, _, complete⟩ := LevelRing.O.ex_K ι (LevelRing.Z.dense p ι) x fun i => (hx i).isIntegral
  have l0 : 16 * l ≠ 0 := mul_ne_zero (by norm_num) (Fact.out : l.Prime).ne_zero
  have root : IsPrimitiveRoot (MumfordTateTateForms.ee (1 / (16 * l))) (16 * l) := by
    convert Complex.isPrimitiveRoot_exp _ l0 using 1
    rw [MumfordTateTateForms.ee]; congr 1; push_cast; ring
  obtain ⟨K, fin, le⟩ : ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      K₀ ⊔ (K₁ ⊔ (K₂ ⊔ .adjoin ℚ {MumfordTateTateForms.ee (1 / (16 * l))})) ≤ K := by
    have := hS.fin
    have := IntermediateField.adjoin.finiteDimensional (K := ℚ)
      (root.isIntegral (Nat.pos_of_ne_zero l0)).tower_top
    refine ⟨_, ?_, le_rfl⟩
    infer_instance
  simp only [sup_le_iff, IntermediateField.adjoin_simple_le_iff] at le
  refine ⟨K, le.1, fin, fun ρ q V _ hV orbit => ?_⟩
  have : NumberField K := {}
  obtain ⟨U, rank, hU⟩ := exists_subspace ι (Φ.Kx ι.toRingHom K z x) V
    (fun s => Φ.val ι.toRingHom z x (Φ.deRhamFormOfTensor (raise ψ) s)) fun s => by
      rw [value_deRham_raise hS hF hz.1 good near]
      exact raise_mem V.toAddSubgroup hV s
  refine (hC K δ ρ (raise ψ) U (q ∘ₗ lower _ δ g) le.2.2.2
    (fun i => closure_mono (Set.image_mono le.2.2.1) (complete i)) (seeded K le.2.1 fin) hU
    (orbit.mono fun j h => h.of_subset_span ?_)).trans (Nat.mul_le_mul_left _ rank)
  rintro _ ⟨γ, hγ, rfl⟩
  have near' : Φ.Near ι.toRingHom z (A.point j) := fun i => by
    rw [← sub_add_sub_cancel _ (x i)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (A.norm_sub_lt_one j i) (near i))
  obtain ⟨χ, unit, hχ⟩ := similitude_of_mem_gal hS hF hz.1 good near' le.1 hγ
  refine (Submodule.smul_mem_iff_of_isUnit _ (unit.pow δ)).1 (Submodule.subset_span ⟨γ, hγ, ?_⟩)
  simp only [Raw.act, tensorAction_raise_of_similitude unit hχ, LinearMap.comp_apply, map_smul, lower_raise]

end MainClauses.AnabelianReciprocity.ProP.Count.Periods
