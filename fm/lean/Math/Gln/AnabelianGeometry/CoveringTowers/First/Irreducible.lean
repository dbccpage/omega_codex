import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.First.Analytic
import Gln.AnabelianGeometry.CoveringTowers.First.Derivations
import Gln.AnabelianGeometry.CoveringTowers.First.Lattice

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.First

open Matrix Symplectic
open PowerSeries (X constantCoeff)
open PadicInt (toZMod)

variable {p g n : ℕ} [Fact p.Prime] {E : ProfiniteGrp.{0}} {T : Type} [CommGroup T] [TopologicalSpace T]
  (ρ : FullRepresentation p g E) (b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]))
  {α : E → T →ₜ* T} {K : Crowell p T} (A : K.Action α) (t : Fin g ⊕ Fin g → ℤ_[p])

def linearMaps (s : Set E) : Set (Module.End (Iwasawa p T) K.module) :=
  {f | ∃ e ∈ s, ∀ v, f v = A.rep e v}

def pairing : T →ₜ* Multiplicative ℤ_[p] := linearForm b (t ᵥ* J _ _)

theorem toAdd_pairing (x : T) : (pairing b t x).toAdd = form t (b x).toAdd :=
  (dotProduct_mulVec t (J _ _) (b x).toAdd).symm

theorem pairing_add_nsmul (m : ℕ) (t' : Fin g ⊕ Fin g → ℤ_[p]) :
    pairing b (t + m • t') = pairing b t * pairing b t' ^ m :=
  ContinuousMonoidHom.ext fun x => Multiplicative.toAdd.injective <| by
    rw [toAdd_pairing, form, add_dotProduct, smul_dotProduct]
    simp [toAdd_pairing, form]

def pairingStabilizer : Subgroup E where
  carrier := {e | ∀ x, form t (ρ.hom e *ᵥ x) = form t x}
  one_mem' := by simp
  mul_mem' ha hb x := by rw [map_mul, ← mulVec_mulVec, ha, hb]
  inv_mem' ha x := by rw [← ha, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]

theorem isClosed_pairingStabilizer : IsClosed (pairingStabilizer ρ t : Set E) := by
  change IsClosed {e | ∀ x, form t (ρ.hom e *ᵥ x) = form t x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (by unfold form; fun_prop) continuous_const

variable {ρ b t}

theorem mem_pairingStabilizer {e : E} {v : Fin g ⊕ Fin g → ℤ_[p]} {a : ℤ_[p]}
    (he : ρ.hom e = Symplectic.transvection v a) (hv : form t v = 0) : e ∈ pairingStabilizer ρ t := by
  intro x
  rw [he, transvection_mulVec, form, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul]
  exact add_eq_left.2 (smul_eq_zero_of_right _ hv)

variable (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd)
include hα

theorem exists_fibreLattice_point {w : Matrix (Fin g ⊕ Fin g) (Fin n ⊕ Fin n) ℤ_[p]}
    (hw : IsFrame t w) : ∃ V : FibreLattice A (point (pairing b t)) X (pairingStabilizer ρ t) n,
      ∀ (e : pairingStabilizer ρ t) v a, ρ.hom e = Symplectic.transvection v a → ∃ c : ZMod p, c ≠ 0 ∧
        (V.rep e).map constantCoeff =
          c • Symplectic.transvection (toZMod ∘ (coordinates w *ᵥ v)) (toZMod a) := by
  have hres (f f' : PowerSeries (ZMod p)) :
      IsLocalRing.residue _ f = IsLocalRing.residue _ f' ↔ constantCoeff f = constantCoeff f' := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← PowerSeries.ker_coeff_eq_max_ideal,
      RingHom.mem_ker, map_sub, sub_eq_zero]
  obtain ⟨V, u, h⟩ := exists_fibreLattice ρ b A hα (point (pairing b t)) PowerSeries.X_ne_zero
    ((hres X 0).2 (by simp)) hw
    (fun x => by
      simpa only [hres, point_algebraMap, PowerSeries.constantCoeff_C, toAdd_pairing]
        using exists_point_of_sub_one (pairing b t) x)
    (pairingStabilizer ρ t) fun e he a => by
      rw [point_map]
      congr 2
      exact ContinuousMonoidHom.ext fun x => Multiplicative.toAdd.injective <| by
        simpa [toAdd_pairing, hα] using he _
  refine ⟨V, fun e v a he => ⟨toZMod (u e), (((Group.isUnit _).map u).map _).ne_zero, ?_⟩⟩
  rw [← transvection_map, ← hw.coordinates_transvection, ← he]
  ext i j
  rw [map_apply, (hres _ _).1 (h e i j), point_algebraMap, PowerSeries.constantCoeff_C, map_mul]
  rfl

theorem exists_not_scalar (hg : g = n + 1) (hn : 0 < n) :
    ∃ (t : Fin g ⊕ Fin g → ℤ_[p]) (V : FibreLattice A (point (pairing b t)) X (pairingStabilizer ρ t) n),
      (∀ v a, ∃ (e : _) (c : ZMod p), (V.rep e).map constantCoeff = c • Symplectic.transvection v a) ∧
      ∃ e, (∃ c : ZMod p, (V.rep e).map constantCoeff = c • 1) ∧
        ∀ c : PowerSeries (ZMod p), V.rep e ≠ c • 1 := by
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin g, i ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  let t₀ : Fin g ⊕ Fin g → ℤ_[p] := Pi.single (.inl i) 1
  let t₁ : Fin g ⊕ Fin g → ℤ_[p] := Pi.single (.inl j) 1
  have horth (m : ℕ) : form (t₀ + m • t₁) t₀ = 0 := by
    rw [form, add_dotProduct, smul_dotProduct]
    simp [t₀, t₁, J]
  choose w hw using fun m : ℕ => exists_isFrame (l' := Fin n) (t := t₀ + m • t₁) (by simpa using hg)
    ⟨.inl i, by simp [t₀, t₁, hij]⟩
  choose V hV using fun m => exists_fibreLattice_point A hα (hw m)
  obtain ⟨e, he⟩ := ρ.full _ (transvection_mem t₀ 1)
  have hm (m : ℕ) := mem_pairingStabilizer he (horth m)
  obtain ⟨k, hk⟩ : ∃ k, ∀ c : PowerSeries (ZMod p), (V (p ^ (k + 1))).rep ⟨e, hm _⟩ ≠ c • 1 := by
    by_contra! h
    obtain ⟨c, hc⟩ := ((V 1).scalar_iff ⟨e, hm 1⟩).2 fun v v' l l' => by
      dsimp only
      rw [pairing_add_nsmul, pow_one]
      refine point_mul_eq_zero _ _ fun k => ?_
      rw [← pairing_add_nsmul]
      exact ((V _).scalar_iff _).1 (h k) v v' l l'
    obtain ⟨d, hd, h1⟩ := hV 1 ⟨e, hm 1⟩ _ _ he
    have h0 : toZMod ∘ (coordinates (w 1) *ᵥ t₀) = 0 := by
      refine eq_zero_of_transvection_eq_smul (c := d⁻¹ * constantCoeff c) ?_
      rw [map_one] at h1
      rw [mul_smul, eq_inv_smul_iff₀ hd, ← h1, hc]
      ext x y
      by_cases hxy : x = y <;> simp [hxy]
    obtain ⟨a, ha⟩ := (hw 1).exists_eq_add (horth 1)
    have h2 (x) : toZMod (t₀ x) = toZMod a * toZMod (t₀ x + t₁ x) := by
      conv_lhs => rw [ha, Pi.add_apply, map_add, RingHom.map_mulVec, h0]
      simp [mul_add]
    have hi : 1 = toZMod a := by simpa [t₀, t₁, hij] using h2 (.inl i)
    simpa [t₀, t₁, hij.symm, ← hi] using h2 (.inl j)
  refine ⟨_, V (p ^ (k + 1)), fun v a => ?_, _, ?_, hk⟩
  · have hs := ZMod.ringHom_surjective (toZMod (p := p))
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨v, rfl⟩ := hs.comp_left v
    obtain ⟨e, he⟩ := ρ.full _ (transvection_mem (w (p ^ (k + 1)) *ᵥ v) a)
    obtain ⟨c, -, hc⟩ := hV _ ⟨e, mem_pairingStabilizer he ((hw _).orthogonal v)⟩ _ _ he
    rw [mulVec_mulVec, (hw _).coordinates_mul, one_mulVec] at hc
    exact ⟨_, c, hc⟩
  · obtain ⟨c, -, hc⟩ := hV (p ^ (k + 1)) ⟨e, hm _⟩ _ _ he
    have h0 : toZMod ∘ (coordinates (w (p ^ (k + 1))) *ᵥ t₀) = 0 := by
      have := (hw (p ^ (k + 1))).coordinates_mulVec
      rw [mulVec_add, mulVec_smul, add_eq_zero_iff_eq_neg] at this
      rw [this]
      ext
      simp
    exact ⟨c, by rw [hc, h0]; simp [Symplectic.transvection]⟩

theorem span_linearMaps_eq_top (hg : 2 ≤ g) (hp : 2 * g < p) {s : Set E} (hs : s ∈ large p E) {L : Type}
    [Field L] {φ : Iwasawa p T →+* L} (hφ : ∀ a, φ a = 0 → (p : Iwasawa p T) ∣ a) (F : K.Fibre φ) :
    Submodule.span L (F.matrix '' linearMaps A s) = ⊤ := by
  have := K.isFree
  obtain ⟨t, V, hfull, e₀, h₀, h₁⟩ := exists_not_scalar A hα (n := g - 1) (by omega) (by omega)
  let C : Set (pairingStabilizer ρ t) := Subtype.val ⁻¹' (s ∩ ρ.hom.toMonoidHom.ker)
  let R := PowerSeries (ZMod p)
  have hspan := exists_pow_smul_mem_span (isClosed_pairingStabilizer ρ t) (by omega) V.rep
    (fun m => V.eventually _ (by simpa only [pow_succ'] using eventually_pow_dvd_point (pairing b t) (m + 1)))
    hfull h₀ h₁ (Filter.inter_mem hs (Large.ker_mem ρ.hom))
  have htop : Submodule.span (FractionRing R)
      (Set.range fun e : C => (V.rep e).map (algebraMap R (FractionRing R))) = ⊤ := by
    rw [eq_top_iff, ← Burnside.span_map_eq_top (algebraMap R (FractionRing R)) (x := id) (by simp),
      Submodule.span_le]
    rintro _ ⟨Y, rfl⟩
    obtain ⟨m, hm⟩ := hspan Y
    have h := Submodule.span_le_restrictScalars R (FractionRing R) _
      (Submodule.apply_mem_span_image_of_mem_span (Algebra.linearMap R (FractionRing R)).mapMatrix hm)
    rw [Set.image_image, Set.image_eq_range, map_smul, ← algebraMap_smul (FractionRing R)] at h
    exact (Submodule.smul_mem_iff _ ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2
      (pow_ne_zero m PowerSeries.X_ne_zero))).1 h
  obtain ⟨c, hc⟩ := (Burnside.span_eq_top_iff_discriminant_ne_zero _).1 htop
  choose f hf using fun i => (A.isSemilinear (c i)).exists_linearMap fun x =>
    b.injective <| Multiplicative.toAdd.injective <| by
      rw [hα, show ρ.hom (c i) = 1 from (c i).2.2, one_mulVec]
  let d := (Matrix.of fun i j => K.trace (f i * f j)).det
  have hV : Burnside.discriminant (fun i => V.rep (c i)) = point (pairing b t) d := by
    rw [RingHom.map_det]
    refine congrArg det (Matrix.ext fun i j => ?_)
    rw [of_apply, ← map_mul]
    exact V.trace_rep _ _ _ (fun v => by simp [hf]) (K.hasTrace_trace (f i * f j))
  have hF : Burnside.discriminant (fun i => F.matrix (f i)) = φ d := by
    rw [RingHom.map_det]
    refine congrArg det (Matrix.ext fun i j => ?_)
    rw [of_apply, ← map_mul]
    exact F.trace_matrix _
  have hd : φ d ≠ 0 := fun h => hc <| by
    obtain ⟨a, ha⟩ := hφ d h
    rw [Burnside.discriminant_map, hV, ha, map_mul, point_p, zero_mul, map_zero]
  have hrank : K.rank - 2 = g - 1 + (g - 1) := by
    rw [K.rank_eq_card (IsBasis.of_equiv b), Fintype.card_sum, Fintype.card_fin]
    omega
  rw [eq_top_iff, ← (Burnside.isUnit_discriminant_iff (by simp [hrank, sq]) _).1 (hF ▸ hd.isUnit)]
  exact Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨_, ⟨_, (c i).2.1, congrFun (hf i)⟩, rfl⟩)

end MainClauses.AnabelianReciprocity.Tower.First
