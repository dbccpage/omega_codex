import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps

open Filter Matrix Function NumberField
open GaussianFoundations.Ideles (Class pos real)
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique.IdeleClassHilbertNinety

theorem sep (h1 : St_char) (A : Cpt) (c : ∀ a b : A, a * b = b * a) (a : A) (h : ∀ ψ : A →ₜ* Circle, ψ a = 1) : a = 1 := by
  refine isConj_one_left.1 ((h1 A).2.2.1 a 1 fun f hf => ?_)
  have := ((h1 A).1 f).1 hf
  clear hf
  induction this using AddSubmonoid.closure_induction with
  | zero => rfl
  | add f g _ _ p q => simp only [Pi.add_apply, p, q]
  | mem f m =>
    obtain ⟨d, ρ, ⟨p, i⟩, rfl⟩ := m
    let o : Fin d := ⟨0, p⟩
    have s (g : A) : (ρ g).1 = (ρ g).1 o o • 1 := by
      obtain ⟨z, e⟩ := i (ρ g).1 fun b _ => by rw [Commute, SemiconjBy, ← val_mul, ← val_mul, c]
      rw [e]; simp
    have m (g b : A) : (ρ (g * b)).1 o o = (ρ g).1 o o * (ρ b).1 o o := by
      rw [val_mul]; nth_rw 1 [s g]; simp
    have n (g : A) : ‖(ρ g).1 o o‖ = 1 := by
      have := m g⁻¹ g
      rw [inv_mul_cancel, val_one, val_inv, conjTranspose_apply, one_apply_eq] at this
      have := congrArg norm this
      rw [norm_one, norm_mul, norm_star] at this
      nlinarith [norm_nonneg ((ρ g).1 o o)]
    let ψ : A →ₜ* Circle :=
      { toFun g := ⟨(ρ g).1 o o, mem_sphere_zero_iff_norm.2 (n g)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' g b := Subtype.ext (m g b)
        continuous_toFun := ((continuous_mats ρ).matrix_elem o o).subtype_mk _ }
    have : (ρ a).1 o o = 1 := congrArg Subtype.val (h ψ)
    rw [tr, tr, s a, this, val_one, one_smul]

theorem factor (h1 : St_char) (h44 : St_dual) (A : Cpt) (c : ∀ a b : A, a * b = b * a) (D : A →ₜ* A) (χ : A →ₜ* Circle) (h : componentMapKernel D ≤ componentMapKernel χ) :
    ∃ ψ : A →ₜ* Circle, ∀ a, χ a = ψ (D a) := by
  let Q := A.quot (componentMapKernel D) (isClosed_continuousHomKer D)
  let Y : Subgroup (Q →* Circle) :=
    { carrier := {y | ∃ ψ : A →ₜ* Circle, ∀ a : A, y (QuotientGroup.mk a) = ψ (D a)}
      one_mem' := ⟨1, fun _ => rfl⟩
      mul_mem' := fun ⟨p, e⟩ ⟨q, e'⟩ => ⟨p * q, fun a => by rw [MonoidHom.mul_apply, e, e']; rfl⟩
      inv_mem' := fun ⟨p, e⟩ => ⟨p⁻¹, fun a => by rw [MonoidHom.inv_apply, e]; rfl⟩ }
  refine (h44 Q Y fun y ⟨ψ, e⟩ => ?_).2 (fun a k => ?_) (desc _ χ h).toMonoidHom (desc _ χ h).continuous
  · exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ((ψ.continuous.comp D.continuous).congr fun a => (e a).symm)
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    refine (QuotientGroup.eq_one_iff a).2 (sep h1 A c _ fun ψ => ?_)
    exact k (desc _ (ψ.comp D) fun b m => by rw [mem_continuousHomKer_iff] at m ⊢; show ψ (D b) = 1; rw [m, map_one]).toMonoidHom ⟨ψ, fun _ => rfl⟩

variable {E : Type} [Field E] [NumberField E]

def C1 (E : Type) [Field E] [NumberField E] : Subgroup (Class E) where
  carrier := {c | pos c = 0}
  one_mem' := by simp
  mul_mem' a b := by simp_all
  inv_mem' a := by simp_all

instance : CompactSpace (C1 E) := isCompact_iff_compactSpace.1 (GaussianFoundations.Ideles.Facts.isCompact_preimage_pos (K := E) (isCompact_singleton (x := 0)))

theorem div_mem (c : Class E) : c / real E (pos c) ∈ C1 E := by show pos _ = 0; simp
def toNormOneClass₂ : Class E →ₜ* C1 E where
  toFun c := ⟨c / real E (pos c), div_mem c⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [GaussianFoundations.Ideles.real_add, mul_div_mul_comm])
  continuous_toFun := Continuous.subtype_mk (continuous_id.div' (GaussianFoundations.Ideles.continuous_real.comp GaussianFoundations.Ideles.continuous_pos)) div_mem

theorem factor_class (h1 : St_char) (h44 : St_dual) (n : Class E →ₜ* Class E) (p : ∀ c, pos (n c) = pos c) (r : ∀ t, n (real E t) = real E t)
    (χ : HCh E) (h : ∀ c, n c = c → χ c = 1) : ∃ ψ : HCh E, χ = ψ.comp n / ψ := by
  let D : Class E →ₜ* Class E := n / ContinuousMonoidHom.id _
  have d (c) : D c = n c / c := rfl
  have t (c) : (toNormOneClass₂ (D c)).1 = D c := by show D c / real E (pos (D c)) = _; simp [d, p]
  obtain ⟨ψ, e⟩ := factor h1 h44 ⟨C1 E⟩ (fun a b => mul_comm a b) (toNormOneClass₂.comp (D.comp (incl _))) (χ.comp (incl _)) fun a m => by
    have := congrArg Subtype.val (mem_continuousHomKer_iff.1 m)
    exact h a.1 (div_eq_one.1 ((t a.1).symm.trans this))
  refine ⟨ψ.comp toNormOneClass₂, ContinuousMonoidHom.ext fun c => ?_⟩
  have : χ (c / real E (pos c)) = ψ (toNormOneClass₂ (D (c / real E (pos c)))) := e (toNormOneClass₂ c)
  rw [map_div, h _ (r _), div_one, map_div D, d (real ..), r, div_self', div_one, d, map_div, map_div] at this
  exact this

theorem prod_orbits {α M : Type} [CommMonoid M] (σ : α → α) {p : ℕ} (hp : p.Prime) (per : ∀ w, σ^[p] w = w) (c : α → M) (S : Finset α)
    (inv : ∀ w ∈ S, σ w ∈ S) (fix : ∀ w ∈ S, σ w = w → c w = 1) (orb : ∀ w ∈ S, ∏ k ∈ Finset.range p, c (σ^[k] w) = 1) : ∏ w ∈ S, c w = 1 := by
  classical
  have := Fact.mk hp
  induction S using Finset.strongInduction with | H S ih
  obtain rfl | ⟨w, m⟩ := S.eq_empty_or_nonempty
  · simp
  let O := (Finset.range p).image fun k => σ^[k] w
  have it (k) : σ^[k] w ∈ S := by induction k with | zero => exact m | succ k i => rw [iterate_succ_apply']; exact inv _ i
  have mo (k) : σ^[k] w ∈ O := Finset.mem_image.2 ⟨k % p, Finset.mem_range.2 (Nat.mod_lt _ hp.pos), IsPeriodicPt.iterate_mod_apply (per w) k⟩
  have sub : O ⊆ S := Finset.image_subset_iff.2 fun k _ => it k
  rw [← Finset.prod_sdiff sub, ih (S \ O) (Finset.sdiff_ssubset sub ⟨w, mo 0⟩) ?_ (fun u h => fix u (Finset.mem_sdiff.1 h).1)
    (fun u h => orb u (Finset.mem_sdiff.1 h).1), one_mul]
  · by_cases f : σ w = w
    · refine Finset.prod_eq_one fun u h => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      rw [iterate_fixed f]; exact fix w m f
    · rw [Finset.prod_image, orb w m]
      rw [Finset.coe_range, ← minimalPeriod_eq_prime (per w) f]
      exact iterate_injOn_Iio_minimalPeriod
  · intro u h
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 h
    refine Finset.mem_sdiff.2 ⟨inv u a, fun k => b ?_⟩
    obtain ⟨k, -, e⟩ := Finset.mem_image.1 k
    have := mo (p - 1 + k)
    rwa [iterate_add_apply, e, ← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le, per] at this

end GeneralLinearForms.Unique.IdeleClassHilbertNinety
