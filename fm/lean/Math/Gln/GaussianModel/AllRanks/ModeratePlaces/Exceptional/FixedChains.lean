import Gln.GaussianModel.AllRanks.ModeratePlaces.Exceptional.ScalarOrders
import Gln.GaussianModel.AllRanks.SmallDirections.SubfieldValuations
import Gln.GaussianModel.AllRanks.Chain.Fixed

namespace Grand.FarPlace

open Filter Topology 𝔸 Scalar Finset Matrix NumberField IsDedekindDomain Weil

variable {n : ℕ} {M C X : ℝ} {I K : Type} [Field K] [NumberField K]

theorem rationalGL_mulVec_addr (γ : GL (Fin n) ℚ) (X u) : (ratGL γ).1 *ᵥ addr X u = addr X (γ.1 *ᵥ u) := by
  have (u : Fin n → ℚ) : addr X u = ((X⁻¹, 1) : 𝔸) • rat u := by ext <;> simp [addr_apply, rat, div_eq_inv_mul]
  rw [this, this, mulVec_smul, rationalGL_mulVec]

namespace Deep
variable (s : Deep n M)

def Keeps (A : Matrix (Fin n) (Fin n) ℚ) : Prop := ∀ t t', s.vec t' = A *ᵥ s.vec t → s.w t' = s.w t

theorem vec_bijective : Function.Bijective s.vec :=
  have u : IsUnit (s.b.map ((↑) : ℤ → ℚ)) := by
    rw [isUnit_iff_isUnit_det, ← Int.cast_det]; exact Ne.isUnit (Int.cast_ne_zero.2 (abs_pos.1 (s.det ▸ mod_cast s.prime.pos)))
  ⟨mulVec_injective_of_isUnit u, mulVec_surjective_iff_isUnit.2 u⟩

theorem tsum_smul {γ : GL (Fin n) ℚ} (h : s.Keeps γ.1) (T : Finset (Fin n → ℚ)) (φ : Test (Fin n) ℝ) :
    ∑' t, s.term (T.image (γ.1 *ᵥ ·)) (ratGL γ • φ) t = ∑' t, s.term T φ t := by
  have inj := mulVec_injective_of_isUnit γ.isUnit
  obtain ⟨e, eq⟩ : ∃ e : Equiv.Perm (Fin n → ℚ), ∀ t, s.vec (e t) = γ.1 *ᵥ s.vec t :=
    let v := Equiv.ofBijective _ s.vec_bijective
    ⟨(v.trans (.ofBijective _ ⟨inj, mulVec_surjective_iff_isUnit.2 γ.isUnit⟩)).trans v.symm, fun _ => v.apply_symm_apply _⟩
  refine (e.tsum_eq _).symm.trans (tsum_congr fun t => ?_)
  simp only [term, eq, h _ _ (eq t), inj.mem_finset_image, Test.act_apply]
  rw [← rationalGL_mulVec_addr, mulVec_mulVec, Units.inv_mul, one_mulVec]

def IsLinear [HasField n] : Prop := ∀ c : (Fld n)ˣ, IntegralAt c.1 s.p → IntegralAt c.1⁻¹ s.p → s.Keeps (mult n c.1)

end Deep

variable [HasField n] [NeZero n]

theorem Deep.From.isLinear {s : Deep n M} {S : SmallDir n C X K} {𝔭} (h : s.From S 𝔭) (inj : Function.Injective S.site) {E : Type} [Field E] (e : K →+* E)
    (f : Fld n →+* E) (lin : ∀ c t, e (S.site (mult n c *ᵥ t)) = f c * e (S.site t)) : s.IsLinear := fun c a b t t' eq => h.congr <| by
  have (c : Fld n) : ∃ y, e y = f c := ⟨S.site (mult n c *ᵥ 1) / S.site 1, by
    rw [map_div₀, lin, mul_div_cancel_right₀ _ ((map_ne_zero e).2 ((map_ne_zero_iff _ inj).2 one_ne_zero))]⟩
  choose g lift using this
  obtain ⟨ι, lift⟩ : ∃ ι : Fld n →+* K, ∀ c, e (ι c) = f c :=
    ⟨.mk' ⟨⟨g, e.injective (by simp [lift])⟩, fun _ _ => e.injective (by simp [lift])⟩ fun _ _ => e.injective (by simp [lift]), lift⟩
  rw [eq, show S.site (mult n c.1 *ᵥ s.vec t) = ι c * S.site (s.vec t) from e.injective (by rw [lin, map_mul, lift]), map_mul,
    (a ι 𝔭 h.char).antisymm ((inv_le_one₀ (by simp)).1 (by simpa using b ι 𝔭 h.char)), one_mul]

theorem isFixed {𝒱 : Ultrafilter I} {s : I → Deep n M} (p : 0 < M) (x : Tendsto (fun i => (s i).X) 𝒱 atTop) (lin : ∀ i, (s i).IsLinear) {c : Chain n}
    (T : I → Finset (Fin n → ℚ)) (lim : ∀ T' ≥ T, ∀ φ : Exponent n, Tendsto (fun i => ∑' t, (s i).term (T' i) φ t) 𝒱 (𝓝 (c.val φ))) : c.IsFixed := fun a φ => by
  let T' i := T i ∪ (T i).image ((unitsMulGL n a)⁻¹.1 *ᵥ ·)
  refine tendsto_nhds_unique_of_eventuallyEq (lim (fun i => (T' i).image ((unitsMulGL n a).1 *ᵥ ·)) (fun i t m => ?_) _) (lim T' (fun _ => subset_union_left) φ) ?_
  · exact mem_image.2 ⟨_, mem_union_right _ (mem_image_of_mem _ m), by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  filter_upwards [(tendsto_prime p x).eventually ((eventually_integralAt a.1).and (eventually_integralAt a.1⁻¹))] with i h
  rw [Exponent.val_act, multGL_eq]
  exact (s i).tsum_smul (γ := unitsMulGL n a) (val_unitsMulGL n a ▸ lin i a h.1 h.2) _ φ.val

end Grand.FarPlace
