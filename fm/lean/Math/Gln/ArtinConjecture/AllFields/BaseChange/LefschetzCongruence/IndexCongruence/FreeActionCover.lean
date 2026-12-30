import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.OrbitLineBundles
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.CechDescent
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
noncomputable section
namespace ArtinAllFields.ComplexKTheory.IndexCongruence
open Topology Filter Act Multiplicative

section
variable {G W : Type} [Group G] [TopologicalSpace G]

theorem exists_desc [Finite G] [MetricSpace W] (a : Act G W) (hf : ∀ g h w, a.act g w = a.act h w → g = h) :
    ∃ ζ : W → W → G, (∀ g w, ζ (a.act g w) w = g) ∧ IsDesc a.π ζ := by
  choose ζ hζ using fun w' w => Finite.exists_min fun g => dist w' (a.act g w)
  have hc g : Continuous fun y : W × W => dist y.1 (a.act g y.2) :=
    continuous_fst.dist (a.cont.comp (continuous_const.prodMk continuous_snd))
  have h₁ g w : ∀ᶠ y in 𝓝 (a.act g w, w), ζ y.1 y.2 = g := by
    have := eventually_all.2 fun h : {h // g ≠ h} =>
      ((hc g).continuousAt (x := (a.act g w, w))).eventually_lt (hc h).continuousAt (by simpa using mt (hf _ _ w) h.2)
    exact this.mono fun y h => by_contra fun hn => (h ⟨_, Ne.symm hn⟩).not_ge (hζ _ _ _)
  have h₂ g w : ζ (a.act g w) w = g := (h₁ g w).self_of_nhds
  refine ⟨ζ, h₂, a.π.2, a.surj, fun x y h => ?_, fun x y z h h' => ?_⟩ <;> obtain ⟨g, rfl⟩ := a.π_eq.1 h.symm
  · simpa only [h₂] using h₁ g y
  · obtain ⟨g', rfl⟩ := a.π_eq.1 h'.symm
    rw [h₂, h₂, a.mul, h₂]

theorem cocycle_line [TopologicalSpace W] {a : Act G W} {ζ : W → W → G} (hζ : ∀ g w, ζ (a.act g w) w = g) {c : Cocycle G a.Orb} {β}
    (ht : IsTransitionCocycle a.π c β) (hβ : ∀ i x, c.φ i x ≠ 0 → TrivAt a.π ζ (β i) x) {χ : G →* ℂ} {κ : G →* Circle}
    (h : ∀ g, χ g = (κ g : ℂ)⁻¹) : c.line χ = a.line κ := by
  let v y i : ℂ := c.φ i (a.π y) * (κ (β i y) : ℂ)⁻¹
  have h₁ y : star (v y) ⬝ᵥ v y = 1 := by
    have : ∑ i, (c.φ i (a.π y) : ℂ) ^ 2 = 1 := by exact_mod_cast c.sum_sq _
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    have := (κ (β i y)).coe_ne_zero
    simp [v, conj_circle]; field_simp
  have h₂ : Continuous v := continuous_pi fun i => continuous_iff_continuousAt.2 fun y => by
    have hc : Continuous fun y => (c.φ i (a.π y) : ℂ) := by fun_prop
    by_cases h0 : c.φ i (a.π y) = 0
    · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      simpa [v, h0, Circle.norm_coe] using hc.norm.tendsto y
    · exact (hc.mul_const (κ (β i y) : ℂ)⁻¹).continuousAt.congr ((hβ i _ h0 y rfl).1.mono fun y' h => by simp [v, h])
  have : a.IsFrame κ ⟨fun y => ⟨v y, h₁ y⟩, by fun_prop⟩ := fun g y => by
    ext i
    by_cases h0 : c.φ i (a.π y) = 0; · simp [v, h0]
    have := (κ g).coe_ne_zero
    simp [v, (hβ i _ h0 _ (a.π_act g y)).2 y rfl, hζ]; field_simp
  rw [this.line, ln_eq_cls_mat, Cocycle.line]
  congr 1
  refine Matrix.ext fun i j => a.ext fun y => ?_
  show (c.φ i _ : ℂ) * c.φ j _ * χ (c.z i j) = v y i * star (v y j)
  by_cases hi : c.φ i (a.π y) = 0; · simp [v, hi]
  by_cases hj : c.φ j (a.π y) = 0; · simp [v, hj]
  have := (κ (β j y)).coe_ne_zero
  simp [v, ht i j y hi hj, h, conj_circle]; field_simp
end

variable {m : ℕ} {Γ : Type} [Group Γ]

structure IsLattice (s : Multiplicative (ZMod m) →* Γ) (Λ : AddChar (ZMod m → ℤ) Γ) : Prop where
  norm : Λ 1 = 1
  conj : ∀ g v, s g * Λ v = Λ (fun k => v (k - g.toAdd)) * s g

theorem exists_lattice {p n : ℕ} [Fact p.Prime] (L : Tr.Lifts p n Γ) : ∃ Λ, IsLattice (L.s 0) Λ ∧ Λ (Pi.single 0 1) = L.τ := by
  let τ k := MulAut.conj (L.s 0 (ofAdd k)) L.τ
  have hτ g k : MulAut.conj (L.s 0 g) (τ k) = τ (g.toAdd + k) := by simp [τ, mul_assoc]
  have hc i j : Commute (τ i) (τ j) := by
    have := Commute.map (x := L.τ) (y := τ (j - i)) (L.comm _) (MulAut.conj (L.s 0 (ofAdd i)))
    rwa [hτ, toAdd_ofAdd, add_sub_cancel] at this
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : AddChar (ZMod (p ^ (n + 1)) → ℤ) Γ, ∀ k j, Λ (Pi.single k j) = τ k ^ j :=
    ⟨AddChar.toAddMonoidHomEquiv.symm (AddMonoidHom.noncommPiCoprod (fun k => zmultiplesHom _ (Additive.ofMul (τ k)))
      fun i j _ x y => (hc i j).zpow_zpow x y), fun k j =>
      congrArg Additive.toMul (AddMonoidHom.noncommPiCoprod_single (fun k => zmultiplesHom _ (Additive.ofMul (τ k)))
        (hcomm := fun i j _ x y => (hc i j).zpow_zpow x y) k j)⟩
  have conj g v : L.s 0 g * Λ v = Λ (fun k => v (k - g.toAdd)) * L.s 0 g := by
    rw [← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply]
    induction v using Pi.single_induction with
    | zero => simp [← Pi.zero_def]
    | add u v hu hv => rw [Λ.map_add_eq_mul, map_mul, hu, hv, ← Λ.map_add_eq_mul]; rfl
    | single k j =>
      rw [hΛ, map_zpow, hτ, ← hΛ]
      congr 1; ext; simp [Pi.single_apply, sub_eq_iff_eq_add']
  have key (j : ℕ) : L.s 1 (ofAdd j) = Λ (∑ k ∈ Finset.range j, Pi.single k 1) * L.s 0 (ofAdd j) := by
    induction j with
    | zero => simp
    | succ j ih => simp [ih, Finset.sum_range_succ, Λ.map_add_eq_mul, hΛ, τ, L.gen 1, mul_assoc]
  refine ⟨Λ, ⟨?_, conj⟩, by simp [hΛ, τ]⟩
  have := key (p ^ (n + 1))
  simp only [ZMod.natCast_self, ofAdd_zero, map_one, mul_one] at this
  rw [this]; congr 1; ext k
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem k.val (Finset.mem_range.2 k.val_lt)]
  · simp
  · refine fun j hj h => Pi.single_eq_of_ne (fun e => h ?_) _
    rw [e, ZMod.val_cast_of_lt (Finset.mem_range.1 hj)]

theorem IsLattice.exists_desc [NeZero m] {s : Multiplicative (ZMod m) →* Γ} {Λ} (hΛ : IsLattice s Λ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {π : Y → X} {ζ : Y → Y → Multiplicative (ZMod m)} (d : IsDesc π ζ) (θ : Y → ZMod m → ℝ) (hθ : Continuous θ)
    (h : ∀ x y, π x = π y → ∃ (c : ℝ) (v : ZMod m → ℤ), ∀ k, θ x k - θ y (k - (ζ x y).toAdd) = c + v k) :
    ∃ Z, IsDesc π Z ∧ ∀ (x y) (c : ℝ) (v : ZMod m → ℤ), (∀ k, θ x k - θ y (k - (ζ x y).toAdd) = c + v k) → Z x y = Λ v * s (ζ x y) := by
  let δ g (y : Y × Y) k := (θ y.1 k - θ y.2 (k - g)) - (θ y.1 0 - θ y.2 (0 - g))
  let Z x y := Λ (fun k => round (δ (ζ x y).toAdd (x, y) k)) * s (ζ x y)
  have hZ x y (c : ℝ) (v : ZMod m → ℤ) (h : ∀ k, θ x k - θ y (k - (ζ x y).toAdd) = c + v k) : Z x y = Λ v * s (ζ x y) := by
    have : Λ (v + (-v 0) • 1) = Λ v := by rw [Λ.map_add_eq_mul, Λ.map_zsmul_eq_zpow, hΛ.norm, one_zpow, mul_one]
    simp only [Z, δ, h, ← this]
    congr 2; ext k; simp; rfl
  refine ⟨Z, ⟨d.cont, d.surj, fun x y e => ?_, fun x y z e e' => ?_⟩, hZ⟩ <;> obtain ⟨c, v, hv⟩ := h x y e
  · have : ∀ᶠ u in 𝓝 (x, y), ∀ k, round (δ (ζ x y).toAdd u k) = v k - v 0 := eventually_all.2 fun k => by
      have hc : Continuous fun u => δ (ζ x y).toAdd u k := by simp only [δ]; fun_prop
      simp only [round_eq_iff]
      refine hc.continuousAt.eventually_mem (Ico_mem_nhds ?_ ?_) <;> simp only [δ, hv] <;> simp
    filter_upwards [this, d.loc x y e] with u h₁ h₂
    simp only [Z, h₂, h₁, this.self_of_nhds]
  · obtain ⟨c', v', hv'⟩ := h y z e'
    rw [hZ _ _ _ _ hv, hZ _ _ _ _ hv', hZ x z (c + c') (v + fun k => v' (k - (ζ x y).toAdd))] <;> rw [← d.mul x y z e e']
    · rw [mul_assoc, ← mul_assoc (s _), hΛ.conj, Λ.map_add_eq_mul, map_mul]; simp only [mul_assoc]
    · intro k
      rw [toAdd_mul, ← sub_sub, Pi.add_apply, Int.cast_add]
      linear_combination hv k + hv' (k - (ζ x y).toAdd)

end ArtinAllFields.ComplexKTheory.IndexCongruence
