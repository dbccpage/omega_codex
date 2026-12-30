import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology
theorem exists_locallyConstant_left_additive_right_invariant {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [AddCommGroup A] (U C : Subgroup Q) (m : Q → A) (ad : ∀ u ∈ U, ∀ v ∈ U, m (u * v) = m u + m v)
    (lc : ∀ᶠ u in 𝓝 (1 : Q), u ∈ U ∧ m u = 0) (k : ∀ g, ∀ u ∈ U, g⁻¹ * u * g ∈ C → m u = 0) : ∃ μ : Q → A, IsLocallyConstant μ ∧ ∀ u ∈ U, ∀ f, ∀ c ∈ C, μ (u * f * c) = m u + μ f := by
  let s : Setoid Q := ⟨fun f f' => ∃ u ∈ U, ∃ c ∈ C, f' = u * f * c, fun f => ⟨1, U.one_mem, 1, C.one_mem, by simp⟩, fun {f f'} ⟨u, a, c, b, e⟩ => ⟨u⁻¹, inv_mem a, c⁻¹, inv_mem b, by rw [e]; group⟩,
    fun {f f' f''} ⟨u, a, c, b, e⟩ ⟨u', a', c', b', e'⟩ => ⟨u' * u, mul_mem a' a, c * c', mul_mem b b', by rw [e', e]; group⟩⟩
  have ex : ∀ f, ∃ u ∈ U, ∃ c ∈ C, f = u * (Quotient.mk s f).out * c := fun f => Quotient.mk_out (s := s) f
  choose w hw c hc e using ex
  have key : ∀ f g u d, (Quotient.mk s f).out = g → u ∈ U → d ∈ C → f = u * g * d → m u = m (w f) := by
    rintro f g u d hg a b h
    have h2 : u * g * d = w f * g * c f := h.symm.trans (hg ▸ e f)
    have := k g ((w f)⁻¹ * u) (mul_mem (inv_mem (hw f)) a) (by
      rw [show g⁻¹ * ((w f)⁻¹ * u) * g = g⁻¹ * (w f)⁻¹ * (u * g * d) * d⁻¹ by group, h2, show g⁻¹ * (w f)⁻¹ * (w f * g * c f) * d⁻¹ = c f * d⁻¹ by group]
      exact mul_mem (hc f) (inv_mem b))
    rw [← mul_inv_cancel_left (w f) u, ad _ (hw f) _ (mul_mem (inv_mem (hw f)) a), this, add_zero]
  have tr : ∀ u ∈ U, ∀ f, ∀ d ∈ C, m (w (u * f * d)) = m u + m (w f) := fun u a f d b => by
    rw [← ad u a _ (hw f)]
    refine (key (u * f * d) (Quotient.mk s f).out (u * w f) (c f * d) (congrArg Quotient.out (Quotient.sound (s := s) ⟨u⁻¹, inv_mem a, d⁻¹, inv_mem b, by group⟩)) (mul_mem a (hw f)) (mul_mem (hc f) b) ?_).symm
    conv_lhs => rw [e f]
    group
  refine ⟨fun f => m (w f), (IsLocallyConstant.iff_eventually_eq _).2 fun f => ?_, tr⟩
  rw [← map_mul_right_nhds_one f, eventually_map]
  exact lc.mono fun u h => by simpa [h.2] using tr u h.1 f 1 C.one_mem
theorem pairing_eq_zero_of_primitive {U R : Type} [Group U] [CommRing R] (m χ κ : U → R) (am : ∀ u v, m (u * v) = m u + m v) (ak : ∀ u v, κ (u * v) = κ u + κ v + m u * χ v) {g : ℕ} (a b : Fin g → U) (r : rel a b = 1) :
    ∑ i, (m (a i) * χ (b i) - m (b i) * χ (a i)) = 0 := by
  have m1 : m 1 = 0 := by simpa using am 1 1
  have mi : ∀ u, m u⁻¹ = -m u := fun u => eq_neg_of_add_eq_zero_left (by rw [← am, inv_mul_cancel, m1])
  have k1 : κ 1 = 0 := by simpa [m1] using ak 1 1
  have cm : ∀ x y, m (x * y * x⁻¹ * y⁻¹) = 0 := fun x y => by rw [am, am, am, mi, mi]; ring
  have ck : ∀ x y, κ (x * y * x⁻¹ * y⁻¹) = m x * χ y - m y * χ x := fun x y => by
    have := ak (x * y * x⁻¹ * y⁻¹) (y * x)
    rw [cm, show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by group, ak x y, ak y x] at this
    linear_combination -this
  have li : ∀ l : List U, (∀ z ∈ l, m z = 0) → m l.prod = 0 ∧ κ l.prod = (l.map κ).sum := fun l => by
    induction l with
    | nil => exact fun _ => ⟨m1, k1⟩
    | cons z l ih =>
      intro h
      obtain ⟨u, v⟩ := ih fun y o => h y (List.mem_cons_of_mem _ o)
      have z0 := h z List.mem_cons_self
      exact ⟨by rw [List.prod_cons, am, z0, u, add_zero], by rw [List.prod_cons, ak, z0, v]; simp⟩
  have := (li (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) fun z o => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 o; exact cm _ _).2
  rw [show (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1 from r, k1, List.map_ofFn, List.sum_ofFn] at this
  simpa [ck] using this.symm
end ProPGrothendieck.SO.FiniteOrbits₃
