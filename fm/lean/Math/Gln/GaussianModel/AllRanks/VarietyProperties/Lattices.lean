import Gln.GaussianModel.AllRanks.ModeratePlaces.Main
import Gln.GaussianModel.AllRanks.Chain.Structure
import Gln.GaussianModel.AllRanks.VarietyProperties.FarPlaceLattice
import Gln.GaussianModel.AllRanks.VarietyProperties.Positivity

noncomputable section
namespace Grand.Chain
open NumberField 𝔸 Far
open Matrix hiding vec
variable {n : ℕ} [HasField n] {c : Chain n} {g : GL (Fin n) 𝔸}

theorem Dwells.exists_linear (d : c.Dwells g) (f : c.IsFixed) : ∃ h ∈ linearGL n, c.Dwells h := by
  obtain ⟨z, a, b, l, h⟩ := d
  have stable : IsStable g := isStable_iff.2 fun x v => by
    obtain ⟨t, m⟩ := exists_between l
    obtain ⟨D, ne, A, e⟩ := Frames.exists_cast x
    obtain ⟨w, e⟩ := (h t m).2.le (f.int_mem_group 1 z ⟨D • x, Frames.isIntegral_of_cast e⟩ ((h t m).2.ge ⟨v, rfl⟩))
    change g.1 *ᵥ rat w = multIn n 𝔸 (D • x) *ᵥ g.1 *ᵥ rat v at e
    refine ⟨D⁻¹ • w, show g.1 *ᵥ rat (D⁻¹ • w) = multIn n 𝔸 x *ᵥ g.1 *ᵥ rat v from ?_⟩
    rw [map_smul, mulVec_smul, e, map_smul, smul_mulVec, inv_smul_smul₀ ne]
  obtain ⟨γ, m⟩ := stable.exists_linear
  refine ⟨_, m, z, a, b, l, fun t m => (h t m).imp_right fun e => e.trans ?_⟩
  rw [← (mulVec_surjective_iff_isUnit.2 γ.isUnit).range_comp]
  refine congrArg Set.range (funext fun v => ?_)
  rw [Units.val_mul, ← mulVec_mulVec]
  exact congrArg (g.1 *ᵥ ·) (funext ((algebraMap ℚ 𝔸).map_mulVec γ.1 v))
end Grand.Chain

namespace Grand.Place
open GaussianFoundations Maass Filter Topology MeasureTheory Toric Finset FarHeightComposite
open Lower (cube)
open Chow (of)
open Limit.Build (HasOrder maj)
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

def NullOnFibres (Y : Numbers (Exponent n) (2 * frank n)) (D : ℕ → Val (Exponent n) → ℝ) : Prop := ∀ Z (a : ℝ) H, IsPolytope Z →
  (∀ c : Chain n, Z c.val = a * c.z) → IsPolytope H → Tendsto (fun j => Y.num (of Z * of (D j) * of H ^ (2 * frank n - 2))) atTop (𝓝 0)

variable [NeZero n] {𝓖 : Setting L n}

variable (𝓖) in
theorem _root_.Grand.Setting.isPositive : ∀ᶠ s in atTop, Export.IsPositive (numbers 𝓖) s := Export.isPositive (seesChains (Value.hasChains 𝓖))

theorem sees_far {H : FarHeight (matrices L) n} (X : FarChains H) (mem : second H ∈ 𝓖.sights) {i} {χ : Test (Fin n) ℝ} (mass : ∫ x, χ x = 0)
    (edge : (𝓖.edge i).val = Chain.shrink 2 χ - χ) : ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) →
      ∃ x m, (X.chain x).HasMajorant φ m ∧ ∀ (E : Chain n → ℝ) (D : ℕ → Val (Exponent n) → ℝ), 0 ≤ E → (∀ j, IsToric (D j)) →
        (∀ ε > 0, ∀ᶠ j in atTop, ∀ (c : Chain n) m, c.IsFixed → c.HasMajorant φ m → |E c - D j c.val| ≤ ε * m) →
          NullOnFibres (numbers 𝓖) D → E (X.chain x) = 0 := by
  have values := Value.hasChains 𝓖
  have dim : 2 * frank n = 2 * frank n - 2 + 2 := by have := fieldRank_pos n; omega
  obtain ⟨ζ, χ, sign, mass, edge, pos⟩ : ∃ (ζ : Exponent n) (χ : Test (Fin n) ℝ), 0 ≤ χ 0 ∧ ∫ x, χ x = 0 ∧ ζ.val = Chain.shrink 2 χ - χ ∧
      0 < 𝓖.numbers.num (of (seg ζ) * of (cube 𝓖.edge) ^ (2 * frank n - 2 + 1)) := by
    have pos := edge_pos _ dim (one_pos.trans_eq 𝓖.vol_cube.symm) i
    refine (le_total 0 (χ 0)).elim (fun l => ⟨_, χ, l, mass, edge, pos⟩) fun l => ⟨-𝓖.edge i, -χ, by simpa, by simpa [integral_neg], by simp [edge, neg_add_eq_sub], ?_⟩
    rwa [seg_neg, Chow.of_sub (isToric_seg _) (isToric_lin _), of_lin, sub_zero]
  have leg (c : Chain n) : seg ζ (-c.val) = χ 0 * Real.log 2 * c.z := by
    rw [Chain.z, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_max_of_nonneg _ _ sign]
    simp [seg, edge, c.G_shrink two_ne_zero, mass]
  obtain ⟨j₁, C₁, -, size⟩ := H.scalars.size_of_gauge
  obtain ⟨j₂, C₂, bound⟩ := X.le_gauge
  refine ((eventually_hasPlaces values dim).and ((eventually_le_gauge (n := n) C₁ j₁).and (eventually_le_gauge (n := n) C₂ j₂))).exists.imp fun j ⟨B, l₁, l₂⟩ φ s => ?_
  replace bound (x ψ) : |(-(X.chain x).val) ψ| ≤ j * ψ.gauge j := (abs_neg _).trans_le ((bound x ψ).trans (l₂ ψ))
  let ρ : Central H.world (Exponent n) := ⟨(H.scalar 0 ·.val), fun _ => H.origin.on_scalar _, fun _ _ => H.origin.scalar_add .., H.rich_farHeight_constants⟩
  have tilt {ψ : Exponent n} {s} (h : (H.rho 0 ψ.val).Size s 0) : tiltHt 1 (ρ.auto ψ).1.graph ≤ s := by simpa using (InvertibleMatrixClass.size_matrixClass.1 h).tiltHt_le zero_le_one
  have far := seesFar 𝓖.isUnits 𝓖.stable ρ (e := H.emb) (second H).height.neutral (mem_heights mem) (fun {ψ a} h => by
      refine squeeze_zero (fun _ => disc_nonneg ..) (fun i => disc_triangle _ (InvertibleMatrixClass.emb H.emb (𝓖.u ψ i)) _) ?_
      have := (Lower.agree_of_sizes (h _ (mem_heights mem)))
      rw [← add_zero 0]
      refine .add (Tendsto.congr (fun i => ?_) this) ((𝓖.agrees mem ψ).mono_left Nat.hyperfilter_le_atTop)
      rw [Volume.tiltedCostHeight_eq zero_le_one, disc, ← Lower.emb_div]
      conv_rhs => rw [← InvertibleMatrixClass.matrixClass_rep (_ / _), InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.tilt_matrixClass, Auto.val_hom, ← Hom.map_graph]
      rfl)
    (ζ := ζ) (far := fun x => -(X.chain x).val)
    (fun ψ t => (tilt (size _)).trans ((l₁ _).trans (by grw [gauge_ratCast_smul, mul_left_comm])))
    (fun t => tilt ((H.origin.rhoHt_le_iff _).1 (by
      rw [show (t • ζ).val = (t : ℝ) • ζ.val from rfl, edge, smul_sub, H.rhoHt_dilate two_ne_zero (by simp [Chain.shrink_apply]) (by simp [integral_const_mul, mass]), mul_zero])))
    bound (fun x => by rw [leg, X.sharp, mul_zero])
    (X.rank_le.imp fun M h _ _ _ _ χ σ e _ _ _ l => h χ σ e (by simpa using l))
  let _ := X.space
  have := X.compact
  obtain ⟨x, u, sum, zero⟩ := exists_far_chain (κ := fun x => (⟨X.chain x, X.fixed x⟩ : {c : Chain n // c.IsFixed})) B (Eq.subst (motive := (SeesFar _ · _ _ _)) dim far) pos
    (fun _ => mul_nonneg (by simp) (Test.gauge_nonneg ..)) (s.mul_left _) (fun ψ => (X.continuous ψ).neg) bound
  refine ⟨x, u, by simpa [Chain.HasMajorant] using sum, fun F D p a near lim => zero (F ·.1) ⟨(p ·.1), _, fun j => (a j).comp (-.id _), fun ε e => ?_, fun P q => ?_⟩⟩
  · exact (near ε e).mono fun j l c u s => by simpa using l c.1 u c.2 (by simpa [Chain.HasMajorant] using s)
  · have z := (isPolytope_seg ζ).comp (-.id _)
    have := lim _ (χ 0 * Real.log 2) _ z (fun c => by simpa using leg c) (q.comp (-.id _))
    simp only [numbers, Numbers.comap_num, map_mul, map_pow, Chow.map_of _ (a _), Chow.map_of _ z.toric, Chow.map_of _ (q.comp _).toric] at this
    simpa using this


variable (two : 2 ≤ frank n)
include two

theorem NullOnFibres.smul {D} (h : NullOnFibres (numbers 𝓖) D) (t : ∀ j, IsToric (D j)) {g} (m : g ∈ linearGL n) :
    NullOnFibres (numbers 𝓖) fun j G => D j (G.comp (DistribSMul.toAddMonoidHom (Exponent n) g⁻¹)) := fun Z a H z e p => by
  let f := DistribSMul.toAddMonoidHom (Exponent n) g
  have act (x) : (numbers 𝓖).num (Chow.map f x) = 𝔸.absDet g ^ frank n * (numbers 𝓖).num x := by
    simp only [numbers, Numbers.comap_num, ← 𝓖.num_map two m, ← AlgHom.comp_apply, ← Chow.map_comp]
    exact congrArg (fun f => 𝓖.numbers.num (Chow.map f _)) (AddMonoidHom.ext (by simp [f]))
  have move (c : Chain n) : c.val.comp f = (g⁻¹ • c).val := AddMonoidHom.ext fun φ => by rw [Chain.smul_val, inv_inv]; rfl
  have back (G : Val (Exponent n)) : (G.comp f).comp (DistribSMul.toAddMonoidHom (Exponent n) g⁻¹) = G := AddMonoidHom.ext (by simp [f])
  have lim := (h _ a _ (z.comp f) (fun c => by simp only [move, e, Chain.smul_z]) (p.comp f)).const_mul (𝔸.absDet g ^ frank n)⁻¹
  rw [mul_zero] at lim
  refine lim.congr fun j => ?_
  rw [inv_mul_eq_iff_eq_mul₀ (pow_pos (𝔸.absDet_pos g) _).ne', ← act]
  simp only [map_mul, map_pow, Chow.map_of _ z.toric, Chow.map_of _ p.toric, Chow.map_of _ ((t j).comp _), back]

variable (𝓖)

theorem exists_dwells : ∀ᶠ s in atTop, ∀ g ∈ linearGL n, ∀ {D E}, Export.Approximates s D E → 0 ≤ E → NullOnFibres (numbers 𝓖) D →
    ∃ c : Chain n, c.IsFixed ∧ HasOrder s c ∧ c.Dwells g ∧ E c = 0 := by
  obtain ⟨H, C, e, inj⟩ := exists_small (matrices L) n
  obtain ⟨X, dwells⟩ := H.exists_farChains e inj
  obtain ⟨𝓗, mem⟩ := Setting.exists_large two {.second H}
  obtain ⟨j, χ, mass, edge⟩ := 𝓗.leg
  obtain ⟨r, -, e⟩ := Setting.num_eq_smul two 𝓗 𝓖
  obtain ⟨k, sees⟩ := sees_far X (Finset.singleton_subset_iff.1 mem) mass edge
  filter_upwards [Export.exists_majorant n k] with s h g m D E a pos null
  replace null : NullOnFibres (numbers 𝓗) D := fun Z b H z q p => by
    simpa only [numbers, Numbers.comap_num, e, LinearMap.smul_apply, smul_eq_mul, mul_zero] using (null Z b H z q p).const_mul r
  obtain ⟨φ, sum, under⟩ := h 1 le_rfl
  obtain ⟨x, _, major, sees⟩ := sees φ sum
  obtain ⟨g₀, m₀, d⟩ := (dwells x).choose_spec.exists_linear (X.fixed x)
  obtain ⟨h, lin, rfl⟩ : ∃ h ∈ linearGL n, h * g₀ = g := ⟨_, mul_mem m (inv_mem m₀), inv_mul_cancel_right ..⟩
  obtain ⟨K, move⟩ := Limit.Build.exists_majorant_smul h s
  refine ⟨_, (X.fixed x).smul lin, (move _ (under major).1).1, d.smul h,
    sees (fun c => E (h • c)) _ (fun c => pos (h • c)) (fun j => (a.toric j).comp (DistribSMul.toAddMonoidHom (Exponent n) h⁻¹)) (fun ε p => ?_) (null.smul two a.toric lin)⟩
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p K
  filter_upwards [a.near δ q] with j near c m f hm
  obtain ⟨o, b⟩ := under hm
  rw [show c.val.comp (DistribSMul.toAddMonoidHom (Exponent n) h⁻¹) = (h • c).val from AddMonoidHom.ext fun φ => (c.smul_val h φ).symm]
  grw [near _ (f.smul lin) (move c o).1, (move c o).2, ← b]
  nlinarith [o.nonneg]

theorem _root_.Grand.Setting.lattices_count : ∀ᶠ s in atTop, ∀ g ∈ linearGL n, ∀ D E, Export.Approximates s D E → 0 ≤ E →
    (∀ c : Chain n, c.IsFixed → HasOrder s c → c.Dwells g → 0 < E c) → ∀ Z, IsPolytope Z → (∀ c : Chain n, c.IsFixed → Z c.val = c.z) →
      ∃ H, IsPolytope H ∧ ∃ r > 0, Tendsto (fun j => (numbers 𝓖).num (of Z * of (D j) * of H ^ (2 * frank n - 2))) atTop (𝓝 r) := by
  filter_upwards [exists_dwells 𝓖 two, 𝓖.isPositive] with s h (y : Export.IsPositive (numbers 𝓖) s) g m D E a pos lt Z z e
  by_contra! no
  obtain ⟨c, f, o, d, zero⟩ := h g m a pos fun Z' b H z' e' p => by
    obtain ⟨r, l, t⟩ := y.exists_tendsto p z a pos
    obtain rfl : r = 0 := le_antisymm (not_lt.1 (no H p r · t)) l
    simpa only [y.eq_mul p (a := b) z.toric z'.toric (fun c f => by rw [e c f, e']) (a.toric _), mul_zero] using t.const_mul b
  exact (lt c f o d).ne' zero
end Grand.Place
