import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Heisenberg
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspSequence
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingLayers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open LObject LObject.Cusp

variable {p : ℕ} [Fact p.Prime]

theorem exists_constant_on_loops {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}
    (h : IsSurfacePresentation a b c) (hn : n ≠ 0) {U : Subgroup G} (hU : IsOpen (U : Set G))
    {f f' : U → ℚ_[p]} (hf : IsClass f) (hf' : IsClass f')
    (vanish : ∀ y ∈ loops c, ∀ u : U, u.1 ∈ Subgroup.zpowers y → f u = 0 ∧ f' u = 0) :
    ∃ (ψ : G → ℚ_[p]) (κ : ℚ_[p]), IsHomogeneous ψ ∧ IsHeisenbergLift f f' (ψ ·) ∧
      ∀ y ∈ loops c, ψ y = κ := by
  have := U.quotient_finite_of_isOpen hU
  let _ := Fintype.ofFinite (G ⧸ U)
  obtain ⟨m, h₀, hm⟩ := exists_forall_zpow_mem (ℓ := p) U
  obtain ⟨z, hz⟩ := exists_isHeisenbergLift h hn hU hf hf'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : G → ℚ_[p], ψ = fun x => z ⟨x ^ m, hm x⟩ / m := ⟨_, rfl⟩
  have homogeneous : IsHomogeneous ψ := hψ ▸ ⟨(hz.continuous.comp (by fun_prop)).div_const _, fun x k => by
    rw [← mul_div_assoc, ← hz.map_zpow]
    exact congrArg (z · / (m : ℚ_[p])) (Subtype.ext (zpow_comm x k m))⟩
  have restrict (u : U) : ψ u = z u := by
    rw [hψ, div_eq_iff h₀, mul_comm, ← hz.map_zpow]
    rfl
  have central (y) (hy : y ∈ loops c) (u : U) : ψ (u.1⁻¹ * y * u) = ψ y := by
    obtain ⟨h₁, h₂⟩ := vanish y hy ⟨_, hm y⟩ ⟨m, rfl⟩
    have : (⟨_, hm (u.1⁻¹ * y * u)⟩ : U) = u⁻¹ * ⟨_, hm y⟩ * u := Subtype.ext (inv_conj_zpow ..)
    simp only [hψ, this, hz.map_mul, hz.map_inv, hf.map_mul, hf.map_inv, hf'.map_mul, hf'.map_inv, h₁, h₂]
    ring
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin n → G ⧸ U → ℚ_[p], ∀ i (d : G), γ i d = ψ (d⁻¹ * c i * d) := by
    refine ⟨fun i s => ψ (s.out⁻¹ * c i * s.out), fun i d => ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U d
    simpa only [hu, mul_inv_rev, mul_assoc] using central _ ⟨i, d, rfl⟩ u
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[p], n * Fintype.card (G ⧸ U) * κ = ∑ i, ∑ s, γ i s :=
    ⟨_, mul_div_cancel₀ _ (by simp [hn])⟩
  obtain ⟨θ, hθ, values⟩ := exists_isAdditiveOn h hU (fun i s => γ i s - κ)
    (fun i => QuotientGroup.forall_mk.2 fun d => by simp [hγ, mul_assoc]) (by simp [← hκ, mul_assoc])
  have continuous := homogeneous.continuous.sub hθ.continuous
  refine ⟨fun x => ψ x - θ x, κ, ⟨continuous, by simp [homogeneous.map_zpow, hθ.map_zpow, mul_sub]⟩,
    ⟨hf, hf', continuous.comp continuous_subtype_val, fun u v => ?_⟩, ?_⟩
  · simp only [restrict, hz.map_mul]
    rw [Subgroup.coe_mul, hθ.map_mul _ u.2 _ v.2]
    ring
  · rintro _ ⟨i, d, rfl⟩
    simp only [values, hγ, sub_sub_cancel]

variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {X' : Extension Y.L} (F : Y.Filling X')

theorem map_mem_geometric (r : Y.R) : F.map r ∈ X'.Δ ↔ r.1 ∈ X.Δ :=
  (F.proj_map r).congr_left.trans (Y.mem_ker_proj r)

def completion : (cover Y).toSubgroup →* X'.Δ :=
  .mk' (fun u => ⟨F.map ⟨u.1.1, u.2⟩, (map_mem_geometric F _).2 u.1.2⟩)
    fun _ _ => Subtype.ext (map_mul F.map ⟨_, _⟩ ⟨_, _⟩)

theorem continuous_completion : Continuous (completion F) :=
  (F.continuous.comp (continuous_subtype_val.subtype_val.subtype_mk _)).subtype_mk _

theorem completion_surjective : Function.Surjective (completion F) := fun ⟨x, hx⟩ => by
  obtain ⟨r, rfl⟩ := F.surjective x
  exact ⟨⟨⟨r, (map_mem_geometric F r).1 hx⟩, r.2⟩, rfl⟩

theorem completion_cuspidal (u : (cover Y).toSubgroup) (hu : u.1.1 ∈ X.cuspidal) :
    completion F u = 1 := Subtype.ext (Weights.Filling.map_cuspidal F _ hu)

theorem cupProduct_eq_mul (Q : Presentation X') (hQ : Q.n = 0) {f f' l l' : X'.Δ → ℚ_[p]} {y z}
    (hy : IsHeisenbergLift (fun u => f (completion F u)) (fun u => f' (completion F u)) y)
    (hz : IsHeisenbergLift (fun u => l (completion F u)) (fun u => l' (completion F u)) z) {t : ℚ_[p]}
    (h : ∀ u, u.1.1 ∈ X.cuspidal → y u = t * z u) :
    cupProduct Q.a Q.b f f' = t * cupProduct Q.a Q.b l l' := by
  have : CompactSpace (cover Y).toSubgroup := isCompact_iff_compactSpace.1 (cover Y).isClosed.isCompact
  let N : Subgroup (cover Y).toSubgroup :=
    { carrier := {u | completion F u = 1 ∧ y u = t * z u}
      one_mem' := by simp [hy.map_one, hz.map_one]
      mul_mem' := fun hu hv => by simp [hy.map_mul, hz.map_mul, hu.1, hu.2, hv.1, hv.2, mul_add]
      inv_mem' := fun hu => by simp [hy.map_inv, hz.map_inv, hu.1, hu.2] }
  have closed : IsClosed (N : Set (cover Y).toSubgroup) :=
    (isClosed_eq (continuous_completion F) continuous_const).and
      (isClosed_eq hy.continuous (continuous_const.mul hz.continuous))
  have kernel (u) (hu : completion F u = 1) : y u = t * z u := by
    obtain ⟨v, hv, e⟩ := Weights.Filling.mem_of_map_eq_one F
      (N.map (X.Δ.subtype.comp (Subgroup.subtype _)))
      (continuous_subtype_val.subtype_val.isClosedMap _ closed)
      (fun r hr => ⟨⟨⟨r, (map_mem_geometric F r).1 (Weights.Filling.map_cuspidal F r hr ▸ one_mem _)⟩,
        r.2⟩, ⟨completion_cuspidal F _ hr, h _ hr⟩, rfl⟩) ⟨u.1.1, u.2⟩ (congrArg Subtype.val hu)
    obtain rfl : v = u := Subtype.ext (Subtype.ext e)
    exact hv.2
  choose s hs using completion_surjective F
  simpa only [hy.map_commutators, hz.map_commutators, cupProduct, hs] using
    kernel (List.ofFn fun i => s (Q.a i) * s (Q.b i) * (s (Q.a i))⁻¹ * (s (Q.b i))⁻¹).prod (by
      simpa [surfaceWord, map_list_prod, Function.comp_def, hs, List.ofFn_eq_nil_iff.2 hQ]
        using Q.isPresentation.1)

include F in
theorem isMultiplier_of_actsOnCusps (hX : X.IsHyperbolic) {P : Presentation X} (hP : P.n ≠ 0)
    {ε : GaloisGroup K →ₜ* ℤ_[p]ˣ} (hε : P.ActsOnCusps p ε) (Q : Presentation X') (hQ : Q.n = 0) :
    IsMultiplier Q fun σ => ε (Y.restrict σ) := by
  refine F.surjective.forall.2 fun r f f' hf hf' => ?_
  obtain ⟨ψ, κ, hψ, lift, constant⟩ := exists_constant_on_loops P.isPresentation hP (cover Y).isOpen
    (hf.comp _ (continuous_completion F)) (hf'.comp _ (continuous_completion F)) fun y hy u hu => by
      rw [completion_cuspidal F u ((mem_cuspidal p P).2
        ⟨y, hy, (mem_closure_iff_isPower p).1 (subset_closure hu)⟩)]
      exact ⟨hf.map_one, hf'.map_one⟩
  let α : (cover Y).toSubgroup →* (cover Y).toSubgroup :=
    ((MulAut.conjNormal r.1).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _
      fun u => Y.R.mul_mem (Y.R.mul_mem r.2 u.2) (Y.R.inv_mem r.2)
  have equivariant (u) : completion F (α u) = MulAut.conjNormal (F.map r) (completion F u) :=
    Subtype.ext (show F.map (r * ⟨u.1.1, u.2⟩ * r⁻¹) = _ by rw [map_mul, map_mul, map_inv]; rfl)
  have pullback := lift.comp α (((continuous_conjNormal _ _).comp continuous_subtype_val).subtype_mk _)
  simp only [equivariant] at pullback
  refine cupProduct_eq_mul F Q hQ pullback lift fun u hu => ?_
  obtain ⟨y, hy, t, power⟩ := (mem_cuspidal p P).1 hu
  obtain ⟨y', hy', -, image⟩ := exists_isPower_conjNormal hX hε r hy
  refine (power.apply (hψ.comp (MulAut.conjNormal r.1).toMonoidHom (continuous_conjNormal _ _))).trans ?_
  simp only [MulEquiv.coe_toMonoidHom, image.apply hψ, power.apply hψ, constant _ hy, constant _ hy',
    F.proj_map, Y.restrict_proj, mul_left_comm]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
