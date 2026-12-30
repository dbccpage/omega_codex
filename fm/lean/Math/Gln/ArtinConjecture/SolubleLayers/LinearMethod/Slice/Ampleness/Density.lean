import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.Representations
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceAmpleness
open Matrix MatRep Function R.Setting.PointWeights
open G (Distinct New Spec SkewPair rk)
open G.Base (InducedSubgroupH bdd_union bdd_range xi_eq_one_of_mem eps_eq_one_of_mem conj_mem_of_mem)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {κ O O' ι σ : Type} [Field κ] [Infinite κ] [CharP κ p]
  [CommRing O] [CommRing O'] {v : Marked p} {w : ι → Marked p} {z : σ → Marked p} {c : ι → ι} {b : Bool} {F T : Set (Place p)}
  {I : Type}
open Submodule
namespace AnticyclotomicAxisPoint
variable (P : AnticyclotomicAxisPoint M κ)

abbrev Z (b : Bool) (T : Set (Place p)) := (P.U b).cocycles P.A T

abbrev B (b : Bool) := LinearMap.range (cobd (P.U b).lin)

def fz (v : Marked p) : (D.GK → ZMod p → κ) →ₗ[κ] κ := ⟨⟨fun k => k (fr D v) (P.idx v), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def sz (v : Marked p) : (D.GK → ZMod p → κ) →ₗ[κ] κ := ⟨⟨fun k => k (ArtinSoluble.Lines.inK D.K v.τ) (P.idx v), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem fz_apply (k) : P.fz v k = k (fr D v) (P.idx v) := rfl
theorem sz_apply (k) : P.sz v k = k (ArtinSoluble.Lines.inK D.K v.τ) (P.idx v) := rfl

instance : FiniteDimensional κ (P.Z b P.S) := Bundle.finiteDim D.K_le_E P.level (P.isRep b) le_rfl

section
variable {P} {k : D.GK → ZMod p → κ}
theorem cocycle_mul (h : k ∈ P.Z b T) (x y : D.GK) : k (x * y) = k x + P.U b x *ᵥ k y := h.mul x y

theorem PassesThroughLine₂.U_τ (h : P.PassesThroughLine₂ b v) : P.U b (ArtinSoluble.Lines.inK D.K v.τ) = 1 := (lined (w := fun _ : Unit => v) (fun _ _ _ => rfl) fun _ => h).τ_eq ()

theorem PassesThroughLine₂.cobd (h : P.PassesThroughLine₂ b v) (hk : k ∈ P.B b) : P.sz v k = 0 ∧ P.fz v k = 0 := by
  obtain ⟨y, e⟩ := Bundle.mem_range_iff.1 hk
  simp [sz_apply, fz_apply, e, h.row, h.U_τ]

theorem PassesThroughLine₂.sz_eq (h : P.PassesThroughLine₂ b v) (hk : k ∈ P.Z b T) (n : v.w ∉ T) : P.sz v k = 0 := congrFun (hk.unr _ (Bundle.τ_mem h.deep n)) _
end

theorem η_H {γ : D.GK} (h : γ ∈ InducedSubgroupH D.toR) : P.η γ = 1 := h.1.2 _ P.η

theorem U_H (b : Bool) {γ : D.GK} (h : γ ∈ InducedSubgroupH D.toR) : P.U b γ = 1 := by simp [P.U_K1 b (g := γ) h.1.1, P.η_H h, xi_eq_one_of_mem (γ := γ.1) h]

theorem exists_central : ∃ (z : D.GK) (ζ : κˣ), ¬ IsOfFinOrder ζ ∧ (ζ : κ) ≠ (ζ⁻¹ : κˣ) ∧ (∀ g, z * g * z⁻¹ * g⁻¹ ∈ InducedSubgroupH D.toR) ∧
    ∀ b, P.U b z = (ζ : κ) • 1 ∧ P.U b (D.cK z) = (ζ⁻¹ : κˣ).1 • 1 := by
  obtain ⟨u, hu, z, hz, n⟩ := P.sound.ram
  have k := wt_ramKer (D := D.toR) (I_le_ramKer _ hu ⟨hz, z.2⟩)
  have z1 := (k 0).1
  have z4 (j : ZMod p) : D.ξ j z = 1 := congrArg Prod.fst (k j).2
  simp only [twistCharacter_point_eq, ← Units.val_pow_eq_pow_val, Ne, Units.val_eq_one] at n
  refine ⟨z, P.η z, by simpa [isOfFinOrder_iff_pow_eq_one] using n, fun e => n 2 two_pos (by rw [pow_two, mul_eq_one_iff_eq_inv]; exact Units.ext e),
    fun g => ⟨(comm_mem_Ab z1 g.2).1, fun j => ((comm_mem_Ab z1 g.2).2 j).trans (by rw [(k _).2, (k _).2, div_self'])⟩, fun b => ⟨?_, ?_⟩⟩
  · simp [P.U_K1 b z1, smul_one_eq_diagonal, z4]
  · simp [P.U_K1 b (g := D.cK z) (D.conj_mem_K1 D.c_mem_F z1), smul_one_eq_diagonal, η_c, D.ξ_c _ _ z.2, z4]

theorem span_U (b : Bool) : span κ (Set.range fun g : {g : D.GK // eps p g = 1 ∧ ↑g ∈ D.Kω} => P.U b g) = ⊤ :=
  R.Nine.span_of_smul (.refl _ _) (R.Nine.span_V D.toR P.θ_injective) fun g => ⟨g, _, Units.ne_zero _, P.U_eq b g⟩

theorem sah_boundaryTwist (b : Bool) : Density.SahLemmaHypotheses (P.U b).lin (InducedSubgroupH D.toR) := by
  obtain ⟨z, ζ, hζ, -, hz, e⟩ := P.exists_central
  have h1 : (ζ : κ) ≠ 1 := fun e => hζ (Units.val_eq_one.mp e ▸ .one)
  exact ⟨⟨fun _ h g => conj_mem_commutatorKernelV g.2 h⟩, fun γ h => LinearMap.ext (by simp [P.U_H b h]),
    R.Nine.span_of_smul toLin' (P.span_U b) fun g => ⟨g, 1, one_ne_zero, LinearMap.ext (by simp)⟩, z, hz,
    Density.isUnit_sub_one_of_scalar (by simp [(e b).1, smul_mulVec]) h1⟩

def f₁ (γ : InducedSubgroupH D.toR) (k : D.GK → ZMod p → κ) : κ := k γ (P.idx P.z₀) + P.fz P.z₀ k
def f₂ (γ : InducedSubgroupH D.toR) (k : D.GK → ZMod p → κ) : κ := k (D.cK γ) (-P.idx P.z₀) + k (D.cK (fr D P.z₀)) (-P.idx P.z₀)

structure Test (v : Marked p) : Prop where
  good : D.Good v.w
  thr : ∀ b, P.PassesThroughLine₂ b v

theorem like (d : v.IsDeep D.K) (n : v.w ∉ P.S) (eη : P.η (fr D v) = P.η (fr D P.z₀)) (eV : D.V P.θ (fr D v) = D.V P.θ (fr D P.z₀)) :
    P.x.Passes v := by
  refine passes_congr P.passes (.id _) d n (Polynomial.funext fun a => ?_) ?_
  · rw [Polynomial.map_id, Polynomial.eval_map, Polynomial.eval_map, P.eval_H d n, P.eval_H P.pivot.deep P.passes.notMem, eV]
  · rw [← coe_fr d, ← coe_fr P.pivot.deep, twistCharacter_point_eq, twistCharacter_point_eq, eη, RingHom.id_apply]

theorem V_one {g : D.GK} (h : ↑g ∈ D.K1) (k : ∀ j, D.wt j g = 1) : D.V P.θ g = 1 := by
  simp [D.V_K1 _ h, show ∀ j, D.ξ j g = 1 from fun j => congrArg Prod.fst (k j)]

theorem toΓ_ne (γ : InducedSubgroupH D.toR) : D.toΓ (γ * fr D P.z₀) ≠ 1 := by
  obtain ⟨_, h⟩ := (D.good_iff P.pivot.good.1 (isFrob_fr P.pivot.deep)).1 P.pivot.good
  rwa [map_mul, show D.toΓ γ = 1 from γ.2.1.2 _ D.toΓ.toMonoidHom, one_mul]

theorem exists_test (γ : InducedSubgroupH D.toR) (hT : IsPrimeSet D.K T) (hF : G.Bdd F) : ∃ v, P.Test v ∧ New F v.w ∧
    ∀ {b k}, k ∈ P.Z b T → P.fz v k = P.f₁ γ k ∧ P.fz (cj D v) k = P.f₂ γ k := by
  have d₀ := P.pivot.deep
  obtain ⟨v, d, t, gd, new, x, e, h1, h2⟩ := exists_line (D := D) (g := γ * fr D P.z₀)
    (by simp [eps_eq_one_of_mem (γ := γ.1.1) γ.2, R.Nine.eps_frob d₀.deep (isFrob_fr d₀)])
    (P.toΓ_ne γ)
    (bdd_union (bdd_union hT.finite hF) P.level.finite)
  have n : v.w ∉ P.S := fun h => new _ (.inr h) rfl
  have hS := ramKer_mono le_rfl Set.subset_union_right h1
  have k := wt_ramKer (D := D.toR) (ramKer_mono le_rfl P.level.2 hS)
  have eη : P.η (fr D v) = P.η (fr D P.z₀) := by rw [fr_eq e, map_mul, map_mul, P.η_H γ.2, one_mul, P.η_ramKer hS, mul_one]
  have eV : D.V P.θ (fr D v) = D.V P.θ (fr D P.z₀) := by
    rw [fr_eq e, map_mul, map_mul, P.V_one (g := γ.1) γ.2.1.1 γ.2.2, P.V_one (k 0).1 fun j => (k j).2, one_mul, mul_one]
  have th := thr (P.like d n eη eV) t (by
    rw [e, Subgroup.coe_mul, Subgroup.coe_mul, coe_fr d₀]; exact mul_mem (mul_mem γ.2.1.1 P.pivot.K1) (k 0).1)
  have i : P.idx v = P.idx P.z₀ := by
    rw [idx, idx, U_eq, U_eq, eη, eV, show D.branch κ false = 1 from rfl, MonoidHom.one_apply, MonoidHom.one_apply]
  refine ⟨v, ⟨gd, th⟩, fun u h => new u (.inl (.inr h)), fun {b k} hk => ?_⟩
  have z {x : D.GK} (h : ↑x ∈ ramKer D.K (T ∪ F ∪ P.S)) : k x = 0 := by
    have m := ramKer_mono le_rfl (Set.subset_union_left.trans Set.subset_union_left) h
    exact IsContCocycle.ramKer hk hT.stable m
  rw [fz_apply, fz_apply, f₁, f₂, fz_apply, (th b).idx_c (th b).conj (by rw [frobenius_conj_of_isDeep d]), i, frobenius_conj_of_isDeep d, fr_eq e]
  simp only [map_mul, cocycle_mul hk, z h1, z h2, P.U_H b γ.2, P.U_H b (γ := D.cK γ) (conj_mem_of_mem γ.2), mulVec_zero, one_mulVec, add_zero, Pi.add_apply,
    Pi.zero_apply, and_self]

structure Tests (F : Set (Place p)) (z : σ → Marked p) : Prop where
  test : ∀ s, P.Test (z s)
  new : ∀ s, New F (z s).w
  inj : Injective fun s => (z s).w.char

theorem exists_markedPrimes_eval_eq [Finite σ] (γ : σ → InducedSubgroupH D.toR) (hT : IsPrimeSet D.K T) (hF : G.Bdd F) : ∃ z : σ → Marked p, P.Tests F z ∧
    ∀ s {b k}, k ∈ P.Z b T → P.fz (z s) k = P.f₁ (γ s) k ∧ P.fz (cj D (z s)) k = P.f₂ (γ s) k := by
  choose v h1 h2 h3 using fun s F => P.exists_test (F := F) (γ s) hT
  obtain ⟨u, a, inj⟩ := G.Base.exists_new_family (P := fun s u => ∃ F h, (v s F h).w = u) (fun s F h => ⟨_, ⟨F, h, rfl⟩, h2 s F h⟩) hF
  choose F' h e using fun s => (a s).1
  obtain rfl := funext e
  exact ⟨fun s => v s _ (h s), ⟨fun s => h1 .., fun s => (a s).2, inj⟩, fun s => h3 _ _ _⟩

variable {P}

theorem Test.tests_of_test (h : P.Test v) : P.Tests ∅ fun _ : Unit => v := ⟨fun _ => h, fun _ _ => False.elim, fun _ _ _ => rfl⟩

namespace Tests
variable (h : P.Tests F z)
include h

theorem thr (b) : ∀ a, P.PassesThroughLine₂ b (pairs D z a) := Sum.rec (fun s => (h.test s).thr b) fun s => ((h.test s).thr b).conj

theorem new' : ∀ a, New F (pairs D z a).w := by rintro (s | s) v hv <;> simpa using h.new s v hv

theorem isPairs : IsPairs P.x.T z := by
  refine ⟨fun s => (h.thr false (.inl s)).deep, fun s => (h.test s).good, fun s => (h.thr false (.inl s)).notMem, ?_⟩
  rintro (s | s) (t | t) ⟨g, k, e⟩ <;> obtain rfl : s = t := h.inj (by simpa using congrArg Place.char e)
  exacts [rfl, ((h.test s).good.c_notMem_prime ⟨g, k, e⟩).elim, ((h.test s).good.c_notMem_prime ⟨g⁻¹, inv_mem k, inv_smul_eq_iff.mpr e.symm⟩).elim, rfl]

theorem norm : Norm D (pairs D z) Sum.swap := norm_pairs h.isPairs.distinct

end Tests

def values (k : I → D.GK → ZMod p → κ) (j : ZMod p) : Submodule κ (I → κ) := span κ (Set.range fun (γ : InducedSubgroupH D.toR) i => k i γ j)

theorem mem_values [Fintype I] {k : I → D.GK → ZMod p → κ} (hk : ∀ i, k i ∈ P.Z b T) {x : I → κ}
    (h : ∀ a : I → κ, ∑ i, a i • k i ∈ P.B b → ∑ i, a i * x i = 0) (j) : x ∈ values k j := by
  classical
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun l hl => ?_
  obtain ⟨a, rfl⟩ := (dotProductEquiv κ I).surjective l
  refine h a (Bundle.mem_range_iff.mpr (by_contra fun n => ?_))
  obtain ⟨γ, hγ, e⟩ := (P.sah_boundaryTwist b).exists_ne_zero (cocycle_mul (sum_mem fun i _ => smul_mem _ (a i) (hk i))) n (ℓ := LinearMap.proj j)
    fun e => one_ne_zero (LinearMap.congr_fun e 1)
  exact e (by simpa [dotProduct] using (mem_dualAnnihilator _).mp hl _ (subset_span ⟨⟨γ, hγ⟩, rfl⟩))

section
variable {b : I → Bool} {k : I → D.GK → ZMod p → κ} (hk : ∀ i, k i ∈ P.Z (b i) T)
include hk

theorem apply_conj {γ : D.GK} (hγ : γ ∈ InducedSubgroupH D.toR) (g : D.GK) (i : I) : k i (g * γ * g⁻¹) = P.U (b i) g *ᵥ k i γ :=
  Density.cocycle_conj (ρ := (P.U (b i)).lin) (cocycle_mul (hk i)) (LinearMap.ext (by simp [P.U_H _ hγ])) g

theorem mul_mem_values (g : D.GK) {j} {x : I → κ} (hx : x ∈ values k j) : (fun i => (D.branch κ (b i) g : κ)) * x ∈ values k j := by
  refine (span_le (p := (values k j).comap (LinearMap.mulLeft κ _))).mpr ?_ hx
  rintro _ ⟨γ, rfl⟩
  let Φ : Matrix (ZMod p) (ZMod p) κ →ₗ[κ] I → κ := ∑ a, (entryLinearMap κ κ j a ∘ₗ LinearMap.mulLeft κ (P.U false g)).smulRight
    fun i => D.branch κ (b i) g * k i γ a
  have e : ∀ y i, Φ (P.U false y) i = ∑ a, P.U false (g * y) j a * (D.branch κ (b i) g * k i γ a) := by simp [Φ]
  have : ⊤ ≤ (values k j).comap Φ := by
    rw [← P.span_U false, span_le]
    rintro _ ⟨y, rfl⟩
    refine subset_span ⟨⟨g * y * γ * (g * y)⁻¹, conj_mem_commutatorKernelV (g * y).2 γ.2⟩, funext fun i => ?_⟩
    simp only []
    rw [e, apply_conj hk γ.2, U_eq, U_eq, map_mul (D.branch _ (b i)), D.branch_Kω _ y.2.2]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.smul_apply]
    simp; ring
  have := this (mem_top (x := P.U false g⁻¹))
  rw [SetLike.mem_coe, mem_comap] at *
  convert this using 1
  ext i
  rw [e, mul_inv_cancel]; simp [one_apply]

theorem bilinear_mem {V : Type} [AddCommGroup V] [Module κ V] (β : (I → κ) →ₗ[κ] (I → κ) →ₗ[κ] V) (N : Submodule κ V)
    (h : ∀ γ, β (fun i => P.f₁ γ (k i)) (fun i => P.f₂ γ (k i)) ∈ N) {x y} (hx : ∀ j, x ∈ values k j) (hy : ∀ j, y ∈ values k j) : β x y ∈ N := by
  obtain ⟨u, ζ, -, hζ, -, hu⟩ := P.exists_central
  have hc : ∀ γ : InducedSubgroupH D.toR, D.cK γ ∈ InducedSubgroupH D.toR := fun γ => conj_mem_of_mem γ.2
  refine G.Base.polarise (fun (γ : InducedSubgroupH D.toR) i => k i γ (P.idx P.z₀)) (fun γ i => k i (D.cK γ) (-P.idx P.z₀))
    (fun x y => funext fun i => ?_) (fun x y => funext fun i => ?_) hζ
    (fun x => ⟨⟨u * x * u⁻¹, conj_mem_commutatorKernelV u.2 x.2⟩, funext fun i => ?_, funext fun i => ?_⟩) β _ _ _ h x (hx _) y (span_mono ?_ (hy (-P.idx P.z₀)))
  · simp [cocycle_mul (hk i), P.U_H _ x.2]
  · simp [cocycle_mul (hk i), P.U_H _ (hc x)]
  · simp only [apply_conj hk x.2, (hu _).1, smul_one_eq_diagonal]; simp
  · simp only [map_mul, map_inv, apply_conj hk (hc x), (hu _).2, smul_one_eq_diagonal]; simp
  · rintro _ ⟨x, rfl⟩
    have m := conj_mem_commutatorKernelV (inv_mem (D.N_le_K D.c_sq)) (conj_mem_of_mem (γ := x.1) x.2)
    exact ⟨⟨⟨_, D.K1_le_K m.1.1⟩, m⟩, funext fun i => congrArg (k i · _) (Subtype.ext (by simp [mul_assoc]))⟩

end

variable (P)

theorem exists_detect (hF : G.Bdd F) : ∃ (σ : Type) (_ : Fintype σ) (z : σ → Marked p), P.Tests F z ∧
    ∀ b, ∀ k ∈ P.Z b P.S, (∀ s, P.fz (z s) k = 0) → k ∈ P.B b := by
  choose n γ hγ using fun b => G.Base.exists_finite_span (κ := κ) (M := Module.Dual κ (P.Z b P.S))
    fun γ : InducedSubgroupH D.toR => (⟨⟨fun k => k.1 γ (P.idx P.z₀), fun _ _ => rfl⟩, fun _ _ => rfl⟩ + (P.fz P.z₀).domRestrict _)
  obtain ⟨z, hz, e⟩ := P.exists_markedPrimes_eval_eq (fun s : Σ x, Fin (n x) => γ s.1 s.2) P.level.toIsPrimeSet hF
  refine ⟨_, inferInstance, z, hz, fun b k hk h0 => Bundle.mem_range_iff.2 (by_contra fun hn => ?_)⟩
  have key (δ : InducedSubgroupH D.toR) : P.f₁ δ k = 0 := (span_le (p := LinearMap.ker (Module.Dual.eval κ (P.Z b P.S) ⟨k, hk⟩))).mpr
    (by rintro _ ⟨s, rfl⟩; exact (e ⟨_, s⟩ hk).1.symm.trans (h0 _)) (hγ b δ)
  obtain ⟨δ, hδ, h⟩ := (P.sah_boundaryTwist b).exists_ne_zero (cocycle_mul hk) hn (ℓ := LinearMap.proj (P.idx P.z₀)) fun e => one_ne_zero (LinearMap.congr_fun e 1)
  exact h (by simpa [f₁, show k 1 = 0 by simpa using cocycle_mul hk 1 1] using (key ⟨δ, hδ⟩).trans (key 1).symm)

theorem exists_auxiliaryPrime_eval_ne_zero [Finite I] {k : I → _} (hk : ∀ i, k i ∈ P.Z b P.S) (h0 : ∀ i, k i ∉ P.B b) : ∃ q : D.Probe, ∀ i, P.fz q.toMarked (k i) ≠ 0 := by
  obtain ⟨z, ζ, hζ, ne, -, hz⟩ := P.exists_central
  have l := P.pivot.deep
  have u1 : ↑(fr D P.z₀) ∈ D.K1 := (coe_fr l).symm ▸ P.pivot.K1
  have ue := R.Nine.eps_frob l.deep (isFrob_fr l)
  have ui : Injective (D.ξ · (fr D P.z₀)) := (coe_fr l).symm ▸ P.pivot.inj
  generalize fr D P.z₀ = u at *
  obtain ⟨g₂, hg₂⟩ : ∃ g : D.GK, ↑g = (u * D.c) ^ 2 := ⟨⟨_, D.K1_le_K (sq_mem_K1 (by simpa))⟩, rfl⟩
  have m (i : I) := (P.sah_boundaryTwist b).moves_inert ((MulAut.conj u).toMonoidHom.comp D.cK.toMonoidHom) (fun γ h => conj_mem_commutatorKernelV u.2 (conj_mem_of_mem h)) (z := z)
    (by simp [(hz b).1, smul_mulVec]) (fun x => by
      change P.U b (u * D.cK z * u⁻¹) *ᵥ x = _
      rw [map_mul, map_mul, (hz b).2, mul_smul_one, smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one, smul_mulVec, one_mulVec])
    (mt Units.isOfFinOrder_val.mp hζ) ne (cocycle_mul (hk i)) (mt Bundle.mem_range_iff.mpr (h0 i)) (ℓ := LinearMap.proj 0)
    (fun e => one_ne_zero (LinearMap.congr_fun e 1)) g₂
  obtain ⟨γ, hγ, hne⟩ := Density.Moves.exists_forall_ne_zero m
  obtain ⟨q, -, -, t, ht, r, r1, hr, e⟩ := exists_over (D := D.toR) (u := γ.1 * u.1) (S := Place.char ⁻¹' (Place.char '' P.S)) (mul_mem hγ.1.1 u1)
    (by simp [ue, eps_eq_one_of_mem (γ := γ.1) hγ]) (fun j hj e => by
      simp only [D.ξ_mul_K1 γ.2 u1, xi_eq_one_of_mem (γ := γ.1) hγ, one_mul, div_eq_one] at e
      exact ZMod.ne_neg_self ((Fact.out : p.Prime).odd_of_ne_two D.p_ne_two) hj (ui e))
    ⟨fun x _ v hv => by simpa using hv, P.level.finite.subset (Set.image_preimage_subset _ _)⟩
  have th := P.thr_toMarked q b
  have i0 : 0 = P.idx q.toMarked := (th.spec.1 _).1 (by
    rw [P.U_K1 b ((coe_fr th.deep).symm ▸ q.φ_mem_K1)]
    simp [← twistCharacter_point_eq, coe_fr th.deep, P.anti.thru {q} q])
  refine ⟨q, fun i h => hne i ?_⟩
  have := ArtinSoluble.Lines.dot_conj (hk i) (Bundle.ℓ_φ (lined (w := fun _ : Unit => q.toMarked) (fun _ _ _ => rfl) fun _ => th) ())
    (g := ⟨t, D.K1_le_K ht⟩) (y := γ * (u * D.cK γ * u⁻¹) * g₂ * ⟨r, D.K1_le_K r1⟩)
    (Subtype.ext (by simp only [Subgroup.coe_mul, coe_fr th.deep]; simp [e, hg₂, pow_two, mul_assoc]))
  rw [cocycle_mul (hk i), IsContCocycle.ramKer (hk i) P.level.stable (g := ⟨r, _⟩) (ramKer_mono le_rfl (fun v h => by exact ⟨v, h, rfl⟩) hr),
    P.U_K1 b (g := ⟨t, _⟩) ht, single_vecMul_diagonal, single_dotProduct, single_dotProduct, ← P.fz_apply (k i), h] at this
  simpa [← i0] using this

end AnticyclotomicAxisPoint
end ArtinSoluble.L.SliceTheory.SliceAmpleness
