import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.Basic
noncomputable section
namespace ArtinSoluble.G
open R Char
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι σ : Type} {χ χ' η : C.UnitValuedFunctions}
  {w : ι → Place p} {c : ι → ι} {v : Place p} {F : Set (Place p)}

namespace Char
variable {g x : 𝔾 p} {j : ZMod p}

variable (C) in
def θ : D.W →* C.κ := (C.bar.comp C.X.axis₀).toMonoidHom.comp ((Units.coeHom _).comp D.θ₀)

theorem θ_mem {R} (h : C.Small R) (a : D.W) : θ C a ∈ onesIn C.red h := bar_mem h (a := C.X.axis₀ (D.θ₀ a)) fun e => by
  have := C.X.axis_finite.to_isIntegral.isLocalHom C.X.axis_injective
  rw [← map_one C.X.axis₀, ← map_sub] at e
  simpa [D.constantCoeff_θ₀] using (IsUnit.of_map C.X.axis _ e).map MvPowerSeries.constantCoeff

def wt (χ : C.UnitValuedFunctions) (j : ZMod p) (g : 𝔾 p) : C.κ := C.red (χ g) * θ C (D.ξ j g)

theorem wt_eq : C.red (χ g) * C.xi j g = wt χ j g := rfl

theorem wt_mem (h : C.IsChar' L χ) (hg : g ∈ L) (h1 : g ∈ D.K1) : ∃ R, ∃ s : C.Small R, ∀ j, wt χ j g ∈ onesIn C.red s :=
  ((res' (L' := L ⊓ D.Kω) h inf_le_left inf_le_right).oneUnit g ⟨hg, D.K1_le_Kω h1⟩).imp fun _ e =>
    ⟨e.1, fun _ => mul_mem ⟨χ g, e.2, rfl⟩ (θ_mem _ _)⟩

theorem wt_pow (h : C.IsChar' L χ) (hg : g ∈ L) (h1 : g ∈ D.K1) (j) (n : ℕ) : wt χ j (g ^ n) = wt χ j g ^ n := by
  simp [wt, pow' h hg, mul_pow, show D.ξ j (g ^ n) = D.ξ j g ^ n from map_pow (D.ξHom j) ⟨g, h1⟩ n]

theorem wt_fin (h : C.IsFin L η) (hg : g ∈ L) (h1 : g ∈ D.K1) (j) : wt (χ * η) j g = wt χ j g := by
  obtain ⟨R, s, e⟩ := (res' (L' := L ⊓ D.Kω) h.1 inf_le_left inf_le_right).oneUnit g ⟨hg, D.K1_le_Kω h1⟩
  obtain ⟨k, hk⟩ := h.2
  have : C.red (η g) = 1 := eq_one_of_pow (h := s) (n := 2 * p ^ k) (NeZero.ne _) ⟨η g, e, rfl⟩
    (by simpa using congrArg (fun u : C.Oˣ => C.red u) (hk g hg))
  simp [wt, this]

omit hp in
theorem exists_pow_mem (L : LimitField p) (g : 𝔾 p) : ∃ n ≠ 0, g ^ n ∈ L :=
  (Subgroup.exists_pow_mem_of_index_ne_zero (H := L.toSubgroup) Subgroup.FiniteIndex.index_ne_zero g).imp fun _ h => ⟨h.1.ne', h.2.2⟩

end Char

namespace Ctx

theorem IsChar'.moves_iff (h : C.IsChar' L χ) (le : L' ≤ L) (hη : C.IsFin L' η) : C.Moves L' (χ * η) v ↔ C.Moves L χ v := by
  simp only [Moves, wt_eq]
  refine ⟨fun ⟨g, a, b, c, d⟩ => ⟨g, a, le b, c, by simpa only [wt_fin hη b c] using d⟩, fun ⟨g, a, b, c, d⟩ => ?_⟩
  obtain ⟨n, h0, hn⟩ := exists_pow_mem L' g
  obtain ⟨R, s, m⟩ := wt_mem h b c
  exact ⟨_, pow_mem a n, hn, pow_mem c n, fun j e => d j (eq_one_of_pow h0 (m j) (by
    rwa [wt_fin hη hn (pow_mem c n), wt_pow h b c] at e))⟩

theorem IsChar'.nondeg_iff (h : C.IsChar' L χ) (le : L' ≤ L) (hη : C.IsFin L' η) : C.Nondeg L' (χ * η) ↔ C.Nondeg L χ := by
  simp only [Nondeg, wt_eq]
  refine ⟨fun ⟨g, b, c, a, d⟩ => ⟨g, le b, c, a, by simpa only [wt_fin hη b c] using d⟩, fun ⟨g, b, c, a, d⟩ => ?_⟩
  obtain ⟨n, h0, hn⟩ := exists_pow_mem L' g
  obtain ⟨R, s, m⟩ := wt_mem h b c
  exact ⟨_, hn, pow_mem c n, by simp [a], fun e => d (eq_one_of_pow h0 (prod_mem fun j _ => m j) (by
    simpa only [wt_fin hη hn (pow_mem c n), wt_pow h b c, Finset.prod_pow] using e))⟩

theorem Moves.smul (h : C.Moves L χ v) (hL : L ≤ D.K) (hχ : C.IsChar' L χ) {g} (hg : g ∈ L) : C.Moves L χ (g • v) := by
  obtain ⟨x, a, b, c, d⟩ := h
  have f := D.K_le_F (hL hg)
  refine ⟨_, Place.conj_mem_D_smul.2 a, mul_mem (mul_mem hg b) (inv_mem hg), D.conj_mem_K1 f c, fun j => ?_⟩
  rw [← D.act_one j, ← mul_inv_cancel g, D.act_mul f (inv_mem f), xi, D.ξ_conj (hL hg) c, conj' hχ hg b]
  exact d _

end Ctx

namespace Char
variable {g : 𝔾 p} {𝒜 ℬ : Set (𝔾 p)}

theorem pow_mem_K1 (hg : g ∈ D.K) : g ^ (2 * p) ∈ D.K1 := by
  rw [pow_mul]; exact D.pow_p_mem_K1 (D.mem_Kω.2 ⟨pow_mem hg 2, by simp [sq]⟩)

variable (L) in
structure Thick (𝒜 : Set (𝔾 p)) : Prop where
  isOpen : IsOpen 𝒜
  meets : ∀ O, IsOpen O → ∀ g ∈ L.toSubgroup ⊓ epsKer p, g ∈ O → ∃ x ∈ L.toSubgroup ⊓ epsKer p, x ∈ O ∩ 𝒜

theorem Thick.inter (h : Thick L 𝒜) (h' : Thick L ℬ) : Thick L (𝒜 ∩ ℬ) := ⟨h.1.inter h'.1, fun O hO g a b => by
  obtain ⟨x, a, b⟩ := h.2 O hO g a b
  rw [← Set.inter_assoc]; exact h'.2 _ (hO.inter h.1) x a b⟩

theorem Thick.iInter [Finite σ] {𝒜 : σ → Set (𝔾 p)} (h : ∀ s, Thick L (𝒜 s)) : Thick L (⋂ s, 𝒜 s) := by
  have := Fintype.ofFinite σ
  simpa using Finset.inf_induction (s := .univ) (f := 𝒜) (p := Thick L) ⟨isOpen_univ, fun _ _ g a b => ⟨g, a, b, trivial⟩⟩
    (fun _ a _ b => a.inter b) fun s _ => h s

theorem Thick.dense (h : Thick L 𝒜) :
    ((L.toSubgroup ⊓ epsKer p : Subgroup _) : Set (𝔾 p)) ⊆ closure (𝒜 ∩ (L.toSubgroup ⊓ epsKer p : Subgroup _)) :=
  fun g hg => mem_closure_iff.2 fun O hO m => (h.2 O hO g hg m).imp fun _ e => ⟨e.2.1, e.2.2, e.1⟩

theorem Thick.of_mul (o : IsOpen 𝒜) (h : ∀ g ∈ L, ∀ U ≤ L, ∃ x ∈ U, eps p x = 1 ∧ g * x ∈ 𝒜) : Thick L 𝒜 := ⟨o, fun O hO g a b => by
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hO.preimage (continuous_const_mul g)) (by simpa)
  obtain ⟨x, m, e, n⟩ := h g a.1 (L ⊓ U.toOpenSubgroup) inf_le_left
  exact ⟨g * x, mul_mem a ⟨m.1, e⟩, hU m.2, n⟩⟩

theorem Thick.conj (h : Thick L 𝒜) (n : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ L) : Thick L ((g⁻¹ * · * g) ⁻¹' 𝒜) := by
  have n' : ∀ x, g * x * g⁻¹ ∈ L.toSubgroup ⊓ epsKer p ↔ x ∈ L.toSubgroup ⊓ epsKer p := fun x =>
    and_congr (n x) (show eps p (g * x * g⁻¹) = 1 ↔ eps p x = 1 by simp)
  refine ⟨h.1.preimage (by fun_prop), fun O hO y a b => ?_⟩
  obtain ⟨y, rfl⟩ := (MulAut.conj g).surjective y
  obtain ⟨x, a, b, d⟩ := h.2 ((g * · * g⁻¹) ⁻¹' O) (hO.preimage (by fun_prop)) y ((n' y).1 a) b
  exact ⟨_, (n' x).2 a, b, by simpa [mul_assoc] using d⟩

theorem isOpen_wt (h : C.IsChar' L χ) (j) : IsOpen {g | g ∈ L ⊓ D.K1 ∧ wt χ j g ≠ 1} := by
  obtain ⟨S, hS, ψ, ⟨R, s, a⟩, e⟩ := isChar_iff.1 (res' (L' := L ⊓ D.K1) h inf_le_left (inf_le_right.trans D.K1_le_Kω))
  have := zpFinite hS
  have h1 := isClosed_ker s C.red ((C.red.toMonoidHom.comp ((Units.coeHom _).comp ψ)).coprod (θ C))
    fun g => mul_mem ⟨_, a g.1, rfl⟩ (θ_mem s g.2)
  have h2 : IsOpen {g : (L ⊓ D.K1).toSubgroup | C.red (ψ (toCl _ S g)) * θ C (D.ξ j g) ≠ 1} := h1.isOpen_compl.preimage
    ((toCl (L ⊓ D.K1).toSubgroup S).continuous.prodMk ((D.ξ_continuousOn j).comp_continuous continuous_subtype_val fun g => D.K1_le_K g.2.2))
  simp only [fun g : (L ⊓ D.K1).toSubgroup => (congrArg ψ (cl_coe g).symm).trans (e g g.2)] at h2
  convert (L ⊓ D.K1).isOpen.isOpenMap_subtype_val _ h2
  exact Set.ext fun g => ⟨fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩, fun ⟨x, h, e⟩ => e ▸ ⟨x.2, h⟩⟩

theorem wt_mul_pow (hL : L ≤ D.K) (h : C.IsChar' L χ) {z} (hg : g ∈ L) (hz : z ∈ L) (h1 : z ∈ D.K1) (n : ℕ) (j) :
    wt χ j ((g * z) ^ n) = wt χ j (g ^ n) * ∏ i ∈ Finset.range n, wt χ ((D.act g)^[i] j) z := by
  have mul : ∀ {x y}, x ∈ L → y ∈ L → ∀ j, wt χ j (x * y) = wt χ (D.act y j) x * wt χ j y := fun a b j => by
    simp only [wt, mul' h _ a _ b, D.ξ_mul (hL a) (hL b), Units.val_mul, map_mul]; ring
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul (pow_mem (mul_mem hg hz) n) (mul_mem hg hz), ih, mul hg hz, mul (pow_mem hg n) hg,
      D.act_mul (D.K_le_F (hL hg)) (D.K_le_F (hL hz)), D.act_K1 h1, Finset.prod_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; ring

theorem thick_wt (hL : L ≤ D.K) (rot : ∀ a, ∃ g ∈ L, g ∈ D.Kω ∧ D.rot g = a) (h : C.IsChar' L χ) (nd : C.Nondeg L χ) (j) :
    Thick L ((· ^ (2 * p)) ⁻¹' {g | g ∈ L ⊓ D.K1 ∧ wt χ j g ≠ 1}) := by
  refine .of_mul ((isOpen_wt h j).preimage (continuous_pow _)) fun g hg U le => by_contra fun H => ?_
  have H : ∀ x ∈ U, eps p x = 1 → wt χ j ((g * x) ^ (2 * p)) = 1 := fun x a b => by_contra fun e =>
    H ⟨x, a, b, ⟨pow_mem (mul_mem hg (le a)) _, pow_mem_K1 (hL (mul_mem hg (le a)))⟩, e⟩
  have H1 := H 1 (one_mem _) (map_one _)
  rw [mul_one] at H1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  have l : N.toOpenSubgroup ≤ L := fun _ e => le (hN e)
  obtain ⟨z, a, b, c, d⟩ := (h.nondeg_iff l (Ctx.isFin_one (l.trans hL))).2 nd
  rw [mul_one] at d
  have key : ∀ t, ∏ i ∈ Finset.range (2 * p), wt χ (t + (D.act g)^[i] j) z = 1 := fun t => by
    obtain ⟨r, r1, r2, r3⟩ := rot (-t)
    have m : r * z * r⁻¹ ∈ U := hN (N.isNormal'.conj_mem z a r)
    rw [← H _ m (by simp [c]), wt_mul_pow hL h hg (le m) (D.conj_mem_K1 (D.K_le_F (hL r1)) b), H1, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [wt, wt, conj' h r1 (l a), ← D.ξ_conj (hL r1) b, D.act_Kω r2, r3, neg_add_cancel_left]
  obtain ⟨R, s, m⟩ := wt_mem h (l a) b
  refine d (eq_one_of_pow (x := ∏ j, wt χ j z) (n := 2 * p) (NeZero.ne _) (prod_mem fun j _ => m j) ?_)
  rw [← Fintype.prod_eq_one _ key, Finset.prod_comm, Finset.pow_eq_prod_const]
  exact Finset.prod_congr rfl fun i _ => (Equiv.prod_comp (Equiv.addRight _) (wt χ · z)).symm

theorem exists_thick [Finite σ] (hL : L ≤ D.K) (rot : ∀ a, ∃ g ∈ L, g ∈ D.Kω ∧ D.rot g = a) {χ : σ → C.UnitValuedFunctions}
    (h : ∀ s, C.IsChar' L (χ s) ∧ C.Nondeg L (χ s)) :
    ∃ 𝒜, Thick L 𝒜 ∧ ∀ g ∈ 𝒜, g ∈ L ∧ D.IsNontrivialInGamma g ∧ ∀ v : Place p, g ∈ v.D → ∀ s, C.Moves L (χ s) v :=
  ⟨_, .inter ⟨L.isOpen, fun _ _ g a b => ⟨g, a, b, a.1⟩⟩ (.inter (.of_mul D.isOpen_goodElt fun _ hg U _ =>
    (D.exists_goodElt (hL hg) U).imp fun _ e => ⟨e.1, e.2.2⟩) (.iInter fun s => .iInter (thick_wt hL rot (h s).1 (h s).2))),
    fun g hg => ⟨hg.1, hg.2.1, fun _ hv s => ⟨g ^ (2 * p), pow_mem hv _, pow_mem hg.1 _, pow_mem_K1 (hL hg.1),
      fun j => (Set.mem_iInter₂.1 hg.2.2 s j).2⟩⟩⟩

end Char
end ArtinSoluble.G
