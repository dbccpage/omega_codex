import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.SchwartzKernels
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.NullHomotopy
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Transfer
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical Pointwise TensorProduct
namespace ArtinAllFields.Zeta.Pol
open Matrix Ch ArtinAllFields.Cx Lc Topology Filter Function
attribute [-simp] coe_units_inv MonoidAlgebra.of_apply
variable {p n q : ℕ} [Fact p.Prime] [NeZero q] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)}
  {θ τ : Chr q K} {κ : space p n S θ → R} {a b u : GA K (n + 1)} {y : Mat K (n + 1) (n + 1)}

theorem part_mem_stb_of_last_row (h : ∀ j, u.val (.last n) j = if j = .last n then 1 else 0) : part S u ∈ hyperplaneStabiliser p n S θ := ⟨Lat.part_mem u, 1, map_one θ, by
  rw [eL_mul_eq_of_rel (rel_part u)]; ext i j : 1
  by_cases e : i = .last n <;> simp [eL, diagonal_apply, e, h, eq_comm (a := j)]⟩

theorem part_compl_mem_stb (h : u ∈ cong p K (n + 1)) : part Sᶜ u ∈ hyperplaneStabiliser p n S θ := ⟨Lat.of_cong (part_mem_cong _ h), 1, map_one θ, by
  rw [eL_mul_eq_of_rel (g := 1) (part_eq_iff.1 (by simp [part_part]))]; simp⟩

theorem exists_rad (fin : S.Finite) (e : u.val * eH n S = eH n S) : ∃ (h : GA K 1) (w : _), part S u = part S (levi (1, h) * rad true w) := by
  obtain ⟨h, row⟩ := Tri.corner fin (g := u) (by rw [Tri, mul_assoc, e, eL_mul_eH_eq_zero])
  refine ⟨Cx.diag fun _ => h, fun i => u.val i.castSucc (.last n), part_eq_iff.2 (Matrix.ext fun i j => ?_)⟩
  have e := congrFun₂ e i j
  have row := congrFun₂ row i j
  simp only [eH, eL, mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply] at e row
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [mul_apply, Fin.sum_univ_castSucc, val_diag, one_apply, mul_comm _ (idem S)] at e row ⊢ <;> assumption

variable (σ : Representation R (Multiplicative (ZMod q)) (space p n S θ → R))

def kv (a : GA K (n + 1)) (y : Mat K (n + 1) (n + 1)) : (space p n S θ → R) →ₗ[R] Cyc R q where
  toFun κ := ∑ g, ex (σ g⁻¹ κ) a y • MonoidAlgebra.of R _ g
  map_add' _ _ := by simp only [map_add, ex_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [map_smul, ex_smul, Finset.smul_sum, smul_smul, RingHom.id_apply]

theorem kernelPairingValue_apply : kv σ a y κ = ∑ g, ex (σ g⁻¹ κ) a y • MonoidAlgebra.of R _ g := rfl
theorem kv_eq_zero_of_not_exists_beg (h : ¬ ∃ b, SameFirstColumns S (y * a.val) b) : kv σ a y κ = 0 := by simp [kernelPairingValue_apply, ex_off h]

theorem kv_act_eq_of_mul (g) : kv σ a y (σ g κ) = MonoidAlgebra.of R _ g * kv σ a y κ := by
  rw [kernelPairingValue_apply, kernelPairingValue_apply, Finset.mul_sum, ← Equiv.sum_comp (.mulLeft g)]; simp

variable [Algebra ℤ_[p] R] {X : Side p K} (ch : (p : R) = 0)

include ch in
theorem natCast_p_cyc_eq_zero : (p : Cyc R q) = 0 := by rw [← map_natCast (algebraMap R _), ch, map_zero]

include ch in
theorem eps_one (X : Side p K) : eps p X.P R = 1 := MonoidHom.ext fun x => by
  simpa [ch, sub_eq_zero] using X.dvd_eps (R := R) X.P (m := 1) (fun v _ => X.mu.elim fun ζ h => ⟨algebraMap K _ ζ, by rw [pow_one]; exact h.map_of_injective (RingHom.injective _)⟩) x

include ch in
theorem orientation_eq_one (a b : GA K (n + 1)) : X.orientationGenerator R a b = 1 := by rw [Side.orientationGenerator, eps_one ch]; rfl

include ch in
theorem all_ind {π : Submodule R (GA K n → W)} {χ} {f : GA K (n + 1) → W} : (∀ x, (fun a => f (x * part S a)) ∈ X.ind S π χ) ↔ ∀ a, (∀ w, f (a * part S (rad true w)) = f a) ∧
    (∀ h, f (a * part S (levi (1, h))) = ((χ (part S (X.cls h)))⁻¹ : Rˣ).val • f a) ∧ (fun g => f (a * part S (levi (g, 1)))) ∈ π :=
  ⟨fun h a => by simpa [part_part, eps_one ch] using h a 1, fun h x a => by simpa [part_part, eps_one ch, mul_assoc] using h (x * part S a)⟩

include ch in
theorem flat (fin : S.Finite) {π : Submodule R (GA K n → W)} {f} (m : f ∈ coef S (cong p K (n + 1)) (X.ind S π 1)) : Flat p S f := fun a u l e => by
  obtain ⟨h, w, e⟩ := exists_rad fin e
  have := m.2.1 _ l (a * part S u)
  simp only [part_part, Set.inter_self, mul_assoc, part_mul_compl] at this
  have i := (all_ind ch).1 m.1
  rw [this, e, map_mul, ← mul_assoc, (i _).1, (i _).2.1]; simp

variable (H : Hyp n R X S)

scoped instance : Module R (H.ext q).W := .compHom _ (algebraMap R (Cyc R q))
scoped instance : IsScalarTower R (Cyc R q) (H.ext q).W := .of_algebraMap_smul fun _ _ => rfl

theorem up_smul (r : R) (w) : H.upW q (r • w) = r • H.upW q w := (H.upW q).map_smulₛₗ r w

def pair (m : GA K (n + 1) ⧸ lat p (n + 1) S) : (GA K (n + 1) → H.W) →ₗ[R] (space p n S θ → R) →ₗ[R] Pt (n + 1) (n + 1) K → (H.ext q).W :=
  .mk₂ R (fun f κ z => kv σ z.1 z.2 κ • H.upW q (ft m f (z.2 * z.1.val)))
    (fun _ _ _ => funext fun z => by simp only [Pi.add_apply, ft]; split_ifs <;> simp only [map_add, smul_add, map_zero, smul_zero, add_zero])
    (fun r _ _ => funext fun z => by simp only [Pi.smul_apply, ft]; split_ifs <;> simp only [up_smul, smul_comm r, map_zero, smul_zero])
    (fun _ _ _ => funext fun z => by simp only [Pi.add_apply, map_add, add_smul]) fun _ _ _ => funext fun z => by simp only [Pi.smul_apply, map_smul, smul_assoc]

variable {m : GA K (n + 1) ⧸ lat p (n + 1) S} {f : GA K (n + 1) → H.W}

theorem pair_apply (z) : pair σ H m f κ z = kv σ z.1 z.2 κ • H.upW q (ft m f (z.2 * z.1.val)) := rfl

theorem pair_sum : pair σ H m f κ (a, y) = ∑ g, MonoidAlgebra.of R _ g • H.upW q (ex (σ g⁻¹ κ) a y • ft m f (y * a.val)) := by
  rw [pair_apply, kernelPairingValue_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun g _ => by rw [up_smul, smul_assoc, smul_comm]

theorem univ_inv (x) : ((univ R τ x)⁻¹ : (Cyc R q)ˣ).val = MonoidAlgebra.of R _ (τ x)⁻¹ := by rw [← map_inv, ← map_inv]; rfl

theorem up_span {f} (m : f ∈ H.π) : (fun a => H.upW q (f a)) ∈ (H.ext q).π := Submodule.subset_span (M := GA K n → Cyc R q ⊗[R] H.W) ⟨f, m, rfl⟩

variable (hθ : IsTheta S θ) (eθ : ∀ h : GA K 1, θ h.det = τ (part S (X.cls h))) (spec : ∀ h κ a y, ex (σ (θ h)⁻¹ κ) a y = ex κ (a * dU n S h) y)
  (mem : ∀ g, ∀ κ ∈ schwartzFunctions₂ R _, σ g κ ∈ schwartzFunctions₂ R _)
include ch hθ eθ spec mem

theorem pair_mem (hf : f ∈ coef S (cong p K (n + 1)) (X.ind S H.π 1)) (h : κ ∈ schwartzFunctions₂ R _) :
    pair σ H m f κ ∈ schwartzTensor _ (coef S (cong p K (n + 1)) (X.ind S (H.ext q).π (univ R τ))) := by
  have fl := flat ch hθ.fin hf
  have un (y) : ∀ᶠ z : Pt (n + 1) (n + 1) K in 𝓝 (1, y), ∀ a, pair σ H m f κ (z.1 * a, z.2) = pair σ H m f κ (a, y) :=
    (eventually_all.2 fun g => uniform m hθ (mem g κ h) fl hf.2.2.1 y).mono fun z e a => by simp only [pair_sum, e]
  choose C C' c c' su using fun g => ex_compact hθ (mem g κ h)
  have zero {a y} (z : ∀ g, ¬ ex (σ g κ) a y ≠ 0) : pair σ H m f κ (a, y) = 0 := by simp only [not_not] at z; simp [pair_sum, z]
  refine mem_schwartzTensor.2 ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => (un y).curry_nhds.self_of_nhds.mono fun y e => funext (by simpa only [one_mul] using e),
    .intro (isCompact_iUnion c') fun y no => funext fun a => zero fun g ne => no (Set.mem_iUnion.2 ⟨g, (su g a y ne).1⟩), Set.subset_univ _⟩, fun y => ?_⟩
  have key (a) : ∃ (r : Cyc R q) (b : _), pair σ H m f κ (a, y) = r • H.upW q (f b) ∧ ∀ u ∈ hyperplaneStabiliser p n S θ, pair σ H m f κ (a * u, y) = r • H.upW q (f (b * u)) := by
    have st (u) (m : u ∈ hyperplaneStabiliser p n S θ) : kv σ (a * u) y κ = kv σ a y κ := by simp only [kernelPairingValue_apply, ex_mul_of_mem_stb m]
    simp +contextual only [pair_apply, st]
    obtain ⟨b, e, k⟩ | no := exists_sameFirstColumns_or_not (y * a.val) m
    · exact ⟨kv σ a y κ, b, by rw [fl.ft_eq_of_sameFirstColumns e k], fun u h => by rw [Units.val_mul, ← mul_assoc, fl.ft_eq_of_sameFirstColumns ((QuotientGroup.mk_mul_of_mem _ h.1).trans e) (k.right (tri_of_mem_stb h))]⟩
    · exact ⟨0, 1, by simp [kv_eq_zero_of_not_exists_beg σ no]⟩
  refine ⟨(all_ind (f := fun a => pair σ H m f κ (a, y)) (natCast_p_cyc_eq_zero ch)).2 fun a => ?_, fun u k a => ?_, (un y).curry_nhds.mono fun x e => e.self_of_nhds, _,
    ((isCompact_iUnion c).image (continuous_part Sᶜ)).mul (isCompact_cong (p := p)), fun a no => zero fun g ne => ?_⟩
  · obtain ⟨r, b, e, k⟩ := key a
    have i := (all_ind ch).1 hf.1 b
    refine ⟨fun w => by rw [k _ (part_mem_stb_of_last_row (Fin.lastCases (by simp) (by simp))), i.1, e], fun h => ?_, ?_⟩
    · rw [← dU_det_eq_part_levi, univ_inv, ← eθ, pair_apply, pair_apply, smul_smul, ← kv_act_eq_of_mul]
      refine congrArg₂ (fun (r : Cyc R q) w => r • H.upW q w) ?_ ?_
      · simp only [kernelPairingValue_apply, ← spec, ← Module.End.mul_apply, ← σ.map_mul, mul_comm (θ _)⁻¹]
      · have : SameFirstColumns S (y * (a * dU n S h.det).val) = SameFirstColumns S (y * a.val) := by ext; simp only [SameFirstColumns, Units.val_mul, mul_assoc, val_diagonalUnit₂, dm_mul_eH]
        simp only [ft, this]
    · have this (g) := k (part S (levi (g, 1))) (part_mem_stb_of_last_row (Fin.lastCases (by simp) (by simp)))
      simp only [this]
      exact Submodule.smul_mem _ r (up_span H i.2.2)
  · obtain ⟨r, b, e, h⟩ := key a
    simp only [h _ (part_compl_mem_stb k), hf.2.1 u k, e]
  · obtain ⟨u, s, k⟩ := (su g a y ne).2
    exact no ⟨_, ⟨_, Set.mem_iUnion.2 ⟨g, k⟩, rfl⟩, (part Sᶜ u)⁻¹, Subgroup.inv_mem _ (Lat.mem.1 s.1), by simp⟩

theorem isPairing (ok : H.Ok 1) (sq : ∀ k, per R q (k + 1) * per R q k = 0) :
    letI := MulAction.compHom (GA K (n + 1) ⧸ lat p (n + 1) S) (X.emb (N := n + 1))
    IsPairing (fib K (n + 1) (n + 1)) ((rep R _ _ R).comp ((X.emb (N := n + 1)).prodMap (X.emb (N := n + 1)))) (schwartzFunctions₂ R _) (fun k => σ.asAlgebraHom (per R q k)) (H.high 1 .univ)
      (coef S (cong p K (n + 1)) (X.ind S H.π 1)) (X.corr (n + 1) (coef S (cong p K (n + 1)) (X.ind S (H.ext q).π (univ R τ))) (X.allow S (step n H.𝓘 ∅))) (pair σ H) := by
  let _ := MulAction.compHom (GA K (n + 1) ⧸ lat p (n + 1) S) (X.emb (N := n + 1))
  have comm (g) (x : GA K (n + 1) × GA K (n + 1)) (κ) : σ g (rep R _ _ R x κ) = rep R _ _ R x (σ g κ) := by
    obtain ⟨h, -, e⟩ := hθ.surj g⁻¹
    rw [← inv_inv g, ← e]
    exact ex_ext fun a y => by simp only [spec, ex_rep, mul_assoc]
  have all (r : Cyc R q) (κ) : (∀ x : GA K (n + 1) × GA K (n + 1), σ.asAlgebraHom r (rep R _ _ R x κ) = rep R _ _ R x (σ.asAlgebraHom r κ)) ∧
      (κ ∈ schwartzFunctions₂ R _ → σ.asAlgebraHom r κ ∈ schwartzFunctions₂ R _) ∧ ∀ a y, kv σ a y (σ.asAlgebraHom r κ) = r * kv σ a y κ := by
    induction r using MonoidAlgebra.induction_on
    next g => rw [Representation.asAlgebraHom_of]; exact ⟨fun x => comm g x κ, mem g κ, fun _ _ => kv_act_eq_of_mul σ g⟩
    next r s a b => simp only [map_add, LinearMap.add_apply, a.1, b.1, a.2.2, b.2.2, add_mul, implies_true, true_and, and_true]; exact fun m => add_mem (a.2.1 m) (b.2.1 m)
    next r s a => simp only [map_smul, LinearMap.smul_apply, a.1, a.2.2, smul_mul_assoc, implies_true, true_and, and_true]; exact fun m => Submodule.smul_mem _ r (a.2.1 m)
  refine ⟨fun k γ κ => (all _ κ).1 _, fun k κ => (all _ κ).2.1, fun k κ => by rw [← Module.End.mul_apply, ← map_mul, sq, map_zero]; rfl,
    fun m f k κ => funext fun z => by rw [Pi.smul_apply, pair_apply, pair_apply, (all _ κ).2.2, smul_smul], BorelIwasawa.valid_sys X, fun _ => rfl, X.correspondenceSystem_valid (BorelIwasawa.valid_sys X), rfl,
    fun f hf => (Lat.finite hf).imp fun T h m no => LinearMap.ext fun κ => funext fun z => ?_, fun m f hf γ κ => funext fun ⟨a, y⟩ => ?_,
    fun m f hf κ h _ => pair_mem σ ch H hθ eθ spec mem hf h, fun m f hf κ r h => mem_vanish.2 fun ⟨a, y⟩ al => ?_⟩
  · rw [pair_apply, show ft m f _ = 0 from dite_eq_right_iff.2 fun e => by_contra fun ne => no (e.choose_spec.1 ▸ h _ ne), map_zero, smul_zero]; rfl
  · rw [Side.corr_ρ, orientation_eq_one (natCast_p_cyc_eq_zero ch), one_smul, pair_apply, pair_apply]
    have : kv σ (X.mv γ⁻¹ (a, y)).1 (X.mv γ⁻¹ (a, y)).2 κ = kv σ a y (rep R _ _ R (X.emb γ.1, X.emb γ.2) κ) := by
      simp only [kernelPairingValue_apply, comm, ex_rep, Side.mv, Side.mvMat, Prod.fst_inv, Prod.snd_inv, X.emb.map_inv, inv_inv]
    rw [this]
    obtain ⟨b, e, k⟩ | no := exists_sameFirstColumns_or_not (y * a.val) (γ.2 • m); swap
    · simp only [kv_eq_zero_of_not_exists_beg σ no, zero_smul]
    refine congrArg (fun w => (_ : Cyc R q) • H.upW q w) (((flat ch hθ.fin (coef_translate hf (X.emb γ.2)⁻¹)).ft_eq_of_sameFirstColumns e k).trans ((flat ch hθ.fin hf).ft_eq_of_sameFirstColumns ?_ ?_).symm)
    · exact (inv_smul_eq_iff (g := X.emb γ.2) (b := m)).2 e
    · simpa [Side.mv, Side.mvMat, mul_assoc] using k.left (X.emb γ.2)⁻¹
  rw [pair_apply]
  obtain ⟨b, e, k⟩ | no := exists_sameFirstColumns_or_not (y * a.val) m; swap
  · simp only [kv_eq_zero_of_not_exists_beg σ no, zero_smul]
  obtain ⟨nb, al⟩ := k.alive ok.lev ok.proper ok.pos al.1 al.2
  obtain ⟨o, z⟩ := h.resolve_left nb
  rw [(flat ch hθ.fin hf).ft_eq_of_sameFirstColumns e k, show f b = 0 from z b (al o), map_zero, smul_zero]

end ArtinAllFields.Zeta.Pol
