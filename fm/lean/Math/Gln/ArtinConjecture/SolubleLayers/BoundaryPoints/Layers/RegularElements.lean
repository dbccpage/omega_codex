import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.Basic
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Tori

noncomputable section
namespace ArtinSoluble.D.LayerAuxiliary
open Lines Matrix Filter
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Fam D} (L : D.TotallyRealLayer) {g h y : 𝔾 p} {q : Marked p}

theorem N_K (n : h ∈ Y.N) : h ∈ D.K := D.K_fixed h n.1
theorem N_Ω (n : h ∈ Y.N) : h ∈ D.Ω := D.Ω_fixed h n.1

theorem mem_N (h : D.GK) : ↑h ∈ Y.N ↔ toAbsoluteGalois p h = 1 ∧ Y.ρ h = 1 :=
  and_congr_right' Subtype.val_injective.mem_set_image

theorem N_conj (hg : g ∈ D.K) (n : h ∈ Y.N) : g * h * g⁻¹ ∈ Y.N := by
  obtain ⟨a, x, b, rfl⟩ := n
  exact ⟨(toAbsoluteGalois p).toMonoidHom.normal_ker.conj_mem _ a g, _, (MonoidHom.normal_ker Y.ρ).conj_mem x b ⟨g, hg⟩, rfl⟩

theorem N_θ (n : h ∈ Y.N) : D.g₀ * h * D.g₀⁻¹ ∈ Y.N := by
  have k := ((isConj D).conj h).2 (N_K n)
  refine (mem_N ⟨_, k⟩).2 ⟨(toAbsoluteGalois p).toMonoidHom.normal_ker.conj_mem h n.1 _, Y.isUnit_pol.mul_left_cancel ?_⟩
  simpa [((mem_N ⟨h, N_K n⟩).1 n).2] using Y.pol_eq ⟨h, N_K n⟩ ⟨_, k⟩ rfl

variable (Y) in
theorem N_mem : (Y.N : Set (𝔾 p)) ∈ nd 1 := by
  have : Countable Qb := Set.countable_univ_iff.1
    ((Algebraic.countable ℚ Qb).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  have a : ∀ᶠ y in nd (1 : 𝔾 p), ∀ x : Qb, toAbsoluteGalois p y ∈ MulAction.stabilizer GQ x := eventually_countable_forall.2 fun x =>
    countableNhds_le_nhds _ (((stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage (toAbsoluteGalois p).continuous).mem_nhds (by simp))
  have c : ContinuousAt (inK D.K.toSubgroup) 1 := Topology.IsInducing.subtypeVal.continuousAt_iff.2
    (continuousAt_id.congr (eventually_of_mem D.K.mem_nhds_one fun x hx => (congrArg Subtype.val (inK_of_mem hx)).symm))
  filter_upwards [a, countableNhds_le_nhds _ D.K.mem_nhds_one, (tendsto_countableNhds c).eventually (eventually_all.2 fun i =>
    eventually_all.2 fun j => eventually_eq_of_isCont (Y.isRep.cont i j) _)] with y a k b
  rw [inK_of_mem k, inK_of_mem (one_mem _)] at b
  exact (mem_N ⟨y, k⟩).2 ⟨AlgEquiv.ext a, (Matrix.ext b).trans (map_one Y.ρ)⟩

variable (Y) in
theorem eventually_N (g : 𝔾 p) : ∀ᶠ y in nd g, y * g⁻¹ ∈ Y.N :=
  tendsto_countableNhds (f := (· * g⁻¹)) (x := g) (by fun_prop) (by simpa using N_mem Y : (Y.N : Set (𝔾 p)) ∈ nd (g * g⁻¹))

theorem regular_Ω (r : Y.Regular y) : y ∈ D.Ω := by
  obtain ⟨γ, k, h, n, rfl⟩ := r
  exact D.Ω_galois.conj_mem γ (D.K_le_F k) _ (mul_mem (N_Ω n) D.g₀_mem)

theorem regular_mem (r : Y.Regular y) : y * D.g₀⁻¹ ∈ L.K := by
  refine mem_K L ?_ (mul_mem (regular_Ω r) (inv_mem D.g₀_mem))
  obtain ⟨γ, k, h, n, rfl⟩ := r
  simpa [mul_assoc] using mul_mem (mul_mem k (N_K n)) (((isConj D).conj _).2 (inv_mem k))

theorem split_of_isProbe (h : Y.IsTestPrime q) : q.w.Split D.K L.K := by
  obtain ⟨y, r, -, e⟩ := h.frob
  exact h.std.toIsOver.D_le L.K.isClosed (mem_K L h.std.isTau.1.2 (D.Ω_fixed _ (h.std.moving.toAbsoluteGalois_eq_one_of_mem_inertia h.std.isTau.1.1)))
    (mem_K L h.std.isFrob.1 (e ▸ mul_mem (regular_Ω r) (regular_Ω r)))

theorem isStd_of_isProbe (h : Y.IsTestPrime q) : IsStd L.K q := ⟨h.std.toIsDeep.of_split L.le (split_of_isProbe L h), h.std.tame⟩

theorem exists_sq_eq_of_isProbe (h : Y.IsTestPrime q) : ∃ y ∈ q.w.D, y * D.g₀⁻¹ ∈ L.K ∧ eps p y = -1 ∧ q.φ = y * y := by
  obtain ⟨y, r, f, e⟩ := h.frob
  refine ⟨y, Place.Aux.frob_mem f, regular_mem L r, ?_, e⟩
  obtain ⟨γ, k, h, n, rfl⟩ := r
  simp [eps_eq_one_of_toGQ_eq_one n.1, D.eps_g₀]

theorem exists_isProbe_smul (h : Y.IsTestPrime q) (hg : g ∈ D.K) : ∃ q', Y.IsTestPrime q' ∧ q'.w = g • q.w := by
  have m : (g • q.w).IsMoving := Place.isMoving_smul.2 h.std.moving
  obtain ⟨τ, t1, t2⟩ := Place.tame_surjOn m.not_mem_pPlaces 1
  obtain ⟨y, ⟨γ, k, x, n, r⟩, f, e⟩ := h.frob
  exact ⟨⟨g • q.w, τ, g * q.φ * g⁻¹⟩, ⟨.of_frob m ⟨t1, D.K_fixed _ (m.toAbsoluteGalois_eq_one_of_mem_inertia t1)⟩ t2 (h.std.isFrob.smul hg)
    (by simpa using h.std.deep.2 ⟨h.std.isFrob.mem_D, h.std.isFrob.1⟩), g * y * g⁻¹,
    ⟨g * γ, mul_mem hg k, x, n, by rw [r]; group⟩, Place.isFrob_top.1 ((Place.isFrob_top.2 f).smul trivial),
    by simp [e]⟩, rfl⟩

variable {R : Type} [CommRing R] {f : Y.𝕋 →+* R}

theorem rep_apply (hf : Y.Extends f) (g : L.G) : Y.rep L f g = Y.ρ.map (IsLocalization.lift hf) ⟨g, g.2.1⟩ := by
  rw [Fam.rep, dif_pos hf]; rfl

theorem ρ_N (j : Y.Loc →+* R) {h : D.GK} (n : ↑h ∈ Y.N) : Y.ρ.map j h = 1 := by simp [((mem_N h).1 n).2]

theorem rep_N (hf : Y.Extends f) {h : L.G} (n : ↑h ∈ Y.N) : Y.rep L f h = 1 := (rep_apply L hf h).trans (ρ_N _ n)

theorem rep_span (hf : Y.Extends f) (S : Submodule R (Matrix (ZMod p) (ZMod p) R))
    (h : ∀ g : L.G, ↑g ∈ D.Ω → Y.rep L f g ∈ S) (A) : A ∈ S := by
  have k : ∀ B : Matrix _ _ Y.Loc, B.map (IsLocalization.lift hf) ∈ S := fun B => by
    induction (Y.span.ge trivial : B ∈ _) using Submodule.span_induction with
    | mem B e => obtain ⟨g, hg, rfl⟩ := e; simpa [rep_apply L hf] using h ⟨g, mem_K L g.2 hg⟩ hg
    | zero => simp
    | add _ _ _ _ a b => rw [Matrix.map_add _ (map_add _)]; exact add_mem a b
    | smul r _ _ a => convert S.smul_mem (IsLocalization.lift hf r) a; ext; simp
  induction A using Matrix.induction_on with
  | h_add _ _ a b => exact add_mem a b
  | h_std_basis i j x => simpa using S.smul_mem x (k (single i j 1))

theorem rep_line (hf : Y.Extends f) {φ : L.G} (e : ∃ γ ∈ D.K, ∃ h ∈ Y.N, φ = γ * (h * (D.g₀ * D.g₀)) * γ⁻¹) :
    ↑φ ∈ D.Ω ∧ ∃ ℓ, IsLineMat 1 (Y.rep L f φ) ℓ 0 0 := by
  obtain ⟨γ, k, h, n, e⟩ := e
  refine ⟨e ▸ D.Ω_galois.conj_mem γ (D.K_le_F k) _ (mul_mem (N_Ω n) (mul_mem D.g₀_mem D.g₀_mem)), ?_⟩
  obtain ⟨ℓ, l⟩ := Y.line
  rw [inK_of_mem (isConj D).sq] at l
  have l := (l.conj (P := Y.ρ ⟨γ, k⟩) (P' := Y.ρ ⟨γ, k⟩⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one])).map
    (IsLocalization.lift hf)
  rw [mul_one, ← map_mul, mul_inv_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _), map_zero] at l
  rw [rep_apply L hf, show (⟨φ, φ.2.1⟩ : D.GK) = ⟨γ, k⟩ * (⟨h, N_K n⟩ * ⟨_, (isConj D).sq⟩) * ⟨γ, k⟩⁻¹ from Subtype.ext e,
    MatRep.map_apply, map_mul, map_mul, map_mul, ((mem_N ⟨h, N_K n⟩).1 n).2, one_mul]
  exact ⟨_, l⟩

theorem rep_pol (hf : Y.Extends f) (c : IsConj L.K D.g₀) :
    ∃ T : Module.End R (Matrix (ZMod p) (ZMod p) R), ∀ g, (Y.rep L f (c.θ g)⁻¹)ᵀ = T (Y.rep L f g) := by
  obtain ⟨P, hP⟩ := Y.isUnit_pol.map (IsLocalization.lift hf : Y.Loc →+* R).mapMatrix
  refine ⟨LinearMap.mulLeftRight R (P.1ᵀ, P⁻¹.1ᵀ), fun g => ?_⟩
  have e : (Y.rep L f g)ᵀ * P * Y.rep L f (c.θ g) = P := by
    have := congrArg (IsLocalization.lift hf : Y.Loc →+* R).mapMatrix (Y.pol_eq ⟨g, g.2.1⟩ ⟨c.θ g, (c.θ g).2.1⟩ rfl)
    rw [map_mul, map_mul, ← hP] at this
    rwa [rep_apply L hf, rep_apply L hf]
  have e := congrArg (fun A => P⁻¹.1 * (A * Y.rep L f (c.θ g)⁻¹)) e
  simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, Units.inv_mul_cancel_left] at e
  rw [← e, transpose_mul, transpose_mul]; rfl

open Polynomial in
theorem line_root {ν : Type} [Fintype ν] [DecidableEq ν] {φ : Matrix ν ν R} {ℓ} (h : IsLineMat 1 φ ℓ 0 0) :
    φ.charpolyRev.eval 1 = 0 ∧ IsUnit (φ.charpolyRev.derivative.eval 1) := by
  obtain ⟨e, e1, e2⟩ := h.exists_fixed
  have u := h.isUnit e1
  have a : φ * vecMulVec e ℓ = vecMulVec e ℓ := by rw [mul_vecMulVec, e2]
  have b : vecMulVec e ℓ * φ = vecMulVec e ℓ := by simp [vecMulVec_mul, h.vecMul_φ]
  have c : vecMulVec e ℓ * vecMulVec e ℓ = vecMulVec e ℓ := by simp [vecMulVec_mul_vecMulVec, e1]
  have d : (vecMulVec e ℓ).charpolyRev = 1 - X := by
    rw [charpolyRev, vecMulVec_eq Unit, Matrix.map_mul, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul,
      ← Matrix.map_mul, det_unique]
    simp [-Matrix.map_mul, e1]
  generalize vecMulVec e ℓ = P at *
  have k : φ.charpolyRev = (1 - X) * (φ - P).charpolyRev := by
    have z : P.map C * (φ - P).map C = 0 := by rw [← Matrix.map_mul, mul_sub, b, c]; simp
    rw [← d, charpolyRev, charpolyRev, charpolyRev, ← det_mul]
    simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_smul_comm, z]
    simp [Matrix.map_sub, smul_sub]
  have v : (φ - P).charpolyRev.eval 1 = (1 - (φ - P)).det := by
    rw [charpolyRev, ← coe_evalRingHom, RingHom.map_det, map_sub, map_one]
    congr; ext; simp
  have w : φ - 1 + (1 + 0 : R) • P = (1 - (φ - P)) * (P + P - 1) := by simp [mul_sub, sub_mul, mul_add, a, c]; abel
  rw [w, isUnit_iff_isUnit_det, det_mul] at u
  rw [k]
  simpa [v] using isUnit_of_mul_isUnit_left u

end ArtinSoluble.D.LayerAuxiliary
