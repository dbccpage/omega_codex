import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Chart
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.LeafPoint
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.GreenFunction

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Filter Topology
open Grand (Chain BlurredBall BallForms Test 𝔸f)
open Grand.𝔸 Patch
open Matrix hiding vec

variable {n k : ℕ} (K : Complexify n k)

theorem ext_real {A B : Matrix (Fin n) (Fin n) ℝ} (h : ∀ v, K.e (A *ᵥ v) = K.e (B *ᵥ v)) : A = B := ext_iff_mulVec.2 fun v => K.e.injective (h v)

theorem ext_int {A B : Matrix (Fin n) (Fin n) ℤ} (h : ∀ v, K.f (A *ᵥ v) = K.f (B *ᵥ v)) : A = B := ext_iff_mulVec.2 fun v => K.f.injective (h v)

theorem exists_toReal : ∃ F : Matrix (Fin k) (Fin k) ℂ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ, ∀ h v, K.e (F h *ᵥ v) = h *ᵥ K.e v := by
  choose F e using fun h : Matrix (Fin k) (Fin k) ℂ => show ∃ A : Matrix (Fin n) (Fin n) ℝ, ∀ v, K.e (A *ᵥ v) = h *ᵥ K.e v from
    ⟨LinearMap.toMatrix' (K.e.symm.toLinearMap ∘ₗ h.mulVecLin.restrictScalars ℝ ∘ₗ K.e.toLinearMap), by simp⟩
  exact ⟨.ofLinearMap ⟨⟨F, fun _ _ => ext_real K (by simp [e, add_mulVec])⟩, fun _ _ => ext_real K (by simp [e, smul_mulVec])⟩
    (ext_real K (by simp [e])) fun _ _ => ext_real K (by simp [e, ← mulVec_mulVec]), e⟩

theorem exists_toInt : ∃ F : Matrix (Fin k) (Fin k) GaussianInt →+* Matrix (Fin n) (Fin n) ℤ, ∀ h v, K.f (F h *ᵥ v) = h *ᵥ K.f v := by
  choose F e using fun h : Matrix (Fin k) (Fin k) GaussianInt => show ∃ A : Matrix (Fin n) (Fin n) ℤ, ∀ v, K.f (A *ᵥ v) = h *ᵥ K.f v from
    ⟨LinearMap.toMatrix' (AddMonoidHom.mk' (fun v => K.f.symm (h *ᵥ K.f v)) (by simp [mulVec_add])).toIntLinearMap, by simp⟩
  exact ⟨.mk' ⟨⟨F, ext_int K (by simp [e])⟩, fun _ _ => ext_int K (by simp [e, ← mulVec_mulVec])⟩ fun _ _ => ext_int K (by simp [e, add_mulVec]), e⟩

def toReal := (exists_toReal K).choose

def toInt := (exists_toInt K).choose

@[simp] theorem e_toReal (h v) : K.e (toReal K h *ᵥ v) = h *ᵥ K.e v := (exists_toReal K).choose_spec h v

@[simp] theorem f_toInt (h v) : K.f (toInt K h *ᵥ v) = h *ᵥ K.f v := (exists_toInt K).choose_spec h v

def intOver (R : Type) [Ring R] : Matrix (Fin k) (Fin k) GaussianInt →+* Matrix (Fin n) (Fin n) R := (Int.castRingHom R).mapMatrix.comp (toInt K)

theorem map_over {R S : Type} [Ring R] [Ring S] (f : R →+* S) (γ) : f.mapMatrix (intOver K R γ) = intOver K S γ := by ext; simp [intOver]

theorem over_real (γ) : intOver K ℝ γ = toReal K (complex γ) := ext_of_mulVec_single fun i => K.e.injective <| by
  rw [e_toReal, ← int_single (R := ℝ) i, K.comm, show intOver K ℝ γ *ᵥ (fun a => ((Pi.single i 1 : Fin n → ℤ) a : ℝ)) =
    fun a => ((toInt K γ *ᵥ Pi.single i 1) a : ℝ) from funext fun a => ((Int.castRingHom ℝ).map_mulVec ..).symm, K.comm, f_toInt]
  exact funext (GaussianInt.toComplex.map_mulVec _ _)

theorem rot_eq : K.rot = toInt K ((⟨0, 1⟩ : GaussianInt) • 1) := ext_of_mulVec_single fun i => K.f.injective <| by
  rw [f_toInt, smul_mulVec, one_mulVec, mulVec_single_one]; exact K.f.apply_symm_apply _

theorem exists_of_commute {A} (h : Commute A K.rot) : ∃ γ, A = toInt K γ := by
  have i (t) : K.f (A *ᵥ K.f.symm ((⟨0, 1⟩ : GaussianInt) • t)) = (⟨0, 1⟩ : GaussianInt) • K.f (A *ᵥ K.f.symm t) := by
    have r (v) : K.f (K.rot *ᵥ v) = (⟨0, 1⟩ : GaussianInt) • K.f v := by rw [rot_eq, f_toInt, smul_mulVec, one_mulVec]
    obtain ⟨v, rfl⟩ := K.f.surjective t
    rw [← r, ← r, K.f.symm_apply_apply, K.f.symm_apply_apply, mulVec_mulVec, mulVec_mulVec, h.eq]
  have s (z : GaussianInt) (t : Atom k) : z • t = z.re • t + z.im • (⟨0, 1⟩ : GaussianInt) • t := by ext <;> simp
  exact ⟨LinearMap.toMatrix' ⟨⟨fun t => K.f (A *ᵥ K.f.symm t), by simp [mulVec_add]⟩, fun z t => by
    simp only [RingHom.id_apply, s z, map_add, map_zsmul, mulVec_add, mulVec_smul, i]⟩, ext_int K (by simp)⟩

variable {c : Chain n} {x y : Point k} {κ κ' : Matrix (Fin n) (Fin n) Zhat} {M : ℕ}

def HasLabel (c : Chain n) (κ : Matrix (Fin n) (Fin n) Zhat) (x : Point k) : Prop :=
  ∃ b : BlurredBall n n, c.IsSmoothedChain b ∧ b.gf = κ ∧ Represents K b.toBallForms x

def Cong (M : ℕ) (κ κ' : Matrix (Fin n) (Fin n) Zhat) : Prop := ∃ X, κ = κ' + M • X

theorem cong_iff : Cong M κ κ' ↔ ∀ i j, (κ i j : 𝔸f) - κ' i j ∈ multiples M := by
  simp only [mem_multiples, Nat.cast_smul_eq_nsmul]
  refine ⟨fun ⟨X, e⟩ i j => ⟨_, (X i j).2, by simp [e, -nsmul_eq_mul]⟩, fun h => ?_⟩
  choose X m e using h
  exact ⟨of fun i j => ⟨X i j, m i j⟩, Matrix.ext fun i j => Subtype.ext (eq_add_of_sub_eq' (e i j).symm)⟩

variable (n) in
theorem exists_key (M : ℕ) : ∃ key : Matrix (Fin n) (Fin n) Zhat → ℕ, M ≠ 0 → ∀ κ, key κ < M ^ (n * n) ∧ ∀ κ', key κ = key κ' ↔ Cong M κ κ' := by
  obtain rfl | z := eq_zero_or_neZero M
  · exact ⟨0, by simp⟩
  choose r a b using fun y : Zhat => existsUnique_residue one_ne_zero (mem_multiples_one.2 y.2) M
  simp only [one_mul] at a b
  refine ⟨fun κ => Fintype.equivFin (Fin n × Fin n → ZMod M) fun i => r (κ i.1 i.2), fun _ κ => ⟨(Fin.is_lt _).trans_eq (by simp), fun κ' => ?_⟩⟩
  simp only [Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, funext_iff, Prod.forall, cong_iff]
  exact forall₂_congr fun i j => ⟨fun e => by simpa only [e, sub_sub_sub_cancel_right] using sub_mem (a (κ i j)) (a (κ' i j)),
    fun m => (b _ _ (by simpa only [sub_add_sub_cancel] using add_mem m (a (κ' i j)))).symm⟩

variable {K}

theorem isBlurred_smul {b b' : BlurredBall n n} (h : c.IsSmoothedChain b) (g : GL (Fin n) Grand.𝔸)
    (e : ∀ t, (b'.flow (t / c.z)).measure = (b.flow ((t + c.G (g⁻¹ • Chain.origin n)) / c.z)).measure.map (g.1 *ᵥ ·)) (ne : b'.q' ≠ 0) : (g • c).IsSmoothedChain b' := by
  obtain ⟨ρ, h⟩ := h.2
  have car := c.carries_smul g
  have up (s φ) : (g • c).upto s φ = _ := car.upto_eq s φ
  generalize c.G (g⁻¹ • Chain.origin n) = a at e up
  have r : Set.range (fun t => ρ (t + a)) = Set.range ρ := (add_right_surjective a).range_comp ρ
  refine Chain.Centred.isBlurred (z := c.z) (ρ := fun t => ρ (t + a)) ⟨⟨h.pos, ne, h.mono.comp (strictMono_id.add_const a), r ▸ h.lower, fun t t' φ => ?_,
    fun s m t t' => ?_⟩, fun φ => ?_⟩
  · simp only [up, sub_sub_sub_cancel_right, h.upto_sub, e, ← intervalIntegral.integral_comp_add_right, Chain.integral_map_mulVec]
  · exact Chain.Radii.ae_move g one_pos (h.carried s (r ▸ m) (t + a) (t' + a))
  refine ((h.tendsto (g⁻¹ • φ)).comp (tendsto_atBot_add_const_right _ a tendsto_id)).congr fun t => ?_
  simp [up]; ring

theorem HasLabel.isUnit : HasLabel K c κ x → IsUnit κ | ⟨b, _, e, _⟩ => e ▸ .of_mul_eq_one_right _ b.primitive.choose_spec

theorem HasLabel.smul (lab : HasLabel K c κ x) (g : GL (Fin n) Grand.𝔸) (Γ : GL (Fin n) ℚ) {h γ} (u : IsUnit κ') (eh : (realGL g).1 = toReal K h)
    (eγ : (Rat.castHom ℝ).mapMatrix Γ.1 = toReal K γ)
    (eκ : Zhat.subtype.mapMatrix κ' = (finiteGL g).1 * Zhat.subtype.mapMatrix κ * (algebraMap ℚ 𝔸f).mapMatrix Γ.1) :
    HasLabel K (g • c) κ' (rescale (Real.exp (c.G (g⁻¹ • Chain.origin n) / c.z)) (Real.exp (-(c.G (g⁻¹ • Chain.origin n) / c.z))) (move h γ x)) := by
  obtain ⟨b₀, hb, rfl, r⟩ := lab
  rw [← move_rescale]
  obtain ⟨b, eb⟩ : ∃ b, b = b₀.flow (c.G (g⁻¹ • Chain.origin n) / c.z) := ⟨_, rfl⟩
  have r := r.flow (c.G (g⁻¹ • Chain.origin n) / c.z)
  rw [show b₀.toBallForms.flow _ = b.toBallForms from congrArg (·.toBallForms) eb.symm] at r
  generalize rescale _ _ x = x at r
  let A := b.toBallForms.act (realGL g)
  let G := toReal K γ
  have uG : IsUnit G := (congrArg IsUnit eγ).mp (Γ.isUnit.map _)
  let b' : BlurredBall n n := ⟨⟨A.g * G, Gᵀ * A.q * G, A.q', le_rfl, by simpa using A.q_nonneg.conjTranspose_mul_mul_same G, A.q'_nonneg,
    by simpa [mul_add, add_mul, mul_assoc] using A.posDef.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit uG)⟩, κ', u.exists_left_inv⟩
  have quad (v) : b'.quad v = b.quad (G *ᵥ v) := show v ⬝ᵥ (Gᵀ * b.q * G) *ᵥ v = (G *ᵥ v) ⬝ᵥ b.q *ᵥ G *ᵥ v by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have pos (v) : b'.g *ᵥ v = (realGL g).1 *ᵥ b.g *ᵥ G *ᵥ v := by simp only [mulVec_mulVec, ← mul_assoc]; rfl
  have cast (t : Fin n → ℚ) : G *ᵥ (fun i => (t i : ℝ)) = fun i => ((Γ.1 *ᵥ t) i : ℝ) := by
    simp only [G, ← eγ]; exact funext fun i => ((Rat.castHom ℝ).map_mulVec ..).symm
  refine ⟨b', isBlurred_smul hb g (fun t => ?_) fun z => ?_, rfl, fun v => ?_, fun v => ?_, fun ξ => ?_⟩
  · rw [Chain.SmoothedBallAction.map_measure_eq (b := b) (b' := b') g ⟨(Γ.1 *ᵥ ·), (Γ⁻¹.1 *ᵥ ·), fun _ => by simp [-coe_units_inv], fun _ => by simp [-coe_units_inv]⟩ rfl
      (fun t => by rw [quad, cast]; rfl) (fun t => by rw [pos, cast]; rfl) fun t => ?_, eb, Chain.SmoothedBallAction.flow_flow, add_div]
    show Zhat.subtype.mapMatrix κ' *ᵥ ratToFinite t = (finiteGL g).1 *ᵥ Zhat.subtype.mapMatrix b.gf *ᵥ ratToFinite (Γ.1 *ᵥ t)
    rw [eκ, ← mulVec_mulVec, ← mulVec_mulVec, eb]; congr 2
    exact funext fun i => ((algebraMap ℚ 𝔸f).map_mulVec ..).symm
  · have z : (realGL g).1 * b.q' * (realGL g).1ᵀ = 0 := z
    rw [((isUnit_transpose _).2 (realGL g).isUnit).mul_left_eq_zero, Units.mul_right_eq_zero, eb] at z
    exact hb.2.choose_spec.ne_zero (by simpa [BlurredBall.flow, BallForms.flow] using z)
  · simp only [pos, eh, e_toReal, r.pos, G, move, Equiv.apply_symm_apply, ← mulVec_mulVec]
  · simp only [quad, r.quad, G, e_toReal, dotProduct_mulVec, move]
  have s (p) : K.e.symm (h *ᵥ p) = (realGL g).1 *ᵥ K.e.symm p := K.e.injective (by rw [eh]; simp)
  show ξ ⬝ᵥ ((realGL g).1 * b.q' * (realGL g).1ᵀ) *ᵥ ξ = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, r.blur]
  simp only [move, ← mulVec_smul, s, dotProduct_mulVec]

theorem exists_phase {a b : Vec k} (h : ∀ v, ‖a ⬝ᵥ v‖ ^ 2 = ‖b ⬝ᵥ v‖ ^ 2) : ∃ c : ℂ, ‖c‖ = 1 ∧ a = c • b := by
  have e (i) : ‖a i‖ = ‖b i‖ := by simpa using h (Pi.single i 1)
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨1, by simp, funext fun i => by simpa using e i⟩
  obtain ⟨i, (z : b i ≠ 0)⟩ := Function.ne_iff.1 z
  exact ⟨a i / b i, by simp [e, z], funext fun j => by
    have := h (Pi.single j 1 - Pi.single i (b j / b i))
    simp [mul_div_cancel₀ _ z, sub_eq_zero] at this; rw [this]; simp; ring⟩

theorem exists_integral {Γ : Matrix (Fin n) (Fin n) ℚ} (h : (algebraMap ℚ 𝔸f).mapMatrix Γ = Zhat.subtype.mapMatrix κ) :
    ∃ A, Γ = (Int.castRingHom ℚ).mapMatrix A ∧ κ = (Int.castRingHom Zhat).mapMatrix A := by
  have e (i j) : algebraMap ℚ 𝔸f (Γ i j) = κ i j := congrFun₂ h i j
  choose A a using fun i j => algebraMap_mem_Zhat.1 (e i j ▸ (κ i j).2)
  exact ⟨of A, Matrix.ext fun i j => (a i j).symm, Matrix.ext fun i j => Subtype.ext (by rw [← e, ← a]; simp)⟩

theorem fin_matrix {b b' : BlurredBall n n} {Γ : Matrix (Fin n) (Fin n) ℚ} {A : Matrix (Fin n) (Fin n) 𝔸f} (h : ∀ t, b'.fin (Γ *ᵥ t) = A *ᵥ b.fin t) :
    Zhat.subtype.mapMatrix b'.gf * (algebraMap ℚ 𝔸f).mapMatrix Γ = A * Zhat.subtype.mapMatrix b.gf := ext_of_mulVec_single fun i => by
  have s : ratToFinite (Pi.single i 1) = (Pi.single i 1 : Fin n → 𝔸f) := funext fun j => by by_cases e : j = i <;> simp [ratToFinite, e]
  rw [← s, ← mulVec_mulVec, ← mulVec_mulVec]
  exact .trans (congrArg _ (funext fun j => ((algebraMap ℚ 𝔸f).map_mulVec ..).symm)) (h (Pi.single i 1))

theorem HasLabel.commute (lab : HasLabel K c κ x) (hc : IsComplex K c) (ne : detAt x ≠ 0) : Commute κ (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1)) := by
  obtain ⟨b, hb, rfl, r⟩ := lab
  obtain ⟨-, -, g, e, m⟩ := hc b hb
  obtain ⟨Γ, F, G, -⟩ := exists_matrix m
  have R : (realGL g).1 = K.J := by change g.1.map Prod.fst = _; rw [e]; rfl
  have Z : (finiteGL g).1 = intOver K 𝔸f ((⟨0, 1⟩ : GaussianInt) • 1) := by change g.1.map Prod.snd = _; rw [e, rot_eq]; rfl
  have u : IsUnit b.g := (isUnit_iff_isUnit_det _).2 (by simpa [r.det_g])
  have : Γ = intOver K ℚ ((⟨0, 1⟩ : GaussianInt) • 1) := Matrix.map_injective (Rat.cast_injective (α := ℝ)) <|
    (u.mul_left_cancel (c := K.J) (G.trans (ext_real K fun v => by simp [R, ← mulVec_mulVec, r.pos, mulVec_smul]))).trans
      (by ext; simp [intOver, Complexify.J, ← rot_eq])
  refine Matrix.map_injective Zhat.subtype_injective (show Zhat.subtype.mapMatrix _ = Zhat.subtype.mapMatrix _ from ?_)
  simpa only [this, Z, map_over, map_mul] using fin_matrix F

theorem HasLabel.unique (lab : HasLabel K c κ x) (lab' : HasLabel K c κ' y) (z : M ≠ 0) (cong : Cong M κ' κ)
    (s : Commute κ (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1))) (s' : Commute κ' (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1))) :
    ∃ γ, IsUnit (1 + M • γ) ∧ ∃ c d : ℂ, ‖c‖ = 1 ∧ ‖d‖ = 1 ∧ y = rescale c d (move 1 (complex (1 + M • γ)) x) := by
  have : CharZero 𝔸f := (algebraMap ℚ 𝔸f).charZero_iff (algebraMap ℚ 𝔸f).injective |>.1 inferInstance
  have inj : Function.Injective ((Int.castRingHom Zhat).mapMatrix (m := Fin n)) := Matrix.map_injective Int.cast_injective
  have key {κ κ' x y} {M : ℕ} (lab : HasLabel K c κ x) (lab' : HasLabel K c κ' y) (z : M ≠ 0) (cong : Cong M κ' κ)
      (s : Commute κ (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1))) (s' : Commute κ' (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1))) :
      ∃ γ, κ' = κ * intOver K Zhat (1 + M • γ) ∧ ∃ c d : ℂ, ‖c‖ = 1 ∧ ‖d‖ = 1 ∧ y = rescale c d (move 1 (complex (1 + M • γ)) x) := by
    obtain ⟨u, rfl⟩ := lab.isUnit
    obtain ⟨X, rfl⟩ : ∃ X, κ' = u * (1 + M • X) := cong.elim fun X e => ⟨u⁻¹.1 * X, by rw [e, mul_add, mul_one, mul_smul_comm, u.mul_inv_cancel_left]⟩
    obtain ⟨b, hb, e, r⟩ := lab
    obtain ⟨b', hb', e', r'⟩ := lab'
    have m : b'.measure.map ((1 : GL (Fin n) Grand.𝔸).1 *ᵥ ·) = b.measure := by simpa using hb'.flow_measure_eq hb 0
    obtain ⟨Γ, F, G, Q⟩ := exists_matrix m
    have q := (Chain.Motion.exists_atom m).1
    have F := fin_matrix F
    simp only [map_one, Units.val_one, one_mul, transpose_one, mul_one, e, e', map_mul] at F G q
    have F := (u.isUnit.map Zhat.subtype.mapMatrix).mul_left_cancel F
    have M0 : (M : ℚ) ≠ 0 := by simpa
    obtain ⟨Δ, rfl⟩ : ∃ Δ, Γ = 1 + M • Δ := ⟨(M : ℚ)⁻¹ • (Γ - 1), by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ M0]; abel⟩
    simp only [map_add, map_one, map_nsmul, add_right_inj] at F
    obtain ⟨A, rfl, rfl⟩ := exists_integral (smul_right_injective _ M0 (by simpa only [Nat.cast_smul_eq_nsmul] using F))
    obtain ⟨γ, rfl⟩ := exists_of_commute K (A := A) (by
      have := (s.units_inv_left.mul_left s').sub_left (Commute.one_left _)
      rw [u.inv_mul_cancel_left, add_sub_cancel_left, ← map_nsmul] at this
      have := (rot_eq K ▸ this.of_map inj : Commute (M • A) K.rot).eq
      rw [smul_mul_assoc, mul_smul_comm] at this
      exact Matrix.ext fun i j => nsmul_right_injective z (congrFun₂ this i j))
    have eq : (1 + M • (Int.castRingHom ℚ).mapMatrix (toInt K γ)).map Rat.cast = toReal K (complex (1 + M • γ)) := by
      rw [← over_real, ← map_over K (Rat.castHom ℝ), map_add (intOver K ℚ), map_one, map_nsmul (intOver K ℚ)]; rfl
    rw [eq] at G Q
    refine ⟨γ, by rw [map_add, map_one, map_nsmul]; rfl, ?_⟩
    generalize complex (1 + M • γ) = γ at G Q
    obtain ⟨d, d1, eα⟩ := exists_phase (a := y.2.2) (b := x.2.2 ᵥ* γ) (K.e.surjective.forall.2 fun v => by
      rw [← r'.quad, ← dotProduct_mulVec, ← e_toReal, ← r.quad]
      show v ⬝ᵥ b'.q *ᵥ v = (_ *ᵥ v) ⬝ᵥ b.q *ᵥ _ *ᵥ v
      rw [← Q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose])
    obtain ⟨c, c1, ep⟩ := exists_phase (a := y.2.1) (b := x.2.1) fun v => by
      obtain ⟨ξ, h⟩ := (dotProductEquiv ℝ (Fin n)).surjective (Complex.reLm ∘ₗ (dotProductBilin ℝ ℝ).flip v ∘ₗ K.e.toLinearMap)
      have h (p) : ξ ⬝ᵥ K.e.symm p = (p ⬝ᵥ v).re := by simpa using LinearMap.congr_fun h (K.e.symm p)
      have := (r'.blur ξ).symm.trans (q ▸ r.blur ξ)
      simpa [h, Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    refine ⟨c, d, c1, d1, Prod.ext (show of y.1 = 1 * of x.1 * γ from ext_iff_mulVec.2 (K.e.surjective.forall.2 fun v => ?_)) (by simp [rescale, move, ← ep, ← eα])⟩
    rw [← r'.pos, ← G, one_mul, ← mulVec_mulVec, ← mulVec_mulVec, r.pos, e_toReal]
  obtain ⟨γ, e, rest⟩ := key lab lab' z cong s s'
  obtain ⟨δ, e', -⟩ := key lab' lab one_ne_zero ⟨κ - κ', by simp⟩ s' s
  refine ⟨γ, .of_mul_eq_one (1 + 1 • δ) (ext_iff_mulVec.2 (K.f.surjective.forall.2 fun v => ?_)), rest⟩
  rw [e, mul_assoc, ← map_mul, eq_comm, lab.isUnit.mul_eq_left, ← map_one (intOver K Zhat)] at e'
  rw [← f_toInt, inj e', f_toInt]

end FormsAsCovers.Infinity.Polar
