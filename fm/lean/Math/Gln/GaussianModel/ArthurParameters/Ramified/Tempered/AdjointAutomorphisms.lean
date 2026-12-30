import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.WallsPanels

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Ramified.Tempered
open Change NumberField Matrix Filter Topology Cartan IsDedekindDomain.HeightOneSpectrum
open Chevalley (char Disc diagGL coe_diagGL diagonal_mul_exp)
open KatoIdentity (root value)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace ComplexConjugate Pointwise MatrixGroups
variable {ι n E H H' : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [Field E] [NumberField E] {v : Place E}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "K" => adicCompletion E v
local notation "O" => adicCompletionIntegers E v
variable {π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H} {ρ : G.points (v.adicCompletion E) →* H' ≃ₗᵢ[ℂ] H'} {x g k u : G.points (v.adicCompletion E)}
  {χ : ι → (v.adicCompletion E)ˣ} {b : ι → ℤ} {a : C.AffRoot} {f ω : H} {c : ℝ} {N : ℕ}
attribute [local irreducible] IwahoriSubgroup₂ loc affineWeylLift

variable (G) in
theorem exists_twist (χ : ι → Kˣ) : ∃ θ : G.points K →* G.points K, (∃ d : n → Kˣ, ∀ x, θ x = diagGL d * x.1 * (diagGL d)⁻¹) ∧ (∀ z, θ (toral G z) = toral G z) ∧
    ∀ α c, θ (root G α c) = root G α (char (KatoIdentity.coef C α.wt) χ * c) := by
  let t := MulAut.conj (diagGL fun k => char (KatoIdentity.coef C (G.wt k)) χ)
  have e (α c) : t (G.x α c) = G.x α (char (KatoIdentity.coef C α.wt) χ * c) := by
    refine mul_inv_eq_of_eq_mul (Units.ext ?_)
    simp only [Units.val_mul, Chevalley.coe_x, coe_diagGL]
    refine diagonal_mul_exp (fun k l ne => ?_) c
    rw [eq_add_of_sub_eq' ((G.wt_E α k l ne).trans (KatoIdentity.coef_root α).symm), KatoIdentity.coef_add, Chevalley.char_add, mul_comm]
  exact ⟨(t.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ <| KatoIdentity.mem_of_roots ((G.points K).comap _) fun α c =>
    Set.mem_of_eq_of_mem (s := (G.points K : Set (GL n K))) (e α c) (G.x_mem _ _), ⟨_, fun _ => rfl⟩,
    fun _ => Subtype.ext ((Commute.all _ _).map diagGL).mul_inv_cancel, fun α c => Subtype.ext (e α c)⟩

variable (G) in
def twist (χ : ι → Kˣ) : G.points K →* G.points K := (exists_twist G χ).choose

variable (G χ) in
theorem twist_conj : ∃ d : n → Kˣ, ∀ x, twist G χ x = diagGL d * x.1 * (diagGL d)⁻¹ := (exists_twist G χ).choose_spec.1

@[fun_prop] theorem continuous_twist : Continuous (twist G χ) :=
  let ⟨_, e⟩ := twist_conj G χ; continuous_induced_rng.2 (((continuous_const.mul continuous_subtype_val).mul continuous_const).congr fun x => (e x).symm)

@[simp] theorem twist_units (z) : twist G χ (units G v z) = units G v z := (exists_twist G χ).choose_spec.2.1 _

theorem twist_root (α c) : twist G χ (root G α c) = root G α (char (KatoIdentity.coef C α.wt) χ * c) := (exists_twist G χ).choose_spec.2.2 α c

attribute [irreducible] twist

@[simp] theorem coef_simple (i) : KatoIdentity.coef C (C.A i) = Pi.single i 1 := by simpa using! KatoIdentity.coef_vecMul (C := C) (Pi.single i 1)

@[simp] theorem twist_twist (ψ x) : twist G χ (twist G ψ x) = twist G (χ * ψ) x := KatoIdentity.eq_of_roots ((twist G χ).comp (twist G ψ)) _ (by simp [twist_root, mul_assoc]) x

@[simp] theorem twist_one : twist G 1 x = x := KatoIdentity.eq_of_roots _ (.id _) (by simp [twist_root]) x

theorem twist_bijective : Function.Bijective (twist G χ) := Function.bijective_iff_has_inverse.2 ⟨twist G χ⁻¹, fun _ => by simp, fun _ => by simp⟩

def move (b : ι → ℤ) (a : C.AffRoot) : C.AffRoot := ⟨a.root, value b a.root + a.level⟩

variable (v) in
def coweight (b : ι → ℤ) (z : ι → Oˣ) : ι → Kˣ := ((disc v).τ ^ b ·) * fun i => Units.map (algebraMap O K) (z i)

theorem exists_coweight (χ : ι → Kˣ) : ∃ b z, χ = coweight v b z := by
  choose b z e using fun i => Disc.IsField.exists_unit (D := disc v) _ (χ i).ne_zero
  exact ⟨b, z, funext fun i => Units.ext (e i)⟩

theorem twist_mem_wall (b z) (m : u ∈ wall G v a) : twist G (coweight v b z) u ∈ wall G v (move b a) := by
  obtain ⟨c, m, rfl⟩ := m
  refine ⟨_, ?_, (twist_root ..).symm⟩
  rw [coweight, map_mul, Chevalley.char_zpow, ← Chevalley.map_char]
  exact (disc v).mul_mem ((disc v).mul_mem ((disc v).zpow_mem _) ((disc v).map_mem _) (add_zero _).ge) m le_rfl

theorem exists_move (b : ι → ℤ) : ∃ w : C.AffWeyl, ∀ a : C.AffRoot, a.Pos → (move b (w • a)).Pos := by
  let S (w : C.AffWeyl) := {a : C.AffRoot | a.Pos ∧ ¬(move b (w • a)).Pos}
  have fin (w) : (S w).Finite := (Set.finite_iUnion fun α => (Set.finite_Icc 0 (-(move b (w • ⟨α, 0⟩)).level)).image (AffRoot.mk α)).subset fun a m =>
    Set.mem_iUnion.2 ⟨a.root, a.level, by obtain ⟨p, q⟩ := m; simp [AffRoot.Pos, move] at p q ⊢; omega, rfl⟩
  obtain ⟨w, min⟩ : ∃ w, ∀ x, ¬(S x).ncard < (S w).ncard := ⟨_, Function.not_lt_argmin fun w => (S w).ncard⟩
  have h (s : C.Node) : (move b (w • s.aff)).Pos := by_contra fun n => min (w * s.refl) <| by
    rw [← Set.ncard_image_of_injective _ (MulAction.injective s.refl)]
    refine Set.ncard_lt_ncard ⟨?_, fun sub => ?_⟩ (fin w)
    · rintro _ ⟨a, ⟨p, q⟩, rfl⟩
      rw [mul_smul] at q
      exact ⟨s.smul_pos a p (by rintro rfl; exact q (by convert AffRoot.neg_pos.2 n; ext <;> simp [move]; ring)), q⟩
    · obtain ⟨a, ⟨p, -⟩, e⟩ := sub ⟨s.pos, n⟩
      simp [eq_inv_smul_iff.2 e] at p
  refine ⟨w, fun a p => ?_⟩
  obtain ⟨M, ν, e⟩ : ∃ M ν, ∀ a : C.AffRoot, (move b (w • a)).Pos ↔ 0 < M * a.level + a.root.wt ⬝ᵥ ν := by
    obtain ⟨M, e⟩ := AffRoot.exists_height C
    have k (α : C.Root) : α.wt ⬝ᵥ C.A.adjugate *ᵥ b = C.A.det * value b α := by
      rw [← KatoIdentity.coef_root α, ← dotProduct_mulVec, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, dotProduct_smul]; rfl
    refine ⟨C.A.det * M, w.lin⁻¹.co (C.A.det • (M • w.shift + C.reg) + M • C.A.adjugate *ᵥ b), fun a => ?_⟩
    rw [e, ← Weyl.wt_dot, ← mul_pos_iff_of_pos_left C.finite.det_pos, ← Root.smul_wt]
    simp only [dotProduct_add, dotProduct_smul, k]; simp [move]; ring_nf
  simp only [e] at h ⊢
  have d (i) : 0 < C.A i ⬝ᵥ ν := by simpa [Node.aff] using h (.inl i)
  obtain p | ⟨e, p⟩ := p
  · obtain ⟨θ, t, m⟩ := (-a.root).exists_highest
    have h₁ := h (.inr ⟨θ, t⟩)
    have h₂ := IsDominant.nonneg (fun i => (d i).le) m
    have h₃ := cone_pos d t.pos.mem_cone θ.wt_ne_zero
    simp [Node.aff] at h₁ h₂
    nlinarith
  · simpa [e] using cone_pos d p.mem_cone a.root.wt_ne_zero

variable (G) in
def auto (χ : ι → Kˣ) (g : G.points K) : G.points K →* G.points K := (twist G χ).comp (MulAut.conj g)

theorem auto_apply : auto G χ g x = twist G χ (g * x * g⁻¹) := rfl

theorem auto_surjective : Function.Surjective (auto G χ g) := twist_bijective.2.comp (MulAut.conj g).surjective

theorem continuous_auto : Continuous (auto G χ g) := continuous_twist.comp (by change Continuous (g * · * g⁻¹); fun_prop)

theorem exists_auto (χ : ι → Kˣ) : ∃ g, IwahoriSubgroup₂ G v ≤ (IwahoriSubgroup₂ G v).comap (auto G χ g) := by
  obtain ⟨b, z, rfl⟩ := exists_coweight χ
  obtain ⟨w, h⟩ := exists_move (C := C) b
  exact ⟨affineWeylLift G v w, iwahoriSubgroup_le (fun z => let ⟨z, e⟩ := conj_units (G := G) (w := w) z; by rw [Subgroup.mem_comap, auto_apply, e, twist_units]; exact units_mem z)
    fun a p u m => wall_le (h a p) (twist_mem_wall b z (conj_mem_wall.2 m))⟩

theorem blind_of_blind_comp_adjointAut (h : ∀ x, BlindOrthogonalToIwahoriFixedTranslate (π.comp (auto G χ g)) ω x) (x) : BlindOrthogonalToIwahoriFixedTranslate π ω x := fun f m => by
  obtain ⟨y, le⟩ := exists_auto (G := G) χ
  obtain ⟨z, e⟩ := auto_surjective (χ := χ) (g := g) (x * (twist G χ (g * y⁻¹))⁻¹)
  simpa [e] using h z (π (twist G χ (g * y⁻¹)) f) fun k p => by simpa [auto_apply] using congr(π (twist G χ (g * y⁻¹)) $(m _ (le p)))

theorem loc_twist (z) : loc (twist G (coweight v 0 z) x) = loc x := by
  have mem (z) {a u} (m : u ∈ wall G v a) : twist G (coweight v 0 z) u ∈ wall G v a := by simpa [move, value] using twist_mem_wall 0 z m
  have le (z) : IwahoriSubgroup₂ G v ≤ (IwahoriSubgroup₂ G v).comap (twist G (coweight v 0 z)) := iwahoriSubgroup_le (by simp [units_mem]) fun a p u m => wall_le p (mem z m)
  suffices ∀ w, ∃ x : G.points K, loc x = w ∧ loc (twist G (coweight v 0 z) x) = w by
    obtain ⟨y, p, q⟩ := this (loc x)
    obtain ⟨i, a, j, b, e⟩ := loc_eq_loc.1 p.symm
    rw [← q, e, map_mul, map_mul, loc_mul (le z b), mul_loc (le z a)]
  intro w; induction w using AffWeyl.induction with
  | one => exact ⟨1, by simp⟩
  | step w s p ih =>
    obtain ⟨x, rfl, e⟩ := ih
    obtain ⟨m, k⟩ : twist G (coweight v 0 z) (localAffineRootSL2 G v s SL2.weyl) ∈ (localAffineRootSL2 G v s).range := by
      obtain ⟨a, p⟩ := mem_wall.1 (mem z (upper_mem (s := s) 1))
      obtain ⟨b, q⟩ := mem_wall.1 (mem z (u := localAffineRootSL2 G v s (SL2.lower (-1))) (mem_wall.2 ⟨_, (G.affineRootSL2_lower ..).symm⟩))
      rw [SL2.weyl_eq]; simp only [map_mul]
      exact mul_mem (mul_mem ⟨_, Subtype.ext p⟩ ⟨_, Subtype.ext ((G.affineRootSL2_lower ..).trans q)⟩) ⟨_, Subtype.ext p⟩
    refine ⟨_, loc_up p weyl_notMem, ?_⟩
    rw [map_mul, ← k, loc_up (e ▸ p), e]
    refine fun h => weyl_notMem (G := G) (v := v) (s := s) ?_
    simpa [k, show coweight v 0 z⁻¹ * coweight v 0 z = 1 from funext (by simp [coweight])] using le z⁻¹ h

theorem _root_.ArthurParameters.Ramified.IsSteinberg.transport (h : IsSteinberg π f) (T : H →ₗ[ℂ] H') (e : ∀ x ∈ G.integral v, ρ x (T f) = T (π x f)) : IsSteinberg ρ (T f) := by
  obtain ⟨p, q⟩ := isSteinberg_iff.1 h
  refine isSteinberg_iff.2 ⟨fun k m => by rw [e k (iwahori_le_integral₂ m), p k m], fun i => ?_⟩
  have m (o) : side G v (.inl i) o ∈ G.integral v := ⟨_, G.sl_mem_points (C.simple i) (line v o), by simp [side, localAffineRootSL2, Chevalley.affineRootSL2, Node.aff, G.map_sl]⟩
  simp only [around_apply, e _ (m _), ← map_sum] at q ⊢; rw [q, map_zero]

theorem decays_of_isometry (h : Decays ρ c N) (T : H →ₗᵢ[ℂ] H') (e : ∀ x f, ρ x (T f) = T (π x f)) : Decays π c N := fun f s x => by
  simpa [e] using h _ (s.transport T.toLinearMap fun x _ => e x f) x

theorem decays_units (h : Decays π c N) (z) : Decays (π.comp (twist G (coweight v 0 z))) c N := fun f s x => by
  let θ := MulEquiv.ofBijective _ (twist_bijective (G := G) (χ := coweight v 0 z))
  have e (x) : loc (θ x) = loc x := loc_twist z
  have fix : f ∈ fixed π (IwahoriSubgroup₂ G v) := θ.surjective.forall.2 fun k m => s.fixed k (by rwa [← loc_eq_one, ← e, loc_eq_one])
  let σ : _ ⧸ IwahoriSubgroup₂ G v ≃ _ ⧸ IwahoriSubgroup₂ G v := Quotient.congr θ.toEquiv fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← loc_eq_one, ← e, loc_eq_one, map_mul, map_inv]; rfl
  have := h f ⟨fix, fun i => (finsum_mem_eq_of_bijOn σ (σ.bijOn (QuotientGroup.forall_mk.2 fun x => ?_)) (QuotientGroup.forall_mk.2 fun x _ => ?_)).symm.trans (s.sumPanelEqNeg i)⟩ (θ x)
  · rwa [show G.pos (disc v) (θ x) = G.pos (disc v) x by simpa only [loc] using e x] at this
  · exact (mem_orbit (x := θ x)).trans (e x ▸ mem_orbit.symm)
  · exact (KatoIdentity.rep_out s.fixed x).trans (KatoIdentity.rep_out fix (θ x)).symm

open scoped AdeleRing in
theorem decays_auto (h : Decays (forms G v) c N) (χ g) : Decays ((forms G v).comp (auto G χ g)) c N := by
  suffices Decays ((forms G v).comp (twist G χ)) c N by
    generalize forms G v = π at this
    exact decays_of_isometry this (π (twist G χ g⁻¹)).toLinearIsometry (by simp [auto_apply])
  obtain ⟨field, -, t, e⟩ := KatoIdentity.global_spec v
  choose b z k using fun i => field.exists_unit _ (χ i).ne_zero
  rw [show twist G χ = (twist G ((KatoIdentity.global v).τ ^ b ·)).comp (twist G (coweight v 0 z)) by
    ext1; rw [MonoidHom.comp_apply, twist_twist]; congr 2; exact funext fun i => Units.ext (by simp [coweight, k])]
  rw [← MonoidHom.comp_assoc]; refine decays_units ?_ z
  obtain ⟨U, p⟩ := KatoIdentity.exists_isometry (E := E) (G := G) (KatoIdentity.outer G (Units.map (algebraMap E 𝔸[E]).toMonoidHom t) b) (KatoIdentity.continuous_outer ..).measurable
    (KatoIdentity.outerAut G _ (.ofAdd b)).surjective (KatoIdentity.outer_mem G (algebraMap E 𝔸[E]) t b)
  refine decays_of_isometry h U fun x f => ?_
  have := KatoIdentity.eq_of_roots ((KatoIdentity.outer G (Units.map (algebraMap E 𝔸[E]).toMonoidHom t) b).comp (G.place v)) ((G.place v).comp (twist G ((KatoIdentity.global v).τ ^ b ·)))
    (fun α c => by
      simp only [MonoidHom.comp_apply, KatoIdentity.outer_root, twist_root, Chevalley.char_zpow, KatoIdentity.place_root]
      rw [← e, ← map_zpow, ← map_zpow]
      exact congrArg _ (KatoIdentity.adeleAt_mul v (t ^ value b α).1 c).symm) x
  simp only [MonoidHom.comp_apply] at this
  simp only [MonoidHom.comp_apply, ← p, this]

end ArthurParameters.Ramified.Tempered
