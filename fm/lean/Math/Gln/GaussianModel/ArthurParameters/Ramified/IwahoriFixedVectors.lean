import Gln.GaussianModel.ArthurParameters.Ramified.AffineWeylProductFactor
import Gln.GaussianModel.ArthurParameters.BaseChange.HilbertUnitaryRepresentations
import Gln.GaussianModel.ArthurParameters.Satake.ChamberHecke

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Chevalley _root_.ArthurParameters.Bound
open Satake (residues mem_scheme)
open scoped InnerProductSpace MatrixGroups
variable {ι ι₁ ι₂ n n₁ O K H H₁ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [CommRing O] [Field K] [Algebra O K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {C : Cartan ι} {C₁ : Cartan ι₁} {C₂ : Cartan ι₂} {G : Chevalley C n} {G₁ : Chevalley C₁ n₁} (D : Disc O K) [D.IsField] {D₁ : Disc O K} [D₁.IsField]

structure Respects (D₁ D : Disc O K) (φ : G₁.points K →* G.points K) (ν : C₁.Node → C.Node) : Prop where
  le {x : G₁.points K} : x.1 ∈ G₁.I D₁ → (φ x).1 ∈ G.I D
  mapPanel (s : _) : ∃ ε, ∀ m, φ (rationalAffineRootSL2 G₁ D₁ s m) = rationalAffineRootSL2 G D (ν s) (SL2.twist ε m)

theorem Parts.respects [IsLocalRing O] (S : Parts C C₁ C₂) (ψ : GL n₁ K →* GL n K) {φ : G₁.points K →* G.points K} (e : ∀ x, φ x = ψ x)
    (h : ∀ i c, ψ (G₁.x (C₁.simple i) c) = G.x (C.simple (S.left i)) c ∧ ψ (G₁.x (-C₁.simple i) c) = G.x (-C.simple (S.left i)) c) : Respects D D φ S.node := by
  have N (i) : ψ (G₁.N i) = G.N (S.left i) := by simp [← sl_weyl, SL2.weyl_eq, sl_upper, sl_lower, h]
  have roots (α) : ∃ ε : ℤˣ, ∀ c, ∀ β ∈ ({α, -α} : Set _), ψ (G₁.x β c) = G.x (S.root β) (ε.1 * c) := by
    refine Root.induction (fun i => ⟨1, by simp [h]⟩) (fun i α ⟨ε, p⟩ => ?_) α
    obtain ⟨⟨a, q⟩, b, r⟩ := And.intro (G₁.word_mul_x (R := K) α [i]) (G.word_mul_x (R := K) (S.root α) [S.left i])
    refine ⟨b * ε * a, fun c => (MulAction.surjective (C₁.s i)).forall.2 fun β m => ?_⟩
    replace m : β ∈ ({α, -α} : Set _) := by simpa [← Root.smul_neg] using m
    replace q := congrArg ψ (q (a.1 * c) β m)
    replace r := (r (ε.1 * (a.1 * c)) (S.root β) (by obtain rfl | rfl := m <;> simp)).eq
    simp [N, p _ β m, ← mul_assoc, ← Int.cast_mul] at q r
    simpa using q.symm.trans r
  have sl (a) : ∃ ε, ∀ m, ψ (G₁.affineRootSL2 D a m) = G.affineRootSL2 D (S.wall a) (SL2.twist ε m) := by
    obtain ⟨ε, p⟩ := roots a.root
    refine ⟨Units.map (Int.castRingHom O) ε, fun m => ?_⟩
    obtain ⟨_, _, _, _, rfl⟩ := SL2.exists_word m
    simp [affineRootSL2_lower, affineRootSL2_upper, p _ a.root, p _ (-a.root), mul_left_comm]
  have torus (z) : ψ (G₁.affTorus D z) ∈ G.I D := by
    refine Pi.mulSingle_induction (fun z => ψ (G₁.affTorus D z) ∈ G.I D) z (by simp) (fun _ _ p q => by simpa using mul_mem p q) fun i z => ?_
    rw [show Pi.mulSingle i z = fun j => z ^ (C₁.simple i).co j by ext1; simp [Pi.mulSingle_apply, Pi.single_apply], ← G₁.affineRootSL2_diag D ⟨C₁.simple i, 0⟩,
      (sl _).choose_spec, SL2.twist_diag, affineRootSL2_diag]
    exact affTorus_mem ..
  refine ⟨fun m => ?_, fun s => (sl s.aff).imp fun _ p m => Subtype.ext (by simp [e, coe_panel_eq_affSL, p])⟩
  obtain ⟨u, m, z, k⟩ := (mem_I ..).1 m
  rw [e, k, map_mul]
  refine mul_mem (G₁.gauge_le D (H := (G.I D).comap ψ) (by simp) (fun z _ => torus z) (fun α c => ?_) m) (torus z)
  rw [Subgroup.mem_comap, (sl _).choose_spec, SL2.twist_upper]
  exact G.proUnipotentIwahori_le D (G.upper_mem_proUnipotentIwahori D ((S.wall_pos _).2 (by split_ifs with p; exacts [.inr ⟨rfl, p⟩, .inl one_pos])) _)

variable (D₁) in
theorem disc_span : Ideal.span {D₁.t} = .span {D.t} :=
  have (D D₁ : Disc O K) [D.IsField] [D₁.IsField] := Ideal.span_singleton_le_span_singleton.2 (not_not.1 (mt D.isUnit_iff.2 (Disc.IsField.not_isUnit (D := D₁))))
  (this ..).antisymm (this ..)

theorem disc_unit (D₁ : Disc O K) [D₁.IsField] : ∃ u : Oˣ, D₁.τ = D.τ * Units.map (algebraMap O K) u := by
  have := D.injective.isDomain
  obtain ⟨u, e⟩ := Ideal.span_singleton_eq_span_singleton.1 (disc_span D₁ D)
  exact ⟨u, Units.ext (by simp [← Disc.map_t, ← e])⟩

variable (G D₁) in
theorem respects_disc : Respects D₁ D (.id (G.points K)) id := by
  obtain ⟨u, e⟩ := disc_unit D D₁
  refine ⟨fun m => G.group_mono (fun _ c k => ?_) m, fun s => ⟨u ^ s.aff.level, fun m => Subtype.ext ?_⟩⟩
  · obtain ⟨d, rfl⟩ := D₁.mem_pow.1 k
    exact D.mem_pow.2 ⟨_, by rw [e, mul_zpow, ← map_zpow, Units.val_mul, mul_assoc, map_mul]; rfl⟩
  simp [coe_panel_eq_affSL, affineRootSL2, SL2.map_twist, SL2.twist_twist, e, mul_zpow]

variable [Finite (O ⧸ Ideal.span {D.t})] [Finite (O ⧸ Ideal.span {D₁.t})] (π : G.points K →* H ≃ₗᵢ[ℂ] H) (s : C.Node)

abbrev Fix := Change.fixed π ((G.I D).subgroupOf _)

def spread : Fix D π →ₗ[ℂ] Chamber G D → H := .pi fun c => (π c.out).toLinearMap ∘ₗ Submodule.subtype _

@[simp] theorem spread_mk (ξ) (g : G.points K) : spread D π ξ g = π g ξ := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul ((G.I D).subgroupOf _) g
  simp [spread, e, ξ.2 k k.2]

theorem spread_smul (ξ) (g : G.points K) : ∀ c, spread D π ξ (g • c) = π g (spread D π ξ c) := QuotientGroup.forall_mk.2 (by simp)

theorem exists_residues : ∃ (J : Type) (_ : Fintype J) (a : J → O), Function.Bijective (D.res ∘ a) ∧ Fintype.card J = residues D :=
  letI := Fintype.ofFinite (O ⧸ Ideal.span {D.t})
  ⟨O ⧸ Ideal.span {D.t}, this, Quotient.out, by convert Function.bijective_id; exact funext Quotient.out_eq, Fintype.card_eq_nat_card⟩

theorem heckeOperator_spread_apply (ξ) (g : G.points K) : hop s (spread D π ξ) g = π g (hop s (spread D π ξ) (1 : G.points K)) := by
  obtain ⟨_, _, _, b, -⟩ := exists_residues D
  simp only [heckeOperator_eq_sum₂ s b]; simp

theorem heckeOperator_one_eq_add_finsum_orbit (f : Chamber G D → H) :
    hop s f (1 : G.points K) = f (1 : G.points K) + ∑ᶠ c ∈ MulAction.orbit ((G.I D).subgroupOf (G.points K)) (↑(1 * rationalAffineRootSL2 G D s SL2.weyl) : Chamber G D), f c := by
  classical
  have near : Bound.Near s (1 : G.points K) (↑(1 * rationalAffineRootSL2 G D s SL2.weyl) : Chamber G D) := ⟨1, _, rfl, rfl⟩
  have ne : (↑(1 * rationalAffineRootSL2 G D s SL2.weyl) : Chamber G D) ≠ (1 : G.points K) := by
    simpa [← isUnit_iff_dvd_one, Disc.IsField.not_isUnit] using chamber_mul_panel_eq_iff_dvd (G := G) (D := D) (s := s) (g := 1) (a := SL2.weyl) (b := 1)
  have fix (k : (G.I D).subgroupOf (G.points K)) : k.1 • ((1 : G.points K) : Chamber G D) = (1 : G.points K) := QuotientGroup.eq.2 (by simp)
  rw [heckeOperator_apply₂, ← Finset.add_sum_erase _ _ ((finite_near s _).mem_toFinset.2 (Satake.near_trans near near.symm)), ← finsum_mem_coe_finset]
  refine congrArg (fun S : Set _ => _ + ∑ᶠ c ∈ S, f c) (Set.ext fun y => ?_)
  rw [Finset.mem_coe, Finset.mem_erase, Set.Finite.mem_toFinset]
  refine ⟨fun ⟨n, h⟩ => ?_, fun ⟨k, e⟩ => e ▸ ⟨fun e => ne (MulAction.injective k.1 (e.trans (fix k).symm)), by have := near.smul k.1; rwa [fix] at this⟩⟩
  obtain ⟨_, _, a, b, -⟩ := exists_residues D
  obtain ⟨_ | j, -, rfl⟩ := (bijOn_chamber_panel_near b 1).surjOn h
  · simp [toward] at n
  exact ⟨⟨rationalAffineRootSL2 G D s (SL2.upper (a j)), (G.affineRootSL2_mem_iwahori_iff D s).2 (by simp)⟩, by simp [toward, Subgroup.smul_def]⟩

def cop : Module.End ℂ (Fix D π) := (√(residues D) : ℂ)⁻¹ • (.proj ((1 : G.points K) : Chamber G D) ∘ₗ hop s ∘ₗ spread D π).codRestrict (Fix D π) fun ξ k m =>
  (heckeOperator_spread_apply D π s ξ k).symm.trans (congrArg _ (QuotientGroup.eq.2 (by simpa using m)))

theorem coe_cop (ξ) : (cop D π s ξ).1 = (√(residues D) : ℂ)⁻¹ • hop s (spread D π ξ) (1 : G.points K) := rfl

theorem spread_cop (ξ) : spread D π (cop D π s ξ) = (√(residues D) : ℂ)⁻¹ • hop s (spread D π ξ) := funext <| QuotientGroup.forall_mk.2 fun g => by
  rw [spread_mk, coe_cop, map_smul, ← heckeOperator_spread_apply]; rfl

theorem inner_cop (ξ η) : ⟪ξ, cop D π s η⟫_ℂ = ⟪cop D π s ξ, η⟫_ℂ := by
  have := Satake.inner_heckeOperator_symm (s := s) (ρ := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (Change.op π)) (fun g => (π g).norm_map)
    ⟨_, spread_smul D π ξ⟩ ⟨_, spread_smul D π η⟩
  simp only [spread_mk, map_one] at this
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_cop, coe_cop, inner_smul_left, inner_smul_right]
  exact congrArg₂ _ (by simp) this

theorem inner_pos (ξ η : Fix D π) {x y : G.points K} (e : G.pos D x = G.pos D y) : ⟪ξ.1, π x η⟫_ℂ = ⟪ξ.1, π y η⟫_ℂ := by
  obtain ⟨⟨a, p, b, q, k⟩, c, r, d, s, l⟩ := And.intro (G.inCell_pos D (mem_scheme x)) (G.inCell_pos D (mem_scheme y))
  obtain ⟨a, b, p, q, rfl⟩ : ∃ a b : G.points K, a.1 ∈ G.I D ∧ b.1 ∈ G.I D ∧ x = a * y * b :=
    have p := mul_mem p (inv_mem r); have q := mul_mem (inv_mem s) q
    ⟨⟨_, G.scheme_eq_points.le p.1⟩, ⟨_, G.scheme_eq_points.le q.1⟩, p, q, Subtype.ext (by rw [e] at k; simp only [Subgroup.coe_mul]; rw [l, k]; group)⟩
  rw [← (π a).inner_map_map _ (π y η), ξ.2 a p]; simp [η.2 b q]

theorem root_residues : (√(residues D) : ℂ) ≠ 0 ∧ (residues D : ℂ) = √(residues D) ^ 2 := ⟨by simp [Nat.card_pos.ne'], mod_cast (Real.sq_sqrt (by simp)).symm⟩

def atV (v : ℂˣ) : LaurentPolynomial ℤ →+* ℂ := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) v

@[simp] theorem atV_T (v k) : atV v (.T k) = v.1 ^ k := by simp [atV]

theorem exists_hecke : ∃ Φ, IsHecke (atV (.mk0 _ (root_residues D).1)⁻¹) (cop D π) Φ ∧
    ∀ (x : G.points K) (ξ η : Fix D π), ⟪ξ, Φ (G.pos D x) η⟫_ℂ = √(residues D) ^ (G.pos D x).length * ⟪ξ.1, π x η⟫_ℂ := by
  obtain ⟨ne, sq⟩ := root_residues D
  let P (w : C.AffWeyl) (X : Module.End ℂ (Fix D π)) := ∀ (x : G.points K) (ξ η : Fix D π), G.pos D x = w → ⟪ξ, X η⟫_ℂ = √(residues D) ^ w.length * ⟪ξ.1, π x η⟫_ℂ
  have lift (w) : ∃ x : G.points K, G.pos D x = w := ⟨⟨_, G.scheme_eq_points.le (G.affLift_mem D w)⟩, G.pos_affLift D w⟩
  have one : P 1 1 := fun x ξ η e => by simp [η.2 x ((G.pos_eq_one D (mem_scheme x)).1 e)]
  have step {w s X} (p : (w • Node.aff s).Pos) (h : P w X) : P (w * s.refl) (X * (cop D π s - (√(residues D) : ℂ)⁻¹ • 1)) := fun y ξ η e => by
    obtain ⟨x, rfl⟩ := lift w
    have := Satake.heckeOperator_apply_of_const_on_panel (s := s) (f := fun c => ⟪ξ.1, spread D π η c⟫_ℂ) (g := x) (c := ⟪ξ.1, π y η⟫_ℂ) fun m k => by
      rw [spread_mk]; exact inner_pos D π ξ η ((G.pos_up D s (mem_scheme x) p k).trans e.symm)
    rw [heckeOperator_apply₂, ← inner_sum, ← heckeOperator_apply₂, heckeOperator_spread_apply, spread_mk, sq] at this
    rw [Module.End.mul_apply, h x _ _ rfl, AffWeyl.length_up p]
    simp [coe_cop, this, field]; ring
  have unique {w X Y} (p : P w X) (q : P w Y) : X = Y := LinearMap.ext fun η => ext_inner_left ℂ fun ξ => (lift w).elim fun x e => (p x ξ η e).trans (q x ξ η e).symm
  choose Φ h using AffWeyl.induction (P := fun w => ∃ X, P w X) ⟨1, one⟩ fun _ _ p ⟨_, h⟩ => ⟨_, step p h⟩
  refine ⟨Φ, ⟨fun s => LinearMap.ext fun ξ => Subtype.ext ?_, unique (h _) one, fun p => by simpa using unique (h _) (step p (h _))⟩, fun x ξ η => h _ x ξ η rfl⟩
  rw [Module.End.mul_apply, coe_cop, spread_cop, map_smul, Pi.smul_apply, Satake.heckeOperator_apply_of_const_on_panel (c := hop s (spread D π ξ) (1 : G.points K)) fun m _ => ?_]
  · simp [coe_cop]; rw [sq]; match_scalars; field
  rw [heckeOperator_apply₂, heckeOperator_apply₂]
  exact Finset.sum_congr (Finset.ext fun y => by simpa only [Set.Finite.mem_toFinset] using!
    ⟨Satake.near_trans ⟨1, m, rfl, rfl⟩, Satake.near_trans (.symm ⟨1, m, rfl, rfl⟩)⟩) fun _ _ => rfl

variable {D π} in
theorem Respects.cop {φ : G₁.points K →* G.points K} {ν} (h : Respects D₁ D φ ν) {π₁ : G₁.points K →* H₁ ≃ₗᵢ[ℂ] H₁} (T : H₁ →ₗ[ℂ] H)
    (equi : ∀ g x, T (π₁ g x) = π (φ g) (T x)) {ξ : Fix D₁ π₁} {η : Fix D π} (e : T ξ = η) (s) : T (cop D₁ π₁ s ξ) = cop D π (ν s) η := by
  obtain ⟨⟨J, _, a, b, -⟩, ε, p⟩ := And.intro (exists_residues D₁) (h.mapPanel s)
  have b' : Function.Bijective (D.res ∘ a) := congr(Function.Bijective (Ideal.Quotient.mk $(disc_span D D₁) ∘ a)).mp b
  rw [coe_cop, coe_cop, heckeOperator_eq_sum₂ s b, heckeOperator_eq_sum₂ (a := (ε * a ·)) _ ((Units.map D.res.toMonoidHom ε).mulLeft_bijective.comp b'), map_smul, map_sum, residues, disc_span D D₁]
  congr! 2 with j
  simp only [spread_mk (D := D₁), equi, e, one_mul, p, ← spread_mk D π η]
  refine congrArg _ (by simpa using (chamber_mul_panel_eq_iff_dvd (G := G) (D := D) (s := ν s) (g := 1)).2 (by cases j <;> simp [toward, SL2.mul_apply, mul_right_comm _ (a _)]))

end ArthurParameters.Ramified
