import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Spectrum
import Gln.GaussianModel.ArthurParameters.Ramified.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified.Tempered
open Change NumberField Matrix Filter Topology Cartan IsDedekindDomain.HeightOneSpectrum
open Chevalley (char Disc InCell)
open KatoIdentity (root value)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace ComplexConjugate Pointwise MatrixGroups
variable {ι n E H H' : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [Field E] [NumberField E] {v : Place E}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "K" => adicCompletion E v
local notation "O" => adicCompletionIntegers E v
variable {π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H} {x y g k u : G.points (v.adicCompletion E)} {s : C.Node} {a : C.AffRoot} {w : C.AffWeyl} {f ω : H}

theorem iwahoriSubgroup_eq_iwahori : IwahoriSubgroup₂ G v = iwahori G (KatoIdentity.full v) := Subgroup.ext fun _ => (KatoIdentity.mem_iwahori G (KatoIdentity.full v) fun _ => id).symm

theorem isOpen_iwahoriSubgroup : IsOpen (IwahoriSubgroup₂ G v : Set (G.points K)) := iwahoriSubgroup_eq_iwahori (G := G) (v := v) ▸ KatoIdentity.isOpen_iwahori ..

theorem iwahori_le_integral₂ : IwahoriSubgroup₂ G v ≤ G.integral v := iwahoriSubgroup_eq_iwahori.trans_le (KatoIdentity.iwahori_le_integral G _)

theorem isCompact_iwahoriSubgroup : IsCompact (IwahoriSubgroup₂ G v : Set (G.points K)) := (G.isCompact_integral v).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_iwahoriSubgroup) iwahori_le_integral₂

def loc (x : G.points K) : C.AffWeyl := G.pos (disc v) x

theorem mem_scheme (x : G.points K) : x.1 ∈ G.scheme K := G.points_le_scheme x.2

theorem loc_mul (m : k ∈ IwahoriSubgroup₂ G v) : loc (x * k) = loc x := G.pos_mul_I _ (mem_scheme x) m

theorem mul_loc (m : k ∈ IwahoriSubgroup₂ G v) : loc (k * x) = loc x := G.pos_I_mul _ (mem_scheme x) m

theorem loc_eq_one : loc x = 1 ↔ x ∈ IwahoriSubgroup₂ G v := G.pos_eq_one _ (mem_scheme x)

@[simp] theorem loc_one : loc (1 : G.points K) = 1 := loc_eq_one.2 (one_mem _)

variable (G v)

def affineWeylLift (w : C.AffWeyl) : G.points K := ⟨_, G.scheme_eq_points.le (G.affLift_mem (disc v) w)⟩

def wall (a : C.AffRoot) : Set (G.points K) := root G a.root '' (disc v).pow a.level

def localAffineRootSL2 (s : C.Node) : SL(2, O) →* G.points K := (G.affineRootSL2 (disc v) s.aff).codRestrict _ fun _ => G.sl_mem_points _ _

def units (z : ι → Oˣ) : G.points K := toral G fun i => Units.map (algebraMap O K) (z i)

abbrev Res := O ⧸ Ideal.span {(disc v).t}

instance : Fintype (Res v) := have : Finite (Res v) := Nat.finite_of_card_ne_zero ((Spectrum.Induce.card_residues v).trans_ne (Spectrum.absNorm_ne_zero v)); .ofFinite _

def line (o : Option (Res v)) : SL(2, O) := o.elim 1 fun c => SL2.upper c.out * SL2.weyl

theorem line_apply (o) : line v o 0 0 = o.elim 1 (-·.out) ∧ line v o 1 0 = o.elim 0 fun _ => -1 := by
  have {R : Type} [CommRing R] (c : R) : (SL2.upper c * SL2.weyl : SL(2, R)) 0 0 = -c ∧ (SL2.upper c * SL2.weyl : SL(2, R)) 1 0 = -1 := by simp
  cases o; exacts [⟨rfl, rfl⟩, this _]

def side (s : C.Node) (o : Option (Res v)) : G.points K := localAffineRootSL2 G v s (line v o)

variable {G v}

@[simp] theorem side_none : side G v s none = 1 := map_one _

@[simp] theorem loc_affineWeylLift : loc (affineWeylLift G v w) = w := G.pos_affLift ..

theorem exists_mem_iwahoriSubgroup_coe_eq {g} (m : g ∈ G.I (disc v)) : ∃ k ∈ IwahoriSubgroup₂ G v, k.1 = g := ⟨⟨g, G.scheme_eq_points.le m.1⟩, m, rfl⟩

theorem loc_eq_loc : loc x = loc y ↔ ∃ i ∈ IwahoriSubgroup₂ G v, ∃ j ∈ IwahoriSubgroup₂ G v, x = i * y * j := by
  refine ⟨fun e => ?_, by rintro ⟨i, p, j, q, rfl⟩; rw [loc_mul q, mul_loc p]⟩
  have ex (x : G.points K) : ∃ i ∈ IwahoriSubgroup₂ G v, ∃ j ∈ IwahoriSubgroup₂ G v, x = i * affineWeylLift G v (loc x) * j := by
    obtain ⟨_, p, _, q, e⟩ := G.inCell_pos (disc v) (mem_scheme x)
    obtain ⟨⟨i, a, rfl⟩, j, b, rfl⟩ := And.intro (exists_mem_iwahoriSubgroup_coe_eq p) (exists_mem_iwahoriSubgroup_coe_eq q)
    exact ⟨i, a, j, b, Subtype.ext e⟩
  obtain ⟨⟨i, a, j, b, p⟩, k, c, l, d, q⟩ := And.intro (ex x) (ex y)
  exact ⟨i * k⁻¹, mul_mem a (inv_mem c), l⁻¹ * j, mul_mem (inv_mem d) b, p.trans (by rw [q, e]; group)⟩

theorem mem_orbit : (x : _ ⧸ IwahoriSubgroup₂ G v) ∈ MulAction.orbit (IwahoriSubgroup₂ G v) (y : _ ⧸ IwahoriSubgroup₂ G v) ↔ loc x = loc y := Iff.trans (h₂ := loc_eq_loc.symm)
  ⟨fun ⟨i, e⟩ => ⟨i, i.2, _, QuotientGroup.eq.1 e, (mul_inv_cancel_left ..).symm⟩, fun ⟨i, p, _, q, e⟩ => ⟨⟨i, p⟩, e ▸ (QuotientGroup.mk_mul_of_mem _ q).symm⟩⟩

theorem mem_wall : u ∈ wall G v a ↔ ∃ c, G.affineRootSL2 (disc v) a (SL2.upper c) = u := by
  simp only [wall, Set.mem_image, SetLike.mem_coe, Disc.mem_pow, exists_exists_eq_and, G.affineRootSL2_upper, Subtype.ext_iff, root]

theorem wall_le (p : a.Pos) (m : u ∈ wall G v a) : u ∈ IwahoriSubgroup₂ G v :=
  let ⟨c, e⟩ := mem_wall.1 m; Subgroup.mem_subgroupOf.2 (e ▸ G.proUnipotentIwahori_le _ (G.upper_mem_proUnipotentIwahori _ p c))

theorem units_mem (z) : units G v z ∈ IwahoriSubgroup₂ G v := Subgroup.mem_subgroupOf.2 (G.affTorus_eq (disc v) z ▸ G.affTorus_mem (disc v) z :)

theorem iwahoriSubgroup_le {S : Subgroup (G.points K)} (t : ∀ z, units G v z ∈ S) (r : ∀ a : C.AffRoot, a.Pos → ∀ u ∈ wall G v a, u ∈ S) : IwahoriSubgroup₂ G v ≤ S := fun x m => by
  obtain ⟨u, p, z, u', q, rfl⟩ := KatoIdentity.factor_points G (disc v) C.isRegular_reg m
  have le (ν) : KatoIdentity.unip G v ν ≤ S := KatoIdentity.unip_le G fun α _ c m => r ⟨α, if α.Pos then 0 else 1⟩ (by by_cases h : α.Pos <;> simp [AffRoot.Pos, h]) _ ⟨c, m, rfl⟩
  exact mul_mem (mul_mem (le _ p) (t z)) (le _ q)

theorem conj_mem_wall : affineWeylLift G v w * u * (affineWeylLift G v w)⁻¹ ∈ wall G v (w • a) ↔ u ∈ wall G v a := by
  obtain ⟨ε, e⟩ := G.affLift_mul_upper (disc v) a w
  rw [mem_wall, mem_wall, ε.mulLeft.surjective.exists]
  simp only [Units.mulLeft_apply, Subgroup.coe_mul, Subgroup.coe_inv, eq_mul_inv_iff_mul_eq, affineWeylLift, ← e, mul_right_inj]

theorem conj_units (z) : ∃ z', affineWeylLift G v w * units G v z * (affineWeylLift G v w)⁻¹ = units G v z' := by
  refine ⟨Chevalley.weylAct z w.lin, mul_inv_eq_of_eq_mul (Subtype.ext ?_)⟩
  have := G.affTorus_mul_affLift (disc v) w (Chevalley.weylAct z w.lin)
  rw [show Chevalley.weylAct _ w.lin⁻¹ = z from funext fun i => by rw [Chevalley.weylAct]; simp, G.affTorus_eq, G.affTorus_eq] at this
  exact this.symm

theorem localAffineRootSL2_mem_iwahoriSubgroup_iff {m} : localAffineRootSL2 G v s m ∈ IwahoriSubgroup₂ G v ↔ (disc v).t ∣ m 1 0 := G.affineRootSL2_mem_iwahori_iff ..

theorem upper_mem (c) : localAffineRootSL2 G v s (SL2.upper c) ∈ wall G v s.aff := mem_wall.2 ⟨c, rfl⟩

theorem weyl_notMem : localAffineRootSL2 G v s SL2.weyl ∉ IwahoriSubgroup₂ G v := by simpa [localAffineRootSL2_mem_iwahoriSubgroup_iff] using mt isUnit_of_dvd_one (Disc.IsField.not_isUnit (D := disc v))

theorem loc_up (p : (loc x • s.aff).Pos) {m} (h : localAffineRootSL2 G v s m ∉ IwahoriSubgroup₂ G v) : loc (x * localAffineRootSL2 G v s m) = loc x * s.refl := G.pos_up _ s (mem_scheme x) p (mt localAffineRootSL2_mem_iwahoriSubgroup_iff.2 h)

theorem loc_panel_eq_refl_of_notMem_iwahori {m} (h : localAffineRootSL2 G v s m ∉ IwahoriSubgroup₂ G v) : loc (localAffineRootSL2 G v s m) = s.refl := by simpa using loc_up (x := 1) (by simp) h

theorem mk_panel_eq_iff_res_eq {m m'} : (localAffineRootSL2 G v s m : _ ⧸ IwahoriSubgroup₂ G v) = localAffineRootSL2 G v s m' ↔ (disc v).res (m 0 0 * m' 1 0) = (disc v).res (m 1 0 * m' 0 0) := by
  rw [QuotientGroup.eq, ← map_inv, ← map_mul, localAffineRootSL2_mem_iwahoriSubgroup_iff, ← sub_eq_zero, ← map_sub, Disc.res_eq_zero, SL2.mul_apply]
  simp [adjugate_fin_two, neg_add_eq_sub]

theorem side_injective : Function.Injective fun o => (side G v s o : _ ⧸ IwahoriSubgroup₂ G v) := by
  have : Nontrivial (Res v) := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top Disc.IsField.not_isUnit)
  rintro (_ | a) (_ | b) e <;> simpa [line_apply, eq_comm] using mk_panel_eq_iff_res_eq.1 e

theorem side_notMem (c) : side G v s (some c) ∉ IwahoriSubgroup₂ G v := fun m => by
  simpa using side_injective (G := G) (s := s) (a₁ := none) (a₂ := some c) (QuotientGroup.eq.2 (by simpa))

theorem exists_side (p : k ∈ IwahoriSubgroup₂ G v) (m) : ∃ o, ∃ j ∈ IwahoriSubgroup₂ G v, k * localAffineRootSL2 G v s m = side G v s o * j := by
  obtain ⟨m', _, q, e⟩ := G.exists_affineRootSL2_mul_iwahori (disc v) s p m
  obtain ⟨j, mem, rfl⟩ := exists_mem_iwahoriSubgroup_coe_eq q
  obtain ⟨o, h⟩ : ∃ o, (side G v s o : _ ⧸ IwahoriSubgroup₂ G v) = localAffineRootSL2 G v s m' := by
    by_cases h : (disc v).t ∣ m' 1 0
    · exact ⟨none, mk_panel_eq_iff_res_eq.2 (by simpa [line_apply] using (disc v).res_eq_zero.2 h)⟩
    obtain ⟨z, e⟩ := (disc v).isUnit_iff.2 h
    exact ⟨some ((disc v).res (m' 0 0 * z⁻¹)), mk_panel_eq_iff_res_eq.2 (by simp [line_apply, ← e, mul_assoc, mul_comm ((disc v).res z)]; rw [← map_mul (disc v).res _ z.1]; simp)⟩
  exact ⟨o, _, mul_mem (QuotientGroup.eq.1 h) mem, (show _ = localAffineRootSL2 G v s m' * j from Subtype.ext e).trans (by group)⟩

variable (G v) in
def parahoric (s : C.Node) : Subgroup (G.points K) := IwahoriSubgroup₂ G v ⊔ (localAffineRootSL2 G v s).range

theorem panel_element_mem_parahoric (m) : localAffineRootSL2 G v s m ∈ parahoric G v s := Subgroup.mem_sup_right ⟨m, rfl⟩

theorem sum_side {V : Type} [AddCommMonoid V] {F : G.points K → V} (h : ∀ x, ∀ k ∈ IwahoriSubgroup₂ G v, F (x * k) = F x) (m : g ∈ parahoric G v s) :
    ∑ o, F (g * side G v s o) = ∑ o, F (side G v s o) := by
  have : ∀ o, ∃ o', ∃ j ∈ IwahoriSubgroup₂ G v, g * side G v s o = side G v s o' * j := by
    have gen (g) (m : g ∈ IwahoriSubgroup₂ G v ∨ g ∈ (localAffineRootSL2 G v s).range) (o) : ∃ o', ∃ j ∈ IwahoriSubgroup₂ G v, g * side G v s o = side G v s o' * j := by
      obtain m | ⟨m, rfl⟩ := m
      exacts [exists_side m _, by simpa only [one_mul, map_mul, side] using exists_side (G := G) (s := s) (one_mem _) (m * line v o)]
    rw [parahoric, Subgroup.sup_eq_closure] at m
    induction m using Subgroup.closure_induction'' with
    | mem _ m => exact gen _ m
    | inv_mem _ m => exact gen _ (m.imp inv_mem inv_mem)
    | one => exact gen _ (.inl (one_mem _))
    | mul x y _ _ p q =>
      intro o; obtain ⟨o, j, a, q⟩ := q o; obtain ⟨o, i, b, p⟩ := p o
      exact ⟨o, _, mul_mem b a, by rw [mul_assoc, q, ← mul_assoc, p, mul_assoc]⟩
  choose σ j m e using this
  refine Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 fun a b k => side_injective (G := G) (s := s) (MulAction.injective g ?_)) _ _ fun o => by rw [e, h _ _ (m o)]
  simp only [MulAction.Quotient.smul_coe, smul_eq_mul, e, k, QuotientGroup.mk_mul_of_mem _ (m _)]

variable (π) in
def around (s : C.Node) : H →ₗ[ℂ] H := ∑ o, (π (side G v s o)).toLinearEquiv.toLinearMap

theorem around_apply : around π s f = ∑ o, π (side G v s o) f := LinearMap.sum_apply ..

theorem around_mem (h : f ∈ fixed π (IwahoriSubgroup₂ G v)) : around π s f ∈ fixed π (parahoric G v s) := fun g m => by
  simpa [around_apply, -Fintype.sum_option] using sum_side (F := (π · f)) (fun x k m => by simp [h k m]) m

theorem isSteinberg_iff : IsSteinberg π f ↔ f ∈ fixed π (IwahoriSubgroup₂ G v) ∧ ∀ i, around π (.inl i) f = 0 := by
  suffices f ∈ fixed π (IwahoriSubgroup₂ G v) → ∀ i, ∑ᶠ c ∈ MulAction.orbit (IwahoriSubgroup₂ G v) (QuotientGroup.mk ⟨G.N i, G.N_mem i⟩ : _ ⧸ IwahoriSubgroup₂ G v), π c.out f = around π (.inl i) f - f from
    ⟨fun ⟨p, q⟩ => ⟨p, by simpa [this p] using q⟩, fun ⟨p, q⟩ => ⟨p, by simp [this p, q]⟩⟩
  intro h i
  rw [show (⟨G.N i, _⟩ : G.points K) = localAffineRootSL2 G v (.inl i) SL2.weyl from Subtype.ext (by simp [localAffineRootSL2, Chevalley.affineRootSL2, Node.aff, G.sl_weyl])]
  generalize (.inl i : C.Node) = s
  rw [show MulAction.orbit (IwahoriSubgroup₂ G v) (localAffineRootSL2 G v s SL2.weyl : _ ⧸ IwahoriSubgroup₂ G v) = .range fun c => ↑(side G v s (some c)) from ?_,
    finsum_mem_range (g := fun c => (side G v s (some c) : _ ⧸ IwahoriSubgroup₂ G v)) (side_injective.comp (Option.some_injective _))]
  · simp [finsum_eq_sum_of_fintype, KatoIdentity.rep_out h, around_apply]
  refine subset_antisymm (Set.range_subset_iff.2 fun k => ?_) (Set.range_subset_iff.2 fun c => mem_orbit.2 ((loc_panel_eq_refl_of_notMem_iwahori (side_notMem c)).trans (loc_panel_eq_refl_of_notMem_iwahori weyl_notMem).symm))
  obtain ⟨_ | c, j, m, e⟩ := exists_side (s := s) k.2 SL2.weyl
  · exact (weyl_notMem (s := s) ((mul_mem_cancel_left k.2).1 (by rwa [e, side_none, one_mul]))).elim
  · exact ⟨c, (QuotientGroup.mk_mul_of_mem _ m).symm.trans (congrArg _ e.symm)⟩

theorem exists_reps (w : C.AffWeyl) : ∃ R : Finset (G.points K), R.card ≤ v.asIdeal.absNorm ^ w.length ∧ ∀ x, loc x = w → ∃ r ∈ R, ∃ j ∈ IwahoriSubgroup₂ G v, x = r * j := by
  classical
  induction w using AffWeyl.induction with
  | one => exact ⟨{1}, by simp, fun x e => ⟨1, by simp, x, loc_eq_one.1 e, by simp⟩⟩
  | step w s p ih =>
    obtain ⟨R, le, ih⟩ := ih
    refine ⟨R * .image (fun c => side G v s (some c)) .univ, ?_, fun x e => ?_⟩
    · grw [Finset.card_mul_le, le, Finset.card_image_le, AffWeyl.length_up p, Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact (congrArg _ (Spectrum.Induce.card_residues v)).le
    obtain ⟨m, h⟩ : ∃ m, loc (x * localAffineRootSL2 G v s m) = loc x * s.refl := G.exists_pos_mul (disc v) s (mem_scheme x)
    rw [e, mul_assoc, AffRoot.refl_mul_self, mul_one] at h
    obtain ⟨r, a, i, b, k⟩ := ih _ h
    obtain ⟨o, j, c, l⟩ := exists_side (s := s) b m⁻¹
    have : x = r * side G v s o * j := by rw [mul_assoc, ← l, ← mul_assoc, ← k]; simp
    obtain _ | o := o
    · rw [k, loc_mul b] at h; rw [this, loc_mul c, side_none, mul_one, h] at e
      simpa [← e] using AffWeyl.length_up p
    · exact ⟨_, Finset.mul_mem_mul a (Finset.mem_image_of_mem _ (Finset.mem_univ o)), j, c, this⟩

variable (π) in
def BlindOrthogonalToIwahoriFixedTranslate (ω : H) (g : G.points K) : Prop := ∀ f ∈ fixed π (IwahoriSubgroup₂ G v), ⟪ω, π g f⟫_ℂ = 0

theorem BlindOrthogonalToIwahoriFixedTranslate.mul (h : BlindOrthogonalToIwahoriFixedTranslate π ω g) (m : k ∈ IwahoriSubgroup₂ G v) : BlindOrthogonalToIwahoriFixedTranslate π ω (g * k) := fun f p => by simpa [p k m] using h f p

theorem blind_mul_iff_blind_inv_apply : BlindOrthogonalToIwahoriFixedTranslate π ω (x * g) ↔ BlindOrthogonalToIwahoriFixedTranslate π (π x⁻¹ ω) g := by simp only [BlindOrthogonalToIwahoriFixedTranslate, inner_rep, inv_inv, map_mul]; rfl

theorem BlindOrthogonalToIwahoriFixedTranslate.step (h : BlindOrthogonalToIwahoriFixedTranslate π ω (affineWeylLift G v w)) (p : (w • s.aff).Pos) (fix : ∀ u ∈ wall G v (w • s.aff), π u ω = ω) : BlindOrthogonalToIwahoriFixedTranslate π ω (affineWeylLift G v (w * s.refl)) := by
  suffices BlindOrthogonalToIwahoriFixedTranslate π ω (affineWeylLift G v w * localAffineRootSL2 G v s SL2.weyl) by
    obtain ⟨z, e⟩ := G.affLift_mul_weyl (disc v) s.aff w
    rw [G.affTorus_eq] at e
    simpa [show affineWeylLift G v w * localAffineRootSL2 G v s SL2.weyl = affineWeylLift G v (w * s.refl) * units G v z from Subtype.ext e] using this.mul (inv_mem (units_mem z))
  intro f m
  have e (c) : ⟪ω, π (affineWeylLift G v w) (π (side G v s (some c)) f)⟫_ℂ = ⟪ω, π (affineWeylLift G v w * localAffineRootSL2 G v s SL2.weyl) f⟫_ℂ := by
    conv_lhs => rw [← fix _ (conj_mem_wall.2 (upper_mem c.out)), inner_rep]
    simp [side, line]
  have := h _ fun k p => around_mem (s := s) m k (Subgroup.mem_sup_left p)
  simpa [around_apply, inner_add_right, inner_sum, e, h f m] using this

theorem finite_near (M : ℤ) : {w : C.AffWeyl | ∀ s : C.Node, -M ≤ (w • s.aff).level}.Finite := by
  choose θ t m using fun i => (C.simple i).exists_highest
  choose c p e using m
  refine (((Set.finite_Icc (fun _ => -M) fun i => 1 + M + c i ⬝ᵥ fun _ => M).preimage (KatoIdentity.mulVec_injective C).injOn).prod (Set.finite_univ (α := C.Weyl))).image
    (fun x => (⟨x.2.co x.1, x.2⟩ : C.AffWeyl)) |>.subset fun w h => ⟨(w.lin⁻¹.co w.shift, w.lin), ⟨?_, trivial⟩, by simp⟩
  simp only [Set.mem_ofPred_eq, AffRoot.smul_level, Weyl.wt_dot] at h
  generalize w.lin⁻¹.co w.shift = μ at h
  have low : (fun _ => -M) ≤ C.A *ᵥ μ := fun i => by simpa [Node.aff, mulVec] using h (.inl i)
  refine ⟨low, fun i => ?_⟩
  have a := h (.inr ⟨_, t i⟩); have b := congr($(e i) ⬝ᵥ μ); have d := dotProduct_le_dotProduct_of_nonneg_left low (p i)
  rw [dotProduct_mulVec, ← Pi.neg_def, dotProduct_neg] at d
  simp [Node.aff] at a b; change C.A i ⬝ᵥ μ ≤ 1 + M + _; omega

theorem norm_τ : ‖(disc v).τ.1‖ < 1 := Valued.toNormedField.norm_lt_one_iff.2 (by rw [disc_τ v]; decide)

theorem exists_level {N : Set (G.points K)} (o : N ∈ 𝓝 1) : ∃ M > 0, ∀ c ∈ (disc v).pow M, ∀ α, ∀ i ∈ IwahoriSubgroup₂ G v, i * root G α c * i⁻¹ ∈ N := by
  have : ∀ᶠ c in 𝓝 (0 : K), ∀ α, ∀ i ∈ IwahoriSubgroup₂ G v, i * root G α c * i⁻¹ ∈ N := eventually_all.2 fun α => isCompact_iwahoriSubgroup.eventually_forall_of_forall_eventually fun i _ => by
    have : Continuous (root (R := K) G α) := ((G.continuous_sl α).comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _
    exact Continuous.tendsto' (f := fun p : K × G.points K => p.2 * root G α p.1 * p.2⁻¹) (by fun_prop) _ _ (Subtype.ext (by simp [root])) o
  obtain ⟨ε, pos, h⟩ := Metric.eventually_nhds_iff.1 this
  obtain ⟨M, lt⟩ := exists_pow_lt_of_lt_one pos (norm_τ (v := v))
  refine ⟨M + 1, by omega, fun c m => h (lt_of_le_of_lt ?_ lt)⟩
  obtain ⟨d, rfl⟩ := (disc v).mem_pow.1 ((disc v).pow_anti (j := M) (by omega) m)
  simpa using mul_le_of_le_one_right (by positivity : 0 ≤ ‖(disc v).τ.1‖ ^ M) (Valued.toNormedField.norm_le_one_iff.2 d.2 : ‖d.1‖ ≤ 1)

theorem exists_finite_blindOrthogonalToIwahoriFixedTranslate {N : Set (G.points K)} (o : N ∈ 𝓝 1) : ∃ S : Set C.AffWeyl, S.Finite ∧
    ∀ ω, (∀ k ∈ N, π k ω = ω) → (∀ g, loc g ∈ S → BlindOrthogonalToIwahoriFixedTranslate π ω g) → ∀ g, BlindOrthogonalToIwahoriFixedTranslate π ω g := by
  obtain ⟨M, pos, le⟩ := exists_level o
  refine ⟨_, finite_near M, fun ω fix h g => ?_⟩
  induction e : (loc g).length using Nat.strong_induction_on generalizing g with | _ _ ih
  by_cases! far : ∀ s : C.Node, -M ≤ (loc g • s.aff).level
  · exact h g far
  obtain ⟨s, far⟩ := far
  obtain ⟨w, k⟩ : ∃ w, loc g = w * s.refl := ⟨_, (inv_mul_cancel_right ..).symm⟩
  rw [k, mul_smul, AffRoot.refl_self, AffRoot.smul_neg, AffRoot.neg_level] at far
  have p : (w • s.aff).Pos := .inl (by omega)
  obtain ⟨i, a, j, b, rfl⟩ := loc_eq_loc.1 (k.trans (loc_affineWeylLift (G := G) (v := v)).symm)
  refine (blind_mul_iff_blind_inv_apply.2 ((blind_mul_iff_blind_inv_apply.1 (ih _ ?_ _ rfl)).step p ?_)).mul b
  · simp [← e, k, mul_loc a, AffWeyl.length_up p]
  rintro _ ⟨c, m, rfl⟩
  simpa using congr(π i⁻¹ $(fix _ (le c ((disc v).pow_anti (by omega) m) (w • s.aff).root i a)))

end ArthurParameters.Ramified.Tempered
