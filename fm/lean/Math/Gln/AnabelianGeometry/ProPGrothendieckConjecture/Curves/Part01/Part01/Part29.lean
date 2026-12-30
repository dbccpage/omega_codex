import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part28

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.O (eq_Z)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
def p0U (_ : p0B T v D x X A r ρ) (V : ValuationSubring T.KK) (w : ValuationSubring X.E) : Prop := IsPlaceTrivialOnConstants (Qb p) V ∧ IsPlaceTrivialOnConstants X.k w ∧ ∀ W, IsSpecialFibrePoint₂ p v W → (∀ a : A, a.1 ∈ W ↔ r a ∈ w) → PlaceLiesInResidueDisc (fx (Qb p) T.af ρ.ker) x W V
variable {V V' W W' : ValuationSubring T.KK} {w w' : ValuationSubring X.E} {O : OpenSubgroup Y.Q} {y : T.KK}
theorem p0_cl {n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (n + 1) Y.Q) {K : Subgroup Y.Q} (c : IsClosed (K : Set Y.Q)) {i q} (m : cu S i q ∈ K) (τ : ℤ_[p]) : q * S.c i (.ofAdd τ) * q⁻¹ ∈ K :=
  PadicInt.denseRange_natCast.induction_on τ (c.preimage (f := fun τ : ℤ_[p] => q * S.c i (.ofAdd τ) * q⁻¹) (by fun_prop)) fun k => by
    rw [← nsmul_one, ofAdd_nsmul, map_pow, ← conj_pow]
    exact pow_mem m k
theorem exists_act_eq_primitiveRoot_pow_smul {ζ : Qb p} (z : IsPrimitiveRoot ζ p) (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af O) {u} (i : u ∈ O) : ∃ k : ℕ, T.af u y = ζ ^ k • y := by
  obtain ⟨k, -, e⟩ := (z.map_of_injective (algebraMap _ T.KK).injective).eq_pow_of_pow_eq_one (ξ := T.af u y / y) (by rw [div_pow, ← map_pow, (tower_mem_fixedField_iff T _ _).1 m u i, div_self (pow_ne_zero _ y0)])
  exact ⟨k, by rw [Algebra.smul_def, map_pow, e, div_mul_cancel₀ _ y0]⟩
theorem p0_tr {n : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (n + 1) Y.Q} (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af O) {i q s} (o : s * q⁻¹ ∈ O) (e : T.af (cu S i q) y = y) : T.af (cu S i s) y = y := by
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  obtain ⟨k, f⟩ := exists_act_eq_primitiveRoot_pow_smul z y0 m (inv_mem o)
  rw [show cu S i s = s * q⁻¹ * cu S i q * (s * q⁻¹)⁻¹ by simp only [cu]; group, map_mul, map_mul _ (s * q⁻¹), RingAut.mul_apply, RingAut.mul_apply, f, fieldAction_smul, e, ← f, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl
include h
theorem p0_U3 {σ : RingAut T.KK} {g} (Z : eq_Z v (fx (Qb p) T.af ρ.ker) σ g) (sx : σ x = x) (P : IsSpecialFibrePoint₂ p v W) (e : ∀ a a' : A, a'.1 = σ a → (r a' ∈ w' ↔ a.1 ∈ W)) (k : ∀ a, σ a ∈ V' ↔ a ∈ V) (pl : IsPlaceTrivialOnConstants X.k w')
    (z : PlaceLiesInResidueDisc (fx (Qb p) T.af ρ.ker) x W V) : p0U h V' w' := by
  have pv : IsPlaceTrivialOnConstants (Qb p) V' := ⟨fun o => z.1.1 (top_unique fun a _ => (k a).1 (o.ge trivial)), fun b a => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ b (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    obtain ⟨c, rfl⟩ := g.surjective c
    exact Z.cst c ▸ (k _).2 (SurfaceActionLimitTower.A.place_algebraMap_mem z.1 c)⟩
  refine ⟨pv, pl, fun W' P' e' => p0_mv Z sx (tower_fixedField_top_le T _ h.xm) (fun a m => ?_) (fun a _ => k a) pv z⟩
  by_cases l : v a ≤ 1
  · exact (e' ⟨_, p0_A h h.k.ge ((Z.mem a).2 m) ((Z.abs a).trans_le l)⟩).trans (e ⟨a, p0_A h h.k.ge m l⟩ _ rfl)
  · exact iff_of_false (fun o => l (Z.abs a ▸ P'.1 _ o)) fun o => l (P.1 _ o)
theorem condition_smul_of_stabilizing (u : p0U h V w) {q} (k : ∀ a, T.af q a ∈ V' ↔ a ∈ V) : p0U h V' (ρ q • w) := by
  have m : ∀ q, ∀ a ∈ fx (Qb p) T.af ρ.ker, T.af q a ∈ fx (Qb p) T.af ρ.ker := fun q a m => (tower_mem_fixedField_iff T _ _).2 fun d o => by
    conv_rhs => rw [← (tower_mem_fixedField_iff T _ _).1 m _ (ρ.normal_ker.conj_mem' d o q)]
    simp only [← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  obtain ⟨W, P, e⟩ := p0_up h u.2.1
  exact p0_U3 h (g := .refl _) ⟨fun a => ⟨fun o => by simpa using m q⁻¹ _ o, m q a⟩, h.iso q, T.lin.1 q, fun _ => rfl⟩ ((tower_mem_fixedField_top_iff T _).1 h.xm q) P
    (fun a a' o => by rw [h.eqv q a a' o, e, ValuationSubring.smul_mem_pointwise_smul_iff]) k (place_smul_of_place u.2.1 _) (u.2.2 W P e)
theorem p0_le (o : DistinguishedElements T v ⊆ O) : fx (Qb p) T.af O ≤ fx (Qb p) T.af ρ.ker := fun a m => (tower_mem_fixedField_iff T _ _).2 fun d i => (tower_mem_fixedField_iff T _ _).1 m d (o (h.k.le i))
theorem p0_U2 (u : p0U h V w) (o : DistinguishedElements T v ⊆ O) (P' : IsSpecialFibrePoint₂ p v W') (e' : ∀ a : A, a.1 ∈ W' ↔ r a ∈ w') (z : PlaceLiesInResidueDisc (fx (Qb p) T.af O) x W' V) : ∃ d ∈ O, w' = ρ d • w := by
  obtain ⟨W, P, e⟩ := p0_up h u.2.1
  have z' := specializes_mono_field (p0_le h o) (u.2.2 W P e)
  obtain ⟨d, m, k⟩ := exists_conj_valuationSubring_of_eq_on_fixedField T O W W' fun a m => ⟨place_lies_in_unique_disc h.vc (h.oy O o).1 P P' z' z a m, place_lies_in_unique_disc h.vc (h.oy O o).1 P' P z z' a m⟩
  refine ⟨d, m, ValuationSubring.ext _ _ ((MulAction.surjective (ρ d)).forall.2 (h.rs.forall.2 fun a => ?_))⟩
  rw [ValuationSubring.smul_mem_pointwise_smul_iff, ← h.eqv d a ⟨_, h.act d _ a.2⟩ rfl, ← e, ← e', k]
variable (ds : OrdinaryDiscs)
include ds
theorem p0_U1 (pl : IsPlaceTrivialOnConstants (Qb p) V) : ∃ w, p0U h V w := by
  have ex := fun U : {U : OpenSubgroup Y.Q // DistinguishedElements T v ⊆ U} => (ds p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx U (h.oy U U.2).1).1 V pl
  obtain ⟨W, P, z⟩ := ex ⟨⊤, Set.subset_univ _⟩
  have : Nonempty {U : OpenSubgroup Y.Q // DistinguishedElements T v ⊆ U} := ⟨⟨⊤, Set.subset_univ _⟩⟩
  let K (U : {U : OpenSubgroup Y.Q // DistinguishedElements T v ⊆ U}) := {q | PlaceLiesInResidueDisc (fx (Qb p) T.af U.1) x (W.comap (T.af q).toRingHom) V}
  have le : ∀ {U U' : OpenSubgroup Y.Q}, U ≤ U' → fx (Qb p) T.af U' ≤ fx (Qb p) T.af U := fun l a m => (tower_mem_fixedField_iff T _ _).2 fun d i => (tower_mem_fixedField_iff T _ _).1 m d (l i)
  have c : ∀ U, IsClosed (K U) := fun U => isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q n => Filter.mem_of_superset ((U.1.isOpen.preimage (continuous_const_mul q⁻¹)).mem_nhds (by simp))
    fun q' m k => n (p0_cg v (tower_fixedField_top_le T _ h.xm) (fun a i => by
      change T.af q a ∈ W ↔ T.af q' a ∈ W
      conv_lhs => rw [← (tower_mem_fixedField_iff T _ _).1 i _ m, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]) k))
  obtain ⟨q, k⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K (fun U U' => ⟨⟨U ⊓ U', fun d i => ⟨U.2 i, U'.2 i⟩⟩, fun q => specializes_mono_field (le inf_le_left), fun q => specializes_mono_field (le inf_le_right)⟩)
    (fun U => by
      obtain ⟨W', P', z'⟩ := ex U
      have z'' := specializes_mono_field (le le_top) z'
      obtain ⟨d, -, k⟩ := exists_conj_valuationSubring_of_eq_on_fixedField T ⊤ W' W fun a m => ⟨place_lies_in_unique_disc h.vc (p0_top h).1 P' P z'' z a m, place_lies_in_unique_disc h.vc (p0_top h).1 P P' z z'' a m⟩
      exact ⟨d, p0_cg v (tower_fixedField_top_le T _ h.xm) (fun a _ => k a) z'⟩) (fun U => (c U).isCompact) c
  have P' : IsSpecialFibrePoint₂ p v (W.comap (T.af q).toRingHom) := (eq_Z.symm (L := ⊤) (g := .refl _) ⟨fun _ => .rfl, h.iso q, T.lin.1 q, fun _ => rfl⟩).pt (fun a => by simp) P
  obtain ⟨w, a, e⟩ := p0_dn h P'
  refine ⟨w, p0_U3 h (σ := 1) (g := .refl _) ⟨fun _ => .rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ rfl P' (fun a a' o => by rw [← e, o]; rfl) (fun _ => .rfl) a ⟨pl, fun a ⟨y, m, e, b, i, j, l⟩ => ?_⟩⟩
  exact (Set.mem_iInter.1 k ⟨p0S T b ⊓ p0S T (a * b), fun d o => ⟨(tower_mem_fixedField_iff T _ _).1 i.1 d (h.k.ge o), (tower_mem_fixedField_iff T _ _).1 l.1 d (h.k.ge o)⟩⟩).2 a
    ⟨y, m, e, b, ⟨(tower_mem_fixedField_iff T _ _).2 fun d o => o.1, i.2⟩, j, (tower_mem_fixedField_iff T _ _).2 fun d o => o.2, l.2⟩
theorem derivative_along_parameter_mem {s : X.E} (u : X.IsParameterAtPlace w s) : X.d s ≠ 0 ∧ ∀ b ∈ w, X.d b / X.d s ∈ w := by
  obtain ⟨s, s1, rfl⟩ := p0_K h ⊤ u.2.1
  obtain ⟨W, P, e⟩ := p0_up h u.1
  have k : ∀ O : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ O → v (D s) = 1 ∧ ∀ a ∈ ModelLocalRing (fx (Qb p) T.af O) x W, D a / D s ∈ W := fun O o => by
    have gd := (h.oy O o).1
    have u0 := (uniformizer_and_residue_ne_zero h P e o (tower_fixedField_top_le T _ s1) u).1
    obtain ⟨B, t, φ, c, u', ft, b, -⟩ := (ds p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx O gd).2 W P
    have vs := (exists_pow_mul_mem_of_gauss_norm h.na (fun a i j => (gd.2.2 W P a i j).imp fun b l => ⟨c.ge l.1, l.2⟩) t u'.1 φ ft fun a => (b a).2.1).1
    have vd : ∀ s, IsParameterAt (fx (Qb p) T.af O) W s → v (D s) = 1 := fun s u => by
      have := residueNotPthPower_of_isParameterAt P u' vs u
      rw [(s0_der h.na h.vc gd.1 s u.1 this.2.1).1 this, h.dx, map_one]
    have f : ∀ a ∈ ModelLocalRing (fx (Qb p) T.af O) x W, ∃ b ∈ W, b * D t = D a := fun a n => let ⟨a', i, _⟩ := (b ⟨a, c.ge n⟩).2.2.2; ⟨a', (a1_lr P (c.le a'.2)).2, i⟩
    have := a1_par P gd h.dx u0 u' (fun o => by simp [o] at vs) (vd _ u') f
    refine ⟨vd _ u0, fun a m => ?_⟩
    obtain ⟨b, i, j⟩ := f a m
    rw [← j, mul_div_assoc, ← inv_div]
    exact mul_mem i ((W.valuation_le_one_iff _).1 (by rw [map_inv₀, this, inv_one]))
  have n : r ⟨_, derivation_mem_subring h s⟩ ≠ 0 := fun o => ((h.ker _).1 o).ne (k ⊤ (Set.subset_univ _)).1
  rw [h.der s ⟨_, derivation_mem_subring h s⟩ rfl]
  refine ⟨n, h.rs.forall.2 fun a m => ?_⟩
  have o : DistinguishedElements T v ⊆ p0S T a.1 := ((h.mem a).1 a.2).2
  obtain ⟨b, i, j⟩ := (h.oy (p0S T a) o).1.2.2 W P a ((tower_mem_fixedField_iff T _ _).2 fun d o => o) ((e a).2 m)
  let b' : A := ⟨b, p0_A h (O := (p0S T a.1).toSubgroup) o (a0_L i) (P.1 _ (a0_W P i))⟩
  obtain ⟨c, c1, c2⟩ := p0_div h ⟨_, derivation_mem_subring h b'⟩ n
  rw [(p0_eq h (b := b')).2 j, h.der b' ⟨_, derivation_mem_subring h b'⟩ rfl, ← c2, ← e, c1]
  exact (k _ o).2 b i
end ProPGrothendieck.CurveTowers.A.P
