import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.StableSubspace.CharacterTwist

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter Topology Subgroup Module
section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] {T : End K V} {a : K}
def subSmulSurjOn (T : End K V) (a : K) (B : Submodule K V) : Prop := ∀ b ∈ B, ∃ c ∈ B, T c - a • c = b
theorem subSmulSurjOn_iff_no_eigenvector {B : Submodule K V} (st : ∀ v ∈ B, T v ∈ B) : subSmulSurjOn T a B ↔ ∀ v ∈ B, T v = a • v → v = 0 := by
  have := LinearMap.injective_iff_surjective (f := (T - a • 1).restrict (p := B) fun v u => sub_mem (st v u) (B.smul_mem a u))
  rw [injective_iff_map_eq_zero] at this
  exact ⟨fun h v u e => congrArg Subtype.val (this.2 (fun b => (h b b.2).elim fun c d => ⟨⟨c, d.1⟩, Subtype.ext d.2⟩) ⟨v, u⟩ (Subtype.ext (sub_eq_zero.2 e))),
    fun h b u => (this.1 (fun v e => Subtype.ext (h v v.2 (sub_eq_zero.1 (congrArg Subtype.val e)))) ⟨b, u⟩).elim fun c d => ⟨c, c.2, congrArg Subtype.val d⟩⟩
theorem exists_eigenvector_mod_of_not_le [IsAlgClosed K] {I J : Submodule K V} (sI : ∀ v ∈ I, T v ∈ I) (sJ : ∀ v ∈ J, T v ∈ J) (n : ¬ I ≤ J) : ∃ v ∈ I, v ∉ J ∧ ∃ a, T v - a • v ∈ J ∧ ¬ subSmulSurjOn T a ⊤ := by
  have : Nontrivial (I.map J.mkQ) := Submodule.nontrivial_iff_ne_bot.2 fun h => n (by simpa using Submodule.map_le_iff_le_comap.1 h.le)
  obtain ⟨a, u⟩ := End.exists_eigenvalue ((J.mapQ J T sJ).restrict (p := I.map J.mkQ) (by rintro _ ⟨v, h, rfl⟩; exact ⟨T v, sI v h, rfl⟩))
  obtain ⟨⟨_, v, h, rfl⟩, u⟩ := u.exists_hasEigenvector
  have e : T v - a • v ∈ J := (Submodule.Quotient.eq J).1 (congrArg Subtype.val u.apply_eq_smul)
  have z : v ∉ J := fun c => u.2 (Subtype.ext ((Submodule.Quotient.mk_eq_zero J).2 c))
  refine ⟨v, h, z, a, e, fun s => z ?_⟩
  have i := (subSmulSurjOn_iff_no_eigenvector (B := ⊤) fun _ _ => trivial).1 s
  obtain ⟨c, b, d⟩ := (subSmulSurjOn_iff_no_eigenvector sJ).2 (fun v _ => i v trivial) _ e
  rwa [← sub_eq_zero.1 (i (c - v) trivial (by rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, d]))]
omit [Module.Finite K V] in
theorem mem_of_stable_of_span_range_eq_top {M : Type} {σ : M → End K V} (h : Submodule.span K (Set.range σ) = ⊤) {C : Submodule K V} (st : ∀ x, ∀ v ∈ C, σ x v ∈ C) {u} (m : u ∈ C) (z : u ≠ 0) (v : V) : v ∈ C := by
  obtain ⟨l, hl⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff K u).1 z)
  have := (Submodule.span_le (p := C.comap (LinearMap.applyₗ u))).2 (by rintro _ ⟨x, rfl⟩; exact st x u m) (h.ge (Submodule.mem_top (x := l.smulRight v)))
  exact (C.smul_mem_iff hl).1 this
end
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} (H : WeightsForIrreducibleSheaves W) {U : Subgroup E}
  {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] {ρ : U →* End (PadicAlgCl p) V}

theorem exists_add_fixed_by_averaging {U' : Subgroup E} (o : IsOpen (U' : Set E)) {B : Submodule (PadicAlgCl p) V} {v : V} (h : ∀ g : U, g.1 ∈ W.G → ρ g v - v ∈ B)
    (f : ∀ g : U, g.1 ∈ W.G → g.1 ∈ U' → ρ g v = v) : ∃ b ∈ B, ∀ g : U, g.1 ∈ W.G → ρ g (v + b) = v + b := by
  have := U'.quotient_finite_of_isOpen o
  have := U'.finiteIndex_of_finite_quotient
  let S := (U'.subgroupOf U).subgroupOf (W.G.subgroupOf U)
  have := Fintype.ofFinite (W.G.subgroupOf U ⧸ S)
  have n0 : (Fintype.card (W.G.subgroupOf U ⧸ S) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : v + (Fintype.card (W.G.subgroupOf U ⧸ S) : PadicAlgCl p)⁻¹ • ∑ c : W.G.subgroupOf U ⧸ S, (ρ c.out v - v) = (Fintype.card (W.G.subgroupOf U ⧸ S) : PadicAlgCl p)⁻¹ • ∑ c : W.G.subgroupOf U ⧸ S, ρ c.out v := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (PadicAlgCl p), inv_smul_smul₀ n0, add_sub_cancel]
  refine ⟨_, B.smul_mem _ (sum_mem fun c _ => h _ (Quotient.out c).2), fun g a => (congrArg _ e).trans (Eq.trans ?_ e.symm)⟩
  rw [map_smul, map_sum]
  refine congrArg _ (Fintype.sum_equiv (MulAction.toPerm (⟨g, a⟩ : W.G.subgroupOf U)) _ _ fun c => ?_)
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S (⟨g, a⟩ * c.out)
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, hs]
  simp [f _ s.1.2 s.2]
include H

theorem exists_weight_of_hasNoProperStableSubspace (bu : BU) (s : W.IsSheafRepresentation ρ) (ir : HasNoProperStableSubspace ρ) : ∃ w, W.WeightsSatisfy ρ (· = w) := by
  have := s.2.1
  by_cases b0 : (⊤ : Submodule (PadicAlgCl p) V) = ⊥
  · exact ⟨0, fun x q α _ e => (e (eq_bot_iff.2 (le_top.trans b0.le))).elim⟩
  obtain ⟨U', h, A, η, σ, -, a0, s', id, g, e⟩ := exists_twist_isIrreducibleWithFiniteDeterminant H bu s b0 fun _ _ _ => trivial
  obtain ⟨y, r, m⟩ := exists_frobenius_mem_open_subgroup H s'.1
  have ph := H.2.2.2.2.2.2.1
  have nz : ∀ x, η x ≠ 0 := fun x => ((Group.isUnit x).map η).ne_zero
  have r0 := zero_lt_one.trans (ph _ _ m).1
  obtain ⟨w, hw⟩ : ∃ w : ℝ, ‖W.ι (η y⁻¹)‖ ^ 2 = r ^ w := ⟨_, (Real.rpow_logb r0 (ph _ _ m).1.ne' (by simp [nz])).symm⟩
  have rt : ∀ {a q : ℝ} {k : ℕ}, 0 < k → 0 < q → (a ^ k) ^ 2 = (q ^ k) ^ w → a ^ 2 = q ^ w := fun {a q k} k0 q0 u =>
    (pow_left_inj₀ (sq_nonneg a) (by positivity) k0.ne').1 (by rw [← pow_mul, mul_comm, pow_mul, u, Real.rpow_pow_comm q0.le])
  have pu : ∀ (x : U') q, (x.1, q) ∈ W.Ph → ‖W.ι (η x⁻¹)‖ ^ 2 = q ^ w := fun x q n => by
    obtain ⟨a, a0, b, -, u, v⟩ := (ph _ _ n).2.2.2.2.2 _ _ m
    have := g (x ^ a / y ^ b) v
    rw [map_div, div_eq_one_iff_eq (nz _), map_pow, map_pow] at this
    refine rt a0 (zero_lt_one.trans (ph _ _ n).1) ?_
    rw [u, ← Real.rpow_pow_comm r0.le, ← hw, ← norm_pow, ← map_pow, map_inv, inv_pow, this, ← inv_pow, ← map_inv, map_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
  refine ⟨w, fun x q α n ev => ⟨w, rfl, ?_⟩⟩
  obtain ⟨k, k0, k1, k2⟩ := exists_pow_mem_normalCore_frobenius H s'.1 n
  refine rt k0 (zero_lt_one.trans (ph _ _ n).1) (by_contra fun z => ?_)
  obtain ⟨v, hv⟩ := (ev.pow k).exists_hasEigenvector
  refine hv.2 ((subSmulSurjOn_iff_no_eigenvector (B := ⊤) fun _ _ => trivial).1 (fun b _ => ?_) v trivial hv.apply_eq_smul)
  let C : Submodule (PadicAlgCl p) V := ⨅ u, (LinearMap.range (ρ x⁻¹ ^ k - α ^ k • 1)).comap (ρ u)
  have AC : A ≤ C := fun a ha => (Submodule.mem_iInf _).2 fun u => by
    let x' : U' := ⟨_, k1 u.1⁻¹⟩
    have n' := (ph _ _ k2).2.2.1 u.1⁻¹
    obtain ⟨c, -, hc⟩ := (subSmulSurjOn_iff_no_eigenvector (T := η x'⁻¹ • σ x'⁻¹) (a := α ^ k) (B := ⊤) fun _ _ => trivial).2 (fun c _ hc => by_contra fun c0 => z (by
      have := ((H.2.2.2.2.2.2.2 U' A σ s').2 id x' _ n').1 _ (w_ev c0 (inv_inv x' ▸ (w_ne x'⁻¹ c0 (((eq_inv_smul_iff₀ (nz _)).2 hc).trans (smul_smul ..))).2))
      rw [map_inv₀, norm_inv, inv_eq_one, map_mul, map_inv₀, norm_mul, norm_inv, inv_mul_eq_one₀ (by simp [nz])] at this
      rw [← pu x' _ n', this, map_pow, norm_pow])) ⟨a, ha⟩ trivial
    refine ⟨ρ u c, ?_⟩
    rw [show a = η x'⁻¹ • (σ x'⁻¹ c : V) - α ^ k • c from (congrArg Subtype.val hc).symm, ← e, map_sub, map_smul, ← End.mul_apply (ρ u), ← map_mul, ← map_pow,
      show u * inclusion h x'⁻¹ = x⁻¹ ^ k * u from Subtype.ext (by simp [x', mul_assoc])]
    simp
  obtain ⟨c, hc⟩ := (Submodule.mem_iInf _).1 (((ir C fun y v hv => (Submodule.mem_iInf _).2 fun u => by
    simpa using (Submodule.mem_iInf _).1 hv (u * y)).resolve_left fun c => a0 (eq_bot_iff.2 (AC.trans c.le))).ge (Submodule.mem_top (x := b))) 1
  exact ⟨c, trivial, by simpa using hc⟩

omit H in
variable (W ρ) in
def hasEigenvalueBounds (B : Submodule (PadicAlgCl p) V) : Prop := ∀ (x : U) q, (x.1, q) ∈ W.Ph → ∃ t, (∀ α, t < ‖W.ι α‖ ^ 2 → subSmulSurjOn (ρ x) α B) ∧ ∀ α, ‖W.ι α‖ ^ 2 * q ≤ t → subSmulSurjOn (ρ x) α ⊤

theorem exists_add_fixed_of_twist_irreducible (ba : CompactMatrixGroupFiniteEntryField) (s : W.IsSheafRepresentation ρ) {A : Submodule (PadicAlgCl p) V} {η : U →* PadicAlgCl p} {σ : U →* End (PadicAlgCl p) A} (a0 : A ≠ ⊥) (s' : W.IsSheafRepresentation σ) (id : IsIrreducibleWithFiniteDeterminant σ)
    (g : ∀ x : U, x.1 ∈ W.G → η x = 1) (e : ∀ x (a : A), ρ x a = η x • σ x a) (wt : hasEigenvalueBounds W ρ A) {v₀ : V} (h : ∀ g : U, g.1 ∈ W.G → ρ g v₀ - v₀ ∈ A) :
    ∃ b ∈ A, ∀ g : U, g.1 ∈ W.G → ρ g (v₀ + b) = v₀ + b := by
  have := s.2.1
  have := Submodule.nontrivial_iff_ne_bot.2 a0
  obtain ⟨x, q, m⟩ := exists_frobenius_mem_open_subgroup H s.1
  obtain ⟨t, t1, t2⟩ := wt x q m
  have nz : η x ≠ 0 := ((Group.isUnit x).map η).ne_zero
  have cj : ∀ x y : U, y.1 ∈ W.G → (x⁻¹ * y * x).1 ∈ W.G := fun x y a => H.1.conj_mem' _ a _
  have sA : ∀ v ∈ A, ρ x v ∈ A := fun v a => e x ⟨v, a⟩ ▸ A.smul_mem _ (σ x _).2
  let I (B : Submodule (PadicAlgCl p) V) : Submodule (PadicAlgCl p) V := ⨅ y : U, ⨅ _ : y.1 ∈ W.G, B.comap (ρ y - 1)
  have mI : ∀ B v, v ∈ I B ↔ ∀ y : U, y.1 ∈ W.G → ρ y v - v ∈ B := fun B v => by simp [I]
  have cx : ∀ y v, ρ x (ρ (x⁻¹ * y * x) v - v) = ρ y (ρ x v) - ρ x v := fun y v => by
    rw [map_sub, ← End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, End.mul_apply]
  have sI : ∀ B, (∀ v ∈ B, ρ x v ∈ B) → ∀ v ∈ I B, ρ x v ∈ I B := fun B b v a => (mI ..).2 fun y c => cx y v ▸ b _ ((mI ..).1 a _ (cj x y c))
  suffices I A ≤ A ⊔ I ⊥ by
    obtain ⟨a, u, f, v, rfl⟩ := Submodule.mem_sup.1 (this ((mI ..).2 h))
    exact ⟨-a, neg_mem u, fun y c => by simpa [sub_eq_zero] using (mI ..).1 v y c⟩
  by_contra n
  obtain ⟨v, v1, v2, μ, v3, v4⟩ := exists_eigenvector_mod_of_not_le (sI A sA) (fun v a => by
    obtain ⟨b, u, f, v, rfl⟩ := Submodule.mem_sup.1 a
    exact map_add (ρ x) b f ▸ Submodule.add_mem_sup (sA b u) (sI ⊥ (by simp) f v)) n
  obtain ⟨a, a1, f, f1, af⟩ := Submodule.mem_sup.1 v3
  obtain ⟨r, hr⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  let z : U → A := fun y => r (ρ y v - v)
  have hz : ∀ y : U, y.1 ∈ W.G → (z y : V) = ρ y v - v := fun y c => congrArg Subtype.val (LinearMap.congr_fun hr ⟨_, (mI ..).1 v1 y c⟩)
  have eg : ∀ y : U, y.1 ∈ W.G → ∀ a : A, (σ y a : V) = ρ y a := fun y c a => by rw [e, g y c, one_smul]
  have cz : IsWeaklyContinuous (PadicAlgCl p) z := IsWeaklyContinuous.lin (s.2.2 v).1 r
  have ad : ∀ y : U, y.1 ∈ W.G → ∀ y' : U, y'.1 ∈ W.G → z (y * y') = z y + σ y (z y') := fun y c y' c' => Subtype.ext (by
    rw [Submodule.coe_add, eg y c, hz _ (mul_mem c c'), hz y c, hz y' c']; simp)
  have iv : ∀ y : U, y.1 ∈ W.G → σ x (z (x⁻¹ * y * x)) = ((η x)⁻¹ * μ) • z y + (σ y ((η x)⁻¹ • ⟨a, a1⟩) - (η x)⁻¹ • ⟨a, a1⟩) := fun y c => by
    rw [mul_smul, map_smul, ← smul_sub, ← smul_add, eq_inv_smul_iff₀ nz]
    refine Subtype.ext ?_
    rw [Submodule.coe_smul, ← e, hz _ (cj x y c), cx, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, eg y c, hz y c, eq_sub_iff_add_eq.1 af |>.symm,
      map_add, map_add, map_smul, sub_eq_zero.1 ((mI ..).1 f1 y c), smul_sub]
    abel
  obtain ⟨e1, e2⟩ := (H.2.2.2.2.2.2.2 U A σ s').2 id x q m
  have fin : ∀ u : A, (∀ y : U, y.1 ∈ W.G → z y = σ y u - u) → False := fun u c => v2 (Submodule.mem_sup.2 ⟨u, u.2, v - u, (mI ..).2 fun y d => by
    have := congrArg Subtype.val (c y d)
    rw [hz y d, Submodule.coe_sub, eg y d] at this
    rw [map_sub, Submodule.mem_bot, sub_eq_zero, sub_eq_sub_iff_sub_eq_sub, this], by simp⟩)
  rcases e2 z _ _ (fun l => (cz l).continuousOn) (by rintro _ rfl; simp [z]) ad iv with ⟨u, c⟩ | c | ⟨u, u0, u1, u2⟩
  · exact fin u c
  · obtain ⟨β, b⟩ := End.exists_eigenvalue (σ x)
    obtain ⟨u, hu⟩ := b.exists_hasEigenvector
    refine v4 (t2 _ (le_trans ?_ (not_lt.1 fun l => hu.2 (Subtype.ext ((subSmulSurjOn_iff_no_eigenvector sA).1 (t1 (η x * β) l) u u.2 (by rw [e, hu.apply_eq_smul, mul_smul]; rfl))))))
    rwa [map_mul, norm_mul, e1 β b, mul_one, ← inv_mul_le_one₀ (by simp [nz]), ← mul_assoc, ← inv_pow, ← mul_pow, ← norm_inv, ← norm_mul, ← map_inv₀, ← map_mul]
  have tr : ∀ (a : A) (y : U), y.1 ∈ W.G → σ y a = a := fun a => by
    simpa using mem_of_stable_of_span_range_eq_top id.1 (C := ⨅ y : U, ⨅ _ : y.1 ∈ W.G, LinearMap.eqLocus (σ y) .id) (u := u) (fun y v c => by
      simp only [Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply] at c ⊢
      intro y' d
      rw [← End.mul_apply, ← map_mul, show y' * y = y * (y⁻¹ * y' * y) by group, map_mul, End.mul_apply, c _ (cj _ _ d)]) (by simpa [mem_subgroupOf] using u1) u0 a
  have sc := fun a => End.mem_eigenspace_iff.1 (mem_of_stable_of_span_range_eq_top id.1 (C := (σ x).eigenspace ((η x)⁻¹ * μ)) (fun y => End.mapsTo_genEigenspace_of_comm (LinearMap.ext fun v => by
    rw [← map_mul, show x * y = x * y * x⁻¹ * y⁻¹ * (y * x) by group, map_mul, End.mul_apply, tr _ _ (H.2.2.2.2.1 _ _), map_mul]) _ 1) (End.mem_eigenspace_iff.2 u2) u0 a)
  refine fin 0 fun y c => ((forall_dual_apply_eq_zero_iff (PadicAlgCl p) _).1 fun l => additive_eq_zero_of_frobenius_conj_invariant H ba s.1 m _ (cz l) (fun a b c d => by rw [ad a c b d, tr _ _ c, map_add]) (fun a c => congrArg l ?_) y c).trans (by simp)
  have := iv a c
  rwa [sc, tr _ _ c, sub_self, add_zero, smul_right_inj (w_ne x u0 u2).1] at this

theorem exists_add_fixed_of_hasEigenvalueBounds (bu : BU) (ba : CompactMatrixGroupFiniteEntryField) (n : ℕ) : ∀ (U : Subgroup E) (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : U →* End (PadicAlgCl p) V) (B : Submodule (PadicAlgCl p) V),
    finrank (PadicAlgCl p) V < n → W.IsSheafRepresentation ρ → (∀ x, ∀ v ∈ B, ρ x v ∈ B) → hasEigenvalueBounds W ρ B → ∀ v, (∀ g : U, g.1 ∈ W.G → ρ g v - v ∈ B) → ∃ b ∈ B, ∀ g : U, g.1 ∈ W.G → ρ g (v + b) = v + b := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ n ih =>
  intro U V _ _ ρ B lt s st wt v h
  have := s.2.1
  by_cases b0 : B = ⊥
  · exact ⟨0, zero_mem _, by simpa [b0, sub_eq_zero] using h⟩
  obtain ⟨U', le, A, η, σ, AB, a0, s', id, g, e⟩ := exists_twist_isIrreducibleWithFiniteDeterminant H bu s b0 st
  have := Submodule.nontrivial_iff_ne_bot.2 a0
  let τ := ρ.comp (inclusion le)
  have sτ : W.IsSheafRepresentation τ := sheaf_of_finite_of_weakly_continuous H s'.1 fun v => ((sh_iff.1 s).2.2.1.lin (LinearMap.applyₗ v)).co (continuous_inclusion le)
  have sA : ∀ x, ∀ v ∈ A, τ x v ∈ A := fun x v a => (e x ⟨v, a⟩).symm ▸ A.smul_mem _ (σ x _).2
  obtain ⟨_, ⟨b, b1, rfl⟩, b2⟩ := ih U' (V ⧸ A) (Representation.quotient τ A sA) (B.map A.mkQ) (by
      have := A.finrank_quotient_add_finrank
      have := finrank_pos (R := PadicAlgCl p) (M := A)
      omega) (sh_quo sτ A.mkQ A.mkQ_surjective fun _ => LinearMap.ext fun _ => rfl) (by rintro x _ ⟨v, a, rfl⟩; exact ⟨_, st _ v a, rfl⟩)
    (fun x q m => (wt (inclusion le x) q m).imp fun t c => ⟨fun α l => by
      rintro _ ⟨b, a, rfl⟩
      obtain ⟨d, u, rfl⟩ := c.1 α l b a
      exact ⟨_, ⟨d, u, rfl⟩, rfl⟩, fun α l => A.mkQ_surjective.forall.2 fun b _ => by
      obtain ⟨d, -, rfl⟩ := c.2 α l b trivial
      exact ⟨A.mkQ d, trivial, rfl⟩⟩) (A.mkQ v) fun y c => ⟨_, h (inclusion le y) c, rfl⟩
  obtain ⟨a, a1, a2⟩ := exists_add_fixed_of_twist_irreducible H ba sτ a0 s' id g e (fun x q m => (wt (inclusion le x) q m).imp fun t c => ⟨fun α l => (subSmulSurjOn_iff_no_eigenvector (sA x)).2 fun v u => (subSmulSurjOn_iff_no_eigenvector (st _)).1 (c.1 α l) v (AB u), c.2⟩)
    (v₀ := v + b) fun y c => (Submodule.Quotient.eq A).1 (b2 y c)
  obtain ⟨d, d1, d2⟩ := exists_add_fixed_by_averaging (ρ := ρ) s'.1 (B := B) (v := v + b + a) (fun y c => by
    rw [add_assoc, map_add, add_sub_add_comm]
    exact add_mem (h y c) (sub_mem (st _ _ (add_mem b1 (AB a1))) (add_mem b1 (AB a1)))) fun y c u => a2 ⟨y, u⟩ c
  exact ⟨b + a + d, add_mem (add_mem b1 (AB a1)) d1, by simpa only [add_assoc] using d2⟩

omit H hp in
theorem weightReductionToIrreducible_of_finiteEntryField (bu : BU) (ba : CompactMatrixGroupFiniteEntryField) : WeightReductionToIrreducible := by
  intro p _ E _ _ _ W H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := id H
  refine ⟨h1, h3 ▸ inferInstance, h2, by rw [h3]; exact isClosed_singleton, h3 ▸ bot_le, h4, h5, h6, fun x q m => (h7 x q m).imp_right (.imp_right (.imp_right And.left)),
    fun U V _ _ ρ s => ⟨(h8 U V ρ s).1, exists_weight_of_hasNoProperStableSubspace H bu s, fun w lt wt c cc ad => ?_⟩⟩
  have := s.2.1
  have c1 : c 1 = 0 := by simpa using ad 1 1
  let τ : U →* End (PadicAlgCl p) (V × PadicAlgCl p) := ⟨⟨fun x => ((ρ x).coprod (LinearMap.toSpanSingleton _ _ (c x))).prod (LinearMap.snd _ _ _), LinearMap.ext fun v => by simp [c1]⟩,
    fun x y => LinearMap.ext fun v => by simp [ad, add_comm, add_left_comm]⟩
  have hτ : ∀ x v, τ x v = (ρ x v.1 + v.2 • c x, v.2) := fun _ _ => rfl
  have st : ∀ x, ∀ v ∈ LinearMap.ker (LinearMap.snd (PadicAlgCl p) V (PadicAlgCl p)), τ x v ∈ LinearMap.ker (LinearMap.snd (PadicAlgCl p) V (PadicAlgCl p)) := fun x v a => a
  suffices wb : hasEigenvalueBounds W τ (LinearMap.ker (LinearMap.snd (PadicAlgCl p) V (PadicAlgCl p))) by
    obtain ⟨⟨b, _⟩, rfl : _ = 0, k⟩ := exists_add_fixed_of_hasEigenvalueBounds H bu ba _ U _ τ _ (Nat.lt_succ_self _) (sheaf_of_finite_of_weakly_continuous H s.1 fun v l => ((((sh_iff.1 s).2.2.1 (l ∘ₗ LinearMap.inl _ _ _ ∘ₗ LinearMap.applyₗ v.1)).add
        (cc.1 (v.2 • l ∘ₗ LinearMap.inl _ _ _))).add (continuous_const (y := l (0, v.2)))).congr fun x => by simp [hτ, ← map_add, -smul_eq_mul, ← map_smul]) st wb (0, 1) fun y _ => sub_self _
    exact ⟨-b, fun x g => by simpa [hτ, eq_neg_add_iff_add_eq] using congrArg Prod.fst (k x g)⟩
  intro x q m
  have q1 := (h7 _ _ m).1
  have q0 := zero_lt_one.trans q1
  have key : ∀ α, ‖W.ι α‖ ^ 2 ≠ (q ^ w)⁻¹ → ∀ v : V × PadicAlgCl p, v.2 = 0 → τ x v = α • v → v = 0 := fun α n v a b => Prod.ext (by_contra fun z => n (by
    obtain ⟨_, rfl, u⟩ := wt x q _ m (w_ev z (w_ne x z (a := α) (by simpa [hτ, a] using congrArg Prod.fst b)).2)
    rw [← u, map_inv₀, norm_inv, inv_pow, inv_inv])) a
  refine ⟨(q ^ w)⁻¹, fun α l => (subSmulSurjOn_iff_no_eigenvector (st x)).2 (key α l.ne'), fun α l => (subSmulSurjOn_iff_no_eigenvector (B := ⊤) fun _ _ => trivial).2 fun v _ b => key α (fun u => ?_) v (by_contra fun z => ?_) b⟩
  · rw [u] at l
    exact l.not_gt (lt_mul_of_one_lt_right (by positivity) q1)
  · obtain rfl : α = 1 := (mul_eq_right₀ z).1 (congrArg Prod.snd b).symm
    rw [map_one, norm_one, one_pow, one_mul, ← Real.rpow_neg q0.le] at l
    exact l.not_gt ((Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith : -w < 1)).trans_eq (Real.rpow_one q))
end ProPGrothendieck.MarkedExtensions₂.B
