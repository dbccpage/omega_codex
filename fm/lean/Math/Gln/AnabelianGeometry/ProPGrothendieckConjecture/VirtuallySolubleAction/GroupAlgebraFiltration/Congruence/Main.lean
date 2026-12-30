import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.Congruence.InvariantLine

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Multiplicative PadicInt
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom differenceDegreeBelow)
section
variable {Q A : Type} [Group Q] [Ring A] (ι : Q →* A) (x : Q) (r : ℕ)
def congruenceSubgroupAlong (I : AddSubgroup A) (h : ∀ z, r • z ∈ I) : Subgroup Q := ⟨⟨⟨{y | ∃ a ∈ I, ι y = 1 + r • a}, fun ⟨a, u, e⟩ ⟨b, v, f⟩ => ⟨_, add_mem (add_mem u v) (h (a * b)), by
  rw [map_mul, e, f]; simp only [smul_add, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel⟩⟩, 0, zero_mem _, by simp⟩, fun {y} ⟨a, u, e⟩ => by
  have f : ι y⁻¹ = 1 + r • (-a * ι y⁻¹) := by rw [← map_one ι, ← mul_inv_cancel y, map_mul, e]; simp [add_mul, mul_assoc]
  exact ⟨_, add_mem (neg_mem u) (h (-a * (-a * ι y⁻¹))), by rw [← mul_smul_comm, ← mul_one_add, ← f]; exact f⟩⟩
def tgI : AddSubgroup A := ⟨⟨⟨{a | ∃ u z, a = u * ι x - ι x * u + r • z}, fun ⟨u, z, e⟩ ⟨v, w, f⟩ => ⟨u + v, z + w, by rw [e, f, smul_add]; noncomm_ring⟩⟩, 0, 0, by simp⟩,
  fun ⟨u, z, e⟩ => ⟨-u, -z, by rw [e, smul_neg]; noncomm_ring⟩⟩
theorem smul_mem_tgI (z) : r • z ∈ tgI ι x r := ⟨0, z, by simp⟩
abbrev tgO := congruenceSubgroupAlong ι r ⊤ fun _ => trivial
theorem conj_one_add_smul (g : Q) (a) : ι g * (1 + r • a) * ι g⁻¹ = 1 + r • (ι g * a * ι g⁻¹) := by
  rw [mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, mul_smul_comm, smul_mul_assoc]
instance congruenceSubgroupNormal₂ : (tgO ι r).Normal := ⟨fun _ ⟨_, _, e⟩ g => ⟨_, trivial, by rw [map_mul, map_mul, e, conj_one_add_smul]⟩⟩
theorem commutator_mem_congruenceSubgroupAlong {a b} (u : a ∈ Subgroup.zpowers x ⊔ tgO ι r) (v : b ∈ Subgroup.zpowers x ⊔ tgO ι r) : a * b * a⁻¹ * b⁻¹ ∈ congruenceSubgroupAlong ι r _ (smul_mem_tgI ι x r) := by
  have i : ∀ g y, ι g * (ι g⁻¹ * y) = y := fun g y => by rw [← mul_assoc, ← map_mul]; simp
  have k : Subgroup.zpowers x ⊔ tgO ι r ≤ ⟨⟨⟨{g | ∀ a, ι g * a * ι g⁻¹ - a ∈ tgI ι x r}, fun {g h} s t a => by simpa [mul_assoc] using add_mem (s (ι h * a * ι h⁻¹)) (t a)⟩, by simp⟩,
      fun {g} s a => by simpa [mul_assoc, i, ← map_mul] using neg_mem (s (ι g⁻¹ * a * ι g))⟩ := sup_le (Subgroup.zpowers_le.2 fun a => ⟨-(a * ι x⁻¹), 0, by simp [mul_assoc, ← map_mul, neg_add_eq_sub]⟩) fun g m a => by
    obtain ⟨z, -, e⟩ := m
    obtain ⟨w, -, f⟩ := inv_mem (show g ∈ tgO ι r from ⟨z, trivial, e⟩)
    convert smul_mem_tgI ι x r (z * a * ι g⁻¹ + a * w) using 1
    rw [e, add_mul, add_mul, one_mul, smul_add, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm r a, ← add_sub_cancel_left 1 (r • w), ← f]
    noncomm_ring
  generalize hU : Subgroup.zpowers x ⊔ tgO ι r = U at *
  have c : ∀ g ∈ U, ∀ o ∈ tgO ι r, g * o * g⁻¹ * o⁻¹ ∈ congruenceSubgroupAlong ι r _ (smul_mem_tgI ι x r) := fun g m o n => by
    obtain ⟨w, -, f⟩ := inv_mem n
    obtain ⟨z, -, e⟩ := n
    refine ⟨_, add_mem (k m z) (smul_mem_tgI ι x r ((ι g * z * ι g⁻¹ - z) * w)), ?_⟩
    rw [← mul_smul_comm, ← mul_one_add, ← f, map_mul, map_mul, map_mul, ← map_one ι, ← mul_inv_cancel o, map_mul, e, conj_one_add_smul, ← smul_mul_assoc _ _ (ι o⁻¹), ← add_mul, smul_sub]
    congr 1; abel
  let D := (congruenceSubgroupAlong ι r _ (smul_mem_tgI ι x r)).subgroupOf U
  have : D.Normal := ⟨fun d ⟨a, u, e⟩ g => by simpa using mul_mem (show g * d * g⁻¹ * d⁻¹ ∈ D from c _ g.2 _ ⟨a, trivial, e⟩) (show d ∈ D from ⟨a, u, e⟩)⟩
  have e : ∀ a b : U, a * b * a⁻¹ * b⁻¹ ∈ D ↔ Commute (a : U ⧸ D) b := fun a b => (QuotientGroup.eq_one_iff _).symm.trans (commutatorElement_eq_one_iff_commute (G := U ⧸ D) (g₁ := a) (g₂ := b))
  obtain ⟨_, ⟨i, rfl⟩, o, m, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hU.ge u)
  obtain ⟨_, ⟨j, rfl⟩, q, n, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hU.ge v)
  let y : U := ⟨x, hU.le (Subgroup.mem_sup_left (Subgroup.mem_zpowers x))⟩
  have s := fun o m g => (e g ⟨o, hU.le (Subgroup.mem_sup_right m)⟩).1 (c _ g.2 o m)
  exact (e (y ^ i * ⟨o, _⟩) (y ^ j * ⟨q, _⟩)).2 ((((Commute.refl (y : U ⧸ D)).zpow_zpow i j).mul_left (s o m (y ^ j)).symm).mul_right (s q n (y ^ i * _)))
theorem Dl_eq_prod_sub_one_mul (l : List Q) (y) : IteratedDifference₂ l ι y = (l.reverse.map (ι · - 1)).prod * ι y := by
  induction l generalizing y with
  | nil => simp [IteratedDifference₂]
  | cons a l i => simp [IteratedDifference₂, i, mul_assoc, sub_mul, mul_sub]
theorem differenceDegreeBelow_of_invariant_mod_prime_pow {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] A] {c d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A) (h : ∀ l : List Q, l.length = c → (l.map (ι · - 1)).prod = 0) (n : ℕ) (f : Q → ZMod p)
    (k : ∀ y, ∀ q ∈ tgO ι (p ^ n), f (y * q) = f y) : differenceDegreeBelow ((c + 1) * (d * p ^ n + 1)) f := by
  let φ := ((toZModPow (p := p) n).toAddMonoidHom.compLeft (Fin d)).comp e.equivFun.toLinearMap.toAddMonoidHom
  refine SurfaceGroupOuterActions.C.differenceDegreeBelow_of_factorsThrough p n d c (fun y => φ (ι y)) (fun l m => funext fun y => by rw [SurfaceGroupOuterActions.A.iteratedDifference_addMonoidHom_comp, Dl_eq_prod_sub_one_mul, h _ (by simpa), zero_mul, map_zero]; rfl) f fun u v m => ?_
  choose w hw using fun i => Ideal.mem_span_singleton.1 ((ker_toZModPow n).le (show toZModPow n (e.equivFun (ι v - ι u) i) = 0 from congrFun ((map_sub φ _ _).trans (sub_eq_zero.2 m.symm)) i))
  have : ι v - ι u = p ^ n • e.equivFun.symm w := e.equivFun.injective (funext fun i => by rw [hw, map_nsmul, e.equivFun.apply_symm_apply]; simp)
  rw [← k u (u⁻¹ * v) ⟨ι u⁻¹ * e.equivFun.symm w, trivial, by rw [← mul_smul_comm, ← this, mul_sub, ← map_mul, ← map_mul]; simp⟩, mul_inv_cancel_left]
end
theorem tangentOfKeepsLine_holds : TangentOfKeepsLine := by
  intro p hp Q _ _ _ _ _ _ g x0 p2 pp sf A _ _ c ι X ⟨am, un, _, bs, _⟩ k l0 ck fk h0 u0 kl
  have := am.1
  have := Module.Free.of_basis bs
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (2 * ((c + 1) * (Module.finrank ℤ_[p] A + 1))) hp.out.one_lt
  refine ⟨C + 1, fun n => ?_⟩
  have op : ∀ n, IsOpen (tgO ι (p ^ n) : Set Q) := fun n => by
    convert am.2.1 n using 1
    exact Set.ext fun y => exists_congr fun z => (and_iff_right trivial).trans sub_eq_iff_eq_add'.symm
  set x := X (ofAdd 1)
  let U := Subgroup.zpowers x ⊔ tgO ι (p ^ n)
  have o : IsOpen (U : Set Q) := Subgroup.isOpen_mono le_sup_right (op n)
  have xU : x ∈ U := Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  have cp : ∀ m : ℕ, Continuous (k ^ m :) := fun m => by
    induction m with
    | zero => exact continuous_id
    | succ m ih => rw [pow_succ]; exact ih.comp ck
  obtain ⟨k1, k2⟩ := pow_prime_pow_preserves_subgroup_and_homs k ck (fun ψ a b => congrFun (fk ψ ⟨a.continuous, by simp, fun x _ y _ => b x y⟩)) o le_sup_right (differenceDegreeBelow_of_invariant_mod_prime_pow ι (Module.finBasis ℤ_[p] A) am.2.2 n) (k := n + C) (by
    have : 1 ≤ p ^ n := pow_pos hp.out.pos n
    rw [pow_add, ← two_mul]
    refine le_trans ?_ (Nat.mul_le_mul_left _ hC.le)
    rw [mul_left_comm (p ^ n), mul_left_comm (p ^ n), mul_add_one (p ^ n), mul_comm (p ^ n)]
    gcongr)
  obtain ⟨l, hl, e1⟩ := IR.exists_extension_of_additive_on_open o (fun y => l0 y) (h0.1.comp continuous_subtype_val) fun a b => h0.2.2 _ trivial _ trivial
  obtain ⟨v, hv⟩ := (e1 ⟨x, xU⟩).symm ▸ u0
  have ln : ∀ {y}, (∀ m : Q → ℤ_[p], IsZeroExtendedHom U m → l x * m y = l y * m x) → ∀ m : Q → ℤ_[p], IsZeroExtendedHom U m → m y = v⁻¹.1 * l y * m x := fun h m u => by
    rw [mul_assoc, ← h m u, ← show v.1 = l x from hv, Units.inv_mul_cancel_left]
  obtain ⟨e, e0, he⟩ := kl U o _ xU
  obtain ⟨f, hf⟩ := un A (ι.comp (k ^ e).toMonoidHom) ⟨am.1, fun n => (am.2.1 n).preimage (cp e), fun l m => by simpa [Function.comp_def] using am.2.2 (l.map (k ^ e :)) (by simpa)⟩
  have st : ∀ (s : MulAut Q), (∀ y ∈ U, s y ∈ U) → ∀ m : ℕ, ∀ y ∈ U, (s ^ m) y ∈ U := fun s h m => by
    induction m with
    | zero => exact fun _ => id
    | succ m ih => exact fun y u => by rw [pow_succ]; exact ih _ (h y u)
  have g1 : U ≤ U.comap (k ^ e).toMonoidHom := sup_le (Subgroup.zpowers_le.2 (he l l hl hl).1) fun y ⟨z, _, u⟩ =>
    Subgroup.mem_sup_right ⟨f z, trivial, (congrFun hf y).symm.trans (by rw [Function.comp_apply, u]; simp)⟩
  have r : (k ^ p ^ (n + C)) ^ e = (k ^ e) ^ p ^ (n + C) := pow_right_comm _ _ _
  have L := ln fun m u => (homs_proportional_on_pow_prime_apply (cp e) (fun y => ⟨fun u => by
    have := st (k ^ p ^ (n + C))⁻¹ (fun y u => (k1 _).1 (by simpa using u)) e _ (st _ g1 (p ^ (n + C) - 1) _ u)
    rwa [← MulAut.mul_apply _ _ (k ^ e), ← pow_succ, Nat.sub_add_cancel (pow_pos hp.out.pos _), ← r, inv_pow, MulAut.inv_apply_self] at this, @g1 y⟩) (cp _) k1 k2 e0 r (ln fun m u => (he l m hl u).2) hl u).symm
  have yU := st _ (fun y => (k1 y).2) p _ xU
  rw [← pow_mul, ← pow_succ, add_assoc] at L yU
  generalize (k ^ p ^ (n + (C + 1))) x = y at *
  generalize v⁻¹.1 * l y = η at L
  have xn : ∀ m : ℕ, X (ofAdd (m : ℤ_[p])) = x ^ m := fun m => by rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
  have cX := X.continuous.comp continuous_ofAdd
  have ηU : X (ofAdd η) ∈ U := denseRange_natCast.induction_on η ((U.isClosed_of_isOpen o).preimage cX) fun m => xn m ▸ pow_mem xU m
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := Q, g := g, a := _, b := _, odd := p2, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp, sf := sf }
  obtain ⟨h, -, -, z, -, s⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).1 o
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  obtain ⟨t, t1, -, -, -, t2⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p U h _ _ (FreeGroupTowers.proP_of_isOpen_subgroup₄ pp o) s
  obtain ⟨_, ⟨u, w, rfl⟩, b⟩ := t2 ((congruenceSubgroupAlong ι (p ^ n) _ (smul_mem_tgI ι x _)).subgroupOf U) ((Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (H₁ := tgO ι (p ^ (n + n))) (H₂ := congruenceSubgroupAlong ι (p ^ n) _ (smul_mem_tgI ι x _)) (fun y ⟨z, _, u⟩ =>
    ⟨_, smul_mem_tgI ι x _ z, by rw [u, pow_add, mul_smul]⟩) (op (n + n)))).preimage continuous_subtype_val) (fun a b => commutator_mem_congruenceSubgroupAlong ι x _ a.2 b.2) (⟨_, ηU⟩⁻¹ * ⟨y, yU⟩) (.inl fun i => by
      obtain ⟨m, m1, m2⟩ := IR.exists_extension_of_additive_on_open o (fun y => (t i y).toAdd) (t1 i).1 fun a b => by simp
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv, ← m2, ← m2, L m m1, neg_add_eq_zero]
      show m (X (ofAdd η)) = η * m x
      refine denseRange_natCast.induction_on η (isClosed_eq (m1.1.comp cX) (continuous_id.mul continuous_const)) fun j => ?_
      rw [xn]
      exact (m2 (⟨x, xU⟩ ^ j)).trans (by rw [map_pow, toAdd_pow, ← m2, nsmul_eq_mul]))
  refine ⟨ofAdd η, ι (X (ofAdd η)) * u, ι (X (ofAdd η)) * w, ?_⟩
  have cm : ι x * ι (X (ofAdd η)) = ι (X (ofAdd η)) * ι x := ((Commute.all (ofAdd 1) (ofAdd η)).map X).map ι
  rw [← mul_inv_cancel_left (X (ofAdd η)) y, map_mul, show ι ((X (ofAdd η))⁻¹ * y) = _ from b, ← mul_assoc (ι x), cm, two_mul, pow_add, mul_smul]
  simp only [mul_add, mul_one, smul_add, mul_smul_comm, mul_sub, mul_assoc, add_assoc]
end ProPGrothendieck.VirtuallySolubleAction
