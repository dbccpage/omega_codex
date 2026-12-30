import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.Cartan
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.DomainFamilyAlgebra
open ArtinSoluble ArtinSoluble.L Gal IsLocalRing Topology Filter
open scoped NNReal
open PowerSeries (X)
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {E : PField p}

theorem pt_ext {B : Dom E} {x y : Mat n B} (h : ∀ b : B.Pt, x.map b.f = y.map b.f) : x = y :=
  Matrix.ext fun i k => sub_eq_zero.1 (B.dense _ fun b _ => by rw [map_sub, sub_eq_zero]; exact congrFun₂ (h b) i k)

theorem map_const {B : Dom E} (b : B.Pt) (m : Mat n (IntegerSubring₂ E)) : (m.map (algebraMap _ B)).map b.f = m.map Subtype.val := Matrix.ext fun _ _ => b.lin _

theorem res_iff {R : Type} [CommRing R] [IsLocalRing R] {m : Mat n R} : IsResiduallyTrivial m ↔ m.map (residue R) = 1 := by
  rw [← sub_eq_zero, ← Matrix.ext_iff]; simp only [map_sub_one, Matrix.zero_apply, residue_eq_zero_iff]; rfl

variable (E) in
theorem exists_disc [FiniteDimensional ℚ_[p] E] : ∃ (B : Dom E) (x : B), ¬ IsUnit x ∧ (∀ t ∈ E, ‖t‖ < 1 → ∃ b : B.Pt, b.f x = t) ∧
    ∀ Q : PadicAlgCl p → Prop, (∀ᶠ t in 𝓝 0, Q t) → B.Dense fun b => Q (b.f x) := by
  have : CA.IsCNL (PowerSeries (IntegerSubring₂ E)) := { isAdicComplete := by apply CA.isAdicComplete_mvPowerSeries }
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (PowerSeries (IntegerSubring₂ E))) := ⟨fun a h => by simpa using h.map PowerSeries.constantCoeff⟩
  have : IsLocalHom (PowerSeries.constantCoeff (R := IntegerSubring₂ E)) := ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.2⟩
  have := Finite.of_injective _ (ResidueField.map (PowerSeries.constantCoeff (R := IntegerSubring₂ E))).injective
  have := (PowerSeries.constantCoeff (R := IntegerSubring₂ E)).charZero
  let B : Dom E := ⟨PowerSeries (IntegerSubring₂ E)⟩
  have ev (t) (m : t ∈ E) (l : ‖t‖ < 1) : ∃ f : PowerSeries (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] PadicAlgCl p, f X = t := by
    obtain ⟨f, e⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal (IntegerSubring₂ E)) (fun _ : Unit => ⟨t, m, l.le⟩) fun _ => not_isUnit.2 l
    exact ⟨(Algebra.ofId _ _).comp f, congrArg Subtype.val (e ())⟩
  refine ⟨B, X, PowerSeries.X_prime.not_unit, fun t m l => (ev t m l).elim fun f e => ⟨B.ptOf f, e⟩, fun Q q (a : PowerSeries (IntegerSubring₂ E)) h => by_contra fun a0 => ?_⟩
  have pos := norm_pos_iff.2 (Subtype.coe_ne_coe.2 (mt (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff (f := a)).1 a0))
  obtain ⟨j, q, l, l'⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p (p := p))).eventually
    (q.and ((tendsto_norm_zero.eventually_lt_const one_pos).and (tendsto_norm_zero.eventually_lt_const pos)))).exists
  obtain ⟨f, e⟩ := ev _ (pow_mem (natCast_mem E p) j) l
  have z : f a = 0 := h (B.ptOf f) (show Q (f X) from e ▸ q)
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := a), map_mul, mul_eq_zero_iff_left (by simp [e, hp.1.ne_zero]), a.divXPowOrder.eq_X_mul_shift_add_const,
    map_add, PowerSeries.C_eq_algebraMap, f.commutes, map_mul, e] at z
  refine l'.not_ge ((congrArg norm (eq_neg_of_add_eq_zero_right z)).trans_le ?_)
  rw [norm_neg, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ((B.ptOf f).le _)

variable (p) in
theorem exists_sq {r : ℝ≥0} (l : r < 1) : ∃ x : PadicAlgCl p, r < ‖x‖₊ ^ 2 ∧ ‖x‖₊ < 1 := by
  have one : ‖(p : PadicAlgCl p)‖₊ < 1 := norm_p
  obtain ⟨j, h⟩ := NNReal.exists_pow_lt_of_lt_one (nnnorm_pos.2 (NeZero.ne (p : PadicAlgCl p))) l
  have : j ≠ 0 := by rintro rfl; exact one.not_gt (by rwa [pow_zero] at h)
  obtain ⟨x, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (n := 2 * j) (by omega)
  rw [← e, nnnorm_pow] at h one
  exact ⟨x, lt_of_pow_lt_pow_left' j (by rwa [← pow_mul]), lt_of_pow_lt_pow_left' (2 * j) (by rwa [one_pow])⟩

theorem exists_family {G : Type} [Group G] [TopologicalSpace G] (B : Dom E) {x : B} (hx : ¬ IsUnit x) {c : G → Mat n (PadicAlgCl p)} {N : Mat n (PadicAlgCl p)} (h : IsLiftQ c)
    (z : N * N = 0) (hc : ∀ g i k, c g i k ∈ E) (hN : ∀ i k, N i k ∈ E) (le : ∀ g, EntriesNormLe₁₅ (N * c g - c g * N) 1 ∧ EntriesNormLe₁₅ (N * c g * N) 1) :
    ∃ ρ : G → Mat n B, IsLift ρ ∧ ∀ (b : B.Pt) g, (ρ g).map b.f = (1 + b.f x • N) * c g * (1 - b.f x • N) := by
  have := B.fd
  have := h.cont
  obtain ⟨r, l, e⟩ := h.int hc
  have hc (g) : c g ∈ E.toSubring.matrix := hc g
  have hN : N ∈ E.toSubring.matrix := hN
  obtain ⟨u, cu, eu⟩ := exists_continuous_integral_lift (E := E) (x := fun g => N * c g - c g * N) (by fun_prop) fun g i k => ⟨(sub_mem (mul_mem hN (hc g)) (mul_mem (hc g) hN) :) i k, (le g).1 i k⟩
  obtain ⟨v, cv, ev⟩ := exists_continuous_integral_lift (E := E) (x := fun g => N * c g * N) (by fun_prop) fun g i k => ⟨(mul_mem (mul_mem hN (hc g)) hN :) i k, (le g).2 i k⟩
  let ρ (g) : Mat n B := (r g).map (algebraMap _ B) - x • (x • (v g).map (algebraMap _ B) - (u g).map (algebraMap _ B))
  have map {R : Type} [CommRing R] (f : B →+* R) (a b : Mat n B) : (a - b).map f = a.map f - b.map f ∧ (x • a).map f = f x • a.map f := by constructor <;> ext <;> simp
  have key (b : B.Pt) (g) : (ρ g).map b.f = (1 + b.f x • N) * c g * (1 - b.f x • N) := by
    simp only [ρ, (map _ _ _).1, (map _ _ 0).2, map_const, e, eu, ev, add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
  have cx : IsCont B fun _ : G => x := isCont_self_iff.2 (by simp)
  refine ⟨ρ, ⟨fun _ _ => pt_ext fun b => ?_, (isCont_map l.cont _).sub (cx.smul ((cx.smul (isCont_map cv _)).sub (isCont_map cu _))), fun g => res_iff.2 ?_⟩, key⟩
  · simp only [Matrix.map_mul, key, h.mul, mul_assoc, ← mul_assoc (1 - b.f x • N) (1 + b.f x • N), mul_eq_one_comm.1 (sq_inv (N := b.f x • N) (by simp [z])), one_mul]
  · rw [(map _ _ _).1, (map _ _ 0).2, (residue_eq_zero_iff x).2 hx, zero_smul, sub_zero]; exact res_iff.1 (res_map _ (l.res g))

theorem exists_component {O O' A K : Type} [CommRing O] [CommRing O'] [CommRing A] [IsDomain A] [Field K] [Algebra O O'] [Algebra O A] [Algebra O K]
    [Module.Finite O O'] [Module.Flat O O'] (f : A →ₐ[O] K) (g : O' →ₐ[O] K) : ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (i : A →+* T) (j : O' →+* T) (h : T →+* K),
    Function.Injective i ∧ i.Finite ∧ (∀ a, j (algebraMap O _ a) = i (algebraMap O _ a)) ∧ (∀ a, h (i a) = f a) ∧ (∀ a, h (j a) = g a) ∧ ∀ t, t ∈ i.range ⊔ j.range := by
  let h := (Algebra.TensorProduct.productMap f g).toRingHom
  have := RingHom.ker_isPrime h
  obtain ⟨P, le, _, o⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal A)) (q := (RingHom.ker h).under A) (RingHom.ker h) bot_le
  refine ⟨_ ⧸ P, _, inferInstance, algebraMap A _, (Ideal.Quotient.mk P).comp Algebra.TensorProduct.includeRight.toRingHom, Ideal.Quotient.lift P h le,
    (injective_iff_map_eq_zero _).2 fun a z => o.1.ge (Ideal.Quotient.eq_zero_iff_mem.1 z :), RingHom.finite_algebraMap.2 inferInstance,
    fun a => congrArg (Ideal.Quotient.mk P) (AlgHom.commutes _ a), Algebra.TensorProduct.productMap_left_apply f g, Algebra.TensorProduct.productMap_right_apply f g,
    Ideal.Quotient.mk_surjective.forall.2 fun t => ?_⟩
  induction t with
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem a b
  | tmul a b =>
    rw [show a ⊗ₜ[O] b = a ⊗ₜ 1 * 1 ⊗ₜ b by simp, map_mul]
    exact mul_mem (SetLike.le_def.1 le_sup_left ⟨a, rfl⟩) (SetLike.le_def.1 le_sup_right ⟨b, rfl⟩)

theorem exists_local {A T S k : Type} [CommRing A] [CommRing T] [CommRing S] [IsLocalRing A] [IsLocalRing T] [IsLocalRing S] [IsDomain S] [Field k] [IsAlgClosed k] [Algebra k S]
    (i : A →+* T) (inj : Function.Injective i) (int : i.IsIntegral) (J : Subring T) (gen : ∀ t, t ∈ i.range ⊔ J)
    (alg : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (g : T →+* Ω), ∀ t ∈ J, IsIntegral k (g t)) (f : A →+* S) [IsLocalHom f] : ∃ g : T →+* S, IsLocalHom g ∧ ∀ a, g (i a) = f a := by
  obtain ⟨Ω, _, _, _, u, hu⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (u : S →ₐ[k] Ω), Function.Injective u :=
    ⟨AlgebraicClosure (FractionRing S), _, inferInstance, _, IsScalarTower.toAlgHom .., (algebraMap (FractionRing S) _).injective.comp (IsFractionRing.injective S _)⟩
  algebraize [i]
  obtain ⟨g, e : ∀ a, g (i a) = u (f a)⟩ := exists_extend (A := T) inj (u.toRingHom.comp f)
  have le : i.range ⊔ J ≤ u.range.toSubring.comap g := sup_le (fun _ ⟨a, h⟩ => h ▸ ⟨_, (e a).symm⟩) fun t m => by
    obtain ⟨c, h⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (alg Ω g t m)))
    exact ⟨_, (u.commutes c).trans h⟩
  obtain ⟨g, e⟩ : ∃ g : T →+* S, ∀ a, g (i a) = f a :=
    ⟨(AlgEquiv.ofInjective u hu).symm.toRingHom.comp (g.codRestrict u.range fun t => le (gen t)), fun a => ((AlgEquiv.ofInjective u hu).symm_apply_eq (x := ⟨g (i a), le (gen _)⟩)).2 (Subtype.ext (e a))⟩
  have : maximalIdeal T ≤ (maximalIdeal S).comap g := (CA.radical_map_maximalIdeal int).ge.trans <|
    (Ideal.IsPrime.radical_le_iff inferInstance).2 (Ideal.map_le_iff_le_comap.2 fun a m => by simpa [e] using m)
  exact ⟨g, ⟨fun _ => not_imp_not.1 (this ·)⟩, e⟩

theorem exists_enlarge {E' : PField p} [FiniteDimensional ℚ_[p] E'] (le : E ≤ E') (B : Dom E) (b : B.Pt) : ∃ (B' : Dom E') (i : B →+* B') (b' : B'.Pt),
    IsLocalHom i ∧ Function.Injective i ∧ (∀ a, b'.f (i a) = b.f a) ∧ (∀ a : IntegerSubring₂ E, i (algebraMap _ _ a) ∈ (algebraMap (IntegerSubring₂ E') B').range) ∧
    ∀ f : B →+* PowerSeries (AlgebraicClosure (ZMod p)), IsLocalHom f → ∃ g : B' →+* _, IsLocalHom g ∧ ∀ a, g (i a) = f a := by
  have := B.fd
  let u : IntegerSubring₂ E →+* IntegerSubring₂ E' := Subring.inclusion fun _ h => ⟨le h.1, h.2⟩
  let _ := u.toAlgebra
  have : Module.Finite (IntegerSubring₂ E) (IntegerSubring₂ E') := RingHom.Finite.of_comp_finite (f := zp E) (g := u) (finite_padicInt_integers E')
  have : Module.IsTorsionFree (IntegerSubring₂ E) (IntegerSubring₂ E') := Module.isTorsionFree_iff_algebraMap_injective.2 (Subring.inclusion_injective _)
  have : Module.Free (IntegerSubring₂ E) (IntegerSubring₂ E') := Module.free_of_finite_type_torsion_free'
  obtain ⟨T, _, _, i, j, h, inj, fin, c, hi, hj, gen⟩ := exists_component (O := IntegerSubring₂ E) ⟨b.f, b.lin⟩ ⟨(IntegerSubring₂ E').subtype, fun _ => rfl⟩
  have := CA.isCNL_of_finite_of_isDomain i fin
  have loc := fin.to_isIntegral.isLocalHom inj
  have := finite_res i fin
  have := (RingHom.charZero_iff inj).1 inferInstance
  have ker {Ω : Type} [Field Ω] (g : IntegerSubring₂ E' →+* Ω) (z : (p : Ω) = 0) : maximalIdeal _ ≤ RingHom.ker g :=
    (eq_maximalIdeal ((RingHom.ker_isPrime g).isMaximal ((Submodule.ne_bot_iff _).2 ⟨p, by simpa, NeZero.ne _⟩))).ge
  let _ := j.toAlgebra
  have : IsLocalHom (algebraMap (IntegerSubring₂ E') T) := ⟨fun a => not_imp_not.1 fun m => (residue_eq_zero_iff (j a)).1 <|
    ker ((residue T).comp j) (by simpa only [map_natCast] using (residue_eq_zero_iff _).2 (map_nonunit i p B.p_nonunit)) m⟩
  refine ⟨⟨T⟩, i, Dom.ptOf _ ⟨h, hj⟩, loc, inj, hi, fun a => ⟨_, c a⟩, fun f _ => exists_local (k := AlgebraicClosure (ZMod p)) i inj fin.to_isIntegral _ gen ?_ f⟩
  rintro Ω _ _ g _ ⟨a, rfl⟩
  have := charP_of_injective_algebraMap (algebraMap (AlgebraicClosure (ZMod p)) Ω).injective p
  have fin {F : Type} [Field F] [Finite F] (g : F →+* Ω) (a) : IsIntegral ℤ (g a) := map_isIntegral_int g (Algebra.IsIntegral.isIntegral a)
  exact (fin (F := ResidueField (IntegerSubring₂ E')) (Ideal.Quotient.lift _ (g.comp j) (ker _ (CharP.cast_eq_zero Ω p))) (residue _ a)).tower_top

end ArtinAllFields.EF.EveryFieldAutomorphy.DomainFamilyAlgebra
