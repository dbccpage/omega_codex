import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PrimeField
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugationTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CrystallineInertia
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open TotallyRealModularity.SerreNebentypus (IsTeichmullerCharacter)
open TotallyRealModularity.NebentypusTeichmullerLift (tc teichmullerLift_pow_sub_one um_tc_eq_self teichmullerLift_eq_of_pow_eq_one teichmullerLift_mul teichmullerLift_one)
noncomputable section
namespace TotallyRealModularity.H.a

lemma ex_f (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (h : 2 * (l - 1) ∣ p - 1) :
    ∃ f : (ZMod p)ˣ →* (ZMod l)ˣ, Function.Surjective f ∧ f (-1) = 1 := by
  have pp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨b, hb⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  have oa : orderOf a = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card, ZMod.card_units]
  have ob : orderOf b = l - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hb, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨c, hc⟩ := h
  have hdv : orderOf b ∣ orderOf a := by rw [oa, ob, hc]; exact ⟨2 * c, by ring⟩
  let f := monoidHomOfForallMemZpowers ha hdv
  have fa : f a = b := monoidHomOfForallMemZpowers_apply_gen ha hdv
  refine ⟨f, fun y => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hb y)
    exact ⟨a ^ n, by rw [map_zpow, fa]⟩
  · have p1 : 0 < p - 1 := by have := pp.two_le; omega
    set m := (l - 1) * c with hm
    have hc' : p - 1 = 2 * m := by rw [hc, hm]; ring
    have e2 : (a ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hc', ← oa, pow_orderOf_eq_one]
    have n1 : a ^ m ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
    have m1 : a ^ m = -1 := by
      have v := congrArg Units.val e2
      rw [Units.val_pow_eq_pow_val, Units.val_one, sq, mul_self_eq_one_iff] at v
      exact Units.ext (v.resolve_left fun e => n1 (Units.ext e))
    rw [← m1, map_pow, fa, pow_mul, ← ob, pow_orderOf_eq_one, one_pow]

lemma card_sq {l : ℕ} [Fact l.Prime] (S T : Subgroup (ZMod l)ˣ) (h : ∀ x ∈ S, x ^ 2 ∈ T) (h8 : 8 < Nat.card S) :
    4 < Nat.card T := by
  let f : S →* S := powMonoidHom 2
  have c1 := IsCyclic.card_powMonoidHom_range S 2
  have c2 : Nat.card f.range ≤ Nat.card T := Nat.card_le_card_of_injective
    (fun x : f.range => (⟨x.1.1, by obtain ⟨⟨y, hy⟩, e⟩ := x.2; rw [← e]; exact h y hy⟩ : T))
    fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : T => z.1) e))
  have c3 : Nat.gcd (Nat.card S) 2 = 1 ∨ Nat.gcd (Nat.card S) 2 = 2 :=
    (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_right _ _)
  have c4 : Nat.card f.range = Nat.card S / Nat.gcd (Nat.card S) 2 := c1
  rcases c3 with c3 | c3
  · rw [c3] at c4; omega
  · have : 2 ∣ Nat.card S := c3 ▸ Nat.gcd_dvd_left _ _
    rw [c3] at c4; omega

lemma rel_card {l : ℕ} [Fact l.Prime] (H : Subgroup G) : (Gal (cyc l)).relIndex H = Nat.card (H.map (ClassFieldsTheory.R.ep l)) := by
  have : Gal (cyc l) = (ClassFieldsTheory.R.ep l).ker := by
    ext g; rw [MonoidHom.mem_ker, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff]
  rw [this, Subgroup.relIndex_ker]

lemma cyclotomic_complexConj_eq_neg_one {p : ℕ} [Fact p.Prime] {c : G} (h : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : ClassFieldsTheory.R.ep p c = -1 := by
  have pp : p.Prime := Fact.out
  obtain ⟨φ, hφ⟩ := h
  have z := ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity p
  have e : c (ClassFieldsTheory.R.ze p) = ClassFieldsTheory.R.ze p ^ (p - 1) := by
    apply φ.injective
    rw [hφ, map_pow]
    have u : φ (ClassFieldsTheory.R.ze p) ^ p = 1 := by rw [← map_pow, z.pow_eq_one, map_one]
    have n1 : ‖φ (ClassFieldsTheory.R.ze p)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one u pp.ne_zero
    have : (starRingEnd ℂ) (φ (ClassFieldsTheory.R.ze p)) * φ (ClassFieldsTheory.R.ze p) = 1 := by
      rw [Complex.conj_mul', n1]; simp
    have v : φ (ClassFieldsTheory.R.ze p) ^ (p - 1) * φ (ClassFieldsTheory.R.ze p) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel pp.one_le, u]
    exact mul_right_cancel₀ ((map_ne_zero φ).2 (z.ne_zero pp.ne_zero)) (this.trans v.symm)
  refine Units.ext ?_
  rw [ClassFieldsTheory.R.modCyclotomicChar_eq_of_apply_eq_pow e, Units.val_neg, Units.val_one, Nat.cast_sub pp.one_le]
  simp

theorem psiEx' : PsiEx := by
  intro l _ w F h2 tF tw ev h8
  have lp : l.Prime := Fact.out
  have fF := tF.1
  obtain ⟨hw, Nw, fNw, hNw⟩ := tw.fz
  have fX : FiniteDimensional ℚ ↥(F ⊔ Nw ⊔ cyc l) := fd_sup (fd_sup fF fNw) (AutomorphyLiftingStatement.fd_cyc lp.pos)
  obtain ⟨B, hB⟩ := ClassFieldsTheory.R.exists_bound_cyclotomic_linearly_disjoint (F ⊔ Nw ⊔ cyc l)
  obtain ⟨p, pp, Bp, pm⟩ := Nat.exists_prime_gt_modEq_one (k := 2 * (l - 1)) B (by have := lp.two_le; omega)
  have : Fact p.Prime := ⟨pp⟩
  have dv : 2 * (l - 1) ∣ p - 1 := (Nat.modEq_iff_dvd' pp.one_le).1 pm.symm
  obtain ⟨f, fs, f1⟩ := ex_f l p dv
  let ψ : G → ℤ_[l]ˣ := fun g => tc (f (ClassFieldsTheory.R.ep p g))
  have ψm : ∀ a b, ψ (a * b) = ψ a * ψ b := fun a b => by
    simp only [ψ, map_mul, teichmullerLift_mul]
  have ψo : ∀ g, ψ g ^ (l - 1) = 1 := fun g => teichmullerLift_pow_sub_one _
  have tψ : IsTeichmullerCharacter (Gal F) ψ := ⟨⟨fun a _ b _ => ψm a b, cyc p, AutomorphyLiftingStatement.fd_cyc pp.pos, fun g hg => by
    simp only [ψ, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 hg.2, map_one, teichmullerLift_one]⟩, fun g _ => ψo g⟩
  have eψ : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ψ c = 1 := fun c cc => by
    simp only [ψ, cyclotomic_complexConj_eq_neg_one cc, f1, teichmullerLift_one]
  let v : G → ℤ_[l]ˣ := fun g => w g * ψ g ^ 2
  have vm : ∀ a ∈ Gal F, ∀ b ∈ Gal F, v (a * b) = v a * v b := fun a ha b hb => by
    simp only [v, hw a ha b hb, ψm, mul_pow]
    exact mul_mul_mul_comm _ _ _ _
  have tv : IsTeichmullerCharacter (Gal F) v := ⟨⟨vm, Nw ⊔ cyc p, fd_sup fNw (AutomorphyLiftingStatement.fd_cyc pp.pos), fun g hg => by
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg.2
    simp only [v, hNw g ⟨hg.1, g1⟩, ψ, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 g2, map_one, teichmullerLift_one, one_pow, mul_one]⟩, fun g hg => by
    rw [show v g = w g * ψ g ^ 2 from rfl, mul_pow, tw.ord g hg, one_mul, pow_right_comm, ψo g, one_pow]⟩
  obtain ⟨N, sN, tN, mN⟩ := TotallyRealModularity.H.g.fw0 tF tv fun c hc cc => by simp only [v, ev c hc cc, eψ c cc, one_pow, mul_one]
  refine ⟨ψ, N, tψ, fun c _ cc => eψ c cc, tN, sN, fun g hg => ((mN g).1 hg).2, ?_⟩
  rw [rel_card] at h8 ⊢
  refine card_sq _ _ ?_ h8
  rintro _ ⟨g, hg, rfl⟩
  have vo := tv.ord g hg
  obtain ⟨t, ht⟩ := fs (EllipticTateModule.um l (v g)⁻¹)
  obtain ⟨x, hx, ex⟩ := hB p pp Bp 1 t
  rw [inv_one, one_mul] at hx
  obtain ⟨hx1, xc⟩ := mem_Gal_sup.1 hx
  obtain ⟨xF, xN⟩ := mem_Gal_sup.1 hx1
  have ψx : ψ x = (v g)⁻¹ := by
    show tc (f (ClassFieldsTheory.R.ep p x)) = _
    rw [ex, ht]
    exact teichmullerLift_eq_of_pow_eq_one (by rw [inv_pow, vo, inv_one]) rfl
  have vx : v x = ((v g)⁻¹) ^ 2 := by
    show w x * ψ x ^ 2 = _
    rw [hNw x ⟨xF, xN⟩, one_mul, ψx]
  have gg : g * g ∈ Gal F := mul_mem hg hg
  refine ⟨g * g * x, (mN _).2 ⟨mul_mem gg xF, ?_⟩, ?_⟩
  · rw [vm _ gg _ xF, vm _ hg _ hg, vx, inv_pow, ← sq, mul_inv_cancel]
  · rw [map_mul, map_mul, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 xc, mul_one, sq]
end TotallyRealModularity.H.a
end
end
section
open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.a
section
variable {p : ℕ} [Fact p.Prime]

lemma rel_orbit (k : Fld) {z : Qb} (hz : IsPrimitiveRoot z p) :
    (Gal (cyc p)).relIndex (Gal k) = Nat.card (MulAction.orbit (Gal k) z) := by
  have hst : MulAction.stabilizer (Gal k) z = (Gal (cyc p)).subgroupOf (Gal k) := by
    ext g
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, mem_Gal_cyc]
    constructor
    · intro h y hy
      obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hy
      rw [map_pow]
      exact congrArg (· ^ i) h
    · intro h
      exact h z hz.pow_eq_one
  rw [Subgroup.relIndex, ← hst, MulAction.index_stabilizer, Nat.card_coe_set_eq]

variable {F : Type} [Field F] [NumberField F]

lemma orbit_min (ζ : AlgebraicClosure F) :
    Nat.card (MulAction.orbit (Γ F) ζ) = (minpoly F ζ).natDegree := by
  have ia : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have e : MulAction.orbit (Γ F) ζ = (minpoly F ζ).rootSet (AlgebraicClosure F) := by
    ext x
    rw [← isConjRoot_iff_mem_minpoly_rootSet ia, isConjRoot_iff_exists_algEquiv]
    constructor
    · rintro ⟨γ, rfl⟩; exact ⟨γ⁻¹, inv_smul_smul γ ζ⟩
    · rintro ⟨γ, h⟩; exact ⟨γ⁻¹, by show γ⁻¹ • ζ = x; rw [← h]; exact inv_smul_smul γ x⟩
  rw [e, Nat.card_eq_fintype_card]
  exact Polynomial.card_rootSet_eq_natDegree (minpoly.irreducible ia).separable (IsAlgClosed.splits _)

lemma fin_min {ζ : AlgebraicClosure F} (h : IsPrimitiveRoot ζ p) :
    Module.finrank F (CyclotomicField p F) = (minpoly F ζ).natDegree := by
  have := h.intermediateField_adjoin_isCyclotomicExtension F
  rw [(IsCyclotomicExtension.algEquiv {p} F (CyclotomicField p F) (IntermediateField.adjoin F {ζ})).toLinearEquiv.finrank_eq]
  exact IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ)

theorem fin_rel {k : Fld} {σ : k ≃+* F} {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F} [NumberField k] (M : NumberFieldGaloisModel F k σ τ e) :
    Module.finrank F (CyclotomicField p F) = (Gal (cyc p)).relIndex (Gal k) := by
  have hz := ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity p
  have hζ : IsPrimitiveRoot (τ (ClassFieldsTheory.R.ze p)) p := hz.map_of_injective τ.injective
  have o : MulAction.orbit (Γ F) (τ (ClassFieldsTheory.R.ze p)) = τ '' MulAction.orbit (Gal k) (ClassFieldsTheory.R.ze p) := by
    ext x
    constructor
    · rintro ⟨γ, rfl⟩
      refine ⟨(TotallyRealModularity.Se.Tm M γ) (ClassFieldsTheory.R.ze p), ⟨⟨_, TotallyRealModularity.Se.galoisTransport_mem M γ⟩, rfl⟩, ?_⟩
      have := M.act _ (TotallyRealModularity.Se.galoisTransport_mem M γ) (ClassFieldsTheory.R.ze p)
      rw [TotallyRealModularity.Se.e_T M] at this
      exact this.symm
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨e g, M.act _ g.2 _⟩
  rw [fin_min hζ, ← orbit_min, o, Nat.card_image_of_injective τ.injective, rel_orbit k hz]
end
section
variable {A : Type} [CommRing A]

lemma diagonal_const_comm (θ : G → Aˣ) (g : G) (x : GL (Fin 2) A) : TensorProductLifting.dg (fun _ => θ) g * x = x * TensorProductLifting.dg (fun _ => θ) g := by
  refine Units.ext ?_
  ext i j
  simp [TensorProductLifting.dg, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

lemma diagonal_const_mul {θ : G → Aˣ} {a b : G} (h : θ (a * b) = θ a * θ b) :
    TensorProductLifting.dg (fun _ : Fin 2 => θ) (a * b) = TensorProductLifting.dg (fun _ => θ) a * TensorProductLifting.dg (fun _ => θ) b := by
  refine Units.ext ?_
  ext i j
  simp [TensorProductLifting.dg, h, Matrix.diagonal_apply]

lemma diagonal_const_eq_one {θ : G → Aˣ} {g : G} (h : θ g = 1) : TensorProductLifting.dg (fun _ : Fin 2 => θ) g = 1 := by
  refine Units.ext ?_
  ext i j
  simp [TensorProductLifting.dg, h, Matrix.one_apply]

lemma tw_mul {r : Rep 2 A} {θ : G → Aˣ} {a b : G} (h : θ (a * b) = θ a * θ b) (hr : r (a * b) = r a * r b) :
    TensorProductLifting.tw r θ (a * b) = TensorProductLifting.tw r θ a * TensorProductLifting.tw r θ b := by
  show TensorProductLifting.dg _ (a * b) * r (a * b) = (TensorProductLifting.dg _ a * r a) * (TensorProductLifting.dg _ b * r b)
  rw [diagonal_const_mul h, hr, mul_assoc, mul_assoc, ← mul_assoc (r a), ← diagonal_const_comm θ b (r a), mul_assoc]

lemma tw_fz {H : Subgroup G} {r : Rep 2 A} {θ : G → Aˣ} (hr : IsOpenKernelHom H r) (hθ : IsOpenKernelHom H θ) : IsOpenKernelHom H (TensorProductLifting.tw r θ) := by
  obtain ⟨h1, N, fN, hN⟩ := hr
  obtain ⟨h2, N', fN', hN'⟩ := hθ
  refine ⟨fun a ha b hb => tw_mul (h2 a ha b hb) (h1 a ha b hb), N ⊔ N', fd_sup fN fN', fun g hg => ?_⟩
  obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg.2
  show TensorProductLifting.dg _ g * r g = 1
  rw [diagonal_const_eq_one (hN' g ⟨hg.1, g2⟩), hN g ⟨hg.1, g1⟩, one_mul]

lemma tw_val (r : Rep 2 A) (θ : G → Aˣ) (g : G) : (TensorProductLifting.tw r θ g).val = (θ g : A) • (r g).val := by
  ext i j
  simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul]

lemma tw_inv (r : Rep 2 A) (θ : G → Aˣ) (g : G) :
    ((TensorProductLifting.tw r θ g)⁻¹).val = (((θ g)⁻¹ : Aˣ) : A) • ((r g)⁻¹).val := by
  have : (TensorProductLifting.tw r θ g)⁻¹ = (r g)⁻¹ * (TensorProductLifting.dg (fun _ => θ) g)⁻¹ := mul_inv_rev _ _
  rw [this, Units.val_mul]
  show ((r g)⁻¹).val * Matrix.diagonal (fun _ => (((θ g)⁻¹ : Aˣ) : A)) = _
  ext i j
  simp [Matrix.mul_diagonal, mul_comm]

lemma det_tw (r : Rep 2 A) (θ : G → Aˣ) (g : G) : (TensorProductLifting.tw r θ g).val.det = (θ g : A) ^ 2 * (r g).val.det := by
  rw [tw_val, Matrix.det_smul]; simp

lemma fz_map {B C : Type} [Monoid B] [Monoid C] {H : Subgroup G} {x : G → B} (f : B →* C) (h : IsOpenKernelHom H x) :
    IsOpenKernelHom H fun g => f (x g) := by
  obtain ⟨h1, N, fN, hN⟩ := h
  exact ⟨fun a ha b hb => by simp only [h1 a ha b hb, map_mul], N, fN, fun g hg => by simp only [hN g hg, map_one]⟩
end

lemma cm_c {Q : Type} [Group Q] {c d a b : Q} (hc : ∀ z, c * z = z * c) (hd : ∀ z, d * z = z * d) :
    ⁅c * a, d * b⁆ = ⁅a, b⁆ := by
  have hc' : ∀ z, c⁻¹ * z = z * c⁻¹ := fun z => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc z, mul_assoc, mul_inv_cancel, mul_one]
  have hd' : ∀ z, d⁻¹ * z = z * d⁻¹ := fun z => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hd z, mul_assoc, mul_inv_cancel, mul_one]
  simp only [commutatorElement_def, mul_inv_rev]
  have e1 : c * a * (d * b) * (a⁻¹ * c⁻¹) = a * (d * b) * a⁻¹ := by
    rw [← hc' a⁻¹, mul_assoc c a, hc (a * (d * b))]; group
  have e2 : a * (d * b) * a⁻¹ = d * (a * b * a⁻¹) := by
    rw [← mul_assoc a, ← hd a]; group
  rw [e1, e2, ← hd' b⁻¹, hd (a * b * a⁻¹)]; group

section
variable {p : ℕ} [Fact p.Prime]

lemma full_tw {H : Subgroup G} {r : Rep 2 (ZMod p)} {θ : G → (ZMod p)ˣ} (h5 : 5 ≤ p) (hr : IsHom H r) (hθ : IsHom H θ)
    (full : ∀ s : GL (Fin 2) (ZMod p), s.val.det = 1 → ∃ g ∈ H, r g = s) (s : GL (Fin 2) (ZMod p)) (hs : s.val.det = 1) :
    ∃ g ∈ H, TensorProductLifting.tw r θ g = s := by
  let f : H →* GL (Fin 2) (ZMod p) := MonoidHom.mk' (fun g => TensorProductLifting.tw r θ g) fun a b => tw_mul (hθ a a.2 b b.2) (hr a a.2 b b.2)
  have le : ⁅TotallyRealModularity.SLTwoPerfect.Sg p, TotallyRealModularity.SLTwoPerfect.Sg p⁆ ≤ f.range := Subgroup.commutator_le.2 fun a ha b hb => by
    obtain ⟨x, hx, rfl⟩ := full a (TotallyRealModularity.SLTwoPerfect.mem_SL2Subgroup.1 ha)
    obtain ⟨y, hy, rfl⟩ := full b (TotallyRealModularity.SLTwoPerfect.mem_SL2Subgroup.1 hb)
    refine ⟨⁅(⟨x, hx⟩ : H), ⟨y, hy⟩⁆, ?_⟩
    rw [map_commutatorElement]
    exact cm_c (diagonal_const_comm θ x) (diagonal_const_comm θ y)
  obtain ⟨g, e⟩ := le (TotallyRealModularity.SLTwoPerfect.perf h5 (TotallyRealModularity.SLTwoPerfect.mem_SL2Subgroup.2 hs))
  exact ⟨g, g.2, e⟩

lemma det_mul_det_invTranspose {K : Type} [Field K] (x : GL (Fin 2) K) : x.val.det * (HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ x).val.det = 1 := by
  rw [HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose_val₃, Matrix.det_transpose, ← Matrix.det_mul]
  simp

lemma teichmullerCharacter_mul_sq {H : Subgroup G} {w ψ : G → ℤ_[p]ˣ} (a : TotallyRealModularity.SerreNebentypus.IsTeichmullerCharacter H w) (b : TotallyRealModularity.SerreNebentypus.IsTeichmullerCharacter H ψ) :
    TotallyRealModularity.SerreNebentypus.IsTeichmullerCharacter H fun g => w g * ψ g ^ 2 := by
  obtain ⟨h1, N, fN, hN⟩ := a.fz
  obtain ⟨h2, N', fN', hN'⟩ := b.fz
  refine ⟨⟨fun x hx y hy => ?_, N ⊔ N', fd_sup fN fN', fun g hg => ?_⟩, fun g hg => ?_⟩
  · simp only [h1 x hx y hy, h2 x hx y hy, mul_pow]
    exact mul_mul_mul_comm _ _ _ _
  · obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg.2
    simp only [hN g ⟨hg.1, g1⟩, hN' g ⟨hg.1, g2⟩, one_pow, mul_one]
  · rw [mul_pow, a.ord g hg, one_mul, pow_right_comm, b.ord g hg, one_pow]

lemma openKernel_invTranspose {H : Subgroup G} {r : Rep 2 (ZMod p)} (h : IsOpenKernelHom H r) : IsOpenKernelHom H fun g => HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ (r g) := by
  obtain ⟨h1, N, fN, hN⟩ := h
  exact ⟨fun a ha b hb => by simp only [h1 a ha b hb, TotallyRealModularity.Se.invTranspose_mul₄], N, fN, fun g hg => by
    simp only [hN g hg, TotallyRealModularity.H.s.invTranspose_one₂]⟩
end
end TotallyRealModularity.H.a
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter IsLocalRing
open EllipticTateModule (IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField)
open TotallyRealModularity.G (LargeResidualData entriesInPrimeField)
noncomputable section
namespace TotallyRealModularity.H
open TotallyRealModularity.Se TotallyRealModularity.Sm TotallyRealModularity.SerreFontaineMazurTraces TotallyRealModularity.NebentypusTeichmullerLift TotallyRealModularity.H.s TotallyRealModularity.H.a
theorem psiEx : PsiEx := psiEx'

lemma smul_map_transpose_inv_smul {A B : Type} [CommRing A] [CommRing B] (i : A →+* B) (c : Aˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    i c • (((((c⁻¹ : Aˣ) : A) • M)ᵀ).map i) = Mᵀ.map i := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply, smul_eq_mul, map_mul]
  rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem serreAllOf : SerreAllOf := by
  intro lf fm0 tw pe ft i2 mx
  obtain ⟨C, fm⟩ := fm0
  refine ⟨max C 6, fun F _ _ _ p _ r ι hC h8 lg od => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have Cp : C < p := lt_of_le_of_lt (le_max_left _ _) hC
  have l6 : 6 < p := lt_of_le_of_lt (le_max_right _ _) hC
  have tk : TR k := ⟨fd, inferInstance⟩
  have res := wt_res M lg
  have tch : SerreNebentypus.IsTeichmullerCharacter (Gal k) (wt r e) := ⟨wt_fz M (fz_of M r lg.1), fun _ _ => teichmullerLift_pow_sub_one _⟩
  have ev : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → wt r e c = 1 := fun _ hk hc => wt_one (det_conj M od hk hc)
  obtain ⟨ψ, N, tψ, eψ, tN, sN, wN, h4⟩ := pe p (wt r e) k (by omega) tk tch ev (by rw [← fin_rel M]; exact h8)
  let θb : G → (ZMod p)ˣ := fun g => EllipticTateModule.um p (ψ g)
  let θ : G → (Ol p)ˣ := fun g => Units.map (EllipticTateModule.zO p).toMonoidHom (ψ g)
  have θbF : IsOpenKernelHom (Gal k) θb := fz_map (EllipticTateModule.um p) tψ.fz
  have θF : IsOpenKernelHom (Gal k) θ := fz_map (Units.map (EllipticTateModule.zO p).toMonoidHom) tψ.fz
  let r₂ : Rep 2 (ZMod p) := TensorProductLifting.tw (fun g => r (e g)) θb
  have r₂F : IsOpenKernelHom (Gal k) r₂ := tw_fz res.fz θbF
  have rs := Rs_dl_of_Fz_of_det_one_surjective (zmodCastToCharField p) r₂F (full_tw (by omega) res.fz.1 θbF.1 res.full)
  let s : Rep 2 (ZMod p) := fun g => HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ (r₂ g)
  have det₂ : ∀ g ∈ Gal k, SerreNebentypus.eZ (fun g => wt r e g * ψ g ^ 2) g * (s g).val.det = 1 := fun g hg => by
    have a : SerreNebentypus.eZ (fun g => wt r e g * ψ g ^ 2) g = (r₂ g).val.det := by
      rw [det_tw, res.det g hg]
      show TotallyRealModularity.eb p g * PadicInt.toZMod ((wt r e g * ψ g ^ 2 : ℤ_[p]ˣ) : ℤ_[p]) =
        (PadicInt.toZMod (ψ g : ℤ_[p])) ^ 2 * (TotallyRealModularity.eb p g * PadicInt.toZMod (wt r e g : ℤ_[p]))
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
      ring
    rw [a]
    exact det_mul_det_invTranspose _
  obtain ⟨R, tg, dR, hR⟩ := lf p (fun g => wt r e g * ψ g ^ 2) k (zmodCastToCharField p) s ⊥ l6 tk (openKernel_invTranspose r₂F)
    (auxiliaryCharacterExistence_congr rs fun g _ => (dual_eq_map_invTranspose _ _ g).symm) (teichmullerCharacter_mul_sq tch tψ)
    (fun c hc cc => by simp only [ev c hc cc, eψ c hc cc, one_pow, mul_one]) det₂
  have kN : Gal N ≤ Gal k := Gal_anti sN.1
  have mod := fm p k N ι R ⊥ 1 Cp tk tN sN h4 (fun g hg => by
    have := dR g (kN hg)
    rwa [eQ_one (wN g hg)] at this) tg (auxiliaryCharacterExistence_congr rs fun g hg => (hR g hg).trans (dual_eq_map_invTranspose _ _ g).symm)
  obtain ⟨π, wu, B, hB⟩ := tw p k ι R θ tk tg.rep θF (fun c hc cc => by
    simp only [θ, eψ c hc cc, map_one]) mod
  have w2 : QuaternionJacquetLanglands.IsWeightTwo π := (i2 k π wu.1).2 fun t => by
    rw [wu.2.1 t]
    exact archimedeanParameter_two_one
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  have dual : DualRed (Gal k) (TensorProductLifting.tw R θ) (fun g => r (e g)) := ⟨zmodCastToCharField p, 1, fun g hg => by
    rw [inv_one, Units.val_one, one_mul, mul_one]
    have a : (red (TensorProductLifting.tw R θ) g).val = residue (Ol p) (θ g : Ol p) • (red R g).val := TotallyRealModularity.ResidualTwistData.map_tw (residue _) R θ g
    have b : residue (Ol p) (θ g : Ol p) = zmodCastToCharField p (θb g : ZMod p) := TotallyRealModularity.CrystallineReductionInertia.residue_zO_eq_toZMod (zmodCastToCharField p) _
    rw [a, hR g hg, b]
    show _ • ((HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ (r₂ g)).val.map (zmodCastToCharField p)) = _
    rw [HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose_val₃, tw_inv]
    exact smul_map_transpose_inv_smul _ _ _⟩
  refine ⟨φ, hφ, (eig_of M hF hB).mono fun v ⟨c, hc, hΦ⟩ => ⟨c, hc, fun Φ => ?_⟩⟩
  have := res_tr dual (hom_of M r) (galoisTransport_mem M Φ.σ)
  rw [e_T M] at this
  rw [hΦ Φ, RingEquiv.symm_apply_apply]
  exact this
end TotallyRealModularity.H
end
end
