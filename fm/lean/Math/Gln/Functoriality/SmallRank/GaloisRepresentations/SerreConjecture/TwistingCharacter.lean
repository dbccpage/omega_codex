import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.EvenCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalNorms
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.AnyResidueField
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CentralCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ConjugateSelfDualForm
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureUnrestricted
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsLocalRing
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.z
open TotallyRealModularity.G (ek)

lemma ex_f {V : Type} [CommGroup V] [IsCyclic V] [Finite V] (q : ℕ) [Fact q.Prime] (h : 2 * Nat.card V ∣ q - 1) :
    ∃ f : (ZMod q)ˣ →* V, Function.Surjective f ∧ f (-1) = 1 := by
  have pp : q.Prime := Fact.out
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  obtain ⟨b, hb⟩ := IsCyclic.exists_generator (α := V)
  have oa : orderOf a = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card, ZMod.card_units]
  have ob : orderOf b = Nat.card V := orderOf_eq_card_of_forall_mem_zpowers hb
  obtain ⟨c, hc⟩ := h
  have hdv : orderOf b ∣ orderOf a := by rw [oa, ob, hc]; exact ⟨2 * c, by ring⟩
  let f := monoidHomOfForallMemZpowers ha hdv
  have fa : f a = b := monoidHomOfForallMemZpowers_apply_gen ha hdv
  refine ⟨f, fun y => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hb y)
    exact ⟨a ^ n, by rw [map_zpow, fa]⟩
  · have p1 : 0 < q - 1 := by have := pp.two_le; omega
    set m := Nat.card V * c with hm
    have hc' : q - 1 = 2 * m := by rw [hc, hm]; ring
    have e2 : (a ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hc', ← oa, pow_orderOf_eq_one]
    have n1 : a ^ m ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
    have m1 : a ^ m = -1 := by
      have v := congrArg Units.val e2
      rw [Units.val_pow_eq_pow_val, Units.val_one, sq, mul_self_eq_one_iff] at v
      exact Units.ext (v.resolve_left fun e => n1 (Units.ext e))
    rw [← m1, map_pow, fa, hm, pow_mul, ← ob, pow_orderOf_eq_one, one_pow]

variable {p : ℕ} [Fact p.Prime]

lemma card_cop (V : Subgroup (kl p)ˣ) [Finite V] : ¬ p ∣ Nat.card V := fun h => by
  have pp : p.Prime := Fact.out
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
  have e : ((x : (kl p)ˣ) : kl p) ^ p = 1 := by
    have := pow_orderOf_eq_one x
    rw [hx] at this
    simpa using congrArg (fun y : V => (((y : (kl p)ˣ)) : kl p)) this
  have s : (((x : (kl p)ˣ) : kl p) - 1) ^ p = 0 := by
    rw [sub_pow_char, e, one_pow, sub_self]
  have x1 : x = 1 := Subtype.ext (Units.ext (by simpa [sub_eq_zero] using pow_eq_zero_iff pp.ne_zero |>.1 s))
  rw [x1, orderOf_one] at hx
  exact pp.ne_one hx.symm

theorem ex_psi (k : Fld) (fk : FiniteDimensional ℚ k) (v : G → (kl p)ˣ) (hv : IsOpenKernelHom (Gal k) v)
    (h8 : 8 < (Gal (cyc p)).relIndex (Gal k)) :
    ∃ (ψ : G →* (kl p)ˣ) (n : ℕ) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g ∈ Gal N, ψ g = 1) ∧ ¬ p ∣ n ∧ (∀ g, ψ g ^ n = 1) ∧
      (∀ g ∈ Gal k, v g ^ n = 1) ∧ (∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ψ c = 1) ∧
      ∃ g ∈ Gal k, v g * ψ g ^ 2 = 1 ∧ ∀ m : ℕ, 0 < m → m ≤ 4 → ek p g ^ m ≠ 1 := by
  have pp : p.Prime := Fact.out
  let hmv : Gal k →* (kl p)ˣ := MonoidHom.mk' (fun g => v g) fun a b => hv.1 _ a.2 _ b.2
  let V : Subgroup (kl p)ˣ := hmv.range
  have fq : Finite (Gal k ⧸ hmv.ker) := TotallyRealModularity.H.r.fin_q ((TotallyRealModularity.H.r.fz_nr hv).mono fun _ _ e _ => e)
  have fV : Finite V := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange hmv).toEquiv
  have cV : IsCyclic V := isCyclic_of_injective_ringHom ((Units.coeHom (kl p)).comp V.subtype)
    fun a b e => Subtype.ext (Units.ext e)
  have vV : ∀ g ∈ Gal k, v g ∈ V := fun g hg => ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨hw, Nv, fNv, hNv⟩ := hv
  have fX : FiniteDimensional ℚ ↥(k ⊔ Nv ⊔ cyc p) := fd_sup (fd_sup fk fNv) (AutomorphyLiftingStatement.fd_cyc pp.pos)
  obtain ⟨B, hB⟩ := ClassFieldsTheory.R.exists_bound_cyclotomic_linearly_disjoint (k ⊔ Nv ⊔ cyc p)
  have n0 : 0 < 2 * Nat.card V := by have := Nat.card_pos (α := V); omega
  obtain ⟨q, qp, Bq, qm⟩ := Nat.exists_prime_gt_modEq_one (k := 2 * Nat.card V) B n0.ne'
  have : Fact q.Prime := ⟨qp⟩
  have dv : 2 * Nat.card V ∣ q - 1 := (Nat.modEq_iff_dvd' qp.one_le).1 qm.symm
  obtain ⟨f, fs, f1⟩ := ex_f q dv
  let ψ : G →* (kl p)ˣ := V.subtype.comp (f.comp (ClassFieldsTheory.R.ep q))
  have ψV : ∀ g, ψ g ∈ V := fun g => (f (ClassFieldsTheory.R.ep q g)).2
  have pw : ∀ x ∈ V, x ^ Nat.card V = 1 := fun x hx => by
    have h := congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : V)))
    exact h
  have e : Gal (cyc p) = (modCyclotomicCharacter p).ker := Subgroup.ext fun g => by rw [EllipticTateModule.BigImagePersistence.mem_cyc, MonoidHom.mem_ker]
  have h8' : 8 < Nat.card ((Gal k).map (modCyclotomicCharacter p)) := by rwa [e, Subgroup.relIndex_ker] at h8
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := ((Gal k).map (modCyclotomicCharacter p) : Subgroup (ZMod p)ˣ))
  have oa : 8 < orderOf a := by rwa [orderOf_eq_card_of_forall_mem_zpowers ha]
  obtain ⟨h, hk, eh⟩ := a.2
  have ao : ∀ m : ℕ, modCyclotomicCharacter p h ^ m = 1 → 8 < m ∨ m = 0 := fun m hm => by
    have : a ^ m = 1 := Subtype.ext (by simpa [← eh] using hm)
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (oa.trans_le (Nat.le_of_dvd h0 (orderOf_dvd_of_pow_eq_one this)))
  have uV : (v h * ψ h ^ 2)⁻¹ ∈ V := inv_mem (mul_mem (vV h hk) (pow_mem (ψV h) 2))
  obtain ⟨t, ht⟩ := fs ⟨_, uV⟩
  obtain ⟨x, hx, ex⟩ := hB q qp Bq 1 t
  rw [inv_one, one_mul] at hx
  obtain ⟨hx1, xc⟩ := mem_Gal_sup.1 hx
  obtain ⟨xk, xN⟩ := mem_Gal_sup.1 hx1
  have ψx : ψ x = (v h * ψ h ^ 2)⁻¹ := by
    show ((f (ClassFieldsTheory.R.ep q x) : V) : (kl p)ˣ) = _
    rw [ex, ht]
  have vx : v x = 1 := hNv x ⟨xk, xN⟩
  have hh : h * h ∈ Gal k := mul_mem hk hk
  refine ⟨ψ, Nat.card V, cyc q, AutomorphyLiftingStatement.fd_cyc qp.pos, fun g hg => ?_, card_cop V, fun g => pw _ (ψV g), fun g hg => pw _ (vV g hg),
    fun c cc => ?_, h * h * x, mul_mem hh xk, ?_, fun m m0 m4 em => ?_⟩
  · show ((f (ClassFieldsTheory.R.ep q g) : V) : (kl p)ˣ) = 1
    rw [ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 hg, map_one]; rfl
  · show ((f (ClassFieldsTheory.R.ep q c) : V) : (kl p)ˣ) = 1
    rw [TotallyRealModularity.H.a.cyclotomic_complexConj_eq_neg_one cc, f1]; rfl
  · have e1 : ψ h * ψ h * (v h * ψ h ^ 2)⁻¹ = (v h)⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul, sq]
      exact (inv_mul_cancel_left _ _).symm
    rw [hw _ hh _ xk, hw _ hk _ hk, vx, map_mul, map_mul, ψx, e1, mul_one, inv_pow, sq, mul_inv_cancel]
  · have ku1 : (TotallyRealModularity.ResidualDeterminantField.ku (l := p) (h * h * x)) ^ m = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, TotallyRealModularity.ResidualDeterminantField.residualCyclotomicUnit_val, em, Units.val_one])
    have b1 : modCyclotomicCharacter p (h * h * x) ^ m = 1 := Units.map_injective (f := (PrimeFieldRepresentation.io p).toMonoidHom) (RingHom.injective _)
      (by rw [map_pow, map_one]; exact ku1)
    rw [map_mul, map_mul, modCyclotomicCharacter_one xc, mul_one, ← sq, ← pow_mul] at b1
    rcases ao _ b1 with c | c <;> omega
end TotallyRealModularity.H.z
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsLocalRing
open EllipticTateModule (IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField)
open Matrix.GeneralLinearGroup (map)
noncomputable section
namespace TotallyRealModularity.H.z
open TotallyRealModularity.G (ek LargeResidualData cT)
open TotallyRealModularity.Se TotallyRealModularity.H.a TotallyRealModularity.H.s
open HilbertGaloisRepresentation.ContragredientRepresentation (invTranspose₂ invTranspose_val₃)
section
variable {K : Type} [Field K]

lemma invTranspose_map {L : Type} [Field L] (f : K →+* L) (x : GL (Fin 2) K) : invTranspose₂ (map f x) = map f (invTranspose₂ x) := by
  ext1
  rw [invTranspose_val₃, ← map_inv]
  rfl

lemma fz_dual {H : Subgroup G} {r : Rep 2 K} (h : IsOpenKernelHom H r) : IsOpenKernelHom H fun g => invTranspose₂ (r g) := by
  obtain ⟨h1, N, fN, hN⟩ := h
  exact ⟨fun a ha b hb => by simp only [h1 a ha b hb, invTranspose_mul₄], N, fN, fun g hg => by simp only [hN g hg, invTranspose_one₂]⟩

lemma tri_dual (N : GL (Fin 2) K) (h : N.val 1 0 = 0) : N.val 0 0 ≠ 0 ∧ N.val 1 1 ≠ 0 ∧
    (swapMatrix₃ * invTranspose₂ N * swapMatrix₃⁻¹).val 1 0 = 0 ∧ (swapMatrix₃ * invTranspose₂ N * swapMatrix₃⁻¹).val 0 0 = (N.val 1 1)⁻¹ ∧
    (swapMatrix₃ * invTranspose₂ N * swapMatrix₃⁻¹).val 1 1 = (N.val 0 0)⁻¹ ∧
    (swapMatrix₃ * invTranspose₂ N * swapMatrix₃⁻¹).val 0 1 = -N.val 0 1 * ((N.val 0 0)⁻¹ * (N.val 1 1)⁻¹) := by
  have m : N.val * (N⁻¹).val = 1 := by simp
  have a := congrFun (congrFun m 0) 0
  have b := congrFun (congrFun m 0) 1
  have c := congrFun (congrFun m 1) 0
  have d := congrFun (congrFun m 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add, Matrix.one_apply] at a b c d
  simp only [Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte] at a b c d
  have d0 : N.val 1 1 ≠ 0 := left_ne_zero_of_mul_eq_one d
  have n10 : (N⁻¹).val 1 0 = 0 := (mul_eq_zero.1 c).resolve_left d0
  rw [n10, mul_zero, add_zero] at a
  have a0 : N.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one a
  have n00 : (N⁻¹).val 0 0 = (N.val 0 0)⁻¹ := eq_inv_of_mul_eq_one_right a
  have n11 : (N⁻¹).val 1 1 = (N.val 1 1)⁻¹ := eq_inv_of_mul_eq_one_right d
  have n01 : (N⁻¹).val 0 1 = -N.val 0 1 * ((N.val 0 0)⁻¹ * (N.val 1 1)⁻¹) := by
    rw [n11] at b
    apply mul_left_cancel₀ a0
    have e1 : N.val 0 0 * (-N.val 0 1 * ((N.val 0 0)⁻¹ * (N.val 1 1)⁻¹)) = -N.val 0 1 * (N.val 1 1)⁻¹ := by field_simp
    rw [e1]
    linear_combination b
  have E : ∀ i j, (swapMatrix₃ * invTranspose₂ N * swapMatrix₃⁻¹).val i j = ((!![0, 1; 1, 0] * ((N⁻¹).val)ᵀ * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)) i j :=
    fun _ _ => rfl
  generalize (N⁻¹).val = Ni at n10 n00 n11 n01 E
  refine ⟨a0, d0, ?_, ?_, ?_, ?_⟩ <;> rw [E] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, n10, n00, n11, n01]
end

variable {p : ℕ} [Fact p.Prime]

lemma notSteinberg_twist {H : Subgroup G} {q : Rep 2 (kl p)} (θ : G → (kl p)ˣ) (h : TotallyRealModularity.Q.NSt H q) : TotallyRealModularity.Q.NSt H (TensorProductLifting.tw q θ) := by
  intro X hX
  have e : ∀ g, (X * TensorProductLifting.tw q θ g * X⁻¹).val = ((θ g : (kl p)ˣ) : kl p) • (X * q g * X⁻¹).val := fun g => by
    have : X * TensorProductLifting.tw q θ g * X⁻¹ = TensorProductLifting.dg (fun _ => θ) g * (X * q g * X⁻¹) := by
      show X * (TensorProductLifting.dg _ g * q g) * X⁻¹ = _
      rw [← mul_assoc X, ← diagonal_const_comm θ g X]
      group
    rw [this]
    exact tw_val (fun _ => X * q g * X⁻¹) θ g
  have t0 : ∀ g, ((θ g : (kl p)ˣ) : kl p) ≠ 0 := fun g => (θ g).ne_zero
  obtain ⟨b, hb⟩ := h X fun g hg => by
    obtain ⟨a1, a2⟩ := hX g hg
    rw [e g] at a1 a2
    simp only [Matrix.smul_apply, smul_eq_mul] at a1 a2
    refine ⟨(mul_eq_zero.1 a1).resolve_left (t0 g), mul_left_cancel₀ (t0 g) ?_⟩
    rw [a2]
    ring
  exact ⟨b, fun g hg => by
    rw [e g]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hb g hg]
    ring⟩

theorem auxiliaryCharacterExistence_twist (lo : TotallyRealModularity.D.LargeImageCriterion) (h7 : 7 ≤ p) {k : Fld} (fk : FiniteDimensional ℚ k) {q : Rep 2 (kl p)} (fq : IsOpenKernelHom (Gal k) q)
    {θ : G → (kl p)ˣ} (fθ : IsOpenKernelHom (Gal k) θ) (Y : GL (Fin 2) (kl p))
    (hs : ∀ s : GL (Fin 2) (kl p), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (kl p))) →
      ∃ g ∈ Gal k, Y⁻¹ * q g * Y = s) : ∃ k₀ Y', LargeResidualData cT k (TensorProductLifting.tw q θ) k₀ Y' := by
  have z := tw_fz fq fθ
  obtain ⟨k₀, Y', h⟩ := lo p (Gal k) _ Y h7 z.1 (TotallyRealModularity.D.b.fin_im fk z) fun s h1 h3 => by
    obtain ⟨g, hg, e1, e2⟩ := ResidualTwistData.sl_lift (by omega) fq.1 fθ.1 Y hs s h1 h3
    refine ⟨g, hg, ?_⟩
    have e : TensorProductLifting.tw q θ g = q g := by
      show TensorProductLifting.dg _ g * q g = q g
      rw [diagonal_const_eq_one e1, one_mul]
    rw [e, e2]
  exact ⟨k₀, Y', z, h, fun _ _ => trivial⟩

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem full_dual (M : NumberFieldGaloisModel F k σ τ e) (r : Γ F →* GL (Fin 2) (kl p)) (Y : GL (Fin 2) (kl p))
    (hY : ∀ s : GL (Fin 2) (kl p), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (kl p))) → Y * s * Y⁻¹ ∈ r.range)
    (s : GL (Fin 2) (kl p)) (h1 : s.val.det = 1) (h2 : ∀ i j, s.val i j ∈ (⊥ : Subfield (kl p))) :
    ∃ g ∈ Gal k, (invTranspose₂ Y)⁻¹ * invTranspose₂ (r (e g)) * invTranspose₂ Y = s := by
  obtain ⟨s₀, rfl⟩ := ResidualTwistData.lift_gl (zmodCastToCharField p) s fun i j => ResidualTwistData.bot_range (h2 i j)
  have dT : (invTranspose₂ (map (zmodCastToCharField p) s₀)).val.det = 1 := by
    have := det_mul_det_invTranspose (map (zmodCastToCharField p) s₀)
    rwa [h1, one_mul] at this
  obtain ⟨γ, hγ⟩ := hY _ dT fun i j => by
    rw [invTranspose_map]
    exact ResidualTwistData.jz_mem_bot _
  refine ⟨Tm M γ, galoisTransport_mem M γ, ?_⟩
  rw [e_T M, hγ, invTranspose_mul₄, invTranspose_mul₄, invTranspose_inv₃, invTranspose_invTranspose₅]
  group

theorem ek_eq_natCast_of_action_on_rootsOfUnity (M : NumberFieldGaloisModel F k σ τ e) {g : G} (hg : g ∈ Gal k) {n : ℕ}
    (hn : ∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → (e g) ζ = ζ ^ n) : ek p g = (n : kl p) := by
  have a : (modCyclotomicCharacter p g : ZMod p) = (n : ZMod p) := modCyclotomicCharacter_eq₂ fun z hz => by
    apply τ.injective
    rw [← M.act g hg, hn _ (by rw [← map_pow, hz, map_one]), map_pow]
  have b : eb p g = (n : ZMod p) := a
  rw [← PrimeFieldRepresentation.io_eb_eq_ek, b, map_natCast]

theorem notSteinberg_dual (M : NumberFieldGaloisModel F k σ τ e) (r : Γ F →* GL (Fin 2) (kl p)) {P : Ideal Zb} (h : TotallyRealModularity.NotSt r (PulledBackClosureIdeal τ P)) :
    TotallyRealModularity.Q.NSt (loc k P) fun g => invTranspose₂ (r (e g)) := by
  intro X hX
  have c : ∀ γ : Γ F, (swapMatrix₃ * invTranspose₂ X) * r γ * (swapMatrix₃ * invTranspose₂ X)⁻¹ = swapMatrix₃ * invTranspose₂ (X * invTranspose₂ (r γ) * X⁻¹) * swapMatrix₃⁻¹ := fun γ => by
    rw [invTranspose_mul₄, invTranspose_mul₄, invTranspose_inv₃, invTranspose_invTranspose₅]
    group
  obtain ⟨b, hb⟩ := h (swapMatrix₃ * invTranspose₂ X) fun γ hγ => by
    have hg : Tm M γ ∈ loc k P := ⟨(dec_iff M γ P).1 hγ, galoisTransport_mem M γ⟩
    have a12 := hX _ hg
    simp only [e_T M] at a12
    obtain ⟨a1, a2⟩ := a12
    obtain ⟨a0, d0, t1, t2, t3, -⟩ := tri_dual _ a1
    rw [c γ]
    refine ⟨t1, fun n hn => ?_⟩
    have en := ek_eq_natCast_of_action_on_rootsOfUnity M (galoisTransport_mem M γ) (n := n) (by rw [e_T M]; exact hn)
    rw [t2, t3, ← en, a2]
    rw [a2] at a0
    have e0 := left_ne_zero_of_mul a0
    field_simp
  refine ⟨-b, fun g hg => ?_⟩
  have hd : e g • PulledBackClosureIdeal τ P = PulledBackClosureIdeal τ P := (dec_iff M (e g) P).2 (by rw [T_e M hg.2]; exact hg.1)
  have t := hb (e g) hd
  rw [c] at t
  obtain ⟨a0, d0, -, t2, t3, t4⟩ := tri_dual _ (hX g hg).1
  rw [t2, t3, t4] at t
  field_simp at t
  linear_combination -t
end
end TotallyRealModularity.H.z
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
open EllipticTateModule (IsOpenKernelHom)
open Matrix.GeneralLinearGroup (map)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.H.z
open TotallyRealModularity.G (ek IsAttachedUnitaryOfWeight IsAttachedToParallelWeightForm)
open TotallyRealModularity.Se
open HilbertGaloisRepresentation.ContragredientRepresentation (invTranspose₂ invTranspose_inv_val)
variable {l : ℕ} [Fact l.Prime]

lemma tr_gen (R : Rep 2 (Ol l)) (g : G) : (gen R g).val.trace = (((R g).val.trace : Ol l) : Ql l) := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  rfl

lemma hodgeTateWeights_two (j : Qb →+* Ql l) : PolarisedDeformation.eta l 2 j = {0, 1} := rfl

lemma teichmuller_pow_eq_one {u : (Ol l)ˣ} (a : TotallyRealModularity.FontaineLaffaille.h.Tm ((u : Ol l) : Ql l)) {n : ℕ} (e : residue (Ol l) (u : Ol l) ^ n = 1) : u ^ n = 1 := by
  refine TotallyRealModularity.H.r.teichmuller_eq_of_residue_eq (u := u ^ n) (v := 1) ?_ TotallyRealModularity.H.r.teichmuller_one (by simpa using e)
  obtain ⟨m, c, b⟩ := a
  exact ⟨m, c, by push_cast; rw [← pow_mul, mul_comm, pow_mul, b, one_pow]⟩

def invCyclotomicMulDet₂ (q : Rep 2 (kl l)) (g : G) : (kl l)ˣ := (TotallyRealModularity.ResidualDeterminantField.ku g * Matrix.GeneralLinearGroup.det (q g))⁻¹

lemma ek_mul_det_mul_vq_eq_one (q : Rep 2 (kl l)) (g : G) : ek l g * (q g).val.det * (invCyclotomicMulDet₂ q g : kl l) = 1 := by
  have := congrArg Units.val (mul_inv_cancel (TotallyRealModularity.ResidualDeterminantField.ku (l := l) g * Matrix.GeneralLinearGroup.det (q g)))
  rwa [Units.val_mul, Units.val_mul, TotallyRealModularity.ResidualDeterminantField.residualCyclotomicUnit_val] at this

lemma Fz_vq_of_Fz {k : Fld} {q : Rep 2 (kl l)} (h : IsOpenKernelHom (Gal k) q) : IsOpenKernelHom (Gal k) (invCyclotomicMulDet₂ q) := by
  obtain ⟨h1, N, fN, hN⟩ := h
  have pp : l.Prime := Fact.out
  have := AutomorphyLiftingStatement.fd_cyc pp.pos
  refine ⟨fun a ha b hb => ?_, N ⊔ cyc l, fd_sup fN this, fun g hg => ?_⟩
  · simp only [invCyclotomicMulDet₂, TotallyRealModularity.ResidualDeterminantField.ku, map_mul, h1 a ha b hb]
    rw [mul_mul_mul_comm, mul_inv]
  · obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg.2
    simp only [invCyclotomicMulDet₂, TotallyRealModularity.ResidualDeterminantField.ku, modCyclotomicCharacter_one g2, hN g ⟨hg.1, g1⟩, map_one, mul_one, inv_one]

theorem modular_of_attached {K : Fld} [NumberField K] [IsTotallyReal K] {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {π : Cusp K (Fin 2)}
    (h : IsAttachedUnitaryOfWeight ι 1 (PolarisedDeformation.eta l 2) R π) : IsAttachedToParallelWeightForm (F := K) 1 ι R := by
  obtain ⟨hU, hA, -, B, hB⟩ := h
  have ap : PolarisedDeformation.HasArithmeticProgressionWeights π 1 := fun φ => by
    let := φ.toAlgebra
    let φ' : Qb →ₐ[K] ℂ := IsAlgClosed.lift
    have e : (φ' : Qb →+* ℂ).comp (algebraMap K Qb) = φ := φ'.comp_algebraMap
    have t := hA (φ' : Qb →+* ℂ)
    rw [e, hodgeTateWeights_two] at t
    rw [t, TotallyRealModularity.H.s.archimedeanParameter_two_one]
    simp
    norm_num
  obtain ⟨ω, hω, sg⟩ := TotallyRealModularity.G.centralCharacterAtInfinity_holds 1 K π hU fun t => ⟨1, one_pos, by simp, ap t⟩
  refine ⟨π, ⟨hU, ap, ω, hω, fun x => ?_⟩, B, fun P hP o => ?_⟩
  · obtain ⟨x1, x2⟩ := x
    have : x2 = 1 := funext fun v => absurd v.2 (InfinitePlace.not_isComplex_iff_isReal.2 (IsTotallyReal.isReal _))
    subst this
    refine (sg x1).trans (Finset.prod_eq_one fun v _ => ?_)
    rw [show (1 : ℤ) + 1 = 2 from rfl]
    split_ifs <;> simp
  · have t := hB P hP o
    rwa [show AutomorphyLifting.E.hp π 1 P hP = TotallyRealModularity.hp2 π P hP from TotallyRealModularity.PrimeFieldRepresentation.hp_hp2 π P hP] at t

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem det_complexConj_eq_neg_one {A : Type} [Field A] (M : NumberFieldGaloisModel F k σ τ e) {r : Γ F →* GL (Fin 2) A} (od : TotOdd r) {c : G} (hk : c ∈ Gal k)
    (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : (r (e c)).val.det = -1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine od (φ.comp (τ.symm : AlgebraicClosure F →+* Qb)) (e c) ?_
  ext y
  obtain ⟨z, rfl⟩ := τ.surjective y
  have := M.act c hk z
  simp [ComplexEmbedding.conjugate, this, hφ]

theorem eig_int (M : NumberFieldGaloisModel F k σ τ e) {π : Cusp k (Fin 2)} {φ : GT.G F → ℂ}
    (hF : ∀ (v : Pl F) (u : Pl k), (∀ x, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal) →
      (π.loc u).Sph → IsSphericalHeckeEigenvector φ v ((√(q u) : ℝ) * (RamanujanSelberg.satR π u).sum))
    {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {B : Finset ℕ}
    (hB : ∀ P hP, Off B P → PolarisedDeformation.Sph π P ∧ PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π P hP)) :
    ∀ᶠ v : Pl F in cofinite, ∃ c : Ol l, IsSphericalHeckeEigenvector φ v (ι c) ∧ ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v,
      (c : Ql l) = (gen R (Tm M Φ.σ)⁻¹).val.trace := by
  let f : 𝓞 F ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv σ.symm
  have ev : ∀ᶠ u : Pl k in cofinite, ∀ p ∈ B, p.Prime → (p : 𝓞 k) ∉ u.asIdeal :=
    LocalLanglandsCorrespondence.pg.ev_of_off fun P hP o p hp pr m => o p hp pr (by
      have m' : (p : 𝓞 k) ∈ P.under (𝓞 k) := m
      rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at m')
  filter_upwards [(ArtinSatoTate.Tr.plE f).injective.tendsto_cofinite.eventually ev] with v hv
  set u : Pl k := ArtinSatoTate.Tr.plE f v with hu0
  have rel : ∀ x, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal := fun x => Iff.rfl
  have off : ∀ P : Ideal Zb, P.under (𝓞 k) = u.asIdeal → Off B P := fun P hu p hp pr m => hv p hp pr (by
    rw [← hu, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact m)
  have ov : (WeilDeligneTheory.ptV k u).P.under (𝓞 k) = u.asIdeal := (WeilDeligneTheory.ptV k u).ov
  have sph : (π.loc u).Sph := by
    obtain ⟨⟨hP, hs⟩, -⟩ := hB (WeilDeligneTheory.ptV k u).P (WeilDeligneTheory.ptV k u).max (off _ ov)
    rwa [HilbertGaloisRepresentation.ContragredientRepresentation.pt_v (L := k) _ hP ov] at hs
  have key : ∀ (P : Ideal Zb), P.under (𝓞 k) = u.asIdeal → P.IsMaximal → ∀ g, IsFrob k P g →
      ((√(q u) : ℝ) : ℂ) * (RamanujanSelberg.satR π u).sum = ι (gen R g⁻¹).val.trace := fun P hu hm g hg => by
    obtain ⟨-, -, fr⟩ := hB _ hm (off _ hu)
    have h0 := tr_hp (fr _ hg)
    rw [HilbertGaloisRepresentation.ContragredientRepresentation.pt_v _ hm hu, HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ _ hu] at h0
    exact h0
  have := (WeilDeligneTheory.ptV k u).max
  obtain ⟨g₀, h₀⟩ := exists_frob k (WeilDeligneTheory.ptV k u).P
  have k0 := key _ ov (WeilDeligneTheory.ptV k u).max g₀ h₀
  refine ⟨(R g₀⁻¹).val.trace, ?_, fun Φ => ?_⟩
  · rw [← tr_gen, ← k0]
    exact hF v u rel sph
  · have := Φ.prime
    have hq : (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P).IsPrime := Ideal.comap_isPrime _ _
    have hu := HilbertGaloisRepresentation.ContragredientRepresentation.under_Pm_eq σ.symm τ.symm (h_of M) (v' := u) rfl Φ.P Φ.lies
    have k1 := key _ hu (HilbertGaloisRepresentation.ContragredientRepresentation.isMaximal_of_under_eq _ hu) _ (HilbertGaloisRepresentation.ContragredientRepresentation.T_frob σ.symm τ.symm (h_of M) rfl Φ)
    rw [← tr_gen]
    exact ι.injective (k0.symm.trans k1)

theorem res_dual (M : NumberFieldGaloisModel F k σ τ e) (r : Γ F →* GL (Fin 2) (kl l)) {R : Rep 2 (Ol l)}
    (rd : ∀ g ∈ Gal k, red R g = invTranspose₂ (r (e g))) (γ : Γ F) :
    residue (Ol l) (R (Tm M γ)⁻¹).val.trace = (r γ).val.trace := by
  have hg := galoisTransport_mem M γ
  have hi : r (e (Tm M γ)⁻¹) = (r γ)⁻¹ := by
    have := EllipticTateModule.BigImagePersistence.hom_inv (hom_of M r) hg
    rwa [e_T M] at this
  have t1 : (red R (Tm M γ)⁻¹).val.trace = residue (Ol l) (R (Tm M γ)⁻¹).val.trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    rfl
  rw [← t1, rd _ (inv_mem hg), hi, TotallyRealModularity.Se.invTranspose_inv₃, invTranspose_inv_val, Matrix.trace_transpose]
end
end TotallyRealModularity.H.z
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsLocalRing
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.z
open TotallyRealModularity.G (ek LargeResidualData cT IsAttachedUnitaryOfWeight IsAttachedToParallelWeightForm PotCrystallineRegularWeightRep)
open TotallyRealModularity.H.a TotallyRealModularity.H.s
open TotallyRealModularity.Q (IsPrimeToLOrderCharacter eK eQ)
variable {p : ℕ} [Fact p.Prime]

lemma ek_eq_neg_one_of_Conj {c : G} (cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : ek p c = -1 := by
  have : eb p c = -1 := TotallyRealModularity.NebentypusTeichmullerLift.modCyclotomicCharacter_complexConj₂ cc
  rw [← PrimeFieldRepresentation.io_eb_eq_ek, this, map_neg, map_one]

lemma Fz_mul_of_commMonoid {A : Type} [CommMonoid A] {H : Subgroup G} {x y : G → A} (a : IsOpenKernelHom H x) (b : IsOpenKernelHom H y) : IsOpenKernelHom H fun g => x g * y g := by
  obtain ⟨h1, N, fN, hN⟩ := a
  obtain ⟨h2, N', fN', hN'⟩ := b
  refine ⟨fun s hs t ht => ?_, N ⊔ N', fd_sup fN fN', fun g hg => ?_⟩
  · simp only [h1 s hs t ht, h2 s hs t ht]
    exact mul_mul_mul_comm _ _ _ _
  · obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg.2
    simp only [hN g ⟨hg.1, g1⟩, hN' g ⟨hg.1, g2⟩, mul_one]

def LiftsTw (k : Fld) (q : Rep 2 (kl p)) : Prop := ∀ (w : G → (Ol p)ˣ) (θ : G → (kl p)ˣ) k₀ Y, LargeResidualData cT k (TensorProductLifting.tw q θ) k₀ Y →
  IsPrimeToLOrderCharacter (Gal k) w → (∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) → (∀ g ∈ Gal k, eK w g * (TensorProductLifting.tw q θ g).val.det = 1) →
  ∃ R : Rep 2 (Ol p), H.PotCrystallineAnyRamificationRep k R ∧ (∀ g ∈ Gal k, eQ w g * (gen R g).val.det = 1) ∧ ∀ g ∈ Gal k, red R g = TensorProductLifting.tw q θ g

theorem mod_dual {k : Fld} [NumberField k] [IsTotallyReal k] (tw : H.TwU) (lo : TotallyRealModularity.D.LargeImageCriterion) (ι : Ql p ≃+* ℂ) (h7 : 7 ≤ p)
    {q : Rep 2 (kl p)} (fq : IsOpenKernelHom (Gal k) q) (qc : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (q c).val.det = -1) (Y : GL (Fin 2) (kl p))
    (hs : ∀ s : GL (Fin 2) (kl p), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (kl p))) →
      ∃ g ∈ Gal k, Y⁻¹ * q g * Y = s)
    (h8 : 8 < (Gal (cyc p)).relIndex (Gal k))
    (hm : ∀ (R : Rep 2 (Ol p)) k₀ Y, LargeResidualData cT k (red R) k₀ Y → PotCrystallineRegularWeightRep 1 (PolarisedDeformation.eta p 2) k R →
      (∃ g ∈ Gal k, ek p g * (red R g).val.det = 1 ∧ ∀ m : ℕ, 0 < m → m ≤ 4 → ek p g ^ m ≠ 1) →
      ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin 2), IsAttachedUnitaryOfWeight ι 1 (PolarisedDeformation.eta p 2) R π)
    (hL : LiftsTw k q) : ∃ R : Rep 2 (Ol p), (∀ g ∈ Gal k, red R g = q g) ∧ IsAttachedToParallelWeightForm (F := k) 1 ι R := by
  have fd : FiniteDimensional ℚ k := inferInstance
  have tk : TR k := ⟨fd, inferInstance⟩
  obtain ⟨ψ, n, N, fN, hN, pn, ψn, vn, ψc, g₀, hg₀, vg₀, eg₀⟩ := ex_psi k fd (invCyclotomicMulDet₂ q) (Fz_vq_of_Fz fq) h8
  have fψ : IsOpenKernelHom (Gal k) fun g => ψ g := ⟨fun a _ b _ => map_mul ψ a b, N, fN, fun g hg => hN g hg.2⟩
  have fi : IsOpenKernelHom (Gal k) fun g => (ψ g)⁻¹ := ⟨fun a _ b _ => by simp only [map_mul, mul_inv], N, fN, fun g hg => by
    simp only [hN g hg.2, inv_one]⟩
  obtain ⟨k₀, Y', rs⟩ := auxiliaryCharacterExistence_twist lo h7 fd fq fi Y hs
  obtain ⟨θ, fθ, hθ⟩ := TotallyRealModularity.H.r.teich (D := Gal k) (α := fun g => ((ψ g : (kl p)ˣ) : kl p)) (fun g _ => (ψ g).ne_zero)
    (fz_map (Units.coeHom _) fψ)
  obtain ⟨w, fw, hw⟩ := TotallyRealModularity.H.r.teich (D := Gal k) (α := fun g => ((invCyclotomicMulDet₂ q g * ψ g ^ 2 : (kl p)ˣ) : kl p))
    (fun g _ => Units.ne_zero _) (fz_map (Units.coeHom _) (Fz_mul_of_commMonoid (Fz_vq_of_Fz fq) (fz_map (powMonoidHom 2) fψ)))
  have wn0 : ∀ g ∈ Gal k, w g ^ n = 1 := fun g hg => teichmuller_pow_eq_one (hw g hg).1 (by
    have : (invCyclotomicMulDet₂ q g * ψ g ^ 2) ^ n = 1 := by rw [mul_pow, vn g hg, one_mul, pow_right_comm, ψn, one_pow]
    rw [(hw g hg).2, ← Units.val_pow_eq_pow_val, this, Units.val_one])
  have tch : IsPrimeToLOrderCharacter (Gal k) w := ⟨fw, n, pn, wn0⟩
  have v1 : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (invCyclotomicMulDet₂ q c : kl p) = 1 := fun c hc cc => by
    have := ek_mul_det_mul_vq_eq_one q c
    rw [ek_eq_neg_one_of_Conj cc, qc c hc cc] at this
    simpa using this
  have ev : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1 := fun c hc cc => TotallyRealModularity.H.r.teichmuller_eq_of_residue_eq (hw c hc).1 TotallyRealModularity.H.r.teichmuller_one (by
    rw [(hw c hc).2, ψc c cc, one_pow, mul_one, v1 c hc cc]
    simp)
  have xi : ∀ g, ((ψ g : (kl p)ˣ) : kl p) * (((ψ g)⁻¹ : (kl p)ˣ) : kl p) = 1 := fun g => Units.mul_inv _
  have de : ∀ g ∈ Gal k, eK w g * (TensorProductLifting.tw q (fun g => (ψ g)⁻¹) g).val.det = 1 := fun g hg => by
    have h1 := ek_mul_det_mul_vq_eq_one q g
    have h2 := xi g
    rw [det_tw]
    show ek p g * residue (Ol p) (w g : Ol p) * _ = 1
    rw [(hw g hg).2, Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination (((ψ g : (kl p)ˣ) : kl p) * (((ψ g)⁻¹ : (kl p)ˣ) : kl p)) ^ 2 * h1 +
      (((ψ g : (kl p)ˣ) : kl p) * (((ψ g)⁻¹ : (kl p)ˣ) : kl p) + 1) * h2
  obtain ⟨R', tg, dR, hR⟩ := hL w _ k₀ Y' rs tch ev de
  have n0 : 0 < n := Nat.pos_of_ne_zero fun e => pn (e ▸ dvd_zero p)
  have wn : ∀ g ∈ Gal k, (((w g : Ol p) : Ql p)) ^ n = 1 := fun g hg => by
    have := congrArg (fun u : (Ol p)ˣ => ((u : Ol p) : Ql p)) (wn0 g hg)
    simpa using this
  have tE : PotCrystallineRegularWeightRep 1 (PolarisedDeformation.eta p 2) k R' := by
    refine ⟨tg.rep, tg.ae, fun c hc => ?_, ⟨n, n0, fun g hg => ?_⟩, fun j => ⟨0, 1, by norm_num, by norm_num, hodgeTateWeights_two j⟩, tg.pcr⟩
    · have cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c := hc
      have ck := PolarisedDeformation.hf.tr_conj tk cc
      have t := dR c ck
      have e1 : eQ w c = eps p c * (((w c : (Ol p)ˣ) : Ol p) : Ql p) := rfl
      rw [e1, ev c ck cc, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation cc] at t
      simp only [Units.val_one, OneMemClass.coe_one, mul_one] at t
      linear_combination -t
    · have t := dR g hg
      have e1 : (gen R' g).val.det * eps p g * (((w g : (Ol p)ˣ) : Ol p) : Ql p) = eQ w g * (gen R' g).val.det := by
        show _ = eps p g * (((w g : (Ol p)ˣ) : Ol p) : Ql p) * _
        ring
      calc ((gen R' g).val.det * eps p g ^ (1 : ℤ)) ^ n
          = ((gen R' g).val.det * eps p g) ^ n * (((w g : (Ol p)ˣ) : Ol p) : Ql p) ^ n := by rw [wn g hg, mul_one, zpow_one]
        _ = 1 := by rw [← mul_pow, e1, t, one_pow]
  have rs' := auxiliaryCharacterExistence_congr rs hR
  obtain ⟨π, at'⟩ := hm R' k₀ Y' rs' tE ⟨g₀, hg₀, by
    have h1 := ek_mul_det_mul_vq_eq_one q g₀
    have h2 := xi g₀
    have h3 := congrArg Units.val vg₀
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at h3
    rw [hR g₀ hg₀, det_tw]
    linear_combination -(ek p g₀ * (q g₀).val.det * (((ψ g₀)⁻¹ : (kl p)ˣ) : kl p) ^ 2) * h3 +
      (((ψ g₀ : (kl p)ˣ) : kl p) * (((ψ g₀)⁻¹ : (kl p)ˣ) : kl p)) ^ 2 * h1 +
      (((ψ g₀ : (kl p)ˣ) : kl p) * (((ψ g₀)⁻¹ : (kl p)ˣ) : kl p) + 1) * h2, eg₀⟩
  have th1 : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → θ c = 1 := fun c hc cc => TotallyRealModularity.H.r.teichmuller_eq_of_residue_eq (hθ c hc).1 TotallyRealModularity.H.r.teichmuller_one (by
    rw [(hθ c hc).2, ψc c cc]
    simp)
  refine ⟨TensorProductLifting.tw R' θ, fun g hg => ?_, tw p k ι R' θ tk tg.rep fθ th1 (modular_of_attached at')⟩
  refine Units.ext ?_
  have a : (red (TensorProductLifting.tw R' θ) g).val = residue (Ol p) (θ g : Ol p) • (red R' g).val := TotallyRealModularity.ResidualTwistData.map_tw (residue _) R' θ g
  rw [a, hR g hg, (hθ g hg).2, tw_val, smul_smul, xi g, one_smul]
end TotallyRealModularity.H.z
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter
open TotallyRealModularity.Se TotallyRealModularity.H.a TotallyRealModularity.H.s TotallyRealModularity.H.z
open HilbertGaloisRepresentation.ContragredientRepresentation (invTranspose₂)
noncomputable section
namespace TotallyRealModularity.Q

theorem serreOf : SerreOf := by
  intro lf fm0 lo _ tw ft i2 mx
  obtain ⟨C, fm⟩ := fm0
  refine ⟨max C 24, fun F _ _ _ p _ r ι hC h8 lg od ns => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have Cp : C < p := lt_of_le_of_lt (le_max_left _ _) hC
  have l24 : 24 < p := lt_of_le_of_lt (le_max_right _ _) hC
  have tk : TR k := ⟨fd, inferInstance⟩
  obtain ⟨lo1, Y₀, hY⟩ := lg
  have fq := fz_dual (TotallyRealModularity.Se.fz_of M r lo1)
  have qc : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (invTranspose₂ (r (e c))).val.det = -1 := fun c hc cc => by
    have := det_mul_det_invTranspose (r (e c))
    rw [det_complexConj_eq_neg_one M od hc cc] at this
    linear_combination -this
  obtain ⟨R, rd, π, wu, B, hB⟩ := mod_dual (k := k) tw lo ι (by omega) fq qc (invTranspose₂ Y₀)
    (fun s h1 h2 => full_dual M r Y₀ hY s h1 h2) (by rwa [← fin_rel M])
    (fun R k₀ Y a b c => fm p 1 k ι _ R k₀ Y Cp tk b a c)
    (fun w θ k₀ Y rs tch ev de => lf p w k (TensorProductLifting.tw _ θ) k₀ Y l24 tk rs tch ev de fun P hP hp =>
      notSteinberg_twist θ (notSteinberg_dual M r (ns _ (Ideal.comap_isMaximal_of_equiv _) (by rw [Ideal.mem_comap, map_natCast]; exact hp))))
  have w2 : QuaternionJacquetLanglands.IsWeightTwo π := (i2 k π wu.1).2 fun t => by
    rw [wu.2.1 t]
    exact archimedeanParameter_two_one
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  refine ⟨φ, hφ, (eig_int M hF hB).mono fun v ⟨c, hc, hΦ⟩ => ⟨c, hc, fun Φ => ?_⟩⟩
  have t := res_dual M r rd Φ.σ
  have e1 : c = (R (Tm M Φ.σ)⁻¹).val.trace := Subtype.ext ((hΦ Φ).trans (tr_gen _ _))
  rw [e1]
  exact t
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter
open TotallyRealModularity.Se TotallyRealModularity.H.a TotallyRealModularity.H.s TotallyRealModularity.H.z
open HilbertGaloisRepresentation.ContragredientRepresentation (invTranspose₂)
noncomputable section
namespace TotallyRealModularity.Q

theorem serreAllOf (lf : Lift2) (fm0 : G.FontaineMazurAnyRamification G.cT) (lo : D.LargeImageCriterion) (tw : H.TwU) (ft : SerreNebentypus.T.NebentypusFormOfModel) (i2 : WeightTwoIffInfinitesimalCharacter) (mx : NumberFieldModelExists) :
    SerreBarAll := by
  obtain ⟨C, fm⟩ := fm0
  refine ⟨max C 24, fun F _ _ _ p _ r ι hC h8 lg od => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have Cp : C < p := lt_of_le_of_lt (le_max_left _ _) hC
  have l24 : 24 < p := lt_of_le_of_lt (le_max_right _ _) hC
  have tk : TR k := ⟨fd, inferInstance⟩
  obtain ⟨lo1, Y₀, hY⟩ := lg
  have fq := fz_dual (TotallyRealModularity.Se.fz_of M r lo1)
  have qc : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (invTranspose₂ (r (e c))).val.det = -1 := fun c hc cc => by
    have := det_mul_det_invTranspose (r (e c))
    rw [det_complexConj_eq_neg_one M od hc cc] at this
    linear_combination -this
  obtain ⟨R, rd, π, wu, B, hB⟩ := mod_dual (k := k) tw lo ι (by omega) fq qc (invTranspose₂ Y₀)
    (fun s h1 h2 => full_dual M r Y₀ hY s h1 h2) (by rwa [← fin_rel M])
    (fun R k₀ Y a b c => fm p 1 k ι _ R k₀ Y Cp tk b a c)
    (fun w θ k₀ Y rs tch ev de => lf p w k (TensorProductLifting.tw _ θ) k₀ Y l24 tk rs tch ev de)
  have w2 : QuaternionJacquetLanglands.IsWeightTwo π := (i2 k π wu.1).2 fun t => by
    rw [wu.2.1 t]
    exact archimedeanParameter_two_one
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  refine ⟨φ, hφ, (eig_int M hF hB).mono fun v ⟨c, hc, hΦ⟩ => ⟨c, hc, fun Φ => ?_⟩⟩
  have t := res_dual M r rd Φ.σ
  have e1 : c = (R (Tm M Φ.σ)⁻¹).val.trace := Subtype.ext ((hΦ Φ).trans (tr_gen _ _))
  rw [e1]
  exact t
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter IsLocalRing
open TotallyRealModularity.Se TotallyRealModularity.Sm TotallyRealModularity.SerreFontaineMazurTraces TotallyRealModularity.NebentypusTeichmullerLift TotallyRealModularity.H.a TotallyRealModularity.H.s TotallyRealModularity.H.z
open EllipticTateModule (IsOpenKernelHom)
open HilbertGaloisRepresentation.ContragredientRepresentation (invTranspose₂)
noncomputable section
namespace TotallyRealModularity.H.qh
open TotallyRealModularity.G (ek LargeResidualData cT)
open TotallyRealModularity.Q (IsPrimeToLOrderCharacter eK)
variable {p : ℕ} [Fact p.Prime]

lemma ord_fz {k : Fld} {v : G → (kl p)ˣ} (hv : IsOpenKernelHom (Gal k) v) : ∃ n, ¬ p ∣ n ∧ ∀ g ∈ Gal k, v g ^ n = 1 := by
  let hmv : Gal k →* (kl p)ˣ := MonoidHom.mk' (fun g => v g) fun a b => hv.1 _ a.2 _ b.2
  let V : Subgroup (kl p)ˣ := hmv.range
  have fq : Finite (Gal k ⧸ hmv.ker) := TotallyRealModularity.H.r.fin_q ((TotallyRealModularity.H.r.fz_nr hv).mono fun _ _ e _ => e)
  have fV : Finite V := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange hmv).toEquiv
  refine ⟨Nat.card V, card_cop V, fun g hg => ?_⟩
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨v g, ⟨g, hg⟩, rfl⟩ : V)))

theorem ex_w {k : Fld} {q : Rep 2 (kl p)} (fq : IsOpenKernelHom (Gal k) q) (qc : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (q c).val.det = -1) :
    ∃ w : G → (Ol p)ˣ, IsPrimeToLOrderCharacter (Gal k) w ∧ (∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) ∧ ∀ g ∈ Gal k, eK w g * (q g).val.det = 1 := by
  obtain ⟨n, pn, vn⟩ := ord_fz (Fz_vq_of_Fz fq)
  obtain ⟨w, fw, hw⟩ := TotallyRealModularity.H.r.teich (D := Gal k) (α := fun g => ((invCyclotomicMulDet₂ q g : (kl p)ˣ) : kl p))
    (fun g _ => Units.ne_zero _) (fz_map (Units.coeHom _) (Fz_vq_of_Fz fq))
  refine ⟨w, ⟨fw, n, pn, fun g hg => teichmuller_pow_eq_one (hw g hg).1 ?_⟩, fun c hc cc => TotallyRealModularity.H.r.teichmuller_eq_of_residue_eq (hw c hc).1 TotallyRealModularity.H.r.teichmuller_one ?_,
    fun g hg => ?_⟩
  · rw [(hw g hg).2, ← Units.val_pow_eq_pow_val, vn g hg, Units.val_one]
  · have := ek_mul_det_mul_vq_eq_one q c
    rw [ek_eq_neg_one_of_Conj cc, qc c hc cc] at this
    rw [(hw c hc).2]
    simpa using this
  · have h1 := ek_mul_det_mul_vq_eq_one q g
    show ek p g * residue (Ol p) (w g : Ol p) * _ = 1
    rw [(hw g hg).2]
    linear_combination h1

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem tame_dual (M : NumberFieldGaloisModel F k σ τ e) {r : Γ F →* GL (Fin 2) (kl p)} {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P)
    (h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ v.asIdeal → TotallyRealModularity.IsTameInertiaOrNormPlusMinusOne r v) :
    TotallyRealModularity.Q.InertiaPrimeToLOrNormSqOne k P fun g => invTranspose₂ (r (e g)) := by
  have hu : P.under (𝓞 k) = (pl k P hP).asIdeal := rfl
  set v := ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) (pl k P hP) with hv
  have lies := pulledBackClosureIdeal_liesOver M (τ := τ) hu
  have hpv : (p : 𝓞 F) ∉ v.asIdeal := fun c => hp (by
    rw [lies.over, Ideal.under_def, Ideal.mem_comap, map_natCast, Ideal.mem_comap, map_natCast] at c
    exact c)
  rcases h v hpv with ⟨n, hn, H⟩ | H
  · refine Or.inl ⟨n, hn, fun g hg => ?_⟩
    rw [← TotallyRealModularity.H.s.invTranspose_pow, H _ inferInstance lies _ (inert_e M hg.2 hg.1), TotallyRealModularity.H.s.invTranspose_one₂]
  · refine Or.inr ?_
    rw [HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ P hu, ← ArtinSatoTate.Tr.absNorm_comap (RingOfIntegers.mapRingEquiv σ) (pl k P hP).asIdeal]
    exact H
end
end TotallyRealModularity.H.qh
namespace TotallyRealModularity.Q
open TotallyRealModularity.H.qh

theorem serreAnyOf : SerreAnyOf := by
  intro lf fm lo _ _ ft i2 mx F _ _ _ p _ r ι l24 lg od ta
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have tk : TR k := ⟨fd, inferInstance⟩
  obtain ⟨lo1, Y₀, hY⟩ := lg
  have fq := fz_dual (TotallyRealModularity.Se.fz_of M r lo1)
  have qc : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (invTranspose₂ (r (e c))).val.det = -1 := fun c hc cc => by
    have := det_mul_det_invTranspose (r (e c))
    rw [det_complexConj_eq_neg_one M od hc cc] at this
    linear_combination -this
  obtain ⟨k₀, Y, hL⟩ := lo p (Gal k) _ (invTranspose₂ Y₀) (by omega) fq.1 (TotallyRealModularity.D.b.fin_im fd fq) (full_dual M r Y₀ hY)
  have rs : G.LargeResidualData G.cT k (fun g => invTranspose₂ (r (e g))) k₀ Y := ⟨fq, hL, fun _ _ => trivial⟩
  obtain ⟨w, tch, ev, de⟩ := ex_w fq qc
  obtain ⟨R, tg, -, rd⟩ := lf p w k _ k₀ Y l24 tk rs tch ev de fun P hP hp => tame_dual M hP hp fun v hv =>
    ta v hv
  have pp : p.Prime := Fact.out
  obtain ⟨π, wu, B, hB⟩ := fm p 1 0 k ι R k₀ Y l24 tk odd_one (fun c => pp.one_lt.ne' (Nat.dvd_one.1 c)) (by norm_num) tg
    (auxiliaryCharacterExistence_congr rs rd)
  have w2 : QuaternionJacquetLanglands.IsWeightTwo π := (i2 k π wu.1).2 fun t => by
    rw [wu.2.1 t]
    exact archimedeanParameter_two_one
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  refine ⟨φ, hφ, (eig_int M hF hB).mono fun v ⟨c, hc, hΦ⟩ => ⟨c, hc, fun Φ => ?_⟩⟩
  have t := res_dual M r rd Φ.σ
  have e1 : c = (R (Tm M Φ.σ)⁻¹).val.trace := Subtype.ext ((hΦ Φ).trans (tr_gen _ _))
  rw [e1]
  exact t
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsLocalRing
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.DualIrreducibility
open TotallyRealModularity.G (ek IsAttachedUnitaryOfWeight IsAttachedToParallelWeightForm PotCrystallineRegularWeightRep)
open TotallyRealModularity.H.a TotallyRealModularity.H.s TotallyRealModularity.H.z
open TotallyRealModularity.Q (IsPrimeToLOrderCharacter eK eQ)
open TotallyRealModularity.Se
open HilbertGaloisRepresentation.ContragredientRepresentation (invTranspose₂ invTranspose_val₃)
variable {p : ℕ} [Fact p.Prime]

lemma ord_cop {k : Fld} {v : G → (kl p)ˣ} (hv : IsOpenKernelHom (Gal k) v) : ∃ n : ℕ, ¬ p ∣ n ∧ ∀ g ∈ Gal k, v g ^ n = 1 := by
  let hmv : Gal k →* (kl p)ˣ := MonoidHom.mk' (fun g => v g) fun a b => hv.1 _ a.2 _ b.2
  let V : Subgroup (kl p)ˣ := hmv.range
  have fq : Finite (Gal k ⧸ hmv.ker) := TotallyRealModularity.H.r.fin_q ((TotallyRealModularity.H.r.fz_nr hv).mono fun _ _ e _ => e)
  have fV : Finite V := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange hmv).toEquiv
  refine ⟨Nat.card V, card_cop V, fun g hg => ?_⟩
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨v g, ⟨⟨g, hg⟩, rfl⟩⟩ : V)))

lemma line_of {K : Type} [Field K] {A : Matrix (Fin 2) (Fin 2) K} {u : Fin 2 → K} (u0 : u ≠ 0)
    (h : u 0 * (A *ᵥ u) 1 = u 1 * (A *ᵥ u) 0) : ∃ c : K, A *ᵥ u = c • u := by
  by_cases a : u 0 = 0
  · have b : u 1 ≠ 0 := fun b => u0 (funext fun i => by fin_cases i <;> simp [a, b])
    rw [a, zero_mul] at h
    have z : (A *ᵥ u) 0 = 0 := (mul_eq_zero.1 h.symm).resolve_left b
    refine ⟨(A *ᵥ u) 1 / u 1, funext fun i => ?_⟩
    fin_cases i
    · simp [a, z]
    · simp [b]
  · refine ⟨(A *ᵥ u) 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [a]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

lemma wedge_dual {K : Type} [Field K] (x : GL (Fin 2) K) {v : Fin 2 → K}
    (h : v 0 * ((invTranspose₂ x).val *ᵥ v) 1 = v 1 * ((invTranspose₂ x).val *ᵥ v) 0) :
    (![v 1, -v 0] : Fin 2 → K) 0 * (x.val *ᵥ ![v 1, -v 0]) 1 =
      (![v 1, -v 0] : Fin 2 → K) 1 * (x.val *ᵥ ![v 1, -v 0]) 0 := by
  have d0 : x.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero
  have e : (invTranspose₂ x).val = (x.val.det)⁻¹ • !![x.val 1 1, -x.val 1 0; -x.val 0 1, x.val 0 0] := by
    rw [invTranspose_val₃, Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
      Matrix.transpose_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [e] at h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  simp at h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp
  field_simp at h
  linear_combination h

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem irr_dual (M : NumberFieldGaloisModel F k σ τ e) (r : Γ F →* GL (Fin 2) (kl p))
    (ns : ∀ v : Fin 2 → kl p, v ≠ 0 → ∃ γ : Γ F, (∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → γ ζ = ζ) ∧
      ∀ c : kl p, (r γ).val *ᵥ v ≠ c • v) :
    Irr (Gal k ⊓ Gal (cyc p)) fun g => invTranspose₂ (r (e g)) := by
  by_contra hc
  obtain ⟨v, v0, hv⟩ := TotallyRealModularity.H.r.eig hc
  have u0 : (![v 1, -v 0] : Fin 2 → kl p) ≠ 0 := fun h => v0 (funext fun i => by
    have a := congrFun h 0
    have b := congrFun h 1
    simp at a b
    fin_cases i <;> simp [a, b])
  obtain ⟨γ, h1, h2⟩ := ns _ u0
  have hg := galoisTransport_mem M γ
  have hc' : Tm M γ ∈ Gal (cyc p) := by
    rw [EllipticTateModule.BigImagePersistence.mem_cyc]
    have a : (modCyclotomicCharacter p (Tm M γ) : ZMod p) = ((1 : ℕ) : ZMod p) := modCyclotomicCharacter_eq₂ fun z hz => by
      apply τ.injective
      rw [← M.act _ hg, e_T M, h1 _ (by rw [← map_pow, hz, map_one]), pow_one]
    exact Units.ext (by simpa using a)
  have w := hv _ ⟨hg, hc'⟩
  rw [e_T M] at w
  obtain ⟨c, hc2⟩ := line_of u0 (wedge_dual _ w)
  exact h2 c hc2
end

theorem mod_lift {k : Fld} [NumberField k] [IsTotallyReal k] (lf : ResiduallyIrreducible.GlobalLiftOddIrreducible) (ι : Ql p ≃+* ℂ) (h24 : 24 < p)
    {q : Rep 2 (kl p)} (fq : IsOpenKernelHom (Gal k) q) (qc : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (q c).val.det = -1)
    (ir : Irr (Gal k ⊓ Gal (cyc p)) q)
    (hm : ∀ R : Rep 2 (Ol p), PotCrystallineRegularWeightRep 1 (PolarisedDeformation.eta p 2) k R → Irr (Gal k ⊓ Gal (cyc p)) (red R) →
      ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin 2), IsAttachedUnitaryOfWeight ι 1 (PolarisedDeformation.eta p 2) R π) :
    ∃ R : Rep 2 (Ol p), (∀ g ∈ Gal k, red R g = q g) ∧ IsAttachedToParallelWeightForm (F := k) 1 ι R := by
  have fd : FiniteDimensional ℚ k := inferInstance
  have tk : TR k := ⟨fd, inferInstance⟩
  obtain ⟨w, fw, hw⟩ := TotallyRealModularity.H.r.teich (D := Gal k) (α := fun g => (invCyclotomicMulDet₂ q g : kl p)) (fun g _ => Units.ne_zero _)
    (fz_map (Units.coeHom _) (Fz_vq_of_Fz fq))
  obtain ⟨n, pn, vn⟩ := ord_cop (Fz_vq_of_Fz fq)
  have wn0 : ∀ g ∈ Gal k, w g ^ n = 1 := fun g hg => teichmuller_pow_eq_one (hw g hg).1 (by
    rw [(hw g hg).2, ← Units.val_pow_eq_pow_val, vn g hg, Units.val_one])
  have tch : IsPrimeToLOrderCharacter (Gal k) w := ⟨fw, n, pn, wn0⟩
  have v1 : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (invCyclotomicMulDet₂ q c : kl p) = 1 := fun c hc cc => by
    have := ek_mul_det_mul_vq_eq_one q c
    rw [ek_eq_neg_one_of_Conj cc, qc c hc cc] at this
    simpa using this
  have ev : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1 := fun c hc cc => TotallyRealModularity.H.r.teichmuller_eq_of_residue_eq (hw c hc).1 TotallyRealModularity.H.r.teichmuller_one (by
    rw [(hw c hc).2, v1 c hc cc]
    simp)
  have de : ∀ g ∈ Gal k, eK w g * (q g).val.det = 1 := fun g hg => by
    have h1 := ek_mul_det_mul_vq_eq_one q g
    show ek p g * residue (Ol p) (w g : Ol p) * _ = 1
    rw [(hw g hg).2]
    linear_combination h1
  have od : ResiduallyIrreducible.IsOddCyclotomicIrreducible k q := ⟨fq, fun c cc => qc c (PolarisedDeformation.hf.tr_conj tk cc) cc, ir⟩
  obtain ⟨R, tg, dR, hR⟩ := lf p w k q h24 tk od tch ev de
  have n0 : 0 < n := Nat.pos_of_ne_zero fun e => pn (e ▸ dvd_zero p)
  have wn : ∀ g ∈ Gal k, (((w g : Ol p) : Ql p)) ^ n = 1 := fun g hg => by
    have := congrArg (fun u : (Ol p)ˣ => ((u : Ol p) : Ql p)) (wn0 g hg)
    simpa using this
  have tE : PotCrystallineRegularWeightRep 1 (PolarisedDeformation.eta p 2) k R := by
    refine ⟨tg.rep, tg.ae, fun c hc => ?_, ⟨n, n0, fun g hg => ?_⟩, fun j => ⟨0, 1, by norm_num, by norm_num, hodgeTateWeights_two j⟩, tg.pcr⟩
    · have cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c := hc
      have ck := PolarisedDeformation.hf.tr_conj tk cc
      have t := dR c ck
      have e1 : eQ w c = eps p c * (((w c : (Ol p)ˣ) : Ol p) : Ql p) := rfl
      rw [e1, ev c ck cc, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation cc] at t
      simp only [Units.val_one, OneMemClass.coe_one, mul_one] at t
      linear_combination -t
    · have t := dR g hg
      have e1 : (gen R g).val.det * eps p g * (((w g : (Ol p)ˣ) : Ol p) : Ql p) = eQ w g * (gen R g).val.det := by
        show _ = eps p g * (((w g : (Ol p)ˣ) : Ol p) : Ql p) * _
        ring
      calc ((gen R g).val.det * eps p g ^ (1 : ℤ)) ^ n
          = ((gen R g).val.det * eps p g) ^ n * (((w g : (Ol p)ˣ) : Ol p) : Ql p) ^ n := by rw [wn g hg, mul_one, zpow_one]
        _ = 1 := by rw [← mul_pow, e1, t, one_pow]
  obtain ⟨π, at'⟩ := hm R tE fun V hV => ir V fun g hg u hu => by
    have := hV g hg u hu
    rwa [hR g hg.1] at this
  exact ⟨R, hR, modular_of_attached at'⟩
end TotallyRealModularity.DualIrreducibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter
open TotallyRealModularity.Se TotallyRealModularity.H.a TotallyRealModularity.H.s TotallyRealModularity.H.z
open HilbertGaloisRepresentation.ContragredientRepresentation (invTranspose₂)
noncomputable section
namespace TotallyRealModularity

theorem serreIOf : ResiduallyIrreducible.SerreIOf := by
  intro lf fm0 ft i2 mx
  obtain ⟨C, fm⟩ := fm0
  refine ⟨max C 24, fun F _ _ _ p _ r ι hC h4 lo od ns => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have Cp : C < p := lt_of_le_of_lt (le_max_left _ _) hC
  have l24 : 24 < p := lt_of_le_of_lt (le_max_right _ _) hC
  have tk : TR k := ⟨fd, inferInstance⟩
  have fq := fz_dual (TotallyRealModularity.Se.fz_of M r lo)
  have qc : ∀ c ∈ Gal k, PolarisedDeformation.GreenbergWilesCohomology.Conj c → (invTranspose₂ (r (e c))).val.det = -1 := fun c hc cc => by
    have := det_mul_det_invTranspose (r (e c))
    rw [det_complexConj_eq_neg_one M od hc cc] at this
    linear_combination -this
  obtain ⟨R, rd, π, wu, B, hB⟩ := DualIrreducibility.mod_lift (k := k) lf ι l24 fq qc (DualIrreducibility.irr_dual M r ns)
    (fun R a b => fm p 1 k ι _ R Cp tk a (by rwa [← fin_rel M]) b)
  have w2 : QuaternionJacquetLanglands.IsWeightTwo π := (i2 k π wu.1).2 fun t => by
    rw [wu.2.1 t]
    exact archimedeanParameter_two_one
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  refine ⟨φ, hφ, (eig_int M hF hB).mono fun v ⟨c, hc, hΦ⟩ => ⟨c, hc, fun Φ => ?_⟩⟩
  have t := res_dual M r rd Φ.σ
  have e1 : c = (R (Tm M Φ.σ)⁻¹).val.trace := Subtype.ext ((hΦ Φ).trans (tr_gen _ _))
  rw [e1]
  exact t
end TotallyRealModularity
end
end
