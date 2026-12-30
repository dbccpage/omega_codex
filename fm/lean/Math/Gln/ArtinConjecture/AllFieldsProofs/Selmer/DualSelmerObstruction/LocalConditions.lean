import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.AdjointModule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]

theorem chartLin_add (A : Mat n R) (η a b : Fin (n + 1) → R) (x y : Mat n R) :
    chartLin A η (a + b) (x + y) = chartLin A η a x + chartLin A η b y := by
  simp only [chartLin, Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul, smul_add]; abel

theorem chartLin_neg (A : Mat n R) (η a : Fin (n + 1) → R) (x : Mat n R) :
    chartLin A η (-a) (-x) = -chartLin A η a x := by
  simp only [chartLin, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, Matrix.mul_neg, Matrix.neg_mul, smul_neg]; abel

theorem chartLin_zero (A : Mat n R) (η : Fin (n + 1) → R) : chartLin A η 0 0 = 0 := by
  simp [chartLin]

def pr (hN : IsUnit ((n + 1 : ℕ) : R)) : Mat n R →+ M0 n R where
  toFun M := ⟨M - ((↑hN.unit⁻¹ : R) * M.trace) • (1 : Mat n R), by
    rw [mem_M0, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm,
      ← mul_assoc, IsUnit.mul_val_inv, one_mul, sub_self]⟩
  map_zero' := by ext; simp
  map_add' a b := by ext i k; simp [Matrix.trace_add, mul_add, add_smul]; ring

variable [IsLocalRing R] in
theorem x_one {x : F.G → Mat n R} (h : IsLift x) : x 1 = 1 := by
  have hm := h.mul 1 1
  rw [mul_one] at hm
  have hmap : (x 1).map (IsLocalRing.residue R) = 1 := by
    ext i k
    have h0 : IsLocalRing.residue R ((x 1 - 1) i k) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 (h.res 1 i k))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    rw [Matrix.map_apply, h0]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  have hdet : IsLocalRing.residue R (x 1).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one]
  have hu : IsUnit (x 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [hdet]; exact one_ne_zero)
  exact (hu.mul_left_cancel (by rw [mul_one]; exact hm)).symm

abbrev traceZeroAdjointRep [IsLocalRing R] {x : F.G → Mat n R} (h : IsLift x) : Representation ℤ F.G (M0 n R) := adRep x h.mul (x_one h)

abbrev dualTraceZeroAdjointRep [IsLocalRing R] (p : ℕ) {x : F.G → Mat n R} (h : IsLift x) : Representation ℤ F.G (M0D p n R) := dualRep p x h.mul (x_one h)

abbrev evB (p n : ℕ) (R : Type) [CommRing R] : M0 n R →+ M0D p n R →+ ZMod p := AddMonoidHom.eval

abbrev LevelPrime (S : F.Lev) : Type := {v : F.Prime // v ∈ S.primes}

def pl {S : F.Lev} (i : LevelPrime S) : Place p := i.1.place

def tameRel (x : F.G → Mat n R) (ηv : Fin (n + 1) → R) (v : F.Prime) (X : F.G → M0 n R) (δη : Fin (n + 1) → R) (a b : R) :
    Mat n R :=
  (X (tau v)).1 * x (tau v) + a • x (tau v) - chartLin (x (frob v)) ηv δη ((X (frob v)).1 * x (frob v) + b • x (frob v))

theorem tameRel_add (x : F.G → Mat n R) (ηv : Fin (n + 1) → R) (v : F.Prime) (X Y : F.G → M0 n R) (δ δ' : Fin (n + 1) → R)
    (a a' b b' : R) : tameRel x ηv v (X + Y) (δ + δ') (a + a') (b + b') = tameRel x ηv v X δ a b + tameRel x ηv v Y δ' a' b' := by
  have : ((X + Y) (frob v)).1 * x (frob v) + (b + b') • x (frob v) =
      ((X (frob v)).1 * x (frob v) + b • x (frob v)) + ((Y (frob v)).1 * x (frob v) + b' • x (frob v)) := by
    simp only [Pi.add_apply, AddSubgroup.coe_add, Matrix.add_mul, add_smul]; abel
  unfold tameRel; rw [this, chartLin_add]
  simp only [Pi.add_apply, AddSubgroup.coe_add, Matrix.add_mul, add_smul]; abel

theorem tameRel_neg (x : F.G → Mat n R) (ηv : Fin (n + 1) → R) (v : F.Prime) (X : F.G → M0 n R) (δ : Fin (n + 1) → R)
    (a b : R) : tameRel x ηv v (-X) (-δ) (-a) (-b) = -tameRel x ηv v X δ a b := by
  have : ((-X) (frob v)).1 * x (frob v) + (-b) • x (frob v) = -((X (frob v)).1 * x (frob v) + b • x (frob v)) := by
    simp only [Pi.neg_apply, AddSubgroup.coe_neg, Matrix.neg_mul, neg_smul, neg_add]
  unfold tameRel; rw [this, chartLin_neg]
  simp only [Pi.neg_apply, AddSubgroup.coe_neg, Matrix.neg_mul, neg_smul]; abel

def TameLocalCondition [IsLocalRing R] {x : F.G → Mat n R} (h : IsLift x) (ηv : Fin (n + 1) → R) (v : F.Prime) : Submodule ℤ (F.G → M0 n R) :=
  AddSubgroup.toIntSubmodule
  { carrier := {X | X ∈ Z1 (traceZeroAdjointRep h) v.place.D ∧ ∃ (δη : Fin (n + 1) → R) (a b : R), tameRel x ηv v X δη a b = 0}
    add_mem' := by
      rintro X Y ⟨hX, δ, a, b, e⟩ ⟨hY, δ', a', b', e'⟩
      exact ⟨add_mem hX hY, δ + δ', a + a', b + b', by rw [tameRel_add, e, e', add_zero]⟩
    zero_mem' := ⟨zero_mem _, 0, 0, 0, by simp [tameRel, chartLin_zero]⟩
    neg_mem' := by
      rintro X ⟨hX, δ, a, b, e⟩
      exact ⟨neg_mem hX, -δ, -a, -b, by rw [tameRel_neg, e, neg_zero]⟩ }

def SelmerLocalCondition₂ [IsLocalRing R] (P : Sol F n R) (h : IsLift P.x) {S : F.Lev} (i : LevelPrime S) : Submodule ℤ (F.G → M0 n R) :=
  if hw : Wild i.1 then B1 (traceZeroAdjointRep h) (pl i).D else TameLocalCondition h (P.η ⟨i.1, hw⟩) i.1

def cc (P : Sol F n R) (hN : IsUnit ((n + 1 : ℕ) : R)) (f : F.G → F.G → Mat n R) : F.G → F.G → M0 n R :=
  fun g h => pr hN (f g h * P.x (g * h)⁻¹)

def tt (P : Sol F n R) (hN : IsUnit ((n + 1 : ℕ) : R)) {S : F.Lev} {f : F.G → F.G → Mat n R} {w : WildPrime F → F.G → Mat n R}
    {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S (Base.of P) f w e) (i : LevelPrime S) : F.G → M0 n R :=
  if hw : Wild i.1 then fun g => pr hN (w ⟨i.1, hw⟩ g * (P.x g * P.j ⟨i.1, hw⟩)⁻¹)
  else fun g => -pr hN (Classical.choose (ho.tame ⟨i.1, hw⟩ i.2) g * P.x g⁻¹)

theorem adHom_smul {G : Type} [Group G] (x : G → Mat n R) (hx : ∀ g h, x (g * h) = x g * x h) (h1 : x 1 = 1) (g : G)
    (u : R) (M : M0 n R) : adHom x hx h1 g (smulHom u M) = smulHom u (adHom x hx h1 g M) :=
  Subtype.ext (by simp [adHom, smulHom])

theorem chartLin_smul (A : Mat n R) (η a : Fin (n + 1) → R) (x : Mat n R) (u : R) :
    chartLin A η (u • a) (u • x) = u • chartLin A η a x := by
  simp only [chartLin, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_add, mul_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem tameRel_smul (x : F.G → Mat n R) (ηv : Fin (n + 1) → R) (v : F.Prime) (X : F.G → M0 n R) (δ : Fin (n + 1) → R)
    (a b u : R) : tameRel x ηv v (fun g => smulHom u (X g)) (u • δ) (u * a) (u * b) = u • tameRel x ηv v X δ a b := by
  have : (smulHom u (X (frob v))).1 * x (frob v) + (u * b) • x (frob v) =
      u • ((X (frob v)).1 * x (frob v) + b • x (frob v)) := by
    simp [smulHom, smul_add, mul_smul, Matrix.smul_mul]
  unfold tameRel; rw [this, chartLin_smul]; simp [smulHom, smul_add, smul_sub, mul_smul, Matrix.smul_mul]

variable [IsLocalRing R]

theorem totallyComplex (F : Fld E₁) : TotallyComplex F.G := fun g hg => E₁.complex g (F.le hg)

theorem isLevel (S : F.Lev) : IsLevel F.G S.set := S.isLevel

theorem isReps (S : F.Lev) : IsReps F.G S.set (pl (S := S)) where
  mem i := (Fld.Lev.mem_primes S).1 i.2
  surj w hw := by
    let v : F.Prime := Quotient.mk (MulAction.orbitRel F.G (Place p)) w
    have hv : v.place ∈ MulAction.orbit F.G w := MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel F.G (Place p)) w)
    obtain ⟨g, hg⟩ := hv
    have hvS : v ∈ S.primes := by
      rw [Fld.Lev.mem_primes]
      rw [← hg]
      exact S.isLevel.stable (g : 𝔾 p) g.2 w hw
    refine ⟨⟨v, hvS⟩, (g⁻¹ : F.G), (g⁻¹ : F.G).2, ?_⟩
    show ((g⁻¹ : F.G) : 𝔾 p) • v.place = w
    rw [← hg]
    show ((g⁻¹ : F.G) : 𝔾 p) • ((g : 𝔾 p) • w) = w
    rw [smul_smul]; simp
  inj i j g hg h := by
    apply Subtype.ext
    rw [← Quotient.out_eq i.1, ← Quotient.out_eq j.1]
    apply Quotient.sound
    refine MulAction.orbitRel_apply.2 ⟨⟨g, hg⟩⁻¹, ?_⟩
    show (((⟨g, hg⟩ : F.G)⁻¹ : F.G) : 𝔾 p) • j.1.out = i.1.out
    have h' : g • i.1.out = j.1.out := h
    rw [← h', Subgroup.coe_inv, smul_smul, inv_mul_cancel, one_smul]

theorem jac_nil [Finite R] : ∃ k : ℕ, ∀ r ∈ Ring.jacobson R ^ k, r = 0 := by
  have hj : Ring.jacobson R = IsLocalRing.maximalIdeal R := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    have : {J : Ideal R | J.IsMaximal} = {IsLocalRing.maximalIdeal R} := by
      ext J; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => IsLocalRing.eq_maximalIdeal h, fun h => h ▸ IsLocalRing.maximalIdeal.isMaximal R⟩
    rw [this, sInf_singleton]
  obtain ⟨k, hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal (R := R)).1 inferInstance
  refine ⟨k, fun r hr => ?_⟩
  rw [hj, hk] at hr; exact hr

theorem isLocallyConstant_of_isCont [Finite R] {T X : Type} [TopologicalSpace T] [AddCommGroup X]
    [Module R X] {h : T → X} (hc : IsCont R h) : IsLocallyConstant h := by
  obtain ⟨k, hk⟩ := jac_nil (R := R)
  exact hc.isLocallyConstant (n := k) fun r hr x => by rw [hk r hr, zero_smul]

theorem isOpen_stabilizer_traceZeroAdjointRep [Finite R] {x : F.G → Mat n R} (h : IsLift x) (m : M0 n R) :
    IsOpen {g : F.G | traceZeroAdjointRep h g m = m} := by
  have hx : IsLocallyConstant x := isLocallyConstant_of_isCont h.cont
  have hl : IsLocallyConstant fun g : F.G => x g * m.1 * x g⁻¹ :=
    hx.comp₂ (hx.comp_continuous continuous_inv) fun A B => A * m.1 * B
  have : {g : F.G | traceZeroAdjointRep h g m = m} = {g : F.G | x g * m.1 * x g⁻¹ = m.1} := by
    ext g; simp only [Set.mem_setOf_eq]; exact Subtype.ext_iff
  rw [this]; exact hl.isOpen_fiber _

theorem pmul_eps (g : F.G) (a : ZMod p) : pmul ((eps p (g : 𝔾 p) : ℤ_[p])) a = a := by
  have hS : sInf {k : ℕ | ∀ b : ZMod p, p ^ k • b = 0} = 1 := by
    have h1 : (1 : ℕ) ∈ {k : ℕ | ∀ b : ZMod p, p ^ k • b = 0} := fun b => by
      simp [nsmul_eq_mul, ZMod.natCast_self]
    apply le_antisymm (Nat.sInf_le h1)
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have := Nat.sInf_mem ⟨1, h1⟩
    rw [h0] at this
    have h2 := this 1
    simp at h2
  have hu : PadicInt.toZModPow 1 ((eps p (g : 𝔾 p) : ℤ_[p])) = 1 := by
    have hd := F.mu (g : 𝔾 p) g.2
    rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow 1), ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      pow_one, Ideal.mem_span_singleton]
    exact hd
  have : ((1 : ZMod (p ^ 1))).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, pow_one, Nat.one_mod_eq_one.2 (Fact.out : p.Prime).one_lt.ne']
  unfold pmul
  rw [hS, hu, this, one_smul]; rfl

theorem isDual [Finite R] (hp : (p : R) = 0) {x : F.G → Mat n R} (h : IsLift x) : IsDual (traceZeroAdjointRep h) (dualTraceZeroAdjointRep p h) (evB p n R) := by
  have hpM : ∀ M : M0 n R, p • M = 0 := fun M => Subtype.ext (by
    show (p • M).1 = 0
    rw [AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul R, hp, zero_smul])
  have hpZ : ∀ a : ZMod p, p • a = 0 := fun a => by simp [nsmul_eq_mul, ZMod.natCast_self]
  refine ⟨⟨⟨1, fun a => by rw [pow_one]; exact hpZ a⟩, fun g M y => ?_⟩, ⟨?_, ?_, ⟨1, fun M => by rw [pow_one]; exact hpM M⟩⟩,
    ⟨?_, ?_, ⟨1, fun y => by rw [pow_one]; ext M; simp [hpZ]⟩⟩, inferInstance, fun M hM => ?_, fun y hy => ?_⟩
  · rw [pmul_eps]
    show y (adHom x h.mul (x_one h) g⁻¹ (adHom x h.mul (x_one h) g M)) = y M
    have e1 : x g⁻¹ * x g = 1 := by rw [← h.mul, inv_mul_cancel, x_one h]
    congr 1; apply Subtype.ext
    simp only [adHom_val, inv_inv]
    rw [show x g⁻¹ * (x g * M.1 * x g⁻¹) * x g = (x g⁻¹ * x g) * M.1 * (x g⁻¹ * x g) by simp only [Matrix.mul_assoc],
      e1, Matrix.one_mul, Matrix.mul_one]
  · exact Subtype.finite
  · exact smooth_of_isOpen fun m => isOpen_stabilizer_traceZeroAdjointRep h m
  · exact Finite.of_injective _ DFunLike.coe_injective
  · refine smooth_of_isOpen fun y => ?_
    have hM : ∀ M : M0 n R, IsLocallyConstant fun g : F.G => traceZeroAdjointRep h g⁻¹ M := fun M =>
      IsLocallyConstant.desc _ Subtype.val ((isLocallyConstant_of_isCont h.cont).comp_continuous continuous_inv |>.comp₂
        ((isLocallyConstant_of_isCont h.cont).comp_continuous (continuous_inv.comp continuous_inv)) fun A B => A * M.1 * B)
        Subtype.val_injective
    have : {g : F.G | dualTraceZeroAdjointRep p h g y = y} = ⋂ M : M0 n R, {g : F.G | y (traceZeroAdjointRep h g⁻¹ M) = y M} := by
      ext g; simp only [Set.mem_iInter]
      constructor
      · intro hg M; exact DFunLike.congr_fun hg M
      · intro hg; ext M; exact hg M
    rw [this]
    exact isOpen_iInter_of_finite fun M => ((hM M).comp y).isOpen_fiber _
  · letI inst : Module (ZMod p) (M0 n R) := AddCommGroup.zmodModule hpM
    have h1 : Module.Free (ZMod p) (M0 n R) := @Module.Free.of_divisionRing (ZMod p) (M0 n R) _ _ inst
    have h2 : Module.Projective (ZMod p) (M0 n R) := @Module.Projective.of_free (ZMod p) _ (M0 n R) _ inst h1
    exact (@Module.forall_dual_apply_eq_zero_iff (M0 n R) _ (ZMod p) _ inst h2 M).1 fun φ => hM (LinearMap.toAddMonoidHom φ)
  · ext M; exact hy M



theorem smul_comm_rho {x : F.G → Mat n R} (h : IsLift x) (u : R) :
    ∀ g M, smulHom u (traceZeroAdjointRep h g M) = traceZeroAdjointRep h g (smulHom u M) := fun g M => (adHom_smul x h.mul (x_one h) g u M).symm

theorem smulHomD_comm_dualTraceZeroAdjointRep {x : F.G → Mat n R} (h : IsLift x) (u : R) :
    ∀ g y, smulHomD p u (dualTraceZeroAdjointRep p h g y) = dualTraceZeroAdjointRep p h g (smulHomD p u y) := by
  intro g y; ext M
  show y (adHom x h.mul (x_one h) g⁻¹ (smulHom u M)) = y (smulHom u (adHom x h.mul (x_one h) g⁻¹ M))
  rw [adHom_smul]

omit [IsLocalRing R] in
theorem smul_adj (u : R) : ∀ M y, evB p n R (smulHom u M) y = evB p n R M (smulHomD p u y) := fun _ _ => rfl

theorem lc_smul {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (u : R) (i : LevelPrime S) :
    ∀ X ∈ SelmerLocalCondition₂ P hP.rep i, (fun g => smulHom u (X g)) ∈ SelmerLocalCondition₂ P hP.rep i := by
  intro X hX
  unfold SelmerLocalCondition₂ at hX ⊢
  split_ifs at hX ⊢ with hw
  · obtain ⟨m, hm⟩ := hX
    exact ⟨smulHom u m, fun a ha => by simp only; rw [hm a ha, map_sub, smul_comm_rho]⟩
  · obtain ⟨hZ, δ, a, b, e⟩ := hX
    refine ⟨?_, u • δ, u * a, u * b, by rw [tameRel_smul, e, smul_zero]⟩
    obtain ⟨hs, hc⟩ := hZ
    refine ⟨?_, fun a b ha hb => by simp only; rw [hc a b ha hb, map_add, smul_comm_rho]⟩
    obtain ⟨U, hU⟩ := hs
    exact ⟨U, fun a w ha hw hwU => by simp only; rw [hU a w ha hw hwU]⟩





theorem unit_of (hp : (p : R) = 0) (hN : ¬ p ∣ n + 1) : IsUnit ((n + 1 : ℕ) : R) := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  have hu : IsUnit ((n + 1 : ℕ) : ZMod p) := isUnit_iff_ne_zero.2 (by
    intro h0; exact hN ((CharP.cast_eq_zero_iff (ZMod p) p (n + 1)).1 h0))
  simpa using hu.map (ZMod.castHom (dvd_refl p) R)

end ArtinAllFieldsProofs.TraceZeroAdjointModule
