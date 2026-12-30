import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
open NumberField Matrix
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.GaloisRepresentationBasics
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime]
def Tr (s : G) (k k' : Fld) : Prop := ∀ g, g ∈ Gal k ↔ s * g * s⁻¹ ∈ Gal k'
section tr
variable {s g : G} {k k' : Fld} {P : Ideal Zb}
lemma Tr.symm (h : Tr s k k') : Tr s⁻¹ k' k := fun g => by
  simpa [mul_assoc] using (h (s⁻¹ * g * s)).symm
lemma Tr.mem (h : Tr s k k') {a} (ha : a ∈ k) : s a ∈ k' := mem_of_fixed fun g hg => by
  have := mem_Gal.1 ((h.symm g).1 hg) a ha
  simpa using congrArg s this
lemma Tr.of (σ : k ≃+* k') (h : ∀ a, (σ a : Qb) = s a) : Tr s k k' := fun g => by
  simp only [mem_Gal]
  refine ⟨fun H x hx => ?_, fun H x hx => ?_⟩
  · obtain ⟨a, ha⟩ := σ.surjective ⟨x, hx⟩
    have : x = s a := (congrArg Subtype.val ha).symm.trans (h a)
    simp [this, H a a.2]
  · simpa [h] using H _ (σ ⟨x, hx⟩).2
def Tr.e (h : Tr s k k') : k ≃+* k' where
  toFun a := ⟨s a, h.mem a.2⟩
  invFun b := ⟨s⁻¹ b, h.symm.mem b.2⟩
  left_inv a := Subtype.ext (s.symm_apply_apply _)
  right_inv a := Subtype.ext (s.apply_symm_apply _)
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)
lemma under_tr (σ : k ≃+* k') (h : ∀ a, (σ a : Qb) = s a) (a : 𝓞 k) :
    a ∈ P.under (𝓞 k) ↔ RingOfIntegers.mapRingHom σ.toRingHom a ∈ (s • P).under (𝓞 k') := by
  have : algebraMap (𝓞 k') Zb (RingOfIntegers.mapRingHom σ.toRingHom a) = s • algebraMap (𝓞 k) Zb a :=
    RingOfIntegers.ext (h a)
  rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, this, Ideal.smul_mem_pointwise_smul_iff]
lemma Tr.qq (h : Tr s k k') (P : Ideal Zb) : GaloisComparison.qq k' (s • P) = GaloisComparison.qq k P := by
  refine (Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv h.e) ?_).toEquiv).symm
  ext b
  obtain ⟨a, rfl⟩ := (RingOfIntegers.mapRingEquiv h.e).surjective b
  exact (under_tr h.e (fun _ => rfl) a).symm.trans (Ideal.apply_mem_of_equiv_iff
    (f := RingOfIntegers.mapRingEquiv h.e)).symm
lemma Tr.isDeg (h : Tr s k k') {m} : IsDeg k' (s • P) g m ↔ IsDeg k P (s⁻¹ * g * s) m := by
  refine and_congr (by simpa using h.symm g)
    (exists_congr fun a => exists_congr fun b => and_congr_right fun _ => ?_)
  simp only [h.qq, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', mul_smul]
  exact ⟨fun h x => by simpa using h (s • x), fun h x => by simpa using h (s⁻¹ • x)⟩
lemma Tr.deg (h : Tr s k k') : deg k' (s • P) g = deg k P (s⁻¹ * g * s) :=
  congrArg Classical.epsilon (funext fun _ => propext h.isDeg)
lemma mem_inertia_smul_iff : g ∈ Ine (s • P) ↔ s⁻¹ * g * s ∈ Ine P := by
  simp only [mem_Ine, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]
  exact ⟨fun h x => by simpa using h (s • x), fun h x => by simpa using h (s⁻¹ • x)⟩
lemma Tr.mem_inertia_smul_iff₂ (h : Tr s k k') : g ∈ LocalInertiaGroup k' (s • P) ↔ s⁻¹ * g * s ∈ LocalInertiaGroup k P :=
  and_congr mem_inertia_smul_iff (by simpa using h.symm g)
lemma Tr.fd (h : Tr s k k') (fd : FiniteDimensional ℚ k) : FiniteDimensional ℚ k' :=
  Module.Finite.of_surjective h.e.toRingHom.toRatAlgHom.toLinearMap h.e.surjective
lemma Tr.WW (h : Tr s k k') [fd : FiniteDimensional ℚ k] [hP : P.IsMaximal] :
    g ∈ WW k' (s • P) ↔ s⁻¹ * g * s ∈ WW k P := by
  have := h.fd fd
  have := smul_max hP s
  simp only [mem_weilGroup_iff_exists_isDeg, h.isDeg]
lemma Tr.frob (h : Tr s k k') [fd : FiniteDimensional ℚ k] [hP : P.IsMaximal] :
    IsFrob k' (s • P) g ↔ IsFrob k P (s⁻¹ * g * s) := by
  have := h.fd fd
  have := smul_max hP s
  simp only [frob_iff, h.isDeg]
lemma off_smul {B} (h : Off B P) : Off B (s • P) := fun p a b c => h p a b (by
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 c
  rwa [show s⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) p] at this)
end tr
lemma ae_and {p q : Ideal Zb → Prop} (h : ForAlmostAllPrimes₂ p) (h' : ForAlmostAllPrimes₂ q) : ForAlmostAllPrimes₂ fun P => p P ∧ q P := by
  obtain ⟨B, h⟩ := h; obtain ⟨B', h'⟩ := h'
  exact ⟨B ∪ B', fun P m o => ⟨h P m fun p hp => o p (Finset.mem_union_left _ hp),
    h' P m fun p hp => o p (Finset.mem_union_right _ hp)⟩⟩
lemma ae_mono {p q : Ideal Zb → Prop} (h : ForAlmostAllPrimes₂ p) (i : ∀ P, P.IsMaximal → p P → q P) : ForAlmostAllPrimes₂ q :=
  h.imp fun _ h P m o => i P m (h P m o)
lemma ae_l : ForAlmostAllPrimes₂ fun P => (l : Zb) ∉ P := ⟨{l}, fun _ _ o => o l (Finset.mem_singleton_self _) Fact.out⟩
lemma ae_smul {p : Ideal Zb → Prop} (h : ForAlmostAllPrimes₂ p) (s : G) : ForAlmostAllPrimes₂ fun P => p (s • P) :=
  h.imp fun _ h _ m o => h _ (smul_max m s) (off_smul o)
lemma ae_all {p : Ideal Zb → Prop} (h : ∀ P, P.IsMaximal → p P) : ForAlmostAllPrimes₂ p := ⟨∅, fun P m _ => h P m⟩
def toH {H : Subgroup G} {E : Type} [Field E] {R : Rep n E} (h : IsHom H R) : H →* Mat n E where
  toFun g := (R g).val
  map_one' := by simp [h.one]
  map_mul' a b := by simp [h a a.2 b b.2]
lemma dense_frob (hc : Chebotarev) {k : Fld} (fd : FiniteDimensional ℚ k) {X : Type} [TopologicalSpace X]
    [T2Space X] {f f' : G → X} (h : ContinuousOn f (Gal k)) (h' : ContinuousOn f' (Gal k))
    (e : ForAlmostAllPrimes₂ fun P => ∀ φ, IsFrob k P φ → f φ⁻¹ = f' φ⁻¹) {g} (hg : g ∈ Gal k) : f g = f' g := by
  by_contra ne
  obtain ⟨B, e⟩ := e
  have o := (isOpen_Gal k).mem_nhds hg
  have := ((h g hg).continuousAt o).ne_iff_eventually_ne ((h' g hg).continuousAt o) |>.1 ne
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  have := c.tendsto (by rwa [one_mul])
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fd hN)
  obtain ⟨P, p1, p2, -, φ, p3, p4⟩ := hc k M c1 (c3.over (le_sup_left.trans c2)) g⁻¹ (inv_mem hg)
    (B.filter Nat.Prime) (by simp)
  have := hs (Gal_anti (le_sup_right.trans c2) p4)
  simp only [Set.mem_preimage, inv_mul_cancel_right, Set.mem_setOf_eq] at this
  exact this (e P p1 (fun p a b => p2 p (by simp [a, b])) φ p3)
theorem brauerNesbitt_semisimple_of_chebotarev (hc : Chebotarev) : T.ChebotarevBrauerNesbitt := fun n l _ k ι R R' t fd hR hR' s s' f f' => by
  have tr : ∀ g ∈ Gal k, (R g).val.trace = (R' g).val.trace := fun g hg => by
    refine dense_frob hc fd (f := fun g => (R g).val.trace) (f' := fun g => (R' g).val.trace)
      (continuous_id.matrix_trace.comp_continuousOn hR.2) (continuous_id.matrix_trace.comp_continuousOn hR'.2)
      (ae_mono (ae_and f f') fun P _ h φ hφ => ?_) hg
    have := Polynomial.map_injective _ ι.toRingHom.injective ((h.1.2 φ hφ).trans (h.2.2 φ hφ).symm)
    simp only [trace_eq_neg_charpoly_nextCoeff, this]
  obtain ⟨X, hX⟩ := brauer_nesbitt_semisimple₂ (ρ := toH hR.1) (ρ' := toH hR'.1)
    (fun U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun U hU => (s' U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (funext fun g => tr g g.2)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩

lemma relativeResidueDegree_eq_of_pow {k k' : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb} [P.IsMaximal] {f : ℕ}
    (h : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f) : relativeResidueDegree₂ k k' P = f := by
  rw [relativeResidueDegree₂, h, Nat.log_pow (one_lt_residueCard₁₃ k P)]
lemma gl_val {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : IsUnit M) : (toGL M).val = M :=
  Classical.epsilon_spec (p := fun g : GL (Fin n) A => g.val = M) h
lemma cyclotomicTwist_val_eq_smul (R : Rep n (Ql l)) (a : ℤ) (g : G) : (twE R a g).val = eps l g ^ a • (R g).val := by
  refine gl_val ?_
  rw [Algebra.smul_def]
  exact ((zpow_ne_zero a (eps_ne g)).isUnit.map _).mul (R g).isUnit
theorem frOps : T.FrOps := fun n l _ k ι R t fd hR hf => by
  have cm : ∀ A : Mat n (Ql l), A.charpoly.map ι.toRingHom = (ι.toRingHom.mapMatrix A).charpoly :=
    fun A => (charpoly_map A _).symm
  refine ⟨fun R' i => ae_mono hf fun P _ h => ⟨i.unram h.1, fun φ hφ => ?_⟩,
    fun t' e => ae_mono (ae_and hf e) fun P _ h => h.2 ▸ h.1,
    fun t' e => ae_mono (ae_and hf e) fun P _ h => ?_,
    fun k' le fd' => ae_mono hf fun P _ h => ⟨h.1.mono le, fun φ hφ => ?_⟩, fun a => ⟨⟨fun x hx y hy => ?_, ?_⟩,
      fun s V hV => ?_, ae_mono (ae_and hf (ae_l (l := l))) fun P _ h => ⟨fun g hg => ?_, fun φ hφ => ?_⟩⟩,
    fun s hs => ae_mono (ae_smul hf s) fun P _ h => ⟨fun g hg => h.1 _ ?_, fun φ hφ => ?_⟩,
    fun R' e => ae_mono hf fun P _ h => ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩,
    fun σ => ae_mono hf fun P _ h => ⟨h.1, fun φ hφ => ?_⟩⟩
  · obtain ⟨X, hX⟩ := i
    rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj, h.2 φ hφ]
  · obtain ⟨φ, hφ⟩ := ex_frob k P
    exact pol_inj ((h.1.2 φ hφ).symm.trans (h.2.2 φ hφ))
  · obtain ⟨ψ, hψ⟩ := ex_frob k P
    obtain ⟨f, -, hq⟩ := exists_residueCard_eq_pow₃ le P
    have h1 := frob_dec hψ (weilGroup_le_of_le le (mem_weilGroup_of_isFrob hφ))
    rw [deg_sub le hq (mem_weilGroup_of_isFrob hφ), deg_frob hφ, mul_one, zpow_natCast] at h1
    have h2 : R φ⁻¹ = R ψ⁻¹ ^ f := by
      have := hR.1 _ (pow_mem hψ.1 f) _ (mem_gal_of_mem_localInertiaGroup h1)
      rw [mul_inv_cancel_left, h.1 _ h1, mul_one, hR.1.pow hψ.1] at this
      rw [hR.1.inv (Gal_anti le hφ.1), hR.1.inv hψ.1, this, inv_pow]
    rw [h2, cm, Units.val_pow_eq_pow_val, map_pow]
    simp only [relativeResidueDegree_eq_of_pow hq]
    exact charpoly_pow₂ ((cm _).symm.trans (h.2 ψ hψ)) f
  · refine Units.ext ?_
    rw [Units.val_mul, cyclotomicTwist_val_eq_smul, cyclotomicTwist_val_eq_smul, cyclotomicTwist_val_eq_smul, hR.1 x hx y hy, GaloisComparison.eps_mul, mul_zpow, smul_mul_smul_comm,
      Units.val_mul]
  · simp only [cyclotomicTwist_val_eq_smul]
    exact (((GaloisComparison.eps_cont l).zpow₀ a fun g => .inl (eps_ne g)).continuousOn).smul hR.2
  · obtain ⟨W, w, c⟩ := s V fun g hg v hv => by
      have := V.smul_mem (eps l g ^ a)⁻¹ (hV g hg v hv)
      rwa [cyclotomicTwist_val_eq_smul, smul_mulVec, inv_smul_smul₀ (zpow_ne_zero a (eps_ne g))] at this
    exact ⟨W, fun g hg v hv => by rw [cyclotomicTwist_val_eq_smul, smul_mulVec]; exact W.smul_mem _ (w g hg v hv), c⟩
  · refine Units.ext ?_
    rw [cyclotomicTwist_val_eq_smul, h.1.1 g hg, eps_W (k := k) h.2 (localInertiaGroup_le_weilGroup hg), deg_eq_zero_of_mem_localInertiaGroup hg]; simp
  · rw [cyclotomicTwist_val_eq_smul, cm, eps_W (k := k) h.2 (inv_mem (mem_weilGroup_of_isFrob hφ)), deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ]
    have := charpoly_smul₂ ((cm _).symm.trans (h.1.2 φ hφ)) ((GaloisComparison.qq k P : ℂ) ^ (-a))
    refine Eq.trans (congrArg _ ?_) this
    ext i j; simp [mul_comm]
  · exact (Tr.mem_inertia_smul_iff₂ hs).2 (by rwa [show s⁻¹ * (s * g * s⁻¹) * s = g by group])
  · have := h.2 (s * φ * s⁻¹) ((Tr.frob hs).2 (by simpa [mul_assoc] using hφ))
    simpa [mul_assoc] using this
  · rw [e g hg.2, h.1 g hg]; simp
  · rw [e _ (inv_mem hφ.1), charpoly_transpose, cm]
    exact charpoly_inv₂ ((cm _).symm.trans (h.2 φ hφ)) (by rw [← map_mul]; simp)
  · have := congrArg (Polynomial.map σ.toRingHom) (h.2 φ hφ)
    rw [Polynomial.map_map] at this
    refine Eq.trans rfl (this.trans ?_)
    simp [polyOf, Polynomial.map_multiset_prod]
end AutomorphicRepresentationsGL.GaloisRepresentationBasics
