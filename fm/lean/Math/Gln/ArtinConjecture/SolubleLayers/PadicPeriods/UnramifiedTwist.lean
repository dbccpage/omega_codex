import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.FrobeniusInvariantPeriods

noncomputable section
namespace ArtinSoluble.P.Cris
open PadicHodge TensorProduct Function
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {ν : Γ p → (Qp p)ˣ}

theorem exists_field (o : IsOpen (H : Set (Γ p))) : ∃ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K ∧ K.fixingSubgroup = H :=
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H, H.isClosed_of_isOpen o⟩ : ClosedSubgroup (Γ p))
  ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact o), e⟩

theorem coeff_pow {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (F : Fl p → Fl p) (h : ∀ a i, (f a).coeff i = F (a.coeff i)) (d : ℕ) (a i) :
    ((f ^ d) a).coeff i = F^[d] (a.coeff i) := by
  rw [AlgHom.coe_pow]; exact Semiconj.iterate_right (f := fun a : Ainf p => a.coeff i) (h · i) d a

theorem coeff_φ (d : ℕ) (a : Ainf p) (i) : ((φA (p := p) ^ d) a).coeff i = a.coeff i ^ p ^ d := by
  rw [coeff_pow (· ^ p) fun _ _ => rfl, pow_iterate]

theorem exists_degree (o : IsOpen (H : Set (Γ p))) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ a : Ainf p, (∀ g ∈ H, σA g a = a) → (φA (p := p) ^ d) a = a := by
  obtain ⟨K, _, rfl⟩ := exists_field o
  have := BreuilKisin.GaloisInvariantsOfPeriods.fin_k K
  have := Fintype.ofFinite (BreuilKisin.GaloisInvariantsOfPeriods.kS K)
  let _ : Field (BreuilKisin.GaloisInvariantsOfPeriods.kS K) := (Finite.isField_of_domain _).toField
  obtain ⟨n, -, hn⟩ := FiniteField.card (BreuilKisin.GaloisInvariantsOfPeriods.kS K) p
  refine ⟨n, n.ne_zero, fun a h => ?_⟩
  obtain ⟨b, hb, e⟩ := PeriodModulesAndTowers.PeriodRingRegularity.M_inv (K := K) (x := W.βT ℤ_[p] (W.cB (W.aC a))) fun g hg =>
    (W.βT_σ g _).symm.trans (by rw [σB, W.extendBcris_acrisToBcris, W.eA_aC_eq_aC_map, h g hg])
  obtain ⟨c, w, hw, k⟩ := PeriodModulesAndTowers.PeriodRingRegularity.K0_W hb
  rw [PeriodModulesAndTowers.PeriodRingRegularity.βT_a] at e
  have e : (p : Ainf p) ^ c * a = w := BreuilKisin.GaloisInvariantsOfPeriods.injective_iB (by
    rw [← k, ← open PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodModulesAndTowers.PeriodRingRegularity in bT_injective coef_padicInt₂ e, map_mul, map_pow, map_natCast])
  have : (φA (p := p) ^ (n : ℕ)) w = w := WittVector.ext fun i => by
    rw [coeff_φ, ← hn]; exact congrArg Subtype.val (FiniteField.pow_card (⟨_, hw i⟩ : BreuilKisin.GaloisInvariantsOfPeriods.kS K))
  rw [← e, map_mul, map_pow, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero _ (WittVector.p_nonzero p _)) this

theorem mem_of_φ {a : Ainf p} (h : φA a = a) : ∃ z, algebraMap ℤ_[p] _ z = a := by
  have : ∀ i, ∃ n : ℤ, n = a.coeff i := fun i =>
    ((mem_bot_iff_intCast p (Cfl p)).1 ((Subfield.mem_bot_iff_pow_eq_self (Cfl p) p (x := algebraMap _ _ (a.coeff i))).2
      (by rw [← map_pow]; exact congrArg (fun a : Ainf p => algebraMap _ (Cfl p) (a.coeff i)) h))).imp
      fun n e => IsFractionRing.injective (Fl p) (Cfl p) (by rwa [map_intCast])
  choose n hn using this
  refine ⟨WittVector.toPadicInt p (.mk p fun i => n i), WittVector.ext fun i => ?_⟩
  change (WittVector.map _ ((WittVector.fromPadicInt p).comp (WittVector.toPadicInt p) _)).coeff i = _
  rw [WittVector.fromPadicInt_comp_toPadicInt, ← hn]
  exact map_intCast (ZMod.castHom _ (Fl p)) (n i)

theorem exists_repeat (g : Γ p) {d : ℕ} (hd : d ≠ 0) :
    ∃ j k : ℕ, j ≠ k ∧ ∀ a : Ainf p, (φA (p := p) ^ d) a = a → (σA g ^ j) a = (σA g ^ k) a := by
  have : Finite {x : Fl p | x ^ p ^ d = x} := by
    have := Polynomial.finite_setOf_isRoot (Polynomial.monic_X_pow_sub (R := Fl p) (p := .X) (n := p ^ d)
      (by rw [Polynomial.degree_X]; exact_mod_cast Nat.one_lt_pow hd hp.out.one_lt)).ne_zero
    exact Set.Finite.to_subtype (by simpa [sub_eq_zero] using this)
  obtain ⟨j, k, n, e⟩ := Finite.exists_ne_map_eq_of_infinite fun (j : ℕ) (x : {x : Fl p | x ^ p ^ d = x}) =>
    (⟨(σF g)^[j] x, (iterate_map_pow (σF g) j _ _).symm.trans (congrArg _ x.2)⟩ : {x : Fl p | x ^ p ^ d = x})
  refine ⟨j, k, n, fun a h => WittVector.ext fun i => ?_⟩
  simp only [coeff_pow (f := σA g) (σF g) fun _ _ => rfl]
  exact congrArg Subtype.val (congrFun e ⟨a.coeff i, (coeff_φ d a i).symm.trans (by rw [h])⟩)

theorem tensorMap_pow {B : Type} [CommRing B] [Algebra ℤ_[p] B] (f : B →ₐ[ℤ_[p]] B) (d : ℕ) :
    algClosureTensorMap (p := p) (f ^ d) = algClosureTensorMap f ^ d := by
  induction d with
  | zero => exact Algebra.TensorProduct.map_id
  | succ d ih => rw [pow_succ, pow_succ, ← ih]; exact Algebra.TensorProduct.map_id_comp _ _

theorem exists_eigen {E R ι : Type} [Field E] [CommRing R] [Algebra E R] (φ : R →ₐ[E] R) (σ : ι → R →ₐ[E] R) (d : ℕ)
    (com : ∀ i x, σ i (φ x) = φ (σ i x)) (deg : ∀ x, (∀ i, σ i x = x) → (φ ^ d) x = x) {u : R} (hu : IsUnit u)
    (e : ∀ i, ∃ a : E, σ i u = a • u) : ∃ N, φ N = N ∧ (φ ^ d) u = u * N := by
  obtain ⟨c, hc⟩ := hu.dvd (a := φ u)
  obtain ⟨N, hN⟩ := hu.dvd (a := (φ ^ d) u)
  have k := deg c fun i => (hu.map (σ i)).mul_left_cancel (by
    obtain ⟨a, e⟩ := e i
    rw [← map_mul, ← hc, com, e, map_smul, hc, smul_mul_assoc])
  refine ⟨N, (hu.map φ).mul_left_cancel ?_, hN⟩
  rw [← map_mul, ← hN, ← AlgHom.mul_apply, ← pow_succ', pow_succ, AlgHom.mul_apply, hc, map_mul, k, hN]; ring

theorem exists_period (o : IsOpen (H : Set (Γ p))) (h : IsChar H ν) (ur : ∀ g ∈ H, Deg g 0 0 → ν g = 1)
    (inf : ∃ g ∈ H, ¬ IsOfFinOrder (ν g)) : ∃ (u : Qp p ⊗[ℤ_[p]] Ainf p) (d : ℕ) (c : (Qp p)ˣ), IsUnit u ∧
      (∀ g ∈ H, algClosureTensorMap (σA g) u = (ν g : Qp p) • u) ∧ (algClosureTensorMap (p := p) (φA (p := p)) ^ d) u = c.1 • u ∧ ¬ IsOfFinOrder c := by
  obtain ⟨g₁, m, inf⟩ := inf
  rcases subsingleton_or_nontrivial (Qp p ⊗[ℤ_[p]] Ainf p) with s | _
  · exact ⟨1, 0, _, isUnit_one, fun _ _ => s.elim _ _, s.elim _ _, inf⟩
  obtain ⟨u, hu, e⟩ : ∃ u : Qp p ⊗[ℤ_[p]] Ainf p, IsUnit u ∧ ∀ g ∈ H, algClosureTensorMap (σA g) u = (ν g : Qp p) • u := by
    obtain ⟨⟨W, hW⟩, -⟩ := V.adm_A (H := H) (ρ := fun g => Units.map (algebraMap (Qp p) (Matrix (Fin 1) (Fin 1) (Qp p))).toMonoidHom (ν g)⁻¹)
      ⟨o, fun a ha b hb => by simp only [h.1 a ha b hb, mul_inv, map_mul],
        ((continuous_algebraMap (Qp p) _).comp_continuousOn (h.2.inv₀ fun _ _ => Units.ne_zero _)).congr
          fun g _ => congrArg (algebraMap (Qp p) _) (Units.val_inv_eq_inv_val _)⟩ fun g a b => by simp [ur g a b]
    refine ⟨W.1 0 0, Matrix.det_fin_one W.1 ▸ Matrix.isUnits_det_units W, fun g hg => (inv_smul_eq_iff (g := ν g)).1 ?_⟩
    have := congrFun₂ (hW g hg) 0 0
    rw [act, Matrix.mul_apply, Fin.sum_univ_one] at this
    exact (Algebra.smul_def ((ν g)⁻¹).1 _).trans this
  obtain ⟨d, d0, hd⟩ := exists_degree o
  have ind := fixed_induction (WittVector.p_nonzero p (Fl p))
  have ext : ∀ (x : Qp p ⊗[ℤ_[p]] Ainf p) (a b : Ainf p →ₐ[ℤ_[p]] Ainf p),
      (∀ y, (∀ f, algClosureTensorMap f x = x → f y = y) → a y = b y) → algClosureTensorMap a x = algClosureTensorMap b x := fun x a b k =>
    ind x (LinearMap.eqLocus (algClosureTensorMap a).toLinearMap (algClosureTensorMap b).toLinearMap) fun y f => congrArg ((1 : Qp p) ⊗ₜ[ℤ_[p]] ·) (k y f)
  obtain ⟨N, n1, n2⟩ := exists_eigen (algClosureTensorMap (p := p) (φA (p := p))) (fun g : H => algClosureTensorMap (σA g.1)) d
    (fun g => cmap_tmap_comm (σA_φA g.1)) (fun x k => by
      rw [← tensorMap_pow, ext x _ (φA ^ 0) fun y f => hd y fun g hg => f _ (k ⟨g, hg⟩), tensorMap_pow]; rfl) hu fun g => ⟨_, e g g.2⟩
  obtain ⟨c, rfl⟩ := ind N (LinearMap.range (Algebra.linearMap _ _)) fun y f => by
    obtain ⟨z, rfl⟩ := mem_of_φ (f _ n1)
    exact ⟨algebraMap _ _ z, Algebra.TensorProduct.algebraMap_apply' z⟩
  rw [mul_comm, Algebra.linearMap_apply, ← Algebra.smul_def] at n2
  refine ⟨u, d, .mk0 c fun z => (hu.map _).ne_zero (n2.trans (by rw [z, zero_smul])), hu, e, n2, fun fin => ?_⟩
  obtain ⟨n, n0, hn⟩ := fin.exists_pow_eq_one
  obtain ⟨j, k, ne, r⟩ := exists_repeat g₁ d0
  have := ext (u ^ n) _ _ fun y f => r y (f _ (by
    rw [tensorMap_pow, map_pow, n2, smul_pow, show c ^ n = 1 from congrArg Units.val hn, one_smul]))
  have it : ∀ j : ℕ, algClosureTensorMap (σA g₁ ^ j) u = (ν g₁ : Qp p) ^ j • u := fun j => by
    rw [tensorMap_pow]
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, AlgHom.mul_apply, e _ m, map_smul, ih, smul_smul, pow_succ']
  simp only [map_pow, it, smul_pow, ← pow_mul] at this
  exact ne (Nat.eq_of_mul_eq_mul_right n0 (injective_pow_iff_not_isOfFinOrder.2 inf
    (Units.ext (smul_left_injective (Qp p) (hu.pow n).ne_zero this))))

section
variable {E R n : Type} [Field E] [CommRing R] [Algebra E R] (σ : R →ₐ[E] R) {u : R} {c : E} {k d : ℕ} {x : n → R}

theorem finite_eigen {M : Type} [AddCommGroup M] [Module E M] (f : Module.End E M) (S : Submodule E M) [Module.Finite E S]
    {c : Eˣ} (inf : ¬ IsOfFinOrder c) (s : Set ℕ) (h : ∀ k ∈ s, ∃ x ∈ S, x ≠ 0 ∧ f x = c.1 ^ k • x) : s.Finite := by
  choose x x1 x2 x3 using fun k : s => h k k.2
  exact (LinearIndependent.of_comp S.subtype (v := fun k : s => (⟨x k, x1 k⟩ : S)) (f.eigenvectors_linearIndependent' _
    ((Units.val_injective.comp (injective_pow_iff_not_isOfFinOrder.2 inf)).comp Subtype.val_injective) x
    fun k => ⟨Module.End.mem_eigenspace_iff.2 (x3 k), x2 k⟩)).finite

theorem twist_fixed [Fintype n] {A : Matrix n n E} (e : σ u = c • u) (h : mvec (c ^ k • A) (σ ∘ x) = x) :
    (A.map (algebraMap E R)).mulVec (fun i => σ (u ^ k * x i)) = fun i => u ^ k * x i := by
  conv_rhs => rw [← h]
  ext i
  simp only [mvec, Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.smul_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [e, Algebra.smul_def]; ring

theorem twist_eigen (e : (σ ^ d) u = c • u) (h : σ ∘ x = x) :
    (σ ^ d).toLinearMap.compLeft n (fun i => u ^ k * x i) = c ^ k • fun i => u ^ k * x i := funext fun i => by
  change (σ ^ d) (u ^ k * x i) = c ^ k • (u ^ k * x i)
  rw [map_mul, map_pow, e, smul_pow, smul_mul_assoc, AlgHom.coe_pow, iterate_fixed (congrFun h i)]

end

theorem finite_per_fin {n : ℕ} {ρ : LRep p n} (r : IsRepL H ρ) (h : IsChar H ν) (ur : ∀ g ∈ H, Deg g 0 0 → ν g = 1)
    (inf : ∃ g ∈ H, ¬ IsOfFinOrder (ν g)) : {k : ℕ | Per H fun g => (ν g : Qp p) ^ k • (ρ g).1}.Finite := by
  obtain ⟨u, d, c, hu, e, f, inf⟩ : ∃ (u : BcrisScalarExtension p) (d : ℕ) (c : (Qp p)ˣ), IsUnit u ∧ (∀ g ∈ H, algClosureTensorMap (σB g) u = (ν g : Qp p) • u) ∧
      (algClosureTensorMap (p := p) (φB (p := p)) ^ d) u = c.1 • u ∧ ¬ IsOfFinOrder c := by
    obtain ⟨u, d, c, hu, e, f, inf⟩ := exists_period r.1 h ur inf
    have s : ∀ {f} (k : Good f), Semiconj (coeffTensorMap (Qp p) (W.cB.comp (W.aC (p := p)))) (algClosureTensorMap f) (algClosureTensorMap (extB k)) := fun k =>
      cmap_tmap_comm fun x => by simp only [AlgHom.comp_apply, W.extendBcris_acrisToBcris, W.eA_aC_eq_aC_map]
    refine ⟨_, d, c, hu.map (coeffTensorMap (Qp p) (W.cB.comp W.aC)), fun g hg => ?_, ?_, inf⟩
    · rw [σB, ← s, e g hg, map_smul]
    · rw [φB, AlgHom.coe_pow, ← (s good_φ).iterate_right, ← AlgHom.coe_pow, f, map_smul]
  have : Module.Finite (Qp p) (PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) := by
    obtain ⟨K, _, rfl⟩ := exists_field r.1
    exact (PeriodModulesAndTowers.font p _ _ _ _ _ ρ (regular K) r).1
  refine finite_eigen ((algClosureTensorMap (p := p) (φB (p := p)) ^ d).toLinearMap.compLeft (Fin n)) (PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) inf _ ?_
  rintro k ⟨x, x1, x2, x3⟩
  refine ⟨fun i => u ^ k * x i, fun g hg => twist_fixed (algClosureTensorMap (σB g)) (e g hg) (x3 g hg),
    fun z => x1 (funext fun i => (hu.pow k).mul_right_eq_zero.1 (congrFun z i)), twist_eigen (algClosureTensorMap φB) f x2⟩

theorem finite_per {n : Type} [Fintype n] [DecidableEq n] {r : Γ p → GL n (Qp p)} (o : IsOpen (H : Set (Γ p)))
    (mul : ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b) (cont : ∀ i j, ContinuousOn (fun g => (r g).1 i j) H) (h : IsChar H ν)
    (ur : ∀ g ∈ H, Deg g 0 0 → ν g = 1) (inf : ∃ g ∈ H, ¬ IsOfFinOrder (ν g)) :
    {k : ℕ | Per H fun g => (ν g : Qp p) ^ k • (r g).1}.Finite := by
  let e := Fintype.equivFin n
  refine (finite_per_fin (ρ := fun g => Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) e).toMonoidHom (r g))
    ⟨o, fun a ha b hb => by simp only [mul a ha b hb, map_mul], continuousOn_pi.2 fun _ => continuousOn_pi.2 fun _ => cont _ _⟩
    h ur inf).subset fun k a => ?_
  exact (hasBePeriod_iff ((Pi.basisFun _ n).reindex e) fun g _ i j => by simp [ofMatrix]).1 (ofMatrix_iff.2 a)

end ArtinSoluble.P.Cris
