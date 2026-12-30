import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricRoots
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Unitarisation
import Gln.GaussianModel.FiniteCovers.Main

open NumberField Filter Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace ArtinNewformBijection
variable {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] (ε : E ≃ₐ[ℚ] E') {d : ℕ}

theorem artin {r : Gal(E'/ℚ) →* GL (Fin d) ℂ} {β a} (h : IsArtin r β a) : IsArtin (r.comp ε.autCongr.toMonoidHom) β a := fun p P hp hP m => by
  let φ := RingOfIntegers.mapRingEquiv ε.toRingEquiv
  have s (σ : Gal(E/ℚ)) (x : 𝓞 E) : ε.autCongr σ • φ x = φ (σ • x) := RingOfIntegers.ext (show ε (σ (ε.symm (ε x))) = ε (σ x) by simp)
  have mem (I : Ideal (𝓞 E)) x : φ x ∈ I.map φ ↔ x ∈ I := Ideal.apply_mem_of_equiv_iff
  have l (i σ) : ε.autCongr σ ∈ lower (P.map φ) i ↔ σ ∈ lower P i := by
    show (∀ x, _ ∈ _) ↔ ∀ x, _ ∈ _
    rw [φ.surjective.forall]
    refine forall_congr' fun x => ?_
    rw [s, ← map_sub, ← Ideal.map_pow]
    exact mem _ _
  have f (i) : fixed (r.comp ε.autCongr.toMonoidHom) P i = fixed r (P.map φ) i := by
    rw [fixed, fixed, ← ε.autCongr.surjective.iInf_comp]
    simp only [l]; rfl
  have c (i) : Nat.card (lower P i) = Nat.card (lower (P.map φ) i) := Nat.card_congr (ε.autCongr.toEquiv.subtypeEquiv fun σ => (l i σ).symm)
  obtain ⟨x, y⟩ := h p (P.map φ) hp inferInstance (by simpa using (mem P p).2 m)
  refine ⟨by rw [← x]; exact finsum_congr fun i => by rw [c, c, f], fun σ hσ => ?_⟩
  have t {A : (Fin d → ℂ) →ₗ[ℂ] _} {W W' : Submodule ℂ (Fin d → ℂ)} (e : W = W') : (∃ h : ∀ w ∈ W', A w ∈ W', (A.restrict h).charpoly.roots = β p) →
      ∃ h : ∀ w ∈ W, A w ∈ W, (A.restrict h).charpoly.roots = β p := e ▸ id
  exact t (f 0) <| y (ε.autCongr σ) (φ.surjective.forall.2 fun x => by rw [s, ← map_pow, ← map_sub, mem]; exact hσ x)

theorem inf {r : Gal(E'/ℚ) →* GL (Fin d) ℂ} {x} (h : AtInfinity r x) : AtInfinity (r.comp ε.autCongr.toMonoidHom) x := fun τ c hc =>
  h (τ.comp ε.symm) (ε.autCongr c) fun y => by simpa using hc (ε.symm y)

theorem inf_eq [IsGalois ℚ E] {r : Gal(E/ℚ) →* GL (Fin d) ℂ} {x y} (h : AtInfinity r x) (h' : AtInfinity r y) : x = y := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨c, hc⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) τ (ComplexEmbedding.conjugate τ) (Subsingleton.elim _ _)
  have : ∀ z, τ (c.symm z) = conj (τ z) := RingHom.congr_fun hc
  exact (h τ _ this).symm.trans (h' τ _ this)

theorem above (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) : ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ (p : 𝓞 E) ∈ P := by
  obtain ⟨P, a, b⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 E)}) fun h => by
    have := congrArg Ideal.absNorm h
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top, pow_eq_one_iff] at this
    exact this.elim hp.one_lt.ne' Module.finrank_pos.ne'
  exact ⟨P, a, b (Ideal.mem_span_singleton_self _)⟩

theorem frob [IsGalois ℚ E] (σ : Gal(E/ℚ)) {N : ℕ} (hN : 0 < N) : ∃ (p : ℕ) (P : Ideal (𝓞 E)), p.Prime ∧ ¬p ∣ N ∧ P.IsPrime ∧ (p : 𝓞 E) ∈ P ∧ ∀ x : 𝓞 E, σ • x - x ^ p ∈ P := by
  obtain ⟨P, ⟨hP, pr, fr⟩, aw⟩ := ((Takagi.chebotarev σ).and_eventually ((Takagi.tendsto_under (K := ℚ) (M := E)).eventually (Takagi.eventually_away hN))).exists
  unfold GaussianFoundations.Artin.Away at aw
  exact ⟨_, P, pr, fun d => pr.one_lt.ne' (aw.eq_one_of_dvd d), hP.isPrime, by simpa using Ideal.mem_comap.1 (P.under (𝓞 ℚ)).absNorm_mem, fr⟩

theorem trace {A : Matrix (Fin d) (Fin d) ℂ} {W : Submodule ℂ (Fin d → ℂ)} (h : ∀ w ∈ W, A.toLin' w ∈ W) {β} (e : (A.toLin'.restrict h).charpoly.roots = β) (c : β.card = d) :
    A.trace = β.sum := by
  obtain rfl : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [← e, IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree] at c; simpa using c)
  rw [trace_eq_sum_roots_charpoly, ← e, ← Submodule.topEquiv.charpoly_conj, ← charpoly_toLin']
  rfl

theorem same [IsGalois ℚ E] {r : Gal(E/ℚ) →* GL (Fin d) ℂ} {β a β' a'} (h : IsArtin r β a) (h' : IsArtin r β' a') {p : ℕ} (hp : p.Prime) : β p = β' p := by
  obtain ⟨P, hP, m⟩ := above E hp
  have := GaussianFoundations.Motives.Arithmetic.liesOver hp m
  have := Ideal.finiteQuotientOfFreeOfNeBot P (Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E))
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(E/ℚ) P
  have k (x : 𝓞 E) : σ • x - x ^ p ∈ P := by
    have := hσ x
    rwa [← P.over_def (Ideal.span {(p : ℤ)}), Int.card_ideal_quot] at this
  obtain ⟨_, x⟩ := (h p P hp hP.isPrime m).2 σ k
  obtain ⟨_, y⟩ := (h' p P hp hP.isPrime m).2 σ k
  exact x.symm.trans y

theorem good {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (h : ¬p ∣ N) : (roots χ b p).card = 2 ∧ (roots χ b p).sum = b p ∧ (roots χ b p).prod = χ p := by
  obtain ⟨x, y, s, m, e⟩ := Symm.roots_good χ b (p := p) (((ZMod.isUnit_prime_iff_not_dvd hp).2 h).map χ).ne_zero
  simp [e, s, m]

theorem ex (B : Base) (h17 : B.St_artin) (h18 : B.St_conj) (h29 : St_conv B) (h30 : St_int) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E]
    (r : Gal(E/ℚ) →* GL (Fin 2) ℂ) (ir : FiniteCoverTheory.Statement.IsIrreducible r) : ∃ κ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b e ξ, Normal κ χ f b e ξ ∧ Belongs κ χ b r e := by
  let π : B.Z →* Gal(E/ℚ) := (AlgEquiv.restrictNormalHom E).comp B.gal.toMonoidHom
  have c : Continuous π := (InfiniteGalois.restrictNormalHom_continuous E).comp B.gal.continuous
  have on : Function.Surjective π := (AlgEquiv.restrictNormalHom_surjective Qbar).comp B.onto
  obtain ⟨P, hP⟩ := LanglandsGroupStatements.unitarization_by_averaging _ 2 r (Set.toFinite _)
  let u : Gal(E/ℚ) →* unitaryGroup (Fin 2) ℂ := ((Units.coeHom _).comp ((MulAut.conj P).toMonoidHom.comp r)).codRestrict _ hP
  let ρ : Rep B.Z 2 := ⟨u.comp π, (continuous_of_discreteTopology (f := u)).comp c⟩
  have ρv (z) : (ρ z).1 = P.val * (r (π z)).val * (P⁻¹).val := rfl
  have tr : (fun z => (ρ z).1.trace) = B.ofGal r := funext fun z => trace_units_conj _ _
  have st (t) : ρ (B.Z.real t) = 1 := by
    have i : Continuous B.Z.real := (Isometry.of_dist_eq B.Z.dist_real).continuous
    exact (congrArg u ((PreconnectedSpace.constant inferInstance (c.comp i) (x := t) (y := 0)).trans
      (congrArg π (mul_eq_left.1 ((B.Z.real_add 0 0).symm.trans (by rw [add_zero])))))).trans (map_one ρ)
  have irr : ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1 := ⟨two_pos, fun V hV => by
    have k (x) : P.val *ᵥ (P⁻¹).val *ᵥ x = x := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    refine (ir (V.comap P.val.toLin') fun g x hx => ?_).imp (fun h => (Submodule.eq_bot_iff _).2 fun x hx => ?_) fun h => Submodule.eq_top_iff'.2 fun x => ?_
    · obtain ⟨z, rfl⟩ := on g
      have : (ρ z).1 *ᵥ _ ∈ V := hV z _ hx
      rw [ρv, toLin'_apply, mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one, ← mulVec_mulVec] at this
      exact this
    · rw [← k x, (Submodule.eq_bot_iff _).1 h ((P⁻¹).val *ᵥ x) (by rwa [← k x] at hx), mulVec_zero]
    · rw [← k x]; exact Submodule.eq_top_iff'.1 h ((P⁻¹).val *ᵥ x)⟩
  obtain ⟨-, -, β, μ, a, ε, A, D⟩ := h17 E 2 r
  obtain ⟨N, hN, ha⟩ : ∃ N > 0, ∀ p : ℕ, p.Prime → a p = Nat.factorization N p := by
    have (p : ℕ) : ∃ n : ℕ, if p.Prime then a p = n else n = 0 := by
      split_ifs with hp
      · obtain ⟨P, hP, m⟩ := above E hp
        exact (h30 E r P hP).imp fun n hn => (A p P hp hP.isPrime m).1.symm.trans hn
      · exact ⟨0, rfl⟩
    choose n hn using this
    have pr (p) (h : n p ≠ 0) : p.Prime := by_contra fun c => h (by simpa [c] using hn p)
    have fin : (Function.support n).Finite := ((show {p : Nat.Primes | ¬((a p : ℝ) = 0)}.Finite from D.1).image (↑)).subset fun p h =>
      ⟨⟨p, pr p h⟩, by have := hn p; rw [if_pos (pr p h)] at this; show ¬(a p : ℝ) = 0; simpa [this] using h, rfl⟩
    have s (p) (h : p ∈ (Finsupp.ofSupportFinite n fin).support) : p.Prime := pr p (Finsupp.mem_support_iff.1 h)
    refine ⟨(Finsupp.ofSupportFinite n fin).prod (· ^ ·), Finset.prod_pos fun p h => pow_pos (s p h).pos _, fun p hp => ?_⟩
    rw [Nat.prod_pow_factorization_eq_self s]
    simpa [hp, Finsupp.ofSupportFinite_coe] using hn p
  obtain ⟨m, inf⟩ := h18 E r μ D.2.2.1
  have fin (κ : ArchimedeanType) (e) (pa : e = 0 ∨ e = 1 ∧ κ.k = 0) (sh : κ.shifts e 1 = μ) (k : κ = .hol 0 ∧ AtInfinity r 0 ∨ κ = .maass 0 ∧ AtInfinity r (2 * (-1) ^ e)) :
      ∃ κ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b e ξ, Normal κ χ f b e ξ ∧ Belongs κ χ b r e := by
    obtain ⟨χ, f, b, ξ, h, -, hb⟩ := h29 κ ρ β e ε N hN pa st irr (by simpa only [Base.Data, tr, sh, fun p : Nat.Primes => ha p p.2, Rat.cast_natCast] using D)
    exact ⟨κ, N, χ, f, b, e, ξ, h, fun p P hp hP m => by rw [hb p hp]; exact (A p P hp hP m).imp_left (·.trans (ha p hp)), k⟩
  rcases m with rfl | rfl | rfl
  · exact fin (.maass 0) 0 (.inl rfl) (by simp [ArchimedeanType.shifts]) (.inr ⟨rfl, by simpa using inf⟩)
  · exact fin (.hol 0) 0 (.inl rfl) (by simp [ArchimedeanType.shifts]) (.inl ⟨rfl, by simpa using inf⟩)
  · exact fin (.maass 0) 1 (.inr ⟨rfl, rfl⟩) (by simp [ArchimedeanType.shifts]) (.inr ⟨rfl, by convert inf using 1; norm_num⟩)
end ArtinNewformBijection
open ArtinNewformBijection

theorem s_bij (B : Base) (h13 : AtkinLehner) (h17 : B.St_artin) (h18 : B.St_conj) (h29 : St_conv B) (h30 : St_int) : St_bij := fun E _ _ _ r ir => by
  let ε : E ≃ₐ[ℚ] (IsAlgClosed.lift : E →ₐ[ℚ] Qbar).fieldRange := AlgEquiv.ofInjectiveField _
  have := NumberField.of_ringEquiv _ _ ε.toRingEquiv
  have := IsGalois.of_algEquiv ε
  have er : (r.comp ε.autCongr.symm.toMonoidHom).comp ε.autCongr.toMonoidHom = r := MonoidHom.ext fun g => congrArg r (ε.autCongr.symm_apply_apply g)
  obtain ⟨κ, N, χ, f, b, e, ξ, h, A, k⟩ := ex B h17 h18 h29 h30 _ (r.comp ε.autCongr.symm.toMonoidHom) fun V hV => ir V fun g => by rw [← er]; exact hV (ε.autCongr g)
  have b₀ : Belongs κ χ b r e := er ▸ ⟨artin ε A, k.imp (.imp_right (inf ε)) (.imp_right (inf ε))⟩
  refine ⟨κ, N, χ, f, b, e, ξ, h, b₀, fun κ' M ψ g a e' ξ' h' b' => ?_, fun r' b' σ => ?_⟩
  · obtain rfl : κ' = κ := by
      rcases b₀.2 with ⟨rfl, x⟩ | ⟨rfl, x⟩ <;> rcases b'.2 with ⟨rfl, y⟩ | ⟨rfl, y⟩ <;> first | rfl | simpa using inf_eq x y
    refine ⟨rfl, h13.unique h' h ((eventually_gt_atTop (M + N)).mono fun p lt hp => ?_)⟩
    have x := good χ b hp (Nat.not_dvd_of_pos_of_lt h.pos (by omega))
    have y := good ψ a hp (Nat.not_dvd_of_pos_of_lt h'.pos (by omega))
    rw [same b₀.1 b'.1 hp] at x
    exact ⟨x.2.1.symm.trans y.2.1, x.2.2.symm.trans y.2.2⟩
  · obtain ⟨p, P, hp, d, hP, m, k⟩ := frob σ h.pos
    obtain ⟨_, x⟩ := (b₀.1 p P hp hP m).2 σ k
    obtain ⟨_, y⟩ := (b'.1 p P hp hP m).2 σ k
    rw [trace _ x (good χ b hp d).1, trace _ y (good χ b hp d).1]

end GeneralLinearForms.ClassicalNewforms
