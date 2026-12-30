import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing
structure Emb (M : Type) [Field M] [NumberField M] where
  e : ∀ (l : ℕ) [Fact l.Prime], HeightOneSpectrum (𝓞 M) → M →+* Ql l
  ind : ∀ (l : ℕ) [Fact l.Prime] (lam : HeightOneSpectrum (𝓞 M)), (l : 𝓞 M) ∈ lam.asIdeal →
    ∀ a : 𝓞 M, a ∈ lam.asIdeal ↔ ‖e l lam a‖ < 1
structure Sys (k : Fld) (M : Type) [Field M] [NumberField M] (n : ℕ) where
  S : Finset (HeightOneSpectrum (𝓞 k))
  Q : HeightOneSpectrum (𝓞 k) → M[X]
  r : ∀ (l : ℕ) [Fact l.Prime], HeightOneSpectrum (𝓞 M) → Rep n (Ol l)
  H : (k →+* AlgebraicClosure M) → Multiset ℤ
section
variable {k : Fld} [NumberField k] {M : Type} [Field M] [NumberField M] {n : ℕ}
structure Sys.IsWeaklyCompatibleSystem (E : Emb M) (R : Sys k M n) : Prop where
  mon : ∀ v ∉ R.S, (R.Q v).Monic ∧ (R.Q v).natDegree = n
  rep : ∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal →
    IsRep (Gal k) (R.r l lam) ∧ IsSemisimpleOn₂ (Gal k) (gen (R.r l lam))
  ne : ∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal → ∀ P hP, (ptk k P hP).v ∉ R.S →
    (l : Zb) ∉ P → Unram k P (gen (R.r l lam)) ∧ ∀ φ, IsFrob k P φ →
      (gen (R.r l lam) φ⁻¹).val.charpoly = (R.Q (ptk k P hP).v).map (E.e l lam)
  dR : ∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal → ∀ P hP, (l : Zb) ∈ P →
    (∃ h, PadicHodge.deRhamWithHodgeTateWeights n l k P (R.r l lam) h) ∧ ((ptk k P hP).v ∉ R.S → PadicHodge.cris n l k P (R.r l lam))
  card : ∀ τ, (R.H τ).card = n
  ht : ∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal → ∀ j : AlgebraicClosure M →+* Ql l,
    j.comp (algebraMap M _) = E.e l lam → ∀ τ, PadicHodge.ht k (gen (R.r l lam)) (j.comp τ) = R.H τ
def Sys.Reg (R : Sys k M n) : Prop := ∀ τ, (R.H τ).Nodup
def Sys.Irr (R : Sys k M n) : Prop := ∃ 𝓛, HasDirichletDensityOne 𝓛 ∧ ∀ (l : ℕ) [Fact l.Prime] lam,
  (l : 𝓞 M) ∈ lam.asIdeal → l ∈ 𝓛 → AutomorphyLiftingStatement.Irr (Gal k) (gen (R.r l lam))
end
def IsSub {n m l : ℕ} [Fact l.Prime] (H : Subgroup G) (s : Rep m (Ol l)) (r : Rep n (Ol l)) : Prop :=
  IsRep H s ∧ ∃ A : Matrix (Fin n) (Fin m) (Ql l), Function.Injective A.mulVec ∧
    ∀ g ∈ H, (gen r g).val * A = A * (gen s g).val
def ResidualIrreducibilityDensityOneRegular : Prop := ∀ (n : ℕ) (k : Fld) [NumberField k] (M : Type) [Field M] [NumberField M] (E : Emb M)
  (R : Sys k M n), R.IsWeaklyCompatibleSystem E → R.Reg → ∃ 𝓛, HasDirichletDensityOne 𝓛 ∧ ∀ (l : ℕ) [Fact l.Prime] lam,
    (l : 𝓞 M) ∈ lam.asIdeal → l ∈ 𝓛 → ∀ (m : ℕ) (s : Rep m (Ol l)), IsSub (Gal k) s (R.r l lam) →
      Irr (Gal k) (gen s) → Irr (Gal k ⊓ Gal (cyc l)) (red s)
def PolMu {n l : ℕ} [Fact l.Prime] (k : Fld) (r : Rep n (Ql l)) (μ : Rep 1 (Ql l)) : Prop :=
  ∀ c, IsCx c → ∃ J : Matrix (Fin n) (Fin n) (Ql l), J.IsSymm ∧ J.det ≠ 0 ∧
    ∀ g ∈ Gal k, (r g).valᵀ * J * (r (c * g * c)).val = (μ g).val 0 0 • J
def CompatibleSystemPotAutomorphyTotallyReal : Prop := ∀ (n : ℕ) (F : Fld) [NumberField F] (M : Type) [Field M] [NumberField M] (E : Emb M)
  (R : Sys F M n) (μ : Sys F M 1), 0 < n → IsTotallyReal F → R.IsWeaklyCompatibleSystem E → μ.IsWeaklyCompatibleSystem E → μ.S = R.S → (∃ w, ∀ τ, μ.H τ = {w}) →
  (∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal → PolMu F (gen (R.r l lam)) (gen (μ.r l lam))) →
  R.Reg → R.Irr → ∃ (π : FC n) (i : M →+* ℂ), GalOver F π.k ∧ IsTotallyReal π.k ∧ π.π.IsRegularAlgebraic ∧
    ∀ P hP, (ptk F P hP).v ∉ R.S → (π.loc P hP).Sph ∧ polyOf (SymmetricPowerDeduction.Loc.sat (π.normalizedTwistParameter P hP)) =
      polyOf (((R.Q (ptk F P hP).v).map i).roots.map (· ^ relativeResidueDegree₂ F π.k P))
section
variable {n l : ℕ} [Fact l.Prime]
def kE (E : Cf l) : Subfield (kl l) := Subfield.closure (rs E).range
def residueMapToResidueField (E : Cf l) : OE E →+* kE E := (rs E).codRestrict _ fun o => Subfield.subset_closure ⟨o, rfl⟩
def oE (E : Cf l) : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right
def IsAdequateSubgroup {K : Type} [Field K] (S : Set (GL (Fin n) K)) : Prop :=
  (∀ c : GL (Fin n) K → K, (∀ g ∈ S, ∀ h ∈ S, c (g * h) = c g + c h) → ∀ g ∈ S, c g = 0) ∧
  (∀ c : GL (Fin n) K → Matrix (Fin n) (Fin n) K,
    (∀ g ∈ S, ∀ h ∈ S, ∃ a : K, c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) →
    ∃ X, ∀ g ∈ S, ∃ a : K, c g = g.val * X * g⁻¹.val - X + a • 1) ∧
  ∀ V : Submodule K (Matrix (Fin n) (Fin n) K), V ≠ ⊥ → (∀ g ∈ S, ∀ x ∈ V, g.val * x * g⁻¹.val ∈ V) →
    (∀ V' ≤ V, (∀ g ∈ S, ∀ x ∈ V', g.val * x * g⁻¹.val ∈ V') → V' = ⊥ ∨ V' = V) →
    ∃ σ ∈ S, Module.End.IsSemisimple σ.val.mulVecLin ∧ ∃ (α : K) (e : Matrix (Fin n) (Fin n) K),
      Module.End.HasEigenvalue σ.val.mulVecLin α ∧ e * e = e ∧ e * σ.val = σ.val * e ∧
      (∀ v, e *ᵥ v = v ↔ σ.val *ᵥ v = α • v) ∧ ∃ x ∈ V, (e * x).trace ≠ 0
abbrev ContinuousLocalEmbedding (x : Pt) (l : ℕ) [Fact l.Prime] : Type := {τ : x.K →+* Ql l // Continuous τ}
def IsOrdinaryAtPlace (E : Cf l) (x : Pt) (ρ : Rep n (OE E)) : Prop :=
  ∃ (lam : ContinuousLocalEmbedding x l → Fin n → ℤ) (X : GL (Fin n) (OE E)), (∀ τ, Antitone (lam τ)) ∧
    (∀ g ∈ x.D, (X * ρ g * X⁻¹).val.BlockTriangular id) ∧ ∀ᶠ α : x.Kˣ in nhds 1, ∀ w : x.W,
      weilReciprocityMap x w = α → ∀ i, (((X * ρ w * X⁻¹).val i i : OE E) : Ql l) =
        ∏ᶠ τ : ContinuousLocalEmbedding x l, τ.1 α ^ (-(lam τ i.rev + i.val))
end
def ThorneOrdinaryAutomorphyLiftingAdequate : Prop := ∀ (n : ℕ) (F E₀ : Fld) [NumberField ↥(F ⊔ E₀)] (l : ℕ) [Fact l.Prime] (E : Cf l)
  (ρ ρ' : Rep n (OE E)) ι (π : FC n), 0 < n → l ≠ 2 → TR F → ImaginaryQuadratic E₀ → FiniteDimensional ℚ_[l] E →
  (∀ j : ↥(F ⊔ E₀) →+* Ql l, ∀ a, j a ∈ E) → IsRep (Gal (F ⊔ E₀)) (push (oE E) ρ) →
  Polar F E₀ (push (oE E) ρ) → UnrAE (F ⊔ E₀) (gen (push (oE E) ρ)) →
  (∀ v : HeightOneSpectrum (𝓞 ↥(F ⊔ E₀)), (l : 𝓞 ↥(F ⊔ E₀)) ∈ v.asIdeal → IsOrdinaryAtPlace E (ptV (F ⊔ E₀) v) ρ) →
  Irr (Gal (F ⊔ E₀)) (red (push (oE E) ρ)) →
  IsAdequateSubgroup (push (residueMapToResidueField E) ρ '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) → NoZeta l (F ⊔ E₀) →
  IsRep (Gal (F ⊔ E₀)) (push (oE E) ρ') → π.k = F ⊔ E₀ → π.IsRegularAlgebraicConjSelfDualCM →
  Iso (Gal (F ⊔ E₀)) (gen (push (oE E) ρ')) (gen (π.r l ι)) →
  (∀ g ∈ Gal (F ⊔ E₀), push (residueMapToResidueField E) ρ g = push (residueMapToResidueField E) ρ' g) → π.IsIotaOrdinary l ι →
  ∃ (ι' : Ql l ≃+* ℂ) (π' : FC n), π'.k = F ⊔ E₀ ∧ π'.π.IsRegularAlgebraic ∧ ∀ P hP, (l : Zb) ∉ P →
    ∀ w ∈ WW (F ⊔ E₀) P, ι' (gen (push (oE E) ρ) w).val.trace = chP (π'.pt P hP) (π'.normalizedTwistParameter P hP) w
def Cusp.IsFin {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (ρ : Rp (FiniteAdelicGLAwayFrom (K := K) ∅ n)) :
    Prop := ρ.Good ∧ ∃ j : ρ.Y →ₗ[ℂ] (GA K (Fin n) → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π.fin) ∧
  ∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (1, g.1) (j y)
def Clozel' : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) ρ, π.IsRegularAlgebraic → π.IsFin ρ →
  (∃ (M : IntermediateField ℚ ℂ) (I : Type) (b : Module.Basis I ℂ ρ.Y), FiniteDimensional ℚ M ∧
    ∀ g i j, b.repr (ρ.π g (b i)) j ∈ M) ∧
  ∀ σ : ℂ ≃+* ℂ, ∃ (π' : Cusp K (Fin n)) (ρ' : _), π'.IsFin ρ' ∧ IsAutC σ ρ ρ' ∧
    ∀ τ, π'.inf τ = π.inf (σ.symm.toRingHom.comp τ)
end AutomorphicRepresentationsGL
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open AutomorphyLiftingStatement
section
variable {L : Type} [Field L] {K : Subfield L} {n : ℕ}
theorem ex_retr (K : Subfield L) {t : L} (ht : t ≠ 0) : ∃ p : L →ₗ[K] K, (∀ a : K, p a = a) ∧ p t ≠ 0 := by
  obtain ⟨p, hp⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hp : ∀ a : K, p a = a := fun a => LinearMap.congr_fun hp a
  by_cases h : p t = 0
  swap; · exact ⟨p, hp, h⟩
  obtain ⟨q, q1, q2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (Algebra.linearMap K L))
    (x := t) (by rintro ⟨a, rfl⟩; exact ht (by rw [show a = 0 from (hp a).symm.trans h, map_zero])) inferInstance
  refine ⟨p + q, fun a => ?_, by simpa [h] using q1⟩
  have : q a = 0 := by rw [← Submodule.mem_bot (R := K), ← q2]; exact ⟨a, ⟨a, rfl⟩, rfl⟩
  simp [hp, this]
variable (p : L →ₗ[K] K)
theorem p_left {a b c : Type} [Fintype b] (A : Matrix a b K) (M : Matrix b c L) :
    (A.map K.subtype * M).map p = A * M.map p := by
  ext i j
  simp only [map_apply, mul_apply, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => p.map_smul (A i x) (M x j))
theorem p_right {a b c : Type} [Fintype b] (M : Matrix a b L) (A : Matrix b c K) :
    (M * A.map K.subtype).map p = M.map p * A := by
  ext i j
  simp only [map_apply, mul_apply, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by
    rw [mul_comm, mul_comm (p _)]; exact p.map_smul (A x j) (M i x))
theorem p_smul (a : K) (M : Matrix (Fin n) (Fin n) L) : ((a : L) • M).map p = a • M.map p := by
  ext i j; exact congrArg _ (p.map_smul a (M i j))
theorem p_scal (a : L) : (a • (1 : Matrix (Fin n) (Fin n) L)).map p = p a • 1 := by
  ext i j; by_cases h : i = j <;> simp [h]
end
variable {n l : ℕ} [Fact l.Prime] {K : Subfield (kl l)}
theorem char_kl : CharP (kl l) l := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (IsLocalRing.residue (Ol l)), IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff, ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
  show Valued.v ((l : ℕ) : Ql l) < 1
  rw [PadicAlgCl.valuation_p]
  have := (Fact.out : l.Prime).one_lt
  rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)
theorem isAdequateSubgroup_of_adequate_map {S : Set (GL (Fin n) K)} (h : Adequate (GeneralLinearGroup.map K.subtype '' S))
    (eig : ∀ σ ∈ S, ∀ α : kl l, (σ.val.map K.subtype).charpoly.IsRoot α → α ∈ K) : IsAdequateSubgroup S := by
  set f : GL (Fin n) K →* GL (Fin n) (kl l) := GeneralLinearGroup.map K.subtype
  have fv : ∀ g, (f g).val = g.val.map K.subtype := fun _ => rfl
  have fi : ∀ g, (f g)⁻¹.val = g⁻¹.val.map K.subtype := fun g => by rw [← map_inv]; rfl
  have mi : Function.Injective fun A : Matrix (Fin n) (Fin n) K => A.map K.subtype :=
    Matrix.map_injective Subtype.val_injective
  have inj : Function.Injective f := fun a b e => Units.ext (mi (congrArg Units.val e))
  have s := Function.leftInverse_invFun inj
  set r := Function.invFun f
  obtain ⟨p₀, hp₀, -⟩ := ex_retr K one_ne_zero
  have pm : ∀ (p : kl l →ₗ[K] K), (∀ a : K, p a = a) → ∀ {a b : Type} (A : Matrix a b K),
      (A.map K.subtype).map p = A := fun p hp _ _ A => by ext i j; exact congrArg _ (hp _)
  refine ⟨fun c hc g hg => ?_, fun c hc => ?_, fun V V0 st mn => ?_⟩
  · have := h.1 (fun x => c (r x)) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, s, s, s, hc a ha b hb]; rfl) _ ⟨g, hg, rfl⟩
    rw [s] at this; exact Subtype.ext this
  · obtain ⟨X, hX⟩ := h.2.1 (fun x => (c (r x)).map K.subtype) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨t, e⟩ := hc a ha b hb
      refine ⟨t, ?_⟩
      rw [← map_mul, s, s, s, e, fv, fi, ← Matrix.map_mul, ← Matrix.map_mul]
      ext i j; by_cases h : i = j <;> simp [h])
    refine ⟨X.map p₀, fun g hg => ?_⟩
    obtain ⟨t, e⟩ := hX _ ⟨g, hg, rfl⟩
    have := congrArg (·.map p₀) e
    simp only [pm p₀ hp₀, fv, fi, Matrix.map_add _ p₀.map_add, Matrix.map_sub _ p₀.map_sub, p_left, p_right,
      p_scal] at this
    exact ⟨_, by rwa [s g] at this⟩
  let W₀ : Submodule (kl l) (Matrix (Fin n) (Fin n) (kl l)) := Submodule.span _ 
    ((fun A : Matrix (Fin n) (Fin n) K => A.map K.subtype) '' V)
  let St : Submodule (kl l) (Matrix (Fin n) (Fin n) (kl l)) → Prop := fun W =>
    ∀ g ∈ f '' S, ∀ x ∈ W, g.val * x * g⁻¹.val ∈ W
  have s0 : St W₀ := by
    rintro _ ⟨g, hg, rfl⟩ x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, st g hg y hy, by simp only [fv, fi, Matrix.map_mul]⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm, smul_mul_assoc]; exact W₀.smul_mem a b
  have n0 : W₀ ≠ ⊥ := by
    obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff V).1 V0
    exact (Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨u, hu, rfl⟩, fun e => u0 (mi (by simpa using e))⟩
  obtain ⟨W, hW⟩ := exists_minimal_of_wellFoundedLT (fun W => W ≤ W₀ ∧ W ≠ ⊥ ∧ St W) ⟨W₀, le_rfl, n0, s0⟩
  obtain ⟨_, ⟨σ, hσ, rfl⟩, ho, α, e, e1, e2, e3, e4, x, hx, ht⟩ := h.2.2 W hW.1.2.1 hW.1.2.2
    fun V' le st => or_iff_not_imp_left.2 fun n => le.antisymm (hW.2 ⟨le.trans hW.1.1, n, st⟩ le)
  obtain ⟨y, hy, ty⟩ : ∃ y ∈ V, (e * y.map K.subtype).trace ≠ 0 := by
    by_contra! c
    refine ht ?_
    have := hW.1.1 hx
    clear hx ht
    induction this using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact c y hy
    | zero => simp
    | add x y _ _ a b => simp [mul_add, a, b]
    | smul a x _ b => simp [b]
  have hα : α ∈ K := eig σ hσ α (by
    rw [Polynomial.IsRoot, eval_charpoly]
    by_contra d
    have : (scalar (Fin n) α - σ.val.map K.subtype) * e = 0 := by rw [sub_mul, ← fv, e2]; simp [smul_eq_diagonal_mul]
    rw [(isUnit_iff_isUnit_det _).2 (Ne.isUnit d) |>.mul_right_eq_zero] at this
    simp [this] at ty)
  lift α to K using hα
  obtain ⟨p, hp, pt⟩ := ex_retr K ty
  have f2 : σ.val * e.map p = α • e.map p := by rw [← p_left, ← fv, e2, p_smul]
  have f3 : e.map p * σ.val = α • e.map p := by rw [← p_right, ← fv, e3, p_smul]
  have f4 : ∀ v, σ.val *ᵥ v = α • v → e.map p *ᵥ v = v := fun v hv => by
    have := e4 (fun i => v i) (funext fun i => by
      have := congrArg K.subtype (congrFun hv i)
      simpa [fv, mulVec, dotProduct] using this)
    funext i
    rw [← hp (v i), ← congrFun this i]
    simp only [mulVec, dotProduct, map_sum, map_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_comm (e i j)]; exact (p.map_smul (v j) (e i j)).symm
  have f5 : ∀ v, σ.val *ᵥ (e.map p *ᵥ v) = α • (e.map p *ᵥ v) := fun v => by
    rw [mulVec_mulVec, f2, smul_mulVec]
  have f6 : (e.map p * y).trace ≠ 0 := by
    rw [← p_right]; simpa [trace] using pt
  refine ⟨σ, hσ, ?_, α, e.map p, ?_, ext_iff_mulVec.2 fun v => ?_, f3.trans f2.symm,
    fun v => ⟨fun a => a ▸ f5 v, f4 v⟩, y, hy, f6⟩
  · have := char_kl (l := l)
    have c : ((orderOf σ : ℕ) : K) ≠ 0 := fun c => ho (by
      rw [orderOf_injective f inj, ← CharP.cast_eq_zero_iff (kl l) l]; simpa using congrArg K.subtype c)
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C 1 c one_ne_zero).squarefree ?_
    have : σ.val.mulVecLin = toLinAlgEquiv' σ.val := rfl
    rw [this, Polynomial.aeval_algHom_apply]
    simp [← Units.val_pow_eq_pow_val]
  · obtain ⟨v, hv⟩ : ∃ v, e.map p *ᵥ v ≠ 0 := by
      by_contra! c
      exact f6 (by rw [show e.map p = 0 from ext_iff_mulVec.2 fun v => by simp [c]]; simp)
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (f5 v), hv⟩
  · rw [← mulVec_mulVec]; exact f4 _ (f5 v)
end AutomorphicRepresentationsGL.LB
end
end
