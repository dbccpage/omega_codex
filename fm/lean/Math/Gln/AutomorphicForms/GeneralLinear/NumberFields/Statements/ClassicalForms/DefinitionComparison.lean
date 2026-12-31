import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ModularityTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.AdelicLevel

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Classical2

section
open FiniteCoverTheory.Rational GeneralLinearForms.Examples₂ GeneralLinearForms.Examples₂.Lift GeneralLinearForms.Main.Top
theorem part_one {y : G ℚ 2} (z : ∀ a b, ((y.val - 1) a b).1 = 0) : part y = 1 := by
  ext a b
  have r : Automorphic.Example.real ((y.val - 1) a b) = 0 := by
    change InfinitePlace.Completion.extensionEmbeddingOfIsReal (v := Rat.infinitePlace) (IsTotallyReal.isReal _) (((y.val - 1) a b).1 Rat.infinitePlace) = _
    rw [z]; exact map_zero _
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at r
  rw [part_apply, r]
  by_cases c : a = b <;> simp [Matrix.one_apply, c]
theorem sub_jFin (v : Pl ℚ) (k : GeneralLinearAtPlace v 2) (a b) : ((finitePlaceEmbedding v k).val - 1) a b = (0, RestrictedProduct.single (fun w : Pl ℚ => w.adicCompletionIntegers ℚ) v ((k.val - 1) a b)) :=
  add_sub_cancel_left ((1 : Matrix (Fin 2) (Fin 2) (Ad ℚ)) a b) _
theorem mult {v : Pl ℚ} {k : GeneralLinearAtPlace v 2} {a b} {N : ℕ} (h : ‖(k.val - 1) a b‖ ≤ ‖(N : v.adicCompletion ℚ)‖) : ((finitePlaceEmbedding v k).val - 1) a b ∈ GaussianFoundations.Ideles.multiples ℚ N := fun w => by
  rw [sub_jFin]
  change ‖RestrictedProduct.single (fun w : Pl ℚ => w.adicCompletionIntegers ℚ) v ((k.val - 1) a b) w‖ ≤ _
  rcases eq_or_ne w v with rfl | n
  · simpa using h
  · simp [n]
theorem level_jFin {N : ℕ} [NeZero N] {v : Pl ℚ} {k : GeneralLinearAtPlace v 2} (o : k ∈ KO v 2) (h : ∀ a b : Fin 2, a.val + 1 = 2 → ‖(k.val - 1) a b‖ ≤ (q v)⁻¹ ^ N.factorization (nm v)) :
    finitePlaceEmbedding v k ∈ level N := by
  have i {k : GeneralLinearAtPlace v 2} (o : k ∈ KO v 2) (a b) : ((finitePlaceEmbedding v k).val - 1) a b ∈ GaussianFoundations.Ideles.multiples ℚ 1 := mult (by
    rw [Nat.cast_one, norm_one, Matrix.sub_apply, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (((adelicAnalysis_aux_three_holds ℚ 2).ko v k).1 o a b).1 ?_)
    by_cases c : a = b <;> simp [Matrix.one_apply, c])
  obtain ⟨ϖ, u⟩ : ∃ ϖ, Unif v ϖ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  have e : (q v)⁻¹ ^ N.factorization (nm v) = ‖(N : v.adicCompletion ℚ)‖ := by
    rw [← Least.SphericalCharacterParity.nrm_level (NeZero.ne N) (p := nm v) rfl u, norm_pow, (((adelic_analysis_basis_statement ℚ).nrm v _).2.1 1).1 u]; simp
  refine ⟨(level_of_near (N := 1) (i o) (map_inv (finitePlaceEmbedding v) k ▸ i (inv_mem o)) (by rw [part_one fun a b => by rw [sub_jFin]]; simp)).1, ?_, ?_⟩
  · have m := mult ((h 1 0 rfl).trans e.le)
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), ← Int.cast_zero (R := Ad ℚ)] at m
    exact (res_eq m).trans Int.cast_zero
  · have m := mult ((h 1 1 rfl).trans e.le)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, ← Int.cast_one (R := Ad ℚ)] at m
    exact (res_eq m).trans Int.cast_one
theorem lift {N : ℕ} {χ : DirichletCharacter ℂ N} {b : ℕ → ℂ} {s : ℂ} {k : ℤ} {f : ℍ → ℂ} (G : Examples₂.Good χ b s k f) : ∃ φ, IsAdelisation₂ χ b s k f φ ∧ OfLevel N φ := by
  have := NeZero.of_pos G.1
  have H := G.2.2
  obtain ⟨φ, L⟩ := H.exists_lift
  obtain ⟨E, rfl, l, e⟩ := L.exists_eigenform H
  obtain ⟨c, S⟩ := s_one ℚ E
  let F : RamanujanSelberg.Form ℚ := ⟨2, two_pos, E.φ, c⟩
  have sat (v : Pl ℚ) (n : ¬nm v ∣ N) : Sat v E.φ (Examples₂.two (b (nm v)) (χ (nm v))) := by
    have := S v (l ▸ mt dvd_level_iff.1 n)
    rwa [← two_eq, (e v).1, (e v).2] at this
  have inf (τ : ℚ →+* ℂ) : RamanujanSelberg.HasInfinitesimalCharacter τ E.φ {s, -s} := (s_ClassicalMaassForms_St_q2 2 τ
    (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal _)) E.φ).1 _ (infAt _ _ L (s_cut N χ b s k f G)) τ
  refine ⟨E.φ, ⟨c, fun w e g p => ?_, fun w e k0 o a d g => ?_, fun v a n => ⟨fun h => ?_, fun h => h ▸ sat v n⟩, fun τ l => ⟨fun h => ?_, fun h => h ▸ inf τ⟩⟩, ?_⟩
  · rw [L.eq (level_jInf w e N p), part_jInf, turn_eq k f p]
  · obtain ⟨y, p, t⟩ := exists_left w e L g
    have t1 := t 1 (by simp)
    rw [map_one, mul_one, mul_one] at t1
    have q : 0 < (y * o).val.det := by rw [Units.val_mul, Matrix.det_mul, d, mul_one]; exact p
    rw [t o (by rw [d]; exact one_pos), t1, turn_eq k f p, turn_eq k f q, k0, zpow_zero, zpow_zero, mul_smul, rot_I a d]
  · exact satake_uniqueness ℚ F v _ _ h (sat v n)
  · obtain ⟨M, -, u⟩ := (exact_transfers_aux_one ℚ).2.2.2.1 F (fun v => Examples₂.two (b (nm v)) (χ (nm v))) ((eventually_not_dvd N).mono sat)
    exact (u τ _ h).trans (u τ _ (inf τ)).symm
  have fix y (m : y ∈ level N) (z : ∀ a b, ((y.val - 1) a b).1 = 0) g : E.φ (g * y) = E.φ g := by
    obtain ⟨γ, u, n, rfl⟩ := exists_level N g
    rw [mul_assoc, L γ _ (mul_mem n m), L γ _ n, map_mul, part_one z, mul_one]
  exact ⟨mem_of_superset ((isOpen_level (N := N)).mem_nhds (one_mem _)) fix, fun v k o h => fix _ (level_jFin o h) fun a b => by rw [sub_jFin]⟩
end

def Kind.nf : Kind → ClassicalNewforms.ArchimedeanType | .hol w => .hol w | .maass t => .maass t
theorem nf_surj : Function.Surjective Kind.nf := by
  rintro (w | t)
  exacts [⟨.hol w, rfl⟩, ⟨.maass t, rfl⟩]
theorem nf_inj : Function.Injective Kind.nf := by
  rintro (w | t) (w' | t') h <;> simp_all [Kind.nf]

variable (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (b : ℕ → ℂ)
theorem maass_iff (μ) : IsMaassForm χ μ f ↔ FiniteCoverTheory.Statement.IsMaassForm χ μ f :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩
theorem k_eq : κ.k = κ.nf.k := by cases κ <;> rfl
theorem shifts_eq (e m) : κ.shifts e m = κ.nf.shifts e m := by cases κ <;> rfl
theorem form_iff : IsForm κ χ f ↔ ClassicalNewforms.IsForm κ.nf χ f := by
  cases κ
  exacts [.rfl, maass_iff ..]
theorem hecke_eq : hecke κ χ f = ClassicalNewforms.hecke κ.nf χ f := by cases κ <;> rfl
theorem oldForms_eq_newforms_oldForms (M) : oldForms κ M = ClassicalNewforms.oldForms κ.nf M := by
  simp only [oldForms, form_iff]; rfl
theorem pet_eq_nf_pet : peterssonIntegral₂ κ = ClassicalNewforms.peterssonIntegral κ.nf := by cases κ <;> rfl
theorem eigen_iff : IsEigenform κ χ f b ↔ ClassicalNewforms.IsEigen κ.nf χ f b :=
  ⟨fun h => ⟨h.1, (form_iff ..).1 h.2, h.3, hecke_eq κ χ f ▸ h.4⟩, fun h => ⟨h.1, (form_iff ..).2 h.2, h.3, hecke_eq κ χ f ▸ h.4⟩⟩
theorem new_iff : IsNew κ χ f b ↔ ClassicalNewforms.IsNew κ.nf χ f b :=
  ⟨fun h => ⟨(eigen_iff ..).1 h.1, by rw [← oldForms_eq_newforms_oldForms, ← pet_eq_nf_pet]; exact h.2⟩, fun h => ⟨(eigen_iff ..).2 h.1, by rw [oldForms_eq_newforms_oldForms, pet_eq_nf_pet]; exact h.2⟩⟩
theorem normal_iff (e η) : Normal κ χ f b e η ↔ ClassicalNewforms.Normal κ.nf χ f b e η := by
  cases κ <;> exact ⟨fun h => ⟨(new_iff ..).1 h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨(new_iff ..).2 h.1, h.2, h.3, h.4, h.5⟩⟩
theorem sign_eq (e η) : sign κ e η = ClassicalNewforms.sign κ.nf e η := by cases κ <;> rfl
theorem roots_eq : roots χ b = ClassicalNewforms.roots χ b := rfl
theorem sym_eq : symmetric = ClassicalNewforms.sym := rfl
theorem complete_eq : Complete = ClassicalNewforms.Complete := rfl
theorem belongs_iff {E : Type} [Field E] [NumberField E] (r : Gal(E/ℚ) →* GL (Fin 2) ℂ) (e) : Belongs κ χ b r e ↔ ClassicalNewforms.Belongs κ.nf χ b r e :=
  and_congr .rfl (or_congr (and_congr (nf_inj.eq_iff (b := .hol 0)).symm .rfl) (and_congr (nf_inj.eq_iff (b := .maass 0)).symm .rfl))
theorem isAdelisation₂_iff (s k φ) : IsAdelisation₂ χ b s k f φ ↔ Examples₂.IsAdelisation χ b s k f φ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem atkinLehner : AtkinLehner := by
  have h := ClassicalNewforms.newforms.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [new_iff, normal_iff, form_iff, eigen_iff, oldForms_eq_newforms_oldForms, shifts_eq, sign_eq]
  exacts [h.normal, h.equation, h.span, h.source, h.unique, h.tfae]

theorem newforms : Newforms := by
  obtain ⟨-, h3, h7, h9, h5, h0⟩ := ClassicalNewforms.newforms
  refine ⟨atkinLehner, fun κ N χ f b e η n k => ?_, fun E _ _ _ r i => ?_, fun κ N χ f b e η n => h9 _ _ _ _ _ _ _ ((normal_iff ..).1 n), fun κ N f b e η s n => ?_,
    fun N f s h => h0 N f s ((maass_iff ..).1 h)⟩
  · obtain ⟨E, _, _, _, r, a, i, c⟩ := h3 _ _ _ _ _ _ _ ((normal_iff ..).1 n) (k.imp (congrArg Kind.nf) (congrArg Kind.nf))
    exact ⟨E, _, _, ‹_›, r, a, ⟨two_pos, i⟩, (belongs_iff ..).2 c⟩
  · obtain ⟨κ, N, χ, f, b, e, η, n, c, u, t⟩ := h7 E r i.2
    obtain ⟨κ, rfl⟩ := nf_surj κ
    exact ⟨κ, N, χ, f, b, e, η, (normal_iff ..).2 n, (belongs_iff ..).2 c, fun κ' M ψ g a e' η' n' c' =>
      (u _ M ψ g a e' η' ((normal_iff ..).1 n') ((belongs_iff ..).1 c')).imp_left (@nf_inj _ _), fun r' c' => t r' ((belongs_iff ..).1 c')⟩
  · simp only [shifts_eq]
    exact h5 _ _ _ _ _ _ s ((normal_iff ..).1 n)

theorem maassEigen {μ} (h : IsMaassForm χ μ f) (ne : f ≠ 0) (ei : ∀ p : ℕ, p.Prime → ¬p ∣ N → hecke (.maass 0) χ f p = b p • f) :
    FiniteCoverTheory.Statement.IsMaassEigenform χ μ f b := ⟨(maass_iff ..).1 h, ne, fun p hp d z => by
  have := congrFun (ei p hp d) z
  have z0 := Examples₂.natSqrt_ne_zero_of_ne_zero hp.ne_zero
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  simp only [hecke, Kind.k, zero_sub, zpow_neg, zpow_one, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, div_eq_div_iff z0 (inv_ne_zero z0)]
  have := Examples₂.natSqrt_sq_eq p
  simp only [Examples₂.rt] at this z0
  field_simp
  rw [this, mul_comm]⟩

theorem dictionary : AutomorphicFormDictionary := by
  have m : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) (s : ℂ) f (b : ℕ → ℂ), IsMaassForm χ (1 / 4 - s ^ 2) f → f ≠ 0 → (∀ p : ℕ, p.Prime → ¬p ∣ N → hecke (.maass 0) χ f p = b p • f) →
      (∃ φ, IsAdelisation₂ χ b s 0 f φ ∧ OfLevel N φ) ∧ IsMaass χ b s fun g => f (g • UpperHalfPlane.I) := fun N n χ s f b h ne ei =>
    have := NeZero.of_pos n
    ⟨lift ⟨n, h.smooth, FiniteCoverTheory.Rational.maass_onGroup (maassEigen χ f b h ne ei)⟩, (Examples₂.dictionary.maass N n χ s f b (maassEigen χ f b h ne ei)).2⟩
  refine ⟨fun κ N χ f b h => ?_, m⟩
  cases κ with
  | maass t => exact (m N h.pos χ (t * I) f b (by convert h.form using 1; rw [mul_pow, I_sq]; ring_nf; rfl) h.ne h.eigen).1
  | hol w =>
    obtain ⟨⟨g, rfl⟩, k⟩ := h.form
    have := NeZero.of_pos h.pos
    have H : FiniteCoverTheory.Statement.IsHolomorphicEigenform χ g (fun p => b p * rt p ^ w) := ⟨fun γ hγ z => (k γ hγ z).trans (by norm_cast),
      fun z => h.ne (by rw [z]; rfl), fun p hp d z => by
        have := congrFun (h.eigen p hp d) z
        simp only [hecke, Kind.k, add_sub_cancel_right, zpow_natCast, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [div_eq_iff (pow_ne_zero _ (Examples₂.natSqrt_ne_zero_of_ne_zero hp.ne_zero))] at this
        rw [this]; ring⟩
    obtain ⟨φ, a, o⟩ := lift ⟨h.pos, fun _ y => (((UpperHalfPlane.mdifferentiable_iff.1 g.holo').analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds y)).contDiffAt.restrict_scalars ℝ).contDiffWithinAt, FiniteCoverTheory.Rational.holomorphic_onGroup H⟩
    refine ⟨φ, ⟨a.1, a.2, a.3, fun v x d => (a.4 v x d).trans ?_, fun τ l => (a.5 τ l).trans ?_⟩, o⟩
    · simp only [add_sub_cancel_right, zpow_natCast]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (Examples₂.natSqrt_ne_zero_of_ne_zero (Examples₂.prime_placeNorm v).ne_zero))]
    · simp [Kind.s]

theorem examples : Examples := by
  have h := Examples₂.forms
  refine ⟨?_, ?_, Examples₂.quarterAndConditionalExamples_holds.1, fun K _ _ n hn => ⟨h.every K n hn, ?_⟩, h.sharp, h.constant⟩
  · simp only [isAdelisation₂_iff]; exact h.weightOne
  · simp only [isAdelisation₂_iff]; exact h.maass
  · obtain ⟨f, e, g, -⟩ := h.every K n hn
    obtain ⟨σ, s, -⟩ := Form.ex f g
    exact ⟨σ, (Sigma.mk.inj ((Form.same σ f g).1 s)).1.trans e⟩

end GeneralLinearForms.MainStatements₂.Classical2
