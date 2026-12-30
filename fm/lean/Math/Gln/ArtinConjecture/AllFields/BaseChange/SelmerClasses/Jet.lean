import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Euler
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.JacobiFormula
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {Ω ι : Type} [Field Ω] [Fintype ι] {f : ι → F.G → ℤ_[p]}
open AuxiliaryPrimeTowers

theorem AuxiliaryPrimeTowers.isFn_iff {f : F.G → ℤ_[p]} : S.IsFn f ↔ Continuous f ∧ ∀ g g', S.toCl g = S.toCl g' → f g = f g' := by
  refine ⟨by rintro ⟨c, rfl⟩; exact ⟨c.continuous.comp S.toCl.continuous, fun _ _ => congrArg c⟩, fun ⟨c, h⟩ => ?_⟩
  have e : f = (f ∘ S.out) ∘ S.toCl := funext fun g => h _ _ (S.toCl_out _).symm
  exact ⟨⟨_, (S.toCl.continuous.isClosedMap.isQuotientMap S.toCl.continuous (toCl_surjective _ _)).continuous_iff.2 (c.congr (congrFun e))⟩, e⟩

theorem AuxiliaryPrimeTowers.isJet_dir {r : ℕ} {η : Fin r → F.G → ℤ_[p]} (h : ∀ i, IsDir S (η i)) (hi : LinearIndependent (ZMod p) fun i => bar (η i)) :
    IsJet S (Matrix.vecCons 1 η) := by
  have fn i := isFn_iff.1 (show S.IsFn (Matrix.vecCons 1 η i) from i.cases Lev.isFn_one fun i => (h i).fn)
  refine ⟨fun i => (fn i).1, fun i => (fn i).2, linearIndependent_fin_succ.2 ⟨hi, fun m => ?_⟩, fun i y => i.cases (Submodule.subset_span ⟨0, rfl⟩) fun i => ?_⟩
  · have := Submodule.span_le (p := LinearMap.ker (LinearMap.proj 1)) |>.2 (Set.range_subset_iff.2 fun i => by exact UnitsAndCharacters.additiveCharacter_one (h i).mem.1) m
    simp [bar] at this
  · convert Submodule.add_mem _ (Submodule.smul_mem _ (bar (η i) y) (Submodule.subset_span (Set.mem_range_self (f := fun i => bar (Matrix.vecCons 1 η i)) 0)))
      (Submodule.subset_span (Set.mem_range_self i.succ)) using 1
    ext g; simp [bar, (h i).eq]

theorem isJet_classes {r : ℕ} {η : Fin r → F.G → ℤ_[p]} (h : ∀ i, η i ∈ S.homs ℤ_[p] ∨ η i = F.dε)
    (hi : LinearIndependent (ZMod p) fun i => bar (η i)) : IsJet S (Matrix.vecCons 1 η) :=
  isJet_dir (fun i => (h i).elim dir_hom (· ▸ dir_dε)) hi

theorem AuxiliaryPrimeTowers.exists_σ (F : Fld E) : ∃ g, bar F.dε g = 1 :=
  let ⟨_, _, su, e, _⟩ := F.exists_cyc; (su 1).imp fun g h => (e g).symm.trans (by rw [h, map_one])

theorem isJet_link (S : F.Lev) : IsJet S ![1, F.dε] :=
  isJet_classes (by simp) (linearIndependent_unique_iff.2 fun e => let ⟨g, h⟩ := exists_σ F; one_ne_zero (h.symm.trans (congrFun e g)))

theorem isJet_second (S : F.Lev) : IsJet S ![1, F.dε, F.dε * F.dε] := by
  have fn i := isFn_iff.1 (show S.IsFn (![1, F.dε, F.dε * F.dε] i) by fin_cases i; exacts [Lev.isFn_one, Lev.isFn_dε, Lev.isFn_dε.mul Lev.isFn_dε])
  have d := (dir_dε (S := S)).eq
  refine ⟨fun i => (fn i).1, fun i => (fn i).2, ?_, fun i y => (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨![![1, 0, 0], ![bar F.dε y, 1, 0], ![bar F.dε y ^ 2, 2 * bar F.dε y, 1]] i, by ext g; fin_cases i <;> simp [Fin.sum_univ_three, bar, d]; ring⟩⟩
  obtain ⟨g, h : PadicInt.toZMod _ = _⟩ := exists_σ F
  refine (Near.linearIndependent_iff_minor _).2 ⟨![g, g * g, g * g * g], fun e => Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).trans_ne F.odd) (.trans ?_ e)⟩
  simp [Matrix.det_fin_three, bar, d, h]; ring

omit [Fintype ι] in
theorem IsJet.fn (h : IsJet S f) (i) : S.IsFn (f i) := isFn_iff.2 ⟨h.cont i, h.level i⟩

theorem AuxiliaryPrimeTowers.zetaMul_one : S.zetaMul 1 = S.zeta := (Lev.int_one _).trans (Pt.aug_taylor ..)

theorem AuxiliaryPrimeTowers.dv_zetaMul_eq_zetaMul_mul {R : Type} [CommRing R] [CharP R p] (x : S.Λ →+* R) {f f'} (h : S.IsFn f) (h' : S.IsFn f') :
    dv x f (S.zetaMul f') = x (S.zetaMul (f * f')) := by
  rw [zetaMul_eq x (h.mul h')]
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', rfl⟩ := h'
  rw [dv, dv, Lev.zetaMul, ← Pi.mul_comp, Lev.int_comp, Lev.int_comp, Lev.int_comp, moment_moment_taylor₂]
  all_goals first | fun_prop | rw [mul_comm]

theorem IsJet.exists_ring [CharP Ω p] (h : IsJet S f) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra Ω R) (π : Iwasawa Ω S.LevelClassGroup →ₐ[Ω] R) (L : R ≃ₗ[Ω] ι → Ω),
    Function.Surjective π ∧ (∀ μ i, L (π μ) i = S.int μ (f i)) ∧ ∀ r, r ∈ Submodule.span Ω (.range fun g => π (of Ω (S.toCl g))) := by
  classical
  obtain ⟨g, det⟩ := (Near.linearIndependent_iff_minor _).1 h.indep
  set M := Matrix.of fun i j => bar (f i) (g j)
  let l : Iwasawa Ω S.LevelClassGroup →ₗ[Ω] ι → Ω := .pi fun i => ⟨⟨fun μ => S.int μ (f i), fun _ _ => moment_add_left _ _ (h.fn i).continuous⟩,
    fun _ _ => moment_smul_left _ (h.fn i).continuous _⟩
  let I : Ideal (Iwasawa Ω S.LevelClassGroup) := ⟨(LinearMap.ker l).toAddSubmonoid, fun μ ν (z : l ν = 0) => funext fun i =>
    (eq_of_dvd ((h.fn i).dvd_int_mul μ ν (fun (k : ι × ι) a => f i (a * g k.2) * (M⁻¹ k.2 k.1).val) (fun k => f k.1) p
      (fun k => ⟨isFn_iff.2 ⟨by have := h.cont i; fun_prop, fun a b e => by rw [h.level i (a * _) (b * g k.2) (by simp [e])]⟩, h.fn _⟩) fun a b => Lev.Sd.p_dvd (by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h.stable i a)
        replace hc b : PadicInt.toZMod (f i (a * b)) = c ⬝ᵥ fun j => bar (f j) b := (congrFun hc b).symm.trans (Finset.sum_apply ..)
        simp only [map_sub, sub_eq_zero, map_sum, map_mul, hc, map_natCast, ZMod.natCast_zmod_val, Fintype.sum_prod_type, ← Finset.sum_mul]
        change _ = Matrix.vecMul (Matrix.vecMul c M) M⁻¹ ⬝ᵥ fun j => bar (f j) b
        rw [Matrix.vecMul_vecMul, M.mul_nonsing_inv det.isUnit, Matrix.vecMul_one]))).trans
      (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (congrFun z k.1))⟩
  have su v : ∃ c : ι → Ω, l (∑ j, c j • of Ω (S.toCl (g j))) = v := by
    obtain ⟨c, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((M.isUnit_iff_isUnit_det.2 det.isUnit).map (fp Ω).mapMatrix) v
    have this g i : l (of Ω (S.toCl g)) i = fp Ω (bar (f i) g) := show S.int _ _ = _ by simpa using int_of (h.fn i) (1 : Ω) g
    exact ⟨c, funext fun i => by simp [this, Matrix.mulVec, dotProduct, M, mul_comm]⟩
  obtain ⟨L, hL⟩ : ∃ L : (_ ⧸ I) ≃ₗ[Ω] ι → Ω, ∀ μ, L (Ideal.Quotient.mkₐ Ω I μ) = l μ :=
    ⟨(Submodule.Quotient.restrictScalarsEquiv Ω I).symm.trans (l.quotKerEquivOfSurjective fun v => ⟨_, (su v).choose_spec⟩), fun _ => rfl⟩
  refine ⟨_, inferInstance, inferInstance, Ideal.Quotient.mkₐ Ω I, L, Ideal.Quotient.mk_surjective, fun μ => congrFun (hL μ), fun r => ?_⟩
  obtain ⟨c, hc⟩ := su (L r)
  rw [← L.injective ((hL _).trans hc), map_sum]
  exact sum_mem fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem IsJet.exists_point [CharP Ω p] [Nonempty ι] (h : IsJet S f) (x : S.Λ →+* Ω) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : CharP R p) (_ : Algebra Ω R) (X : S.Λ →+* R) (L : R ≃ₗ[Ω] ι → Ω),
      Pt.centre X = RingHom.ker x ∧ (∀ μ, L (X μ) = fun i => dv x (f i) μ) ∧
      ∃ u : F.G →* R, (∀ g, chi X g = chi x g • u g) ∧ (∀ g, IsOfFinOrder (u g)) ∧ ∀ r, r ∈ Submodule.span Ω (.range u) := by
  obtain ⟨R, _, _, π, L, su, hL, sp⟩ := h.exists_ring (Ω := Ω)
  have := L.toEquiv.nontrivial
  have := IsLocalRing.of_surjective' π.toRingHom su
  have := IsLocalHom.of_surjective π.toRingHom su
  let u := π.toMonoidHom.comp ((of Ω).comp S.toCl.toMonoidHom)
  refine ⟨R, _, ‹_›, charP_of_injective_algebraMap (algebraMap Ω R).injective p, ‹_›, π.toRingHom.comp (Pt.taylor x), L, Ideal.ext fun μ => ?_,
    fun μ => funext (hL _), u, fun g => by simp [chi_apply, Pt.taylor_of, Algebra.smul_def, u, Pt.coe_chr], fun g => ?_, sp⟩
  · rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.comp_apply, isUnit_map_iff, isUnit_iff, Pt.aug_taylor]; simp
  have k g i : L (u g) i = fp Ω (bar (f i) g) := (hL _ i).trans (by simpa using int_of (h.fn i) (1 : Ω) g)
  refine (Units.coeHom R).isOfFinOrder (x := u.toHomUnits g) (by_contra fun n => not_injective_infinite_finite (fun (m : ℕ) i => bar (f i) (g ^ m))
    fun a b e => injective_pow_iff_not_isOfFinOrder.2 n (Units.ext (L.injective (funext fun i => ?_))))
  simp only [← map_pow, MonoidHom.coe_toHomUnits, k, congrFun e i]

end ArtinAllFields.BaseChange₃
