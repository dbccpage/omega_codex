import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CongruenceSubgroupCharacter
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section

open Cardinal
namespace DefiniteUnitaryGroup
open TensorProductLifting TensorProductLifting.W

theorem eig_mod {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M] [Module ℂ M]
    [IsScalarTower ℂ R M] [Module.Finite R M] [Nontrivial M] (h : Module.rank ℂ M ≤ ℵ₀) :
    ∃ f : M →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ r : R, ∃ c, ∀ m, f (r • m) = c * f m := by
  obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left bot_ne_top
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hN)
  let := Ideal.Quotient.field I
  let φ : M →ₗ[R] R ⧸ I := e.toLinearMap ∘ₗ N.mkQ
  have hs : Function.Surjective φ := e.surjective.comp N.mkQ_surjective
  have al : Algebra.IsAlgebraic ℂ (R ⧸ I) := by
    by_contra h'
    have := Algebra.transcendental_iff_not_isAlgebraic.2 h'
    have h1 := ((φ.restrictScalars ℂ).rank_le_of_surjective hs).trans h
    rw [Algebra.Transcendental.rank_eq_cardinalMk] at h1
    have := (mk_le_of_injective (algebraMap ℂ (R ⧸ I)).injective).trans h1
    rw [mk_complex] at this
    exact aleph0_lt_continuum.not_ge this
  let a := AlgEquiv.ofBijective (Algebra.ofId ℂ (R ⧸ I)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨a.symm.toLinearMap ∘ₗ φ.restrictScalars ℂ, fun e0 => ?_, fun r => ⟨a.symm (Ideal.Quotient.mk I r),
    fun m => ?_⟩⟩
  · obtain ⟨m, hm⟩ := hs 1
    have := LinearMap.congr_fun e0 m
    simp [hm] at this
  · change a.symm (φ (r • m)) = _ * a.symm (φ m)
    rw [map_smul, ← map_mul]; rfl

theorem eig_rep {A M I : Type} [CommGroup A] [AddCommGroup M] [Module ℂ M] [Nontrivial M] [Countable I]
    (ρ : Representation ℂ A M) (s : Finset M) (t : I → A)
    (h : Submodule.span ℂ (Set.range fun p : I × s => ρ (t p.1) p.2) = ⊤) :
    ∃ f : M →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ a, ∃ c, ∀ m, f (ρ a m) = c * f m := by
  have : Nontrivial ρ.asModule := ‹Nontrivial M›
  have : Module.Finite (MonoidAlgebra ℂ A) ρ.asModule := ⟨s, eq_top_iff.2 fun y _ => by
    have : Submodule.span ℂ (Set.range fun p : I × s => ρ (t p.1) p.2) ≤
        (Submodule.span (MonoidAlgebra ℂ A) (M := ρ.asModule) (s : Set M)).restrictScalars ℂ :=
      Submodule.span_le.2 (by
        rintro _ ⟨p, rfl⟩
        have := (Submodule.span (MonoidAlgebra ℂ A) (M := ρ.asModule) (s : Set M)).smul_mem
          (MonoidAlgebra.single (t p.1) 1) (Submodule.subset_span p.2.2)
        exact (congrArg (· ∈ Submodule.span (MonoidAlgebra ℂ A) (M := ρ.asModule) (s : Set M))
          ((ρ.single_smul 1 (t p.1) (ρ.asModuleEquiv.symm p.2)).trans (one_smul _ _))).mp this)
    exact this (h.ge trivial)⟩
  obtain ⟨f, f0, hf⟩ := eig_mod (R := MonoidAlgebra ℂ A) (M := ρ.asModule) (by
    change Module.rank ℂ M ≤ _
    rw [← rank_top, ← h]
    exact (rank_span_le _).trans (Set.countable_range _).le_aleph0)
  refine ⟨f, f0, fun a => (hf (MonoidAlgebra.single a 1)).imp fun c h m => ?_⟩
  have := h (ρ.asModuleEquiv.symm m)
  rwa [Representation.single_smul, one_smul] at this

theorem w1' {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k] {m : ℕ} {p : k}
    {ψ : AddChar k ℂ} {β : Fin m → k} (S : Setup p ψ β) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin m) k) V) (hπ : Smooth π) {x : V} (x0 : x ≠ 0)
    (hx : ∀ g, Near ‖p‖ g → π g x = chi ψ β g • x) {I : Type} [Countable I] (s : Finset V)
    (t : I → Fin m → kˣ)
    (hs : Submodule.span ℂ {y | ∃ n i, ∃ w ∈ s, Up 0 n ∧ y = π n (π (diagonalTorusElement (t i)) w)} = ⊤) :
    ∃ (χ : (Fin m → kˣ) →* ℂˣ) (f : V →ₗ[ℂ] ℂ), f ≠ 0 ∧
      (∀ n y, Up 0 n → f (π n y) = f y) ∧ (∀ d y, f (π (diagonalTorusElement d) y) = χ d * f y) ∧
      ∀ i j, i ≠ j → ∃ u : kˣ, ‖(u : k)‖ = 1 ∧ χ (Pi.mulSingle i u) * (χ (Pi.mulSingle j u))⁻¹ ≠ 1 := by
  have h0 := norm_nonneg p
  have p0 := norm_pos_iff.2 S.p0
  classical
  have ne : ker π p ψ β ≠ ⊤ := fun e => x0 (S.inj hπ x hx (e ▸ Submodule.mem_top))
  have st : ∀ d, ∀ v ∈ ker π p ψ β, π (diagonalTorusElement d) v ∈ ker π p ψ β := fun d v hv => by
    refine Submodule.span_induction (fun v ⟨b, y, u, e⟩ => ?_) (by simp)
      (fun a b _ _ x y => by rw [map_add]; exact add_mem x y)
      (fun c a _ x => by rw [map_smul]; exact Submodule.smul_mem _ c x) hv
    have dd : ∀ i, (diagonalTorusElement d * b * (diagonalTorusElement d)⁻¹).val i i = b.val i i := fun i => by
      rw [diagonalGL_conj_apply, mul_right_comm]; simp
    refine Submodule.subset_span ⟨diagonalTorusElement d * b * (diagonalTorusElement d)⁻¹, π (diagonalTorusElement d) y,
      ⟨fun i j h => by rw [diagonalGL_conj_apply, u.1 i j h]; simp, fun i => dd i ▸ u.2 i⟩, ?_⟩
    rw [e, map_sub, map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    simp only [chi, dd]; simp
  have := Submodule.Quotient.nontrivial_iff.2 ne
  let D : (Fin m → kˣ) →* GL (Fin m) k := MonoidHom.mk' diagonalTorusElement diagonalUnit_mul₃
  obtain ⟨f', f0', f2⟩ := eig_rep (Representation.quotient (π.comp D) (ker π p ψ β) st)
    (s.image (ker π p ψ β).mkQ) t (by
    rw [eq_top_iff, ← (ker π p ψ β).range_mkQ, LinearMap.range_eq_map, ← hs, Submodule.map_span_le]
    rintro _ ⟨n, i, w, hw, u, rfl⟩
    have : π n (π (diagonalTorusElement (t i)) w) - π (diagonalTorusElement (t i)) w ∈ ker π p ψ β := Submodule.subset_span
      ⟨n, π (diagonalTorusElement (t i)) w, ⟨u.1, fun i => (u.2 i).trans h0⟩, by
        simp [chi, fun i => norm_le_zero_iff.1 (u.2 i)]⟩
    exact Submodule.subset_span ⟨(i, ⟨_, Finset.mem_image_of_mem _ hw⟩),
      ((Submodule.Quotient.eq _).2 this).symm⟩)
  let f := f' ∘ₗ (ker π p ψ β).mkQ
  have f0 : f ≠ 0 := fun e => f0' (Submodule.linearMap_qext _ (e.trans (LinearMap.zero_comp _).symm))
  have f1 : f ∈ (ker π p ψ β).dualAnnihilator := (Submodule.mem_dualAnnihilator _).2 fun w hw => by
    simp [f, (Submodule.Quotient.mk_eq_zero _).2 hw]
  choose c hc using f2
  have hc' : ∀ d y, f (π (diagonalTorusElement d) y) = c d * f y := fun d y => hc d ((ker π p ψ β).mkQ y)
  clear_value f
  obtain ⟨y₀, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra e; push Not at e; exact f0 (LinearMap.ext e)
  have up : ∀ b y, Up ‖p‖ b → f (π b y) = chi ψ β b * f y := fun b y u => by
    have := (Submodule.mem_dualAnnihilator _).1 f1 _ (Submodule.subset_span ⟨b, y, u, rfl⟩)
    simpa [sub_eq_zero] using this
  let c' : (Fin m → kˣ) →* ℂ :=
    { toFun := c
      map_one' := mul_right_cancel₀ hy (by rw [← hc', diagonalGL_one₂]; simp)
      map_mul' := fun a b => mul_right_cancel₀ hy (by
        rw [← hc', diagonalUnit_mul₃, map_mul, Module.End.mul_apply, hc', hc', mul_assoc]) }
  have ext : ∀ d, Near ‖p‖ (diagonalTorusElement d) → c d = chi ψ β (diagonalTorusElement d) := fun d h => mul_right_cancel₀ hy (by
    rw [← hc', up _ _ ⟨fun i j e => by simp [diagonalUnit_val₆, e.ne'], fun i => by simpa using h i i⟩])
  refine ⟨c'.toHomUnits, f, f0, fun n y u => ?_, hc', fun i j ij => ?_⟩
  · rw [up n y ⟨u.1, fun i => (u.2 i).trans h0⟩, chi]
    simp [fun i => norm_le_zero_iff.1 (u.2 i)]
  · obtain ⟨z, z1, z2⟩ := S.cond
    have β0 : β i - β j ≠ 0 := fun e => by have := S.sep i j ij; simp [e] at this
    have nβ : ‖β i - β j‖ * (‖p‖ * ‖p‖) = 1 := by simpa [sq] using S.sep i j ij
    have ny : ‖z / (β i - β j)‖ ≤ ‖p‖ := by
      have := z2 p⁻¹ (by rw [norm_inv]; exact one_lt_inv₀ p0 |>.2 S.p1)
      rw [norm_inv, ← one_div, le_div_iff₀ p0] at this
      have b := norm_pos_iff.2 β0
      rw [norm_div, div_le_iff₀ b]
      refine le_of_mul_le_mul_right ?_ p0
      nlinarith
    have nu : ‖1 + z / (β i - β j)‖ = 1 := norm_one_of S.p1 (by simpa using ny)
    let u : kˣ := Units.mk0 _ (norm_ne_zero_iff.1 (nu ▸ one_ne_zero))
    have val : ∀ i, c (Pi.mulSingle i u) = ψ (β i * ((u : k) - 1)) :=
      fun i => by
      rw [ext _ ((near_diagonalGL_iff h0).2 fun l => by
        by_cases e : l = i
        · subst e; simpa [u] using ny
        · simp [e]), chi, Finset.sum_eq_single i (fun l _ e => by simp [diagonalUnit_val₆, e]) (by simp)]
      simp [diagonalUnit_val₆]
    refine ⟨u, nu, fun e => z1 ?_⟩
    rw [mul_inv_eq_one, Units.ext_iff] at e
    change c _ = c _ at e
    simp only [val, u, Units.val_mk0, add_sub_cancel_left] at e
    have n : ψ (β j * (z / (β i - β j))) ≠ 0 := fun e => by
      have := AddChar.map_add_eq_mul ψ (β j * (z / (β i - β j))) (-(β j * (z / (β i - β j))))
      simp [e] at this
    have : z = β i * (z / (β i - β j)) - β j * (z / (β i - β j)) := by field_simp
    rw [this, AddChar.map_sub_eq_div, e, div_self n]

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions Matrix Filter WeilDeligneTheory TensorProductLifting.W AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)

namespace DefiniteUnitaryGroup
variable {x : Pt} {n : ℕ}

theorem span_mapL {V : Type} [AddCommGroup V] [Module ℂ V] (L : V →ₗ[ℂ] V) {A : Set V} {B : Submodule ℂ V} {f}
    (hf : f ∈ Submodule.span ℂ A) (h : ∀ f ∈ A, L f ∈ B) : L f ∈ B :=
  (Submodule.span_le (p := B.comap L)).2 h hf

theorem sum_single {α β : Type} (s : Finset α) (f : α → β) : ∑ i ∈ s, ({f i} : Multiset β) = s.val.map f := by
  rw [← Multiset.bind_singleton]; rfl

noncomputable def normCpowCharacter (x : Pt) (s : ℂ) : x.Kˣ →* ℂˣ := MonoidHom.toHomUnits
  { toFun := fun u => (‖u.val‖ : ℂ) ^ s
    map_one' := by simp
    map_mul' := fun a b => by
      simp only [Units.val_mul, norm_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)] }
theorem coe_normCpowCharacter (s : ℂ) (u : x.Kˣ) : (normCpowCharacter x s u : ℂ) = (‖u.val‖ : ℂ) ^ s := rfl

theorem cont_char (χ : x.Kˣ →* ℂˣ) {δ : ℝ} (h0 : 0 < δ) (h : ∀ u : x.Kˣ, ‖u.val - 1‖ < δ → χ u = 1) :
    Continuous χ := by
  refine continuous_of_continuousAt_one χ (continuousAt_const.congr (f := fun _ => 1) ?_)
  filter_upwards [(isOpen_lt (f := fun u : x.Kˣ => ‖u.val - 1‖) (by fun_prop) continuous_const).mem_nhds
    (show (1 : x.Kˣ) ∈ {u | ‖u.val - 1‖ < δ} by simpa using h0)] with u hu using (h u hu).symm

theorem good_smooth {σ : Rp (GLv (Fin n) x.v)} (h : σ.Good) : TensorProductLifting.W.Smooth σ.π := fun y => by
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL ((h.1 y).mem_nhds (by simp))
  exact ⟨_, pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ x.v)) (m + 1), fun g hg =>
    hm g (SymplecticTransfer.principalCongruenceSubgroupGL_anti m.le_succ ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos m.succ_pos).2 hg))⟩

theorem good_gen {σ : Rp (GLv (Fin n) x.v)} (h : σ.Good) : ∃ s : Finset σ.Y,
    Submodule.span ℂ {y | ∃ u, ∃ μ : Fin n → ℤ, ∃ w ∈ s, Up 0 u ∧
      y = σ.π u (σ.π (diagonalTorusElement fun i => SymplecticTransfer.unif x.v ^ μ i) w)} = ⊤ := by
  have := h.2.1
  obtain ⟨y, hy⟩ := exists_ne (0 : σ.Y)
  obtain ⟨W, fd, hW⟩ := AutomorphicRepresentationsGL.Loc.orbit_fd h.1 y
  obtain ⟨s, rfl⟩ := (Module.Finite.iff_fg (N := W)).1 fd
  refine ⟨s, eq_top_iff.2 ?_⟩
  rw [← (h.2.2 (Submodule.span ℂ (Set.range fun g => σ.π g y)) fun g z hz => span_mapL _ hz (by
      rintro _ ⟨g', rfl⟩
      exact Submodule.subset_span ⟨g * g', by simp⟩)).resolve_left fun e =>
    hy ((Submodule.eq_bot_iff _).1 e y (Submodule.subset_span ⟨1, by simp⟩)), Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := SymplecticTransfer.iwasawa_GL g
  simp only [map_mul, Module.End.mul_apply]
  exact span_mapL (σ.π u ∘ₗ σ.π (SymplecticTransfer.tμ n x.v μ)) (hW k hk) fun w hw => Submodule.subset_span
    ⟨u, μ, w, hw, ⟨fun i j h => (hu i j h.le).trans (one_apply_ne h.ne'), fun i => by simp [hu i i le_rfl]⟩, rfl⟩

theorem upper_split {k : Type} [NontriviallyNormedField k] {d : Fin n → kˣ} {p : GL (Fin n) k}
    (h1 : ∀ a b, b < a → p.val a b = 0) (h2 : ∀ i, p.val i i = d i) : Up 0 ((diagonalTorusElement d)⁻¹ * p) := by
  have e : ∀ i j, ((diagonalTorusElement d)⁻¹ * p).val i j = ((d i)⁻¹ : kˣ) * p.val i j := fun i j => diagonal_mul _ _ _ _
  exact ⟨fun i j h => by rw [e, h1 i j h, mul_zero], fun i => by simp [e, h2]⟩

theorem subquotient_induced_of_frobenius_reciprocity {σ : Rp (GLv (Fin n) x.v)} (h : σ.Good) (χ : BorelBlockIndex n → x.Kˣ →* ℂˣ) (f : σ.Y →ₗ[ℂ] ℂ)
    (f0 : f ≠ 0) (h1 : ∀ n y, Up 0 n → f (σ.π n y) = f y)
    (h2 : ∀ d y, f (σ.π (diagonalTorusElement d) y) = halfModulusMulChar χ d * f y) :
    AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => chR _ (χ i)) 0) σ := by
  let e : ⨂[ℂ] i : BorelBlockIndex n, (chR ((AutomorphicRepresentationsGL.borel n).B i) (χ i)).Y := PiTensorProduct.tprod ℂ fun _ => (1 : ℂ)
  have e0 : e ≠ 0 := fun h => by
    have : PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (BorelBlockIndex n) ℂ)
      (PiTensorProduct.tprod ℂ fun _ => (1 : ℂ)) = 0 := (congrArg _ h).trans (map_zero _)
    simp at this
  let Φ : σ.Y →ₗ[ℂ] GLv (Fin n) x.v → _ := LinearMap.pi fun g => (f ∘ₗ σ.π g).smulRight e
  have hΦ : ∀ g y, SymplecticTransfer.rt g (Φ y) = Φ (σ.π g y) := fun g y => funext fun a => by simp [Φ, SymplecticTransfer.rt]
  obtain ⟨T, hT⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun y hy =>
    TensorProductLifting.w1Frob _ _ _ σ.π f h.2.2 f0 y fun g => (smul_eq_zero.1 (congrFun hy g)).resolve_right e0)
  have hT' : ∀ y, T (Φ y) = y := LinearMap.congr_fun hT
  refine ⟨Φ.range, ?_, ?_, T, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine Submodule.subset_span ((mem_Ind χ _).2 ⟨?_, fun d p g a b => ?_⟩)
    · have : {g | SymplecticTransfer.rt g (Φ y) = Φ y} = {g | σ.π g y = y} := Set.ext fun g => by
        simp only [Set.mem_ofPred_eq, hΦ]
        exact (Function.LeftInverse.injective hT').eq_iff
      rw [SymplecticTransfer.FSmooth, this]; exact h.1 y
    · change f (σ.π (p * g) y) • e = _ • f (σ.π g y) • e
      rw [← mul_inv_cancel_left (diagonalTorusElement d) p, smul_smul]
      simp only [map_mul σ.π (diagonalTorusElement d * _), map_mul σ.π (diagonalTorusElement d), Module.End.mul_apply]
      rw [h2, h1 _ _ (upper_split a b)]
  · rintro g _ ⟨y, rfl⟩; exact ⟨_, (hΦ g y).symm⟩
  · rw [← LinearMap.range_comp, hT, LinearMap.range_id]
  · rintro g _ ⟨y, rfl⟩; rw [hΦ, hT', hT']

theorem sup_sum {l : SymmetricPowerDeduction.Loc} {I : Type} [Fintype I] (c : I → l.Irr × ℝ) (h : ∀ i, l.len (c i).1 = 1) :
    (SymmetricPowerDeduction.Loc.sup (∑ i, {c i})).map Prod.fst = Finset.univ.val.map fun i => l.cu (c i).1 := by
  rw [sum_single, SymmetricPowerDeduction.Loc.sup, Multiset.bind_map, Multiset.map_bind, ← Multiset.bind_singleton]
  simp [h]

theorem rec_twist_zero (hP : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι x.v)} (h : ρ.Good) :
    AutomorphicRepresentationsGL.rec' x ι (ρ.tw 0) = AutomorphicRepresentationsGL.rec' x ι ρ :=
  (rec_iso hP (ρ' := ρ.tw 0) h ⟨LinearEquiv.refl _ _, fun g y => by
    change _ = ((_ : ℂ) ^ (0 : ℂ) • ρ.π g) y
    rw [Complex.cpow_zero, one_smul]; rfl⟩).symm

theorem support_rec_of_subquotient_principalSeries (hP : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems) (hX : AutomorphicRepresentationsGL.T.LocalLanglandsCompatibilities) (hD : T.Dec) {σ : Rp (GLv (Fin n) x.v)} (h : σ.Good)
    {χ : BorelBlockIndex n → x.Kˣ →* ℂˣ} (hc : ∀ i, Continuous (χ i)) {a : BorelBlockIndex n → BoundedIrreducibleWeilCharacter x.k x.P} {t : BorelBlockIndex n → ℝ}
    (ha : ∀ i, (a i).1 * nrm x.k x.P (t i) = chQ x (χ i))
    (hq : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => chR _ (χ i)) 0) σ) :
    (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.rec' x _ σ)).map Prod.fst = Finset.univ.val.map fun i => ((a i, 0) : IrrF x) := by
  rw [(hX x).2.2.1 n _ _ _ σ (fun i => detCharacterRep_good _ (hc i)) h hq]
  refine Eq.trans ?_ (sup_sum (l := locOf x) (fun i => ((a i, 0), t i)) fun _ => rfl)
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => Eq.trans ?_ (quasiCharacterParameter_eq_singleton hD (ha i))))
  rw [← rec_detCharacterRep hP _ (borelBlockEquiv i) (hc i)]
  exact rec_twist_zero hP (detCharacterRep_good ((AutomorphicRepresentationsGL.borel n).B i) (hc i))

theorem w1_chi (σ : Rp (GLv (Fin n) x.v)) (h : σ.Good) (hs : Spread σ) :
    ∃ χ : BorelBlockIndex n → x.Kˣ →* ℂˣ, (∀ i, Continuous (χ i)) ∧
      AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => chR _ (χ i)) 0) σ ∧
      ∀ i j, i ≠ j → ∃ u : x.Kˣ, ‖u.val‖ = 1 ∧ (χ i u : ℂ) ≠ χ j u := by
  obtain ⟨p, ψ, β, S, y, y0, hy⟩ := hs
  have := properSpace_adicCompletion₂ x.v
  obtain ⟨s, hs⟩ := good_gen h
  obtain ⟨χ, f, f0, h1, h2, h3⟩ := w1' S σ.π (good_smooth h) y0 hy s _ hs
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 f0
  obtain ⟨δ, δ0, hδ⟩ := good_smooth h z
  have h4 : ∀ (i : Fin n) (u : x.Kˣ), ‖u.val - 1‖ < δ → (χ (Pi.mulSingle i u) : ℂ) = 1 := fun i u hu => by
    have := h2 (Pi.mulSingle i u) z
    rwa [hδ _ ((near_diagonalGL_iff δ0.le).2 fun j => by
      by_cases e : j = i
      · subst e; simpa using hu.le
      · simp [e, δ0.le]), eq_comm, mul_eq_right₀ hz] at this
  let χ' : BorelBlockIndex n → x.Kˣ →* ℂˣ := fun i =>
    χ.comp (MonoidHom.mulSingle (fun _ : Fin n => x.Kˣ) i) * normCpowCharacter x (-(AutomorphicRepresentationsGL.borel n).rho i)
  have ev : ∀ i u, (χ' i u : ℂ) = χ (Pi.mulSingle (M := fun _ : Fin n => x.Kˣ) i u) *
    (‖u.val‖ : ℂ) ^ (-(AutomorphicRepresentationsGL.borel n).rho i) := fun _ _ => rfl
  clear_value χ'
  have hd : ∀ d, (χ d : ℂ) = halfModulusMulChar χ' d := fun d => by
    conv_lhs => rw [← Finset.univ_prod_mulSingle d, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (congrArg _ (ev i (d i))).symm
    rw [mul_left_comm, ← Complex.cpow_add _ _ (by simp)]; simp
  refine ⟨χ', fun i => cont_char _ (lt_min δ0 one_pos) fun u hu => Units.ext ?_,
    subquotient_induced_of_frobenius_reciprocity h χ' f f0 h1 fun d y => by rw [← hd, h2], fun i j ne => ?_⟩
  · rw [ev, h4 i u (hu.trans_le (min_le_left _ _)), norm_one_of (hu.trans_le (min_le_right _ _)) le_rfl]
    simp
  · obtain ⟨u, hu, h4⟩ := h3 i j ne
    refine ⟨u, hu, fun e => h4 (mul_inv_eq_one.2 (Units.ext ?_))⟩
    rw [ev, ev, hu] at e
    simpa using e

theorem w1_nodup (hP : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems) (hX : AutomorphicRepresentationsGL.T.LocalLanglandsCompatibilities) (hW : T.Weil) (hD : T.Dec) (hR : T.Rec)
    (σ : Rp (GLv (Fin n) x.v)) (h : σ.Good) (hs : Spread σ) :
    ((SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.rec' x _ σ)).map Prod.fst).Nodup := by
  obtain ⟨χ, hc, hq, h3⟩ := w1_chi σ h hs
  choose a t ha using fun i => exists_mul_normCharacter_eq_weilCharacter hW hD hR (hc i)
  rw [support_rec_of_subquotient_principalSeries hP hX hD h hc ha hq]
  refine Multiset.Nodup.map (fun i j hij => by_contra fun ne => ?_) Finset.univ.nodup
  obtain ⟨u, hu, h4⟩ := h3 i j ne
  obtain ⟨g, -, hg⟩ := exists_inertia_forall_unit_eq hW hR u hu
  exact h4 ((hg _ _ _ (ha i)).trans ((congrArg (fun c : IrrF x => c.1.1 g) hij).trans (hg _ _ _ (ha j)).symm))

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions Matrix Filter WeilDeligneTheory TensorProductLifting.W AutomorphyLiftingStatement

namespace DefiniteUnitaryGroup

theorem exists_addChar_trivial_on_apply_ne_one {A : Type} [AddCommGroup A] (O : AddSubgroup A) {z : A} (hz : z ∉ O) :
    ∃ ψ : AddChar A ℂ, (∀ x ∈ O, ψ x = 1) ∧ ψ z ≠ 1 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (z : A ⧸ O)) (by rwa [Ne, QuotientAddGroup.eq_zero_iff])
  let φ : AddChar ℚ ℂ := ⟨fun q => Complex.exp (q * (2 * Real.pi * Complex.I)), by simp,
    fun a b => by simp [add_mul, Complex.exp_add]⟩
  let e : AddCircle (1 : ℚ) →+ Additive ℂ := QuotientAddGroup.lift _ φ.toAddMonoidHom (by
    rintro _ ⟨m, rfl⟩
    change Complex.exp (((m • (1 : ℚ) : ℚ) : ℂ) * _) = 1
    simpa using Complex.exp_int_mul_two_pi_mul_I m)
  let c' : A ⧸ O →+ AddCircle (1 : ℚ) := c
  refine ⟨AddChar.toAddMonoidHomEquiv.symm (e.comp (c'.comp (QuotientAddGroup.mk' O))), fun x hx => ?_, ?_⟩
  · change (e (c' (x : A ⧸ O))).toMul = 1
    rw [(QuotientAddGroup.eq_zero_iff x).2 hx]; simp
  · change (e (c (z : A ⧸ O))).toMul ≠ 1
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (c (z : A ⧸ O))
    rw [← hq] at hc ⊢
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
    refine hc ((QuotientAddGroup.eq_zero_iff q).2 ⟨m, ?_⟩)
    have : (q : ℂ) = m := mul_right_cancel₀ Complex.two_pi_I_ne_zero hm
    simpa using (by exact_mod_cast this : q = m).symm

theorem w1_data (E : Type) [Field E] [NumberField E] (w : Pl E) (n l : ℕ) (p : Ew E w)
    (hl : (l : 𝓞 E) ∈ w.asIdeal) (hn : n ≤ Ideal.absNorm w.asIdeal) (p0 : p ≠ 0) (p1 : ‖p‖ < 1) :
    ∃ (ψ : AddChar (Ew E w) ℂ) (β : Fin n → Ew E w), Setup p ψ β ∧ ∀ y, ∃ N : ℕ, ψ y ^ l ^ N = 1 := by
  have hz : ‖((SymplecticTransfer.unif w)⁻¹).val‖ = SymplecticTransfer.qv w := by simp [SymplecticTransfer.norm_unif]
  obtain ⟨ψ, h1, h2⟩ := exists_addChar_trivial_on_apply_ne_one (w.adicCompletionIntegers E).toSubring.toAddSubgroup
    (z := ((SymplecticTransfer.unif w)⁻¹).val) fun h => (SymplecticTransfer.one_lt_residueCard₇ w).not_ge (hz ▸ (SymplecticTransfer.mem_int_iff _).1 h)
  have h1' : ∀ x, ‖x‖ ≤ 1 → ψ x = 1 := fun x hx => h1 x ((SymplecticTransfer.mem_int_iff _).2 hx)
  obtain ⟨R, r1, r2, r3, -⟩ := SymplecticTransfer.exists_reps w
  obtain ⟨r⟩ : Nonempty (Fin n ↪ R) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hn.trans (Nat.cast_injective (R := ℝ) r1).ge)
  have e : ∀ a : Ew E w, a / p ^ 2 * p ^ 2 = a := fun a => div_mul_cancel₀ _ (pow_ne_zero _ p0)
  refine ⟨ψ, fun i => (r i).1 / p ^ 2, ⟨p0, p1, h1', ⟨_, h2, fun y hy => hz ▸ (SymplecticTransfer.one_lt_norm_iff y).1 hy⟩,
    fun i => by rw [e]; exact r2 _ (r i).2, fun i j h => ?_⟩, fun y => ?_⟩
  · rw [← sub_div, e]
    exact le_antisymm (SymplecticTransfer.norm_sub_le_of_le_local (r2 _ (r i).2) (r2 _ (r j).2)) (not_lt.1 fun h' =>
      h (r.injective (Subtype.ext (r3 _ (r i).2 _ (r j).2 h'))))
  · have h : ‖(l : Ew E w)‖ < 1 := by simpa using (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ _).2 hl
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).mul_const ‖y‖
    rw [zero_mul] at this
    obtain ⟨N, hN⟩ := (this.eventually (ge_mem_nhds one_pos)).exists
    exact ⟨N, by rw [← AddChar.map_nsmul_eq_pow, h1' _ (by simpa using hN)]⟩

theorem tW1 (hP : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems) (hX : AutomorphicRepresentationsGL.T.LocalLanglandsCompatibilities) (hW : T.Weil) (hD : T.Dec) (hR : T.Rec) : ConstituentsNotUnramifiedTwists :=
  ⟨fun _ _ => w1_nodup hP hX hW hD hR, fun E _ _ w n l p _ => w1_data E w n l p⟩

end DefiniteUnitaryGroup
end
