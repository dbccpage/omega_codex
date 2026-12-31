import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.FibreAnnihilator
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.MeasureRelations
open CategoryTheory IsLocalRing Gal Polynomial
open ArtinSoluble.CA (IsCNL)
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinAllFields.OperatorCalculus (tens)
open HomologicalComplex (homologyMap)
variable {A R O k σ τ : Type} [CommRing A] [CommRing R] [CommRing O] [Field k] [Algebra A k] {j : ℤ}

variable (A) in
def LiesInFiniteSubalgebra (s : Set k) : Prop := ∃ B : Subalgebra A k, Module.Finite A B ∧ s ⊆ B

theorem LiesInFiniteSubalgebra.union {s t : Set k} : LiesInFiniteSubalgebra A s → LiesInFiniteSubalgebra A t → LiesInFiniteSubalgebra A (s ∪ t) := fun ⟨B, _, h⟩ ⟨C, _, k⟩ =>
  ⟨B ⊔ C, Subalgebra.finite_sup B C, Set.union_subset (fun _ m => Algebra.mem_sup_left (h m)) fun _ m => Algebra.mem_sup_right (k m)⟩

theorem exists_vec {Y : ArtinAllFields.OperatorCalculus.Cx k} {h : Y.homology j} (ne : h ≠ 0) : ∃ v : Vec Y j, ∀ (f : Y ⟶ Y) (c : k), (homologyMap f j).hom h = c • h → v.val f = c := by
  obtain ⟨ℓ, one⟩ := Module.Projective.exists_dual_eq_one k ne
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (Y.homologyπ j)).1 inferInstance h
  obtain ⟨r, e⟩ := (Y.iCycles j).hom.exists_leftInverse_of_injective (ModuleCat.ker_eq_bot_of_mono _)
  have inv {x y} (h : (Y.iCycles j).hom x = y) : r y = x := h ▸ congr($e x)
  refine ⟨⟨(Y.iCycles j).hom x, ℓ ∘ₗ (Y.homologyπ j).hom ∘ₗ r, congrArg (·.hom x) (Y.iCycles_d j (j + 1)), LinearMap.ext fun y => ?_, ?_⟩, fun f c e => ?_⟩ <;>
    simp only [Vec.val, LinearMap.comp_apply]
  · rw [inv (congrArg (·.hom y) (Y.toCycles_i (j - 1) j))]; exact (congrArg (ℓ <| ·.hom y) (Y.toCycles_comp_homologyπ (j - 1) j)).trans ℓ.map_zero
  · rw [inv rfl]; exact one
  · rw [inv (y := (f.f j).hom ((Y.iCycles j).hom x)) (congrArg (·.hom x) (HomologicalComplex.cyclesMap_i f j))]
    refine (congrArg ℓ ((congrArg (·.hom x) (HomologicalComplex.homologyπ_naturality f j)).symm.trans e)).trans ?_
    rw [map_smul, one, smul_eq_mul, mul_one]

section
variable {Y : ArtinAllFields.OperatorCalculus.Cx R} {u : R} {r : ℤ → ℕ} (h : Sh.Betti u Y r) {ψ : R →+* k} (un : ψ u ≠ 0)
include h un

theorem exists_fg (c : Vec ((tens ψ).cx.obj Y) j) : letI := ψ.toAlgebra; ∃ N : Submodule R k, N.FG ∧ ∀ f, c.val ((tens ψ).cx.map f) ∈ N := by
  let := ψ.toAlgebra
  obtain ⟨v, ℓ, cy, co, va⟩ := ThetaCoefficients.exists_pair c
  obtain ⟨n, a, b, s, t, E⟩ := ModuleAnnihilators.exists_parts h _ j rfl
  have e (x) : t.baseChange k (s.baseChange k x) = algebraMap R k (u ^ n) • x - (Y.d (j - 1) j).hom.baseChange k (a.baseChange k x) -
      b.baseChange k ((Y.d j (j + 1)).hom.baseChange k x) := by
    have : t ∘ₗ s = u ^ n • .id - (Y.d (j - 1) j).hom ∘ₗ a - b ∘ₗ (Y.d j (j + 1)).hom := LinearMap.ext E
    rw [algebraMap_smul]; simpa [LinearMap.baseChange_comp] using congrArg (·.baseChange k x) this
  have ne : algebraMap R k (u ^ n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero n un
  generalize algebraMap R k (u ^ n) = w at e ne
  obtain ⟨L, hL⟩ : ∃ L : Module.End R (Fin (r j) → R) →ₗ[R] k, ∀ m, L m = ℓ (t.baseChange k (m.baseChange k (s.baseChange k v))) :=
    ⟨⟨⟨fun m => ℓ (t.baseChange k (m.baseChange k (s.baseChange k v))), by simp⟩, by simp⟩, fun _ => rfl⟩
  refine ⟨_, Submodule.fg_range (w⁻¹ • w⁻¹ • L), fun f => ⟨s ∘ₗ (f.f j).hom ∘ₗ t, ?_⟩⟩
  simp only [LinearMap.smul_apply, hL, va, LinearMap.baseChange_comp, LinearMap.comp_apply, e, cy, map_zero, sub_zero, map_sub, map_smul, ← ThetaCoefficients.d_comm f (j - 1) j,
    ThetaCoefficients.d_comm f j (j + 1), ThetaCoefficients.dd, co, smul_zero, inv_smul_smul₀ ne]

theorem sm_eigenvalues_homologyMap [IsNoetherianRing A] (sm : LiesInFiniteSubalgebra A (.range ψ)) {x : ((tens ψ).cx.obj Y).homology j} (ne : x ≠ 0) :
    LiesInFiniteSubalgebra A {c : k | ∃ f, (homologyMap ((tens ψ).cx.map f) j).hom x = c • x} := by
  let G : Submonoid k := ⟨⟨{c : k | ∃ f, (homologyMap ((tens ψ).cx.map f) j).hom x = c • x}, fun ⟨f, a⟩ ⟨g, b⟩ => ⟨f ≫ g, by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, a, map_smul, b, mul_smul]⟩⟩, 𝟙 _, by
    rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id, one_smul]; rfl⟩
  obtain ⟨v, val⟩ := exists_vec ne
  let := ψ.toAlgebra
  obtain ⟨_, ⟨t, rfl⟩, m⟩ := exists_fg h un v
  obtain ⟨B, fin, le⟩ := sm
  have fg : (B.toSubmodule * Submodule.span A (t : Set k)).FG := .mul (Module.Finite.iff_fg.1 fin) ⟨t, rfl⟩
  refine ⟨Algebra.adjoin A (G : Set k), (Module.Finite.iff_fg (N := (Algebra.adjoin A (G : Set k)).toSubmodule)).2 (fg.of_le ?_), Algebra.subset_adjoin⟩
  rw [Algebra.adjoin_eq_span, G.closure_eq, Submodule.span_le]
  rintro c ⟨f, e⟩
  obtain ⟨a, -, E⟩ := Submodule.mem_span_finset.1 (m f)
  rw [← val _ c e, ← E]
  exact sum_mem fun i m => Submodule.mul_mem_mul (M := B.toSubmodule) (le ⟨a i, rfl⟩) (Submodule.subset_span m)

theorem sm_eigenvalues_of_iso [IsNoetherianRing A] (sm : LiesInFiniteSubalgebra A (.range ψ)) {Z : ArtinAllFields.OperatorCalculus.Cx k} (e : Z ≅ (tens ψ).cx.obj Y) {Ω : Type*} {op : Ω → (Z ⟶ Z)}
    (nat : ∀ T, ∃ f, op T ≫ e.hom = e.hom ≫ (tens ψ).cx.map f) {x : Z.homology j} (ne : x ≠ 0) : LiesInFiniteSubalgebra A {c : k | ∃ T, (homologyMap (op T) j).hom x = c • x} := by
  obtain ⟨B, fin, le⟩ := sm_eigenvalues_homologyMap h un sm (x := (homologyMap e.hom j).hom x) ((HomologicalComplex.homologyMapIso e j).toLinearEquiv.map_ne_zero_iff.2 ne)
  refine ⟨B, fin, fun c ⟨T, E⟩ => le ((nat T).imp fun f n => ?_)⟩
  simpa only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, E, map_smul] using congrArg (fun f : Z ⟶ (tens ψ).cx.obj Y => (homologyMap f j).hom x) n.symm
end

variable [IsCNL O] [IsCNL A]

theorem mem_of_vars [IsCNL R] [IsDomain R] [Algebra A R] (π : Ser O σ →+* R) (lo : IsLocalHom π) (B : Subalgebra A R) (fin : Module.Finite A B)
    (c : ∀ c, π (algebraMap O _ c) ∈ B) (x : ∀ i, π (Ser.X O i) ∈ B) (r) : π r ∈ B := by
  have := ArtinSoluble.CA.isCNL_of_finite_of_isDomain (algebraMap A B) (RingHom.finite_algebraMap.2 fin)
  let : Algebra O B := ((π.comp (algebraMap O _)).codRestrict B c).toAlgebra
  let := (π.comp (algebraMap O _)).toAlgebra
  let f : Ser O σ →ₐ[O] R := ⟨π, fun _ => rfl⟩
  let g : B →ₐ[O] R := ⟨B.val.toRingHom, fun _ => rfl⟩
  have : IsLocalHom f := ⟨lo.1⟩
  have l : IsLocalHom (algebraMap O R) := ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := Ser O σ)).1 a (lo.1 _ u)⟩
  have : IsLocalHom (algebraMap O B) := ⟨fun a u => l.1 a (u.map g)⟩
  obtain ⟨e, h⟩ := AnalyticLocalRing.ex (O := O) (fun i => (⟨_, x i⟩ : B)) fun i (u : IsUnit _) => Ser.X_mem i (lo.1 _ (u.map g))
  rw [show π r = (e r).1 from congr($(Ser.hom_ext f (g.comp e) fun i => (congrArg g (h i)).symm) r)]; exact (e r).2

variable (A) in
def Via (g : Ser O σ →+* k) : Prop := ∃ (r : ℕ) (e : A ≃+* Ser O (Fin r)) (ι : Ser O (Fin r) →ₐ[O] Ser O σ), ∀ a, g (ι (e a)) = algebraMap A k a

theorem ev_var (f : τ → σ) (i) : Ser.ev O (fun i => Ser.X O (f i)) (Ser.X O i) = Ser.X O (f i) := Ser.ev_X (fun i => Ser.X_mem (f i)) i

theorem Via.sm {g : Ser O σ →+* k} (v : Via A g) (h : Ser O τ →ₐ[O] Ser O σ) (sm : LiesInFiniteSubalgebra A (.range fun i => g (h (Ser.X O i)))) : LiesInFiniteSubalgebra A (.range fun x => g (h x)) := by
  obtain ⟨⟨r, e, ι, c⟩, B, fin, le⟩ := And.intro v sm
  refine ⟨B, fin, Set.range_subset_iff.2 fun x => ?_⟩
  obtain ⟨s, y, rfl⟩ := SerAux.exists_inc x
  obtain ⟨e', E⟩ := Ser.exists_equiv (O := O) (σ := s)
  obtain ⟨y, rfl⟩ := e'.surjective y
  obtain ⟨H, X⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (fun i => ι (Ser.X O i)) fun i : s => h (Ser.X O i.1)) <| by
    rintro (i | i) u; exacts [Ser.X_mem i (IsUnit.of_map ι _ u), Ser.X_mem i.1 (IsUnit.of_map h _ u)]
  have l := Ser.hom_ext (H.comp (Ser.ev O fun i => Ser.X O (.inl i))) ι fun i => by rw [AlgHom.comp_apply, ev_var, X]; rfl
  have l' := Ser.hom_ext (H.comp (Ser.ev O fun i => Ser.X O (.inr i))) (h.comp ((SerAux.inc O s).comp e'.toAlgHom)) fun i => by simp [ev_var, X, E]
  let I := RingHom.ker (g.comp H.toRingHom)
  have q : I.IsPrime := RingHom.ker_isPrime _
  have := isNoetherianRing_of_ringEquiv _ (Ser.exists_equiv (O := O) (σ := Fin r ⊕ s)).choose.symm.toRingEquiv
  have := Ser.isCompleteNoetherianLocal_series_quotient q.ne_top
  let : Algebra A (Ser O (Fin r ⊕ s)) := ((Ser.ev O fun i => Ser.X O (.inl i)).toRingHom.comp e.toRingHom).toAlgebra
  let φ : _ ⧸ I →ₐ[A] k := ⟨RingHom.kerLift _, fun a => (congrArg g congr($l (e a))).trans (c a)⟩
  have m : ∀ x, g (ι x) ∈ B := e.surjective.forall.2 fun a => c a ▸ B.algebraMap_mem a
  rw [show h (SerAux.inc O s (e' y)) = _ from congr($l'.symm y)]
  refine mem_of_vars (Ideal.Quotient.mk I) (.of_surjective _ Ideal.Quotient.mk_surjective) (B.comap φ) (.of_injective
    ((φ.comp (B.comap φ).val).codRestrict B (·.2)).toLinearMap fun _ _ e => Subtype.ext (RingHom.kerLift_injective _ (congrArg Subtype.val e))) (fun a => ?_) (fun i => ?_) _
  · change g (H _) ∈ B; rw [H.commutes, ← ι.commutes]; exact m _
  · change g (H _) ∈ B; rw [X i]; cases i; exacts [m _, le ⟨_, rfl⟩]

theorem Via.noeth {g : Ser O σ →+* k} (v : Via A g) (sm : LiesInFiniteSubalgebra A (.range fun i => g (Ser.X O i))) : IsNoetherianRing (_ ⧸ RingHom.ker g) := by
  obtain ⟨B, fin, le⟩ := v.sm (.id _ _) sm
  obtain ⟨r, e, ι, c⟩ := v
  let := (ι.toRingHom.comp e.toRingHom).toAlgebra
  let φ : _ ⧸ RingHom.ker g →ₐ[A] k := ⟨g.kerLift, c⟩
  have := Module.Finite.of_injective (φ.codRestrict B (by rintro ⟨x⟩; exact le ⟨x, rfl⟩)).toLinearMap fun _ _ e => g.kerLift_injective (congrArg Subtype.val e)
  exact .of_finite A _

variable {p n m b : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {t : Test}

theorem monic_poly (a : Fin (n + 1) → R) : (X ^ (n + 1) + poly a).Monic := monic_X_pow_add (degree_sum_fin_lt a)

theorem lift_poly {B : Subalgebra A k} {a : Fin (n + 1) → k} (h : ∀ i, a i ∈ B) : poly a = (poly fun i => (⟨_, h i⟩ : B)).map (algebraMap B k) := by
  simp [poly, Polynomial.map_sum]

theorem lift_Q {B : Subalgebra A k} {P : Dat D.K n k} {v} (h : ∀ i, P.a v i ∈ B) : ∃ q : B[X], q.Monic ∧ P.Q v = q.map (algebraMap B k) :=
  ⟨_, monic_poly fun i => (⟨_, h i⟩ : B), by rw [Polynomial.map_add, Polynomial.map_pow, map_X, ← lift_poly h, Dat.Q]⟩

theorem coeff_Q (P : Dat D.K n k) (v) (i : Fin (n + 1)) : (P.Q v).coeff i = P.a v i := by simp [Dat.Q, poly, Fin.val_inj, i.2.ne]

theorem a_mul {B : Subalgebra A k} {P : Dat D.K n k} {P₁ : Dat D.K m k} {P₂ : Dat D.K b k} {v} (e : P.Q v = P₁.Q v * P₂.Q v) (h : ∀ i, P₁.a v i ∈ B) (h' : ∀ i, P₂.a v i ∈ B) (i) :
    P.a v i ∈ B := by
  obtain ⟨⟨_, -, a⟩, _, -, b⟩ := And.intro (lift_Q h) (lift_Q h')
  rw [← coeff_Q, e, a, b, ← Polynomial.map_mul, coeff_map]; exact SetLike.coe_mem _

theorem mem_η (𝔣 : Frame W n S) {c v i} (h : 𝔣.var c = .η v i) : v.1 ∈ S.primes := by_contra fun m => by
  obtain ⟨e, E⟩ := 𝔣.exists_equiv
  have : e.symm (Ser.X _ c) ∈ (rel₀ (OO W) n S).comap 𝔣.ι := by
    rw [Ideal.mem_comap, E, e.apply_symm_apply, ev_var, h]
    simp only [rel₀, Ser.cut, Submodule.mem_iInf]
    exact fun _ _ _ _ _ _ h => congrFun (h.2 v m) i
  rw [𝔣.inj, Ideal.mem_bot, e.symm.map_eq_zero_iff] at this
  obtain ⟨e, E⟩ := Ser.exists_equiv (O := OO W) (σ := Fin 𝔣.r)
  simpa [this] using congrArg (MvPowerSeries.coeff (.single c 1)) (E c)

theorem a_frame (𝔣 : Frame W n S) {v : TamePrime D.K} (m : v.1 ∈ S.primes) : ∀ i, (uT (OO W) D.K n).a v i ∈ 𝔣.ι.range := ThetaCoefficients.a_mem _ fun k => by
  have : (-1) ^ (k.1 + 1) * (uT _ _ n).rev v (k + 1) ∈ 𝔣.ι.range := ⟨_, 𝔣.s ⟨⟨v.1, m⟩, v.2⟩ k⟩
  generalize 𝔣.ι.range = B at *
  rcases neg_one_pow_eq_or (𝕋 (OO W) D.K n) (k.1 + 1) with e | e <;> simpa [e] using this

theorem vars (𝔣 : Frame W n S) (B : Subring (𝕋 (OO W) D.K n)) (hι : ∀ a, 𝔣.ι a ∈ B) (h0 : ∀ a ∈ rel₀ (OO W) n S, a ∈ B) :
    (∀ a, Ser.X (OO W) (.par a) ∈ B) ∧ ∀ v i, Ser.X (OO W) (.η v i) ∈ B := by
  refine ⟨fun | .w => ?_ | .δ v g i => ?_, fun v i => ?_⟩
  · rw [← 𝔣.var_w, ← 𝔣.ι_X]; exact hι _
  · have k {a x} (h : 𝔣.ι a - (1 + x) ∈ B) : x ∈ B := by simpa using sub_mem (sub_mem (hι a) h) B.one_mem
    exact k (h0 _ (𝔣.δ v g i))
  · by_cases m : v.1 ∈ S.primes
    · exact Set.mem_of_eq_of_mem (s := (B : Set _)) (𝔣.η ⟨⟨v.1, m⟩, v.2⟩ i).symm (hι _)
    · refine h0 _ ?_
      simp only [rel₀, Ser.cut, Submodule.mem_iInf]
      exact fun _ _ _ _ _ _ h => congrFun (h.2 v m) i

theorem eqns {C : Cut n} {P P₁ P₂} (g : R →+* k) (h : ∀ r, C.Eqn (F := D.K) P P₁ P₂ r → g r = 0) (v) : (P.map g).Q v = (P₁.map g).Q v * (P₂.map g).Q v ∧
    (∀ i : Fin _, (poly ((P.map g).η v) %ₘ (P₁.map g).Q v).coeff i = (P₁.map g).η v i) ∧ ∀ i : Fin _, (poly ((P.map g).η v) %ₘ (P₂.map g).Q v).coeff i = (P₂.map g).η v i := by
  have a {n} (a : Fin (n + 1) → R) : poly (g ∘ a) = (poly a).map g := by simp [poly, Polynomial.map_sum]
  have q {n} (P : Dat D.K n R) : (P.map g).Q v = (P.Q v).map g := by simp [Dat.Q, a, Dat.map]
  have mo {n} (P : Dat D.K n R) : (P.Q v).Monic := monic_X_pow_add (degree_sum_fin_lt _)
  simp only [q, show poly ((P.map g).η v) = _ from a _, ← Polynomial.map_mul, ← map_modByMonic g (mo _), Polynomial.ext_iff, coeff_map]
  refine ⟨?_, ?_, ?_⟩ <;> refine fun i => (RingHom.sub_mem_ker_iff g).1 (h _ ?_)
  exacts [by rw [← coeff_sub]; exact .Q v i, .η v i, .η' v i]

variable (dp : S.IsDeep)
include dp

theorem isFin (𝔱 : ComplexChoices W D) (n b) (t : Test) : ∃ c, 𝔱.𝔫.IsFin (𝔱.fr n S).y.st (p ^ c) (t.tower n b S 𝔱) := by
  by_cases h : b + D.N ≤ n + 1
  · cases t; exacts [⟨0, .ord⟩, InductionComplexes.fin_comp 𝔱 dp h, InductionComplexes.fin_crit 𝔱 dp h]
  · rw [show t.tower n b S 𝔱 = (𝔱.fr n S).ord _ by cases t; exacts [rfl, dif_neg h, dif_neg h]]; exact ⟨0, .ord⟩

variable [CharZero k]

theorem exists_finite_subalgebra_hecke_mem {g : 𝕋 (OO W) D.K n →+* k} (o : (𝔱.fr n S).Occurs (t.tower n b S 𝔱) g j) (sm : LiesInFiniteSubalgebra A (.range (g.comp (𝔱.fr n S).ι))) :
    ∃ B : Subalgebra A k, Module.Finite A B ∧ ∀ v i, g ((uT _ _ n).a v i) ∈ B := by
  obtain ⟨c, fin⟩ := isFin dp 𝔱 n b t
  generalize t.tower n b S 𝔱 = τ at o fin
  generalize 𝔱.fr n S = 𝔣 at *
  obtain ⟨r, B⟩ := fin.betti (𝒜 := ⊥) (x := Sh.lim 𝔣.Λ) (𝔣.small.ok dp fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff))
    (ThetaCoefficients.isAE_comp_lim (𝔣 := 𝔣) (.id _)) (.inl rfl)
  obtain ⟨e, nat⟩ : ∃ e : 𝔣.cx τ g ≅ (tens (g.comp 𝔣.ι)).cx.obj ((𝔱.𝔫.cx S (Sh.lim 𝔣.Λ) ⊥).obj ((𝔱.𝔫.sharp 𝔣.y.st).obj τ)),
      ∀ T, ∃ f, 𝔣.op τ g T ≫ e.hom = e.hom ≫ (tens _).cx.map f := by
    obtain ⟨i⟩ : Nonempty (Sh.patchingFunctor (Sh.lim 𝔣.Λ) ⋙ (tens (g.comp 𝔣.ι)).cx ≅ Sh.patchingFunctor (g.comp 𝔣.x)) := by rw [Frame.x, ← RingHom.comp_assoc]; apply Sh.nonempty_patF_comp_tens_iso
    exact ⟨i.symm.app _, fun T => ⟨(𝔱.𝔫.op _ ⊥ T).app _, i.inv.naturality _⟩⟩
  obtain ⟨x, ne, ei⟩ := o
  obtain ⟨B, fin, le⟩ := sm.union (sm_eigenvalues_of_iso B (by rw [map_natCast]; exact NeZero.ne _) sm e nat ne)
  refine ⟨B, fin, fun v i => ?_⟩
  by_cases m : v.1 ∈ S.primes
  · exact le (.inl ((a_frame 𝔣 m i).imp fun _ => congrArg g))
  · exact ThetaCoefficients.a_mem (B.toSubring.comap g) (fun _ => le (.inr ⟨_, ei v m _⟩)) i

theorem sm_range_ser_X {g : Ser (OO W) σ →+* k} (via : Via A g) {P : Dat D.K n k} (hη : ∀ (B : Subalgebra A k) v i, P.η v i ∈ B)
    (ha : ∀ (B : Subalgebra A k) (v : TamePrime D.K), v.1 ∈ S.primes → ∀ i, P.a v i ∈ B) {h : 𝕋 (OO W) D.K m →ₐ[OO W] Ser (OO W) σ}
    (o : (𝔱.fr m S).Occurs (t.tower m b S 𝔱) (g.comp h.toRingHom) j) (dvd : ∀ v, (((uT _ _ m).map h).map g).Q v ∣ P.Q v)
    (eq : ∀ v (i : Fin (m + 1)), (poly (P.η v) %ₘ (((uT _ _ m).map h).map g).Q v).coeff i = g (h (Ser.X _ (.η v i))))
    (par : ∀ (B : Subalgebra A k) a, g (h (Ser.X _ (.par a))) ∈ B) : LiesInFiniteSubalgebra A (.range fun c => g (h (Ser.X _ c))) := by
  set P' := ((uT _ _ m).map h).map g
  have η {B : Subalgebra A k} {v} (a : ∀ i, P'.a v i ∈ B) (i) : g (h (Ser.X _ (.η v i))) ∈ B := by
    obtain ⟨q, mo, e⟩ := lift_Q a
    rw [← eq, e, lift_poly (hη B v), ← map_modByMonic _ mo, coeff_map]; exact SetLike.coe_mem _
  have int (v : TamePrime D.K) (m : v.1 ∈ S.primes) (i) : P'.a v i ∈ integralClosure A k := by
    obtain ⟨q, mo, e⟩ := lift_Q (ha (integralClosure A k) v m)
    exact isIntegral_trans _ (coeff_Q P' v i ▸ isIntegral_coeff_of_dvd q (P'.Q v) mo (monic_X_pow_add (degree_sum_fin_lt _)) (e ▸ dvd v) i)
  obtain ⟨e, E⟩ := (𝔱.fr m S).exists_equiv
  obtain ⟨B, fin, le⟩ := via.sm (h.comp (Ser.ev _ fun i => Ser.X _ ((𝔱.fr m S).var i))) ⟨_, Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) <|
    Set.forall_mem_range.2 fun c => by
      rw [AlgHom.comp_apply, ev_var]
      rcases e : (𝔱.fr m S).var c with a | ⟨v, i⟩ | ⟨v, i⟩
      exacts [par (integralClosure A k) a, η (int v (mem_η _ e)) i, int v ((𝔱.fr m S).mem c v i e) i], Algebra.subset_adjoin⟩
  obtain ⟨B, fin, m⟩ := exists_finite_subalgebra_hecke_mem dp o ⟨B, fin, Set.range_subset_iff.2 fun a => by rw [RingHom.comp_apply, E]; exact le ⟨e a, rfl⟩⟩
  exact ⟨B, fin, Set.range_subset_iff.2 fun | .par a => par B a | .η v i => η (m v) i | .a v i => m v i⟩

theorem noeth {C : Cut n} {g : C.𝕋₃ (OO W) D.K →+* k} (ker : rel₀ _ n S ≤ RingHom.ker (g.comp (C.in₀ _ _).toRingHom)) (pr : C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g) {j'}
    (o : (𝔱.fr C.k S).Occurs (t.tower C.k b S 𝔱) (g.comp (C.in₁ _ _).toRingHom) j) (o' : (𝔱.fr C.k' S).Occurs ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) j') :
    IsNoetherianRing (_ ⧸ RingHom.ker g) := by
  obtain ⟨A, _, _, _, via, hι⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (_ : Algebra A k), Via A g ∧ ∀ (B : Subalgebra A k) a, g (C.in₀ _ _ ((𝔱.fr n S).ι a)) ∈ B := by
    obtain ⟨e, E⟩ := (𝔱.fr n S).exists_equiv
    let i := ((g.comp (C.in₀ _ _).toRingHom).comp (𝔱.fr n S).ι).toAlgebra
    exact ⟨OO (𝔱.fr n S).Λ, inferInstance, show IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing (𝔱.fr n S).Λ)) from {}, i,
      ⟨_, e, (C.in₀ _ _).comp (Ser.ev _ fun i => Ser.X _ ((𝔱.fr n S).var i)), fun a => by rw [AlgHom.comp_apply, ← E]; rfl⟩, fun B => B.algebraMap_mem⟩
  have va (B : Subalgebra A k) := vars (𝔱.fr n S) (B.toSubring.comap (g.comp (C.in₀ _ _).toRingHom)) (hι B) fun a m => by
    rw [Subring.mem_comap, RingHom.mem_ker.1 (ker m)]; exact zero_mem _
  have ha (B : Subalgebra A k) (v : TamePrime D.K) (m : v.1 ∈ S.primes) (i) : (((uT _ _ n).map (C.in₀ (OO W) D.K)).map g).a v i ∈ B := by
    obtain ⟨a, e⟩ := a_frame (𝔱.fr n S) m i
    have := hι B a; rwa [e] at this
  have Z := Ideal.span_le.1 (le_sup_right.trans pr)
  have E := eqns (C := C) g fun _ h => Z h
  have δ {m} (h : 𝕋 (OO W) D.K m →ₐ[OO W] C.𝕋₃ (OO W) D.K) (B : Subalgebra A k) (a x) (e : g (C.in₀ _ _ (1 + Ser.X _ (.par a)) - h (1 + x)) = 0) : g (h x) ∈ B := by
    rw [map_add, map_add, map_one, map_one, add_sub_add_left_eq_sub, map_sub, sub_eq_zero] at e
    rw [← e]; exact (va B).1 a
  obtain ⟨B, fin, le⟩ := LiesInFiniteSubalgebra.union (sm_range_ser_X dp via (P := ((uT _ _ n).map (C.in₀ (OO W) D.K)).map g) (fun B => (va B).2) ha o (fun v => ⟨_, (E v).1⟩) (fun v => (E v).2.1) fun B => by
      rintro (_ | ⟨v, s, i⟩)
      exacts [Set.mem_of_eq_of_mem (s := (B : Set k)) ((RingHom.sub_mem_ker_iff g).1 (Z .w)).symm ((va B).1 .w), δ _ B (.δ v s (sh C.c i)) _ (Z (.δ v s i))])
    (sm_range_ser_X (t := .ord) (b := 0) dp via (P := ((uT _ _ n).map (C.in₀ (OO W) D.K)).map g) (fun B => (va B).2) ha o' (fun v => Dvd.intro_left _ (E v).1.symm) (fun v => (E v).2.2) fun B => by
      rintro (_ | ⟨v, s, i⟩)
      exacts [Set.mem_of_eq_of_mem (s := (B : Set k)) (pr (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))))) B.zero_mem,
        δ _ B (.δ v s (sh C.c' i)) _ (Z (.δ' v s i))])
  simp only [Set.union_subset_iff, Set.range_subset_iff] at le
  refine via.noeth ⟨B, fin, Set.range_subset_iff.2 ?_⟩
  rintro (c | c | c)
  · rw [← ev_var Sum.inl]
    rcases c with a | ⟨v, i⟩ | ⟨v, i⟩
    exacts [(va B).1 a, (va B).2 v i, a_mul (E v).1 (fun i => le.1 (.a v i)) (fun i => le.2 (.a v i)) i]
  · rw [← ev_var fun c => Sum.inr (Sum.inl c)]; exact le.1 c
  · rw [← ev_var fun c => Sum.inr (Sum.inr c)]; exact le.2 c

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.MeasureRelations
