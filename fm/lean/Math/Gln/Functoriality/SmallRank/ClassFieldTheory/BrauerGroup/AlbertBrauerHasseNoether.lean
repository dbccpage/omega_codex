import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNorm
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
section
open scoped TensorProduct NumberField
open Matrix Polynomial DefiniteUnitaryGroup.CyclicAlgebraConstruction IsDedekindDomain NumberField
namespace SimpleTraceFormula.BrauerLocalSplitting
variable {n : ℕ} {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
theorem below (ψ : E →+* K) (w : HeightOneSpectrum (𝓞 K)) : ∃ (v : HeightOneSpectrum (𝓞 E))
    (f : v.adicCompletion E →+* w.adicCompletion K), ∀ a, f (algebraMap E _ a) = algebraMap K _ (ψ a) := by
  let c := RingOfIntegers.mapRingHom ψ
  letI : Algebra (𝓞 E) (𝓞 K) := c.toAlgebra
  have : Algebra.IsIntegral (𝓞 E) (𝓞 K) := ⟨fun x => by
    obtain ⟨p, hp, h⟩ := (NumberField.RingOfIntegers.isIntegral x)
    refine ⟨p.map (algebraMap ℤ (𝓞 E)), hp.map _, ?_⟩
    rw [eval₂_map, show (algebraMap (𝓞 E) (𝓞 K)).comp (algebraMap ℤ (𝓞 E)) = algebraMap ℤ (𝓞 K) from
      RingHom.ext_int _ _]
    exact h⟩
  have hp : (w.asIdeal.comap c).IsPrime := Ideal.comap_isPrime c w.asIdeal
  let v : HeightOneSpectrum (𝓞 E) := ⟨w.asIdeal.comap c, hp, fun h => w.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)⟩
  obtain ⟨f, hf⟩ := WeilDeligneTheory.F.PlaceLiesOverAlong₂.ex (c := ψ) (v := v) (w := w) rfl
  exact ⟨v, f, hf.2⟩
variable {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] [Algebra.IsCentral E B]
theorem loc {P : E[X]} (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) (hP : Irreducible P)
    (hm : P.Monic) (hdeg : P.natDegree = n)
    (H : ∀ w : HeightOneSpectrum (𝓞 E), Nonempty (w.adicCompletion E ⊗[E] B ≃ₐ[w.adicCompletion E]
      Matrix (Fin n) (Fin n) (w.adicCompletion E)) ∨
      ∃ x : w.adicCompletion E ⊗[E] B, minpoly (w.adicCompletion E) x = P.map (algebraMap E _))
    (ψ : E →+* K) (r : K) (hr : P.eval₂ ψ r = 0) (w : HeightOneSpectrum (𝓞 K)) :
    HasMatrixRepresentation B n ((algebraMap K (w.adicCompletion K)).comp ψ) := by
  obtain ⟨v, f, hf⟩ := below ψ w
  have hφ : (algebraMap K (w.adicCompletion K)).comp ψ = f.comp (algebraMap E _) := RingHom.ext fun a => (hf a).symm
  rcases H v with ⟨⟨e⟩⟩ | ⟨x, hx⟩
  · rw [hφ]; exact (of_alg e.toAlgHom).map f
  letI : Algebra E (w.adicCompletion K) := ((algebraMap K (w.adicCompletion K)).comp ψ).toAlgebra
  let f' : v.adicCompletion E →ₐ[E] w.adicCompletion K := { f with commutes' := fun a => hf a }
  obtain ⟨q, hq⟩ := DefiniteUnitaryGroup.exists_isReducedCharpoly (A := v.adicCompletion E) hn hd x
  have hqd : q.natDegree = n := by
    have := congrArg natDegree hq.2
    rw [natDegree_pow, LinearMap.charpoly_natDegree, Module.finrank_baseChange, hd, sq] at this
    exact (Nat.eq_of_mul_eq_mul_left hn this.symm).symm
  have hqP : q = P.map (algebraMap E _) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (hm.map (algebraMap E (v.adicCompletion E))) hq.1 ?_
      (by rw [hqd, natDegree_map, hdeg])
    rw [← hx]; exact minpoly.dvd _ _ (DefiniteUnitaryGroup.aeval_reducedCharpoly_eq_zero hn hd x q hq)
  refine eigen hd _ _ (DefiniteUnitaryGroup.isReducedCharpoly_map f' hq) ?_ (algebraMap K _ r) ?_
  · rw [hqP, Polynomial.map_map]; exact ((hP.separable).map)
  · rw [hqP, Polynomial.map_map, IsRoot, eval_map]
    change eval₂ (f'.toRingHom.comp (algebraMap E _)) _ P = 0
    rw [show f'.toRingHom.comp (algebraMap E _) = (algebraMap K (w.adicCompletion K)).comp ψ from
      RingHom.ext fun a => hf a, ← hom_eval₂, hr, map_zero]
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open scoped TensorProduct NumberField
open Matrix Polynomial DefiniteUnitaryGroup.CyclicAlgebraConstruction IsDedekindDomain NumberField
namespace SimpleTraceFormula.BrauerLocalSplitting
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] [Algebra.IsCentral E B]
theorem no_real {K : Type} [Field K] (ψ : E →+* K) (φ : K →+* ℝ) : False := by
  have := IsTotallyComplex.isComplex (InfinitePlace.mk (Complex.ofRealHom.comp (φ.comp ψ)))
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_mk_iff] at this
  exact this (by ext x; simp [ComplexEmbedding.conjugate])
theorem norm_one {K M : Type} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] (y : M) :
    Algebra.norm K ((1 : K) ⊗ₜ[K] y) = Algebra.norm K y := by
  rw [← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid K M)]; simp
theorem step (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) {K M : Type} [Field K] [NumberField K] [Field M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M] (ψ : E →+* K)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), HasMatrixRepresentation B n ((algebraMap K (w.adicCompletion K)).comp ψ))
    (hc : IsCyclic (M ≃ₐ[K] M)) (hM : HasMatrixRepresentation B n ((algebraMap K M).comp ψ)) : HasMatrixRepresentation B n ψ := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := M ≃ₐ[K] M)
  obtain ⟨a, a0, ha⟩ := key (M := M) (φ := ψ) hσ hn hd hM
  have hK := (ha K).2
  rw [Algebra.algebraMap_self, RingHom.id_comp] at hK
  refine hK ?_
  obtain ⟨y, hy⟩ := ClassFieldsTheory.hasseNorm K M hc a a0 (fun w => by
    have : CharZero (w.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
    exact (ha _).1 (hloc w)) (fun φ => (no_real ψ φ).elim)
  exact ⟨1 ⊗ₜ y, by rw [norm_one, hy]; rfl⟩
theorem descent (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) (p : ℕ) [Fact p.Prime] {P : E[X]} (hP : Irreducible P)
    (hm : P.Monic) (hdeg : P.natDegree = n)
    (H : ∀ w : HeightOneSpectrum (𝓞 E), Nonempty (w.adicCompletion E ⊗[E] B ≃ₐ[w.adicCompletion E]
      Matrix (Fin n) (Fin n) (w.adicCompletion E)) ∨
      ∃ x : w.adicCompletion E ⊗[E] B, minpoly (w.adicCompletion E) x = P.map (algebraMap E _)) :
    ∀ (d : ℕ) (K M : Type) [Field K] [NumberField K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (ψ : E →+* K) (r : K), P.eval₂ ψ r = 0 → Module.finrank K M = d → IsPGroup p (M ≃ₐ[K] M) →
    HasMatrixRepresentation B n ((algebraMap K M).comp ψ) → HasMatrixRepresentation B n ψ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K M _ _ _ _ _ _ ψ r hr hdM hG hM
  by_cases h1 : Module.finrank K M = 1
  · simpa [h1] using hM.res
  have : Nontrivial (M ≃ₐ[K] M) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    exact lt_of_le_of_ne Module.finrank_pos (Ne.symm h1)
  have := hG.center_nontrivial
  obtain ⟨⟨z, hz⟩, z1⟩ := exists_ne (1 : Subgroup.center (M ≃ₐ[K] M))
  have z1' : z ≠ 1 := fun h => z1 (Subtype.ext h)
  let N := Subgroup.zpowers z
  have : N.Normal := ⟨fun x hx g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ hz k) g, mul_inv_cancel_right]; exact hx⟩
  let K' := IntermediateField.fixedField N
  have : NumberField K' := NumberField.of_module_finite K K'
  have hcyc : IsCyclic (M ≃ₐ[K'] M) := by
    have e := (IntermediateField.fixingSubgroupEquiv K').symm
    rw [IntermediateField.fixingSubgroup_fixedField] at e
    exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  have hK' := step hn hd ((algebraMap K K').comp ψ) (fun w => loc hn hd hP hm hdeg H _ (algebraMap K K' r)
    (by rw [← hom_eval₂, hr, map_zero]) w) hcyc (by rwa [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq])
  have hlt : Module.finrank K K' < d := by
    rw [← hdM, ← Module.finrank_mul_finrank K K' M]
    refine lt_mul_of_one_lt_right Module.finrank_pos ?_
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, orderOf]
    exact lt_of_le_of_ne (orderOf_pos z).nat_succ_le (fun h => z1' (orderOf_eq_one_iff.1 h.symm))
  exact ih _ hlt K K' ψ r hr rfl (hG.of_surjective (AlgEquiv.restrictNormalHom K')
    (AlgEquiv.restrictNormalHom_surjective M)) hK'
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open scoped TensorProduct NumberField
open Matrix Polynomial IsDedekindDomain NumberField
namespace SimpleTraceFormula.BrauerLocalSplitting
def unopHom {L D : Type} [Field L] [Ring D] (F : L →+* Dᵐᵒᵖ) : L →+* D where
  toFun x := (F x).unop
  map_one' := by simp
  map_mul' x y := by rw [mul_comm, map_mul, MulOpposite.unop_mul]
  map_zero' := by simp
  map_add' x y := by simp
theorem exists_algHom_of_hasMatrixRepresentation {E L B : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [DivisionRing B] [Algebra E B]
    [FiniteDimensional E B] {n : ℕ} (hd : Module.finrank E B = n ^ 2) (hL : Module.finrank E L = n)
    (h : HasMatrixRepresentation B n (algebraMap E L)) : ∃ G : L →ₐ[E] B, True := by
  obtain ⟨ρ, hρ⟩ := h
  let κ : L →+* Module.End E (Fin n → L) :=
    { toFun := fun ℓ => (LinearMap.lsmul L (Fin n → L) ℓ).restrictScalars E
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_smul]; ring
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [add_smul] }
  obtain ⟨F, hF⟩ := comm (col E ρ) (fun e v => by rw [col_apply, hρ, scal_mulVec, algebraMap_smul])
    (by simp [Module.finrank_pi_fintype, hL, hd, sq]) κ (fun c d => LinearMap.ext fun v => by
      simp [κ, col_apply, mulVec_smul])
  exact ⟨{ toRingHom := unopHom F,
            commutes' := fun e => by
              change (F _).unop = _
              rw [hF (algebraMap E L e) e (fun v => algebraMap_smul L e v)]; rfl }, trivial⟩
end SimpleTraceFormula.BrauerLocalSplitting
namespace SimpleTraceFormula
open BrauerLocalSplitting
theorem albert_brauer_hasse_noether : AlbertBrauerHasseNoether := by
  intro E _ _ _ n B _ _ _ hn hc hd P hm hP hdeg H
  have : Fact (Irreducible P) := ⟨hP⟩
  let L := AdjoinRoot P
  have : FiniteDimensional E L := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : NumberField L := NumberField.of_module_finite E L
  have hL : Module.finrank E L = n := by rw [(AdjoinRoot.powerBasis hP.ne_zero).finrank]; simpa using hdeg
  let ψ := algebraMap E L
  have hr : P.eval₂ ψ (AdjoinRoot.root P) = 0 := AdjoinRoot.eval₂_root P
  suffices hR : HasMatrixRepresentation B n ψ by
    obtain ⟨G, -⟩ := exists_algHom_of_hasMatrixRepresentation hd hL hR
    refine ⟨G (AdjoinRoot.root P), (minpoly.eq_of_irreducible_of_monic hP ?_ hm).symm⟩
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  refine gcd (fun p hp => ?_) hn
  have : Fact p.Prime := ⟨hp⟩
  let Ω := AlgebraicClosure L
  obtain ⟨e⟩ := DefiniteUnitaryGroup.nonempty_baseChange_algEquiv_matrix (E := E) (B := B) hd Ω
  obtain ⟨ρ, hρ⟩ := of_alg e.toAlgHom
  let bs := Module.finBasis E B
  let T : Set Ω := Set.range fun t : Fin (Module.finrank E B) × Fin n × Fin n => ρ (bs t.1) t.2.1 t.2.2
  let M₀ := IntermediateField.adjoin L T
  have : FiniteDimensional L M₀ := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let M := IntermediateField.normalClosure L M₀ Ω
  have : IsGalois L M := {}
  have hent : ∀ b i j, ρ b i j ∈ M := fun b => by
    have hb : b ∈ Submodule.span E (Set.range bs) := bs.span_eq ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact fun i j => IntermediateField.le_normalClosure M₀ (IntermediateField.subset_adjoin L T ⟨(k, i, j), rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => intro i j; simpa using M.add_mem (hx i j) (hy i j)
    | smul c x _ hx =>
      intro i j
      rw [Algebra.smul_def, map_mul, hρ]
      simp only [scalar_apply, diagonal_mul]
      refine M.mul_mem ?_ (hx i j)
      rw [IsScalarTower.algebraMap_apply E L Ω]
      exact M.algebraMap_mem _
  let ρM : B →+* Matrix (Fin n) (Fin n) M :=
    { toFun := fun b => Matrix.of fun i j => ⟨ρ b i j, hent b i j⟩
      map_one' := by ext i j; simp [one_apply]; split_ifs <;> rfl
      map_mul' := fun a b => by ext i j; simp [mul_apply]
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hM : HasMatrixRepresentation B n ((algebraMap L M).comp ψ) := ⟨ρM, fun c => by
    ext i j
    simp only [ρM, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, of_apply, hρ, scalar_apply, diagonal_apply]
    split_ifs <;> first | rfl | simp [ψ, ← IsScalarTower.algebraMap_apply] | exact Subtype.ext rfl⟩
  let Pp : Sylow p (M ≃ₐ[L] M) := default
  let F' := IntermediateField.fixedField (Pp : Subgroup (M ≃ₐ[L] M))
  have : NumberField F' := NumberField.of_module_finite L F'
  have : IsGalois F' M := IsGalois.tower_top_of_isGalois L F' M
  have hpg : IsPGroup p (M ≃ₐ[F'] M) := by
    have e := IntermediateField.fixingSubgroupEquiv F'
    rw [IntermediateField.fixingSubgroup_fixedField] at e
    exact Pp.isPGroup'.of_equiv e
  have hF := descent hn hd p hP hm hdeg H _ F' M ((algebraMap L F').comp ψ) (algebraMap L F' (AdjoinRoot.root P))
    (by rw [← hom_eval₂, hr, map_zero]) rfl hpg (by rwa [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq])
  refine ⟨_, fun hdv => ?_, hF.res⟩
  have e1 := Module.finrank_mul_finrank L F' M
  rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank L M, ← Pp.index_mul_card] at e1
  rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos e1] at hdv
  exact Pp.not_dvd_index hdv
end SimpleTraceFormula
end
