import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.SeriesRepresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Dual
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
noncomputable section
open Filter Topology NumberField IsDedekindDomain Function
namespace ArtinSoluble.L.Op.ZetaOperatorExistence
open Z.K (Af Induces)
open C.Rec (Pole)
open Loc
variable {p : ℕ} [Fact p.Prime] {k K P : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Fintype P] [DecidableEq P]

section
variable {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (g : K →+* L)

theorem dense_of (h : Injective fun σ : Emb p L => σ.toRingHom.comp g) : DenseRange g := by
  have b := Field.powerBasisOfFiniteOfSeparable ℚ K
  have e := (Field.primitive_element_iff_algHom_eq_of_eval' ℚ_[p] (PadicAlgCl p) (fun _ => IsAlgClosed.splits _) (g b.gen)).2 fun σ τ e =>
    h (congrArg AlgHom.toRingHom (b.algHom_ext (f := (σ.toRingHom.comp g).toRatAlgHom) (g := (τ.toRingHom.comp g).toRatAlgHom) e))
  let C := g.fieldRange.topologicalClosure.toIntermediateField (K := ℚ_[p]) fun x =>
    map_mem_closure (continuous_algebraMap ℚ_[p] L) (Padic.denseRange_ratCast p x) (Set.forall_mem_range.2 fun q => ⟨q, by simp⟩)
  exact fun x => (e.ge.trans ((IntermediateField.adjoin_simple_le_iff (K := C)).2 (subset_closure ⟨_, rfl⟩))) trivial

theorem exists_iso (d : DenseRange g) (τ : L →ₐ[ℚ_[p]] ℂ_[p]) {ι σ w} (hw : Induces ι σ w) (E : ∀ x, τ (g x) = ι (σ x)) :
    ∃ f : w.adicCompletion K ≃+* L, IsHomeomorph f ∧ ∀ x, f (algebraMap K _ x) = g x := by
  obtain ⟨e, c, v, n, -⟩ := Z.K.Ad.padicEmb_spec hw
  have i : IsClosedEmbedding τ := τ.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 τ.toRingHom.injective)
  have ind : IsInducing e := IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 <| le_antisymm (c.tendsto' 0 0 e.map_zero).le_comap <|
    ((NormedAddGroup.nhds_zero_basis_norm_lt.comap _).le_basis_iff NormedAddGroup.nhds_zero_basis_norm_lt).2 fun r h => by
      obtain ⟨a, a0, l⟩ := Z.K.Ad.exists_small w h
      exact ⟨‖e (algebraMap K _ a)‖, by rw [v]; simpa, fun z h => (Z.K.Ad.v_le.1 (((n _ _).1 (le_of_lt h)).trans (Z.K.Ad.v_alg _).le)).trans_lt l⟩
  have ex (b) : e b ∈ τ.toRingHom.fieldRange :=
    (w.denseRange_algebraMap K).induction_on b (i.isClosed_range.preimage c) fun x => ⟨_, (E x).trans (v x).symm⟩
  obtain ⟨f, hf⟩ : ∃ f : w.adicCompletion K →+* L, τ ∘ f = e := ⟨τ.toRingHom.rangeRestrictFieldEquiv.symm.toRingHom.comp (e.codRestrict _ ex),
    funext fun x => congrArg Subtype.val (τ.toRingHom.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, ex x⟩)⟩
  rw [← hf] at ind v
  have ind := i.isInducing.of_comp_iff.1 ind
  have fx (x) := i.injective ((v x).trans (E x).symm)
  have s : Surjective f := fun y => d.induction_on y (AddMonoidHom.isUniformInducing_of_isInducing ind).isComplete_range.isClosed fun x => ⟨_, fx x⟩
  exact ⟨.ofBijective f ⟨f.injective, s⟩, isHomeomorph_iff_isEmbedding_surjective.2 ⟨⟨ind, f.injective⟩, s⟩, fx⟩

omit [FiniteDimensional ℚ_[p] L] in
theorem exists_emb (f : L →+* PadicAlgCl p) (c : Continuous f) : ∃ σ : Emb p L, ∀ x, σ x = f x :=
  ⟨⟨f, congrFun ((Padic.denseRange_ratCast p).equalizer (c.comp (continuous_algebraMap ℚ_[p] L)) (continuous_algebraMap ℚ_[p] _)
    (funext fun q => by simp only [comp_apply, map_ratCast]; exact map_ratCast f q))⟩, fun _ => rfl⟩
end

section
variable {L : P → Type} [∀ v, NormedField (L v)] [∀ v, NormedAlgebra ℚ_[p] (L v)] [∀ v, FiniteDimensional ℚ_[p] (L v)] (g : ∀ v, K →+* L v)
  (j : ℂ ≃+* PadicAlgCl p) (emb : (Σ v, Emb p (L v)) ≃ (K →+* ℂ)) (H : ∀ σ x, j (emb σ x) = σ.2 (g σ.1 x))
include H

theorem exists_places : ∃ pl : P ↪ Z.K.Pl K, (∀ w, w ∈ Set.range pl ↔ (p : 𝓞 K) ∈ w.asIdeal) ∧
    ∀ v, ∃ f : (pl v).adicCompletion K ≃+* L v, IsHomeomorph f ∧ ∀ x, f (algebraMap K _ x) = g v x := by
  have τ (v) : Emb p (L v) := IsAlgClosed.lift
  let c {v} (σ : Emb p (L v)) := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp σ
  obtain ⟨ι, E⟩ : ∃ ι : ℂ →+* ℂ_[p], ∀ v σ x, c σ (g v x) = ι (emb ⟨v, σ⟩ x) :=
    ⟨(algebraMap (PadicAlgCl p) _).comp j, fun v σ x => congrArg (algebraMap _ ℂ_[p]) (H ⟨v, σ⟩ x).symm⟩
  choose pl h u using fun v => Z.K.Ad.existsUnique_induces ι (emb ⟨v, τ v⟩)
  have inj (a b : Σ v, Emb p (L v)) (e : ∀ x, a.2 (g _ x) = b.2 (g _ x)) : a = b := emb.injective (RingHom.ext fun x => j.injective (by rw [H, H, e]))
  have iso (v w) (e : pl v = w) := exists_iso (g v) (dense_of (p := p) _ fun a b e => sigma_mk_injective (β := fun v => Emb p (L v)) (inj ⟨v, a⟩ ⟨v, b⟩ (RingHom.congr_fun e))) _
    (w := w) (e ▸ h v) (E v (τ v))
  refine ⟨⟨pl, fun a b e => ?_⟩, fun w => .trans ⟨?_, ?_⟩ (Z.K.Ad.exists_induces ι w), fun v => iso v _ rfl⟩
  · obtain ⟨f, hf, fx⟩ := iso a _ e
    obtain ⟨f', hf', fx'⟩ := iso b _ rfl
    obtain ⟨σ, e⟩ := exists_emb ((τ b).toRingHom.comp (f.symm.trans f').toRingHom)
      ((τ b).toLinearMap.continuous_of_finiteDimensional.comp (hf'.continuous.comp (f.toEquiv.continuous_symm_iff.2 hf.isOpenMap)))
    exact congrArg Sigma.fst (inj ⟨a, σ⟩ ⟨b, τ b⟩ fun x => (e _).trans (congrArg (τ b) ((congrArg f' (f.symm_apply_eq.2 (fx x).symm)).trans (fx' x))))
  · rintro ⟨v, rfl⟩; exact ⟨_, h v⟩
  · rintro ⟨σ, h⟩
    obtain ⟨⟨v, σ⟩, rfl⟩ := emb.surjective σ
    exact ⟨v, (u v w (by simpa only [Induces, ← E, C.Rec.norm_emb] using h)).symm⟩

theorem forms_eq_zero (l : ∀ v, L v →ₗ[ℚ_[p]] PadicAlgCl p) (h : ∀ x, ∑ v, l v (g v x) = 0) (v) : l v = 0 := by
  have ex (v) : ∃ c : Emb p (L v) → PadicAlgCl p, ∑ σ, c σ • σ.toLinearMap = l v := (Submodule.mem_span_range_iff_exists_fun _).1 <|
    ((linearIndependent_toLinearMap ℚ_[p] (L v) (PadicAlgCl p)).span_eq_top_of_card_eq_finrank' (by rw [AlgHom.card, Module.finrank_linearMap_self])).ge trivial
  choose c e using ex
  have z := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K ℂ).comp _ (RingHom.coe_monoidHom_injective.comp emb.injective))
    (fun σ => j.symm (c σ.1 σ.2)) (funext fun x => j.injective (by simpa [← e, H, Fintype.sum_sigma, -EmbeddingLike.apply_eq_iff_eq] using h x))
  rw [← e]
  exact Finset.sum_eq_zero fun σ _ => by rw [show c v σ = 0 from (map_eq_zero j.symm).1 (z ⟨v, σ⟩), zero_smul]
end

open Z.K in
theorem exists_lim (f : k →+ Unit → Af K) (b : Af k) : ∃ c, Tendsto f (Tm.fl b) (𝓝 c) := by
  have C {m : K} (m0 : m ≠ 0) : ∃ x, box .univ x m ∈ (Tm.fl b).map f := by
    obtain ⟨y, h⟩ := (Tm.cauchy b (Tm.Full.comap (P := Ad.boxGrp Unit .univ m) (fun x => (Ad.absorb (isCompact_singleton (x := x))
      ((Ad.isClopen_box .univ 0 m0).2.mem_nhds (Ad.mem_box_self _ _))).imp fun _ h => ⟨h.1, h.2 x rfl⟩) f) (1 : k)).exists
    refine ⟨f y, h.mono fun z h => Ad.sub_mem_box.1 ?_⟩
    rwa [sub_mem_comm_iff, smul_eq_mul, smul_eq_mul, mul_one, mul_one, AddSubgroup.mem_comap, f.map_sub] at h
  obtain ⟨x, h⟩ := C one_ne_zero
  obtain ⟨c, -, cl⟩ := Ad.isCompact_box x 1 (le_principal_iff.2 h)
  refine ⟨c, (Ad.hasBasis_box c).ge_iff.2 fun m m0 => ?_⟩
  have m0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 m0
  obtain ⟨x, h⟩ := C m0
  refine mem_of_superset h fun y hy => Ad.sub_mem_box.1 ?_
  rw [← sub_sub_sub_cancel_right y c x]
  exact (Ad.boxGrp Unit .univ (m : K)).sub_mem (Ad.sub_mem_box.2 hy) (Ad.sub_mem_box.2 ((Ad.isClopen_box _ _ m0).1.closure_subset (cl.mem_closure_of_mem _ h)))

theorem exists_unit {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    (i : k →+* A) [∀ a, ((𝓝 a).comap i).NeBot] (f : k →+* B) (h : ∀ a, ∃ c, Tendsto f ((𝓝 a).comap i) (𝓝 c)) (a : Aˣ) :
    ∃ c : Bˣ, Tendsto f ((𝓝 a.val).comap i) (𝓝 c.val) := by
  choose u h using h
  refine ⟨a.map ⟨⟨u, (tendsto_nhds_unique ((h 1).mono_left (i.map_one ▸ tendsto_pure_nhds i 1).le_comap) (tendsto_pure_nhds f 1)).trans f.map_one⟩, fun a b => ?_⟩, h _⟩
  exact tendsto_nhds_unique ((h (a * b)).comp (f := fun x : k × k => x.1 * x.2) (tendsto_comap_iff.2
    (((tendsto_comap.comp tendsto_fst).mul (tendsto_comap.comp tendsto_snd)).congr fun x => (i.map_mul x.1 x.2).symm)))
    ((((h a).comp tendsto_fst).mul ((h b).comp tendsto_snd)).congr fun x => (f.map_mul x.1 x.2).symm)

theorem exists_rep [Algebra k K] {N : ℕ} (b : Module.Basis P k (Matrix (Fin N) (Fin N) K)) : ∃ ρ : GL (Fin N) K × GL (Fin N) K →* GL P k,
    ∀ γ l, (ρ γ).val.mulVec (b.equivFun l) = b.equivFun (γ.1.val * l * γ.2⁻¹.val) :=
  let r : GL (Fin N) K × GL (Fin N) K →* Module.End k (Matrix (Fin N) (Fin N) K) :=
    ⟨⟨fun γ => LinearMap.mulLeftRight k (γ.1.val, γ.2⁻¹.val), LinearMap.ext (by simp)⟩, fun _ _ => LinearMap.ext (by simp [mul_assoc])⟩
  ⟨((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp r).toHomUnits, fun γ l => LinearMap.toMatrix_mulVec_repr b b (r γ) l⟩

section
variable {R : Type} [CommRing R] {I : P → Type}

def poles : Pole p (Σ v, I v) ≃ ∀ v, Pole p (I v) := ⟨fun a v => subPole (Sigma.mk v) a, fun a => ⟨fun i => (a i.1).e i.2, fun i => (a i.1).pos i.2⟩, fun _ => rfl, fun _ => rfl⟩

def sigmaTensorMatrix {d : Type} (A : ∀ v, Matrix (I v → d) (I v → d) R) : Matrix ((Σ v, I v) → d) ((Σ v, I v) → d) R :=
  .of fun x y => ∏ v, A v (fun σ => x ⟨v, σ⟩) fun σ => y ⟨v, σ⟩

theorem sigmaTensorMatrix_mul {d : Type} [∀ v, Fintype (I v → d)] [Fintype ((Σ v, I v) → d)] (A B : ∀ v, Matrix (I v → d) (I v → d) R) :
    sigmaTensorMatrix A * sigmaTensorMatrix B = sigmaTensorMatrix fun v => A v * B v := by
  ext x y
  simp only [sigmaTensorMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum, ← Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (.piCurry fun _ _ => d) _ _ fun _ => rfl

variable [TopologicalSpace R] [IsTopologicalRing R] {f : ∀ v, I v → R}

theorem null_pi (h : ∀ v, Tendsto (f v) cofinite (𝓝 0)) : Tendsto (fun a : ∀ v, I v => ∏ v, f v (a v)) cofinite (𝓝 0) := by
  rw [← coprodᵢ_cofinite, Filter.coprodᵢ, tendsto_iSup]
  refine fun w => (tendsto_iff_ultrafilter ..).2 fun U l => ?_
  have ex (v) : ∃ c, Tendsto (f v) (U.map (· v)) (𝓝 c) := by
    obtain l | ⟨a, e⟩ := (U.map (· v)).le_cofinite_or_eq_pure
    exacts [⟨0, (h v).mono_left l⟩, e ▸ ⟨_, tendsto_pure_nhds _ a⟩]
  choose c t using ex
  have := ((h w).comp (tendsto_iff_comap.2 l)).mul (tendsto_finset_prod {w}ᶜ fun v _ => tendsto_map'_iff.1 (t v))
  rw [zero_mul] at this
  exact this.congr fun a => (Fintype.prod_eq_mul_prod_compl w fun v => f v (a v)).symm

theorem sum_pi [T2Space R] {s : P → R} {S} (h : ∀ v, HasSum (f v) (s v)) (H : HasSum (fun a : ∀ v, I v => ∏ v, f v (a v)) S) : S = ∏ v, s v := by
  classical
  refine tendsto_nhds_unique (Tendsto.comp H (tendsto_atTop_finset_of_monotone (f := Fintype.piFinset) (fun _ _ => Fintype.piFinset_subset _ _)
    fun a => ⟨fun v => {a v}, by simp⟩)) ?_
  simp only [comp_def, ← Finset.prod_univ_sum]
  exact tendsto_finset_prod _ fun v _ => Tendsto.comp (g := fun t => ∑ i ∈ t, f v i) (h v)
    ((monotone_eval (α := fun v => Finset (I v)) v).tendsto_atTop_atTop fun b => ⟨update ⊥ v b, by simp⟩)
end

theorem exists_coords (rank : Module.finrank ℚ k = 2) {x : k} {d : ℕ} (hx : x ^ 2 = -(d : k)) (d0 : 0 < d) (y : k) : ∃ a b : ℚ, a + b * x = y := by
  have li : LinearIndependent ℚ ![1, x] := (LinearIndependent.pair_iff' one_ne_zero).2 fun a e => by
    rw [← e, Rat.smul_one_eq_cast] at hx
    have : a ^ 2 = -d := Rat.cast_injective (α := k) (by simpa using hx)
    nlinarith [(Nat.cast_pos (α := ℚ)).2 d0]
  have := (li.span_eq_top_of_card_eq_finrank' rank.symm).ge (Submodule.mem_top (x := y))
  simpa only [Matrix.range_cons_cons_empty, Submodule.mem_span_pair, Rat.smul_def, mul_one] using this

end ArtinSoluble.L.Op.ZetaOperatorExistence
