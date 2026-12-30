import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative PadicInt
open ProPGrothendieck.IR (ContinuousTwistedCocycles HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations CommutatorTracesDetectTranslation cs)
section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
def h1A (f : P → ℤ_[p]) : Prop := Continuous f ∧ ∀ u v, f (u * v) = f u + f v
theorem toAdd_hom_condition (l : HomSpace p P) : h1A fun y => (l y).toAdd := ⟨l.continuous, fun u v => congrArg toAdd (map_mul l u v)⟩
theorem h1A.comp {f : P → ℤ_[p]} (h : h1A f) {P' : Type} [Group P'] [TopologicalSpace P'] (g : P' →* P) (c : Continuous g) : h1A fun y => f (g y) :=
  ⟨h.1.comp c, fun u v => by beta_reduce; rw [map_mul, h.2]⟩
variable {r : ℕ} {x : Fin (r + 2) → P} (fe : IsFreeProPOn₂ p x)
include fe
theorem h1_bas : ∃ b : Fin (r + 2) → P → ℤ_[p], (∀ i, h1A (b i)) ∧ (∀ i j, b i (x j) = (1 : Matrix _ _ ℤ_[p]) i j) ∧ ∀ f, h1A f → ∀ y, f y = ∑ k, f (x k) * b k y := by
  have pg : ∀ n, IsPGroup p (Multiplicative (ZMod (p ^ n))) := fun n => .of_card (n := n) (by simp)
  have ex : ∀ v : Fin (r + 2) → ℤ_[p], ∃ f, h1A f ∧ ∀ j, f (x j) = v j := fun v => by
    choose t t1 t2 using fun n => fe.2 _ (pg n) fun j => ofAdd (toZModPow n (v j))
    choose f hf using fun y => MeasureValuedCocycles.exists_padicInt_of_compatible_residues₂ (fun n => (t n y).toAdd) fun n m le => congrArg toAdd (DFunLike.congr_fun
      (t2 n ((ZMod.castHom (pow_dvd_pow p le) (ZMod (p ^ n))).toAddMonoidHom.toMultiplicative.comp (t m)) ⟨(t1 m).1.comp _, funext fun j => by
        have := congrFun (t1 m).2 j
        simp only [Function.comp_apply] at this
        simp [this, cast_toZModPow _ _ le]⟩) y)
    exact ⟨f, ⟨MeasureValuedCocycles.continuous_of_isLocallyConstant_toZModPow₂ f fun n => by simp only [hf]; exact (t1 n).1, fun u w => ext_of_toZModPow.1 fun n => by simp [hf]⟩,
      fun j => ext_of_toZModPow.1 fun n => (hf _ n).trans (congrFun (t1 n).2 j)⟩
  have uq : ∀ f g : P → ℤ_[p], h1A f → h1A g → (∀ j, f (x j) = g (x j)) → ∀ y, f y = g y := fun f g a b e y => ext_of_toZModPow.1 fun n =>
    DFunLike.congr_fun ((fe.2 _ (pg n) _).unique (y₁ := .mk' (fun y => ofAdd (toZModPow n (f y))) fun u v => by simp [a.2]) (y₂ := .mk' (fun y => ofAdd (toZModPow n (g y))) fun u v => by simp [b.2])
      ⟨(MeasureValuedCocycles.isLocallyConstant_toZModPow₉ n).comp_continuous a.1, funext fun j => congrArg (fun z => ofAdd (toZModPow n z)) (e j)⟩ ⟨(MeasureValuedCocycles.isLocallyConstant_toZModPow₉ n).comp_continuous b.1, rfl⟩) y
  choose b b1 b2 using fun i : Fin (r + 2) => ex ((1 : Matrix _ _ ℤ_[p]) i)
  exact ⟨b, b1, b2, fun f a => uq _ _ a ⟨continuous_finsetSum _ fun k _ => continuous_const.mul (b1 k).1, fun u v => by simp only [(b1 _).2, mul_add, Finset.sum_add_distrib]⟩
    fun j => by simp [b2, Matrix.one_apply]⟩
variable {E : Type} [Group E] [TopologicalSpace E]
theorem h1_tau (g : E →* MulAut P) (c : Continuous fun z : E × P => g z.1 z.2) : ∃ τ : E →* Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ_[p], Continuous τ ∧ ∀ u, τ u = 1 → ∀ f : P → ℤ_[p], h1A f → ∀ y, f (g u y) = f y := by
  obtain ⟨b, b1, b2, b3⟩ := h1_bas fe
  have k := fun u i => b3 _ ((b1 i).comp (g u).toMonoidHom (c.comp (Continuous.prodMk_right u)))
  refine ⟨⟨⟨fun u => .of fun i j => b i (g u (x j)), Matrix.ext fun i j => by simp [b2]⟩, fun u v => Matrix.ext fun i j => (congrArg (fun t : MulAut P => b i (t (x j))) (map_mul g u v)).trans (k u i _)⟩,
    continuous_matrix fun i j => (b1 i).1.comp (c.comp (Continuous.prodMk_left _)), fun u o f a y => ?_⟩
  rw [b3 f a, b3 f a y]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ((k u i y).trans ?_)
  have : ∀ j, b i (g u (x j)) = (1 : Matrix _ _ ℤ_[p]) i j := fun j => congrFun₂ o i j
  simp [this, Matrix.one_apply]
omit [Group E] in
theorem h1_sq [CompactSpace P] {e : E} (g : E → P → P) (c : Continuous fun z : E × P => g z.1 z.2) (o : ∀ y, g e y = y) : ∀ᶠ a in 𝓝 e, ∀ f : P → ℤ_[p], h1A f → ∀ y, (p : ℤ_[p]) ^ 2 ∣ f (g a y) - f y := by
  obtain ⟨b, b1, -, b3⟩ := h1_bas fe
  refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := e) (P := fun a y => ∀ k, toZModPow 2 (b k (g a y) - b k y) = 0) fun y _ => eventually_all.2 fun k => ?_).mono fun a h f m y => ?_
  · simpa [o] using ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ 2).comp_continuous (((b1 k).1.comp c).sub ((b1 k).1.comp continuous_snd))).eventually_eq (e, y)
  rw [b3 f m, b3 f m y, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  rw [← mul_sub]
  exact (Ideal.mem_span_singleton.1 ((ker_toZModPow 2).le (h y trivial k))).mul_left _
omit fe [TopologicalSpace E] in
theorem h1_tr {O : Subgroup P} [O.FiniteIndex] (ρ : E →* MulAut P) {a n : E} (c : Continuous (ρ a)) (m : a ∈ finiteIndexSubgroupStabilizer ρ O) (t : Tr p O (ρ n)) : Tr p O (ρ (a * n * a⁻¹)) := fun y => by
  obtain ⟨z, e, k⟩ := t ⟨_, inv_mem m _ y.2⟩
  refine ⟨⟨_, m _ z.2⟩, by simp [e], fun l => (k (l.comp ⟨((ρ a).toMonoidHom.comp O.subtype).codRestrict O fun w => m _ w.2, (c.comp continuous_subtype_val).subtype_mk _⟩)).trans (congrArg l (Subtype.ext ?_))⟩
  change ρ a (ρ a⁻¹ y) = y
  simp
end
theorem h1_ind {A P Y : Type} [TopologicalSpace A] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [Group Y] [TopologicalSpace Y] [T2Space Y] {q : P →* Y} (cq : Continuous q)
    (sq : Function.Surjective q) {σ : A → P → P} {κ : A → Y → Y} (c : Continuous fun z : A × P => σ z.1 z.2) (e : ∀ a y, κ a (q y) = q (σ a y)) : Continuous fun z : A × Y => κ z.1 z.2 := by
  rw [← ((IsOpenQuotientMap.id (X := A)).prodMap (MonoidHom.isOpenQuotientMap_of_isQuotientMap (cq.isClosedMap.isQuotientMap cq sq))).continuous_comp_iff]
  exact (cq.comp c).congr fun z => (e _ _).symm
theorem h1_core (fo : GroupTupleLemma) (sm : BallToAllCharacters) (l0 : L0) {p : ℕ} [Fact p.Prime] {P A : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {r} {x : Fin (r + 2) → P}
    (fe : IsFreeProPOn₂ p x) (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (D : Subgroup A) [CompactSpace D] {σ σ' : A →* MulAut P} (c : Continuous fun z : A × P => σ z.1 z.2)
    (c' : Continuous fun z : A × P => σ' z.1 z.2) (e : ∀ d ∈ D, σ d = σ' d) {q : P →* Y.Q} (cq : Continuous q) (sq : Function.Surjective q) {κ κ' : A →* MulAut Y.Q} (k : ∀ a y, κ a (q y) = q (σ a y))
    (k' : ∀ a y, κ' a (q y) = q (σ' a y)) (inn : MulAut.conj.range ≤ (κ.comp D.subtype).range) (ir : ActsIrreduciblyOnLayer p (cs (κ.comp D.subtype).range) ⊤) (nt : DetectsOrderPTranslations p (cs (κ.comp D.subtype).range) ⊤)
    (O : OpenSubgroup P) (bl : ContainsCharacterBall p (ActionPairRelation O.toSubgroup · σ σ')) : ∀ᶠ a in 𝓝 1, ∀ (l : HomSpace p Y.Q) y, l (κ a y) = l (κ' a y) := by
  have ck := h1_ind cq sq c k
  have ck' := h1_ind cq sq c' k'
  have cd : Continuous fun z : D × Y.Q => κ z.1 z.2 := ck.comp (continuous_subtype_val.prodMap continuous_id)
  let E : Subgroup D :=
    { carrier := {d | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ.comp D.subtype d y) = l y}
      one_mem' l _ y := by rw [map_one]; rfl
      mul_mem' a b l o y := by rw [map_mul]; exact (a l o _).trans (b l o y)
      inv_mem' {d} a l o y := (a l o _).symm.trans (by rw [map_inv, MulAut.apply_inv_self]) }
  have : CompactSpace E := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    change IsClosed {d | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ.comp D.subtype d y) = l y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun o => isClosed_iInter fun y => isClosed_eq (o.comp (cd.comp (Continuous.prodMk_left y))) continuous_const))
  let ε : E →* A := D.subtype.comp E.subtype
  have cε : Continuous ε := continuous_subtype_val.comp continuous_subtype_val
  have eT : HomologyTrivialStabilizer₂ p (cs (κ.comp ε).range) ⊤ = HomologyTrivialStabilizer₂ p (cs (κ.comp D.subtype).range) ⊤ := Set.ext fun k => and_congr_left fun o => ⟨by
    rintro ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, c⟩
    exact ⟨_, ⟨_, ⟨d.1, rfl⟩, rfl⟩, c⟩, by
    rintro ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, c⟩
    exact ⟨_, ⟨_, ⟨⟨d, fun l cl y => (congrArg l (c ⟨y, trivial⟩).symm).trans (o (l.comp (⊤ : Subgroup Y.Q).subtype) (cl.comp continuous_subtype_val) ⟨y, trivial⟩)⟩, rfl⟩, rfl⟩, c⟩⟩
  have ce : Continuous fun z : E × P => σ.comp ε z.1 z.2 := c.comp (cε.prodMap continuous_id)
  have fi : ∀ V : OpenSubgroup P, V.toSubgroup.FiniteIndex := fun V => have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen; V.toSubgroup.finiteIndex_of_finite_quotient
  have := fi O
  let O' : OpenSubgroup P := ⟨⨅ d, O.toSubgroup.comap (σ.comp ε d).toMonoidHom, Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : P)) (P := fun y d => σ.comp ε d y ∈ O) fun d _ => (O.isOpen.preimage (ce.comp continuous_swap)).mem_nhds (by simp))
    fun y o => Subgroup.mem_iInf.2 fun d => o d trivial)⟩
  have le : O'.toSubgroup ≤ O.toSubgroup := fun y o => by simpa using Subgroup.mem_iInf.1 o 1
  obtain ⟨s, w, fw⟩ := fo p P r x Y.odd fe O'
  obtain ⟨g, hg⟩ := l1_res (σ.comp ε) O'.toSubgroup ⊤ fun a _ y o => Subgroup.mem_iInf.2 fun d => by simpa using Subgroup.mem_iInf.1 o (d * a)
  obtain ⟨τ, cτ, hτ⟩ := h1_tau fw (g.comp ((MonoidHom.id E).codRestrict ⊤ fun _ => trivial)) (continuous_induced_rng.2 ((ce.comp (continuous_id.prodMap continuous_subtype_val)).congr fun z => (hg ⟨z.1, trivial⟩ z.2).symm))
  have st := Subgroup.isOpen_of_mem_nhds _ (finiteIndexStabilizer_mem_nhds_one (σ.comp ε) O.toSubgroup ce O.isOpen O.isClosed.isCompact)
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one ⟨Subgroup.isClosed_of_isOpen _ st, st⟩ (one_mem _)
  let N : Subgroup E := τ.ker ⊓ U.toSubgroup
  have : CompactSpace N := isCompact_iff_compactSpace.1 ((isClosed_singleton.preimage cτ).inter U.isClosed).isCompact
  have tr : ∀ n : N, Tr p O.toSubgroup (σ (ε n)) := fun n y => ⟨⟨_, hU n.2.2 _ y.2⟩, rfl, fun l => by
    obtain ⟨m, m0, -, o⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (fi O').1 y.1
    have := hτ _ n.2.1 _ ((toAdd_hom_condition l).comp (Subgroup.inclusion le) (continuous_inclusion le)) ⟨_, o⟩
    replace : (l (⟨_, hU n.2.2 _ y.2⟩ ^ m)).toAdd = (l (y ^ m)).toAdd := Eq.trans (congrArg (fun z => (l z).toAdd) (Subtype.ext ((hg ⟨n.1, trivial⟩ ⟨_, o⟩).trans (map_pow _ _ _)).symm)) this
    rw [map_pow l, map_pow l, toAdd_pow, toAdd_pow] at this
    exact toAdd.injective (nsmul_right_injective m0.ne' this)⟩
  filter_upwards [finiteIndexStabilizer_mem_nhds_one σ O.toSubgroup c O.isOpen O.isClosed.isCompact, finiteIndexStabilizer_mem_nhds_one σ' O.toSubgroup c' O.isOpen O.isClosed.isCompact,
    h1_sq fe (e := (1 : A)) (fun a y => σ a⁻¹ (σ' a y)) (c.comp (continuous_fst.inv.prodMk c')) (by simp)] with a a1 a2 a3 l y
  let μ : N →* A := (MulAut.conj a).toMonoidHom.comp (ε.comp N.subtype)
  have cμ : Continuous μ := (continuous_const.mul (cε.comp continuous_subtype_val)).mul continuous_const
  obtain ⟨m, m0, H⟩ := sm p P r x Y.odd fe N (σ.comp μ) (σ'.comp μ) O (c.comp (cμ.prodMap continuous_id)) (c'.comp (cμ.prodMap continuous_id))
    (fun n => ⟨h1_tr σ (c.comp (Continuous.prodMk_right a)) a1 (tr n), h1_tr σ' (c'.comp (Continuous.prodMk_right a)) a2 (e _ n.1.1.2 ▸ tr n)⟩)
    (containsCharacterBall_of_comp (.refl _) continuous_id continuous_id (fun ψ o => by exact (cμ.tendsto' 1 1 μ.map_one).eventually o) bl)
  have c1 : ∀ b, Continuous (κ b) := fun b => ck.comp (Continuous.prodMk_right b)
  have c2 : Continuous (κ a⁻¹ * κ' a : MulAut Y.Q) := (c1 _).comp (ck'.comp (Continuous.prodMk_right a))
  have := l0 p Y E (κ.comp ε) U.toOpenSubgroup _ (τ.comp U.toSubgroup.subtype) N ⟨κ a⁻¹ * κ' a, c2, c2.continuous_symm_of_equiv_compact_to_t2 (f := (κ a⁻¹ * κ' a : MulAut Y.Q).toEquiv)⟩ m
    (ck.comp (cε.prodMap continuous_id)) (by
      rintro _ ⟨q, rfl⟩
      obtain ⟨d, o⟩ := inn ⟨q, rfl⟩
      exact ⟨⟨d, fun l _ y => by rw [o, MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩, o⟩) (fun d l => d.2 l.toMonoidHom l.continuous)
    (by unfold ActsIrreduciblyOnLayer at ir ⊢; rwa [eT]) (by unfold DetectsOrderPTranslations CommutatorTracesDetectTranslation at nt ⊢; rwa [eT]) (cτ.comp continuous_subtype_val) inferInstance (fun u o => ⟨o, u.2⟩) m0
    (fun l => sq.forall.2 fun y => by
      have := a3 _ ((toAdd_hom_condition l).comp q cq) y
      rwa [← k, ← k'] at this) (fun n o ψ cψ f b y v => by
      obtain ⟨u, i, rfl⟩ : n ∈ (PowerCommutatorSubgroup m Set.univ).map N.subtype := by
        rw [PowerCommutatorSubgroup, Subgroup.map_commutator, MonoidHom.map_closure]
        have : (· ^ m) '' (N : Set E) ⊆ N.subtype '' ((· ^ m) '' Set.univ) := by
          rintro _ ⟨d, j, rfl⟩
          exact ⟨_, ⟨⟨d, j⟩, trivial, rfl⟩, rfl⟩
        exact Subgroup.commutator_mono (Subgroup.closure_mono this) (Subgroup.closure_mono this) o
      obtain ⟨w, j, rfl⟩ : y ∈ (commutator P).map ((κ' a⁻¹).toMonoidHom.comp q) := by
        rwa [map_commutator_eq, MonoidHom.range_eq_top.2 ((κ' a⁻¹).surjective.comp sq)]
      have := H u i _ (cψ.comp ((c1 a⁻¹).comp cq)) _ (cocycle_comp_monoidHom_mem ((κ a⁻¹).toMonoidHom.comp q) ((c1 _).comp cq) (ψ' := ψ.comp ((κ a⁻¹).toMonoidHom.comp q)) (fun _ => rfl) b) w j
      change f (κ a⁻¹ (q (σ (a * ε u * a⁻¹) w))) = f (κ a⁻¹ (q (σ' (a * ε u * a⁻¹) w))) at this
      change f (κ a⁻¹ (κ' a (κ (ε u) (κ' a⁻¹ (q w))))) = f (κ (ε u) (κ a⁻¹ (κ' a (κ' a⁻¹ (q w)))))
      have ek : κ' (ε u) = κ (ε u) := MulEquiv.ext (sq.forall.2 fun z => by rw [k, k', e (ε u) u.1.1.2])
      rw [← k, ← k'] at this
      simpa [ek] using this.symm) (l.comp ⟨(κ a).toMonoidHom, c1 a⟩) y
  refine this.symm.trans (congrArg l ?_)
  change κ a (κ a⁻¹ (κ' a y)) = _
  simp
end ProPGrothendieck.CurveTowers.A
