import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteGeneration.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.ContractingConjugates
noncomputable section
open scoped Classical Pointwise
open Filter Function
namespace ArtinAllFields.EF.Sh.HomologyFiniteGeneration
open ArtinAllFields.Ch ArtinAllFields.Ch.PD
open _root_.ArtinAllFields.Cx Lc BorelIwasawa Topology CategoryTheory
variable {p N : ℕ} [Fact p.Prime] {K R M : Type} [Field K] [NumberField K] [CommRing R] [IsNoetherianRing R] (X : Side p K)

theorem finite_homology [AddCommGroup M] [Module R M] [DifferentialGrading M] (h : IsDifferentialGraded R M) (i : ℤ)
    (few : ∃ L : Submodule R M, L.FG ∧ ∀ z ∈ DifferentialGrading.X (-i), d z = 0 → ∃ y, z - d y ∈ L) : Module.Finite R (h.cx.homology i) := by
  obtain ⟨L, fg, k⟩ := few
  let C := h.cx.sc' (i - 1) i (i + 1)
  let ι : LinearMap.ker C.g.hom →ₗ[R] M := h.val i ∘ₗ Submodule.subtype _
  have f : ((L.map (h.part (-i))).comap ι).FG :=
    Submodule.fg_of_fg_map_injective ι (h.val_injective.comp Subtype.val_injective) ((fg.map _).of_le (Submodule.map_comap_le ..))
  suffices e : Module.Finite R (_ ⧸ LinearMap.range C.moduleCatToCycles) from
    e.equiv (h.cx.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp) ≪≫ C.moduleCatHomologyIso).symm.toLinearEquiv
  refine ⟨(f.map (Submodule.mkQ _)).of_le ?_⟩
  rintro ⟨z⟩ -
  obtain ⟨y, m⟩ := k (ι z) (h.val_mem _) ((h.val_d rfl _).symm.trans (congrArg (h.val _) z.2))
  let y' : h.cx.X (i - 1) := ⟨_, h.part_mem _ y⟩
  refine ⟨z - C.moduleCatToCycles y', ⟨_, m, ?_⟩, (Submodule.Quotient.eq _).2 (by rw [sub_sub_cancel_left]; exact neg_mem ⟨y', rfl⟩)⟩
  rw [map_sub, map_sub]
  exact congrArg₂ _ (h.part_self (h.val_mem _)) (((h.val_d (by omega) y').trans (h.d_part _ y)).trans (by congr 2; omega)).symm

theorem few_sys_coef_indSub {A} (hA : A = ∅ ∨ A = Set.univ) {S} {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) (W : Rep.{0} R J) [Module.Finite R W] (n) :
    HasFiniteHomology₂ (X.sys (coef S (cong p K N) (indSub {b : GA K N × J × R | part S b.1 = b.2.1 ∧ b.2.2 = 1} W)) A) n := by
  have oo := Tr.isOpen_off (S := S) (isLv_congruence_group (p := p) (N := N))
  obtain ⟨U, op, hU⟩ : ∃ U : Subgroup (GA K N), IsOpen (U : Set (GA K N)) ∧ ∀ {u}, u ∈ U ↔ part S u ∈ J ∧ part Sᶜ u ∈ cong p K N :=
    ⟨J.comap (part S) ⊓ Tr.off S (cong p K N), h.isOpen.inter oo, and_congr .rfl Tr.mem_off⟩
  have cpt : IsCompact (U : Set (GA K N)) := (h.compact.mul (isCompact_cong (p := p))).of_isClosed_subset (U.isClosed_of_isOpen op)
    fun u m => ⟨_, (hU.1 m).1, _, (hU.1 m).2, part_mul_compl S u⟩
  refine few_sys_of_compact_cosets X op cpt (fun f m g => coef_left m g) (fun f ⟨ty, b, sm, C, c, z⟩ => ?_) ?_ hA (fun f ⟨ty, b, _, C, c, z⟩ => ?_) n
  swap
  · have sm : ∀ᶠ x in 𝓝 1, ∀ a, (U : Set _).indicator f (x * a) = (U : Set _).indicator f a := by
      filter_upwards [sm, op.mem_nhds U.one_mem] with x e m a; simp [Set.indicator, e, U.mul_mem_cancel_left m]
    refine ⟨fun x => ⟨fun j m g => ?_, ?_, _, cpt.smul x⁻¹, fun g k => Set.indicator_of_notMem (fun m => k (part Sᶜ g⁻¹, 1, 1) (by simp [part_part]) ?_) _⟩,
      fun u m a => ?_, sm, C, c, fun a m => by simp [z a m]⟩
    · have u : part S j.1 ∈ U := by have := m.1 ▸ j.2.1.2; simpa [hU, part_part] using this
      have := (ty x).1 j m g
      simp only [Set.indicator, map_mul, ← mul_assoc, SetLike.mem_coe, U.mul_mem_cancel_right u] at this ⊢
      split_ifs; exacts [this, by simp]
    · filter_upwards [((((continuous_part S).const_mul x).mul_const x⁻¹).tendsto' 1 1 (by simp)).eventually sm] with y e g
      simpa [mul_assoc] using e (x * part S g)
    · exact ⟨_, m, by simp [eq_mul_inv_iff_mul_eq, part_mul_compl]⟩
    · simp only [Set.indicator, SetLike.mem_coe, b u m, U.mul_mem_cancel_right (show part Sᶜ u ∈ U by simp [hU, part_part, part_mem_cong _ m])]
  · refine (Submodule.fg_range (LinearMap.pi fun u : U => W.ρ (⟨_, (hU.1 u.2).1⟩ : J)⁻¹)).of_le ?_
    rintro _ ⟨f, ⟨ty, b, -⟩, rfl⟩
    refine ⟨f 1, funext fun u => ?_⟩
    have e : W.ρ ⟨_, (hU.1 u.2).1⟩ (f (part S u.1)) = f 1 := by simpa using (ty 1).1 (u.1, ⟨_, (hU.1 u.2).1⟩, 1) ⟨rfl, rfl⟩ 1
    rw [LinearMap.pi_apply, ← e, Representation.inv_self_apply]
    simpa [part_part, part_mul_compl] using (b _ (hU.1 u.2).2 (part S u.1)).symm
  have := QuotientGroup.discreteTopology oo
  choose D d e using fun x => (ty (part Sᶜ x)).2.2
  refine ⟨_, (c.image (QuotientGroup.continuous_mk (N := Tr.off S (cong p K N)))).finite_of_discrete.isCompact_biUnion fun q _ =>
    (d q.out).image ((continuous_part S).const_mul (part Sᶜ q.out)), fun a ne => ?_⟩
  obtain ⟨⟨u, hu⟩, q⟩ := QuotientGroup.mk_out_eq_mul (Tr.off S (cong p K N)) (part Sᶜ a)
  obtain ⟨j, hj, mj⟩ : ∃ j, part S j ∈ J ∧ a * j ∈ D (part Sᶜ a * u) := by
    by_contra! n
    exact ne ((b _ (Tr.mem_off.1 hu) a).symm.trans (.trans (congrArg f (by rw [Tr.eq_iff S]; simp [part_part])) (e _ a fun j m => n _ (m.1 ▸ j.2.1.2))))
  refine ⟨_, Set.mem_biUnion ⟨_, not_not.1 (mt (z a) ne), rfl⟩ ⟨a * j, q ▸ mj, rfl⟩, ?_⟩
  simpa [q, hU, part_part, mul_assoc, Tr.mem_off.1 hu] using hj

theorem finite_homology_chains_compactInduction₂ {A} (hA : A = ∅ ∨ A = Set.univ) {S} {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) (W : Rep.{0} R J) [Module.Finite R W] (i) :
    Module.Finite R (((chains X S (idRel N R S) A).obj ((compactInductionFunctor R S J).obj W)).homology i) := by
  have f := finite_homology X.valid_sys.isDifferentialGraded₂ i (few_sys_coef_indSub X hA h W _)
  have e := ((HomologicalComplex.homologyFunctor _ _ i).mapIso
    (ExactFreeChains.same_ind X (S := S) (𝔅 := {b : GA K N × J × R | part S b.1 = b.2.1 ∧ b.2.2 = 1}) (by simp [part_part]) hA W).iso).toLinearEquiv
  exact f.equiv e.symm

end ArtinAllFields.EF.Sh.HomologyFiniteGeneration
