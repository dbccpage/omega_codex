import Gln.GaussianModel.Cohomology.Classes.BaseChange.Sheaf
import Gln.GaussianModel.Cohomology.Classes.Sheaf.CohomologyInDegree
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution

noncomputable section
namespace RamanujanBound.Variety.Rep
open CategoryTheory Function GaussianCohomology TensorProduct Filter

variable {k K : Type} [Field k] [Field K] {X : Variety k} {Y : Variety K} {Λ Λ' N U : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra K Λ']
  [Ring N] [Algebra k N] [Ring U] [Algebra k U] {E F G : X.Rep Λ} {g h : X.G}

namespace Present

theorem good {M : X.Mod} (h : M.Good g) (V : Type) [AddCommGroup V] [Module k V] [Module Λ V] [IsScalarTower k Λ V] : (M.times Λ V).Good g := by
  let e := (LinearEquiv.ofBijective (M.toH.part g) (Mod.good_iff_part.1 h).1).lTensor V
  have key (x) : timesPartH Λ M V 0 g (e x) = (M.times Λ V).toH.part g (M.timesPart Λ V g x) :=
    x.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [map_add, a, b]
  have b : Bijective ((M.times Λ V).toH.part g) := (Bijective.of_comp_iff _ (M.timesPart Λ V g).bijective).1 <| by
    rw [← show timesPartH Λ M V 0 g ∘ e = (M.times Λ V).toH.part g ∘ M.timesPart Λ V g from funext key]
    exact (LinearEquiv.bijective _).comp e.bijective
  exact .of (fun m hm t => congrArg Part.val ((injective_iff_map_eq_zero _).1 b.1 ⟨m, hm⟩ (Part.ext (toH_eq_zero.2 t))))
    (fun c hc => mem_range_part.1 (b.2 ⟨c, hc⟩)) fun i => degreeCohomology_times_eq_bot Λ V (h.higher i)

theorem apply_tmul {n : ℕ} (p : X.freeOn Λ (Fin n → Λ) g ⟶ E) (a : X.A) (v : Fin n → Λ) :
    p (a ⊗ₜ v) = a • ∑ j, E.act (v j) (p ((1 : X.A) ⊗ₜ Pi.single j 1)) := by
  simp only [← p.comm, ← map_sum, ← map_smul]
  refine congrArg p.mod.hom (show a ⊗ₜ[k] v = a • ∑ j, (1 : X.A) ⊗ₜ[k] (v j • (Pi.single j 1 : Fin n → Λ)) from ?_)
  simp [← tmul_sum, ← Pi.single_smul, Finset.univ_sum_single, smul_tmul']

theorem exists_descend {m n : ℕ} (w : X.freeOn Λ (Fin m → Λ) (-h) ⟶ X.freeOn Λ (Fin n → Λ) g) :
    ∃ (T : Finset Λ) (E₁ : X.Rep (Algebra.adjoin k (T : Set Λ))), (E₁.map (Subalgebra.val _)).Like (coker w) := by
  classical
  let j (B : Subalgebra k Λ) (n) : (Fin n → B) →ₗ[k] Fin n → Λ := B.val.toLinearMap.compLeft _
  let u (B : Subalgebra k Λ) (n) := Mod.copiesMap (𝟙 X.O) (j B n)
  have c (B : Subalgebra k Λ) (n g) : IsMap B.val (X.freeOn B (Fin n → B) g) (X.freeOn Λ (Fin n → Λ) g) (Mod.twistMap (u B n) g) :=
    (IsMap.times (φ := B.val) X.O (j B n) ⟨map_add _, fun _ _ => rfl, .pi (fun _ => .self _) fun _ _ => rfl⟩).twist g
  have ev {d x} (hx : x ∈ X.O.timesDeg (Fin n → Λ) d) : ∀ᶠ T : Finset Λ in atTop, x ∈ (u (Algebra.adjoin k T) n).hom.range := by
    refine Mod.times_induction hx (fun a _ v => ?_) fun _ _ a b => (a.and b).mono fun _ h => add_mem h.1 h.2
    exact (eventually_ge_atTop (Finset.univ.image v)).mono fun T l => ⟨a ⊗ₜ fun i => ⟨v i, Algebra.subset_adjoin (l (by simp))⟩, rfl⟩
  have mem (i : Fin m) : w ((1 : X.A) ⊗ₜ Pi.single i 1) ∈ X.O.timesDeg (Fin n → Λ) (h + g) :=
    w.mod.map_mem (g := h) (Mod.tmul_mem_times (M := X.O) (X.O.mem_of_eq X.one_mem (add_neg_cancel h).symm) _)
  obtain ⟨T, hT⟩ := (eventually_all.2 fun i => ev (mem i)).exists
  refine ⟨T, ?_⟩
  generalize Algebra.adjoin k (T : Set Λ) = B at hT ⊢
  choose y hy e using fun i => Mod.exists_preimage (u B n) (mem i) (hT i)
  let w₁ := (X.freeOn B (Fin n → B) g).fromFree (g := h) (Fintype.linearCombination B fun i => ⟨y i, hy i⟩)
  have comm (z) : w (u B m z) = u B n (w₁ z) := by
    refine z.inductionOn (fun a v => (apply_tmul w a _).trans ?_) fun _ _ a b => by simp only [map_add, a, b]
    rw [show w₁ (a ⊗ₜ v) = _ from fromFree_tmul .., map_smul, Fintype.linearCombination_apply, Part.val_sum, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => e i ▸ ((c B n g).act (v i) (y i)).symm)
  refine ⟨coker w₁, IsMap.like (u := Mod.quotMap (Mod.twistMap (u B n) g) w₁.mod.hom.range w.mod.hom.range fun _ ⟨z, e⟩ => ⟨_, e ▸ comm z⟩) ?_⟩
  exact .coker w₁ (toCoker w₁) w (toCoker w) (c B m _) (c B n g) comm (fun _ => rfl) (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)

variable [X.Projective]

theorem exists_generators (hh : X.Polarises h) (hg : X.Generated h) (r : E.Regular h g) (fin : ∀ n : ℕ, Module.Finite Λ (E.Part (g + n • h))) :
    ∃ (n : ℕ) (a : X.G) (p : X.freeOn Λ (Fin n → Λ) (-a) ⟶ E) (t : ℕ), (ker p).Regular h (g + t • h) ∧
      ∀ n : ℕ, ∀ m ∈ E.deg (g + t • h + n • h), m ∈ p.hom.range := by
  obtain ⟨c, S, rfl⟩ := hg.exists_fin
  obtain ⟨n, f, s⟩ := Module.Finite.exists_fin' Λ (E.Part (g + c • S.deg))
  obtain ⟨t, ht⟩ := (hh.eventually_regular X.O 0).exists
  have le : E.spanDeg {g + c • S.deg} ≤ (E.fromFree f).hom.range := Mod.spanDeg_le.2 <| by
    rintro _ rfl m hm
    obtain ⟨v, e⟩ := s ⟨m, hm⟩
    exact ⟨(1 : X.A) ⊗ₜ v, (one_smul X.A (f v).val).trans (congrArg Part.val e)⟩
  have onto (n : ℕ) (m) (hm : m ∈ E.deg (g + (c + t) • S.deg + n • S.deg)) :=
    le (r.mem_spanDeg (n := c + t + n) (by simp) (by omega) (E.mem_of_eq hm (by module)))
  refine ⟨n, _, E.fromFree f, c + t, r.ker hh.ample (by simp; omega) (E.fromFree f).mod (fun i => ?_) fun m hm => onto 0 m (by simpa), onto⟩
  exact Mod.good_twist.2 (good (Λ := Λ) (by convert ht i using 1; module) _)

end Present

variable [X.Projective]

theorem RegularFrom.exists_presentation (r : E.RegularFrom h g) (hh : X.Polarises h) :
    ∃ (m n : ℕ) (a b : X.G) (w : X.freeOn Λ (Fin m → Λ) (-b) ⟶ X.freeOn Λ (Fin n → Λ) (-a)), (coker w).Like E := by
  obtain ⟨F, h, l, hh, hg, good, s⟩ : ∃ (F : X.Rep Λ) (h : X.G), F.Like E ∧ X.Polarises h ∧ X.Generated h ∧ F.Regular h g ∧ ∀ n : ℕ, Space Λ (F.Part (g + n • h)) :=
    let ⟨n, hg, z⟩ := (hh.ample.generated.and (eventually_ne_atTop 0)).exists
    ⟨_, _, (like_H E).symm, hh.nsmul z, hg, fun i => (r.nsmul n i).good, fun i => (r.nsmul n i).space 0⟩
  obtain ⟨n, a, p, t, reg, onto⟩ := Present.exists_generators hh hg good fun n => (s n).finite
  obtain ⟨m, b, w, t', -, onto'⟩ := Present.exists_generators hh hg reg fun i => by
    have : Module.Projective Λ (F.Part (g + t • h + i • h)) := ((s (t + i)).congr (F.partCongr (by module))).projective
    have o : Surjective (p.part (g + t • h + i • h)) := fun m => mem_range_part.2 (onto i _ m.2)
    generalize g + t • h + i • h = d at *
    have e := part_exact (u := fromKer p) (v := p) (LinearMap.exact_subtype_ker_map _) d
    obtain ⟨q, hq⟩ := (e.splitInjectiveEquiv o).symm
      (e.splitSurjectiveEquiv (part_injective Subtype.val_injective d) ⟨_, (Module.projective_lifting_property _ .id o).choose_spec⟩)
    have : Module.Finite Λ ((Fin n → Λ) ⊗[k] X.deg (d + -a)) := .equiv
      (AlgebraTensorModule.congr (.refl Λ _) (Module.finBasis k (X.deg (d + -a))).repr ≪≫ₗ finsuppScalarRight k Λ (Fin n → Λ) _).symm
    have := Module.Finite.equiv (X.O.timesPart Λ (Fin n → Λ) _ ≪≫ₗ ((X.O.times Λ _).twistPart (-a) d).symm)
    exact .of_surjective q (LinearMap.surjective_of_comp_eq_id _ _ hq)
  refine ⟨m, n, a, b, w ≫ fromKer p, .trans (like_of_ray (g := g + t • h + t' • h) (desc p fun _ ⟨z, e⟩ => e ▸ (w z).2) hh.ample fun i => ⟨?_, fun z => ?_⟩) l⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨_, x, hx, rfl⟩ z
    obtain ⟨y, e⟩ := onto' i ⟨x, congrArg Part.val z⟩ hx
    exact Part.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨y, congrArg Subtype.val e⟩)
  · obtain ⟨x, e⟩ := onto (t' + i) _ (F.mem_of_eq z.2 (by module))
    exact mem_range_part.2 ⟨Submodule.Quotient.mk x, e⟩

theorem IsSheaf.exists_descend (hh : X.Polarises h) (r : E.RegularFrom h g) :
    ∃ (T : Finset Λ) (E₁ : X.Rep (Algebra.adjoin k (T : Set Λ))), (E₁.map (Subalgebra.val _)).Like E :=
  let ⟨_, _, _, _, w, l⟩ := r.exists_presentation hh
  let ⟨T, E₁, e⟩ := Present.exists_descend w
  ⟨T, E₁, e.trans l⟩

theorem RegularFrom.like_of_conjugate (r : E.RegularFrom h g) (hh : X.Polarises h) {φ ψ : Λ →ₐ[k] N} (c : Conjugate φ ψ) :
    (E.map φ).Like (E.map ψ) := by
  obtain ⟨T, E₁, l⟩ := IsSheaf.exists_descend hh r
  obtain ⟨_, ⟨θ, rfl⟩, e⟩ := c T
  have a (φ : Λ →ₐ[k] N) := (l.map φ).symm.trans (like_map_map _ E₁ φ)
  refine (a φ).trans (((a ψ).trans ((E₁.isMap _).conj θ fun ⟨x, m⟩ => show θ * φ x = ψ x * θ from ?_).like).symm)
  induction m using Algebra.adjoin_induction with
  | mem x m => exact e x m
  | algebraMap c => simp [Algebra.commutes]
  | add _ _ _ _ a b => rw [map_add, map_add]; exact SemiconjBy.add_right a b
  | mul _ _ _ _ a b => rw [map_mul, map_mul]; exact SemiconjBy.mul_right a b

end RamanujanBound.Variety.Rep
