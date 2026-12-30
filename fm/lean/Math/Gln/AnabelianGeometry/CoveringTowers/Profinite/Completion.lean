import Gln.AnabelianGeometry.CoveringTowers.Profinite.Derived
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Power

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

theorem map_surfaceRelator {g : ℕ} {Γ Γ' F : Type*} [Group Γ] [Group Γ'] [FunLike F Γ Γ']
    [MonoidHomClass F Γ Γ'] (f : F) (x : Fin g ⊕ Fin g → Γ) :
    f (surfaceRelator x) = surfaceRelator fun i => f (x i) := by
  simp [surfaceRelator, map_list_prod, Function.comp_def]

theorem surfaceRelator_eq_one {g : ℕ} {A : Type*} [CommGroup A] (x : Fin g ⊕ Fin g → A) :
    surfaceRelator x = 1 := by
  simp [surfaceRelator]

theorem continuous_surfaceRelator {g : ℕ} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] : Continuous (surfaceRelator (g := g) (Γ := Γ)) := by
  unfold surfaceRelator
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod _ fun _ _ => by fun_prop

variable (p : ℕ) {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H] [IsProP p H] {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]

namespace proPCompletion

variable (Γ : Type) [Group Γ]

def of : Γ →* proPCompletion p Γ :=
  (toProductOfQuotients p Γ).codRestrict (toProductOfQuotients p Γ).range.topologicalClosure
    fun x => Subgroup.le_topologicalClosure _ ⟨x, rfl⟩

theorem denseRange_of : DenseRange (of p Γ) :=
  Topology.IsInducing.subtypeVal.dense_iff.2 fun x =>
    closure_mono (Set.range_comp Subtype.val (of p Γ)).le x.2

instance instIsProPCarrierToTopTotallyDisconnectedSpaceToProfinite : IsProP p (proPCompletion p Γ) := by
  refine ⟨fun x => tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun N => ?_)⟩
  obtain ⟨m, hm⟩ := N.2
  refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn => ?_
  exact orderOf_dvd_iff_pow_eq_one.1 <| (orderOf_dvd_natCard (G := Γ ⧸ N.1.toSubgroup) (x.1 N)).trans
    (hm.dvd.trans (pow_dvd_pow p hn))

variable {Γ}

theorem topologicallyGenerates {ι : Type*} {x : ι → Γ} (hx : Subgroup.closure (Set.range x) = ⊤) :
    TopologicallyGenerates (Set.range fun i => of p Γ (x i)) := by
  rw [TopologicallyGenerates, Set.range_comp' (of p Γ) x, ← MonoidHom.map_closure, hx,
    ← MonoidHom.range_eq_map]
  exact denseRange_of p Γ

variable [Fact p.Prime]

theorem exists_lift (f : Γ →* H) : ∃ F : proPCompletion p Γ →ₜ* H, ∀ x, F (of p Γ x) = f x := by
  let D := ((of p Γ).prod f).range.topologicalClosure
  have : CompactSpace D := Profinite.compactSpace_of_isClosed isClosed_closure
  let s (x : Γ) : D := ⟨(of p Γ x, f x), subset_closure ⟨x, rfl⟩⟩
  let π := (ContinuousMonoidHom.fst _ H).comp (Profinite.subtypeMap D)
  have hπ : Function.Surjective π := fun y =>
    (denseRange_of p Γ).induction_on y (isCompact_range π.continuous).isClosed fun x => ⟨s x, rfl⟩
  refine ⟨Profinite.descend π hπ ((ContinuousMonoidHom.snd _ H).comp (Profinite.subtypeMap D))
    fun z hz => Profinite.eq_one_of_forall_mem fun N => ?_, fun x => Profinite.descend_apply π _ _ _ (s x)⟩
  obtain ⟨n, hn⟩ := IsProP.exists_index_eq p (U := N.toSubgroup) N.isOpen
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Fact.out).1 <|
    ((N.toSubgroup.index_comap f).dvd.trans (Subgroup.relIndex_dvd_index_of_normal _ _)).trans hn.dvd
  have : (N.toSubgroup.comap f).FiniteIndex := ⟨hm ▸ NeZero.ne _⟩
  let K : PowerIndexSubgroup p Γ := ⟨.ofSubgroup (N.toSubgroup.comap f), m, hm⟩
  have hK : Continuous fun y : proPCompletion p Γ => y.1 K :=
    (continuous_apply K).comp continuous_subtype_val
  refine closure_minimal (t := {z : proPCompletion p Γ × H | z.1.1 K = 1 → z.2 ∈ N}) ?_
    (isClosed_imp ((hK.comp continuous_fst).isOpen_preimage {1} trivial)
      (N.isClosed.preimage continuous_snd)) z.2 (congrArg (fun y : proPCompletion p Γ => y.1 K) hz)
  rintro _ ⟨x, rfl⟩
  exact (QuotientGroup.eq_one_iff (N := N.toSubgroup.comap f) x).1

def lift (f : Γ →* H) : proPCompletion p Γ →ₜ* H := (exists_lift p f).choose

@[simp]
theorem lift_of (f : Γ →* H) (x : Γ) : lift p f (of p Γ x) = f x := (exists_lift p f).choose_spec x

end proPCompletion

namespace Profinite

variable {p} [Fact p.Prime] {ι : Type*} [Finite ι] [DecidableEq ι] {x : ι → H}
  (φ : H →ₜ* Multiplicative (ι → ℤ_[p]))

omit [IsTopologicalGroup H] [TotallyDisconnectedSpace H] [IsProP p H] in
theorem surjective_of_apply_eq_single (hφ : ∀ i, φ (x i) = .ofAdd (Pi.single i 1)) :
    Function.Surjective φ :=
  (topologicallyGenerates_single p ι).surjective φ (Set.range_subset_iff.2 fun i => ⟨x i, hφ i⟩)

theorem ker_eq_derived_of_apply_eq_single (hx : TopologicallyGenerates (Set.range x))
    (hφ : ∀ i, φ (x i) = .ofAdd (Pi.single i 1)) : φ.toMonoidHom.ker = derived ⊤ 1 := by
  refine le_antisymm (fun y hy => ?_) (derived_one_le_ker φ ⊤)
  have := Fintype.ofFinite ι
  have := totallyDisconnectedSpace_quotient (commutator H).topologicalClosure isClosed_closure
  let π : H →ₜ* TopologicalAbelianization H := quotientMap _
  have h : π = (padicCombination p (π ∘ x)).comp φ := hx.hom_ext (by simp [hφ])
  exact (QuotientGroup.eq_one_iff y).1 <| (DFunLike.congr_fun h y).trans <|
    (congrArg (padicCombination p (π ∘ x)) hy).trans (map_one _)

end Profinite

def FreeProP (ι : Type) : ProfiniteGrp.{0} := proPCompletion p (FreeGroup ι)

namespace FreeProP

variable {ι : Type}

def gen (i : ι) : FreeProP p ι := proPCompletion.of p _ (FreeGroup.of i)

instance instIsProPCarrierToTopTotallyDisconnectedSpaceToProfinite : IsProP p (FreeProP p ι) := inferInstanceAs (IsProP p (proPCompletion p _))

variable (ι) in
theorem topologicallyGenerates : TopologicallyGenerates (Set.range (gen p (ι := ι))) :=
  proPCompletion.topologicallyGenerates p (FreeGroup.closure_range_of ι)

instance instIsTopologicallyFGCarrierToTopTotallyDisconnectedSpaceToProfiniteOfFinite [Finite ι] : IsTopologicallyFG (FreeProP p ι) :=
  ⟨_, Set.finite_range _, topologicallyGenerates p ι⟩

variable {p} in
theorem hom_ext {f f' : FreeProP p ι →ₜ* M} (h : ∀ i, f (gen p i) = f' (gen p i)) : f = f' :=
  (topologicallyGenerates p ι).hom_ext (Set.forall_mem_range.2 h)

variable [Fact p.Prime]

def lift (x : ι → H) : FreeProP p ι →ₜ* H := proPCompletion.lift p (FreeGroup.lift x)

@[simp]
theorem lift_gen (x : ι → H) (i : ι) : lift p x (gen p i) = x i :=
  (proPCompletion.lift_of p _ _).trans FreeGroup.lift_apply_of

theorem lift_surjective {x : ι → H} (hx : TopologicallyGenerates (Set.range x)) :
    Function.Surjective (lift p x) :=
  hx.surjective _ (Set.range_subset_iff.2 fun i => ⟨_, lift_gen p x i⟩)

variable (ι) [DecidableEq ι]

def abelianize : FreeProP p ι →ₜ* Multiplicative (ι → ℤ_[p]) :=
  lift p fun i => .ofAdd (Pi.single i 1)

@[simp]
theorem abelianize_gen (i : ι) : abelianize p ι (gen p i) = .ofAdd (Pi.single i 1) := lift_gen p _ i

theorem abelianize_surjective [Finite ι] : Function.Surjective (abelianize p ι) :=
  Profinite.surjective_of_apply_eq_single _ (abelianize_gen p ι)

theorem ker_abelianize [Finite ι] : (abelianize p ι).toMonoidHom.ker = derived ⊤ 1 :=
  Profinite.ker_eq_derived_of_apply_eq_single _ (topologicallyGenerates p ι) (abelianize_gen p ι)

end FreeProP

namespace SurfaceGroup

variable (g : ℕ)

def gen (i : Fin g ⊕ Fin g) : SurfaceGroup p g := proPCompletion.of p _ (PresentedGroup.of i)

instance instIsProPCarrierToTopTotallyDisconnectedSpaceToProfinite : IsProP p (SurfaceGroup p g) := inferInstanceAs (IsProP p (proPCompletion p _))

theorem topologicallyGenerates : TopologicallyGenerates (Set.range (gen p g)) :=
  proPCompletion.topologicallyGenerates p (PresentedGroup.closure_range_of _)

instance instIsTopologicallyFGCarrierToTopTotallyDisconnectedSpaceToProfinite : IsTopologicallyFG (SurfaceGroup p g) := ⟨_, Set.finite_range _, topologicallyGenerates p g⟩

@[simp]
theorem surfaceRelator_gen : surfaceRelator (gen p g) = 1 :=
  (map_surfaceRelator ((proPCompletion.of p _).comp (PresentedGroup.mk _)) FreeGroup.of).symm.trans <|
    (congrArg (proPCompletion.of p _) (PresentedGroup.one_of_mem (Set.mem_singleton _))).trans (map_one _)

variable {g}

variable {p} in
theorem hom_ext {f f' : SurfaceGroup p g →ₜ* M} (h : ∀ i, f (gen p g i) = f' (gen p g i)) : f = f' :=
  (topologicallyGenerates p g).hom_ext (Set.forall_mem_range.2 h)

variable [Fact p.Prime]

def lift (x : Fin g ⊕ Fin g → H) (h : surfaceRelator x = 1) : SurfaceGroup p g →ₜ* H :=
  proPCompletion.lift p <| PresentedGroup.toGroup (f := x) <| by simpa [map_surfaceRelator] using h

@[simp]
theorem lift_gen (x : Fin g ⊕ Fin g → H) (h : surfaceRelator x = 1) (i : Fin g ⊕ Fin g) :
    lift p x h (gen p g i) = x i :=
  (proPCompletion.lift_of p _ _).trans (PresentedGroup.toGroup.of _)

theorem lift_surjective {x : Fin g ⊕ Fin g → H} (h : surfaceRelator x = 1)
    (hx : TopologicallyGenerates (Set.range x)) : Function.Surjective (lift p x h) :=
  hx.surjective _ (Set.range_subset_iff.2 fun i => ⟨_, lift_gen p x h i⟩)

variable (g)

def presentation : FreeProP p (Fin g ⊕ Fin g) →ₜ* SurfaceGroup p g := FreeProP.lift p (gen p g)

@[simp]
theorem presentation_gen (i : Fin g ⊕ Fin g) : presentation p g (FreeProP.gen p i) = gen p g i :=
  FreeProP.lift_gen p _ i

theorem presentation_surjective : Function.Surjective (presentation p g) :=
  FreeProP.lift_surjective p (topologicallyGenerates p g)

theorem ker_presentation : (presentation p g).toMonoidHom.ker =
    (Subgroup.normalClosure {surfaceRelator (g := g) (FreeProP.gen p)}).topologicalClosure := by
  refine le_antisymm (fun y hy => ?_) (Subgroup.topologicalClosure_minimal _
    (Subgroup.normalClosure_le_normal (by simp [map_surfaceRelator])) (Profinite.isClosed_ker _))
  set R := (Subgroup.normalClosure {surfaceRelator (g := g) (FreeProP.gen p)}).topologicalClosure
  have : R.Normal := Subgroup.is_normal_topologicalClosure _
  have := Profinite.totallyDisconnectedSpace_quotient R isClosed_closure
  let f := lift p _ <| (map_surfaceRelator (Profinite.quotientMap R) (FreeProP.gen p)).symm.trans <|
    (QuotientGroup.eq_one_iff _).2 (subset_closure (Subgroup.subset_normalClosure rfl))
  have h : Profinite.quotientMap R = f.comp (presentation p g) := FreeProP.hom_ext (by simp [f])
  exact (QuotientGroup.eq_one_iff y).1 <| (DFunLike.congr_fun h y).trans <|
    (congrArg f hy).trans (map_one _)

def abelianize : SurfaceGroup p g →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]) :=
  lift p (fun i => .ofAdd (Pi.single i 1)) (surfaceRelator_eq_one _)

@[simp]
theorem abelianize_gen (i : Fin g ⊕ Fin g) : abelianize p g (gen p g i) = .ofAdd (Pi.single i 1) :=
  lift_gen p _ _ i

theorem abelianize_surjective : Function.Surjective (abelianize p g) :=
  Profinite.surjective_of_apply_eq_single _ (abelianize_gen p g)

theorem ker_abelianize : (abelianize p g).toMonoidHom.ker = derived ⊤ 1 :=
  Profinite.ker_eq_derived_of_apply_eq_single _ (topologicallyGenerates p g) (abelianize_gen p g)

end SurfaceGroup

end MainClauses.AnabelianReciprocity.Tower
