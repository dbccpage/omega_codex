import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
noncomputable section
open scoped Classical
open Function Filter Topology
namespace ArtinAllFields.Bd.Loc
open Ch ArtinAllFields.Cx Lc
open Kron (IsTest IsDist)
variable {R X Y Q W : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q] [AddCommGroup W] [Module R W]

variable (R X) in
def SchwartzSubmodule : Submodule R (X → R) := ⟨⟨⟨{f | IsSch .univ f}, IsSch.add⟩, .zero⟩, fun r _ h => IsSch.const_smul h r⟩

variable (R) in
def ind (U : Set X) (x : X) : R := if x ∈ U then 1 else 0

theorem ind_mem [T2Space X] {U : Set X} (t : IsTest .univ U) : ind R U ∈ SchwartzSubmodule R X := IsSch.ite t 1

theorem schwartz_le_of_ind_mem {N : Submodule R (X → R)} (h : ∀ U, IsTest .univ U → ind R U ∈ N) : SchwartzSubmodule R X ≤ N := fun f m =>
  IsSch.induction m (P := (· ∈ N)) N.zero_mem (fun _ _ => N.add_mem) fun U x t => by
    convert N.smul_mem (f x) (h U t) using 1
    ext; simp [ind]

theorem test_image {e : X → Y} (h : IsHomeomorph e) {U} (t : IsTest .univ U) : IsTest .univ (e '' U) :=
  ⟨t.compact.image h.continuous, h.isOpenMap _ t.isOpen, Set.subset_univ _⟩

theorem test_pre {e : X → Y} (h : IsClosedEmbedding e) {U} (t : IsTest .univ U) : IsTest .univ (e ⁻¹' U) :=
  ⟨h.isCompact_preimage t.compact, t.isOpen.preimage h.continuous, Set.subset_univ _⟩

theorem isSchwartz_curry_of_t2 [T2Space Y] {f : Y × Q → W} (h : IsSch .univ f) : IsSch .univ fun y q => f (y, q) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .intro (h.compact.image continuous_fst) fun y hy =>
    funext fun q => image_eq_zero_of_notMem_tsupport (f := f) fun m => hy ⟨_, m, rfl⟩, Set.subset_univ _⟩
  have := (h.compact.image continuous_snd).eventually_forall_of_forall_eventually (x₀ := y) (P := fun y' q => f (y', q) = f (y, q)) fun q _ =>
    ((h.smooth.eventually_eq (y, q)).and ((h.smooth.comp_continuous (f := fun z : Y × Q => (y, z.2)) (by fun_prop)).eventually_eq (y, q))).mono
      fun z e => e.1.trans e.2.symm
  refine this.mono fun y' e => funext fun q => ?_
  by_cases m : q ∈ Prod.snd '' tsupport f
  · exact e q m
  · have z (y) : f (y, q) = 0 := image_eq_zero_of_notMem_tsupport fun k => m ⟨_, k, rfl⟩
    simp only [z]

theorem isSchwartz_slice_of_t2 [T2Space Q] {f : Y × Q → W} (h : IsSch .univ f) (y : Y) : IsSch .univ fun q => f (y, q) :=
  ⟨h.smooth.comp_continuous (.prodMk_right y), .intro (h.compact.image continuous_snd) fun _ hq =>
    image_eq_zero_of_notMem_tsupport (f := f) fun m => hq ⟨_, m, rfl⟩, Set.subset_univ _⟩

theorem test_slice [T2Space Y] [T2Space Q] {U : Set (Y × Q)} (t : IsTest .univ U) (y : Y) : IsTest .univ {q | (y, q) ∈ U} := by
  simpa [Set.preimage] using (isSchwartz_slice_of_t2 (IsSch.ite t (1 : ℤ)) y).fibre one_ne_zero

theorem tests_schwartzSubmodule [T2Space Y] [T2Space Q] : schwartzTensor Q (SchwartzSubmodule R Y) = SchwartzSubmodule R (Y × Q) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun f (h : IsSch _ f) => ?_
  · rintro _ ⟨f, h : IsSch _ f, U, t, rfl⟩
    refine ⟨?_, .intro (h.compact.prod t.compact) fun z m => ite_eq_right_iff.2 fun u => image_eq_zero_of_notMem_tsupport fun k => m ⟨k, u⟩,
      Set.subset_univ _⟩
    convert (h.smooth.comp_continuous continuous_fst).mul ((IsSch.ite t (1 : R)).smooth.comp_continuous continuous_snd) using 1
    ext; simp
  · have := h.precomp (Homeomorph.prodComm Q Y).isClosedEmbedding
    exact mem_schwartzTensor.2 ⟨isSchwartz_curry_of_t2 this, isSchwartz_slice_of_t2 this⟩

theorem isSchwartz_fibreIntegral [T2Space Y] [T2Space Q] {μ : Y → Set Q → R} (z : ∀ y, μ y ∅ = 0) (sm : ∀ U, IsTest .univ U → IsLocallyConstant (μ · U))
    {f : Y × Q → W} (h : IsSch .univ f) : IsSch .univ fun y => integ (μ y) fun q => f (y, q) := by
  refine (isSchwartz_curry_of_t2 h).of_le ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_) fun y e => (congrArg _ e).trans (integ_zero (z y))
  have s := isSchwartz_slice_of_t2 h y
  filter_upwards [(isSchwartz_curry_of_t2 h).smooth.eventually_eq y, s.finite.eventually_all.2 fun w _ =>
    eventually_imp_distrib_left.2 fun n : w ≠ 0 => (sm _ (s.fibre n)).eventually_eq y] with y' a b
  rw [a, s.integ_eq (z _), s.integ_eq (z _)]
  refine Finset.sum_congr rfl fun w m => ?_
  by_cases n : w = 0
  · simp [n]
  · rw [b w (s.finite.mem_toFinset.1 m) n]

theorem isSchwartz_measure_fibre [T2Space Y] [T2Space Q] {μ : Y → Set Q → R} (z : ∀ y, μ y ∅ = 0) (sm : ∀ U, IsTest .univ U → IsLocallyConstant (μ · U))
    {U : Set (Y × Q)} (t : IsTest .univ U) : IsSch .univ fun y => μ y {q | (y, q) ∈ U} := by
  convert isSchwartz_fibreIntegral z sm (IsSch.ite t (1 : R)) using 2 with y
  exact ((integ_ite (z y) {q | (y, q) ∈ U} (1 : R)).trans (mul_one _)).symm

omit [TopologicalSpace Y] in
theorem integ_move {e : X → Y} (he : Surjective e) {μ : Set X → R} {μ' : Set Y → R} (d : IsDist .univ fun U => μ' (e '' U)) (a : R)
    (hμ : ∀ U, IsTest .univ U → a * μ' (e '' U) = μ U) {f : X → W} {f' : Y → W} (h : IsSch .univ f) (hf : ∀ x, f' (e x) = a • f x) :
    integ μ' f' = integ μ f := by
  rw [← integ_image he]
  simp only [hf]
  rw [integ_smul d h, ← integ_mul_left d.empty h]
  exact integ_congr h fun U t _ => hμ U t

theorem dist_image {e : X → Y} (h : IsHomeomorph e) {μ : Set Y → R} (d : IsDist .univ μ) : IsDist .univ fun U => μ (e '' U) :=
  d.image (h.homeomorph e) (Set.mapsTo_univ _ _)

theorem integ_eq_on {μ : Set X → R} (d : IsDist .univ μ) {Z : Set X} (z : ∀ U, IsTest .univ U → Disjoint U Z → μ U = 0) {f f' : X → W}
    (h : IsSch .univ f) (h' : IsSch .univ f') (e : ∀ x ∈ Z, f x = f' x) : integ μ f = integ μ f' := by
  rw [← sub_eq_zero, ← integ_sub d h h']
  exact integ_eq_zero (h.minus h') fun U t le => z U t (Set.disjoint_left.2 fun x m k => le m (sub_eq_zero.2 (e x k)))

theorem exists_test_pre [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] {ι : Y → X} (h : IsInducing ι) {U} (t : IsTest .univ U) :
    ∃ V, IsTest .univ V ∧ ι ⁻¹' V = U := by
  obtain ⟨O, o, rfl⟩ := h.isOpen_iff.1 t.isOpen
  choose V hV m using fun y : ι ⁻¹' O => Kron.exists_test (o.mem_nhds y.2)
  obtain ⟨s, le⟩ := t.compact.elim_finite_subcover (fun y => ι ⁻¹' V y) (fun y => (hV y).isOpen.preimage h.continuous)
    fun y k => Set.mem_iUnion.2 ⟨_, m ⟨y, k⟩⟩
  have := IsTest.biUnion (s := s) fun y _ => hV y
  exact ⟨_, this.univ, (Set.preimage_mono this.sub).antisymm (by rwa [Set.preimage_iUnion₂])⟩

theorem projective_of_local {P : Type} [AddCommGroup P] [Module R P] [Module.Projective R P] (π : P →ₗ[R] W) (x : ℕ → W)
    (gen : Submodule.span R (Set.range x) = ⊤) (loc : ∀ w, ∃ L : W →ₗ[R] P, π (L w) = w) : Module.Projective R W := by
  choose L hL using loc
  obtain ⟨S, hS⟩ : ∃ S : ℕ → W →ₗ[R] P, ∀ n w, S (n + 1) w = S n w + L (x n - π (S n (x n))) (w - π (S n w)) :=
    ⟨Nat.rec 0 fun n S => S + L (x n - π (S (x n))) ∘ₗ (.id - π ∘ₗ S), fun _ _ => rfl⟩
  have lim (w) : ∃ y, π y = w ∧ ∀ᶠ n in atTop, S n w = y := by
    have m : w ∈ Submodule.span R (Set.range x) := gen ▸ trivial
    induction m using Submodule.span_induction with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨y, rfl, a⟩ := a
      obtain ⟨z, rfl, b⟩ := b
      exact ⟨y + z, map_add .., by filter_upwards [a, b]; simp +contextual⟩
    | smul r _ _ a =>
      obtain ⟨y, rfl, a⟩ := a
      exact ⟨r • y, map_smul .., by filter_upwards [a]; simp +contextual⟩
    | mem _ m =>
      obtain ⟨n, rfl⟩ := m
      have e : π (S (n + 1) (x n)) = x n := by rw [hS, map_add, hL, add_sub_cancel]
      exact ⟨_, e, eventually_atTop.2 ⟨n + 1, Nat.le_induction rfl fun k _ ih => by rw [hS k, ih, e]; simp⟩⟩
  choose s e ev using lim
  refine .of_split ⟨⟨s, fun a b => ?_⟩, fun r a => ?_⟩ π (LinearMap.ext e)
  · obtain ⟨n, h, k, l⟩ := ((ev a).and ((ev b).and (ev (a + b)))).exists
    simp [← h, ← k, ← l]
  · obtain ⟨n, h, k⟩ := ((ev a).and (ev (r • a))).exists
    simp [← h, ← k]

theorem countable_test [SecondCountableTopology X] : {U : Set X | IsTest .univ U}.Countable := by
  obtain ⟨B, c, -, b⟩ := TopologicalSpace.exists_countable_basis X
  have := c.to_subtype
  exact (Set.countable_range _).mono fun U (t : IsTest _ U) =>
    (eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open B b U t.compact t.isOpen).imp fun _ => Eq.symm

theorem projective_schwartz_quotient_vanish [T2Space X] [SecondCountableTopology X] (Z : Set X) :
    Module.Projective R (SchwartzSubmodule R X ⧸ (vanish R R Z).comap (SchwartzSubmodule R X).subtype) := by
  set N := (vanish R R Z).comap (SchwartzSubmodule R X).subtype
  have := (countable_test (X := X)).to_subtype
  let u (U : {U : Set X | IsTest .univ U}) : SchwartzSubmodule R X := ⟨_, ind_mem U.2⟩
  obtain ⟨x, hx⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun U => N.mkQ (u U))
  refine projective_of_local (N.mkQ ∘ₗ Finsupp.linearCombination R u) x (Submodule.eq_top_iff'.2 (N.mkQ_surjective.forall.2 fun f => ?_))
    (N.mkQ_surjective.forall.2 fun f => ?_)
  · obtain ⟨f', m, e⟩ := schwartz_le_of_ind_mem (N := ((Submodule.span R (Set.range x)).comap N.mkQ).map (SchwartzSubmodule R X).subtype)
      (fun U t => ⟨u ⟨U, t⟩, Submodule.subset_span (hx ⟨_, rfl⟩), rfl⟩) f.2
    exact Subtype.ext e ▸ m
  · have h : IsSch _ f.1 := f.2
    let I := {r | r ≠ 0 ∧ ∃ z ∈ Z, f.1 z = r}
    have : Fintype I := (h.finite.subset fun r (m : r ∈ I) => m.2.imp fun _ => And.right).fintype
    choose z m e using fun r : I => r.2.2
    let L : SchwartzSubmodule R X →ₗ[R] {U : Set X | IsTest .univ U} →₀ R :=
      ∑ r : I, Finsupp.lsingle ⟨_, h.fibre r.2.1⟩ ∘ₗ LinearMap.proj (z r) ∘ₗ (SchwartzSubmodule R X).subtype
    refine ⟨N.liftQ L fun g (k : ∀ z ∈ Z, g.1 z = 0) => by simp [L, k _ (m _)], (Submodule.Quotient.eq N).2 fun y hy => sub_eq_zero.2 ?_⟩
    show (Finsupp.linearCombination R u (L f)).1 y = f.1 y
    suffices ∑ r : I, (if f.1 y = r.1 then r.1 else 0) = f.1 y by simpa [L, e, u, ind]
    by_cases n : f.1 y = 0
    · rw [n]; exact Finset.sum_eq_zero fun r _ => if_neg r.2.1.symm
    · rw [Fintype.sum_eq_single (⟨_, n, y, hy, rfl⟩ : I) fun r ne => if_neg fun e => ne (Subtype.ext e.symm), if_pos rfl]

end ArtinAllFields.Bd.Loc
