import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Defs
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees

namespace ArthurParameters.Tower

open RamanujanBound Variety Spectator Function Module

noncomputable section

variable {k : Type} [Field k] {q : ℕ} {𝔏 𝔏' ℜ ℜ' : (base k q).Alg}

structure Factor (𝔏 𝔏' : (base k q).Alg) where
  π : 𝔏.B →ₐ[(base k q).A] 𝔏'.B
  ι : 𝔏'.B →+ 𝔏.B
  π_ι (x) : π (ι x) = x
  mul_ι (y x) : y * ι x = ι (π y * x)
  π_mem {j x} : x ∈ 𝔏.deg j → π x ∈ 𝔏'.deg j
  ι_mem {j x} : x ∈ 𝔏'.deg j → ι x ∈ 𝔏.deg j

theorem exists_sum (𝔅 : ℕ → (base k q).Alg) : ∃ (𝔏 : (base k q).Alg) (f : (base k q).O.prod (.sum fun n => (𝔅 n).mod) ⟶ 𝔏.mod),
    Bijective f.hom ∧ ∀ n, Nonempty (Factor 𝔏 (𝔅 n)) := by
  classical
  let M := (base k q).O.prod (.sum fun n => (𝔅 n).mod)
  let S : Subalgebra (base k q).A ((base k q).A × ∀ n, (𝔅 n).B) :=
    { carrier := {x | ∀ᶠ n in Filter.cofinite, x.2 n = algebraMap _ _ x.1}
      mul_mem' a b := by rw [Set.mem_ofPred_eq] at *; exact (a.and b).mono (by simp +contextual)
      add_mem' a b := by rw [Set.mem_ofPred_eq] at *; exact (a.and b).mono (by simp +contextual)
      algebraMap_mem' _ := by simp }
  obtain ⟨f, hf⟩ : ∃ f : M →ₗ[(base k q).A] S, ∀ m, (f m).1 = (m.1, fun n => algebraMap (base k q).A _ m.1 + m.2 n) :=
    ⟨(LinearMap.prod (.fst ..) (.pi fun n => (Algebra.linearMap _ (𝔅 n).B).coprod (DirectSum.component _ _ (fun n => (𝔅 n).B) n))).codRestrict S.toSubmodule
      fun m => m.2.support.eventually_cofinite_notMem.mono fun n h => add_eq_left.2 (DFinsupp.notMem_support_iff.1 h), fun _ => rfl⟩
  have bij : Bijective f := by
    refine ⟨fun x y e => ?_, fun x => ⟨(x.1.1, .mk _ (Filter.eventually_cofinite.1 x.2).toFinset fun n => x.1.2 n - algebraMap _ _ x.1.1), Subtype.ext ?_⟩⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj ((hf x).symm.trans ((congrArg _ e).trans (hf y)))
      exact Prod.ext a (DFinsupp.ext fun n => add_left_cancel (a ▸ congrFun b n))
    refine (hf _).trans (Prod.ext rfl (funext fun n => ?_))
    dsimp only
    by_cases h : n ∈ (Filter.eventually_cofinite.1 x.2).toFinset
    · rw [DirectSum.mk_apply_of_mem h, add_sub_cancel]
    · rw [DirectSum.mk_apply_of_notMem h, add_zero]; symm; simpa using h
  let deg j : Submodule k S := (((base k q).deg j).prod (.pi .univ fun n => (𝔅 n).deg j)).comap (S.val.toLinearMap.restrictScalars k)
  have mem {j m} : f m ∈ deg j ↔ m ∈ M.deg j := by
    change (f m).1.1 ∈ _ ∧ (∀ n ∈ Set.univ, (f m).1.2 n ∈ (𝔅 n).deg j) ↔ _
    rw [hf]
    refine and_congr_right fun h => ?_
    rw [SetLike.mem_coe, Submodule.mem_iInf]
    exact forall_congr' fun n => (imp_iff_right trivial).trans (add_mem_cancel_left ((𝔅 n).algebraMap_mem h))
  let e := LinearEquiv.ofBijective f bij
  have internal : DirectSum.IsInternal deg := isInternal_of_proj (Submodule.eq_top_iff'.2 (bij.2.forall.2 (M.induction
    (fun j _ h => Submodule.mem_iSup_of_mem j (mem.2 h)) fun _ _ a b => by rw [map_add]; exact add_mem a b))) fun j =>
    ⟨f.toAddMonoidHom.comp ((M.proj j).toAddMonoidHom.comp e.symm.toAddMonoidHom), fun i => bij.2.forall.2 fun m h =>
      (congrArg f ((congrArg _ (e.symm_apply_apply m)).trans (M.proj_eq_ite (mem.1 h) j))).trans (by split_ifs; exacts [rfl, map_zero f])⟩
  refine ⟨{ B := S, deg, algebraMap_mem h := ⟨h, fun n _ => (𝔅 n).algebraMap_mem h⟩, graded := { internal.chooseDecomposition with
    one_mem := ⟨(base k q).one_mem, fun n _ => SetLike.one_mem_graded (𝔅 n).deg⟩
    mul_mem _ _ _ _ a b := ⟨(base k q).mul_mem a.1 b.1 rfl, fun n t => SetLike.mul_mem_graded (A := (𝔅 n).deg) (a.2 n t) (b.2 n t)⟩ } }, ⟨f, mem.2⟩, bij, fun n =>
    ⟨(Pi.evalAlgHom _ _ n).comp ((AlgHom.snd ..).comp S.val), .mk' (fun x => ⟨(0, Pi.single n x), (Filter.eventually_cofinite_ne n).mono (by simp +contextual)⟩)
      fun _ _ => Subtype.ext (by simp [Pi.single_add]), Pi.single_eq_same (M := fun n => (𝔅 n).B) n, fun y x => Subtype.ext (Prod.ext (mul_zero _) (Pi.single_mul_right (f := y.1.2) x).symm),
      fun h => h.2 n trivial, fun {j x} h => ⟨zero_mem _, fun m _ => ?_⟩⟩⟩
  change Pi.single (M := fun n => (𝔅 n).B) n x m ∈ _
  obtain rfl | ne := eq_or_ne m n <;> simp [*]

namespace Factor

variable (F : Factor 𝔏 𝔏') (G : Factor ℜ ℜ')

theorem ι_mul (x y) : F.ι x * F.ι y = F.ι (x * y) := by rw [F.mul_ι, F.π_ι]

theorem π_coord (i) : F.π (coord 𝔏 i) = coord 𝔏' i := F.π.commutes _

abbrev bundle (W : Bundle 𝔏') : Bundle 𝔏 := { W with
  e i := (W.e i).map F.ι
  mem i a b := F.ι_mem (W.mem i a b)
  mul i j := Matrix.ext fun a b => by simpa [Matrix.mul_apply, F.mul_ι, F.π_ι, π_coord] using congr(F.ι ($(W.mul i j) a b)) }

theorem bundle_injective : Injective F.bundle := by
  rintro ⟨⟩ ⟨⟩ e
  rw [Bundle.mk.injEq]
  obtain ⟨h, a, b, c, e⟩ := Bundle.mk.inj e
  dsimp only at h
  subst h
  exact ⟨rfl, a, b, c, heq_of_eq (funext fun i => Matrix.map_injective (LeftInverse.injective F.π_ι) (congrFun (eq_of_heq e) i))⟩

theorem cheap {c w} (h : IsBoundedBundleCombination c w) : IsBoundedBundleCombination c (w.mapDomain F.bundle) := by
  classical
  refine ⟨fun _ m => ?_, (Finsupp.sum_mapDomain_index_inj F.bundle_injective).trans_le h.cost⟩
  obtain ⟨W, m, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
  exact h.degrees W ‹_›

theorem isExt {U V W : Bundle 𝔏'} (h : U.IsExt V W) : (F.bundle U).IsExt (F.bundle V) (F.bundle W) := by
  obtain ⟨f, g, hf, hg, h⟩ := h
  refine ⟨f.map F.ι, g.map F.ι, fun _ _ => F.ι_mem (hf ..), fun _ _ => F.ι_mem (hg ..), fun M _ _ i bij => ?_⟩
  obtain ⟨N, _, _, u, inj, smul, range⟩ : ∃ (N : Type) (_ : AddCommGroup N) (_ : Module 𝔏'.B N) (u : N →+ M), Injective u ∧
      (∀ y x, u (F.π y • x) = y • u x) ∧ ∀ m, (∃ x, u x = m) ↔ F.ι 1 • m = m := by
    let N := (DistribSMul.toAddMonoidHom M (F.ι 1)).eqLocus (.id M)
    let : SMul 𝔏'.B N := ⟨fun y x => ⟨F.ι y • x.1, show F.ι 1 • F.ι y • x.1 = F.ι y • x.1 by rw [smul_smul, ι_mul, one_mul]⟩⟩
    have e y (x : N) : (F.π y • x).1 = y • x.1 := .trans (show F.ι (F.π y) • x.1 = y • F.ι 1 • x.1 by rw [smul_smul, F.mul_ι, mul_one]) (congrArg (y • ·) (x.2 : F.ι 1 • x.1 = x.1))
    exact ⟨N, _, .ofMinimalAxioms (fun y _ _ => Subtype.ext (smul_add (F.ι y) ..)) (fun y z x => Subtype.ext ((congrArg (· • x.1) (F.ι.map_add y z)).trans (add_smul ..)))
      (fun y z x => Subtype.ext ((congrArg (· • x.1) (F.ι_mul y z).symm).trans (mul_smul ..))) fun x => Subtype.ext x.2, N.subtype, Subtype.val_injective, e,
      fun m => ⟨fun ⟨x, e⟩ => e ▸ x.2, fun h => ⟨⟨m, h⟩, rfl⟩⟩⟩
  have col {ι κ : Type} [Fintype ι] (f : Matrix κ ι 𝔏'.B) x : column (f.map F.ι) (u ∘ x) = u ∘ column f x := by ext; simp [column, ← smul, F.π_ι]
  have cancel (n : ℕ) m (e : F.ι 1 • coord 𝔏 i ^ n • m = coord 𝔏 i ^ n • m) : ∃ x, u x = m := (range m).2 (bij.1.iterate n (by
    simpa only [smul_iterate, smul_smul, coord, ← map_pow, Algebra.commutes] using e))
  have iff (W : Bundle 𝔏') x : u ∘ x ∈ (F.bundle W).sections M ↔ x ∈ W.sections N := forall_congr' fun l =>
    .trans (Eq.congr (col ..) (by ext; simp [← smul, π_coord])) inj.comp_left.eq_iff
  have sec (W : Bundle 𝔏') {y} (m : y ∈ (F.bundle W).sections M) : ∃ x ∈ W.sections N, u ∘ x = y := by
    choose x e using fun a => cancel W.c (y a) (by rw [← Pi.smul_apply _ y, ← m i]; simp [column, Finset.smul_sum, smul_smul, ι_mul])
    obtain rfl : u ∘ x = y := funext e
    exact ⟨x, (iff ..).1 m, rfl⟩
  obtain ⟨a, b⟩ := h N i ⟨fun x y e => inj (bij.1 (by simpa only [← smul, π_coord] using congrArg u e)), fun y => by
    obtain ⟨m, e : _ • m = _⟩ := bij.2 (u y)
    obtain ⟨x, rfl⟩ := cancel 1 m (by rw [pow_one, e]; exact (range _).1 ⟨y, rfl⟩)
    exact ⟨x, inj (by rwa [← smul, π_coord] at e)⟩⟩
  have zero {ι : Type} (x : ι → N) : u ∘ x = 0 ↔ x = 0 := by simp [funext_iff, map_eq_zero_iff u inj]
  refine ⟨⟨fun _ m => ?_, fun _ m _ m' e => ?_, fun _ ⟨m, z⟩ => ?_⟩, subset_antisymm (Set.image_subset_iff.2 fun _ m => ?_) fun _ m => ?_⟩
  all_goals obtain ⟨x, hx, rfl⟩ := sec _ m
  · rw [col]; exact ⟨(iff ..).2 (a.1 hx).1, (col ..).trans ((zero _).2 (a.1 hx).2)⟩
  · obtain ⟨y, hy, rfl⟩ := sec _ m'
    rw [a.injOn hx hy (inj.comp_left ((col ..).symm.trans (e.trans (col ..))))]
  · obtain ⟨y, hy, rfl⟩ := a.surjOn ⟨hx, (zero _).1 ((col ..).symm.trans z)⟩
    exact ⟨_, (iff ..).2 hy, col ..⟩
  · rw [Set.mem_preimage, col]; exact (iff ..).2 (b.le ⟨x, hx, rfl⟩)
  · obtain ⟨y, hy, rfl⟩ := b.ge hx
    exact ⟨_, (iff ..).2 hy, col ..⟩

def sheaf (N : Spectator.Sheaf 𝔏') : Spectator.Sheaf 𝔏 :=
  letI := Module.compHom N.mod F.π.toRingHom
  haveI : IsScalarTower (base k q).A 𝔏.B N.mod := .of_algebraMap_smul fun a m => (congrArg (· • m) (F.π.commutes a)).trans (algebraMap_smul ..)
  ⟨N.mod, fun h => N.smul_mem (F.π_mem h), N.finite, N.good⟩

def map {M N : Spectator.Sheaf 𝔏'} {i} (f : M.Map N i) : (F.sheaf M).Map (F.sheaf N) i := ⟨⟨f.hom.toAddHom, fun y => f.hom.map_smul (F.π y)⟩, f.mem⟩

def bisheaf (N : BimoduleSheaf 𝔏' ℜ') : BimoduleSheaf 𝔏 ℜ where
  toSheaf := F.sheaf N.toSheaf
  fg := N.fg
  right := RingHom.comp (β := End 𝔏'.B N.mod) ⟨⟨⟨fun f => ⟨f.toAddHom, fun y => f.map_smul (F.π y)⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ (N.right.comp G.π.toRingHom)
  right_algebraMap a m := (congrArg (N.right · m) (G.π.commutes a)).trans (N.right_algebraMap a m)
  right_mem h := N.right_mem (G.π_mem h)

theorem sections_eq (N : BimoduleSheaf 𝔏' ℜ') (V W j) : finrank k ((F.bisheaf G N).sections (F.bundle V) (G.bundle W) j) = finrank k (N.sections V W j) := by
  refine congrArg (fun S : Set (W.ι → V.ι → N.mod) => finrank k (Submodule.span k S)) (Set.ext fun x : W.ι → V.ι → N.mod => and_congr .rfl (and_congr
    (forall₂_congr fun a i => ?_) (forall₃_congr fun i a b => ?_)))
  · change (fun c => ∑ b, F.π (F.ι (V.e i c b)) • x a b) = F.π (coord 𝔏 i ^ V.c) • x a ↔ _
    simp only [F.π_ι, map_pow, π_coord]; rfl
  · change ∑ c, N.right (G.π (G.ι (W.e i a c))) (x c b) = F.π (coord 𝔏 i ^ W.c) • x a b ↔ _
    simp only [G.π_ι, map_pow, π_coord]

def network {N : BimoduleSheaf 𝔏' ℜ'} {b l m s} (X : Network N b l m s) : Network (F.bisheaf G N) b l m s where
  G := X.G
  σ := X.σ
  K := F.sheaf X.K
  M := F.sheaf X.M
  U g := F.sheaf (X.U g)
  V g := F.sheaf (X.V g)
  J g := F.sheaf (X.J g)
  small g := (List.forall_mem_map (f := F.sheaf) (l := [X.U g, X.V g, X.J g])).2 (X.small g)
  ker := F.map X.ker
  quot := F.map X.quot
  quot_ker := X.quot_ker
  short := X.short
  res g := F.map (X.res g)
  glue a g := F.map (X.glue a g)
  glue_res := X.glue_res
  exact := X.exact
  jet j μ g := F.map (X.jet j μ g)
  jet_quot j μ g := let ⟨f, e⟩ := X.jet_quot j μ g; ⟨F.map f, e⟩
  detects := X.detects
  ρ g := (X.ρ g).comp (G.π.restrictScalars k)
  ρ_coord g := (congrArg (X.ρ g) (G.π_coord 0)).trans (X.ρ_coord g)
  jet_right j μ g x h := X.jet_right j μ g x (G.π_mem h)

def ball {c l m s n} (X : Ball 𝔏' ℜ' c l m s n) : Ball 𝔏 ℜ c l m s n where
  N := F.bisheaf G X.N
  d := X.d
  pos := X.pos
  small := X.small
  network b := F.network G (X.network b)
  θ i := (X.θ i).mapDomain G.bundle
  round v h := let ⟨_, cheap, e⟩ := X.round v h; ⟨_, G.cheap cheap, fun ν add => by
    simpa only [Finsupp.linearCombination_mapDomain] using e (ν ∘ G.bundle) fun _ _ _ h => add _ _ _ (G.isExt h)⟩
  dual u h := let ⟨_, cheap, e⟩ := X.dual u h; ⟨_, F.cheap cheap, by
    simpa only [Finsupp.sum_mapDomain_index_inj F.bundle_injective, Finsupp.sum_mapDomain_index_inj G.bundle_injective, ← F.sections_eq G] using e⟩

end Factor

end

end ArthurParameters.Tower
