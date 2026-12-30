import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.StageChains
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BoundaryAnnihilation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BigCellTrace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.CupProducts
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh _root_.ArtinAllFields.Cx Topology CochainComplex
open HomComplex (Cochain)
variable {p N M : ℕ} [Fact p.Prime] {K R ι : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) {B B' : Blk N M K}

section
variable {G : Type} [Group G] {U V W : Rep.{0} R G} {I : Ideal R}
open HomologicalComplex

theorem Red.one {q : V ⟶ W} (r : Red I q.hom.toLinearMap) (k) : Red I ((one.map q).f k).hom.toLinearMap := by
  obtain rfl | ne := eq_or_ne k 0
  · rw [single_map_f_self]; exact r
  have z : ∀ (V : Rep.{0} R G) (x : (Sh.one.obj V).X k), x = 0 := fun V x => congr($((isZero_single_obj_X (.up ℤ) 0 V k ne).eq_of_src (𝟙 _) 0).hom x)
  exact .of (fun y => ⟨0, (z _ _).trans (z _ y).symm⟩) (fun _ _ _ => z _ _) fun x _ => (z _ x).symm ▸ zero_mem _

theorem Red.iso {q : V ⟶ W} (r : Red I q.hom.toLinearMap) (e : V ≅ U) : Red I (e.inv ≫ q).hom.toLinearMap :=
  .of (r.surj.comp (Par.linEquiv e.symm).surjective) r.kills fun x z => by
    rw [← (Par.linEquiv e).apply_symm_apply x]; exact small (Par.linEquiv e).toLinearMap (r.ker.le z)

theorem sm_one_of_isSm [TopologicalSpace G] (h : IsSmoothRep V) : IsTermwiseSmooth (one.obj V) := fun k => by
  obtain rfl | ne := eq_or_ne k 0
  · exact h
  intro x
  have : x = 0 := congr($((isZero_single_obj_X (.up ℤ) 0 V k ne).eq_of_src (𝟙 _) 0).hom x)
  simp [this]

theorem Nice.isCapped [TopologicalSpace G] [IsTopologicalGroup G] {Φ : RepCochainComplex R G ⥤ ArtinAllFields.OperatorCalculus.Cx R} (h : Nice Φ) {U V : RepCochainComplex R G} (sm : IsTermwiseSmooth V) (f : U ⟶ V) :
    IsCapped Φ 0 (.ofHom (Φ.map f)) := by
  obtain ⟨u, e⟩ := exists_aug sm
  obtain ⟨C⟩ := h.exists_caps V
  refine ⟨C, (f ≫ u) ≫ dC V 0, 0, by rw [Category.assoc, dC_comp_dC, Limits.comp_zero], (HomComplex.δ_zero _ _).trans (sub_eq_zero.2 ?_).symm⟩
  rw [Φ.map_comp, ← pre_pre, C.zero]
  exact Eq.trans (congrArg _ (by rw [← Φ.map_comp, Category.assoc, e, Category.comp_id])) (Cochain.ofHom_comp (Φ.map (f ≫ u)) (Φ.map (evC V)))

theorem Nice.koszul_one [TopologicalSpace G] [IsTopologicalGroup G] {Φ : RepCochainComplex R G ⥤ ArtinAllFields.OperatorCalculus.Cx R} (h : Nice Φ) [Fintype ι] [DecidableEq ι] (a : Finset ι → ι → R)
    (ψ : Finset ι → ∀ n, U ⟶ (std n).obj V) (rel : ∀ J n, ψ J n ≫ (dS n).app V = ∑ l ∈ Jᶜ, a J l • ψ (insert l J) (n + 1)) (top : ∀ n, ψ .univ n = 0)
    {q : V ⟶ W} (red : Red I q.hom.toLinearMap) (sm : IsSmoothRep V) (mem : ∀ l, a ∅ l ∈ I) (f : U ⟶ W) (c : R)
    (res : ∀ u g, q.hom (((ψ ∅ 1).hom u).1 [g]) = c • f.hom u) : ∃ g : Finset ι → ∀ n : ℕ, Cochain (Φ.obj (one.obj U)) (Φ.obj (one.obj V)) n,
      (∀ J (n : ℕ), (-(-1) ^ n : R) • HomComplex.δ n (n + 1 : ℕ) (g J n) = ∑ l ∈ Jᶜ, a J l • g (insert l J) (n + 1)) ∧ (∀ n, g .univ n = 0) ∧
      (∀ J n, J.card + 1 = Fintype.card ι → IsCapped Φ n (g J n)) ∧ g ∅ 0 ▹ Φ.map (one.map q) = c • Cochain.ofHom (Φ.map (one.map f)) := by
  have : ∀ (V : Rep.{0} R G) k, ∃ s : one.obj ((std k).obj V) ⟶ standardResolutionTerm (one.obj V) k, ∀ φ : U ⟶ _, (one.map φ ≫ s).f 0 = φ := fun V k =>
    ⟨mkHomFromSingle (K := standardResolutionTerm (one.obj V) k) (j := 0) (𝟙 _) fun _ _ => rfl, fun _ => rfl⟩
  choose s e using this
  obtain ⟨u, hu⟩ := exists_const (isSm_of_surjective q sm red.surj)
  have res' : ψ ∅ 1 ≫ (std 1).map q = ((c • f) ≫ u) ≫ (dS 0).app W := std_ext fun x s => by
    by_cases l : s.length = 1
    · obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 l
      exact (res x g).trans ((sub_zero _).trans (hu (c • f.hom x) [])).symm
    · have : ∀ c : stdSub W 1, c.1 s = 0 := fun c => IsStd.len c.2 s l
      exact (this _).trans (this _).symm
  have d : ∀ V k (φ : U ⟶ _), (one.map φ ≫ s V k) ≫ dC _ k = one.map (φ ≫ (dS k).app V) ≫ s V _ := fun V k φ =>
    from_single_hom_ext (by rw [comp_f, e, e]; rfl)
  have lin : ∀ {U V : Rep.{0} R G} (r : R) (f : U ⟶ V), one.map (r • f) = r • one.map f := fun _ _ => from_single_hom_ext rfl
  obtain ⟨g, h1, h2, h3, h4⟩ := h.koszul a (fun J n => one.map (ψ J (n + 1)) ≫ s V _)
    (fun J n => by simp only [d, rel, Functor.map_sum, lin, Preadditive.sum_comp, Linear.smul_comp]) (by simp [top]) (one.map q)
    (fun l => by rw [← one.map_id, ← lin, show a ∅ l • 𝟙 W = 0 by ext y; exact red.kills _ (mem l) y, Functor.map_zero])
    (one.map ((c • f) ≫ u) ≫ s W 0) (from_single_hom_ext (by rw [d, ← res', comp_f, e, e]; rfl))
  have := h.linear
  refine ⟨g, h1, h2, h3, h4.trans ?_⟩
  rw [← ofHom_smul, ← Φ.map_smul, ← lin]
  refine congrArg (fun f => Cochain.ofHom (Φ.map f)) (from_single_hom_ext ?_)
  rw [comp_f, e]
  show ((c • f) ≫ u) ≫ evS.app W = c • f
  ext x; exact hu _ []
end

theorem Red.par [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ} (ch : IsChar p (wild p K) δ) (le : B.V ⊆ wild p K) {V W} {I : Ideal R} {q : V ⟶ W} (sm : IsSmoothRep V)
    (r : Red I (Rep.Hom.hom q).toLinearMap) : Red I ((Sh.par X (wild p K) δ B).map q).hom.toLinearMap := by
  classical
  obtain ⟨C, cp, h⟩ := exists_section X ch.lev.finite B le
  obtain ⟨e, he⟩ := h R δ ch.nil ch.smooth V sm
  obtain ⟨e', he'⟩ := h R δ ch.nil ch.smooth W (isSm_of_surjective q sm r.surj)
  have nat : ∀ f c, e' (((Sh.par X (wild p K) δ B).map q).hom.toLinearMap f) c = q.hom.toLinearMap (e f c) := fun f c => by rw [he, he']; rfl
  obtain ⟨s, hs⟩ := r.surj.hasRightInverse
  refine .of (fun f => ⟨e.symm ((e' f).map s), e'.injective (by ext c; rw [nat, e.apply_symm_apply]; exact hs _)⟩)
    (fun c m f => Subtype.ext (funext fun _ => r.kills c m _)) fun f z => ?_
  have m : ∀ c, e f c ∈ I • (⊤ : Submodule R V) := fun c => r.ker.le (by rw [LinearMap.mem_ker, ← nat, z, map_zero]; rfl)
  rw [← e.symm_apply_apply f]
  refine small e.symm.toLinearMap ?_
  generalize e f = g at m
  have := isCompact_iff_compactSpace.1 cp
  let L : V → V →ₗ[R] LocallyConstant C V := fun v => ⟨⟨fun x => g.map fun w => if w = v then x else 0, fun _ _ => by ext; exact ite_add_zero⟩, fun _ _ => by ext; simp⟩
  rw [show g = ∑ v ∈ g.range_finite.toFinset, L v v by ext c; exact ((map_sum (LocallyConstant.evalₗ R c) _ _).trans (by simp [L])).symm]
  exact sum_mem fun v k => small _ (Set.forall_mem_range.2 m v (g.range_finite.mem_toFinset.1 k))

variable (B B') in
def boundaryHomSubmodule [Algebra ℤ_[p] R] (δ δ' : Fin N → (Af K)ˣ →* Rˣ) (π π' k) :
    Submodule R ((Sh.par X (wild p K) δ B).obj π ⟶ (std k).obj ((Sh.par X (wild p K) δ' B').obj π')) where
  carrier := {φ | SupportedOffBigCell φ}
  zero_mem' _ _ _ := rfl
  add_mem' a b f z s := (congrArg₂ (· + ·) (a f z s) (b f z s)).trans (add_zero 0)
  smul_mem' r _ a f z s := (congrArg (r • ·) (a f z s)).trans (smul_zero r)

section
variable {X} [Algebra ℤ_[p] R] {δ δ' : Fin N → (Af K)ˣ →* Rˣ} {σ π π' : Rep.{0} R (GA K M)} {k : ℕ}
  {φ : (Sh.par X (wild p K) δ B).obj π ⟶ (std k).obj ((Sh.par X (wild p K) δ' B').obj π')}

theorem SupportedOffBigCell.left (g : σ ⟶ π) (h : SupportedOffBigCell φ) : SupportedOffBigCell ((Sh.par X _ δ B).map g ≫ φ) := fun f z => h (indMap _ g f) fun a n => by rw [indMap_apply, z a n, map_zero]
theorem SupportedOffBigCell.right (g : π' ⟶ σ) (h : SupportedOffBigCell φ) : SupportedOffBigCell (φ ≫ (std k).map ((Sh.par X _ δ' B').map g)) := fun f z s => (congrArg g.hom (h f z s)).trans (map_zero _)

theorem SupportedOffBigCell.cob (h : SupportedOffBigCell φ) : SupportedOffBigCell (φ ≫ (dS k).app _) := fun f z s =>
  (lin_cob (LinearMap.proj (R := R) (φ := fun _ => π') 1 ∘ₗ Submodule.subtype _) (φ.hom f).1 s).trans ((ArtinSoluble.Z.K.cob_congr fun t _ _ => h f z t).trans ArtinSoluble.Z.K.cob_zero)
end

set_option maxHeartbeats 800000 in
theorem transport_stage (hB : Halves p B B') [Finite ι] (J J₀ : ι → Subgroup (GA K M)) {𝒱 : ι → Set (Af K)ˣ} (h𝒱 : ∀ a, 𝒱 a ∈ 𝓝 1) {c} (hc : radDim p B = c) :
    ∃ 𝒲 ∈ 𝓝 (1 : (Af K)ˣ), ∀ e : ℕ, ∃ n : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (δ δ' : Fin N → (Af K)ˣ →* Rˣ) (Δ : R), IsSt p R →
      IsChar p (wild p K) δ → IsChar p (wild p K) δ' → IsSwap p B B' δ δ' →
      (∀ v ∈ B.V, ∀ I, NotBig I → ∃ a ∈ 𝒲, gap B δ v I a ∣ Δ) →
      ∀ (π π' : ι → RepCochainComplex R (GA K M)) (w : ι → R) (q : ∀ a, π a ⟶ π' a), (∀ a k, Red (.span {(p : R) ^ e}) ((q a).f k).hom.toLinearMap) →
      (∀ a k, ¬ Limits.IsZero ((π a).X k) → ∃ (π₀ : _) (s : π₀ ⟶ (π a).X k), IsTerm X B.V (J a) (J₀ a) (𝒱 a) π₀ ∧ Red (.span {w a}) s.hom.toLinearMap) →
      ∀ o (δ₀ : Fin M → (Af K)ˣ →* Rˣ), (∀ i, IsLocallyConstant (δ₀ i ∘ part B.V)) → π o = one.obj (Sh.ps X B.V δ₀) →
      ∀ I I', I = onComplexes (Sh.par X (wild p K) δ B) → I' = onComplexes (Sh.par X (wild p K) δ' B') →
      ∀ {Φ : RepCochainComplex R (GA K N) ⥤ _} (h : Nice Φ) (γ : Cochain (Φ.obj (I.obj (π o))) (Φ.obj (I'.obj (π o))) c), IsCapped Φ c γ →
      ∃ t : ∀ a, Cochain (Φ.obj (I.obj (π a))) (Φ.obj (I'.obj (π' a))) c, (∀ a, HomComplex.δ c (c + 1) (t a) = 0) ∧
        (∀ a (T : Φ ⟶ Φ), h.Nat T.app → CochainHomotopic (T.app _ ◃ t a) (t a ▹ T.app _)) ∧
        (∀ a b f f', w b ∣ w a → q a ≫ f' = f ≫ q b → CochainHomotopic (Φ.map (I.map f) ◃ t b) (t a ▹ Φ.map (I'.map f'))) ∧
        CochainHomotopic (t o) (Δ ^ n • (γ ▹ Φ.map (I'.map (q o)))) := by
  choose 𝒲 m𝒲 n hn using fun a => kill X hB (J a) (J₀ a) (h𝒱 a)
  refine ⟨_, Filter.iInter_mem.2 m𝒲, fun e => ?_⟩
  obtain ⟨m, le⟩ := Finite.exists_le fun x : ι × Fin (c + 2) => n x.1 e x.2
  refine ⟨m * (2 * c + 3), ?_⟩
  rintro R _ _ δ δ' Δ ⟨_, _, -⟩ ch ch' sw clear π π' w q red term o δ₀ lc ho _ _ rfl rfl Φ h γ hγ
  have : ∀ a k, IsSmoothRep ((π a).X k) ∧ ∀ r ∈ Ideal.span {w a}, ∀ y : (π a).X k, r • y = 0 := fun a k => by
    by_cases z : Limits.IsZero ((π a).X k)
    · have z : ∀ y : (π a).X k, y = 0 := fun y => congr($(z.eq_of_src (𝟙 _) 0).hom y)
      exact ⟨fun y => Filter.Eventually.of_forall fun _ => (z _).trans (z y).symm, fun _ _ _ => z _⟩
    · obtain ⟨_, s, t, r⟩ := term a k z
      exact ⟨isSm_of_surjective s (by cases t <;> exact isSmoothRep_ind _ _) r.surj, r.kills⟩
  choose sm kills using this
  obtain ⟨t, nat, boundary₂, scalar⟩ := exists_trace X hB ch ch' sw hc
  rw [pow_mul]
  refine h.diagram (hc ▸ radDim_pos hB) (onComplexes (Sh.par X _ δ B)) (onComplexes (Sh.par X _ δ' B')) (fun π π' k a b => boundaryHomSubmodule X B B' δ δ' (π.X a) (π'.X b) k)
    (fun _ _ _ f _ a _ _ => SupportedOffBigCell.left (f.f a)) (fun _ _ _ f _ _ b _ => SupportedOffBigCell.right (f.f b)) q (le := fun a b => w b ∣ w a) (fun _ => dvd_rfl)
    (fun a b dv => ⟨fun _ i j _ _ => SupportedOffBigCell.left ((π a).d i j), fun _ _ i j _ => SupportedOffBigCell.right ((π' b).d i j), fun _ _ _ _ => SupportedOffBigCell.cob, fun k l i j => ?_⟩)
    (fun a => ⟨fun i => t ((π a).X i), fun i j _ => (nat _ _ ((π a).d i j) (sm _ _) (sm _ _)).symm⟩)
    (fun a b f => HomologicalComplex.hom_ext _ _ fun i => nat _ _ (f.f i) (sm _ _) (sm _ _)) (fun a i => boundary₂ _ (sm a i)) hγ ?_
  · show ∀ φ ∈ boundaryHomSubmodule X B B' δ δ' ((π a).X i) ((π' b).X j) (k + 1), φ ≫ (dS _).app _ = 0 →
      ∃ ψ ∈ boundaryHomSubmodule X B B' δ δ' ((π a).X i) ((π' b).X j) k, Δ ^ m • φ = ψ ≫ (dS k).app _ ∧ (k = 0 → ψ = 0)
    intro φ mem cl
    by_cases z : Limits.IsZero ((π a).X i)
    · exact ⟨0, Submodule.zero_mem _, (Functor.map_isZero (Sh.par X _ δ B) z).eq_of_src _ _, fun _ => rfl⟩
    obtain ⟨_, s, ts, rs⟩ := term a i z
    obtain ⟨ψ, mψ, eq, z⟩ := hn a e k R δ δ' Δ ch ch' sw (fun v hv I ne => (clear v hv I ne).imp fun _ h => ⟨Set.mem_iInter.1 h.1 a, h.2⟩) _ _ _ _ _ ts rs
      (isSm_of_surjective _ (sm b j) (red b j).surj) (fun r mr => (red b j).surj.forall.2 fun y => by
        rw [← map_smul, kills b j r (Ideal.span_singleton_le_span_singleton.2 dv mr), map_zero])
      ((red b j).kills _ (Ideal.mem_span_singleton_self _)) φ mem cl
    exact ⟨Δ ^ (m - n a e k) • ψ, Submodule.smul_mem _ _ mψ, by rw [Linear.smul_comp, ← eq, smul_smul, pow_sub_mul_pow _ (le (a, ⟨k, by omega⟩))],
      fun k => by rw [z k, smul_zero]⟩
  · suffices ∀ φ : (onComplexes (Sh.par X (wild p K) δ B)).obj (π o) ⟶ standardResolutionTerm ((onComplexes (Sh.par X (wild p K) δ' B')).obj (π o)) (c + 1), φ ≫ dC _ _ = 0 →
        ∃ r : R, ∀ i, ∃ β, SupportedOffBigCell (r • t ((π o).X i) - (by exact φ.f i) - β ≫ (dS c).app _) by
      intro φ cl
      choose r β m using this φ cl
      refine ⟨r, ⟨β, fun i j _ => ?_⟩, m⟩
      show β i ≫ (std c).map ((Sh.par X _ δ' B').map ((π o).d i j)) = (Sh.par X _ δ B).map ((π o).d i j) ≫ β j
      rw [show (π o).d i j = 0 by rw [ho]; rfl, Functor.map_zero, Functor.map_zero, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    rw [ho]
    refine fun φ cl => (scalar δ₀ lc (φ.f 0) congr($(cl).f 0)).imp fun r k i => ?_
    obtain rfl | ne := eq_or_ne i 0
    · exact k
    · have z := (Sh.par X (wild p K) δ B).map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (Sh.ps X B.V δ₀) i ne)
      exact ⟨0, (congrArg SupportedOffBigCell (z.eq_of_src 0 _)).mp fun _ _ _ => rfl⟩
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
