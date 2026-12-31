import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ZariskiMainChart
import Gln.Functoriality.SmallRank.Algebra.CommutativeAlgebra.RegularElementsGenericFibre
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UniformisedCompactification
namespace BoundaryCharacterLemmas

theorem exists_kill {S : Type} [CommRing S] [IsReduced S] {p : Ideal S} (hp : p ∈ minimalPrimes S) {g : S}
    (hg : g ∈ p) : ∃ w, w ∉ p ∧ w * g = 0 := by
  have hpp : p.IsPrime := hp.1.1
  by_cases h0 : (0 : S) ∈ p.primeCompl ⊔ Submonoid.powers g
  · obtain ⟨w, hw, b, ⟨n, rfl⟩, e⟩ := Submonoid.mem_sup.1 h0
    refine ⟨w, hw, ?_⟩
    have hn : IsNilpotent (w * g) := ⟨n + 1, by
      rw [mul_pow, pow_succ g]
      calc w ^ (n + 1) * (g ^ n * g) = w ^ n * g * (w * (fun x => g ^ x) n) := by ring
        _ = 0 := by rw [e, mul_zero]⟩
    exact hn.eq_zero
  · exfalso
    have hd : Disjoint ((⊥ : Ideal S) : Set S) ((p.primeCompl ⊔ Submonoid.powers g : Submonoid S) : Set S) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have : x = 0 := by simpa using hx
      exact h0 (this ▸ hx')
    obtain ⟨q, hq, -, hdq⟩ := Ideal.exists_le_prime_disjoint _ _ hd
    have hle : q ≤ p := fun x hx => by
      by_contra hxp
      exact Set.disjoint_left.1 hdq hx (Submonoid.mem_sup_left (show x ∈ p.primeCompl from hxp))
    have hge : p ≤ q := hp.2 ⟨hq, bot_le⟩ hle
    exact Set.disjoint_left.1 hdq (hge hg) (Submonoid.mem_sup_right (Submonoid.mem_powers g))

theorem prime_miss {S : Type} [CommRing S] [IsReduced S] (G : Set S) (hG : G.Finite)
    (hann : ∀ w, (∀ g ∈ G, w * g = 0) → w = 0) : ∀ p ∈ minimalPrimes S, ∃ g ∈ G, g ∉ p := by
  intro p hp
  by_contra hall
  push Not at hall
  have hpp : p.IsPrime := hp.1.1
  have key : ∀ T : Set S, T.Finite → T ⊆ G → ∃ w, w ∉ p ∧ ∀ g ∈ T, w * g = 0 := by
    intro T hT
    refine hT.induction_on _ (fun _ => ⟨1, fun h => hpp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩) ?_
    intro a T' _ _ ih hsub
    obtain ⟨w, hw, hw0⟩ := ih fun x hx => hsub (Set.mem_insert_of_mem _ hx)
    obtain ⟨v, hv, hv0⟩ := exists_kill hp (hall a (hsub (Set.mem_insert _ _)))
    refine ⟨w * v, fun h => (hpp.mem_or_mem h).elim hw hv, ?_⟩
    rintro g (rfl | hg)
    · rw [mul_assoc, hv0, mul_zero]
    · rw [mul_right_comm, hw0 g hg, zero_mul]
  obtain ⟨w, hw, hw0⟩ := key G hG subset_rfl
  exact hw ((hann w hw0) ▸ p.zero_mem)

theorem exists_const_subseq {T : Type} [Finite T] (p : ℕ → T) : ∃ (t : T) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ m, p (ψ m) = t := by
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber p
  have : ∃ᶠ n in atTop, p n = t := Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht)
  obtain ⟨ψ, h1, h2⟩ := extraction_of_frequently_atTop this
  exact ⟨t, ψ, h1, h2⟩

theorem evalAt_congr {X : SmallScheme₂} {T : Type} [CommRing T] {x x' : Sp T ⟶ X} (e : x = x') {U : X.Opens}
    (h : ⊤ ≤ x ⁻¹ᵁ U) (h' : ⊤ ≤ x' ⁻¹ᵁ U) (t : Γ(X, U)) : evalAt x U h t = evalAt x' U h' t := by
  subst e; rfl

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem cont_frame (g : Matrix RankFourIndex RankFourIndex F) : Continuous fun ζ : PlacewiseMatrixTwo F => actF g (standardFrame₂ ζ) := by
  refine continuous_pi fun w => Continuous.matrix_mul continuous_const (continuous_matrix fun i j => ?_)
  rcases i with i | i
  · exact (continuous_apply w).matrix_elem i j
  · exact continuous_const

theorem pi_frame {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a) {j : u.J} {Z W : Frame₃ F}
    {γ : GL RankFourIndex F} {h : PlacewiseMatrixTwo F} (hZ : IsNeg Z) (hW : IsNeg W) (hγ : γ ∈ u.Γ j) (hh : detProd h ≠ 0)
    (e : actF γ.val Z = changeFrame₃ W h) : u.π j W = u.π j Z := by
  refine (u.eq_iff j j W Z hW hZ).2 ⟨rfl, γ⁻¹, inv_mem hγ, h, hh, ?_⟩
  funext w
  have e1 := congrFun e w
  simp only [actF, changeFrame₃] at e1 ⊢
  have e2 : (γ⁻¹).val.map w.embedding * γ.val.map w.embedding = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel]
    simp
  rw [Matrix.mul_assoc, ← e1, ← Matrix.mul_assoc, e2, Matrix.one_mul]

end BoundaryCharacterLemmas
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UniformisedCompactification
namespace BoundaryCharacterLemmas
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem seq_frames (hN : StandardSequenceProperties) (u : Unif F f ω a) (G₀ : u.J → Finset (GL RankFourIndex F)) (𝔖 : u.J → Set (PlacewiseMatrixTwo F))
    (hG : ∀ j, IsSieg (u.Γ j) (G₀ j) (𝔖 j)) (y : ℕ → (Sp ℂ ⟶ Y)) (hy : ∀ n, y n ≫ f = 𝟙 _) :
    ∃ (j : u.J), ∃ g ∈ G₀ j, ∃ (ζ : ℕ → PlacewiseMatrixTwo F) (ψ : ℕ → ℕ), StrictMono ψ ∧
      (∀ m, u.π j (actF g.val (standardFrame₂ (ζ m))) = y (ψ m)) ∧ (∀ m, InDom (ζ m)) ∧
      ((∃ ζ₀, InDom ζ₀ ∧ Tendsto ζ atTop (𝓝 ζ₀)) ∨ ∃ δ, IsStandardSeq ζ δ) := by
  have step : ∀ n, ∃ (p : Σ j, G₀ j) (ζ : PlacewiseMatrixTwo F), ζ ∈ 𝔖 p.1 ∧
      u.π p.1 (actF p.2.1.val (standardFrame₂ ζ)) = y n := by
    intro n
    obtain ⟨j, Z, hZ, e₀⟩ := u.surj (y n) (hy n)
    obtain ⟨γ, hγ, g, hg, ζ, hζ, h, hh, e⟩ := (hG j).cov Z hZ
    have hW : IsNeg (actF g.val (standardFrame₂ ζ)) := (hN F).1 ζ ((hG j).dom ζ hζ) g ((hG j).uni g hg)
    exact ⟨⟨j, g, hg⟩, ζ, hζ, (pi_frame u hZ hW hγ hh e).trans e₀⟩
  choose p ζ hζ hπ using step
  have : Finite (Σ j, G₀ j) := inferInstance
  obtain ⟨⟨j, g, hg⟩, ψ, hψ, hc⟩ := exists_const_subseq p
  have hζ' : ∀ m, ζ (ψ m) ∈ 𝔖 j := fun m => by
    have := hζ (ψ m)
    rwa [hc m] at this
  have hπ' : ∀ m, u.π j (actF g.val (standardFrame₂ (ζ (ψ m)))) = y (ψ m) := fun m => by
    have := hπ (ψ m)
    rwa [hc m] at this
  obtain ⟨ψ', hψ', hcase⟩ := (hG j).sub (fun m => ζ (ψ m)) hζ'
  exact ⟨j, g, hg, fun m => ζ (ψ (ψ' m)), fun m => ψ (ψ' m), hψ.comp hψ', fun m => hπ' (ψ' m),
    fun m => (hG j).dom _ (hζ' (ψ' m)), hcase⟩

theorem mem_sup {U : Y.Opens} {G : Finset Γ(Y, U)} (hsup : ⨆ g ∈ G, Y.basicOpen g = U) {y : ComplexPointsOver f} (h : In y U) :
    ∃ g ∈ G, ev U g y ≠ 0 := by
  have h1 := (UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff y U).1 h
  rw [← hsup] at h1
  simp only [TopologicalSpace.Opens.mem_iSup] at h1
  obtain ⟨g, hg, h2⟩ := h1
  exact ⟨g, hg, (UnitarySimilitudeShimura.AutomorphicAmpleness.in_basicOpen g h).1 ((UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff y _).2 h2)⟩

theorem not_conv (hN : StandardSequenceProperties) (hT : UniformisationContinuousOpen) (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [SmoothOfRelativeDimension (domainDim F) f] [IsAffineHom a]
    (u : Unif F f ω a) {k M : ℕ} {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → Frame₃ F → ℂ} (fam : u.Fam k M s φ)
    (i : Fin M) (r : Fin M → Γ(Y, ω.nz a (s i))) (G : Finset Γ(Y, ω.nz a (s i)))
    (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l)) (hsup : ⨆ g ∈ G, Y.basicOpen g = ω.nz a (s i))
    (j : u.J) (g : GL RankFourIndex F) (hg : IsUni g) (ζ : ℕ → PlacewiseMatrixTwo F) (hζ : ∀ m, InDom (ζ m)) (ζ₀ : PlacewiseMatrixTwo F) (h0 : InDom ζ₀)
    (ht : Tendsto ζ atTop (𝓝 ζ₀)) (h : ∀ m, ⊤ ≤ u.π j (actF g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ ω.nz a (s i)) (c : Fin M → ℂ)
    (hc : ∀ l, Tendsto (fun m => evalAt _ _ (h m) (r l)) atTop (𝓝 (c l))) :
    ∃ g' ∈ G, ¬ Tendsto (fun m => evalAt _ _ (h m) g') atTop (𝓝 0) := by
  have hs' : Smooth f := SmoothOfRelativeDimension.smooth (domainDim F) f
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hW : ∀ m, IsNeg (actF g.val (standardFrame₂ (ζ m))) := fun m => (hN F).1 _ (hζ m) g hg
  have hW₀ : IsNeg (actF g.val (standardFrame₂ ζ₀)) := (hN F).1 _ h0 g hg
  have tW : Tendsto (fun m => actF g.val (standardFrame₂ (ζ m))) atTop (𝓝 (actF g.val (standardFrame₂ ζ₀))) :=
    ((cont_frame g.val).tendsto ζ₀).comp ht
  have hrep : ∀ l, u.Rep (k * 1) (s l) (φ l) := fun l => by simpa using fam.rep l
  have heq : ∀ l m, evalAt _ _ (h m) (r l) * φ i j (actF g.val (standardFrame₂ (ζ m))) = φ l j (actF g.val (standardFrame₂ (ζ m))) :=
    fun l m => by
      simpa using (rep_rat u hS (fam.sec i) (fam.rep i) (hrep l) (hr l) j (hW m)).2 (h m)
  have hlim : ∀ l, Tendsto (fun m => φ l j (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 (φ l j (actF g.val (standardFrame₂ ζ₀)))) :=
    fun l => (((fam.fam j).mf l).hol.continuousOn _ hW₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tW, Eventually.of_forall hW⟩)
  have hval : ∀ l, φ l j (actF g.val (standardFrame₂ ζ₀)) = c l * φ i j (actF g.val (standardFrame₂ ζ₀)) := fun l =>
    tendsto_nhds_unique (hlim l) (((hc l).mul (hlim i)).congr fun m => heq l m)
  obtain ⟨l, hl⟩ := (fam.fam j).int _ hW₀
  have hi : φ i j (actF g.val (standardFrame₂ ζ₀)) ≠ 0 := fun e => hl (by rw [hval l, e, mul_zero])
  have h₀ := (BoundaryCharacterLemmas.rep_nz u hS (fam.sec i) (fam.rep i) j hW₀).2 hi
  obtain ⟨g', hg', hne⟩ := mem_sup (f := f) (y := ⟨_, u.ovr j _ hW₀⟩) hsup h₀
  refine ⟨g', hg', fun hz => hne ?_⟩
  have := ((hT F X Y f ω a u).1 j _ _ _ h₀ hW hW₀ tW).2 h g'
  have e := tendsto_nhds_unique this hz
  exact (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (f := f) (y := ⟨_, u.ovr j _ hW₀⟩) g' h₀).trans e

end BoundaryCharacterLemmas

theorem boundaryCharactersAreLimits_of_properties : StandardSequenceProperties → UniformisationContinuousOpen → CharactersAndPoints → SectionsOfCocyclePowers → BoundaryCharactersAreLimits := by
  intro hN hT hP hS F _ _ _ X Y _ f hsm ω a _ u k M s φ fam G₀ 𝔖 sieg i r G hr isAffineOpen_coverInter hsup
  let := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
  intro S hfin hrS hGS hloc χ hχ
  have hs' : Smooth f := hsm.smooth
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hred : IsReduced Y := UnitarySimilitudeShimura.AutomorphicAmpleness.isReduced_of_smooth hs'
  have hSred : _root_.IsReduced S := isReduced_of_injective S.val Subtype.val_injective
  have hFiniteAdelicSubgroup : {x : S | x.1 ∈ G}.Finite :=
    Set.Finite.of_injOn (f := Subtype.val) (t := (G : Set _)) (fun x hx => hx) Subtype.val_injective.injOn G.finite_toSet
  have hann : ∀ w : S, (∀ g ∈ {x : S | x.1 ∈ G}, w * g = 0) → w = 0 := by
    intro w hw
    apply Subtype.ext
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.ext_ev (f := f) fun y hy => ?_
    obtain ⟨g, hg, hne⟩ := BoundaryCharacterLemmas.mem_sup hsup hy
    have h1 := congrArg Subtype.val (hw ⟨g, hGS g hg⟩ hg)
    have h2 : ev _ (w.1 * g) y = 0 := by
      have : w.1 * g = 0 := h1
      rw [this]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.ev_zero y
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_mul _ _ hy] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_right hne
    rw [h3]
    exact (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_zero y).symm
  obtain ⟨x, hx1, hx2⟩ := tDens S {x : S | x.1 ∈ G} (BoundaryCharacterLemmas.prime_miss _ hFiniteAdelicSubgroup hann) χ
  choose g' hg' hg'ne using hx1
  have pts := fun n => (hP Y f (ω.nz a (s i))).2.1 S (g' n) (x n) (isAffineOpen_coverInter _ (hg' n)) (hloc _ (hg' n)) (hg'ne n)
  choose y hy hyf hyv using pts
  obtain ⟨j, g, hg, ζ, ψ, hψ, hπ, hdom, hcase⟩ := BoundaryCharacterLemmas.seq_frames hN u G₀ 𝔖 sieg y hyf
  have hin : ∀ m, ⊤ ≤ u.π j (actF g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ ω.nz a (s i) := fun m => by
    rw [hπ m]; exact hy (ψ m)
  have lim : ∀ x' : S, Tendsto (fun m => evalAt _ _ (hin m) x'.1) atTop (𝓝 (χ x')) := fun x' =>
    ((hx2 x').comp hψ.tendsto_atTop).congr fun m => by
      rw [BoundaryCharacterLemmas.evalAt_congr (hπ m) (hin m) (hy (ψ m)), hyv]; rfl
  rcases hcase with ⟨ζ₀, h0, ht⟩ | ⟨δ, hδ⟩
  · exfalso
    obtain ⟨g'', hgG, hne⟩ := BoundaryCharacterLemmas.not_conv hN hT hS u fam i r G hr hsup j g ((sieg j).uni g hg) ζ hdom ζ₀ h0 ht hin
      (fun l => χ ⟨r l, hrS l⟩) (fun l => lim ⟨r l, hrS l⟩)
    apply hne
    have := lim ⟨g'', hGS _ hgG⟩
    rwa [hχ ⟨g'', hGS _ hgG⟩ hgG] at this
  · exact ⟨j, g, hg, ζ, δ, hin, hδ, lim⟩
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UniformisedCompactification
namespace BoundaryCharacterLemmas
section ring
variable {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] {M : ℕ} (r : Fin M → Γ)

theorem r_mem (j : Fin M) : r j ∈ integralClosureAdjoin r := by
  have h : r j ∈ Algebra.adjoin ℂ (Set.range r) := Algebra.subset_adjoin ⟨j, rfl⟩
  exact isIntegral_algebraMap (R := Algebra.adjoin ℂ (Set.range r)) (A := Γ) (x := ⟨r j, h⟩)

theorem finiteType_integralClosureAdjoin
    (hf : Module.Finite (Algebra.adjoin ℂ (Set.range r)) (integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ)) :
    Algebra.FiniteType ℂ (integralClosureAdjoin r) := by
  have h1 : Algebra.FiniteType ℂ (Algebra.adjoin ℂ (Set.range r)) :=
    Subalgebra.fg_iff_finiteType _ |>.1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range r, rfl⟩)
  let : Algebra (Algebra.adjoin ℂ (Set.range r)) (integralClosureAdjoin r) :=
    inferInstanceAs (Algebra _ (integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ))
  have : Module.Finite (Algebra.adjoin ℂ (Set.range r)) (integralClosureAdjoin r) := hf
  have : IsScalarTower ℂ (Algebra.adjoin ℂ (Set.range r)) (integralClosureAdjoin r) :=
    ⟨fun c x y => Subtype.ext (smul_assoc c x (y : Γ))⟩
  exact Algebra.FiniteType.trans h1 inferInstance

theorem fin_eval
    (hf : Module.Finite (Algebra.adjoin ℂ (Set.range r)) (integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ))
    (ht : integralClosureAdjoin r = ⊤) : (MvPolynomial.eval₂Hom (algebraMap ℂ Γ) r).Finite := by
  have hsurj : Function.Surjective
      ((integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ).val.toLinearMap) := fun b => by
    have hb : b ∈ integralClosureAdjoin r := ht ▸ Algebra.mem_top
    exact ⟨⟨b, hb⟩, rfl⟩
  have hm : Module.Finite (Algebra.adjoin ℂ (Set.range r)) Γ := Module.Finite.of_surjective _ hsurj
  have hA : (algebraMap (Algebra.adjoin ℂ (Set.range r)) Γ).Finite := RingHom.finite_algebraMap.2 hm
  have hmem : ∀ x, MvPolynomial.aeval r x ∈ Algebra.adjoin ℂ (Set.range r) := fun x => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨x, rfl⟩
  let q : MvPolynomial (Fin M) ℂ →ₐ[ℂ] Algebra.adjoin ℂ (Set.range r) := (MvPolynomial.aeval r).codRestrict _ hmem
  have hq : Function.Surjective q := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨x, rfl⟩ := hb
    exact ⟨x, rfl⟩
  have e : MvPolynomial.eval₂Hom (algebraMap ℂ Γ) r =
      (algebraMap (Algebra.adjoin ℂ (Set.range r)) Γ).comp q.toRingHom := by
    refine RingHom.ext fun x => ?_
    change MvPolynomial.eval₂ (algebraMap ℂ Γ) r x = MvPolynomial.aeval r x
    rw [MvPolynomial.aeval_def]
  rw [e]
  exact hA.comp (RingHom.Finite.of_surjective _ hq)
end ring

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

omit [IsCMField F] in
theorem isOpen_neg : IsOpen {z : InfinitePlace F → ℂ | ∀ w, (z w).re < 0} := by
  have e : {z : InfinitePlace F → ℂ | ∀ w, (z w).re < 0} = ⋂ w, {z | (z w).re < 0} := by
    ext z; simp
  rw [e]
  exact isOpen_iInter_of_finite fun w => isOpen_lt (Complex.continuous_re.comp (continuous_apply w)) continuous_const

variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem fib_fin (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [IsAffineHom a] (u : Unif F f ω a) {k M : ℕ}
    {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → Frame₃ F → ℂ} (fam : u.Fam k M s φ) (i : Fin M)
    (r : Fin M → Γ(Y, ω.nz a (s i))) (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l)) (t : Fin M → ℂ) :
    {y : Sp ℂ ⟶ Y | y ≫ f = 𝟙 _ ∧ ∃ h : ⊤ ≤ y ⁻¹ᵁ ω.nz a (s i), ∀ l, evalAt y _ h (r l) = t l}.Finite := by
  refine (fam.fib t).subset ?_
  rintro y ⟨hy, h, ht⟩
  obtain ⟨j, Z, hZ, rfl⟩ := u.surj y hy
  refine ⟨j, Z, φ i j Z, hZ, rfl, fun l => ?_⟩
  have hrep : u.Rep (k * 1) (s l) (φ l) := by simpa using fam.rep l
  have := (rep_rat u hS (fam.sec i) (fam.rep i) hrep (hr l) j hZ).2 h
  rw [← this, ht l, pow_one, mul_comm]

theorem cov_top (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [LocallyOfFiniteType f] [IsAffineHom a] (u : Unif F f ω a)
    {k M : ℕ} {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → Frame₃ F → ℂ} (fam : u.Fam k M s φ) :
    ⨆ i, ω.nz a (s i) = ⊤ := by
  refine top_le_iff.1 (UnitarySimilitudeShimura.AutomorphicAmpleness.opens_le_of_complexPoints (f := f) ?_)
  rintro ⟨y, hy⟩ -
  obtain ⟨j, Z, hZ, rfl⟩ := u.surj y hy
  obtain ⟨i, hi⟩ := (fam.fam j).int Z hZ
  exact UnitarySimilitudeShimura.AutomorphicAmpleness.in_iSup.2 ⟨i, (BoundaryCharacterLemmas.rep_nz u hS (fam.sec i) (fam.rep i) j hZ).2 hi⟩
end BoundaryCharacterLemmas
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UniformisedCompactification
namespace BoundaryCharacterLemmas
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem ratio_eq_div_boundary_values {k M : ℕ} (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [IsAffineHom a] (u : Unif F f ω a)
    {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → Frame₃ F → ℂ} (fam : u.Fam k M s φ) (i : Fin M)
    (r : Fin M → Γ(Y, ω.nz a (s i))) (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l)) (j : u.J) (g : GL RankFourIndex F) (hg : IsUni g)
    (ζ : ℕ → PlacewiseMatrixTwo F) (δ : BoundaryDatum F) (hζ : ∀ m, IsNeg (actF g.val (standardFrame₂ (ζ m))))
    (h : ∀ m, ⊤ ≤ u.π j (actF g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ ω.nz a (s i)) (hδ : IsStandardSeq ζ δ)
    (c v : Fin M → ℂ) (hc : ∀ l, Tendsto (fun m => evalAt _ _ (h m) (r l)) atTop (𝓝 (c l)))
    (hv : ∀ l, Tendsto (fun m => φ l j (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 (v l))) :
    v i ≠ 0 ∧ ∀ l, c l = v l / v i := by
  have hrep : ∀ l, u.Rep (k * 1) (s l) (φ l) := fun l => by simpa using fam.rep l
  have heq : ∀ l m, evalAt _ _ (h m) (r l) * φ i j (actF g.val (standardFrame₂ (ζ m))) = φ l j (actF g.val (standardFrame₂ (ζ m))) :=
    fun l m => by
      simpa using (rep_rat u hS (fam.sec i) (fam.rep i) (hrep l) (hr l) j (hζ m)).2 (h m)
  have hval : ∀ l, v l = c l * v i := fun l =>
    tendsto_nhds_unique (hv l) (((hc l).mul (hv i)).congr fun m => heq l m)
  have hne : v i ≠ 0 := by
    intro e
    obtain ⟨l, hl⟩ := (fam.fam j).boundary₂ g hg ζ δ hδ
    apply hl
    have := hv l
    rwa [hval l, e, mul_zero] at this
  exact ⟨hne, fun l => by rw [hval l, mul_div_cancel_right₀ _ hne]⟩

theorem integralClosureAdjoin_top (hN : StandardSequenceProperties) (hT : UniformisationContinuousOpen) (hI : IntegralOfBoundedOnLines) (hP : CharactersAndPoints) (hS : SectionsOfCocyclePowers) (hK : KoecherPrinciple) [IsQuasiCompactSeparated Y]
    [SmoothOfRelativeDimension (domainDim F) f] [IsAffineHom a] (u : Unif F f ω a) {k M : ℕ} {s : Fin M → LocalSectionFamily₂ ω a}
    {φ : Fin M → u.J → Frame₃ F → ℂ} (fam : u.Fam k M s φ) (G₀ : u.J → Finset (GL RankFourIndex F)) (𝔖 : u.J → Set (PlacewiseMatrixTwo F))
    (sieg : ∀ j, IsSieg (u.Γ j) (G₀ j) (𝔖 j)) (i : Fin M) (r : Fin M → Γ(Y, ω.nz a (s i)))
    (G : Finset Γ(Y, ω.nz a (s i))) (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l))
    (isAffineOpen_coverInter : ∀ g ∈ G, IsAffineOpen (Y.basicOpen g)) (hsup : ⨆ g ∈ G, Y.basicOpen g = ω.nz a (s i)) :
    letI := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
    QuasiAffineChartData (domainDim F) r G → integralClosureAdjoin r = ⊤ := by
  let := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
  intro hQ
  have hs' : Smooth f := SmoothOfRelativeDimension.smooth (domainDim F) f
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hv : ∀ (p : Σ j, G₀ j) (l : Fin M), ∃ v : BoundaryDatum F → ℂ,
      DifferentiableOn ℂ (fun z => v (some z)) {z | ∀ w, (z w).re < 0} ∧
      ∀ ζ δ, IsStandardSeq ζ δ → Tendsto (fun m => φ l p.1 (actF p.2.1.val (standardFrame₂ (ζ m)))) atTop (𝓝 (v δ)) :=
    fun p l => ((fam.fam p.1).bv l) p.2.1 ((sieg p.1).uni _ p.2.2)
  choose v hvd hvt using hv
  let O : ((Σ j, G₀ j) × Bool) → Set (InfinitePlace F → ℂ) := fun ν =>
    cond ν.2 ({z | ∀ w, (z w).re < 0} ∩ (fun z => v ν.1 i (some z)) ⁻¹' {0}ᶜ) Set.univ
  let ψ : ((Σ j, G₀ j) × Bool) → (InfinitePlace F → ℂ) → Fin M → ℂ := fun ν =>
    cond ν.2 (fun z l => v ν.1 l (some z) / v ν.1 i (some z)) (fun _ l => v ν.1 l none / v ν.1 i none)
  have hcard : Fintype.card (InfinitePlace F) + 2 ≤ domainDim F := by
    have : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos
    show _ + 2 ≤ 4 * _
    omega
  have hOψ : ∀ ν, IsOpen (O ν) ∧ DifferentiableOn ℂ (ψ ν) (O ν) := by
    rintro ⟨p, _ | _⟩
    · exact ⟨isOpen_univ, differentiableOn_const _⟩
    · refine ⟨(hvd p i).continuousOn.isOpen_inter_preimage isOpen_neg isOpen_compl_singleton, ?_⟩
      refine differentiableOn_pi.2 fun l => ?_
      have h1 := (hvd p l).mono (Set.inter_subset_left (t := (fun z => v p i (some z)) ⁻¹' {0}ᶜ))
      have h2 := (hvd p i).mono (Set.inter_subset_left (t := (fun z => v p i (some z)) ⁻¹' {0}ᶜ))
      have hnz : ∀ z ∈ {z | ∀ w, (z w).re < 0} ∩ (fun z => v p i (some z)) ⁻¹' {0}ᶜ, v p i (some z) ≠ 0 :=
        fun z hz => hz.2
      exact (h1.mul (h2.inv hnz)).congr fun z _ => div_eq_mul_inv _ _
  refine hK hI Γ(Y, ω.nz a (s i)) (domainDim F) M r G (InfinitePlace F) ((Σ j, G₀ j) × Bool) O ψ hQ hcard hOψ ?_
  intro χ hχ
  obtain ⟨j, g, hg, ζ, δ, h, hδ, hlim⟩ := boundaryCharactersAreLimits_of_properties hN hT hP hS F X Y f ω a u k M s φ fam G₀ 𝔖 sieg i r G hr isAffineOpen_coverInter hsup
    (integralClosureAdjoin r) (finiteType_integralClosureAdjoin r hQ.fin) (r_mem r) hQ.mem hQ.loc χ hχ
  have hgu := (sieg j).uni g hg
  have hneg : ∀ m, IsNeg (actF g.val (standardFrame₂ (ζ m))) := fun m => by
    cases δ with
    | none => exact (hN F).1 _ (IsSiegelStandardSeq.dom hδ m) g hgu
    | some z => exact (hN F).1 _ (IsKlingenStandardSeq.dom hδ m) g hgu
  obtain ⟨hne, hrat⟩ := ratio_eq_div_boundary_values hS u fam i r hr j g hgu ζ δ hneg h hδ (fun l => χ ⟨r l, r_mem r l⟩)
    (fun l => v ⟨j, g, hg⟩ l δ) (fun l => hlim ⟨r l, r_mem r l⟩) (fun l => hvt ⟨j, g, hg⟩ l ζ δ hδ)
  have hx : ∀ (l : Fin M) (x : integralClosureAdjoin r), x.1 = r l → χ x = χ ⟨r l, r_mem r l⟩ := fun l x e =>
    congrArg χ (Subtype.ext e)
  cases δ with
  | none =>
    exact ⟨(⟨j, g, hg⟩, false), 0, Set.mem_univ _, fun l x e => (hx l x e).trans (hrat l)⟩
  | some z =>
    exact ⟨(⟨j, g, hg⟩, true), z, ⟨hδ.neg, hne⟩, fun l x e => (hx l x e).trans (hrat l)⟩
end BoundaryCharacterLemmas

theorem tGood : StandardSequenceProperties → UniformisationContinuousOpen → IntegralOfBoundedOnLines → CharactersAndPoints → SectionsOfCocyclePowers → ZariskiMainTheoremChart → KoecherPrinciple → UniformisationChartsAreGood := by
  intro hN hT hI hP hS hQ hK F _ _ _ X Y _ f hsm ω a _ u sg k M s φ fam
  have hs' : Smooth f := hsm.smooth
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  choose G₀ 𝔖 sieg using fun j => sg (u.Γ j) (u.Λ j) u.n (u.ari j)
  have hex : ∀ i l, ∃ r, IsRat ω a (s i) (s l) 1 r := fun i l =>
    (hS X Y ω a k (s i) (fam.sec i)).1 1 (s l) (by simpa using fam.sec l)
  choose r hr using hex
  have hq := fun i => hQ Y f (domainDim F) (ω.nz a (s i)) M (r i) (BoundaryCharacterLemmas.fib_fin hS u fam i (r i) (hr i))
  choose G hG hGa hGs using hq
  refine ⟨r, G, fam.pos, fam.sec, hr, BoundaryCharacterLemmas.cov_top hS u fam, fun i => ?_, hGa, hGs⟩
  let := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
  exact BoundaryCharacterLemmas.fin_eval (r i) (hG i).fin
    (BoundaryCharacterLemmas.integralClosureAdjoin_top hN hT hI hP hS hK u fam G₀ 𝔖 sieg i (r i) (G i) (hr i) (hGa i) (hGs i) (hG i))
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def scEnt (one : Bool) (t : ℝ) (i : Fin 2) : ℂ := if one = true ∧ i = 1 then 1 else (t : ℂ)
def scMat (one : Bool) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal (scEnt one t)
def scaleFrame (one : Bool) (t : ℝ) (ζ : PlacewiseMatrixTwo F) : PlacewiseMatrixTwo F := fun w => scMat one t * ζ w * scMat one t

theorem scEnt_ne_zero {one : Bool} {t : ℝ} (ht : t ≠ 0) (i : Fin 2) : scEnt one t i ≠ 0 := by
  unfold scEnt; split_ifs
  · exact one_ne_zero
  · exact_mod_cast ht

theorem star_scEnt (one : Bool) (t : ℝ) (i : Fin 2) : star (scEnt one t i) = scEnt one t i := by
  unfold scEnt; split_ifs <;> simp

theorem scEnt_inv (one : Bool) (t : ℝ) (i : Fin 2) : scEnt one t⁻¹ i = (scEnt one t i)⁻¹ := by
  unfold scEnt; split_ifs <;> simp

theorem scaleFrame_apply (one : Bool) (t : ℝ) (ζ : PlacewiseMatrixTwo F) (w) (i j : Fin 2) :
    scaleFrame one t ζ w i j = scEnt one t i * ζ w i j * scEnt one t j := by
  simp [scaleFrame, scMat, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem sc_herm (one : Bool) (t : ℝ) : (scMat one t)ᴴ = scMat one t := by
  ext i j
  simp only [scMat, conjTranspose_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp [star_scEnt]
  · simp [h, Ne.symm h]

theorem sc_inj {one : Bool} {t : ℝ} (ht : t ≠ 0) : Function.Injective (scMat one t).mulVec := by
  intro v v' e
  funext i
  have := congrFun e i
  simp only [scMat, mulVec_diagonal] at this
  exact mul_left_cancel₀ (scEnt_ne_zero ht i) this

theorem inDom_scaleFrame {ζ : PlacewiseMatrixTwo F} (h : InDom ζ) (one : Bool) {t : ℝ} (ht : t ≠ 0) : InDom (scaleFrame one t ζ) := by
  intro w
  have e : -(scaleFrame one t ζ w + (scaleFrame one t ζ w)ᴴ) = (scMat one t)ᴴ * (-(ζ w + (ζ w)ᴴ)) * scMat one t := by
    simp only [scaleFrame, conjTranspose_mul, sc_herm, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
      Matrix.add_mul]
  rw [e]
  exact (h w).conjTranspose_mul_mul_same (sc_inj ht)

theorem true_00 (t : ℝ) (ζ : PlacewiseMatrixTwo F) (w) : scaleFrame true t ζ w 0 0 = ((t ^ 2 : ℝ) : ℂ) * ζ w 0 0 := by
  rw [scaleFrame_apply]; simp [scEnt]; ring
theorem true_01 (t : ℝ) (ζ : PlacewiseMatrixTwo F) (w) : scaleFrame true t ζ w 0 1 = (t : ℂ) * ζ w 0 1 := by
  rw [scaleFrame_apply]; simp [scEnt]
theorem true_10 (t : ℝ) (ζ : PlacewiseMatrixTwo F) (w) : scaleFrame true t ζ w 1 0 = (t : ℂ) * ζ w 1 0 := by
  rw [scaleFrame_apply]; simp [scEnt]; ring
theorem true_11 (t : ℝ) (ζ : PlacewiseMatrixTwo F) (w) : scaleFrame true t ζ w 1 1 = ζ w 1 1 := by
  rw [scaleFrame_apply]; simp [scEnt]
theorem scaleFrame_false (t : ℝ) (ζ : PlacewiseMatrixTwo F) (w) : scaleFrame false t ζ w = ((t ^ 2 : ℝ) : ℂ) • ζ w := by
  ext i j
  rw [scaleFrame_apply]; simp [scEnt]; ring

theorem isKlingenStandardSeq_scaleFrame {ζ : ℕ → PlacewiseMatrixTwo F} {z} (h : IsKlingenStandardSeq ζ z) {t : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (ht : ∀ m, a ≤ t m ∧ t m ≤ b) :
    IsKlingenStandardSeq (fun m => scaleFrame true (t m) (ζ m)) z := by
  have tpos : ∀ m, 0 < t m := fun m => ha.trans_le (ht m).1
  have hb : 0 < b := (tpos 0).trans_le (ht 0).2
  refine ⟨fun m => inDom_scaleFrame (h.dom m) _ (tpos m).ne', h.neg, fun w => ?_, ?_, fun w => ?_⟩
  · simpa only [true_11] using h.lim w
  · obtain ⟨C, hC⟩ := h.bdd
    refine ⟨(b ^ 2 + b + 1) * |C|, fun m w => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hC m w
    have hn : ‖(t m : ℂ)‖ ≤ b := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (tpos m)]; exact (ht m).2
    have hk : ∀ x : ℝ, 0 ≤ x → x ≤ C → b * x ≤ (b ^ 2 + b + 1) * |C| := fun x h0 hx => by
      have : x ≤ |C| := hx.trans (le_abs_self C)
      nlinarith [abs_nonneg C, sq_nonneg b]
    have ht2 : (t m) ^ 2 ≤ b ^ 2 := by
      have := (ht m).2; have := tpos m; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [true_01, norm_mul]
      exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (hk _ (norm_nonneg _) h1)
    · rw [true_10, norm_mul]
      exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (hk _ (norm_nonneg _) h2)
    · rw [true_00, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have : |(ζ m w 0 0).im| ≤ |C| := h3.trans (le_abs_self C)
      calc t m ^ 2 * |(ζ m w 0 0).im| ≤ b ^ 2 * |C| := by
            apply mul_le_mul ht2 this (abs_nonneg _) (sq_nonneg _)
        _ ≤ (b ^ 2 + b + 1) * |C| := by nlinarith [abs_nonneg C]
  · have h1 := (h.top w).const_mul_atBot (sq_pos_of_pos ha)
    refine tendsto_atBot_mono' _ ?_ h1
    filter_upwards [(h.top w).eventually (eventually_le_atBot 0)] with m hm
    rw [true_00, Complex.re_ofReal_mul]
    have : a ^ 2 ≤ t m ^ 2 := by
      have := (ht m).1; nlinarith
    nlinarith

theorem isSiegelStandardSeq_scaleFrame {ζ : ℕ → PlacewiseMatrixTwo F} (h : IsSiegelStandardSeq ζ) {t : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (ht : ∀ m, a ≤ t m ∧ t m ≤ b) :
    IsSiegelStandardSeq (fun m => scaleFrame false (t m) (ζ m)) := by
  have tpos : ∀ m, 0 < t m := fun m => ha.trans_le (ht m).1
  have hab : ∀ m, a ^ 2 ≤ t m ^ 2 ∧ t m ^ 2 ≤ b ^ 2 := fun m => by
    have := (ht m).1; have := (ht m).2; have := tpos m
    constructor <;> nlinarith
  refine ⟨fun m => inDom_scaleFrame (h.dom m) _ (tpos m).ne', ?_, fun w R => ?_⟩
  · obtain ⟨C, hC⟩ := h.bdd
    refine ⟨b ^ 2 * |C|, fun m w i j => ?_⟩
    have e : (scaleFrame false (t m) (ζ m) w - (scaleFrame false (t m) (ζ m) w)ᴴ) i j =
        ((t m ^ 2 : ℝ) : ℂ) * (ζ m w - (ζ m w)ᴴ) i j := by
      rw [scaleFrame_false]
      simp [conjTranspose_smul, mul_sub]
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hab m).2 ((hC m w i j).trans (le_abs_self C)) (norm_nonneg _) (sq_nonneg _)
  · filter_upwards [h.top w (|R| / a ^ 2)] with m hm
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have ht2 : 0 < t m ^ 2 := sq_pos_of_pos (tpos m)
    have e : -(scaleFrame false (t m) (ζ m) w + (scaleFrame false (t m) (ζ m) w)ᴴ) - (R : ℂ) • 1 =
        ((t m ^ 2 : ℝ) : ℂ) • (-(ζ m w + (ζ m w)ᴴ) - ((|R| / a ^ 2 : ℝ) : ℂ) • 1) +
          ((t m ^ 2 * (|R| / a ^ 2) - R : ℝ) : ℂ) • 1 := by
      rw [scaleFrame_false]
      ext i j
      simp [conjTranspose_smul]
      ring
    rw [e]
    have hc : 0 ≤ t m ^ 2 * (|R| / a ^ 2) - R := by
      have : |R| ≤ t m ^ 2 * (|R| / a ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ ha2]
        nlinarith [abs_nonneg R, (hab m).1]
      linarith [le_abs_self R]
    refine Matrix.PosDef.add_posSemidef (hm.smul (by exact_mod_cast ht2)) ?_
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast hc)

theorem isStandardSeq_scaleFrame {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) {t : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (ht : ∀ m, a ≤ t m ∧ t m ≤ b) : IsStandardSeq (fun m => scaleFrame δ.isSome (t m) (ζ m)) δ := by
  cases δ with
  | none => exact isSiegelStandardSeq_scaleFrame h ha ht
  | some z => exact isKlingenStandardSeq_scaleFrame h ha ht

theorem std_comp {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) {ν : ℕ → ℕ} (hν : StrictMono ν) :
    IsStandardSeq (fun m => ζ (ν m)) δ := by
  cases δ with
  | none =>
    have h : IsSiegelStandardSeq ζ := h
    obtain ⟨C, hC⟩ := h.bdd
    exact (⟨fun m => h.dom _, ⟨C, fun m => hC _⟩, fun w R => hν.tendsto_atTop.eventually (h.top w R)⟩ : IsSiegelStandardSeq _)
  | some z =>
    have h : IsKlingenStandardSeq ζ z := h
    obtain ⟨C, hC⟩ := h.bdd
    exact (⟨fun m => h.dom _, h.neg, fun w => (h.lim w).comp hν.tendsto_atTop, ⟨C, fun m => hC _⟩,
      fun w => (h.top w).comp hν.tendsto_atTop⟩ : IsKlingenStandardSeq _ z)

theorem std_dom {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) (m : ℕ) : InDom (ζ m) := by
  cases δ with
  | none => exact IsSiegelStandardSeq.dom h m
  | some z => exact IsKlingenStandardSeq.dom h m

theorem scaleFrame_one (one : Bool) (ζ : PlacewiseMatrixTwo F) : scaleFrame one 1 ζ = ζ := by
  funext w
  ext i j
  rw [scaleFrame_apply]
  simp [scEnt]

theorem continuous_scaleFrame (one : Bool) (ζ : PlacewiseMatrixTwo F) : Continuous fun t : ℝ => scaleFrame one t ζ := by
  refine continuous_pi fun w => continuous_matrix fun i j => ?_
  simp only [scaleFrame_apply]
  have : ∀ i, Continuous fun t : ℝ => scEnt one t i := fun i => by
    unfold scEnt
    split_ifs
    · exact continuous_const
    · exact Complex.continuous_ofReal
  exact ((this i).mul continuous_const).mul (this j)

theorem detP_sc (one : Bool) {t : ℝ} (ht : t ≠ 0) : detProd (F := F) (fun _ => scMat one t) ≠ 0 := by
  unfold detProd
  refine Finset.prod_ne_zero_iff.2 fun _ _ => ?_
  rw [scMat, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => scEnt_ne_zero ht i

theorem wt_inl (one : Bool) (T : ℕ) (i : Fin 2) : (T : ℂ) ^ wtW one (Sum.inl i) = scEnt one T i := by
  simp only [wtW, scEnt]; split_ifs <;> simp

theorem wt_inr (one : Bool) (T : ℕ) (i : Fin 2) : (T : ℂ) ^ wtW one (Sum.inr i) = (scEnt one T i)⁻¹ := by
  simp only [wtW, scEnt]; split_ifs <;> simp

theorem lev_act (g : GL RankFourIndex F) (one : Bool) {T : ℕ} (hT : 0 < T) (ζ : PlacewiseMatrixTwo F) :
    actF (leviElement g one T) (actF g.val (standardFrame₂ ζ)) =
      changeFrame₃ (actF g.val (standardFrame₂ (scaleFrame one T ζ))) (fun _ => scMat one (T : ℝ)⁻¹) := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  funext w
  simp only [actF, changeFrame₃, leviElement]
  have e2 : (g⁻¹).val.map w.embedding * g.val.map w.embedding = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel]
    simp
  rw [Matrix.map_mul, Matrix.map_mul]
  have e3 : g.val.map w.embedding * (diagonal fun i => (T : F) ^ wtW one i).map w.embedding *
      (g⁻¹).val.map w.embedding * (g.val.map w.embedding * standardFrame₂ ζ w) =
      g.val.map w.embedding * ((diagonal fun i => (T : F) ^ wtW one i).map w.embedding * standardFrame₂ ζ w) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ _ (standardFrame₂ ζ w), e2, Matrix.one_mul]
  rw [e3, Matrix.mul_assoc]
  congr 1
  have e4 : (diagonal fun i => (T : F) ^ wtW one i).map w.embedding =
      diagonal fun i => (T : ℂ) ^ wtW one i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [e4, scMat]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, scEnt_inv]
  have hne := scEnt_ne_zero (one := one) hT' j
  rcases i with i | i
  · simp only [standardFrame₂, fromRows_apply_inl]
    rw [scaleFrame_apply, wt_inl]
    field_simp
  · simp only [standardFrame₂, fromRows_apply_inr]
    rw [wt_inr]
    by_cases h : i = j
    · subst h; simp
    · simp [h]

end Cex
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem bdd_seq {ι : Type} [Finite ι] (a : ι → ℕ → ℂ) (c : ι → ℂ) (h : ∀ i, Tendsto (a i) atTop (𝓝 (c i))) :
    ∃ R : ℝ, ∀ n i, ‖a i n‖ ≤ R := by
  have h1 : ∀ i, ∃ R : ℝ, ∀ n, ‖a i n‖ ≤ R := fun i => by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (h i))
    exact ⟨R, fun n => hR _ ⟨n, rfl⟩⟩
  choose R hR using h1
  obtain ⟨S, hS⟩ := (Set.finite_range R).bddAbove
  exact ⟨S, fun n i => (hR i n).trans (hS ⟨i, rfl⟩)⟩

theorem cpt_sub {ι B : Type} [Finite ι] [CommRing B] [Algebra ℂ B] (P : MvPolynomial ι ℂ →ₐ[ℂ] B)
    (hP : P.toRingHom.Finite) (x : ℕ → (B →ₐ[ℂ] ℂ)) (c : ι → ℂ)
    (h : ∀ i, Tendsto (fun n => x n (P (MvPolynomial.X i))) atTop (𝓝 (c i))) :
    ∃ (χ : B →ₐ[ℂ] ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ ∀ b, Tendsto (fun n => x (ν n) b) atTop (𝓝 (χ b)) := by
  obtain ⟨R, hR⟩ := bdd_seq (fun i n => x n (P (MvPolynomial.X i))) c h
  exact (tCpt ι B P hP).2.1 x R hR

def ratioPolyHom (x : BaseVarietyData F) : MvPolynomial (Fin x.M) ℂ →ₐ[ℂ] x.B := MvPolynomial.aeval (x.r x.i)

theorem ratioPolyHom_finite (x : BaseVarietyData F) : (ratioPolyHom x).toRingHom.Finite := x.good.fin x.i

theorem ratioPolyHom_X (x : BaseVarietyData F) (l : Fin x.M) : ratioPolyHom x (MvPolynomial.X l) = x.r x.i l := by
  unfold ratioPolyHom
  exact MvPolynomial.aeval_X (R := ℂ) (S₁ := x.B) _ _

def baseChartCharacter (x : BaseVarietyData F) (p : Sp ℂ ⟶ x.XC) (hp : p ≫ x.fC = 𝟙 _) (h : ⊤ ≤ p ⁻¹ᵁ x.U) : x.B →ₐ[ℂ] ℂ :=
  UnitarySimilitudeShimura.AutomorphicAmpleness.evA (f := x.fC) ⟨p, hp⟩ x.U h

theorem baseChartCharacter_apply (x : BaseVarietyData F) (p : Sp ℂ ⟶ x.XC) (hp : p ≫ x.fC = 𝟙 _) (h : ⊤ ≤ p ⁻¹ᵁ x.U) (b : x.B) :
    baseChartCharacter x p hp h b = evalAt p x.U h b := rfl

def correspondenceChartCharacter {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedCorrespondenceData x c) (p : Sp ℂ ⟶ y.y.Y) (hp : p ≫ y.y.g = 𝟙 _)
    (h : ⊤ ≤ p ⁻¹ᵁ y.U₁) : y.B →ₐ[ℂ] ℂ :=
  UnitarySimilitudeShimura.AutomorphicAmpleness.evA (f := y.y.g) ⟨p, hp⟩ y.U₁ h

theorem correspondenceChartCharacter_apply {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedCorrespondenceData x c) (p : Sp ℂ ⟶ y.y.Y) (hp : p ≫ y.y.g = 𝟙 _)
    (h : ⊤ ≤ p ⁻¹ᵁ y.U₁) (b : y.B) : correspondenceChartCharacter y p hp h b = evalAt p y.U₁ h b := rfl

section X
variable (x : BaseVarietyData F) [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem rat_val (hS : SectionsOfCocyclePowers) (l : Fin x.M) (j : x.u.J) {Z : Frame₃ F} (hZ : IsNeg Z) :
    (⊤ ≤ x.u.π j Z ⁻¹ᵁ x.U ↔ x.φ x.i j Z ≠ 0) ∧
      ∀ h : ⊤ ≤ x.u.π j Z ⁻¹ᵁ x.U, evalAt _ _ h (x.r x.i l) * x.φ x.i j Z = x.φ l j Z := by
  have := rep_rat x.u hS (x.fam.sec x.i) (x.fam.rep x.i) (e := 1) (t := x.s l) (τ := x.φ l)
    (by simpa using x.fam.rep l) (x.good.rat x.i l) j hZ
  simpa using this

theorem neg_fr (hN : StandardSequenceProperties) {g : GL RankFourIndex F} (hg : IsUni g) {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) :
    IsNeg (actF g.val (standardFrame₂ ζ)) := (hN F).1 ζ hζ g hg

theorem exists_boundary_values_ne_zero (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (j : x.u.J) {g : GL RankFourIndex F} (hg : IsUni g) {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F}
    (hζ : IsStandardSeq ζ δ) (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ x.U) (c : Fin x.M → ℂ)
    (hc : ∀ l, Tendsto (fun m => evalAt _ _ (h m) (x.r x.i l)) atTop (𝓝 (c l))) :
    ∃ v : Fin x.M → ℂ, (∀ l ζ', IsStandardSeq ζ' δ → Tendsto (fun m => x.φ l j (actF g.val (standardFrame₂ (ζ' m)))) atTop (𝓝 (v l))) ∧
      v x.i ≠ 0 := by
  have h1 := fun l => (x.fam.fam j).bv l g hg
  choose v _ hv using h1
  refine ⟨fun l => v l δ, fun l ζ' h' => hv l ζ' δ h', fun h0 => ?_⟩
  obtain ⟨l, hl⟩ := (x.fam.fam j).boundary₂ g hg ζ δ hζ
  apply hl
  have e : ∀ m, x.φ l j (actF g.val (standardFrame₂ (ζ m))) =
      evalAt _ _ (h m) (x.r x.i l) * x.φ x.i j (actF g.val (standardFrame₂ (ζ m))) := fun m =>
    ((rat_val x hS l j (neg_fr hN hg (std_dom hζ m))).2 (h m)).symm
  have := (hc l).mul (hv x.i ζ δ hζ)
  simp only [← e] at this
  simpa [show v x.i δ = 0 from h0] using this

end X
end Cex
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def ttPath (T : ℕ) (τ : ℝ) : ℝ := 1 + max 0 (min 1 τ) * ((T : ℝ) - 1)

theorem continuous_ttPath (T : ℕ) : Continuous (ttPath T) := by
  unfold ttPath
  fun_prop

theorem ttPath_zero (T : ℕ) : ttPath T 0 = 1 := by simp [ttPath]
theorem ttPath_one {T : ℕ} : ttPath T 1 = T := by simp [ttPath]
theorem one_le_ttPath_and_le {T : ℕ} (hT : 0 < T) (τ : ℝ) : 1 ≤ ttPath T τ ∧ ttPath T τ ≤ T := by
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : 0 ≤ max 0 (min 1 τ) := le_max_left _ _
  have h3 : max 0 (min 1 τ) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold ttPath
  constructor <;> nlinarith

section X
variable (x : BaseVarietyData F) [IsQuasiCompactSeparated x.XC] [SmoothOfRelativeDimension (domainDim F) x.fC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem unif_ne {T : ℕ} (j : x.u.J) {g : GL RankFourIndex F} {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (hζ : IsStandardSeq ζ δ) {v : ℂ}
    (hv : ∀ ζ', IsStandardSeq ζ' δ → Tendsto (fun m => x.φ x.i j (actF g.val (standardFrame₂ (ζ' m)))) atTop (𝓝 v)) (hv0 : v ≠ 0) :
    ∃ N, ∀ n, N ≤ n → ∀ t : ℝ, 1 ≤ t → t ≤ T → x.φ x.i j (actF g.val (standardFrame₂ (scaleFrame δ.isSome t (ζ n)))) ≠ 0 := by
  by_contra hc
  push Not at hc
  have freq : ∃ᶠ n in atTop, ∃ t : ℝ, 1 ≤ t ∧ t ≤ T ∧ x.φ x.i j (actF g.val (standardFrame₂ (scaleFrame δ.isSome t (ζ n)))) = 0 :=
    frequently_atTop.2 fun N => by
      obtain ⟨n, h1, t, h2, h3, h4⟩ := hc N
      exact ⟨n, h1, t, h2, h3, h4⟩
  obtain ⟨ν, hν, hP⟩ := extraction_of_frequently_atTop freq
  choose t h1 h2 h3 using hP
  have := hv _ (isStandardSeq_scaleFrame (std_comp hζ hν) (t := t) one_pos fun m => ⟨h1 m, h2 m⟩)
  simp only [h3] at this
  exact hv0 (tendsto_nhds_unique this tendsto_const_nhds)

theorem path_lim (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hA : UniformisationContinuousOpen) {T : ℕ} (hT : 0 < T) (j : x.u.J) {g : GL RankFourIndex F} (hg : IsUni g)
    {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (hζ : IsStandardSeq ζ δ) (χ : x.B →ₐ[ℂ] ℂ)
    (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ x.U)
    (hlim : ∀ t : x.B, Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))) :
    ∃ (ν : ℕ → ℕ) (h' : ∀ n, ⊤ ≤ x.u.π j (actF g.val (standardFrame₂ (scaleFrame δ.isSome T (ζ (ν n))))) ⁻¹ᵁ x.U), StrictMono ν ∧
      ∀ t : x.B, Tendsto (fun n => evalAt _ _ (h' n) t) atTop (𝓝 (χ t)) := by
  obtain ⟨v, hv, hv0⟩ := exists_boundary_values_ne_zero x hN hS j hg hζ h (fun l => χ (x.r x.i l)) (fun l => hlim _)
  obtain ⟨N, hNn⟩ := unif_ne x j hζ (hv x.i) hv0
  have hneg : ∀ n t, 1 ≤ t → IsNeg (actF g.val (standardFrame₂ (scaleFrame δ.isSome t (ζ n)))) := fun n t ht =>
    neg_fr hN hg (inDom_scaleFrame (std_dom hζ n) _ (by linarith [ht] : (0 : ℝ) < t).ne')
  have hneg' : ∀ n τ, IsNeg (actF g.val (standardFrame₂ (scaleFrame δ.isSome (ttPath T τ) (ζ n)))) := fun n τ =>
    hneg n _ (one_le_ttPath_and_le hT τ).1
  have hin : ∀ n τ, ⊤ ≤ x.u.π j (actF g.val (standardFrame₂ (scaleFrame δ.isSome (ttPath T τ) (ζ (n + N))))) ⁻¹ᵁ x.U := fun n τ =>
    (rat_val x hS x.i j (hneg' _ τ)).1.2 (hNn _ (Nat.le_add_left _ _) _ (one_le_ttPath_and_le hT τ).1 (one_le_ttPath_and_le hT τ).2)
  let xx : ℕ → ℝ → (x.B →ₐ[ℂ] ℂ) := fun n τ => baseChartCharacter x _ (x.u.ovr j _ (hneg' _ τ)) (hin n τ)
  have hcont : ∀ n b, Continuous fun τ => xx n τ b := fun n b => by
    refine continuous_iff_seqContinuous.2 fun τs τ₀ hτ => ?_
    have hZ : Tendsto (fun m => actF g.val (standardFrame₂ (scaleFrame δ.isSome (ttPath T (τs m)) (ζ (n + N))))) atTop
        (𝓝 (actF g.val (standardFrame₂ (scaleFrame δ.isSome (ttPath T τ₀) (ζ (n + N)))))) :=
      ((BoundaryCharacterLemmas.cont_frame g.val).comp ((continuous_scaleFrame _ _).comp (continuous_ttPath T))).continuousAt.tendsto.comp hτ
    exact ((hA F x.X x.XC x.fC x.ω x.b x.u).1 j _ _ x.U (hin n τ₀) (fun m => hneg' _ _) (hneg' _ _) hZ).2
      (fun m => hin n (τs m)) b
  have hr : ∀ (μ : ℕ → ℕ) (_ : StrictMono μ) (τs : ℕ → ℝ) (l : Fin x.M),
      Tendsto (fun n => xx (μ n) (τs n) (ratioPolyHom x (MvPolynomial.X l))) atTop (𝓝 (v l / v x.i)) := by
    intro μ hμ τs l
    have hs : IsStandardSeq (fun m => scaleFrame δ.isSome (ttPath T (τs m)) (ζ (μ m + N))) δ :=
      isStandardSeq_scaleFrame (std_comp hζ (ν := fun m => μ m + N) fun a b hab => Nat.add_lt_add_right (hμ hab) N) one_pos
        (b := T) fun m => one_le_ttPath_and_le hT _
    refine ((hv l _ hs).div (hv x.i _ hs) hv0).congr fun n => ?_
    have e := (rat_val x hS l j (hneg' (μ n + N) (τs n))).2 (hin _ _)
    have e0 := hNn (μ n + N) (Nat.le_add_left _ _) _ (one_le_ttPath_and_le hT (τs n)).1 (one_le_ttPath_and_le hT (τs n)).2
    have e' : xx (μ n) (τs n) (ratioPolyHom x (MvPolynomial.X l)) = evalAt _ x.U (hin (μ n) (τs n)) (x.r x.i l) := by
      rw [ratioPolyHom_X]; rfl
    rw [e', Pi.div_apply, ← e, mul_div_assoc, div_self e0, mul_one]
  obtain ⟨χ₁, ν, hν, hχ₁⟩ := cpt_sub (ratioPolyHom x) (ratioPolyHom_finite x) (fun n => xx n 1) _ (hr id strictMono_id fun _ => 1)
  have h0 : ∀ b : x.B, Tendsto (fun n => xx (ν n) 0 b) atTop (𝓝 (χ b)) := fun b => by
    have hmono : Tendsto (fun n => ν n + N) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hν.tendsto_atTop
    refine ((hlim b).comp hmono).congr fun n => ?_
    refine BoundaryCharacterLemmas.evalAt_congr ?_ _ _ _
    simp only [ttPath_zero, scaleFrame_one]
  have e : χ = χ₁ := (tCpt _ _ (ratioPolyHom x) (ratioPolyHom_finite x)).2.2.1 (fun n => xx (ν n)) (fun l => v l / v x.i) χ χ₁
    (fun n b => (hcont _ b).continuousOn) (fun t _ l => hr ν hν t l) h0 hχ₁
  subst e
  have hin' : ∀ n, ⊤ ≤ x.u.π j (actF g.val (standardFrame₂ (scaleFrame δ.isSome T (ζ (ν n + N))))) ⁻¹ᵁ x.U := fun n => by
    have := hin (ν n) 1
    rwa [ttPath_one] at this
  refine ⟨fun n => ν n + N, hin', fun a b hab => Nat.add_lt_add_right (hν hab) N, fun t => ?_⟩
  refine (hχ₁ t).congr fun n => ?_
  refine BoundaryCharacterLemmas.evalAt_congr ?_ _ _ _
  simp only [ttPath_one]

theorem path_lim' (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hA : UniformisationContinuousOpen) {T : ℕ} (hT : 0 < T) (j : x.u.J) {g : GL RankFourIndex F} (hg : IsUni g)
    {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (hζ : IsStandardSeq ζ δ) {one : Bool} (ho : δ.isSome = one) (χ : x.B →ₐ[ℂ] ℂ)
    (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ x.U)
    (hlim : ∀ t : x.B, Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))) :
    ∃ (ν : ℕ → ℕ) (h' : ∀ n, ⊤ ≤ x.u.π j (actF g.val (standardFrame₂ (scaleFrame one T (ζ (ν n))))) ⁻¹ᵁ x.U), StrictMono ν ∧
      ∀ t : x.B, Tendsto (fun n => evalAt _ _ (h' n) t) atTop (𝓝 (χ t)) := by
  subst ho
  exact path_lim x hN hS hA hT j hg hζ χ h hlim

end X
end Cex
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem stab_of_le (W : Submodule F (RankFourIndex → F)) (e : GL RankFourIndex F) (h : W.map e.val.mulVecLin ≤ W) (v : RankFourIndex → F) :
    e.val *ᵥ v ∈ W ↔ v ∈ W := by
  have hinj : Function.Injective e.val.mulVecLin := fun a b hab => by
    have := congrArg (fun z => (e⁻¹).val *ᵥ z) hab
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have e1 : W.map e.val.mulVecLin = W :=
    Submodule.eq_of_le_of_finrank_eq h (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
  constructor
  · intro hv
    rw [← e1] at hv
    obtain ⟨a, ha, hav⟩ := hv
    rwa [← hinj hav]
  · intro hv
    exact h ⟨v, hv, rfl⟩

theorem cuspSubspace_mul₂ (γ g : GL RankFourIndex F) (one : Bool) : cuspSubspace₂ (γ * g) one = (cuspSubspace₂ g one).map γ.val.mulVecLin := by
  simp only [cuspSubspace₂, Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp]

theorem act_mul (γ g : GL RankFourIndex F) (Z : Frame₃ F) : actF (γ * g).val Z = actF γ.val (actF g.val Z) := by
  funext w
  simp [actF, Matrix.map_mul, Matrix.mul_assoc]

section Y
variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedCorrespondenceData x c)

theorem up_in (m : y.u'.J) {Z : Frame₃ F} (hZ : IsNeg Z) : ⊤ ≤ y.u'.π m Z ⁻¹ᵁ y.U₁ ↔ ⊤ ≤ x.u.π (y.ι m) Z ⁻¹ᵁ x.U := by
  show ⊤ ≤ y.u'.π m Z ⁻¹ᵁ (y.y.q₁ ⁻¹ᵁ x.U) ↔ _
  rw [← Scheme.Hom.comp_preimage, y.π₁ m Z hZ]

theorem pull_val (m : y.u'.J) {Z : Frame₃ F} (hZ : IsNeg Z) (h : ⊤ ≤ y.u'.π m Z ⁻¹ᵁ y.U₁)
    (h' : ⊤ ≤ x.u.π (y.ι m) Z ⁻¹ᵁ x.U) (b : x.B) : evalAt _ y.U₁ h (y.pull b) = evalAt _ x.U h' b := by
  have h2 : ⊤ ≤ (y.u'.π m Z ≫ y.y.q₁) ⁻¹ᵁ x.U := by rwa [y.π₁ m Z hZ]
  have e1 := UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp (y.u'.π m Z) y.y.q₁ (U := x.U) (V := y.U₁) le_rfl h h2 b
  exact e1.symm.trans (BoundaryCharacterLemmas.evalAt_congr (y.π₁ m Z hZ) h2 h' b)

theorem sig_val (δ : c.Δ) (p : Sp ℂ ⟶ y.y.Y) (h : ⊤ ≤ p ⁻¹ᵁ y.U₁) (h' : ⊤ ≤ (p ≫ y.y.σ δ) ⁻¹ᵁ y.U₁)
    (b : Γ(y.y.Y, y.U₁)) : evalAt p y.U₁ h (y.sig δ b) = evalAt (p ≫ y.y.σ δ) y.U₁ h' b :=
  (UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp p (y.y.σ δ) _ h h' b).symm

theorem sig_in (δ : c.Δ) (p : Sp ℂ ⟶ y.y.Y) (h : ⊤ ≤ p ⁻¹ᵁ y.U₁) : ⊤ ≤ (p ≫ y.y.σ δ) ⁻¹ᵁ y.U₁ := by
  have : (p ≫ y.y.σ δ) ⁻¹ᵁ y.U₁ = p ⁻¹ᵁ y.U₁ := by
    show (p ≫ y.y.σ δ) ⁻¹ᵁ (y.y.q₁ ⁻¹ᵁ x.U) = p ⁻¹ᵁ (y.y.q₁ ⁻¹ᵁ x.U)
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, Category.assoc, y.y.σq]
  rwa [this]

theorem pull_comp_ratioPolyHom_finite (hF : AdaptedPullbackIsFinite) : (y.pull.comp (ratioPolyHom x)).toRingHom.Finite :=
  RingHom.Finite.comp (hF F x l c y) (ratioPolyHom_finite x)

theorem d_ex (hF : AdaptedPullbackIsFinite) {ζ : ℕ → PlacewiseMatrixTwo F} (hneg : ∀ m, IsNeg (actF y.g.val (standardFrame₂ (ζ m)))) (χ : x.B →ₐ[ℂ] ℂ)
    (h : ∀ m, ⊤ ≤ x.u.π (y.ι y.j') (actF y.g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ x.U)
    (hlim : ∀ t : x.B, Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t)))
    (h' : ∀ m, ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ y.U₁) :
    ∃ (d : y.B →ₐ[ℂ] ℂ) (ν : ℕ → ℕ), StrictMono ν ∧
      ∀ b : y.B, Tendsto (fun n => evalAt _ y.U₁ (h' (ν n)) b) atTop (𝓝 (d b)) := by
  refine cpt_sub (y.pull.comp (ratioPolyHom x)) (pull_comp_ratioPolyHom_finite y hF)
    (fun n => correspondenceChartCharacter y _ (y.u'.ovr y.j' _ (hneg n)) (h' n)) (fun i => χ (ratioPolyHom x (MvPolynomial.X i))) fun i => ?_
  refine (hlim _).congr fun n => ?_
  exact (pull_val y y.j' (hneg n) (h' n) (h n) _).symm

end Y
end Cex
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem uni_mul {a b : GL RankFourIndex F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  unfold IsUni at *
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc _ = (b.val.map (cmConj F))ᵀ * ((a.val.map (cmConj F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha, hb]

variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

structure RefinedBoundarySequence₂ (y : AdaptedCorrespondenceData x c) (ζ : ℕ → PlacewiseMatrixTwo F) (δ : BoundaryDatum F) (χ : x.B →ₐ[ℂ] ℂ) (d : y.B →ₐ[ℂ] ℂ) : Prop where
  std : IsStandardSeq ζ δ
  one : δ.isSome = y.one
  neg : ∀ m, IsNeg (actF y.g.val (standardFrame₂ (ζ m)))
  h : ∀ m, ⊤ ≤ x.u.π (y.ι y.j') (actF y.g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ x.U
  lim : ∀ t : x.B, Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))
  hy : ∀ m, ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ y.U₁
  dl : ∀ b : y.B, Tendsto (fun n => evalAt _ y.U₁ (hy n) b) atTop (𝓝 (d b))
  h₂ : ∀ n, ⊤ ≤ x.u.π (y.ι y.j') (actF y.g.val (standardFrame₂ (scaleFrame y.one y.T (ζ n)))) ⁻¹ᵁ x.U
  lim₂ : ∀ t : x.B, Tendsto (fun n => evalAt _ _ (h₂ n) t) atTop (𝓝 (χ t))

variable {y : AdaptedCorrespondenceData x c} {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} {χ : x.B →ₐ[ℂ] ℂ} {d : y.B →ₐ[ℂ] ℂ}

theorem RefinedBoundarySequence₂.comp_pull (s : RefinedBoundarySequence₂ y ζ δ χ d) : d.comp y.pull = χ := by
  refine AlgHom.ext fun b => tendsto_nhds_unique (s.dl (y.pull b)) ((s.lim b).congr fun n => ?_)
  exact (pull_val y y.j' (s.neg n) (s.hy n) (s.h n) b).symm

variable [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem RefinedBoundarySequence₂.exists_boundary_values (s : RefinedBoundarySequence₂ y ζ δ χ d) (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) :
    ∃ v : Fin x.M → ℂ, (∀ l ζ', IsStandardSeq ζ' δ →
      Tendsto (fun m => x.φ l (y.ι y.j') (actF y.g.val (standardFrame₂ (ζ' m)))) atTop (𝓝 (v l))) ∧ v x.i ≠ 0 :=
  exists_boundary_values_ne_zero x hN hS _ y.uni s.std s.h (fun l => χ (x.r x.i l)) fun _ => s.lim _

theorem RefinedBoundarySequence₂.lev_tend (s : RefinedBoundarySequence₂ y ζ δ χ d) (hN : StandardSequenceProperties) {v : ℂ}
    (hv : ∀ ζ', IsStandardSeq ζ' δ → Tendsto (fun m => x.φ x.i (y.ι y.j') (actF y.g.val (standardFrame₂ (ζ' m)))) atTop (𝓝 v)) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun n => x.φ x.i (y.ι y.j') (actF y.lev (actF y.g.val (standardFrame₂ (ζ n))))) atTop (𝓝 (C * v)) := by
  have hT : ((y.T : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast y.ParameterPos.ne')
  have hT0 : (y.T : ℝ) ≠ 0 := by exact_mod_cast y.ParameterPos.ne'
  have hT1 : (0 : ℝ) < y.T := by exact_mod_cast y.ParameterPos
  have hd := detP_sc (F := F) y.one hT
  have hs : IsStandardSeq (fun m => scaleFrame y.one y.T (ζ m)) δ := by
    have := isStandardSeq_scaleFrame s.std (t := fun _ => (y.T : ℝ)) hT1 (b := y.T) fun _ => ⟨le_rfl, le_rfl⟩
    rwa [s.one] at this
  refine ⟨(detProd (F := F) (fun _ => scMat y.one (y.T : ℝ)⁻¹) ^ (2 * x.k))⁻¹, inv_ne_zero (pow_ne_zero _ hd), ?_⟩
  refine ((hv _ hs).const_mul _).congr fun n => ?_
  rw [lev_act y.g y.one y.ParameterPos (ζ n)]
  have hneg : IsNeg (actF y.g.val (standardFrame₂ (scaleFrame y.one y.T (ζ n)))) :=
    neg_fr hN y.uni (inDom_scaleFrame (std_dom s.std n) _ hT0)
  have e := ((x.fam.fam (y.ι y.j')).mf x.i).hom _ _ hneg hd
  rw [← e, inv_mul_cancel_left₀ (pow_ne_zero _ hd)]

theorem RefinedBoundarySequence₂.w_ne (s : RefinedBoundarySequence₂ y ζ δ χ d) (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) {w : Γ(y.y.Y, y.U₁)} (hw : y.IsSectionRatio₄ w) : d w ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := s.exists_boundary_values hN hS
  obtain ⟨C, hC, ht⟩ := s.lev_tend hN (hv x.i)
  have t1 := ((tendsto_const_nhds (x := y.κ ^ (x.k * 1))).mul (s.dl w)).mul ((hv x.i _ s.std).pow 1)
  have t2 := t1.congr fun n => hw.2.1 _ (s.hy n) (s.neg n)
  have := tendsto_nhds_unique t2 ht
  intro h0
  rw [h0] at this
  simp only [mul_zero, zero_mul] at this
  exact mul_ne_zero hC hv0 this.symm

theorem RefinedBoundarySequence₂.beta_ex (s : RefinedBoundarySequence₂ y ζ δ χ d) (hE : EisensteinSeriesBoundaryValues) (hZ : ExistsAdaptedSeries) (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hFn : AdaptedFunctionsExist₂) :
    ∃ (L : Matrix RankFourIndex (Fin 2) F) (m : ℕ) (β : Γ(y.y.Y, y.U₁)), y.IsSeriesQuotientExtended L m β ∧ d β ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := s.exists_boundary_values hN hS
  obtain ⟨L, k₀, hL, hrad, hk⟩ := hZ F (y.u'.Γ y.j') _ _ (y.u'.ari y.j') y.g y.uni ζ δ s.std
  have hkpos := x.fam.pos
  have hwt : IsWt (2 * x.k * (k₀ + 13)) := ⟨by simp, by nlinarith⟩
  have hk₀ : k₀ ≤ 2 * x.k * (k₀ + 13) := by nlinarith
  rw [s.one] at hrad
  obtain ⟨_, _, _, hB⟩ := hFn F x l c y
  obtain ⟨β, hβ⟩ := hB L (k₀ + 13) hL hrad hwt
  refine ⟨L, k₀ + 13, β, hβ, fun h0 => ?_⟩
  obtain ⟨_, _, hbv, _⟩ := hE F x.sieg _ _ _ L _ (y.u'.ari y.j') hL hwt
  obtain ⟨e, _, he⟩ := hbv y.g y.uni
  have t1 := he ζ δ s.std
  have t2 := (s.dl β).mul ((hv x.i _ s.std).pow (k₀ + 13))
  have t3 := t2.congr fun n => (hβ.2.2.2 y.j' _ (s.hy n) (s.neg n)).trans (if_pos rfl)
  have e0 := tendsto_nhds_unique t3 t1
  rw [h0, zero_mul] at e0
  exact hk _ hk₀ hwt (e0 ▸ t1)

end Cex
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}
variable {y : AdaptedCorrespondenceData x c} {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} {χ : x.B →ₐ[ℂ] ℂ} {d : y.B →ₐ[ℂ] ℂ}

section sig
variable [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem RefinedBoundarySequence₂.sig_zero (s : RefinedBoundarySequence₂ y ζ δ χ d) (hE : EisensteinSeriesBoundaryValues) (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) {L : Matrix RankFourIndex (Fin 2) F} {m : ℕ}
    {β : Γ(y.y.Y, y.U₁)} (hβ : y.IsSeriesQuotientExtended L m β) (σ : c.Δ) (hσ : σ ∉ c.Δ') : d (y.sig σ β) = 0 := by
  obtain ⟨v, hv, hv0⟩ := s.exists_boundary_values hN hS
  refine tendsto_nhds_unique (s.dl (y.sig σ β)) ?_
  rcases y.gal σ with ⟨m', hm, γ, hγ, hπ⟩ | ⟨γ, hγ, hπ, hd⟩
  · refine tendsto_const_nhds.congr fun n => ?_
    have hneg := (hN F).2.1 _ γ hγ (s.neg n)
    have i1 := sig_in y σ _ (s.hy n)
    have i2 : ⊤ ≤ y.u'.π m' (actF γ.val (actF y.g.val (standardFrame₂ (ζ n)))) ⁻¹ᵁ y.U₁ := by rwa [hπ _ (s.neg n)] at i1
    rw [sig_val y σ _ (s.hy n) i1, BoundaryCharacterLemmas.evalAt_congr (hπ _ (s.neg n)) i1 i2]
    have e := hβ.2.2.2 m' _ i2 hneg
    rw [if_neg hm] at e
    have e0 := (rat_val x hS x.i (y.ι m') hneg).1.1 ((up_in y m' hneg).1 i2)
    exact ((mul_eq_zero.1 e).resolve_right (pow_ne_zero _ e0)).symm
  · have huni : IsUni γ := (x.u.ari _).uni γ hγ
    have ht0 : Tendsto (fun n => poincareEisenstein (y.u'.Γ y.j') L (2 * x.k * m) (actF (γ * y.g).val (standardFrame₂ (ζ n)))) atTop (𝓝 0) := by
      by_contra hc
      obtain ⟨_, _, _, hl⟩ := hE F x.sieg _ _ _ L _ (y.u'.ari y.j') hβ.1 hβ.2.2.1
      obtain ⟨γ', hγ', hle⟩ := hl (γ * y.g) (uni_mul huni y.uni) ζ δ s.std hc
      apply hσ
      apply hd
      refine ⟨γ', hγ', fun v => stab_of_le _ (γ' * γ) ?_ v⟩
      rw [hβ.2.1, s.one, cuspSubspace_mul₂, ← Submodule.map_comp] at hle
      rwa [Units.val_mul, Matrix.mulVecLin_mul]
    have t1 := ht0.div ((hv x.i _ s.std).pow m) (pow_ne_zero _ hv0)
    rw [zero_div] at t1
    refine t1.congr fun n => ?_
    have hneg := (hN F).2.1 _ γ huni (s.neg n)
    have i1 := sig_in y σ _ (s.hy n)
    have i2 : ⊤ ≤ y.u'.π y.j' (actF γ.val (actF y.g.val (standardFrame₂ (ζ n)))) ⁻¹ᵁ y.U₁ := by rwa [hπ _ (s.neg n)] at i1
    have e := (hβ.2.2.2 y.j' _ i2 hneg).trans (if_pos rfl)
    rw [((x.fam.fam (y.ι y.j')).mf x.i).inv γ hγ _ (s.neg n)] at e
    have e0 := (rat_val x hS x.i (y.ι y.j') (s.neg n)).1.1 (s.h n)
    rw [sig_val y σ _ (s.hy n) i1, BoundaryCharacterLemmas.evalAt_congr (hπ _ (s.neg n)) i1 i2, Pi.div_apply]
    show poincareEisenstein _ L _ (actF (γ * y.g).val (standardFrame₂ (ζ n))) / _ = _
    rw [act_mul, ← e, mul_div_assoc, div_self (pow_ne_zero _ e0), mul_one]

end sig

theorem RefinedBoundarySequence₂.q₂_pt (s : RefinedBoundarySequence₂ y ζ δ χ d) (hN : StandardSequenceProperties) (n : ℕ) :
    y.u'.π y.j' (actF y.g.val (standardFrame₂ (ζ n))) ≫ y.y.q₂ =
      x.u.π (y.ι y.j') (actF y.g.val (standardFrame₂ (scaleFrame y.one y.T (ζ n)))) := by
  have hT : ((y.T : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast y.ParameterPos.ne')
  have hT0 : (y.T : ℝ) ≠ 0 := by exact_mod_cast y.ParameterPos.ne'
  have hW : IsNeg (actF y.g.val (standardFrame₂ (scaleFrame y.one y.T (ζ n)))) :=
    neg_fr hN y.uni (inDom_scaleFrame (std_dom s.std n) _ hT0)
  have e := lev_act y.g y.one y.ParameterPos (ζ n)
  have hZ : IsNeg (actF (leviElement y.g y.one y.T) (actF y.g.val (standardFrame₂ (ζ n)))) := by
    rw [e]; exact (hN F).2.2.1 _ _ (detP_sc y.one hT) hW
  rw [y.π₂ _ (s.neg n)]
  refine (BoundaryCharacterLemmas.pi_frame x.u hZ hW (one_mem _) (detP_sc y.one hT) ?_).symm
  rw [← e]
  funext w
  simp [actF]

theorem RefinedBoundarySequence₂.last (s : RefinedBoundarySequence₂ y ζ δ χ d) (hN : StandardSequenceProperties) (hP : CharactersAndPoints) [IsQuasiCompactSeparated y.y.Y] [LocallyOfFiniteType y.y.g]
    {w : Γ(y.y.Y, y.U₁)} (hw : y.IsSectionRatio₄ w) (hwd : d w ≠ 0) (d' : Γ(y.y.Y, y.U₁ ⊓ y.U₂) →+* ℂ)
    (hd' : ∀ t : Γ(y.y.Y, y.U₁), d' (restrictSection₂ inf_le_left t) = d t) (t : Γ(x.XC, x.U)) :
    d' (y.y.q₂.appLE x.U _ inf_le_right t) = χ t := by
  obtain ⟨_, hx, _⟩ := (hP y.y.Y y.y.g y.U₁).2.2.1 w (y.U₁ ⊓ y.U₂) inf_le_left hw.1
  obtain ⟨N, x', e⟩ := hx (y.y.q₂.appLE x.U _ inf_le_right t)
  have a1 : d x' = d w ^ N * d' (y.y.q₂.appLE x.U _ inf_le_right t) := by
    rw [← hd' x', e, map_mul, map_pow, hd' w]
  have hval : ∀ n, evalAt _ y.U₁ (s.hy n) x' = evalAt _ y.U₁ (s.hy n) w ^ N * evalAt _ _ (s.h₂ n) t := fun n => by
    have h3 : ⊤ ≤ (y.u'.π y.j' (actF y.g.val (standardFrame₂ (ζ n))) ≫ y.y.q₂) ⁻¹ᵁ x.U := by
      rw [s.q₂_pt hN n]; exact s.h₂ n
    have i2 : ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame₂ (ζ n))) ⁻¹ᵁ y.U₂ := by
      show ⊤ ≤ _ ⁻¹ᵁ (y.y.q₂ ⁻¹ᵁ x.U)
      rwa [← Scheme.Hom.comp_preimage]
    have i12 : ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame₂ (ζ n))) ⁻¹ᵁ (y.U₁ ⊓ y.U₂) := fun p hp => ⟨s.hy n hp, i2 hp⟩
    have v1 := UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res _ (inf_le_left : y.U₁ ⊓ y.U₂ ≤ y.U₁) i12 (s.hy n) x'
    have v2 := UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res _ (inf_le_left : y.U₁ ⊓ y.U₂ ≤ y.U₁) i12 (s.hy n) w
    have v3 := (UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp _ y.y.q₂ (U := x.U) (V := y.U₁ ⊓ y.U₂) inf_le_right i12 h3 t).symm.trans
      (BoundaryCharacterLemmas.evalAt_congr (s.q₂_pt hN n) h3 (s.h₂ n) t)
    rw [← v1, ← v2, ← v3, ← UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_pow, ← UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul]
    exact congrArg _ e
  have a2 := tendsto_nhds_unique (s.dl x') (((s.dl w).pow N).mul (s.lim₂ t) |>.congr fun n => (hval n).symm)
  exact mul_left_cancel₀ (pow_ne_zero N hwd) (a1.symm.trans a2)

end Cex

open Cex in
theorem boundaryPointEstimates_of_properties : EisensteinSeriesBoundaryValues → ExistsAdaptedSeries → StandardSequenceProperties → UniformisationContinuousOpen → CharactersAndPoints → SectionsOfCocyclePowers → BaseVarietyProperties₂ → AdaptedPullbackIsFinite → AdaptedFunctionsExist₂ → BoundaryPointEstimates := by
  intro hE hZ hN hA hP hS hI hF hFn F _ _ _ x l c y ζ δ χ h w hζ hone hlim hw
  obtain ⟨⟨i1, i2, i3, i4, _⟩, hY⟩ := hI F x
  obtain ⟨j1, j2, _⟩ := hY l c y
  have := i1
  have := i2
  have := i3
  have := i4
  have := j1
  have hs' : Smooth y.y.g := j2.smooth
  have hlft : LocallyOfFiniteType y.y.g := inferInstance
  obtain ⟨ν, h2, hν, hl2⟩ := path_lim' x hN hS hA y.ParameterPos (y.ι y.j') y.uni hζ hone χ h hlim
  have hneg : ∀ m, IsNeg (actF y.g.val (standardFrame₂ (ζ m))) := fun m => neg_fr hN y.uni (std_dom hζ m)
  have hy1 : ∀ m, ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame₂ (ζ (ν m)))) ⁻¹ᵁ y.U₁ := fun m =>
    (up_in y _ (hneg _)).2 (h _)
  obtain ⟨d, ν₂, hν₂, hd⟩ := d_ex y hF (fun m => hneg (ν m)) χ (fun m => h (ν m))
    (fun t => (hlim t).comp hν.tendsto_atTop) hy1
  have s : RefinedBoundarySequence₂ y (fun m => ζ (ν (ν₂ m))) δ χ d :=
    { std := std_comp (std_comp hζ hν) hν₂
      one := hone
      neg := fun m => hneg _
      h := fun m => h _
      lim := fun t => (hlim t).comp (hν.comp hν₂).tendsto_atTop
      hy := fun m => hy1 _
      dl := hd
      h₂ := fun n => h2 (ν₂ n)
      lim₂ := fun t => (hl2 t).comp hν₂.tendsto_atTop }
  have hwd := s.w_ne hN hS hw
  obtain ⟨L, m, β, hβ, hβd⟩ := s.beta_ex hE hZ hN hS hFn
  refine ⟨d, L, m, β, s.comp_pull, hwd, hβ, hβd, fun σ hσ => ⟨β, fun h0 => hβd ?_⟩,
    fun d' hd' t => s.last hN hP hw hwd d' hd' t⟩
  have e : d (show Γ(y.y.Y, y.U₁) from y.sig σ β - β) = d (y.sig σ β) - d β := map_sub d _ _
  rw [e, s.sig_zero hE hN hS hβ σ hσ, zero_sub] at h0
  simpa using h0
end UniformisedCompactification
end
end
