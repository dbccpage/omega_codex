import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.KFiniteCuspForms
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.IrreducibleSubquotients
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.PadicHodgeTheory
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.ExponentBound
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.StandardCharacter
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HarishChandraXi.HaarMeasures
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.Main
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.RestrictedProductFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.PureTensorIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Gl
open SymplecticTransfer LocalHarmonicAnalysis
open ContinuousLinearMap (adjoint)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
abbrev SmoothVectors₂ (E : URep G) := OpenFixedVectors (ur E) (MonoidHom.id G)
abbrev SR (E : URep G) := SmoothVectorRep (ur E) (MonoidHom.id G)
theorem sr_smooth (E : URep G) : Smooth (SR E) :=
  smooth_iff.2 fun x => Eventually.mono x.2 fun _ h => Subtype.ext h
theorem kf_iff (lg : HasCompactOpenSubgroupBasis G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (E : URep G) (u : E.E) :
    E.IsKFiniteVector K u ↔ u ∈ SmoothVectors₂ E := by
  refine ⟨fun h => GlobalFlathSymplectic.nss lg (ur E) (ho.mem_nhds K.one_mem) h, fun h => ?_⟩
  have := isCompact_iff_compactSpace.1 hc
  have f := ((LB.orb_lc (sr_smooth E) ⟨u, h⟩).comp_continuous
    (continuous_subtype_val (p := (· ∈ (K : Set G))))).range_finite.image Subtype.val
  refine FiniteDimensional.span_of_finite ℂ (f.subset ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
def Mod (K : Set G) (E : URep G) (𝒲 : Submodule ℂ (G → ℂ)) (T : E.E →ₗ[ℂ] (G → ℂ)) : Prop :=
  (∀ u, E.IsKFiniteVector K u → T u ∈ 𝒲 ∧ (T u = 0 → u = 0) ∧ ∀ g, T (E.ρ g u) = rt g (T u)) ∧
    ∀ W ∈ 𝒲, ∃ u, E.IsKFiniteVector K u ∧ T u = W
def ipS (E : URep G) : SmoothVectors₂ E →ₗ⋆[ℂ] SmoothVectors₂ E →ₗ[ℂ] ℂ := innerₛₗ ℂ
theorem smoothInner_posDef (E : URep G) : PD (ipS E) := ⟨fun x h => by
  have : 0 < ‖x‖ := norm_pos_iff.2 h
  show 0 < RCLike.re ⟪x, x⟫_ℂ
  rw [inner_self_eq_norm_sq]; positivity, fun x y => (inner_conj_symm y x).symm⟩
theorem smoothInner_invariant (E : URep G) (g x y) : ipS E (SR E g x) (SR E g y) = ipS E x y := (E.ρ g).inner_map_map x.1 y.1
variable (lg : HasCompactOpenSubgroupBasis G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {E E' : URep G}
  {𝒲 𝒲' : Submodule ℂ (G → ℂ)} {T : E.E →ₗ[ℂ] (G → ℂ)} {T' : E'.E →ₗ[ℂ] (G → ℂ)}
include lg ho hc
theorem Mod.adm (h : Mod K E 𝒲 T) (i : IrrAdmFn 𝒲) : Admis (SR E) ∧ Irred (SR E) := by
  have k := kf_iff lg ho hc E
  let S : SmoothVectors₂ E →ₗ[ℂ] (G → ℂ) := T ∘ₗ (SmoothVectors₂ E).subtype
  have inj : Function.Injective S := (injective_iff_map_eq_zero _).2 fun x e =>
    Subtype.ext ((h.1 x.1 ((k _).2 x.2)).2.1 e)
  have eq : ∀ g x, S (SR E g x) = rt g (S x) := fun g x => (h.1 x.1 ((k _).2 x.2)).2.2 g
  have mem : ∀ x, S x ∈ 𝒲 := fun x => (h.1 x.1 ((k _).2 x.2)).1
  have sur : ∀ W ∈ 𝒲, ∃ x, S x = W := fun W hW => let ⟨u, a, b⟩ := h.2 W hW; ⟨⟨u, (k _).1 a⟩, b⟩
  refine ⟨⟨sr_smooth E, fun J hJ => ?_⟩, ?_, fun W hW => ?_⟩
  · obtain ⟨W, a, b⟩ := i.2.2.2.2 J hJ
    exact ⟨W.comap S, Module.Finite.of_injective (S.restrict (p := W.comap S) (q := W) fun _ h => h)
      fun x y e => Subtype.ext (inj (congrArg Subtype.val e)),
      fun x hx => b _ (mem x) fun j hj => by rw [← eq, hx j hj]⟩
  · obtain ⟨W, a, b⟩ := (Submodule.ne_bot_iff _).1 i.2.1
    obtain ⟨x, rfl⟩ := sur W a
    exact ⟨x, 0, fun e => b (by simp [e])⟩
  · rcases i.2.2.2.1 (W.map S) (by rintro _ ⟨x, -, rfl⟩; exact mem x)
      (by rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hW g x hx, eq g x⟩) with e | e
    · exact .inl (eq_bot_iff.2 fun x hx => inj ((e.le ⟨x, hx, rfl⟩).trans (map_zero S).symm))
    · exact .inr (eq_top_iff.2 fun x _ => let ⟨y, hy, e⟩ := e.ge (mem x); inj e ▸ hy)
theorem Mod.cpt (h : Mod K E 𝒲 T) (i : IrrAdmFn 𝒲) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ G Y) (hi : Irred τ) (ip : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ) (pd : PD ip)
    (inv : ∀ g x y, ip (τ g x) (τ g y) = ip x y) (U : Y →ₗ[ℂ] (G → ℂ)) (hU : LinearMap.range U = 𝒲)
    (eU : ∀ g y, U (τ g y) = rt g (U y)) (sc : ∀ x y, ∃ C, IsCompact C ∧ ∀ g, ip x (τ g y) ≠ 0 → g ∈ C)
    [T2Space G] (u u') (hu : E.IsKFiniteVector K u) (hu' : E.IsKFiniteVector K u') : HasCompactSupport (E.co u u') := by
  have k := kf_iff lg ho hc E
  obtain ⟨a, b⟩ := h.adm lg ho hc i
  have gd := AutomorphicComparison.good_sub i.1 i.2.2.1 i.2.1 i.2.2.2.1
  obtain ⟨W, hW, W0⟩ := (Submodule.ne_bot_iff _).1 i.2.1
  obtain ⟨e1, h1⟩ := iso_of_irreducible_of_ne_zero₂ b gd.2 (φ := (T ∘ₗ (SmoothVectors₂ E).subtype).codRestrict 𝒲 fun x => (h.1 x.1 ((k _).2 x.2)).1)
    (fun z => by
      obtain ⟨u, a, rfl⟩ := h.2 W hW
      exact W0 (congrArg Subtype.val (DFunLike.congr_fun z (⟨u, (k _).1 a⟩ : SmoothVectors₂ E)) :))
    fun g x => Subtype.ext ((h.1 x.1 ((k _).2 x.2)).2.2 g)
  obtain ⟨e2, h2⟩ := iso_of_irreducible_of_ne_zero₂ hi gd.2 (φ := U.codRestrict 𝒲 fun x => hU ▸ ⟨x, rfl⟩)
    (fun z => by
      obtain ⟨u, rfl⟩ := hU.ge hW
      exact W0 (congrArg Subtype.val (DFunLike.congr_fun z u)))
    fun g x => Subtype.ext (eU g x)
  let Ψ := e1.trans e2.symm
  have hΨ : ∀ g x, Ψ (SR E g x) = τ g (Ψ x) := fun g x => e2.injective (by simp [Ψ, h1, h2])
  obtain ⟨c, hc'⟩ := form_uniq lg a b (smoothInner_posDef E) (smoothInner_invariant E) ((ip.comp Ψ.toLinearMap).compl₂ Ψ.toLinearMap)
    fun g x y => by simp [hΨ, inv]
  have c0 : c ≠ 0 := fun z => by
    have := b.1
    obtain ⟨x, hx⟩ := exists_ne (0 : SmoothVectors₂ E)
    exact hx (Ψ.injective ((pd.zero ((hc' x x).trans (by simp [z]))).trans (map_zero Ψ).symm))
  obtain ⟨C, hC, s⟩ := sc (Ψ ⟨u', (k _).1 hu'⟩) (Ψ ⟨u, (k _).1 hu⟩)
  refine HasCompactSupport.intro hC fun g hg => by_contra fun z => hg (s g ?_)
  rw [← hΨ]
  exact (hc' _ _).trans_ne (mul_ne_zero c0 z)
theorem Mod.tr (h' : Mod K E' 𝒲' T') (i : IrrAdmFn 𝒲') (S : E.E →L[ℂ] E'.E) (S0 : S ≠ 0)
    (eS : ∀ g u, S (E.ρ g u) = E'.ρ g (S u)) [T2Space G] (hd : ∃ u, u ≠ 0 ∧ E.IsKFiniteVector K u) :
    Mod K E 𝒲' (T' ∘ₗ S.toLinearMap) := by
  have k := kf_iff lg ho hc E
  have inj : ∀ u, S u = 0 → u = 0 := fun u hu => by
    rcases E.irr (LinearMap.ker S.toLinearMap) S.isClosed_ker (fun g x hx => by
      have : S x = 0 := hx
      show S _ = 0; rw [eS, this, map_zero]) with e | e
    · exact e.le hu
    · exact (S0 (ContinuousLinearMap.ext fun x => e.ge (Submodule.mem_top (x := x)))).elim
  have kf : ∀ u, E.IsKFiniteVector K u → E'.IsKFiniteVector K (S u) := fun u hu =>
    GlobalFlathSymplectic.IsKFiniteVector₂.map (π := ur E) (π' := ur E') hu S.toLinearMap fun k hk => ⟨k, hk, (eS k u).symm⟩
  have a : ∀ u, E.IsKFiniteVector K u → T' (S u) ∈ 𝒲' ∧ (T' (S u) = 0 → u = 0) ∧ ∀ g, T' (S (E.ρ g u)) = rt g (T' (S u)) :=
    fun u hu => ⟨(h'.1 _ (kf u hu)).1, fun z => inj u ((h'.1 _ (kf u hu)).2.1 z), fun g => by
      rw [eS]; exact (h'.1 _ (kf u hu)).2.2 g⟩
  refine ⟨a, fun W hW => ?_⟩
  rcases i.2.2.2.1 ((SmoothVectors₂ E).map (T' ∘ₗ S.toLinearMap)) (by rintro _ ⟨x, hx, rfl⟩; exact (a x ((k _).2 hx)).1)
    (by rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, (SR E g ⟨x, hx⟩).2, (a x ((k _).2 hx)).2.2 g⟩) with e | e
  · obtain ⟨u, u0, hu⟩ := hd
    exact (u0 ((a u hu).2.1 (e.le ⟨u, (k _).1 hu, rfl⟩))).elim
  · obtain ⟨x, hx, e⟩ := e.ge hW
    exact ⟨x, (k _).2 hx, e⟩
omit lg ho hc in
theorem link {H G2 : Type} [Group H] [TopologicalSpace H] [Group G2] (π : URep H) (j : G →* H) (j2 : G2 →* H)
    (comm : ∀ a b, j a * j2 b = j2 b * j a) (surj : ∀ h, ∃ a b, h = j a * j2 b)
    (h : BoundedIntertwiners E (ur π) j ≠ ⊥) (h' : BoundedIntertwiners E' (ur π) j ≠ ⊥) :
    ∃ S : E.E →L[ℂ] E'.E, S ≠ 0 ∧ ∀ g u, S (E.ρ g u) = E'.ρ g (S u) := by
  obtain ⟨A, hA, A0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨B, hB, B0⟩ := (Submodule.ne_bot_iff _).1 h'
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 A0
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 B0
  by_contra z
  push Not at z
  refine hb (total π {x | ∃ c u, x = π.ρ (j2 c) (A u)} ?_ ⟨1, a, by simp⟩ ha ?_)
  · rintro g _ ⟨c, u, rfl⟩
    obtain ⟨x, y, rfl⟩ := surj g
    refine Submodule.subset_span ⟨y * c, E.ρ x u, ?_⟩
    rw [hA, ← (ur π).mul, ← (ur π).mul, mul_assoc, ← map_mul, comm]
  · rintro _ ⟨c, u, rfl⟩
    have : adjoint B ∘L (ur π).L (j2 c) ∘L A = 0 := by
      by_contra w
      obtain ⟨g, u, e⟩ := z _ w
      refine e ?_
      show adjoint B (π.ρ _ (A _)) = E'.ρ g (adjoint B (π.ρ _ (A _)))
      rw [hA, ← adj_tw B _ _ (hB g), ← (ur π).mul, ← (ur π).mul, comm]
    rw [← ContinuousLinearMap.adjoint_inner_left, show adjoint B (π.ρ (j2 c) (A u)) = 0 from
      DFunLike.congr_fun this u, inner_zero_left]
end AutomorphicRepresentationsGL.Gl
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Gl
open SymplecticTransfer LocalHarmonicAnalysis AdelicSymplecticBasics AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction.Loc
section loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ} {v : Pl F}
theorem whittakerModel_unique {χ : AddChar (Fv F v) Circle} (c : Continuous χ) (c1 : χ ≠ 1) {E : URep (Sp n (Fv F v))} {𝒲 𝒲' T T'}
    (h : Mod (Kv n v) E 𝒲 T) (h' : Mod (Kv n v) E 𝒲' T') (i : IsWhittakerModel₂ χ 𝒲) (i' : IsWhittakerModel₂ χ 𝒲') : 𝒲' = 𝒲 := by
  have k := kf_iff (GlobalFlathSymplectic.hasCompactOpenSubgroupBasis_local v) isOpen_Kv isCompact_integralSp E
  obtain ⟨a, b⟩ := h.adm (GlobalFlathSymplectic.hasCompactOpenSubgroupBasis_local v) isOpen_Kv isCompact_integralSp i.1
  have w : ∀ {𝒲 T}, Mod (Kv n v) E 𝒲 T → IsWhittakerModel₂ χ 𝒲 → ∀ u ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ x,
      (LinearMap.proj 1 ∘ₗ T ∘ₗ (SmoothVectors₂ E).subtype) (SR E u x) =
        (χ (genericCharacterArg 2⁻¹ u) : ℂ)⁻¹ * (LinearMap.proj 1 ∘ₗ T ∘ₗ (SmoothVectors₂ E).subtype) x := fun {𝒲 T} h i u hu x => by
    have e := h.1 x.1 ((k _).2 x.2)
    have := i.2 _ e.1 u hu 1
    rw [mul_one] at this
    exact (congrFun (e.2.2 u) 1).trans ((congrArg _ (one_mul u)).trans this)
  have ev : ∀ {𝒲 T}, Mod (Kv n v) E 𝒲 T → ∀ (x : SmoothVectors₂ E) g,
      T x g = (LinearMap.proj 1 ∘ₗ T ∘ₗ (SmoothVectors₂ E).subtype) (SR E g x) := fun {𝒲 T} h x g =>
    ((congrFun ((h.1 x.1 ((k _).2 x.2)).2.2 g) 1).trans (congrArg (T x) (one_mul g))).symm
  obtain ⟨d, hd⟩ := GelfandKazhdan.whittakerUniqueSp_holds v n χ c c1 _ _ a b ⟨_, (smoothInner_posDef E).1, (smoothInner_posDef E).2, smoothInner_invariant E⟩ _ _ (w h i) (w h' i')
    fun z => i.1.2.1 (eq_bot_iff.2 fun W hW => by
      obtain ⟨u, a, rfl⟩ := h.2 W hW
      exact funext fun g => (ev h ⟨u, (k _).1 a⟩ g).trans (by rw [z]; rfl))
  refine (i.1.2.2.2.1 _ (fun W hW => ?_) i'.1.1).resolve_left i'.1.2.1
  obtain ⟨u, a, rfl⟩ := h'.2 W hW
  have : T' u = d • T u := funext fun g => (ev h' ⟨u, (k _).1 a⟩ g).trans (by
    rw [hd]; exact congrArg (d * ·) (ev h ⟨u, (k _).1 a⟩ g).symm)
  exact this ▸ 𝒲.smul_mem d (h.1 u a).1
theorem mem_leviSp_zero (g : Sp n (Fv F v)) : g ∈ leviSp v (0 : Fin n → ℤ) :=
  Subgroup.subset_closure fun a b h => (h (by rcases a with a | a <;> rcases b with b | b <;> simp [wtL])).elim
theorem hasCompactSupport_matrixCoeff {τ : LeviSquareIntegrable v (0 : Fin n → ℤ)} {r} {E : URep (Sp n (Fv F v))} {𝒲 T} (h : Mod (Kv n v) E 𝒲 T)
    (i : IrrAdmFn 𝒲) (s : SubFn (NormalizedParabolicInduction v τ r) 𝒲) (sc : SymplecticBlockSupercuspidal τ) (u u') (hu : E.IsKFiniteVector (Kv n v) u)
    (hu' : E.IsKFiniteVector (Kv n v) u') : HasCompactSupport (E.co u u') := by
  obtain ⟨A, S, a1, a2, a3, a4⟩ := s
  let t : Sp n (Fv F v) →* leviSp v (0 : Fin n → ℤ) := (MonoidHom.id _).codRestrict _ mem_leviSp_zero
  have ir : Irred (τ.π.comp t) := ⟨τ.irr.1, fun W hW => τ.irr.2 W fun g => hW g.1⟩
  let ι : τ.V →ₗ[ℂ] (Sp n (Fv F v) → τ.V) := LinearMap.pi fun g => τ.π (t g)
  have eι : ∀ g y, ι (τ.π (t g) y) = rt g (ι y) := fun g y => funext fun x => by simp [ι, rt]
  have rA : ∀ f ∈ A, ι (f 1) = f := fun f hf => funext fun g => by
    have := (a1 hf).2 (t g) 1 (one_mem _) 1
    have e : (Finset.univ.image (0 : Fin n → ℤ)).filter (0 < ·) = ∅ := by
      simp [Finset.filter_eq_empty_iff]
    rw [e] at this
    simpa [t, ι] using this.symm
  have all : ∀ y, ι y ∈ A := by
    rcases ir.2 (A.comap ι) (fun g y hy => show ι (τ.π (t g) y) ∈ A from eι g y ▸ a2 g _ hy) with e | e
    · refine (i.2.1 (a3 ▸ eq_bot_iff.2 ?_)).elim
      rintro _ ⟨f, hf, rfl⟩
      have : f 1 = 0 := e.le (show ι (f 1) ∈ A from (rA f hf).symm ▸ hf)
      rw [← rA f hf, this]; simp
    · exact fun y => e.ge Submodule.mem_top
  refine h.cpt (GlobalFlathSymplectic.hasCompactOpenSubgroupBasis_local v) isOpen_Kv isCompact_integralSp i _ ir τ.ip ⟨τ.ip_pos, τ.ip_symm⟩ (fun g => τ.ip_inv _) (S ∘ₗ ι) ?_
    (fun g y => (congrArg S (eι g y)).trans (a4 g _ (all y))) (fun x y => ?_) u u' hu hu'
  · rw [← a3]
    exact le_antisymm (by rintro _ ⟨y, rfl⟩; exact ⟨_, all y, rfl⟩)
      (by rintro _ ⟨f, hf, rfl⟩; exact ⟨f 1, congrArg S (rA f hf)⟩)
  · obtain ⟨C, hC, s⟩ := sc x y
    exact ⟨_, hC.image continuous_subtype_val, fun g hg => ⟨t g, s _ (fun a b z =>
      (z (by rcases a with a | a <;> simp [wtL])).elim) hg, rfl⟩⟩
end loc
theorem isRec (h : LocalLanglandsGL) (x) : IsRec x (rec' x) := (Classical.epsilon_spec h).1 x
theorem dat0 (h : LocalLanglandsGL) {x n 𝒲 lam τ r} (d : Dat x (n := n) 𝒲 lam τ r 0) : lam = 0 := by
  obtain ⟨-, a, -, δ, b, c⟩ := d
  refine funext fun i => le_antisymm (not_lt.1 fun z => ?_) (a i)
  have m : lam i ∈ (Finset.univ.image lam).filter (0 < ·) := by simpa using z
  have e := (isRec h x).dim _ _ (b _ m).1.1
  rw [Multiset.map_eq_zero.1 (Finset.sum_eq_zero_iff.1 c.symm _ m)] at e
  exact (Fintype.card_pos_iff.2 ⟨⟨i, rfl⟩⟩).ne e
theorem card_sup {x} (φ : WeilDeligneTheory.Par x) : φ.card ≤ (sup φ).card := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [sup, Multiset.cons_bind, Multiset.card_add, Multiset.card_cons, Multiset.card_map,
      Multiset.card_range] at ih ⊢
    have : (WeilDeligneTheory.locOf x).len a.1 = a.1.2 + 1 := rfl
    omega
theorem zero_of {l : SymmetricPowerDeduction.Loc} {φ φ₀ : l.Par} (h : (φ + φ₀ + SymmetricPowerDeduction.Loc.dualP φ).card ≤ 1) : φ = 0 := by
  simp only [Multiset.card_add, SymmetricPowerDeduction.Loc.dualP, Multiset.card_map] at h
  exact Multiset.card_eq_zero.1 (by omega)
theorem isLocalLift_of_genericSymplecticFunctoriality (h : CKPSSGenericSymplecticFunctoriality) : IsLocalLift LL := Classical.epsilon_spec h
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K} {n : ℕ}
theorem lp0 (ψ : GlobalAddCharacter K.K {v₀}) : locPsi ψ v₀ = ψ.ψS ⟨v₀, Finset.mem_singleton_self _⟩ :=
  dif_pos (Finset.mem_singleton_self _)
def j1 (v : ({v₀} : Finset _)) : Sp n (Fv K.K v.1) →* SymplecticTransfer.GA K.K {v₀} n :=
  (MonoidHom.inl _ _).comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun v : ({v₀} : Finset _) => Sp n (Fv K.K v.1)) v))
def j2 : (InfinitePlace K.K → Sp n ℝ) × FiniteAdelicSymplecticGroup K.K {v₀} n →* SymplecticTransfer.GA K.K {v₀} n :=
  (MonoidHom.inl _ _).prodMap (MonoidHom.id _)
theorem same (hn : 1 ≤ n) {ψ : GlobalAddCharacter K.K {v₀}} {m : SymplecticMeasureData K.K {v₀} n} {σ} (hσ : SymplecticTransfer.IsCusp m σ) (v : ({v₀} : Finset _))
    {E E' 𝒲 𝒲' T T'} (c : Contains m σ E (jS v)) (c' : Contains m σ E' (jS v)) (h : Mod (Kv n v.1) E 𝒲 T)
    (h' : Mod (Kv n v.1) E' 𝒲' T') (i : IsWhittakerModel₂ (ψ.ψS v) 𝒲) (i' : IsWhittakerModel₂ (ψ.ψS v) 𝒲') : 𝒲' = 𝒲 := by
  have := m.haar
  have := WhittakerFunctionals.right_of_lattice m.μ m.fd (inVol hn m)
  obtain ⟨S, S0, eS⟩ := link (GlobalFlathSymplectic.piS hσ) (j1 v) j2 (fun a b => by simp [j1, j2, Prod.ext_iff])
    (fun g => ⟨g.1.2 v, (g.1.1, g.2), Prod.ext (Prod.ext (one_mul _).symm (funext fun w => by
      obtain rfl : w = v := Subsingleton.elim _ _
      simp [j1, j2])) (one_mul _).symm⟩)
    (GlobalFlathSymplectic.cont_hom hσ c _ fun _ => rfl) (GlobalFlathSymplectic.cont_hom hσ c' _ fun _ => rfl)
  refine whittakerModel_unique (ψ.cont v) (ψ.neS v) h (h'.tr (GlobalFlathSymplectic.hasCompactOpenSubgroupBasis_local _) isOpen_Kv isCompact_integralSp i'.1 S S0 eS ?_) i i'
  obtain ⟨W, a, b⟩ := (Submodule.ne_bot_iff _).1 i.1.2.1
  obtain ⟨u, a', rfl⟩ := h.2 W a
  exact ⟨u, fun z => b (by simp [z]), a'⟩
theorem isobaricParam_singleton (τ : UC K.K) (v) : parI {τ} v = τ.par v := Multiset.singleton_bind _ _
end AutomorphicRepresentationsGL.Gl
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open Gl SymplecticTransfer LocalHarmonicAnalysis AdelicSymplecticBasics AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction.Loc
def FlR : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n), 1 ≤ n → FlathWhittakerSp ψ m
theorem Gl.hasCompactSupport_matrixCoefficient {L} (I : IsLocalLift L) (ht : LocalLanglandsGL) {K : SymmetricPowerDeduction.TotallyRealSubfield} {S0 n} {ψ : GlobalAddCharacter K.K S0} {m : SymplecticMeasureData K.K S0 n} {σ v 𝒲 a}
    (hn : 1 ≤ n) (c : SymplecticTransfer.IsCusp m σ) (g : SymplecticTransfer.Generic ψ m σ) (wc : IsWhittakerComponent ψ m σ v 𝒲)
    (ll : L K v n (locPsi ψ v) 𝒲 = {((a, 0), 0)}) {E T} (md : Mod (Kv n v) E 𝒲 T) (u u') (hu : E.IsKFiniteVector (Kv n v) u)
    (hu' : E.IsKFiniteVector (Kv n v) u') : HasCompactSupport (E.co u u') := by
  obtain ⟨l, τ, r, φ, φ₀, d, -, -, e⟩ := I.std K _ n ψ m σ v _ hn c g wc
  obtain rfl : φ = 0 := zero_of (by rw [← e, ll]; exact (Multiset.card_singleton _).le)
  obtain rfl := dat0 ht d
  obtain ⟨l, τ, r, φ, φ₀, d, sc, e⟩ := I.ds K _ n ψ m σ v _ hn c g wc ⟨_, _, d⟩
  obtain rfl : φ = 0 := zero_of ((card_sup _).trans (by
    rw [← e, ll]
    exact ((congrArg Multiset.card (Multiset.singleton_bind _ _)).trans
      ((Multiset.card_map _ _).trans (Multiset.card_range 1))).le))
  obtain rfl := dat0 ht d
  exact hasCompactSupport_matrixCoeff md wc.1.1 d.2.2.1 sc u u' hu hu'
theorem Gl.whittaker_functional_kFinite {F : Type} [Field F] [NumberField F] {n} {v : Pl F} {χ} {E : URep (Sp n (Fv F v))} {𝒲 T}
    (md : Mod (Kv n v) E 𝒲 T) (wm : IsWhittakerModel₂ χ 𝒲) : ∃ lam : E.E →ₗ[ℂ] ℂ, (∃ u, E.IsKFiniteVector (Kv n v) u ∧ lam u ≠ 0) ∧
    ∀ x ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ u, E.IsKFiniteVector (Kv n v) u → lam (E.ρ x u) = (χ (genericCharacterArg 2⁻¹ x) : ℂ)⁻¹ * lam u := by
  obtain ⟨W, b, c⟩ := (Submodule.ne_bot_iff _).1 wm.1.2.1
  obtain ⟨g, c⟩ := Function.ne_iff.1 c
  obtain ⟨u, b, e⟩ := md.2 _ (wm.1.1 g W b)
  refine ⟨LinearMap.proj 1 ∘ₗ T, ⟨u, b, fun z => c ?_⟩, fun x hx u hu => ?_⟩
  · exact (congrArg W (one_mul g)).symm.trans ((congrFun e 1).symm.trans z)
  · have e := md.1 u hu
    have := wm.2 _ e.1 x hx 1
    rw [mul_one] at this
    exact (congrFun (e.2.2 x) 1).trans ((congrArg (T u) (one_mul x)).trans this)
theorem globalizationDataExist_of_functoriality (ck : CKPSSGenericSymplecticFunctoriality) (hs : HechtSchmidLeadingExponents) (ht : LocalLanglandsGL) (fl : FlR) (l11 : T.ExistsTwistedInducedCuspForm) (l13 : T.ExistsIsobaricSumOfInduced) : T.GlobalizationDataExist := by
  intro K n lam v₀ hp h2 sp
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun z => by rw [z] at hp; exact Nat.not_prime_one hp
  have I := isLocalLift_of_genericSymplecticFunctoriality ck
  obtain ⟨ψ, -, p1, p2⟩ := stdPsi K {v₀}
  obtain ⟨m⟩ : Nonempty (SymplecticMeasureData K.K {v₀} n) := nonempty_GMeas _ _ _
  have rg : ∀ w, Reg (lam w) := fun w => ⟨(sp w).1, (sp w).2.1⟩
  obtain ⟨S, f1, s1⟩ := l13 K n lam hn rg
  obtain ⟨σ1, c1, g1, L1⟩ := I.down K _ n ψ m S hn f1
  choose E hE using (fl K _ n ψ m hn σ1 c1).1
  have ds : ∀ w, IsDiscreteSeries (E w) (lam w) := fun w => (L1.2 w _ _ (rg w) (hE w)).2 (s1 w)
  obtain ⟨τ, f2, a, s2⟩ := l11 K n v₀ hp h2
  obtain ⟨σ2, c2, g2, L2⟩ := I.down K _ n ψ m _ hn f2
  choose E2 hE2 w2 using (fl K _ n ψ m hn σ2 c2).2
  choose 𝒲 T wc md using fun v => w2 v g2
  let v0 : ({v₀} : Finset _) := ⟨v₀, Finset.mem_singleton_self _⟩
  have ll : LL K v₀ n (locPsi ψ v₀) (𝒲 v0) = {((a, 0), 0)} := 
    (L2.1 v₀ _ (wc v0)).symm.trans ((isobaricParam_singleton _ _).trans s2)
  have wm : IsWhittakerModel₂ (ψ.ψS v0) (𝒲 v0) := lp0 ψ ▸ (wc v0).1
  refine ⟨{ ψ := ψ, std := fun v => ?_, m := m, ds := ds, a := a, gen := ⟨⟨σ1, c1, g1, hE⟩, fun v => ?_⟩
            σ0 := ⟨E, fun w => AutomorphicComparison.lem13b n 1 (lam w) (E w) 0 hn (WhittakerFunctionals.inKostant n) (WhittakerFunctionals.inXi_of (inXi' hn)) (xiLow n)
              (sp w) (hs n _ _ (rg w) (ds w)) le_rfl (by positivity), E2, fun v => ?_⟩
            sc := fun σ hσ => ?_ }⟩
  · by_cases h : v ∈ ({v₀} : Finset _)
    · exact (dif_pos h).trans (p1 ⟨v, h⟩)
    · exact (dif_neg h).trans (p2 ⟨v, h⟩)
  · obtain rfl : v = v0 := Subsingleton.elim _ _
    exact hasCompactSupport_matrixCoefficient I ht hn c2 g2 (wc v0) ll (md v0)
  · exact whittaker_functional_kFinite (md v) ((dif_pos v.2 : locPsi ψ v.1 = ψ.ψS v) ▸ (wc v).1)
  · obtain ⟨E', c', w'⟩ := (fl K _ n ψ m hn σ hσ.1).2 v0
    obtain ⟨𝒲', T', wc', md'⟩ := w' hσ.2.1
    exact ⟨𝒲', wc', by rw [same hn hσ.1 v0 (hσ.2.2.2 v0) c' (md v0) md' wm (lp0 ψ ▸ wc'.1), ll]⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Gl
open SymplecticTransfer LocalHarmonicAnalysis AdelicSymplecticBasics AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction.Loc
theorem slice {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] {H : Type} [Group H]
    [TopologicalSpace H] (R : LocalHarmonicAnalysis.RestrictedProductData I G H) {𝒰 : ∀ v, Submodule ℂ (G v → ℂ)} {P} (hP : P ∈ R.Span 𝒰) (v)
    (i : IsRightInvariantSpace (𝒰 v)) (h) : (fun g => P (R.emb v g * h)) ∈ 𝒰 v := by
  refine (Submodule.span_le (p := (𝒰 v).comap (LinearMap.funLeft ℂ ℂ fun g => R.emb v g * h))).2 ?_ hP
  rintro _ ⟨W, hW, rfl⟩
  have : (fun g => ∏ᶠ w, W w (R.ev w (R.emb v g * h))) =
      (∏ᶠ w, if w ∈ ({v} : Finset I) then 1 else W w (R.ev w h)) • rt (R.ev v h) (W v) := funext fun g => by
    rw [LocalHarmonicAnalysis.RestrictedProductData.fp_S (R.ae_one hW.2 _) {v}, Finset.prod_singleton, map_mul, R.ev_emb, mul_comm]
    congr 2; funext w
    split_ifs with e
    · rfl
    · rw [map_mul, R.ev_ne _ _ _ (by simpa using e), one_mul]
  exact (this ▸ (𝒰 v).smul_mem _ (i _ _ (hW.1 v)) :)
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable (S0 n) in
def rpG : LocalHarmonicAnalysis.RestrictedProductData (Pf F S0) (fun v => Sp n (Fv F v.1)) (FiniteAdelicSymplecticGroup F S0 n) where
  Kc v m := Kvc n v.1 m
  CompactOpenSubgroupIsOpen _ := Kvc_open
  CompactOpenSubgroupIsCompact _ := Kvc_compact
  CompactOpenSubgroupBasis _ _ := exists_Kvc
  ev v := ⟨⟨spMap (finiteAdeleEval v), spMap_one _⟩, spMap_mul _⟩
  ev_cont v := spMap_cont (continuous_finiteAdeleEval v)
  emb := finitePlaceEmbeddingSp
  emb_cont := continuous_finitePlaceEmbeddingSp
  ev_emb := eval_finitePlaceEmbeddingSp_self
  ev_ne v v' g h := eval_finitePlaceEmbeddingSp_of_ne h g
  ext _ _ := finiteAdelicSp_ext
  ae h := by simp only [Kvc_zero]; exact eventually_spMap_evf_mem_Kv h
  box_cpt := isCompact_adelicCongruenceSp
  box_open _ := isOpen_adelicCongruenceSp
  basis _ := exists_adelicCongruenceSp_subset_of_nhds_one
theorem span_eq (𝒲) : (rpG S0 n).Span 𝒲 = Submodule.span ℂ
    {P | ∃ W, IsPureWhittakerTensorSp 𝒲 W ∧ P = fun h : FiniteAdelicSymplecticGroup F S0 n => ∏ᶠ v, W v (spMap (finiteAdeleEval v) h)} := by
  have : ∀ (v : Pf F S0) W, Sph ((rpG S0 n).Kc v 0) W ↔ IsNormalizedSphericalSp W := fun v W => by
    show Sph (Kvc n v.1 0) W ↔ _
    rw [Kvc_zero]; rfl
  simp only [LocalHarmonicAnalysis.RestrictedProductData.Span, LocalHarmonicAnalysis.RestrictedProductData.Pure, IsPureWhittakerTensorSp, this]; rfl
theorem lp1 (ψ : GlobalAddCharacter F S0) (v : Pf F S0) : locPsi ψ v.1 = ψ.loc v := dif_neg v.2
theorem whittakerComponent_of_isComp {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ 𝒲} (h : IsComp ψ m σ 𝒲) (v : Pf F S0) :
    IsWhittakerComponent ψ m σ v.1 (𝒲 v) := by
  refine ⟨(lp1 ψ v).symm ▸ h.1 v, fun φ hφ k j hj g₀ => ?_⟩
  have := slice (rpG S0 n) ((span_eq 𝒲).ge (h.2.2 φ hφ k.1 g₀.1)) v (h.1 v).1.1 g₀.2
  convert this using 3 with g
  obtain ⟨a, b, c⟩ := hj g
  have e1 : (j g).1 = 1 := Prod.ext a (funext fun w => ((b w).resolve_left fun z => v.2 (z.2 ▸ w.2)).1)
  have e2 : (j g).2 = finitePlaceEmbeddingSp v g := finiteAdelicSp_ext fun w => by
    by_cases e : w = v
    · subst e; rw [eval_finitePlaceEmbeddingSp_self]; exact eq_of_heq ((c w).resolve_right fun z => z.2 rfl).1
    · rw [eval_finitePlaceEmbeddingSp_of_ne e]; exact ((c w).resolve_left fun z => e (Subtype.ext z.2)).1
  exact Prod.ext (by rw [Prod.fst_mul, e1, one_mul]) (by rw [Prod.snd_mul, e2]; rfl)
end
variable [Fact CharCusp] {K : SymmetricPowerDeduction.TotallyRealSubfield} {n : ℕ} {lam : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K} (D : GlobalData K n lam v₀)
theorem tau_ex (ck : CKPSSGenericSymplecticFunctoriality) (af : SymmetricPowerDeduction.AutFacts W0) (hn : 1 ≤ n) {σ} (h : InT D.ψ D.m D.σ0 σ) :
    ∃ τ, D.IsTau σ τ := by
  obtain ⟨S, f, l⟩ := (isLocalLift_of_genericSymplecticFunctoriality ck).up K _ n D.ψ D.m σ hn h.1 h.2.1
  obtain ⟨𝒲, w, e⟩ := D.sc σ h
  have c := congrArg Multiset.card ((l.1 _ _ w).trans e)
  have p : ∀ τ : UC K.K, 0 < (τ.par (.inl v₀)).card := fun τ => Multiset.card_pos.2 fun z => by
    have := af.par_dim (K := K) τ (.inl v₀)
    exact τ.2.1.ne ((congrArg parameterDim z).symm.trans this)
  have : S.card = 1 := by
    refine le_antisymm (le_of_le_of_eq ?_ c) (Multiset.card_pos.2 fun z => by simpa [z] using f.2.1)
    rw [parI, Multiset.card_bind]
    simpa using Multiset.card_nsmul_le_sum (s := S.map (Multiset.card ∘ fun π => π.par (.inl v₀))) (a := 1)
      fun x hx => by obtain ⟨τ, -, rfl⟩ := Multiset.mem_map.1 hx; exact p τ
  obtain ⟨τ, rfl⟩ := Multiset.card_eq_one.1 this
  exact ⟨τ, f, l⟩
variable {D}
theorem tau_par {σ τ} (h : D.IsTau σ τ) {𝒲} (c : IsComp D.ψ D.m σ 𝒲) (v : Pf K.K {v₀}) :
    τ.par (.inl v.1) = LL K v.1 n (D.ψ.loc v) (𝒲 v) := by
  rw [← isobaricParam_singleton, h.2.1 _ _ (whittakerComponent_of_isComp c v), lp1]
theorem tau_v0 {σ τ} (h : D.IsTau σ τ) (hσ : InT D.ψ D.m D.σ0 σ) : τ.par (.inl v₀) = {((D.a, 0), 0)} :=
  let ⟨_, w, e⟩ := D.sc σ hσ; (isobaricParam_singleton τ _).symm.trans ((h.2.1 _ _ w).trans e)
theorem tau_re {σ τ} (h : D.IsTau σ τ) (hσ : InT D.ψ D.m D.σ0 σ) (s : ∀ w, SymmetricPowerDeduction.Spread 1 (lam w)) (w) :
    τ.par (.inr w) = discreteSeriesSumParameter (lam w) :=
  (isobaricParam_singleton τ _).symm.trans ((h.2.2 w _ _ ⟨(s w).1, (s w).2.1⟩ (hσ.2.2.1 w)).1 (D.ds w))
theorem tau_uniq (af : SymmetricPowerDeduction.AutFacts W0) (fl : FlathFactorizationSp D.ψ D.m) {σ τ τ'} (hσ : InT D.ψ D.m D.σ0 σ)
    (h : D.IsTau σ τ) (h' : D.IsTau σ τ') : τ = τ' := by
  obtain ⟨𝒲, c⟩ := fl σ hσ.1 hσ.2.1
  have := af.smo (K := K) {(τ, 0)} {(τ', 0)} ((Set.finite_singleton v₀).eventually_cofinite_notMem.mono fun v hv => by
    have e := (tau_par h c ⟨v, by simpa using hv⟩).trans (tau_par h' c ⟨v, by simpa using hv⟩).symm
    exact (Multiset.singleton_bind ..).trans ((congrArg (shift 0) e).trans (Multiset.singleton_bind ..).symm))
  exact congrArg Prod.fst (Multiset.singleton_inj.1 this)
end AutomorphicRepresentationsGL.Gl
namespace AutomorphicRepresentationsGL
open Gl
theorem lem11 [Fact CharCusp] : SymmetricPowerDeduction.TwistFamilyLocalParameters W0 := by
  intro K n lam v₀ _ _ s (τ : UC K.K) hτ
  change τ ∈ TT K n lam v₀ at hτ
  unfold TT at hτ
  split_ifs at hτ with h
  · obtain ⟨σ, hσ, t⟩ := hτ
    refine ⟨(Multiset.sum_singleton _).symm.trans t.1.2.1, (t.1.2.2.1 τ (Multiset.mem_singleton_self _)).1,
      t.1.2.2.2.mono fun v e => (congrArg (fun φ => (SymmetricPowerDeduction.Loc.sat φ).prod) (isobaricParam_singleton τ _)).symm.trans e, ⟨_, tau_v0 t hσ, rfl⟩, fun w => ?_⟩
    exact (Multiset.map_id' _).trans (tau_re t hσ s w)
  · exact hτ.elim
end AutomorphicRepresentationsGL
end
end
