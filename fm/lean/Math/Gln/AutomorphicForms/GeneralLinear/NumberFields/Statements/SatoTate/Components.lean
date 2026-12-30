import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.ModelExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar isChar_one_iff)
open Automorphic.Curve (extend)
open scoped Classical commutatorElement

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents.SatoTateComponentsGoodField
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr)
open GeneralLinearForms.MainStatements₂ (Good)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open QuaternionForms (WeilGroup)

theorem glob [Footing] {K : Type} [Field K] [NumberField K] (g : Good K) : Fields.GlobalAt K := (Footing.fields.1.2.2.2.2 K g).1

theorem restricts {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {M : GoodFieldModel.Model} (h : GoodFieldModel.GoodFieldModelHypotheses M) [Algebra K E] {φ} {γ : Sys K} (tφ : M.Tr φ γ) (o : Good E) (y : M.Z) (hy : ∀ a, M.gal y (M.ε K a) = M.ε E (algebraMap K E a)) :
    ∃ ψ, M.Tr ψ (res E γ) ∧ ∀ u ∈ M.H E, extend ψ u = extend φ (y⁻¹ * u * y) := by
  obtain ⟨d, c⟩ := tφ.1
  have ⟨⟨wr, ok⟩, fin⟩ := h.base K E γ ((M.aut K γ).2 ⟨φ, tφ⟩).1 tφ.2.2 (.inl o)
  have m : ∀ u ∈ M.H E, y⁻¹ * u * y ∈ M.H K := fun u hu => (M.mem K _).2 fun a => by
    simp only [map_mul, AlgEquiv.mul_apply, hy, (M.mem E u).1 hu]
    simp [← hy]
  have c' : Automorphic.IsChar d fun u : M.H E => φ ⟨_, m u u.2⟩ := c.comp (((MulAut.conj y).symm.toMonoidHom.comp (M.H E).subtype).codRestrict _ fun u => m u u.2)
    (Continuous.subtype_mk (show Continuous fun u : M.H E => y⁻¹ * u * y by fun_prop) _)
  obtain ⟨δ, tδ⟩ := M.sys E ⟨_, c'.continuous⟩ d c' (.inl o)
  have e : ∀ u ∈ M.H E, extend (⟨_, c'.continuous⟩ : C(M.H E, ℂ)) u = extend φ (y⁻¹ * u * y) := fun u hu => by
    simp only [Automorphic.Curve.extend, hu, m _ hu, dite_true, ContinuousMap.coe_mk]
  refine ⟨_, ((h.rules E).2.2.1.congr _ _ _ tδ).2 (GoodFieldModel.ae_of_fam M h ((M.aut E δ).2 ⟨_, tδ⟩).1 wr tδ.2.2 ok fun p t g hg => ?_), e⟩
  obtain ⟨x, hx⟩ := ((h.rules E).2.2.2 p).1.ex t
  rw [fin p t g hg, h.well E _ _ tδ, h.well K _ _ tφ, ((h.rules E).2.2.2 p).1.eq x t _ g hx tδ.1.choose_spec.map_conj, ((h.rules K).2.2.2 p).1.eq (x * y) _ _ g (fun a => by simpa [hy] using hx _) c.map_conj,
    e _ ((((h.rules E).2.2.2 p).1.mem x t g hx).2 hg)]
  congr 1; group

variable {K : Type} [Field K] [NumberField K]
section
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L}
theorem place (gd : Good K) (M : GoodFieldModel.Model) (fd : GoodFieldModel.GoodFieldModelHypotheses M) {N : GaussianFoundations.Integers.Cover Θ M.Z} (Λ : LanglandsGroupTheory.Labels N K) (c : Λ.group ≃ₜ* M.H K) (gal : Λ.group →ₜ* GalQ)
    (hc : ∀ w, (c w).1 = w.1) (hF : ∀ v w, Λ.IsFrob v w ↔ M.Fr K v (c w)) (hg : ∀ w, gal w = M.gal w.1) (v) : Place Λ gal (M.ε K) v := by
  have lr (p) := ((fd.rules K).2.2.2 p).1
  have up {p : Nat.Primes} {t : K →+* PadicAlgCl p} {x g} (a : M.GivesPadicEmbedding x t) (m : g ∈ CompletionLanglandsSubgroup t) : ∃ u : Λ.group, u.1 = x⁻¹ * M.j p g * x :=
    ⟨c.symm ⟨_, ((lr p).mem x t g a).2 m⟩, by rw [← hc, c.apply_symm_apply]⟩
  obtain ⟨p, t, pl⟩ := (fd.named K).1 v
  obtain ⟨x, hx⟩ := (lr p).ex t
  obtain ⟨g, m, dg⟩ := (((fd.named K).2 p t).2 v pl).1.2
  obtain ⟨w, hw⟩ := up hx m
  refine ⟨{u | ∃ (p : Nat.Primes) (t : K →+* PadicAlgCl p) (x : _) (g : LG p), PlaceOf t v ∧ M.GivesPadicEmbedding x t ∧ WeilGroup.deg g.1 = 0 ∧ u.1 = x⁻¹ * M.j p g * x}, w, fun d ρ a Y b cor hY sat => ?_, fun E _ _ _ _ j e fix Q σ hQ fr => ?_⟩
  · have ch := ModelCorollaries.Statement.isChar_mat (ρ.comp (c.symm : M.H K →ₜ* Λ.group))
    let φ : C(M.H K, ℂ) := ⟨fun u => (ρ (c.symm u)).1.trace, ch.continuous⟩
    have tr : M.Tr φ a := ⟨⟨d, ch⟩, ((LFunctionPoles₂.corresponds_iff.1 cor).mono fun v k u f i => by
      rw [← k (c.symm u) ((hF _ _).2 (by simpa using f)), ← map_pow]; rfl), .inl gd⟩
    have key {p : Nat.Primes} {t : K →+* PadicAlgCl p} {x g} {u : Λ.group} (i : ℕ) (pl : PlaceOf t v) (hx : M.GivesPadicEmbedding x t) (dg : WeilGroup.deg g.1 = primeDegreeK v * i)
        (hu : u.1 = x⁻¹ * M.j p g * x) : (ρ u).1.trace = FunctorialLifts₂.ps i b := by
      rw [← hc] at hu
      rw [← fd.good K Y a hY (.inl gd) p t v b pl sat g (((lr p).mem x t g hx).1 (hu ▸ (c u).2)) i dg, fd.well K φ a tr, (lr p).eq x t φ g hx fun u w => by
        simp only [φ, ContinuousMap.coe_mk, map_mul, map_inv, LFunctionPoles₂.trace_eq_sum, ST.roots_conj'], ← hu]
      rw [Automorphic.Curve.extend, dite_eq_left (c u).2]
      exact congrArg (fun u => (ρ u).1.trace) (c.symm_apply_apply u).symm
    have pw (i : ℕ) : (ρ w ^ i).1.trace = FunctorialLifts₂.ps i b := by
      rw [← map_pow]
      exact key (g := g ^ i) i pl hx (by simp [QuaternionForms.Local.Fields.deg_pow, dg, mul_comm]) (by simpa [hw] using conj_pow (a := x⁻¹) (b := M.j p g) (i := i))
    refine ⟨?_, Mod.ps_inj fun i => (uni_pow _ i).trans (pw i)⟩
    rintro u ⟨p, t, x, g, pl, hx, dg, hu⟩
    exact ST.eq_one_of_trace _ (by rw [key 0 pl hx (by simpa using dg) hu, ← pw]; simp)
  · obtain ⟨p, t, pl⟩ := (fd.named E).1 Q
    obtain ⟨ι, hι⟩ : ∃ ι : Qbar →+* PadicAlgCl p, ∀ y, ι (j y) = t y := by
      let := j.toAlgebra
      let := t.toAlgebra
      have : Algebra.IsAlgebraic E Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
      let ι : Qbar →ₐ[E] PadicAlgCl p := IsAlgClosed.lift
      exact ⟨ι, ι.commutes⟩
    obtain ⟨x, hx⟩ := (lr p).all ι
    obtain ⟨pl', -, h⟩ := Twisted.s_dec K E p t Q pl
    obtain ⟨g, dg, li⟩ := (h σ 0).1 fr
    have a : M.GivesPadicEmbedding x (t.comp (algebraMap K E)) := fun y => by rw [hx, ← e]; exact hι _
    obtain ⟨u, hu⟩ := up (g := g) a (Subgroup.mem_iInf.2 fun y => (li _).symm.trans (congrArg t (σ.commutes y)))
    ext y
    have := fix u ⟨p, _, x, g, hQ ▸ pl', a, dg, hu⟩ y
    rw [hg, hu, map_mul, map_mul, map_inv, mul_assoc, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply] at this
    refine t.injective ?_
    rw [li, ← hι, ← hx, ← M.usual, this, hx, hι]; rfl

variable {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K)
structure SurjectiveParameterData (gal : Λ.group →ₜ* GalQ) (ε : K →+* Qbar) : Prop where
  galois (M : Type) [Field M] [NumberField M] [Algebra K M] [IsGalois K M] : ∃ (j : M →+* Qbar) (γ : Λ.group →ₜ* Gal(M/K)),
    j.comp (algebraMap K M) = ε ∧ Usual Λ γ ∧ ∀ w m, j (γ w m) = gal w (j m)
  res (E : Type) [Field E] [NumberField E] [Algebra K E] : Good E → ∃ (Λ' : LanglandsGroupTheory.Labels N E) (c : Λ'.group →ₜ* Λ.group) (y : Z) (e : E →+* Qbar), (∀ w, (c w).1 = y⁻¹ * w * y) ∧
    e.comp (algebraMap K E) = ε ∧ (∀ s : GalQ, (∃ w, gal (c w) = s) ↔ ∀ x, s (e x) = e x) ∧ ∀ d (ρ : Rep Λ.group d) a, Corresponds Λ ρ a → Corresponds Λ' (ρ.comp c) (SatakeSystemBackground.res E a)
  place (v : Pl K) : Place Λ gal ε v
variable {J : Type} [Fintype J] {n : J → ℕ} {α : J → Sys K} (σ : ∀ i, Rep Λ.group (n i)) (D : Data n α)
structure IdentityComponentCover (φ : Λ.group →ₜ* D.G) : Prop where
  cor : ∀ i, Corresponds Λ (σ i) (α i)
  onto : Function.Surjective φ
  val : ∀ w i, (φ w).1 i = σ i w
  ext (E : Type) [Field E] [NumberField E] [Algebra K E] : Good E → ∃ (Λ' : LanglandsGroupTheory.Labels N E) (c : Λ'.group →ₜ* Λ.group), Res Λ Λ' c ∧ connectedComponentOfOne D.G ≤ (φ.comp c).1.range
  top : Good D.M → ∃ (Λ' : LanglandsGroupTheory.Labels N D.M) (c : Λ'.group →ₜ* Λ.group), Res Λ Λ' c ∧ (φ.comp c).1.range = connectedComponentOfOne D.G
structure ExactG : Prop where
  unram (v : Pl K) (a : J → Multiset ℂ) : (∀ i, ∃ Y, Has Y (α i) ∧ Y.HasIsobaricSatakeParameters v (a i)) →
    (∀ (Q : Pl D.M) (σ : Gal(D.M/K)), Q.under (𝓞 K) = v → IsFr Q 1 σ → σ = 1) ∧ ∃ x ∈ D.G, spec x = a
  base (E : Type) [Field E] [NumberField E] [Algebra K E] : Good E → ∃ (j : D.M →+* Qbar) (e : E →+* Qbar) (H : Subgroup D.G), j.comp (algebraMap K _) = e.comp (algebraMap K _) ∧
    (∀ x, x ∈ H ↔ ∀ m, j m ∈ Set.range e → D.κ x m = m) ∧ ST.LawIn n (fun i => SatakeSystemBackground.res E (α i)) (H.map D.G.subtype)
  hodge (l : J → (K →+* ℂ) → Multiset ℂ) : (∀ i, HasIsobaricInfinitesimalCharacter₂ (α i) (l i)) → ∃ h : (K →+* ℂ) → Multiplicative ℂ →ₜ* D.G,
    (∀ τ ζ i, spec (h τ (.ofAdd ζ)).1 i = (l i τ).map (LanglandsGroupStatements.ex · ζ)) ∧ (Subgroup.normalClosure (⋃ τ, Set.range (h τ))).topologicalClosure = connectedComponentOfOne D.G
  cm (E : Type) [Field E] [NumberField E] [Algebra K E] (χ) : Good E → Data.Abelian n α E χ → D.IsCM
  torus : Good D.M → D.IsCM → ∃ (χ : _) (z : _ → (D.M →+* ℂ) → ℂ) (c : connectedComponentOfOne D.G →ₜ* ((Σ i, Fin (n i)) → Circle)), Data.Abelian n α D.M χ ∧
    (∀ b, HasIsobaricInfinitesimalCharacter₂ (fun w => {χ b w}) fun τ => {z b τ}) ∧ Function.Injective c ∧ (∀ y i, spec y.1.1 i = Finset.univ.val.map fun a => (c y ⟨i, a⟩ : ℂ)) ∧
    Set.range c = cutOut {k | ∀ τ, ∑ b, k b * z b τ = 0}
variable {Λ σ D}

theorem base {gal ε} (r : SurjectiveParameterData Λ gal ε) (h : ∀ i, ST.NoFlow Λ (σ i) ∧ Corresponds Λ (σ i) (α i)) {φ : Λ.group →ₜ* D.G} (onto : Function.Surjective φ) (val : ∀ w i, (φ w).1 i = σ i w)
    {j : D.M →+* Qbar} (hj : ∀ w m, j (D.κ (φ w) m) = gal w (j m)) (E : Type) [Field E] [NumberField E] [Algebra K E] (gE : Good E) :
    ∃ (Λ' : LanglandsGroupTheory.Labels N E) (c : Λ'.group →ₜ* Λ.group) (e : E →+* Qbar), Res Λ Λ' c ∧ e.comp (algebraMap K E) = ε ∧ connectedComponentOfOne D.G ≤ (φ.comp c).1.range ∧
      (∀ x, x ∈ (φ.comp c).1.range ↔ ∀ m, j m ∈ Set.range e → D.κ x m = m) ∧ ST.LawIn n (fun i => SatakeSystemBackground.res E (α i)) ((φ.comp c).1.range.map D.G.subtype) := by
  obtain ⟨Λ', c, y, e, hc, he, hs, res⟩ := r.res E gE
  obtain ⟨G, law, mem⟩ := ST.st_law Λ' J n (fun i => (σ i).comp c) (fun i => SatakeSystemBackground.res E (α i)) fun i =>
    ⟨fun u t k => (h i).1 (c u) t (by rw [hc, k, mul_assoc, Z.real_comm, inv_mul_cancel_left]), res _ _ _ (h i).2⟩
  obtain rfl : G = (φ.comp c).1.range.map D.G.subtype := Subgroup.ext fun g => (mem g).trans
    ⟨fun ⟨u, k⟩ => ⟨_, ⟨u, rfl⟩, k ▸ funext (val _)⟩, fun ⟨_, ⟨u, rfl⟩, k⟩ => ⟨u, k ▸ funext (val _)⟩⟩
  have : Λ'.group.FiniteIndex := ⟨Λ'.index ▸ Module.finrank_pos.ne'⟩
  have : (Λ'.group.comap ((MulAut.conj y).toMonoidHom.comp Λ.group.subtype)).FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have : ((φ.comp c).1.range.comap φ.1).FiniteIndex := Subgroup.finiteIndex_of_le (H := Λ'.group.comap ((MulAut.conj y).toMonoidHom.comp Λ.group.subtype))
    fun w m => ⟨⟨_, m⟩, congrArg φ (Subtype.ext ((hc _).trans (by simp [mul_assoc])))⟩
  have : (φ.comp c).1.range.FiniteIndex := ⟨Subgroup.index_comap_of_surjective _ (f := φ.1) onto ▸ this.1⟩
  have le := scene.component_le (φ.comp c).1.range <| by
    rw [← Subgroup.comap_map_eq_self_of_injective D.G.subtype_injective (φ.comp c).1.range]
    exact (isCompact_iff_compactSpace.2 law.1).isClosed.preimage continuous_subtype_val
  refine ⟨Λ', c, e, res, he, le, fun x => ⟨?_, fun k => ?_⟩, law⟩
  · rintro ⟨u, rfl⟩ m ⟨x, k⟩
    exact j.injective ((hj _ _).trans (k ▸ (hs _).1 ⟨u, rfl⟩ x))
  · have : D.κ x ∈ (D.κ.comp (φ.comp c)).1.range := by
      rw [← IntermediateField.fixingSubgroup_fixedField (D.κ.comp (φ.comp c)).1.range]
      refine fun m => k m (scene.mem_range e _ fun s f => ?_)
      obtain ⟨u, rfl⟩ := (hs s).2 f
      exact (hj _ _).symm.trans (congrArg j (m.2 ⟨_, u, rfl⟩))
    obtain ⟨u, k⟩ := this
    have := mul_mem (show φ (c u) ∈ (φ.comp c).1.range from ⟨u, rfl⟩) (le ((D.ker ((φ (c u))⁻¹ * x)).1 (by rw [map_mul, map_inv, ← k]; exact inv_mul_cancel _)))
    rwa [mul_inv_cancel_left] at this

open Mult in
theorem mult [Footing] {ι} (hE : LanglandsGroupTheory.Equipped L) (hA : LanglandsGroupTheory.IsAbsolute N) (hι : FiniteCoverTheory.IsInfinite N ι) {φ} (S : IdentityComponentCover Λ σ D φ) :
    (∀ (E : Type) [Field E] [NumberField E] [Algebra K E] χ, Good E → Data.Abelian n α E χ → D.IsCM) ∧
    (Good D.M → D.IsCM → ∃ (χ : _) (z : _ → (D.M →+* ℂ) → ℂ) (c : connectedComponentOfOne D.G →ₜ* ((Σ i, Fin (n i)) → Circle)), Data.Abelian n α D.M χ ∧
    (∀ b, ExactTransfers.HasIsobaricInfinitesimalCharacter₂ (fun w => {χ b w}) fun τ => {z b τ}) ∧ Function.Injective c ∧ (∀ y i, spec y.1.1 i = Finset.univ.val.map fun a => (c y ⟨i, a⟩ : ℂ)) ∧
    Set.range c = cutOut {k | ∀ τ, ∑ b, k b * z b τ = 0}) := by
  refine ⟨fun E _ _ _ χ gE ⟨wa, ab⟩ x y => ?_, fun gE cm => ?_⟩
  · obtain ⟨Λ', c, res, le⟩ := S.ext E gE
    have := (Main.Top.numberFieldPlaces_residueCard_holds E).2.1
    have lin b : ∃ l : Λ'.group →ₜ* Circle, ∀ᶠ v in cofinite, ∀ w, Λ'.IsFrob v w → χ b v = l w := by
      obtain ⟨d, ρ, k⟩ := LFunctionPoles₂.s_rep (Λ := Λ') hA _ (((glob gE).covers.2.1 L Θ hE _).2 (wa b))
      obtain ⟨_, rfl : 1 = d⟩ := k.card.exists
      exact (exists_lin (ModelCorollaries.Statement.isChar_mat ρ)).imp fun l e => k.mono fun v k w f => by rw [← e, LFunctionPoles₂.trace_eq_sum, k.2 w f, Multiset.sum_singleton]
    choose l e using lin
    obtain ⟨u, hu⟩ := le x.2
    obtain ⟨w, hw⟩ := le y.2
    have k : (φ.comp c).1 ⁅u, w⁆ = 1 := Subtype.ext (funext fun i => (S.val _ i).trans (ST.eq_one_of_trace _ (by
      refine (ModelCorollaries.Statement.chebotarev (ModelCorollaries.Statement.isChar_mat ((σ i).comp c)) (isChar_sum fun b => l ⟨i, b⟩) ?_ _).trans (by simp [commutatorElement_def])
      filter_upwards [res _ _ _ (S.cor i), ab, eventually_all.2 e] with v r s e w f
      rw [LFunctionPoles₂.trace_eq_sum, r.2 w f, s i]
      exact Finset.sum_congr rfl fun b _ => e _ w f)))
    rw [map_commutatorElement, hu, hw, commutatorElement_eq_one_iff_mul_comm] at k
    exact Subtype.ext k
  obtain ⟨Λ', c, res, eq⟩ := S.top gE
  let r i : Rep (connectedComponentOfOne D.G) (n i) := ⟨.mk' (fun y => y.1.1 i) fun _ _ => rfl, (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  choose l e using fun i => exists_sum cm (ModelCorollaries.Statement.isChar_mat (r i))
  let C : connectedComponentOfOne D.G →ₜ* ((Σ i, Fin (n i)) → Circle) :=
    ⟨.mk' (fun y b => l b.1 b.2 y) fun _ _ => funext fun _ => map_mul .., continuous_pi fun _ => map_continuous _⟩
  let ψ : Λ'.group →ₜ* connectedComponentOfOne D.G := ⟨(φ.comp c).1.codRestrict _ fun w => eq.le ⟨w, rfl⟩, (φ.comp c).continuous.subtype_mk _⟩
  choose ρ hρ using fun b : Σ i, Fin (n i) => exists_line ((l b.1 b.2).comp ψ)
  choose β hβ using fun b => ModelCorollaries.Statement.exists_corresponds (ρ b)
  have cor b : Corresponds Λ' (ρ b) fun v => {(β b v).sum} := (hβ b).mono fun v k => ⟨k.1, fun w f => by simp only [← k.2 w f, hρ, Multiset.sum_singleton]⟩
  have wa b := ((glob gE).covers.2.1 L Θ hE _).1 (cor b).represents
  choose Y hY _ using fun b => (glob gE).systems.full _ (wa b)
  choose z hz _ using fun b => (Main.Top.exact_transfers_aux_one D.M).2.2.1 _ _ (hY b).2
  obtain ⟨p, hp, gen⟩ := s_hodge D.M hE hA hι Λ' ((glob gE).covers.2.2.1 hE hA hι Λ').1
  have val b τ ζ := (hρ b _).symm.trans (hp _ _ _ _ (cor b) (hz b) τ ζ)
  choose z hz' using fun b τ => Multiset.card_eq_one.1 ((Multiset.card_map ..).symm.trans (congrArg _ (val b τ 0)).symm)
  obtain rfl := funext₂ hz'
  have : CompactSpace (connectedComponentOfOne D.G) := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  refine ⟨_, z, C, ⟨wa, ?_⟩, hz, (injective_iff_map_eq_one C).2 fun y k => Subtype.ext (Subtype.ext (funext fun i => ST.eq_one_of_trace _ ((e i y).trans ?_))),
    fun y i => roots_eq (e i) y, (s_ann _ C.1.range (isCompact_range C.continuous).isClosed).symm.trans (congrArg cutOut (Set.ext fun k => ?_))⟩
  · filter_upwards [eventually_all.2 fun i => res _ _ _ (S.cor i), eventually_all.2 cor] with v s k i
    obtain ⟨w, f⟩ := (s i).1
    rw [← (s i).2 w f, show (σ i).comp c w = r i (ψ w) from (S.val _ i).symm, roots_eq (e i)]
    exact Multiset.map_congr rfl fun b _ => Multiset.singleton_inj.1 ((hρ ⟨i, b⟩ w).symm.trans ((k _).2 w f))
  · simp [show ∀ b, l i b y = 1 from fun b => congrFun k ⟨i, b⟩]
  let m : connectedComponentOfOne D.G →* Circle := .mk' (fun y => ∏ b, C y b ^ k b) (by simp [mul_zpow, Finset.prod_mul_distrib])
  have hm τ ζ : m (ψ (p τ (.ofAdd ζ))) = LanglandsGroupStatements.ex (∑ b, k b * z b τ) ζ := by
    rw [← ex_sum]
    exact (map_prod Circle.coeHom ..).trans (Finset.prod_congr rfl fun b _ => (Circle.coe_zpow ..).trans (congrArg (· ^ k b) (Multiset.singleton_inj.1 (val b τ ζ))))
  have e0 ζ : LanglandsGroupStatements.ex 0 ζ = 1 := by simp [LanglandsGroupStatements.ex]
  refine ⟨fun q τ => s_ex.inj (funext fun ζ => by rw [← hm, e0]; exact congrArg _ (q _ ⟨_, rfl⟩)), ?_⟩
  rintro q _ ⟨y, rfl⟩
  have := fun i => GaussianFoundations.Lie.IsLie.unitaryGroup (n := Fin (n i)) (K := ℂ)
  have : GaussianFoundations.Lie.IsLie (ST.UnitaryGroupProduct₂ n) := .pi
  have := GaussianFoundations.Lie.IsLie.subgroup D.G
  have := GaussianFoundations.Lie.IsLie.subgroup (connectedComponentOfOne D.G)
  have top := (gen _ ψ fun y => (eq.ge y.2).imp fun _ => Subtype.ext).trans (GaussianFoundations.Lie.component_eq_top.2 (isConnected_iff_connectedSpace.1 isConnected_connectedComponent))
  refine top.ge.trans (Subgroup.topologicalClosure_minimal (t := m.ker) _ (Subgroup.normalClosure_le_normal (Set.iUnion_subset fun τ => ?_))
    (isClosed_eq (continuous_finsetProd _ fun b _ => (l b.1 b.2).continuous.zpow _) continuous_const)) (Subgroup.mem_top y)
  rintro _ ⟨ζ, rfl⟩
  exact Subtype.ext ((hm τ ζ).trans (q τ ▸ e0 _))

end

theorem exists_surjectiveParameterData [Footing] (gd : Good K) : ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow)
    (N : GaussianFoundations.Integers.Cover Θ Z) (Λ : LanglandsGroupTheory.Labels N K) (gal : _) (ε : _), LanglandsGroupTheory.Equipped L ∧ LanglandsGroupTheory.IsAbsolute N ∧ SurjectiveParameterData Λ gal ε := by
  obtain ⟨W⟩ := MainStatements₂.world
  have fd := W.liftingCondition
  obtain ⟨L, _, _, _, _, S, hE, -, -, lab, -⟩ := W.built
  generalize W.M = M at fd S lab
  obtain ⟨Λ, c, ec, hc⟩ := lab K
  let gal : Λ.group →ₜ* GalQ := M.gal.comp ⟨Λ.group.subtype, continuous_subtype_val⟩
  refine ⟨L, _, ‹_›, _, M.Z, S.E.toCover, Λ, gal, M.ε K, hE, S.absolute, fun F _ _ _ _ => ?_, fun E _ _ _ gE => ?_, place gd M fd Λ c gal ec hc fun _ => rfl⟩
  · let := (M.ε K).toAlgebra
    let j : F →+* Qbar := (IsAlgClosed.lift : F →ₐ[K] Qbar)
    have ej (a : K) : j (algebraMap K F a) = M.ε K a := (IsAlgClosed.lift : F →ₐ[K] Qbar).commutes a
    obtain ⟨γ, eγ⟩ := ModelCorollaries.Statement.Galois.exists_restriction (E := K) j gal fun w a => by
      rw [ej]; exact (M.mem K w.1).1 (ec w ▸ (c w).2) a
    let b := Module.finBasis ℚ F
    refine ⟨j, γ, RingHom.ext ej, (M.frob K (Finset.univ.image fun i => j (b i))).mono fun v h w f => ?_, eγ⟩
    obtain ⟨σ, P, e, pr, ov, fr⟩ := h _ ((hc v w).1 f)
    have e' (m : F) : j (γ w m) = σ (j m) := by
      rw [eγ, ← b.sum_repr m]
      simp only [map_sum, map_rat_smul, ← e _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ec]
      rfl
    refine ⟨P.comap (RingOfIntegers.mapRingHom j), inferInstance, ⟨?_⟩, fun x => ?_⟩
    · rw [← ov, Ideal.under, Ideal.comap_comap]
      exact congrArg (P.comap ·) (RingHom.ext fun a => Subtype.ext (ej a).symm)
    · rw [Ideal.mem_comap, map_sub, map_pow]
      convert fr _ using 2
      exact Subtype.ext (e' x)
  · obtain ⟨Λ', c', ec', hc'⟩ := lab E
    obtain ⟨y, hy⟩ := ((fd.rules K).2.2.2 ⟨2, Nat.prime_two⟩).1.ex (((M.e _).comp (M.ε E)).comp (algebraMap K E))
    have hy : ∀ a, M.gal y (M.ε K a) = M.ε E (algebraMap K E a) := fun a => (M.e _).injective (hy a)
    have m : ∀ u ∈ M.H E, y⁻¹ * u * y ∈ M.H K := fun u hu => (M.mem K _).2 fun a => by
      simp only [map_mul, AlgEquiv.mul_apply, hy, (M.mem E u).1 hu]
      simp [← hy]
    have g (z) (h : z ∈ M.H K) : (c.symm ⟨z, h⟩).1 = z := by rw [← ec, c.apply_symm_apply]
    have u (w : Λ'.group) : w.1 ∈ M.H E := ec' w ▸ (c' w).2
    let r : Λ'.group →ₜ* Λ.group := ⟨((MulAut.conj y).symm.toMonoidHom.comp Λ'.group.subtype).codRestrict _ fun w => (congrArg (· ∈ Λ.group) (g _ (m _ (u w)))).mp (Subtype.prop _),
      Continuous.subtype_mk (show Continuous fun w : Λ'.group => y⁻¹ * w * y by fun_prop) _⟩
    have er (w) : gal (r w) = (M.gal y)⁻¹ * M.gal w * M.gal y := by rw [← map_inv, ← map_mul, ← map_mul]; rfl
    refine ⟨Λ', r, y, (M.gal y).symm.toRingEquiv.toRingHom.comp (M.ε E), fun _ => rfl, RingHom.ext fun a => by simp [← hy], fun s => ⟨?_, fun h => ?_⟩, fun d ρ a k => ?_⟩
    · rintro ⟨w, rfl⟩ x
      simp [er, (M.mem E _).1 (u w)]
    · obtain ⟨z, hz⟩ := M.onto (M.gal y * s * (M.gal y)⁻¹)
      refine ⟨c'.symm ⟨z, (M.mem E z).2 fun x => ?_⟩, ?_⟩
      · rw [hz]; exact (congrArg (M.gal y) (h x)).trans ((M.gal y).apply_symm_apply _)
      · rw [er, ← ec', c'.apply_symm_apply, hz]; group
    · have ch := (ModelCorollaries.Statement.isChar_mat ρ).comp c.symm.toMulEquiv.toMonoidHom c.symm.continuous
      obtain ⟨ψ, t, e⟩ := restricts (E := E) (φ := ⟨_, ch.continuous⟩) (γ := a) fd ⟨⟨d, ch⟩, ((LFunctionPoles₂.corresponds_iff.1 k).mono fun v h w f j => by
        rw [← h (c.symm w) ((hc _ _).2 (by simpa using f)), ← map_pow]; rfl), .inl gd⟩ gE y hy
      refine LFunctionPoles₂.corresponds_iff.2 (t.2.1.mono fun v h w f j => ?_)
      have := e _ (u (w ^ j))
      simp only [Automorphic.Curve.extend, u, m _ (u _), dite_true] at this
      rw [← h _ ((hc' v w).1 f), ← map_pow, show c' (w ^ j) = ⟨_, u (w ^ j)⟩ from Subtype.ext (ec' _), this]
      exact congrArg (fun w => (ρ w).1.trace) (Subtype.ext (g _ _).symm)

theorem scene [Footing] (gd : Good K) : ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow)
    (N : GaussianFoundations.Integers.Cover Θ Z) (Λ : LanglandsGroupTheory.Labels N K), LanglandsGroupTheory.Equipped L ∧ LanglandsGroupTheory.IsAbsolute N ∧ ∀ (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (σ : ∀ i, Rep Λ.group (n i)),
      (∀ i, ST.NoFlow Λ (σ i) ∧ Corresponds Λ (σ i) (α i)) → ∃ (D : Data n α) (φ : Λ.group →ₜ* D.G), D.Laws ∧ IdentityComponentCover Λ σ D φ ∧ ExactG D := by
  obtain ⟨L, _, _, Θ, Z, N, Λ, gal, ε, hE, hA, R⟩ := exists_surjectiveParameterData gd
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  obtain ⟨g, g₁, g₂⟩ := s_hodge K hE hA hι Λ ((glob gd).covers.2.2.1 hE hA hι Λ).1
  choose j γ hj us eq using R.galois
  refine ⟨L, _, ‹_›, Θ, Z, N, Λ, hE, hA, fun J _ n α σ k => ?_⟩
  obtain ⟨D, φ, law, onto, val, κ⟩ := s_data (fun K _ _ => s_zero K) s_field K hE hA hι Λ (fun M _ _ _ _ => ⟨γ M, us M⟩) J n α σ k
  have eq' (w m) : j D.M (D.κ (φ w) m) = gal w (j D.M m) := by rw [κ]; exact eq ..
  have b := base R k onto val eq'
  refine (fun S : IdentityComponentCover Λ σ D φ => ⟨D, φ, law, S, fun v a s => ?u, fun E _ _ _ gE => ?b, fun l s => ?h, (mult hE hA hι S).1, (mult hE hA hι S).2⟩) ⟨fun i => (k i).2, onto, val, fun E _ _ _ gE => ?_, fun gE => ?_⟩
  · obtain ⟨Λ', c, e, p, -, le, -⟩ := b E gE
    exact ⟨Λ', c, p, le⟩
  · obtain ⟨Λ', c, e, p, he, le, q, -⟩ := b D.M gE
    exact ⟨Λ', c, p, le_antisymm (fun x m => (D.ker x).1 (AlgEquiv.ext fun z => (q x).1 m z (scene.range_normal _ _ ((hj _).trans he.symm) z))) le⟩
  · obtain ⟨I, w, p, q⟩ := R.place v
    have p i := (s i).elim fun Y y => p _ (σ i) _ Y _ (k i).2 y.1 y.2
    refine ⟨q D.M _ (hj _) fun x m z => ?_, _, (φ w).2, funext fun i => by rw [spec, val, (p i).2]⟩
    rw [← eq', show φ x = 1 from Subtype.ext (funext fun i => (val x i).trans ((p i).1 x m)), map_one]; rfl
  · obtain ⟨Λ', c, e, -, he, -, q⟩ := b E gE
    exact ⟨_, e, _, (hj _).trans he.symm, q⟩
  · exact ⟨fun τ => φ.comp (g τ), fun τ ζ i => (congrArg (·.1.charpoly.roots) (val _ i)).trans (g₁ _ _ _ _ (k i).2 (s i) τ ζ), g₂ D.G φ onto⟩

open Glue in
theorem data [Footing] (gd : Good K) (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (ha : ∀ i, Normal (α i) ∧ ∀ᶠ v in cofinite, (α i v).card = n i) : ∃ D : Data n α, D.Laws ∧ ExactG D := by
  obtain ⟨L, _, _, Θ, Z, N, Λ, h, ab, s⟩ := scene gd
  choose σ k using fun i => normal Λ h ab (glob gd).covers.1 ((glob gd).covers.2.1 L Θ h) (ha i).1 (ha i).2
  obtain ⟨D, φ, laws, -, ex⟩ := s J n α σ k
  exact ⟨D, laws, ex⟩

open Glue in
theorem cuspidal [Footing] (gd : Good K) (π : ModelCorollaries.Statement.CuspFormAnyRank K) (E : Type) [Field E] [NumberField E] [Algebra K E] (gE : Good E) (k : ¬Lacunary π.params) :
    ∃ π' : ModelCorollaries.Statement.CuspFormAnyRank E, π'.params =ᶠ[cofinite] SatakeSystemBackground.res E π.params := by
  obtain ⟨L, _, _, Θ, Z, N, Λ, h, ab, s⟩ := scene gd
  obtain ⟨ρ, c, irr⟩ := ModelCorollaries.Statement.Forward.exists_rep Λ (glob gd).covers.1 h ab π
  obtain ⟨u, σ, nf, c', sq, -⟩ := ST.st_norm Λ _ ρ _ irr c
  obtain ⟨D, φ, -, sc, -⟩ := s Unit (fun _ => π.n) (fun _ => ST.tw π.params u) (fun _ => σ) fun _ => ⟨nf, c'⟩
  let τ : Rep D.G π.n := ⟨(Pi.evalMonoidHom _ ()).comp D.G.subtype, (continuous_apply ()).comp continuous_subtype_val⟩
  have val w : (τ (φ w)).1 = (σ w).1 := congrArg Subtype.val (sc.val w ())
  have key (Λ' : LanglandsGroupTheory.Labels N E) (e : Λ'.group →ₜ* Λ.group) (r : Res Λ Λ' e) :
      (∃ π' : ModelCorollaries.Statement.CuspFormAnyRank E, π'.params =ᶠ[cofinite] SatakeSystemBackground.res E π.params) ↔ Irr (σ.comp e) := by
    rw [cusp_iff Λ' h ab (glob gE).covers.1 (AllFieldCorollaries.converse (glob gE).covers.2.1) (r _ ρ _ c), irr_iff_mean irr.1, irr_iff_mean irr.1]
    exact iff_of_eq (congrArg (SteinbergRankThree.Full.Input.Mean · 1) (funext fun w => (sq _).symm))
  have iσ : Irr σ := (irr_iff_mean irr.1).2 (by simpa only [sq] using ST.Irr.mean irr)
  rw [← lacunary_tw _ u, ← lacunary_iff_not_lieIrreducible K D.G D.g _ τ _ D.equidistributed₂ (irr_mono iσ fun w => ⟨_, val w⟩) (D.roots.mono fun v k => k ())] at k
  obtain ⟨Λ', e, r, le⟩ := sc.ext E gE
  exact (key Λ' e r).2 (irr_mono k fun y => (le y.2).imp fun w (x : φ (e w) = y) => (val _).symm.trans congr((τ $x).1))

end GeneralLinearForms.Link.SatoTateComponents.SatoTateComponentsGoodField
