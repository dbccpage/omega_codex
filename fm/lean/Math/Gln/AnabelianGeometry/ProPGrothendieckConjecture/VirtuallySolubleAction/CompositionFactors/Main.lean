import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Specialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Subquotient.Annihilator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.CocycleRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open Module Submodule Finsupp
section
variable {p : ℕ} [Fact p.Prime] {O V Γ : Type} [Group O] [TopologicalSpace O] [Group V] [TopologicalSpace V] [Group Γ] (r : Γ →* MulAut O)
variable (p) in
def ruP (g : Γ) : End ℂ_[p] (O → ℂ_[p]) := LinearMap.funLeft _ _ (r g)
omit [TopologicalSpace O] in
theorem rAn_ruP : rAn (ruP p r) := ⟨by rw [ruP, map_one]; rfl, fun g k => by rw [ruP, map_mul]; rfl⟩
variable {r} {N : Set (O → O)} {ψ : Pt p O} {S' S T' T : Submodule ℂ_[p] (O → ℂ_[p])}
theorem coboundaries_cocycles_invariant_and_le (c : Continuous ψ) (h : ∀ k, Continuous (r k) ∧ ∀ y, ψ (r k y) = ψ y) : isGroupInvariantSubmodule (ruP p r) (TwistedCoboundaries ψ) ∧ isGroupInvariantSubmodule (ruP p r) (ContinuousTwistedCocycles ψ) ∧ TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ :=
  ⟨fun g _ m => (span_le (p := (TwistedCoboundaries ψ).comap (ruP p r g))).2 (by rintro _ rfl; exact subset_span (funext fun y => congrArg (· - 1) ((h g).2 y))) m,
    fun g c m => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (h g).1, fun u v => show c (r g _) = c (r g u) + _ * c (r g v) by rw [map_mul, (mem_Zc_iff_continuous_cocycle.1 m).2, (h g).2]⟩, span_le.2 (by rintro _ rfl; exact character_sub_one_mem_Zc c)⟩
omit [TopologicalSpace O] [TopologicalSpace V] in
theorem Dw_comp_monoidHom {Ψ : Pt p V} {l D} (h : IsDerivationAlong₅ Ψ l D) (j : O →* V) : IsDerivationAlong₅ (Ψ.comp j) (l ∘ j) D := ⟨h.1, fun a u v x y => h.2 (fun n => (a n).mapDomain j) u v
  (x.congr fun n => (sum_mapDomain_index (h := fun y (c : ℤ) => c * Ψ y) (by simp) (by simp [add_mul])).symm) (y.congr fun n => (sum_mapDomain_index (h := fun y (c : ℤ) => c * (Ψ y * l y)) (by simp) (by simp [add_mul])).symm)⟩
variable (e : N = Set.range fun k => ⇑(r k))
include e
theorem stable_iff_isGroupInvariantSubmodule : IsStableCocycleSubmodule N ψ S ↔ TwistedCoboundaries ψ ≤ S ∧ S ≤ ContinuousTwistedCocycles ψ ∧ isGroupInvariantSubmodule (ruP p r) S := by rw [e, IsStableCocycleSubmodule, Set.forall_mem_range]; rfl
theorem Cn_iff_simpleSubquotient_between : IsSimpleStep₃ N ψ S' S ↔ TwistedCoboundaries ψ ≤ S' ∧ S ≤ ContinuousTwistedCocycles ψ ∧ isSimpleSubquotient (ruP p r) S' S := by
  simp only [IsSimpleStep₃, stable_iff_isGroupInvariantSubmodule e]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a.1, b.2.1, a.2.2, b.2.2, c, fun T t x y => d T ⟨a.1.trans x.le, y.trans b.2.1, t⟩ x y⟩, fun ⟨a, b, c, d, l, f⟩ => ⟨⟨a, l.le.trans b, c⟩, ⟨a.trans l.le, b, d⟩, l, fun T t => f T t.2.2⟩⟩
omit [TopologicalSpace O] in
theorem annihilator_subset_iff_annihilatesSubquotient : an N S' S ⊆ an N T' T ↔ ∀ b, annihilatesSubquotient (ruP p r) S' S b → annihilatesSubquotient (ruP p r) T' T b := by
  classical
  have k : ∀ S' S b, mapDomain (fun k => ⇑(r k)) b ∈ an N S' S ↔ annihilatesSubquotient (ruP p r) S' S b := fun S' S b => (and_iff_right (e ▸ (Finset.coe_subset.2 mapDomain_support).trans (by simp))).trans
    (forall₂_congr fun c _ => by rw [sum_mapDomain_index (by simp) (by simp [add_smul]), r_ap]; rfl)
  refine ⟨fun h b m => (k _ _ b).1 (h ((k _ _ b).2 m)), fun h b m => ?_⟩
  obtain ⟨b, -, rfl⟩ := (lmapDomain_supported ℂ_[p] ℂ_[p] (fun k => ⇑(r k)) Set.univ).ge (show b ∈ supported _ _ _ from Set.image_univ ▸ e ▸ m.1)
  exact (k _ _ b).2 (h b ((k _ _ b).1 m))
end
theorem productStepKilledAlongDirection_of (dx : GenericPointDerivations₂) (kw : StepsDeterminedByTraces) : ProductStepKilledAlongDirection := by
  rintro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 O le op U U' h h' K lK S Ψ _ ω A' A l m hS gp rfl eω n cn sb hl hm
  replace kw := kw p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O le op K lK
  obtain ⟨W, w, cr⟩ := exists_characteristic_le_of_proPSurfaceGroup h2 h3 ⟨O, op⟩
  obtain ⟨r, e, hr⟩ := ((deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O le op).2 W w cr).2.2 K lK
  obtain ⟨-, -, -, _, x, -, -, -, f6⟩ := (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 O O op op).1
  have z : ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → (fun y : U × U' => l y.2 - l y.1) ∈ ContinuousTwistedCocycles (1 : Pt p _) := fun l o => mem_Zc_iff_continuous_cocycle.2 ⟨by have := o.1; fun_prop, fun u v => by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, o.2.2 _ u.1.2 _ v.1.2, o.2.2 _ (h' u.2.2) _ (h' v.2.2), MonoidHom.one_apply]; ring⟩
  have z0 : ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → l 1 = 0 := fun l o => by simpa using o.2.2 1 (one_mem _) 1 (one_mem _)
  replace dx := dx p _ (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 U U' (Subgroup.isOpen_mono (h.trans h') op) (Subgroup.isOpen_mono h op)).2.1 S Ψ _ (z l hl) _ (z m hm) gp
  obtain ⟨s, t, o, D, hD⟩ := hS.elim dx.2 fun u => ⟨1, 0, .inl one_ne_zero, by simpa using dx.1 u⟩
  have cω : Continuous ω := eω ▸ gp.2.1.comp ((continuous_inclusion (h.trans h')).prodMk (continuous_inclusion h))
  obtain ⟨b1, b2, b3⟩ := coboundaries_cocycles_invariant_and_le cω fun k => ⟨(hr k).1, (hr k).2.2 ω cω⟩
  have := i1_fd x f6 ω
  obtain ⟨B', B, l1, l2, sp, j⟩ := jordanHolder_exists_simple_annihilates_iff (rAn_ruP r) ((Cn_iff_simpleSubquotient_between e).1 cn).2.2 b1 b2 b3 ((annihilator_subset_iff_annihilatesSubquotient e).1 sb)
  obtain ⟨k1, k2⟩ := kw ω B' B cω n ((Cn_iff_simpleSubquotient_between e).2 ⟨l1, l2, sp⟩)
  refine ⟨s, t, o, D, by convert Dw_comp_monoidHom hD (.inr _ _) using 1; ext y; simp [z0 l hl, z0 m hm], fun k mk => ?_⟩
  rw [← (k1 _ A' A (gp.2.1.comp (continuous_const.prodMk (continuous_inclusion h))) cn).1 (((annihilator_subset_iff_annihilatesSubquotient e).2 fun b => (j b).1).antisymm ((annihilator_subset_iff_annihilatesSubquotient e).2 fun b => (j b).2)) k mk]
  refine (k2 0 (zero_mem _) D ?_).1 ((k2 0 (zero_mem _) 0 ⟨by simp, fun a u v _ y => by simpa using y⟩).2 fun _ _ => rfl) k mk
  convert Dw_comp_monoidHom hD ((Subgroup.inclusion (h.trans h')).prod (Subgroup.inclusion h)) using 1
  ext y; simp
theorem compositionFactors_of_stepsDeterminedByTraces (kw : StepsDeterminedByTraces) (ts : TensorAtIndependentPointsSimple) (ry : ProductStepKilledAlongDirection) : RU' := by
  classical
  rintro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le oU O h op C' C D rC' rC rD lc tC' tC
  replace kw := kw p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (h.trans le) op
  replace ts := ts p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (h.trans le) op
  replace ry := ry p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (h.trans le) op U O le_rfl h
  have ke := (deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (h.trans le) op).2
  have fO := (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 O O op op).1
  have fV := (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 U O oU op).2.1
  obtain ⟨_, _, _, uv⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 O op
  obtain ⟨W, w, cr⟩ := exists_characteristic_le_of_proPSurfaceGroup h2 h3 ⟨O, op⟩
  generalize κ.range = G at *
  obtain ⟨O₁, d, c1, H⟩ := ev_and₂ (ev_and₂ (ev_and₂ rC'.2 rC.2) rD.2) (ev_and₂ tC' tC)
  refine ⟨O₁ ⊓ W, d, cr_inf₂ c1 cr, ?_⟩
  rintro O' l d' ld c' S Ψ hS gp ⟨ω, o1, o2⟩ A sA
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, -⟩ := H O' (l.trans inf_le_left) d' ld c'
  obtain ⟨-, t1, t2⟩ := H O' (l.trans inf_le_left) (d' + 1) (by omega) c'
  obtain ⟨n1, -, n2⟩ := ke O' (l.trans (inf_le_right.trans w)) c'
  have lK := (dr_le_self d').trans n1
  rw [dr_succ] at t1 t2
  generalize dr (HomologyTrivialStabilizer p G O') d' = K at *
  have i : ⁅K, K⁆ ≤ K := K.map_subtype_commutator ▸ Subgroup.map_subtype_le _
  obtain ⟨r, e, hr⟩ := n2 K lK
  obtain ⟨r', e', hr'⟩ := n2 _ (i.trans lK)
  obtain ⟨ω, o1, o2⟩ : ∃ ω : Pt p U, (∀ y, ω (Subgroup.inclusion h y) = 1) ∧ ∀ θ : Pt p O, Continuous θ → ω.coprod θ ∈ S ∧ Continuous (ω.coprod θ) := by
    rcases hS with ⟨⟨φ, -, rfl⟩, -⟩ | rfl
    · exact ⟨ω, fun y => by simpa using DFunLike.congr_fun o1 y, fun θ c => ⟨o2 θ c, (o2 θ c).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun θ c => ⟨trivial, continuous_const.mul (c.comp continuous_snd)⟩⟩
  obtain ⟨-, ⟨_, -⟩, pt, -⟩ := boundedRingNoetherianFactorial_holds p O fO
  obtain ⟨θ, hθ⟩ := pt ⊥ inferInstance
  have := fO.1
  let j₁ : O →* U × O := (MonoidHom.inl _ _).comp (Subgroup.inclusion h)
  let j₃ : O →* U × O := (Subgroup.inclusion h).prod (Subgroup.inclusion le_rfl)
  have q1 : Continuous j₁ := (continuous_inclusion h).prodMk continuous_const
  have q2 : Continuous (MonoidHom.inr U O) := continuous_const.prodMk continuous_id
  have q3 : Continuous j₃ := (continuous_inclusion h).prodMk continuous_id
  have sz : ∀ θ : Pt p O, Continuous θ → ∀ φ ∈ BoundedCharacterFunctions p (U × O), φ Ψ = 0 → φ (ω.coprod θ) = 0 := fun θ c φ m z => by_contra fun n => gp.2.2 (φ · ≠ 0) ⟨φ, m, ⟨_, (o2 θ c).1, (o2 θ c).2, n⟩, fun _ _ _ => id⟩ z
  have ge : ∀ j : O →* U × O, Continuous j → (∀ θ : Pt p O, (ω.coprod θ).comp j = θ) → SpecialisesTrivialAlong j₁ j Ψ ∧ ∀ R, HoldsOffThinSet R → R (Ψ.comp j) := fun j c k =>
    ⟨⟨_, (o2 _ θ.2).2, sz _ θ.2, MonoidHom.ext fun y => by simp [j₁, o1], fun φ m z => by
      rw [k] at z
      exact (congrArg (vl ⟨Ψ.comp j, gp.2.1.comp c⟩) (show bq m = 0 from hθ.le z)).trans (map_zero _)⟩, fun R ⟨φ, m, ⟨θ, _, x, n⟩, y⟩ => y _ trivial (gp.2.1.comp c) fun z =>
      n (k θ ▸ sz θ x _ ((boundedRingNoetherianFactorial_holds p _ fV).2.2.2.2.2 O j (·.comp j) 1 (IsLocallyConstant.const _) c (fun _ _ => by simp) φ m) z)⟩
  obtain ⟨i2, g2⟩ := ge _ q2 fun θ => MonoidHom.ext fun y => by simp
  obtain ⟨i3, g3⟩ := ge _ q3 fun θ => MonoidHom.ext fun y => show ω (Subgroup.inclusion h y) * θ y = θ y by rw [o1, one_mul]
  have e3 : Ψ.comp j₁ * Ψ.comp (.inr _ _) = Ψ.comp j₃ := MonoidHom.ext fun y => (Ψ.map_mul _ _).symm.trans (congrArg Ψ (Prod.ext (mul_one _) (one_mul _)))
  change IsStableCocycleSubmodule _ (Ψ.comp j₁) A at sA
  change HasUniqueSplitting _ (Ψ.comp j₁) (Ψ.comp (.inr _ _)) A _ _ (D (Ψ.comp j₁ * Ψ.comp (.inr _ _)))
  intro T F hF hT
  rw [e3] at hF hT
  obtain ⟨-, -, -, _, x, -, -, -, f6⟩ := fO
  have fd := i1_fd (p := p) x f6
  have bz := fun (ψ : Pt p O) (c : Continuous ψ) => coboundaries_cocycles_invariant_and_le c fun k => ⟨(hr k).1, (hr k).2.2 ψ c⟩
  have c2 := gp.2.1.comp q2
  have c3 := gp.2.1.comp q3
  have main : ∀ Y D', Y ≤ C (Ψ.comp (.inr _ _)) → IsStableCocycleSubmodule (rs K O) (Ψ.comp (.inr _ _)) Y → IsStableCocycleSubmodule (rs K O) (Ψ.comp j₃) D' → (∀ c ∈ Y, F c ≤ D') → (∀ S', IsSimpleStep₃ (rs ⁅K, K⁆ O) (Ψ.comp (.inr _ _)) S' Y → R2' U (rs ⁅K, K⁆ O) (Ψ.comp (.inr _ _)) S' Y) →
      ∀ v ∈ A, ∀ c ∈ Y, T v c ∈ D' := fun Y D' y sY sD f t => by_contra fun ne => by
    rw [stable_iff_isGroupInvariantSubmodule e] at sA sY sD
    have := finiteDimensional_of_le sA.2.1
    have := finiteDimensional_of_le sY.2.1
    have cf : ∀ {Z ψ n α}, Z ≤ ContinuousTwistedCocycles ψ → rCf (n := n) (ruP p r) Z α → IsSimpleCocycleCoefficientModule (fun k => r k) ψ α := fun l c => ⟨c.1, fun i j => (c.2 i j).imp fun _ o => ⟨l o.1, o.2⟩⟩
    obtain ⟨Y', sp, y1, y2⟩ := r_core (rAn_ruP r) (bz _ (gp.2.1.comp q1)).1 sA.2.2 sY.2.2 sD.2.2 (bz _ c3).2.1 sA.1 sD.2.1 (fun n m α β c =>
      ⟨fun c' => (ts K lK _ _ _ _ Ψ n m α β (fun k => (hr k).2.1) fV q1 q2 gp.2.1 (.inl i2) (cf sA.2.1 c) (cf sY.2.1 c')).1, fun c' => (ts K lK _ _ _ _ Ψ n m α β (fun k => (hr k).2.1) fV q1 q3 gp.2.1 (.inl i3) (cf sA.2.1 c) (cf le_rfl c')).2⟩) T
      (fun v m c o => ⟨(hT v m c (y o)).1, fun k => (hT v m c (y o)).2.1 (.inl k) ▸ zero_mem _, fun k => f c o ((hT v m c (y o)).2.2 _ (e.ge ⟨k, rfl⟩))⟩) ne
    have ep : ruP p r ∘ Subgroup.inclusion i = ruP p r' := funext fun k => congrArg (LinearMap.funLeft _ _) (funext fun y => Subtype.ext (((hr _).2.1 y).trans ((hr' k).2.1 y).symm))
    obtain ⟨A', u, sp'⟩ := r_top (P := ruP p r') (ep ▸ fun k => sp.1 _) (ep ▸ fun k => sp.2.1 _) sp.2.2.1
    have cn := (Cn_iff_simpleSubquotient_between e').2 ⟨fun c m => u (y1 c (sY.1 m) fun v o => (hT v o c (y (sY.1 m))).2.1 (.inr m) ▸ zero_mem _), sY.2.1, sp'⟩
    obtain ⟨l, m, hl, hm, k⟩ := t A' cn
    obtain ⟨s, t, o, δ, dw, z⟩ := ry _ (i.trans lK) S Ψ _ _ A' Y l m hS gp rfl rfl (g3 _ (th_ne uv.2.1)) cn ((annihilator_subset_iff_annihilatesSubquotient e').2 fun b k c m => u (by
      have := y2 (b.mapDomain (Subgroup.inclusion i)) (fun g o => by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support o)
        obtain ⟨y, a, b⟩ := K.map_subtype_commutator.ge g.2
        exact (Subtype.ext b : y = Subgroup.inclusion i g) ▸ a) (fun c m => by rw [linearCombination_mapDomain, ep]; exact sD.1 (k c m)) c m
      rwa [linearCombination_mapDomain, ep] at this)) hl hm
    have zc : ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ (↑) ∈ ContinuousTwistedCocycles (1 : Pt p O) := fun l o => mem_Zc_iff_continuous_cocycle.2 ⟨o.1.comp continuous_subtype_val, fun u v => by simp [o.2.2 _ (h u.2) _ (h v.2)]⟩
    have := k s t (((kw _ (i.trans lK) _ A' Y c2 (g2 _ (th_ne uv.2.1)) cn).2 _ (add_mem (smul_mem _ s (zc l hl)) (smul_mem _ t (zc m hm))) δ dw).2 z)
    exact o.elim (· this.1) (· this.2)
  intro v m c o
  rw [hF]
  refine ⟨main _ _ le_rfl (s2 _ c2) (s3 _ c3) (fun c _ => hF c ▸ inf_le_left) (g2 _ t2) v m c o, ?_⟩
  split_ifs with k
  · exact main _ _ (lc _) (s1 _ c2) ((stable_iff_isGroupInvariantSubmodule e).2 ⟨le_rfl, (bz _ c3).2.2, (bz _ c3).1⟩) (fun c k => by rw [hF, if_pos k]; exact inf_le_right) (g2 _ t1) v m c k
  · trivial
end ProPGrothendieck.VirtuallySolubleAction
