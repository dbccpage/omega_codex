import Gln.GaussianModel.Cohomology.Lifting.LargeDegrees
import Gln.GaussianModel.Cohomology.Lifting.Family

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function CategoryTheory Filter
open scoped PowerSeries
variable {k K σ ι R F : Type} [Field k] [Field K] [Fintype ι] [Ring R] [Norm R] [Neumann R] [Ring F] [Norm F] [Neumann F]

theorem series_smul {V : Type} [AddCommGroup V] [Module R⟦X⟧ V] (p : R⟦X⟧) (v : V) : ∃ w : V, (.X : R⟦X⟧) • w = p • v - PowerSeries.C p.constantCoeff • v :=
  let ⟨q, e⟩ := PowerSeries.X_dvd_iff.2 (by simp : (p - .C p.constantCoeff).constantCoeff = 0); ⟨q • v, by rw [smul_smul, ← e, sub_smul]⟩

theorem realDim_generic_le {V S G : Type} [AddCommGroup V] [Module R⟦X⟧ V] [Module.Finite R⟦X⟧ V] [AddCommGroup S] [Module R S] [AddCommGroup G] [Module F G]
    {u : V →ₛₗ[PowerSeries.constantCoeff (R := R)] S} (h : IsInduced u) {φ : R⟦X⟧ →+* F} (f : V →ₛₗ[φ] G) (top : Submodule.span F (.range f) = ⊤) :
    rdim F G ≤ rdim R S := by
  let : Module R V := .compHom V (PowerSeries.C (R := R))
  let T : V →ₗ[R] V := ⟨⟨((.X : R⟦X⟧) • ·), smul_add _⟩, fun r v => show (.X : R⟦X⟧) • PowerSeries.C r • v = PowerSeries.C r • (.X : R⟦X⟧) • v by
    rw [smul_smul, smul_smul, (PowerSeries.commute_X _).eq]⟩
  let w : V →ₛₗ[PowerSeries.constantCoeff (R := R)] V ⧸ T.range := ⟨T.range.mkQ.toAddHom, fun p v => (Submodule.Quotient.eq _).2 (series_smul p v)⟩
  obtain ⟨n, v, gen⟩ := Module.Finite.exists_fin (R := R⟦X⟧) (M := V)
  let π := Fintype.linearCombination R v
  have := h.finite
  have b : linearMapRealRank (T.range.mkQ ∘ₗ π) ≤ rdim R S := by
    have s : Surjective (h.lift w) := T.range.mkQ_surjective.forall.2 fun v => ⟨_, h.lift_apply w v⟩
    have := Module.Finite.of_surjective _ s
    exact (realDim_le_of_injective (Submodule.subtype _) Subtype.val_injective).trans (realDim_le_of_surjective _ s)
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨A, le, _, big⟩ : ∃ A ≤ (T.range.mkQ ∘ₗ π).ker, Module.Finite R A ∧ rdim R (T.range.mkQ ∘ₗ π).ker - ε < rdim R A := by
    obtain l | l := lt_or_ge (rdim R (T.range.mkQ ∘ₗ π).ker - ε) 0
    · exact ⟨⊥, bot_le, inferInstance, l.trans_le realModuleDim_nonneg⟩
    obtain ⟨A, _, -, lt⟩ := exists_subspace (R := R) (M := (T.range.mkQ ∘ₗ π).ker) (c := .ofReal (rdim R (T.range.mkQ ∘ₗ π).ker - ε))
      (by rw [moduleDim_eq_realDim, ENNReal.ofReal_lt_ofReal_iff_of_nonneg l]; linarith)
    rw [moduleDim_eq_realDim, ENNReal.ofReal_lt_ofReal_iff_of_nonneg l] at lt
    exact ⟨_, Submodule.map_subtype_le _ A, inferInstance, lt.trans_eq (realModuleDim_congr (Submodule.equivSubtypeMap _ A))⟩
  obtain ⟨s, sec⟩ := A.mkQ.exists_rightInverse_of_surjective A.range_mkQ
  let W := Submodule.span R⟦X⟧ (.range (π ∘ s))
  have all (z) : z ∈ W := by
    refine (Submodule.Quotient.mk_eq_zero W).1 ((Module.Finite.fg_top (R := R⟦X⟧) (M := V ⧸ W)).eq_bot_of_le_jacobson_smul ?_ |>.le trivial)
    conv_lhs => rw [← W.range_mkQ, LinearMap.range_eq_map, ← gen]
    refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    obtain ⟨z, e : (.X : R⟦X⟧) • z = _⟩ := (Submodule.Quotient.mk_eq_zero _).1 (le ((Submodule.Quotient.eq A).1 congr($sec (A.mkQ (Pi.single i 1))).symm))
    have : W.mkQ (v i) = (.X : R⟦X⟧) • W.mkQ z := by
      rw [← map_smul, e, map_sub, map_sub, (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨_, rfl⟩) |> show W.mkQ (π (s _)) = 0 → W.mkQ (π (s _)) = 0 from id]; simp [π]
    refine show W.mkQ (v i) ∈ Ring.jacobson R⟦X⟧ • (⊤ : Submodule R⟦X⟧ (V ⧸ W)) from this ▸ Submodule.smul_mem_smul (Ideal.jacobson_bot (R := R⟦X⟧) ▸ Ideal.mem_jacobson_iff.2 fun y => ?_) trivial
    obtain ⟨c, e⟩ := (PowerSeries.isUnit_iff_constantCoeff (φ := y * .X + 1).2 (by simp)).exists_left_inv
    exact ⟨c, sub_eq_zero.2 (by rwa [mul_assoc, ← mul_add_one])⟩
  let g : (_ ⧸ A) →ₛₗ[φ.comp PowerSeries.C] G := ⟨f.toAddHom.comp (π ∘ₗ s).toAddHom, fun r a => (congrArg f ((π ∘ₗ s).map_smul r a)).trans (f.map_smulₛₗ (.C r) _)⟩
  have l : W ≤ (Induced.lift g).range.comap f := Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ⟨_, Induced.lift_of g a⟩)
  have := realDim_le_of_surjective (Induced.lift g) (LinearMap.range_eq_top.1 (top_unique (top.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun z => l (all z))))))
  rw [Induced.realModuleDim_induced] at this
  linarith [realDim_add_of_exact (LinearMap.exact_subtype_mkQ A) Subtype.val_injective A.mkQ_surjective, realDim_ker_add_lrank (T.range.mkQ ∘ₗ π)]

variable {X : Variety k} {Y : Variety K} {Λ Λ' : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra K Λ'] [Algebra k R] [Algebra K F]

@[simp] theorem residue_apply (p : Λ⟦X⟧) : residue k Λ p = p.constantCoeff := rfl

abbrev pullSystem (s : X.System σ) (f : Map Y X) : Y.System σ := ⟨f.deg s.deg, (f.ring <| s.val ·), fun _ => f.map_mem (s.mem _), f.irr_le.trans <|
  Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono s.irr_le).trans <| (Ideal.map_radical_le _).trans (by rw [Ideal.map_span, ← Set.range_comp]; rfl)⟩

variable (k Λ) in
def constant : Λ →ₐ[k] Λ⟦X⟧ := ⟨PowerSeries.C, fun _ => PowerSeries.algebraMap_apply.symm⟩

open Classical in
def Pres.fibre (p : Pres X Λ ι) (S : X.System (Fin 2)) (t : Λ) : Pres X Λ ι := ⟨p.deg, p.rels ∪ .range (Pi.single · (S.eqn t)), by
  rintro r (m | ⟨i, rfl⟩)
  · exact p.homog r m
  refine ⟨S.deg, fun j => ?_⟩
  simp only [Pi.single_apply]; split
  exacts [sub_mem (Mod.tmul_mem_times (M := X.O) (S.mem _) _) (Mod.tmul_mem_times (M := X.O) (S.mem _) _), zero_mem _]⟩

theorem Pres.holds_fibre {p : Pres X Λ ι} {S : X.System (Fin 2)} {t : Λ} {θ : Arrow X Λ Y Λ'} (z : θ.ring (S.eqn t) = 0) (E x) :
    ((p.fibre S t).map θ).Holds E x ↔ (p.map θ).Holds E x := by
  classical
  simp [Holds, fibre, or_imp, forall_and, Pi.apply_single (fun _ => θ.ring), z, ev_apply]

def spanned (j : Map Y X) (G : Y.Rep F) (y : ι → G) (g : X.G) : AddSubmonoid G := .closure {m | ∃ f ∈ X.deg g, ∃ l i, j.ring f • G.act l (y i) = m}

theorem map_spanned {j : Map Y X} {G G' : Y.Rep F} {y : ι → G} {g m} (u : G ⟶ G') (h : m ∈ spanned j G y g) : u m ∈ spanned j G' (u <| y ·) g :=
  AddSubmonoid.closure_induction (fun _ ⟨f, m, l, i, e⟩ => AddSubmonoid.subset_closure ⟨f, m, l, i, by simp [← e]⟩) (by simp) (by simp +contextual [add_mem]) h

theorem Presents.eventually_realModuleDim_le_chi [X.Projective] {E : X.Rep R} {x : ι → E} {p} (h : Presents E x p) {I : Ideal X.A} [X.Homog I] (kill : I • (⊤ : Submodule X.A E) = ⊥)
    (s : (E.pull (X.cutMap I)).IsSheaf) (a : X.G) : ∀ᶠ n : ℕ in atTop, rdim R (E.Part (a + n • X.pol)) ≤ (E.pull (X.cutMap I)).chi (a + n • X.pol) := by
  suffices H : ∀ g : X.G, Injective ((E.pull (X.cutMap I)).toH.part g) → (E.pull (X.cutMap I)).Fine g → rdim R (E.Part g) ≤ (E.pull (X.cutMap I)).chi g by
    filter_upwards [(h.pull _).eventually_injective s (pullSystem X.coordinates (X.cutMap I)) (X.polarises_pol.cut I) a, s.eventually (X.polarises_pol.cut I).ample a]
      with n i r using H _ i r.fine
  intro g inj fine
  have := s.finite 0 g
  let w : E.Part g →ₗ[R] (E.pull (X.cutMap I)).Part g := ⟨⟨fun m => ⟨_, (X.cutMap I).toPull_mem m.2⟩, fun _ _ => Rep.Part.ext (map_add ..)⟩, fun _ _ => rfl⟩
  exact (realDim_le_of_injective ((E.pull (X.cutMap I)).toH.part g ∘ₗ w)
    (inj.comp ((injective_iff_map_eq_zero w).2 fun m z => Rep.Part.ext (kill.le ((E.toPull_cut_eq_zero I).1 congr(($z).1)))))).trans fine.chi.ge

theorem eventually_special [X.Projective] {S : X.System (Fin 2)} {p : Pres X R⟦X⟧ ι} (s : (p.map (.of S.fromSpecial (residue k R))).rep.IsSheaf) {E : X.Rep R} {x}
    (h : Presents E x ((p.fibre S .X).along (residue k R))) (a : X.G) :
    ∀ᶠ n : ℕ in atTop, rdim R (E.Part (a + n • X.pol)) ≤ (p.map (.of S.fromSpecial (residue k R))).rep.chi (a + n • X.pol) := by
  classical
  have l := h.pull S.fromSpecial
  rw [Pres.map_map] at l
  replace l := (l.congr (q := p.map (.of S.fromSpecial (residue k R))) (.refl _) rfl (Pres.holds_fibre (special_eqn S R))).like_rep
  have z (i) : S.val 1 • x i = 0 := by
    simpa [Pi.apply_single (fun _ => (Arrow.of (.id X) (residue k R)).ring), System.eqn] using h.holds _ ⟨_, .inr ⟨i, rfl⟩, rfl⟩
  refine (h.eventually_realModuleDim_le_chi ?_ (l.symm.isSheaf s) a).mono fun _ le => le.trans_eq (by simp only [Rep.chi, l.dimH])
  refine Submodule.le_annihilator_iff.1 ((Ideal.span_singleton_le_iff_mem _).2 (Submodule.mem_annihilator.2 (h.onto.forall.2 fun r _ => ?_)))
  simp only [ev_apply, Finset.smul_sum, ← map_smul (scal _ _), z, map_zero, Finset.sum_const_zero]

namespace Family
variable [Algebra k K] [Algebra k F] [IsScalarTower k K F] [Unique σ] {t : σ → K} (𝒳 : Family k t) (φ : R⟦X⟧ →ₐ[k] F)

@[simps] def toGeneric (φ : Λ →ₐ[k] F) : Arrow 𝒳.X Λ 𝒳.Y F := ⟨𝒳.j, φ, fun c => ⟨_, 𝒳.linear.commutes c, (φ.commutes c).trans (IsScalarTower.algebraMap_apply ..)⟩⟩

variable (R) in
abbrev toSpecial : Arrow 𝒳.X R⟦X⟧ 𝒳.P R := .of 𝒳.fromSpecial (residue k R)

variable {φ} (var : φ .X = algebraMap K F (t default))
include var

theorem generic_eqn : (𝒳.toGeneric φ).ring (𝒳.x.line.eqn .X) = 0 := by
  simp [System.eqn, 𝒳.generic.ring_val, var, Algebra.algebraMap_eq_smul_one, smul_tmul]

theorem eventually_realModuleDim_le_chi_special {p : Pres 𝒳.X R⟦X⟧ ι} (s : (p.map (𝒳.toSpecial R)).rep.IsSheaf) {G : 𝒳.Y.Rep F} {y : ι → G} (mem : ∀ i, y i ∈ G.deg (-𝒳.j.deg p.deg))
    (holds : (p.map (𝒳.toGeneric φ)).Holds G y) (a : 𝒳.X.G) : ∀ᶠ n : ℕ in atTop,
      (∀ m ∈ G.deg (𝒳.j.deg (a + n • 𝒳.X.pol)), m ∈ spanned 𝒳.j G y (a + n • 𝒳.X.pol + p.deg)) →
        rdim F (G.Part (𝒳.j.deg (a + n • 𝒳.X.pol))) ≤ (p.map (𝒳.toSpecial R)).rep.chi (a + n • 𝒳.X.pol) := by
  let q := p.fibre 𝒳.x.line .X
  obtain ⟨u, gen, act, deg⟩ := q.presents.exists_lift (𝒳.toGeneric φ) mem ((Pres.holds_fibre (𝒳.generic_eqn var) ..).2 holds)
  filter_upwards [eventually_special s (q.presents.map _) a] with n le span
  refine le_trans ?_ le
  generalize a + n • 𝒳.X.pol = g at span ⊢
  have := q.presents.finite g
  let f : q.rep.Part g →ₛₗ[(φ : R⟦X⟧ →+* F)] G.Part (𝒳.j.deg g) := ⟨⟨fun m => ⟨u m.1, deg _ _ m.2⟩, fun _ _ => Rep.Part.ext (u.map_add ..)⟩, fun _ _ => Rep.Part.ext (act ..)⟩
  refine realDim_generic_le ((q.rep.isMap (residue k R)).induced g) f (eq_top_iff.2 fun m _ => ?_)
  suffices ∃ z ∈ Submodule.span F (.range f), z.1 = m.1 from let ⟨z, a, b⟩ := this; Rep.Part.ext b ▸ a
  refine AddSubmonoid.closure_induction ?_ ⟨0, zero_mem _, rfl⟩ (fun _ _ _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, b ▸ d ▸ rfl⟩) (span _ m.2)
  rintro _ ⟨b, m, l, i, rfl⟩
  exact ⟨_, Submodule.smul_mem _ l (Submodule.subset_span ⟨⟨_, q.rep.smul_mem' m (q.presents.mem i) (add_neg_cancel_right g p.deg)⟩, rfl⟩), by simp [f, gen]⟩

end Family
end GaussianCohomology.Lift
