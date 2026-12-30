import Gln.GaussianModel.FiniteCovers.Diffusion.AmbientCurves

noncomputable section
namespace FiniteCoverTheory.Converse.Build
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction Filter MeasureTheory Set Topology
open GaussianFoundations.Integers (Realisation)
open GaussianFoundations.Rules (IsOpenProfile)
open GaussianFoundations.Zeros (corr)
open QuaternionForms (WeilReal)
variable {L L' L'' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [World L''] [Sheaves L''] [Places L'']
  {Z Z' : Flow} {S : Stage L Z} {ι : WeilReal →ₜ* Z} {κ : Measure Z}

theorem map_crosses {c : GaussianFoundations.Curve L Z} {c' : GaussianFoundations.Curve L' Z'} {q : Onto Z Z'} (k : c.square.energy.Crosses κ)
    (e : ∀ ψ, IsOpenProfile ψ → c.energy (ψ ∘ q) = c'.energy ψ) : (κ.map q).restrict {1}ᶜ = c'.κTotal := by
  have m := q.measurePreserving.measurable
  have := k.radon.sfinite
  have pull {A} (a : c'.square.energy.Tame A) : c.square.energy.Tame (A ∘ q) ∧ c.square.energy.E (A ∘ q) = c'.square.energy.E A := by
    have o := Zeros.Energy.profile _ a.1
    have h := (e A ⟨o.1, o.2, o.3, o.4⟩).trans (ite_eq_left a.1)
    have f : c.square.energy.Fin (A ∘ q) := (Crossings.energy_ne_top c).1 (h.trans_ne ENNReal.ofReal_ne_top)
    exact ⟨⟨f, a.2.comp q.hom.continuous⟩,
      (ENNReal.ofReal_eq_ofReal_iff (Zeros.Energy.nonneg _ f) (Zeros.Energy.nonneg _ a.1)).1 ((ite_eq_left f).symm.trans h)⟩
  refine c'.square.energy.measure_ext ⟨by simp, fun {K} a b => (Measure.restrict_apply_le ..).trans_lt ?_, inferInstance⟩
    c'.crosses_total.radon fun B C x y d => ?_
  · exact (Measure.map_apply m a.measurableSet).trans_lt (k.finite (q.isProperMap.isCompact_preimage a) fun h => b h (map_one _))
  have w := x.self.within_compl_one_corr_of_disjoint y.self d
  have := x.2; have := y.2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => image_eq_zero_of_notMem_tsupport (mt (w.sub ·) n),
    integral_map m.aemeasurable w.continuous.aestronglyMeasurable]
  refine .trans (integral_congr_ae (.of_forall fun z => ?_)) ((k.len .zero (pull x).1 (pull y).1 ((d.preimage q).mono
    (tsupport_comp_subset_preimage _ q.hom.continuous) (tsupport_comp_subset_preimage _ q.hom.continuous))).symm.trans
      (.trans ?_ (c'.crosses_total.len .zero x y d)))
  · exact (q.mass_comp (Continuous.measurable (by fun_prop))).symm.trans (by simp [Rules.mass, Flow.exp])
  have mass {A} (a : Continuous A) : Zeros.mass (A ∘ q) = Zeros.mass A ∧ Zeros.comass (A ∘ q) = Zeros.comass A :=
    ⟨q.mass_comp a.measurable, q.comass_comp a.measurable⟩
  simp only [Zeros.Energy.len, zero_add, Zeros.Energy.energy_zero, mass x.2, mass y.2, (pull x).2, (pull y).2, ← (pull (x.add y)).2]; rfl

variable (S) in
theorem exists_plane (q : Onto Z Z') (lie : Z'.Lie) (ι : ℂˣ →ₜ* Z') (h : ∀ u, Z'.pos (ι u) = Real.log (‖u.1‖ ^ 2)) :
    ∃ (K : Lin) (_ : World K) (_ : Sheaves K) (_ : Places K) (P : Plane K Z') (C : _), P.ι = ι ∧ S.Realises q P C ∧
      ∀ {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : Realisation S.E.toCover L') (ψ), IsOpenProfile ψ →
        R.curve.energy (ψ ∘ q) = P.c.energy ψ := by
  have := S.ground.large
  obtain ⟨N, b, res⟩ := S.ground.belongsTo S.E q lie
  have r : Restricts S.E.toCover N q := ⟨(res ..).1, (res _ _).2⟩
  obtain ⟨K, _, _, _, ⟨R'⟩⟩ := Integers.CoversAreCurves.out N
  obtain ⟨C, k⟩ := Stage.exists_realises r R' lie
  obtain ⟨P, c, -, e, k⟩ := k ι h
  exact ⟨K, _, _, _, P, C, e, k, fun R ψ o => c ▸ S.spread.energy_eq R r b.periods R' o⟩

variable (i : IsInfinite S.E.toCover ι)

def whole : Local Z := ⟨univ, .of_forall mem_univ, S.T.cls, S.T.pos_cls, ι.comp toWeil, i.pos_toWeil⟩

theorem noDiffusion (R : Realisation S.E.toCover L') [Linear Z'] (q : Onto Z Z') :
    HasNoDiffusionPart (fun ψ => R.curve.energy (ψ ∘ q)) (q.hom.comp (whole i).ι) := by
  obtain ⟨K, _, _, _, P, C, e, r, energy⟩ := exists_plane S q (Linear.lie Z') (q.hom.comp (whole i).ι) fun u => (q.pos_hom _).trans (i.pos_toWeil u)
  have := r.hasInfinity ⟨_, funext r.cls ▸ Stage.completes_cls i (P.eventually_good.mono fun p => (r.good_iff p).1), e⟩
  have h := e ▸ P.noDiffusion
  refine ⟨fun {ψ _} u o p => ?_, fun b => (h.le b).imp fun C k α m o => (energy R α o).symm ▸ k α m o⟩
  rw [energy R ψ o]
  exact (energy R _ ((o.shift u).smul p.le)).trans (h.smul u o p)

theorem exists_gauss : ∃ (G : (whole i).Gauss) (Z' : Flow) (q : Onto Z Z') (χ : Z' → ℂ), Z'.Lie ∧ Continuous χ ∧ G.χ = χ ∘ q := by
  obtain ⟨d, π, -, h⟩ := S.exists_gauss
  obtain ⟨Z', q, -, lie, -, ker, real⟩ := Onto.exists_lie π Motives.Local.noSmall_unitary
  let Λ : Local Z' := ⟨{p | ∀ u ∈ S.T.inertia p, q u = 1}, Square.Build.eventually_good S q lie, fun p => q (S.T.cls p),
    fun p => (q.pos_hom _).trans (S.T.pos_cls p), q.hom.comp (whole i).ι, fun u => (q.pos_hom _).trans (i.pos_toWeil u)⟩
  have c : S.HasClasses q Λ := ⟨real, fun _ => id, fun _ _ => .refl _⟩
  obtain ⟨G⟩ := h Z' q Λ (fun z e => ((ker z).1 e).2) c (c.isGlobal i fun _ => rfl)
  exact ⟨{
    H := G.H.comap q.hom.toMonoidHom q.hom.continuous
    index := (Subgroup.index_comap_of_surjective _ q.surjective).trans G.index
    χ := G.χ ∘ q
    continuous := G.continuous.comp q.hom.continuous
    zero n := G.zero n
    mul y m := (congrArg G.χ (map_mul q.hom ..)).trans (G.mul _ m)
    norm m := (G.norm m).trans (congrArg Real.exp (q.pos_hom _))
    real t := (congrArg G.χ (real t)).trans (G.real t)
    outer {g} z n := by simpa using G.outer (g := q g) (q z) n
    frobenius := G.frobenius.mono fun p h z c => h _ (q.hom.toMonoidHom.map_isConj c)
    infinity := G.infinity }, Z', q, _, lie, G.continuous, rfl⟩

section
variable {Λ : Local Z} (G : Λ.Gauss)

theorem ι_mem (u) : Λ.ι u ∈ G.H := by_contra fun n => u.ne_zero ((G.infinity u).symm.trans (G.zero n))

theorem χ_one : G.χ 1 = 1 := by simpa using G.infinity 1

theorem χ_inner {g} (m : g ∈ G.H) (u) : G.χ (g * Λ.ι u * g⁻¹) = u := by
  rw [G.mul _ (mul_mem m (ι_mem G u)), G.mul _ m, mul_right_comm, ← G.mul _ m, mul_inv_cancel, χ_one, G.infinity, one_mul]

end

theorem periods (R : Realisation S.E.toCover L') (G : (whole i).Gauss) {v} (h : ∃ z ∈ R.curve.stab v, Z.pos z ∈ Ioo 0 (Real.log 2)) :
    ∃ g ∈ G.H, ∀ z ∈ R.curve.stab v, z ∈ G.H → ∃ u, z = g * (whole i).ι u * g⁻¹ := by
  have := S.ground.large
  obtain ⟨K, _, α, X, ψ, I, k, inf⟩ := Infinity.exists_atInfinity S.ground S.E.toCover
  obtain ⟨_, _, _, κ, -, A⟩ := Infinity.exists_arithmetic k
  obtain ⟨a, (conj : ∀ u, _ = a * (whole i).ι u * a⁻¹)⟩ := i.exists_conj inf
  obtain ⟨E, _, x, le⟩ := Infinity.exists_special k (LanglandsGroupTheory.Group.point _ R.ext v)
  have sub {z} (m : z ∈ R.curve.stab v) : z ∈ X.β.periods x := le (stab_val R m)
  obtain ⟨z, m, pos, lt⟩ := h
  obtain ⟨g, h⟩ := (I.periods A x).resolve_left fun h =>
    pos.ne' ((h z (sub m)).elim id fun ⟨p, m⟩ => Infinity.eq_zero_of_periods m (by rwa [abs_of_pos pos]))
  obtain ⟨w, -, k, all⟩ := Infinity.exists_j
  obtain ⟨j, e⟩ : ∃ j, I.ι w = a * j * a⁻¹ := ⟨a⁻¹ * I.ι w * a, by group⟩
  have swap u : j * (whole i).ι u * j⁻¹ = (whole i).ι (star u) := by simpa [conj, e, mul_assoc] using congrArg (a⁻¹ * I.ι · * a) (k u)
  have out : j ∉ G.H := fun m => by simpa [swap, G.infinity, neg_eq_self] using χ_inner G m (.mk0 _ Complex.I_ne_zero)
  have two {a b} : a * b ∈ G.H ↔ (a ∈ G.H ↔ b ∈ G.H) := Subgroup.mul_mem_iff_of_index_two G.index
  have even z (s : z ∈ R.curve.stab v) (m : z ∈ G.H) : ∃ u, z = g * a * (whole i).ι u * (g * a)⁻¹ := by
    obtain ⟨y, rfl⟩ := h z (sub s)
    obtain ⟨u, rfl | rfl⟩ := all y
    · exact ⟨u, by simp [conj, mul_assoc]⟩
    by_cases g ∈ G.H <;> by_cases a ∈ G.H <;> simp [ι_mem, *] at m
  by_cases m : g * a ∈ G.H
  · exact ⟨_, m, even⟩
  refine ⟨g * a * j, two.2 (iff_of_false m out), fun z s n => ?_⟩
  obtain ⟨u, rfl⟩ := even z s n
  exact ⟨star u, by nth_rw 1 [← star_star u, ← swap]; group⟩

theorem support (R : Realisation S.E.toCover L') (G : (whole i).Gauss) {q : Onto Z Z'} {χ : Z' → ℂ} (lie : Z'.Lie) (c : Continuous χ)
    (e : G.χ = χ ∘ q) {O : Set ℂ} (o : IsOpen O) (ne : O.Nonempty) (zero : 0 ∉ O) : R.curve.κTotal (G.χ ⁻¹' O) ≠ 0 := by
  wlog one : 1 ∉ O generalizing O
  · exact mt (measure_mono_null (preimage_mono inter_subset_left))
      (this (o.inter isOpen_compl_singleton) ((dense_compl_singleton 1).inter_open_nonempty _ o ne) (zero ·.1) (·.2 rfl))
  have := S.ground.large
  obtain ⟨K, _, α, X, ψ, I, k, inf⟩ := Infinity.exists_atInfinity S.ground S.E.toCover
  obtain ⟨_, _, R', κ, crosses, A⟩ := Infinity.exists_arithmetic k
  obtain ⟨_, _, _, _, P, -, -, -, energy⟩ := exists_plane S q lie (flatPlace Z') fun _ => Z'.pos_real _
  have same := congr($((map_crosses R.curve.crosses_total (energy R)).trans (map_crosses crosses (energy R')).symm) (χ ⁻¹' O))
  have off : χ ⁻¹' O ⊆ {1}ᶜ := subset_compl_singleton_iff.2 (by rwa [← χ_one G, e, Function.comp_apply, map_one] at one)
  simp only [Measure.restrict_eq_self _ off, Measure.map_apply q.measurePreserving.measurable (o.preimage c).measurableSet, ← preimage_comp, ← e] at same
  obtain ⟨a, (conj : ∀ u, _ = a * (whole i).ι u * a⁻¹)⟩ := i.exists_conj inf
  obtain ⟨u, mem⟩ : ∃ u, G.χ (I.ι (toWeil u)) ∈ O := by
    obtain ⟨u, m⟩ := ne
    lift u to ℂˣ using (ne_of_mem_of_not_mem m zero).isUnit
    by_cases h : a ∈ G.H
    exacts [⟨u, by rwa [conj, χ_inner G h]⟩, ⟨star u, by simpa [conj, G.outer _ h, G.infinity]⟩]
  obtain ⟨D, μ, T, d, -⟩ := A.exists_splits I.above I.l.B
  have := T.sigmaFinite none
  have s := T.support (v := none) (z := I.ι (toWeil u)) (d ▸ (I.l.r _).2) fun h => one (by rwa [h, χ_one] at mem)
  have o := o.preimage G.continuous
  have f : Continuous fun x : Z.ker × Z => x.1 * x.2 * (x.1 : Z)⁻¹ := by fun_prop
  obtain ⟨U, x, V, y, sub⟩ := mem_nhds_prod_iff.1 ((o.preimage f).mem_nhds (x := (1, I.ι (toWeil u))) (by simpa))
  rw [same, T.sum]
  refine (lt_of_lt_of_le ?_ (Measure.le_sum _ none _)).ne'
  rw [QuaternionForms.Cone.conjMean, Measure.map_apply f.measurable o.measurableSet]
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (Measure.measure_pos_of_mem_nhds _ x).ne' ((Measure.mem_support_iff_forall _).1 s _ y).ne'

end FiniteCoverTheory.Converse.Build
