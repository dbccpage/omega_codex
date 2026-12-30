import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ProductWithLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.PartialMapProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Diagonal.True
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Set Line

set_option allowUnsafeReducibility true in
attribute [local reducible] Model.line Model.ends

variable {P P₀ ι : Type} [Limit.Divisors P] [Limit.Divisors P₀] {d d₀ n : ℕ} {X : Model P d} {X₀ : Model P₀ d₀} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n]
  {𝓖 : Grand.Setting L n} [Fintype ι] {B : Fibred 𝓖 X ι} {Φ : B.Flows} {pull : (P₀ → ℝ) → P → ℝ} {f : X₀.Hom X pull}

theorem scales_ends {ψ t} (h : X.line.Scales X.line ψ id t) (e) : (X.ends e).Scales (X.ends e) ψ id t :=
  ⟨h.pos, h.const, ⟨1, by simp⟩, fun k => (h.maps k).imp fun m => .imp fun f => .imp_right fun val p φ =>
    congrFun ((X.tends_endVal m (f φ)).ext ((X.tends_endVal k φ).smul t) (funext (val · φ))) p⟩

variable (X) in
theorem tendsto_ends (e) : Tendsto (fun a => {old X a}) ((X.systems 0).comap singleton) ((X.ends e).systems 0) :=
  (Seeds.tendsto_singleton (X := X.ends e) convex_zero).comp (tendsto_comap_iff.2
    (((X.toEnds e).tendsto_nearby convex_zero).mono_right (congrArg _ (X.toEnds e).isPull.linear.map_zero).le))

theorem Fibred.Flows.Footing.ends (h : Φ.Footing f) : Φ.line.Footing f.ends := by
  have x (s) : f.ends.change.hom (old X₀ s) = old X (f.change.hom s) := (rational X₀.k X₀.F ℚ).lift_hom_emb (rational X.k X.F ℚ) f.change s
  have y (q) : f.ends.change.hom (new X₀ q) = new X q := (rational X₀.k X₀.F ℚ).lift_x (rational X.k X.F ℚ) f.change q
  refine ⟨fun m φ V v => ?_, ?_, ?_, fun {t} p => ?_⟩
  · obtain ⟨q, narrow, base⟩ := h.quot m φ.1 _ (eventually_comap.1 (tendsto_ends X₀ _ v))
    refine ⟨q.map (old X₀), by simpa using narrow _ rfl, ?_⟩
    change f.ends.change.hom (new X₀ φ.2 * old X₀ ((X₀.chart m).x φ.1) * old X₀ q) ∈ (emb B.Large X.line.F).toRingHom.range
    rw [mul_assoc, ← map_mul, map_mul, x, y]; exact mul_mem (B.new_mem _) (B.mem_range_emb_large base)
  · obtain ⟨u, c, l⟩ := h.cube
    refine ⟨Ends.join (fun x => u x.1 + |x.2|) (|·|), Ends.isConvex_norm c, fun p => ?_⟩
    rw [f.isPull.onEnds_join u abs_zero]
    show ∑ i, max (X.lineVal B.stage p (B.exp.prodMap (.id ℚ) (Fin.cons (α := fun _ => B.V × ℚ) (0, 1) (fun i => (B.box i, 0)) i))) 0 ≤ pull u p.1 + |p.2|
    refine le_of_eq_of_le (b := B.Z p.1 + max p.2 0) (by simp [Fin.sum_univ_succ, Fibration.Z, add_comm]) (add_le_add (l _) ?_)
    exact max_le (le_abs_self _) (abs_nonneg _)
  · obtain ⟨j, m, exp, eq, const, maps⟩ := h.maps
    obtain ⟨J, e⟩ := exists_through f.ends.change.hom (emb B.LineBase _) (mem_field_line (rational X.k B.Ω ℚ) (s := range f.ends.change.hom) (emb B.LineBase _)
      (fun q => subset_field _ ⟨_, (y q).trans (B.line_new q).symm⟩) fun s => subset_field _ ⟨_, (x (j s)).trans ((congrArg _ (eq s)).trans (B.emb_lineBase_eq_line_inclusion s).symm)⟩)
    have inj := f.ends.change.hom.injective
    have olds (s) : J (emb B.Ω (rational X.k B.Ω ℚ).G s) = old X₀ (j s) := inj ((e _).trans (by rw [x, eq]; exact B.emb_lineBase_eq_line_inclusion s))
    refine ⟨J, m, exp.prodMap (.id ℚ), e, fun a => (const a).imp fun b k => inj (.trans ?_ (e _).symm), fun φ => (map_mul J ..).trans
      (congrArg₂ (· * ·) (inj ((e _).trans ((B.line_new _).trans (y _).symm))) ((olds _).trans (congrArg _ (maps.x φ.1)))),
        ((X₀.slow m).tendsto_emb_image_sections.comp maps.base).congr fun _ => (image_comm olds).symm⟩
    refine (congrArg f.ends.change.hom (const_compatibility X₀ b).symm).trans ?_
    rw [x, k, eq, B.tower]; exact (const_compatibility X a).trans (B.line_tower a).symm
  obtain ⟨φ, scales, e⟩ := h.flow p
  obtain ⟨ψ, k⟩ := exists_line_flow φ t
  have l : (∀ s, Φ.line.hom t _ = _) ∧ ∀ q, Φ.line.hom t _ = _ := Φ.exists_line.choose_spec t p
  exact ⟨ψ, scales_ends (scales_line scales (k p).1 (k p).2) _, line_ext (rational X₀.k X₀.F ℚ) ((Φ.line.hom t).comp f.ends.change.hom) (f.ends.change.hom.comp ψ)
    (fun q => show Φ.line.hom t (f.ends.change.hom (new X₀ q)) = f.ends.change.hom (ψ (new X₀ q)) by rw [y, l.2, (k p).2, y])
    fun s => show Φ.line.hom t (f.ends.change.hom (old X₀ s)) = f.ends.change.hom (ψ (old X₀ s)) by rw [x, l.1, (k p).1, x, e]⟩

end FormsAsCovers.Summit.Diagonal.True
