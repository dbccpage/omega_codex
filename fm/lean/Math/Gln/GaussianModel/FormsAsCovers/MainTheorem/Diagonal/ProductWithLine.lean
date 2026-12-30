import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.FibreSquare

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Set Line

set_option allowUnsafeReducibility true in
attribute [local reducible] Model.line

variable {P P₀ ι : Type} [Limit.Divisors P] [Limit.Divisors P₀] {d d₀ n : ℕ} {X : Model P d} {X₀ : Model P₀ d₀} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n]
  {𝓖 : Grand.Setting L n} [Fintype ι] {B : Fibred 𝓖 X ι} {Φ : B.Flows} {π : P → P₀} {f : X₀.Hom X (· ∘ π)}

theorem exists_through {F G K : Type} [OpField F] [OpField G] [OpField K] (φ : F →ₒ G) (ψ : K →ₒ G) (h : ∀ a, ψ a ∈ True.field (range φ)) : ∃ j : K →ₒ F, ∀ a, φ (j a) = ψ a := by
  choose k e using fun a => show ∃ b, φ b = ψ a from field_le (isSub_range φ.toRingHom) le_rfl (h a)
  exact ⟨⟨.mk' ⟨⟨k, φ.injective (by simp only [e, map_one])⟩, fun _ _ => φ.injective (by simp only [e, map_mul])⟩
    fun a b => φ.injective (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, map_add]), fun γ a => φ.injective (show φ (k _) = φ (γ • k a) by simp only [e, map_smul]),
      fun a => (φ.rank_map (k a)).symm.trans (e a ▸ ψ.rank_map a)⟩, e⟩

theorem scales_line {φ} {ψ : X.line.F →ₒ X.line.F} {t : ℚ} (h : X.Scales X φ id t) (x : ∀ s, ψ (old X s) = old X (φ s)) (y : ∀ q, ψ (new X q) = new X (t • q)) :
    X.line.Scales X.line ψ id t := by
  refine ⟨h.pos, fun a => (h.const a).imp fun b e => by rw [← const_compatibility, ← const_compatibility, x, e], ⟨1, by simp⟩, fun k => ?_⟩
  obtain ⟨m, f, maps, val⟩ := h.maps k
  refine ⟨m, f.prodMap (t • .id ℚ), ⟨fun φ => (map_mul ψ ..).trans (congrArg₂ (· * ·) (y _) ((x _).trans (congrArg _ (maps.x φ.1)))),
    ((X.slow m).tendsto_emb_image_sections.comp maps.base).congr fun _ => (image_comm x).symm⟩, fun p φ => ?_⟩
  show X.val m p.1 (f φ.1) + (t * φ.2 : ℚ) * p.2 = t * (X.val k p.1 φ.1 + φ.2 * p.2)
  rw [val]; push_cast [id]; ring

theorem Fibred.Flows.Footing.line (h : Φ.Footing f) : Φ.line.Footing f.line := by
  have x (s) : f.line.change.hom (old X₀ s) = old X (f.change.hom s) := (rational X₀.k X₀.F ℚ).lift_hom_emb (rational X.k X.F ℚ) f.change s
  have y (q) : f.line.change.hom (new X₀ q) = new X q := (rational X₀.k X₀.F ℚ).lift_x (rational X.k X.F ℚ) f.change q
  refine ⟨fun m φ V v => ?_, ?_, ?_, fun {t} p => ?_⟩
  · obtain ⟨q, narrow, base⟩ := h.quot m φ.1 _ (tendsto_image_line_systems X₀ v)
    refine ⟨q.map (old X₀), by simpa using narrow, ?_⟩
    change f.line.change.hom (new X₀ φ.2 * old X₀ ((X₀.chart m).x φ.1) * old X₀ q) ∈ (emb B.Large X.line.F).toRingHom.range
    rw [mul_assoc, ← map_mul, map_mul, x, y]; exact mul_mem (B.new_mem _) (B.mem_range_emb_large base)
  · obtain ⟨u, c, l⟩ := h.cube
    refine ⟨_, Limit.Divisors.add_mem (X₀.toLine.isPull.convex c) X₀.line.isConvex_first, fun p => ?_⟩
    show ∑ i, max (X.lineVal B.stage p (B.exp.prodMap (.id ℚ) (Fin.cons (α := fun _ => B.V × ℚ) (0, 1) (fun i => (B.box i, 0)) i))) 0 ≤ u (π p.1) + X₀.line.first _
    refine le_of_eq_of_le (b := B.Z p.1 + max p.2 0) (by simp [Fin.sum_univ_succ, Fibration.Z, add_comm]) (add_le_add (l _) ?_)
    rw [first_line]; exact le_add_of_nonneg_of_le (X₀.isBig_first.nonneg _) (max_le (le_abs_self _) (abs_nonneg _))
  · obtain ⟨j, m, exp, eq, const, maps⟩ := h.maps
    obtain ⟨J, e⟩ := exists_through f.line.change.hom (emb B.LineBase _) (mem_field_line (rational X.k B.Ω ℚ) (s := range f.line.change.hom) (emb B.LineBase _)
      (fun q => subset_field _ ⟨_, (y q).trans (B.line_new q).symm⟩) fun s => subset_field _ ⟨_, (x (j s)).trans ((congrArg _ (eq s)).trans (B.emb_lineBase_eq_line_inclusion s).symm)⟩)
    have inj := f.line.change.hom.injective
    have olds (s) : J (emb B.Ω (rational X.k B.Ω ℚ).G s) = old X₀ (j s) := inj ((e _).trans (by rw [x, eq]; exact B.emb_lineBase_eq_line_inclusion s))
    refine ⟨J, m, exp.prodMap (.id ℚ), e, fun a => (const a).imp fun b k => inj (.trans ?_ (e _).symm), fun φ => (map_mul J ..).trans
      (congrArg₂ (· * ·) (inj ((e _).trans ((B.line_new _).trans (y _).symm))) ((olds _).trans (congrArg _ (maps.x φ.1)))),
        ((X₀.slow m).tendsto_emb_image_sections.comp maps.base).congr fun _ => (image_comm olds).symm⟩
    rw [← const_compatibility, x, k, eq, B.tower]; exact (const_compatibility X a).trans (B.line_tower a).symm
  obtain ⟨φ, scales, e⟩ := h.flow p
  obtain ⟨ψ, k⟩ := exists_line_flow φ t
  have l : (∀ s, Φ.line.hom t _ = _) ∧ ∀ q, Φ.line.hom t _ = _ := Φ.exists_line.choose_spec t p
  exact ⟨ψ, scales_line scales (k p).1 (k p).2, line_ext (rational X₀.k X₀.F ℚ) ((Φ.line.hom t).comp f.line.change.hom) (f.line.change.hom.comp ψ)
    (fun q => show Φ.line.hom t (f.line.change.hom (new X₀ q)) = f.line.change.hom (ψ (new X₀ q)) by rw [y, l.2, (k p).2, y])
    fun s => show Φ.line.hom t (f.line.change.hom (old X₀ s)) = f.line.change.hom (ψ (old X₀ s)) by rw [x, l.1, (k p).1, x, e]⟩

end FormsAsCovers.Summit.Diagonal.True
