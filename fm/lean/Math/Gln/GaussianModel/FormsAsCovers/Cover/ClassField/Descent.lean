import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.RankOneShtukas
import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.LagrangeGeneratedByConstants

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology Powers Powers.Points
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] {n : ℕ} [HasField n] {ι : Type} [Finite ι]

namespace Both

variable (L n) in
abbrev consts : SubField (Both L n) := ((one L n).comp (Sht.const _ _)).range

instance : Volume.Exact (consts L n) := (cover n (Kbar L)).exact

instance : Laurent.Products (Both L n) := Volume.Exact.products (consts L n)

theorem ext (σ τ : SitedFieldEmbedding (Both L n) Ω) (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), σ (one L n X) = τ (one L n X))
    (a : ∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), σ (sq L n ((Kbar L).leg₁ X)) = τ (sq L n ((Kbar L).leg₁ X)))
    (b : ∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι), σ (sq L n ((Kbar L).leg₂ X)) = τ (sq L n ((Kbar L).leg₂ X))) (A : Lin.Sub _ ι) : σ A = τ A :=
  induction (.id _) (E := .equalizer σ τ) h a b A

theorem radial_legs {X : (Kbar L).lin.Sub ι} (m : intField L ((Kbar L).incl X)) :
    (radial L n).image (one L n) (sq L n ((Kbar L).leg₁ X)) ∧ (radial L n).image (one L n) (sq L n ((Kbar L).leg₂ X)) :=
  have m := intField_le_legField L (base n) m
  ⟨⟨_, radial_leg₁ m, one_leg₁ m⟩, _, radial_leg₂ m, one_leg₂ m⟩

theorem isGaloisExt : IsGaloisExt ((radial L n).image (one L n)) ⊤ := by
  have rich := radial_isRich.image (one L n)
  have h := (hasRoots_radial (one L n) (SubField.preimage_image _).ge).isGaloisExt rich.packings
  have a := ((absolute L).hasRoots ((sq L n).comp (Kbar L).leg₁) fun _ _ _ m => (radial_legs m).1).isGaloisExt rich.packings
  have b := ((absolute L).hasRoots ((sq L n).comp (Kbar L).leg₂) fun _ _ _ m => (radial_legs m).2).isGaloisExt rich.packings
  convert ← (h.sup rich a).sup rich b using 1
  refine top_unique fun _ _ A _ => induction (.id (Both L n)) (fun _ _ X => ?_) (fun _ _ X => ?_) (fun _ _ X => ?_) A
  · exact SubField.sup_left (SubField.sup_left (SubField.sup_right ⟨X, trivial, rfl⟩))
  · exact SubField.sup_left (SubField.sup_right (SubField.sup_right ⟨X, trivial, rfl⟩))
  · exact SubField.sup_right (SubField.sup_right ⟨X, trivial, rfl⟩)

end Both

structure IsPartial (t : ℝ) (β : SitedFieldEmbedding (Both L n) (Both L n)) : Prop where
  one : ∃ c, Ideles.pos c = t ∧ ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), β (Both.one L n X) = Both.one L n (shift L n c X)
  leg₁ {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : β (Both.sq L n ((Kbar L).leg₁ X)) = Both.sq L n ((Kbar L).leg₁ X)
  leg₂ {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : β (Both.sq L n ((Kbar L).leg₂ X)) = Both.sq L n ((Kbar L).leg₂ ((Kbar L).flow t X))

theorem IsPartial.comm {t} {β τ : SitedFieldEmbedding (Both L n) (Both L n)} (h : IsPartial t β)
    (fix : ∀ {ι : Type} [Finite ι] {X : Lin.Sub _ ι}, (radial L n).image (Both.one L n) X → τ X = X) (A : Lin.Sub _ ι) : β (τ A) = τ (β A) := by
  obtain ⟨c, -, e⟩ := h.one
  obtain ⟨u, one⟩ := ((shift L n).restrict (normOne n)).conjugate (Both.one L n).toPoint (τ.comp (Both.one L n)).toPoint fun _ _ X m => fix ⟨X, m, rfl⟩
  obtain ⟨_, a⟩ := (absolute L).conjugate ((Both.sq L n).comp (Kbar L).leg₁) (τ.comp ((Both.sq L n).comp (Kbar L).leg₁)) fun _ _ _ m => fix (Both.radial_legs m).1
  obtain ⟨_, b⟩ := (absolute L).conjugate ((Both.sq L n).comp (Kbar L).leg₂) (τ.comp ((Both.sq L n).comp (Kbar L).leg₂)) fun _ _ _ m => fix (Both.radial_legs m).2
  simp only [SitedFieldEmbedding.toPoint_apply, SitedFieldEmbedding.comp_apply] at one a b
  refine Both.ext (β.comp τ) (τ.comp β) (fun _ _ X => ?_) (fun _ _ X => ?_) (fun _ _ X => ?_) A <;>
    simp only [SitedFieldEmbedding.comp_apply, one, a, b, e, h.leg₁, h.leg₂, Weil.act_flow]
  exact congrArg _ (shift_comm ..)

theorem fixed_le_leg₁ (𝒜 : Blur.Dense.Action (Both L n) (Multiplicative ℝ)) (h : ∀ t, IsPartial t.toAdd (𝒜.σ t)) :
    𝒜.field ≤ ((Both.sq L n).comp (Kbar L).leg₁).range := by
  obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ := Both.isGaloisExt (L := L) (n := n)
  let τ : Action H (Both L n) := ⟨(E · |>.total), fun _ => E.one_apply trivial, fun _ _ _ => E.mul_apply _ _ trivial, fun _ => E.continuous trivial⟩
  obtain ⟨ρ, e⟩ := τ.exists_induced 𝒜.field.incl fun g _ _ X => (SubField.range_incl _).ge (𝒜.field_iff.2 fun t => by
    rw [(h t).comm (τ := τ g) (E.fixes g), 𝒜.field_iff.1 (SubField.incl_mem _ X)])
  have fixed : ρ.fixed = ((radial L n).image (Both.one L n) ⊓ 𝒜.field).preimage 𝒜.field.incl := SubField.ext fun _ _ X => by
    simp only [Action.fixed_apply, ← 𝒜.field.incl.eq_iff, e, SubField.preimage_apply, SubField.inf_apply, E.fixed_iff]; simp [τ]
  refine (SubField.range_incl _).ge.trans (le_of_hasRoots _ (ρ.isGalois.hasRoots ?_ _ ?_)) <;> rw [fixed]
  · refine (rich_of_le (k := Both.consts L n) ((SitedFieldEmbedding.range_le _).2 fun _ _ C => ?_)).preimage (by simp)
    rw [SitedFieldEmbedding.comp_apply, ← Sht.leg₁_const]
    exact ⟨⟨_, radial_leg₁ (legField_const C), rfl⟩, 𝒜.field_iff.2 fun t => by rw [(h t).one.choose_spec.2, shift_leg₁ _ (legField_const C)]⟩
  rintro _ _ Y ⟨⟨X, rad, eq : Both.one L n X = 𝒜.field.incl Y⟩, -⟩
  obtain ⟨Z, m, rfl⟩ := exists_leg₁_of_fixed (X := X) fun c => by
    obtain ⟨d, pos, e⟩ := (h (.ofAdd (Ideles.pos c))).one
    rw [← div_mul_cancel c d, Action.mul_apply, radial_iff.1 rad _ (by simp [pos]), ← (Both.one L n).eq_iff, ← e, eq, 𝒜.field_iff.1 (SubField.incl_mem _ Y)]
  obtain ⟨Z, rfl⟩ := (Kbar L).field.exists_incl (legField_le_closure L _ m)
  exact ⟨Z, trivial, (Both.one_leg₁ m).symm.trans eq⟩

theorem Stage.exists_partial (S : Stage L n) (t) :
    ∃ β, IsPartial t β ∧ ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), S.j (β X) = S.ρ ((absolute L).time t) (S.j X) := by
  obtain ⟨u, one⟩ := ((shift L n).restrict (normOne n)).conjugate ((S.j.comp (Both.one L n)).comp (shift L n (Ideles.real _ t))).toPoint
    ((S.ρ ((absolute L).time t)).comp (S.j.comp (Both.one L n))).toPoint fun _ _ _ => S.time t
  simp only [SitedFieldEmbedding.toPoint_apply, SitedFieldEmbedding.comp_apply, Action.restrict_apply, ← Action.mul_apply] at one
  obtain ⟨β, e⟩ := S.j.exists_lift ((S.ρ ((absolute L).time t)).comp S.j) fun _ _ =>
    Both.induction _ (fun _ _ X => ⟨_, trivial, (one X).symm⟩) (fun _ _ X => ⟨_, trivial, (S.const _ (S.leg₁ X)).symm⟩) fun _ _ X => ⟨_, trivial, (S.leg₂ _ X).symm⟩
  exact ⟨β, ⟨⟨_, by simp [mem_normOne.1 u.2], fun X => S.j.eq_iff.1 ((e _).trans (one X))⟩, fun X => S.j.eq_iff.1 ((e _).trans (S.const _ (S.leg₁ X))),
    fun X => S.j.eq_iff.1 ((e _).trans ((S.leg₂ _ X).trans (by rw [Weil.act_time])))⟩, e⟩

theorem Both.range_sq : (sq L n).range = ⊤ := by
  obtain ⟨S⟩ : Nonempty (Stage L n) := inferInstance
  have := Volume.Exact.products S.k
  choose β h e using S.exists_partial
  let 𝒜 : Blur.Dense.Action (Both L n) (Multiplicative ℝ) := ⟨(β ·.toAdd), fun X => S.j.eq_iff.1 (by rw [e, toAdd_one, Weil.time_zero, Action.one_apply]),
    fun s t X => S.j.eq_iff.1 (by rw [e, e, e, toAdd_mul, add_comm, Weil.time_add, Action.mul_apply])⟩
  let φ : Count.Scaling S.k :=
    { emb t := S.ρ ((absolute L).time t.log)
      emb_one := by simp [Action.one_apply]
      emb_mul p q X := by rw [Real.log_mul p.ne' q.ne', add_comm, Weil.time_add, Action.mul_apply]
      emb_const _ := S.const _ }
  have flows : Flows φ (S.j.comp ((sq L n).comp (Kbar L).leg₂)) := ⟨fun C => by simpa using S.leg₁ ((Kbar L).const C), by simp [φ, S.leg₂]⟩
  exact top_unique ((flows.sup_fixed (Volume.Exact.rich _) (S.top ▸ le_top) 𝒜 (by simp [𝒜, φ, e])).ge.trans
    (sup_le ((fixed_le_leg₁ 𝒜 (h ·.toAdd)).trans ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => SitedFieldEmbedding.range_self ..)) ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => SitedFieldEmbedding.range_self ..)))

end FormsAsCovers.Cover.ClassField
