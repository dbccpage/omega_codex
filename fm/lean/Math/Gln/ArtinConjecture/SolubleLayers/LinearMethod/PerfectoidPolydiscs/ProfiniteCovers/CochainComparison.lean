import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ProfiniteCovers.AlexanderSpanier
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.GermValue
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.Tr
open SoftComplexes (meq)
open PerfectoidKunneth (Val)
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z : Set (Pt p R)} {r : ℝ} {x : Z} {φ : AlexanderSpanierDeRhamCochain p R} {k : ℤ} {F : CylinderFunction ℂ_[p] R}

theorem locCpt (h : IsSpace Z) : WeaklyLocallyCompactSpace Z := ⟨fun x => let ⟨K, s, c, n⟩ := h x x.2
  ⟨_, IsInducing.subtypeVal.isCompact_preimage' c (by simpa), preimage_coe_mem_nhds_subtype.2 n⟩⟩

variable (Z r) in
def sf : SubquotientSheaf Z (CylinderFunction ℂ_[p] R) where
  reg x := x.1.analyticForms.comap Form.fn.toAddMonoidHom
  null x := (x.1.analyticForms ⊓ x.1.smallForms r).comap Form.fn.toAddMonoidHom
  le _ _ h := h.1
  open_reg x _ h := (continuous_subtype_val.tendsto x).eventually (Calc.eventually_mem_analyticForms h)
  open_null := fun x _ ⟨h, c, l, k⟩ => ((continuous_subtype_val.tendsto x).eventually ((Calc.eventually_mem_analyticForms h).and ((Pt.isOpen_near _).eventually_mem k))).mono
    fun _ h => ⟨h.1, c, l, h.2⟩

theorem mem_reg : F ∈ (sf Z r).reg x ↔ ∃ v, Val x.1 F v := Calc.fn_mem_analyticForms_iff.trans ⟨PerfectoidKunneth.Val.exists_val_of_isAnalytic, fun ⟨_, h⟩ => h.isAnalytic_of_value⟩
theorem val_null (r0 : 0 < r) {v} (h : Val x.1 F v) : F ∈ (sf Z r).null x ↔ ‖v‖ < r :=
  (and_iff_right (Calc.fn_mem_analyticForms_iff.2 h.isAnalytic_of_value)).trans (PerfectoidKunneth.Val.small_iff (ω := .fn F) (by rwa [Form.body_fn]) r0)
theorem mem_null (r0 : 0 < r) (h : F ∈ (sf Z r).null x) : ∃ v, Val x.1 F v ∧ ‖v‖ < r :=
  (mem_reg.1 ((sf Z r).le x h)).imp fun _ k => ⟨k, (val_null r0 k).1 h⟩

theorem body_reg {ω} (h : ω ∈ x.1.analyticForms) : Form.body ω ∈ (sf Z r).reg x := Calc.fn_mem_analyticForms_iff.2 (by rw [Form.body_eq_coeff]; exact h _)
theorem body_null {ω} (h : ω ∈ x.1.analyticForms) : Form.body ω ∈ (sf Z r).null x ↔ ω ∈ x.1.smallForms r :=
  (and_iff_right (body_reg (r := r) h)).trans (by simp [Pt.smallForms])

variable (Z) in
def res : AlexanderSpanierDeRhamCochain p R →+ AlexanderSpanierCochain Z (CylinderFunction ℂ_[p] R) := .mk' (fun φ s => Form.body (φ.val s.1 (s.2.map Subtype.val))) fun _ _ => funext fun _ => map_add Form.body _ _
theorem res_apply (s) : res Z φ s = Form.body (φ.val s.1 (s.2.map Subtype.val)) := rfl
theorem res_cone : cone x (res Z φ) = res Z (AlexanderSpanierCochain₃.cone x.1 φ) := rfl
theorem res_cst (ω) : res Z (AlexanderSpanierCochain₃.cst ω) = cst (Form.body ω) := funext fun | (_, []) => rfl | (_, _ :: _) => map_zero Form.body

theorem res_d (φ : AlexanderSpanierDeRhamCochain p R) : d (res Z φ) = res Z (AlexanderSpanierCochain₃.tot φ) := by
  funext ⟨x, l⟩
  induction l generalizing x φ with
  | nil => rw [d_nil, res_apply, List.map_nil, AlexanderSpanierCochain₃.tot_nil, Form.body_d]
  | cons y l ih =>
    show cone x (d (res Z φ)) (y, l) = cone x (res Z (AlexanderSpanierCochain₃.tot φ)) (y, l)
    rw [cone_d, res_cone, res_cone, AlexanderSpanierCochain₃.cone_tot, (res Z).map_sub, (res Z).map_sub, res_cst, Pi.sub_apply, ih]; rfl

theorem res_deg : φ ∈ (small r).deg k → res Z φ ∈ deg k := fun ⟨⟨_, f, m⟩, h⟩ =>
  ⟨⟨_, f.image Form.body, fun _ => ⟨_, m _ _, rfl⟩⟩, fun s n => Form.body_of_deg (h _ _) (by rw [List.length_map]; omega)⟩
theorem res_loc {G : AddSubgroup (Form ℂ_[p] R)} {H : AddSubgroup _} (le : ∀ ω ∈ G, Form.body ω ∈ H) : φ ∈ AlexanderSpanierCochain₃.loc x.1 G → res Z φ ∈ loc x H := fun ⟨_, n, h⟩ =>
  eventually_sims_iff.2 ⟨_, continuous_subtype_val.tendsto x n, fun s k => le _ (h _ (k s.1 (.head _)) _ (List.forall_mem_map.2 fun z m => k z (.tail _ m)))⟩
theorem res_reg : φ ∈ (small r).reg x.1 → res Z φ ∈ (sf Z r).R x := res_loc fun _ => body_reg
theorem res_null : φ ∈ (small r).null x.1 → res Z φ ∈ (sf Z r).N x := res_loc fun _ h => (body_null h.1).2 h.2

theorem res_bij (hZ : IsSpace Z) (r0 : 0 ≤ r) (k : ℤ) : (small r).Bij (sf Z r).cx (res Z) Z k univ k := by
  have := locCpt hZ
  have := (isSoft_small r0).bij_of_fibres hZ (sf Z r).soft (Z' := univ) (fun x _ => by simpa using exists_compact_mem_nhds x) (n := 0) (T := res Z)
    ⟨continuous_subtype_val, fun _ _ h => by rw [add_zero]; exact res_deg h, fun _ _ _ _ _ => res_reg, fun _ _ _ _ _ => res_null,
      fun _ a _ _ _ _ => meq (zero_mem _) (sub_eq_zero.2 (res_d a)).symm⟩ (fun x _ => x.2)
    fun V s c => ⟨_, subset_univ _, IsInducing.subtypeVal.isCompact_preimage' c (by simpa), fun _ n m => (n.2 m).elim⟩
  simp only [add_zero] at this
  refine this (Subtype.forall'.2 fun (x : Z) k => ?_) k
  rw [show univ ∩ Subtype.val ⁻¹' {x.1} = {x} by ext; simp [Subtype.val_inj]]
  have ch {X A : Type} [TopologicalSpace X] [AddCommGroup A] {𝒞 : Cx X A} {x k a} (dg : a ∈ 𝒞.deg k) (r : a ∈ 𝒞.reg x) : 𝒞.Chain {x} k a :=
    ⟨dg, forall_eq.2 r, {x}, by simp [Cx.NullOn]⟩
  have cr {k φ} (h : (small r).Chain {x.1} k φ) : (sf Z r).cx.Chain {x} k (res Z φ) := ch (res_deg h.1) (res_reg (h.2 _ rfl))
  refine ⟨fun a h => ⟨cr h.1, forall_eq.2 (meq (res_null (h.2 _ rfl)) (res_d a).symm)⟩, fun a h => ⟨fun ⟨_, b, _, e⟩ => ?_, fun ⟨g, b, c, e⟩ => ?_⟩, fun b h => ?_⟩
  · replace e : res Z a (x, []) - d b (x, []) ∈ (sf Z r).null x := loc_nil (e x rfl)
    rw [d_nil, sub_zero] at e
    have an := AlexanderSpanierCochain₃.loc_nil (h.reg _ rfl)
    refine ⟨h.deg, AlexanderSpanierCochain₃.cone x.1 a, ch (AlexanderSpanierCochain₃.deg_cone h.deg _) (AlexanderSpanierCochain₃.loc_cone (h.reg _ rfl)), forall_eq.2 (meq (add_mem
      (AlexanderSpanierCochain₃.loc_cone (φ := AlexanderSpanierCochain₃.tot a) (h.2 _ rfl)) (AlexanderSpanierCochain₃.loc_of (f := fun _ => a.val x []) (.of_forall fun _ => ⟨an, (body_null an).1 e⟩))) ?_)⟩
    rw [AlexanderSpanierCochain₃.cone_tot, AlexanderSpanierCochain₃.of_const, sub_right_comm, sub_add_cancel]; rfl
  · exact ⟨res_deg g, _, cr c, forall_eq.2 (meq (res_null (e _ rfl)) (((res Z).map_sub ..).trans (congrArg _ (res_d b).symm)))⟩
  have an : Form.fn (b (x, [])) ∈ x.1.analyticForms := loc_nil (h.reg x rfl)
  refine ⟨AlexanderSpanierCochain₃.cst (.fn (b (x, []))), ⟨ch (AlexanderSpanierCochain₃.deg_of finite_range_const fun _ => ?_) (AlexanderSpanierCochain₃.loc_of (.of_forall fun _ => an)),
    forall_eq.2 (meq (AlexanderSpanierCochain₃.loc_of (.of_forall fun _ => Calc.small_d an)) (AlexanderSpanierCochain₃.tot_cst _).symm)⟩, ?_⟩
  · rcases eq_or_ne 0 k with rfl | n
    · exact Form.fn_deg _
    · rw [h.deg.2 (x, []) n, map_zero]; exact zero_mem _
  rw [res_cst, Form.body_fn]
  exact ⟨sub_mem h.deg (deg_cst h.deg), cone x b, ch (deg_cone (by rw [sub_add_cancel]; exact h.deg)) (loc_cone (h.reg x rfl)),
    forall_eq.2 (meq (loc_cone (h.2 x rfl)) (cone_d x b))⟩

end ArtinSoluble.L.BerkovichSpaces.Tr
