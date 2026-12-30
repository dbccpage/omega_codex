import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.VectorGroupSphere
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.RepresentationSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open Module
variable {p : ℕ} [Fact p.Prime] {G A W M : Type} [Group G] [AddCommGroup A] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Representation ℤ G A} {R : Representation ℝ G W}

variable (ρ R) in
structure Real where
  e : G → A →+ W
  inj : ∀ g, Injective (e g)
  eqv : ∀ γ g a, e (γ * g) (ρ γ a) = R γ (e g a)

namespace Real
variable (X : Real ρ R)

def act (a : Aff ρ) (v : G × W) : G × W := (a.g * v.1, X.e (a.g * v.1) a.v + R a.g v.2)
def off (a : A) (v : G × W) : G × W := (v.1, v.2 - X.e v.1 a)

theorem off_act (γ : Aff ρ) (a) (s : List _) :
    (s.map (X.act γ)).map (X.off a) = (s.map (X.off (ρ γ.g⁻¹ (a - γ.v)))).map fun v => (γ.g * v.1, R γ.g v.2) := by
  simp [act, off, ← X.eqv]; intros; abel

@[simp] theorem off_zero : X.off 0 = id := by ext <;> simp [off]

def hit (s : List (G × W)) : Set A := {a | (s.map (X.off a)).map Prod.snd ∉ miss {0}}

theorem hit_mono {t s} (le : t ⊆ s) : X.hit t ⊆ X.hit s := fun _ => mt (miss_anti (List.map_subset _ (List.map_subset _ le)))

theorem mem_hit_map_act_iff {γ a} {s : List _} : a ∈ X.hit (s.map (X.act γ)) ↔ ρ γ.g⁻¹ (a - γ.v) ∈ X.hit s :=
  not_congr (Iff.trans (by rw [off_act]; simp only [List.map_map]; rfl) (map_miss_zero (R γ.g) (R.apply_bijective _).1))

variable (p) in
abbrev sys : Sys (ZMod p) (Aff ρ) (G × W) (A → ZMod p) where
  act := X.act
  ρ γ f a := f (ρ γ.g⁻¹ (a - γ.v))
  sub s :=
    { carrier := {f | ∃ F : Finset A, ∀ a ∉ F, a ∈ X.hit s → f a = 0}
      zero_mem' := ⟨∅, by simp⟩
      add_mem' := fun ⟨F, h⟩ ⟨F', k⟩ => ⟨F ∪ F', by simp +contextual [h, k]⟩
      smul_mem' := fun _ _ ⟨F, h⟩ => ⟨F, by simp +contextual [h]⟩ }
  null s := vanish _ _ (X.hit s)

theorem valid : (X.sys p).Valid where
  act_one := by simp [act]
  act_mul := by simp [act, mul_assoc, X.eqv, add_assoc]
  free γ v e := by
    have g : γ.g = 1 := mul_eq_right.1 (congrArg Prod.fst e)
    exact Aff.ext (X.inj v.1 (by simpa [act, g] using congrArg Prod.snd e)) g
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one := by simp
  ρ_mul := by simp [sub_sub]
  sub_anti := fun _ _ _ le _ ⟨F, h⟩ => ⟨F, fun a n m => h a n (X.hit_mono le m)⟩
  null_anti _ _ _ le _ h a m := h a (X.hit_mono le m)
  sub_act := fun γ _ _ ⟨F, h⟩ => ⟨F.image (ρ γ.g · + γ.v), fun a n m => h _ (fun k => n (Finset.mem_image.2 ⟨_, k, by simp⟩)) (X.mem_hit_map_act_iff.1 m)⟩
  null_act _ _ _ h _ m := h _ (X.mem_hit_map_act_iff.1 m)

theorem means : (X.sys p).HasMeans p := ⟨X.valid, fun _ _ => rfl, fun s _ => .vanish ⟨fun v m => by
  choose F h using m
  exact ⟨Finset.univ.biUnion F, fun a n m => (congrArg mean (funext fun i => h i a (fun k => n (by simpa using ⟨i, k⟩)) m)).trans (mean_const 0)⟩⟩
  (X.hit s) fun _ _ => .rfl⟩

def sum (η : List (G × W) → M) (s : List (G × W)) (f : A → ZMod p) : M := ∑ᶠ a, f a • η (s.map (X.off a))

theorem sum_single (η : _ → M) (s) (c : ZMod p) : X.sum η s (Pi.single 0 c) = c • η s := (finsum_eq_single _ 0 (by simp +contextual)).trans (by simp)

theorem sum_act (η : _ → M) (γ) (s : List _) (f) :
    X.sum η (s.map (X.act γ)) ((X.sys p).ρ γ f) = X.sum (fun s => η (s.map fun v => (γ.g * v.1, R γ.g v.2))) s f :=
  finsum_eq_of_bijective _ ((ρ.apply_bijective γ.g⁻¹).comp (Equiv.subRight γ.v).bijective) fun a => by rw [off_act]; rfl

section
variable {η : List (G × W) → M} (k : ∀ s, s.map Prod.snd ∈ miss {0} → η s = 0)
include k

theorem sum_eq {s} {f : A → ZMod p} (F : Finset A) (h : ∀ a ∉ F, a ∈ X.hit s → f a = 0) : X.sum η s f = ∑ a ∈ F, f a • η (s.map (X.off a)) :=
  finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun a n => smul_eq_zero.2 ((em' _).imp (h a n) (k _)))

theorem sum_add (s) : ∀ f ∈ (X.sys p).sub s, ∀ g ∈ (X.sys p).sub s, X.sum η s (f + g) = X.sum η s f + X.sum η s g := fun f ⟨F, a⟩ g ⟨F', b⟩ => by
  iterate 3 rw [X.sum_eq k (F ∪ F') (by simp +contextual [a, b])]
  simp [add_smul, Finset.sum_add_distrib]
end

variable [StableData p] [Stable p]

theorem collapse {L χ θ} (h : IsLin p R L χ θ) : Sp (X.sys p) ((line p χ).comp (Aff.lin ρ)) (Pic.comap (Aff.lin ρ) L) (finrank ℝ W) (X.sum θ) := by
  have one (s a c) : Pi.single a c ∈ (X.sys p).sub s := ⟨{a}, by simp +contextual⟩
  refine Sp.of_pull (r := Aff.inr ρ) (Ψ := sphSys (ZMod p) R) (π := id) (f := fun c => Pi.single 0 c) surjective_id X.means
    ⟨by simp [act], fun _ _ => linOn_of_add (by simp [Pi.single_add]), fun γ _ _ _ _ => by ext; simp [Pi.single_apply, map_eq_zero_iff _ (ρ.apply_bijective _).1],
      fun _ _ _ _ => one _ _ _, fun s _ c _ m a k => (mem_linSys.1 m).elim (fun m => Pi.single_eq_of_ne (by rintro rfl; exact k (by rwa [off_zero, List.map_id, List.map_id])) _) (by rintro rfl; exact congrFun (Pi.single_zero (M := fun _ : A => ZMod p) 0) a)⟩
    (isMean_of_line (LinearMap.single _ (fun _ : A => ZMod p) 0)) (fun k => ?_)
    ⟨X.valid, fun s _ => X.sum_add h.supp s, fun s _ f _ z => X.sum_eq h.supp ∅ fun a _ => z a, fun γ s l f _ => ?_, fun s _ f ⟨F, m⟩ => ?_⟩
    ((h.sp.cast (Pic.comap_id _).symm).congr (by simp [sum_single]))
  · set Ψ := (sphSys (ZMod p) R).res ((Aff.lin ρ).comp (Aff.inr ρ)).ker.subtype
    set Φ := (X.sys p).res (Aff.lin ρ).ker.subtype
    have v : Φ.Valid := X.valid.res _ Subtype.val_injective
    have z (s) (m : s.map Prod.snd ∈ miss {0}) : Ψ.of s 1 = 0 := Sys.of_null (mem_linSys.2 (.inl m))
    have sm (s c) : c • Ψ.of s 1 = Ψ.of s c := by simpa using ((Ψ.isCo_of.lin s).smul c 1 trivial).symm
    have co : Φ.IsCo (X.sum (Ψ.of · 1)) := ⟨by simp [sum], fun s => linOn_of_add (X.sum_add z s), fun s f _ m => X.sum_eq z ∅ fun a _ => m a,
      fun γ s f _ _ => (X.sum_act _ γ s f).trans (by simp)⟩
    have bi : Bijective (Ψ.map Φ id fun c => Pi.single 0 c) := by
      refine (show Ψ.Ch ≃ₗ[ZMod p] Φ.Ch from .ofLinear (Ψ.map Φ id fun c => Pi.single 0 c)
        (Φ.desc (X.sum (Ψ.of · 1))) (Sys.hom_ext fun s _ f m => ?_) (Sys.hom_ext fun s _ c m => ?_)).bijective
      · have ⟨F, hF⟩ := m
        let o : Φ.sub s →+ Φ.Ch := .mk' (Φ.of s ·) fun a b => (Φ.isCo_of.lin s).add _ a.2 _ b.2
        have : o (∑ a ∈ F, ⟨_, one s a (f a)⟩ - ⟨f, m⟩) = 0 := Sys.of_null fun a m => by
          rw [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply]
          exact sub_eq_zero.2 <| (Finset.sum_pi_single a f F).trans (ite_eq_left_iff.2 fun n => (hF a n m).symm)
        rw [map_sub, sub_eq_zero, map_sum] at this
        rw [LinearMap.comp_apply, co.desc_of m, X.sum_eq z F hF, map_sum]
        refine (Finset.sum_congr rfl fun a _ => ?_).trans this
        rw [sm, k.map_of trivial]
        exact (congrArg₂ Φ.of (by simp [Φ, act, off, sub_eq_neg_add]) (by ext; simp [Φ, Pi.single_apply])).trans (v.of_act ⟨⟨-a, 1⟩, rfl⟩ (one s a (f a)))
      · rw [LinearMap.comp_apply, k.map_of m, co.desc_of (one _ _ _), sum_single, sm]; simp
    have cm := (k.isHom (h.sp.1.1.res _ Subtype.val_injective) v).comm
    exact ⟨fun x => bi.2.forall.2 fun y _ e => ⟨y, bi.1 (by rw [← e, cm])⟩, bi.2.forall.2 fun x e => ⟨x, 0, bi.1 (by rw [← cm, e, map_zero]), by simp⟩⟩
  · refine (X.sum_act _ γ s f).trans ((finsum_congr fun a => ?_).trans (mul_finsum _ _).symm)
    exact h.sp.isCocycle_of_spherical.nat γ.g (s.map (X.off a)) (by simpa) (f a) trivial
  · rw [ArtinSoluble.Z.K.cob_congr fun t le _ => X.sum_eq h.supp F fun a n k => m a n (X.hit_mono le k)]
    simp [ArtinSoluble.Z.K.cob_sum, ArtinSoluble.Z.K.cob_mul, ← ArtinSoluble.Z.K.cob_map, h.closed]

end Real

variable {J P : Type} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem finite_integer_points_of_isCompact (E : J → P →ₗ[ℝ] W) {K : Set (P × W)} (c : IsCompact K) (li : ∀ v ∈ K, LinearIndependent ℝ (E · v.1)) :
    {z : J → ℤ | ∃ v ∈ K, ∑ i, z i • E i v.1 = v.2}.Finite := by
  have ct (i) := (E i).continuous_of_finiteDimensional
  obtain ⟨ε, pos, le⟩ := (c.prod (isCompact_sphere (0 : J → ℝ) 1)).exists_forall_le' (f := fun y => ‖∑ i, y.2 i • E i y.1.1‖) (a := 0)
    (Continuous.continuousOn (by fun_prop)) fun y m => norm_pos_iff.2 fun z =>
      ne_zero_of_mem_unit_sphere ⟨_, m.2⟩ (funext (Fintype.linearIndependent_iff.1 (li _ m.1) _ z))
  obtain ⟨B, -, hB⟩ := c.isBounded.exists_pos_norm_le
  refine (isCompact_closedBall (0 : J → ℤ) (B / ε)).finite_of_discrete.subset fun z ⟨v, m, e⟩ => mem_closedBall_zero_iff.2 ((le_div_iff₀ pos).2 ?_)
  refine le_trans ?_ ((norm_snd_le v).trans (hB v m))
  let x (i) : ℝ := z i
  show ‖x‖ * ε ≤ _
  rcases eq_or_ne x 0 with z | ne
  · simp [z]
  have := le (v, ‖x‖⁻¹ • x) ⟨m, by simp [norm_smul, ne]⟩
  rw [← le_inv_mul_iff₀ (norm_pos_iff.2 ne)]
  simpa [mul_smul, ← Finset.smul_sum, x, Int.cast_smul_eq_zsmul, e, norm_smul] using this

variable [StableData p] [Stable p] {Q H : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {r : Representation ℤ H Q} (D : Frame p r)

theorem Frame.tw_real [Module ℚ A] (f : G →* H) (ι : A →+ Q) (hι : ∀ γ a, ι (ρ γ a) = r (f γ) (ι a)) (de : DenseRange ι) (b : Basis J ℚ A) (L : AddSubgroup Q)
    (cL : IsCompact (L : Set Q)) (oL : IsOpen (L : Set Q)) (mem : ∀ a, ι a ∈ L ↔ a ∈ Submodule.span ℤ (Set.range b)) (E : A →+ P →ₗ[ℝ] W) {C : Set P}
    (cv : Convex ℝ C) (ba : ∀ h ∈ C, ∃ β : Basis J ℝ W, ∀ i, E (b i) h = β i) (h : G → P) (hC : ∀ g, h g ∈ C)
    (eqv : ∀ γ g a, E (ρ γ a) (h (γ * g)) = R γ (E a (h g))) : Pic.comap f D.tw = linTw p R := by
  let := Module.compHom W (algebraMap ℚ ℝ)
  let X : Real ρ R := ⟨fun g => .mk' (E · (h g)) (by simp), fun g => by
    obtain ⟨β, e⟩ := ba _ (hC g)
    exact LinearMap.injective_of_linearIndependent (f := AddMonoidHom.toRatLinearMap (.mk' (E · (h g)) (by simp))) b.span_eq
      (show LinearIndependent ℚ fun i => E (b i) (h g) by simp only [e]; exact β.linearIndependent.restrict_scalars' ℚ), eqv⟩
  have Xe (g a) : X.e g a = E a (h g) := rfl
  have sp {a} (m : ι a ∈ L) := (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((mem a).1 m)
  have fin (s) {U} (c : IsCompact U) : (ι ⁻¹' U ∩ X.hit s).Finite := by
    refine c.induction_on (by simp) (fun _ _ le f => f.subset fun _ m => ⟨le m.1, m.2⟩) (fun _ _ a b => by simp [Set.union_inter_distrib_right, a, b]) fun x _ => ?_
    obtain ⟨a₀, m⟩ := de.exists_mem_open (oL.preimage (continuous_sub_left x)) ⟨x, by simp⟩
    let l := s.map fun v => (h v.1, v.2 - E a₀ (h v.1))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((oL.preimage (continuous_sub_right (ι a₀))).mem_nhds m),
      ((finite_integer_points_of_isCompact (E ∘ b) (l.finite_toSet.isCompact_convexHull ℝ) fun v m => ?_).image fun z => ∑ i, z i • b i + a₀).subset fun a m => ?_⟩
    · obtain ⟨β, e⟩ := ba v.1 (convexHull_min (t := Prod.fst ⁻¹' C) (List.forall_mem_map.2 fun _ _ => hC _) (cv.linear_preimage (.fst ℝ P W)) m)
      simpa [e] using β.linearIndependent
    · obtain ⟨z, e⟩ := sp (a := a - a₀) (by simpa using m.1)
      refine ⟨z, by_contra fun n => m.2 ?_, by simp [e]⟩
      simpa [l, comp_def, Real.off, Xe] using (map_mem_miss (LinearMap.snd ℝ P W - E (a - a₀) ∘ₗ .fst ℝ P W) (B := {0}) (s := l)).2
        fun v m k => n ⟨v, m, Eq.trans (by rw [← e]; simp) (sub_eq_zero.1 k).symm⟩
  obtain ⟨χ, θ, li⟩ := exists_lin p R
  let w : Aff ρ →* Aff r := Aff.map f ι hι
  have v := (D.act.comap w).mn.cst (cst_valid ((D.act.comap w).rep p) (X.valid (p := p)).1 (X.valid (p := p)).2 (X.valid (p := p)).3)
  obtain ⟨c, c1, c2⟩ := D.model w (Aff.lin ρ) f (fun _ => rfl) v (.aff _ _ _ bijective_of_rat de) .id bijective_id .id (D.act.comap w).rep_f
  refine c1.unique (χ' := χ) Aff.lin_surj c2 (((X.collapse li).pull v (.id _) (cst_isMap id (LinearMap.funLeft _ _ ι ∘ₗ Submodule.subtype _) (fun _ _ => rfl)
    (fun γ u => funext fun a => congrArg u.1 (by simp [w, hι, sub_eq_neg_add])) fun s u =>
      ⟨(fin s u.2.2).toFinset, fun a n m => image_eq_zero_of_notMem_tsupport (f := u.1) (by simpa [m] using n)⟩) fun _ => rfl).cast (Pic.comap_id _)) fun k co e => ?_
  obtain ⟨β, hβ⟩ := ba _ (hC 1)
  let u : Sc p Q := ⟨_, indicator_mem_schwartz cL oL⟩
  obtain ⟨s, far, ne⟩ := (li.thom 1).ne_periodic β (c := fun s => k (s.map (1, ·)) u) (co.1 _) fun i s =>
    Eq.trans (congrArg₂ k (by simp [Real.act, Xe, hβ, add_comm]) (by
      ext; simp [u, w, Set.indicator, add_mem_cancel_left (neg_mem ((mem _).2 (Submodule.subset_span ⟨i, rfl⟩)))])) (co.4 ⟨⟨b i, 1⟩, rfl⟩ _ u trivial trivial)
  have := e (s.map (1, ·)) u trivial
  rw [ArtinSoluble.Z.K.cob_map, cut] at this
  refine ne (this.trans ?_)
  split_ifs with l
  · refine (finsum_eq_single _ 0 fun a n => smul_eq_zero.2 ((em' (ι a ∈ L)).imp (Set.indicator_of_notMem · _) fun m => li.supp _ ?_)).trans (by simp [u])
    simpa [comp_def, Real.off, sub_eq_add_neg] using far (-X.e 1 a)
      (neg_mem ((Submodule.mem_span_range_iff_exists_fun ℤ).2 ((sp m).imp fun z e => by simp [← e, Xe, hβ]))) (by simpa [map_eq_zero_iff _ (X.inj 1)])
  · exact (li.len _ l).symm

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
