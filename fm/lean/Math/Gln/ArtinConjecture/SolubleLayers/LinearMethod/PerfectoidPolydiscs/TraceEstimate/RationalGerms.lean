import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets
noncomputable section
open Filter Topology
open MvPolynomial (eval aeval)
namespace ArtinSoluble.L.BerkovichSpaces.TraceEstimate
variable {p : ℕ} [Fact p.Prime] {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k : ℤ} {Ω : Geo p} {G G' : CylinderFunction ℂ_[p] R} {r s : ℝ}

def Val (φ : R →ₐ[ℂ_[p]] Ω) (G : CylinderFunction ℂ_[p] R) (a : Ω) : Prop := (Pt.of φ).IsAnalyticNear G ∧ ∃ P Q : MvPolynomial R ℂ_[p],
  φ (aeval id Q) ≠ 0 ∧ φ (aeval id P) = a * φ (aeval id Q) ∧ ∀ᶠ u in (Pt.of φ).near, eval u P = G u * eval u Q

namespace Val
variable {φ : R →ₐ[ℂ_[p]] Ω} {a b : Ω}

theorem const (c : ℂ_[p]) : Val φ (algebraMap _ _ c) (algebraMap _ _ c) := ⟨Pt.isAnalytic_const _ c, .C c, 1, by simp⟩
theorem X (t : R) : Val φ (.X t) (φ t) := ⟨Pt.isAnalytic_coord _ t, .X t, 1, by simp⟩

theorem inv {t : R} (h0 : 0 < r) (h : r < ‖φ t‖) : Val φ (.inv r t) (φ t)⁻¹ := by
  have := norm_pos_iff.1 (h0.trans h)
  refine ⟨Pt.isAnalytic_cylinderInv h, 1, .X t, by simpa, by simp [this], ?_⟩
  filter_upwards [((Pt.of φ).tendsto_coord t).eventually_const_lt h] with u hu
  simp [CylinderFunction.inv_apply, h0, hu, norm_pos_iff.1 (h0.trans hu)]

theorem mul : Val φ G a → Val φ G' b → Val φ (G * G') (a * b) := fun ⟨h, P, Q, n, e, v⟩ ⟨h', P', Q', n', e', v'⟩ =>
  ⟨h.mul h', P * P', Q * Q', by simp [n, n'], by simp only [map_mul, e, e']; ring, by
    filter_upwards [v, v'] with u e e'; simp only [map_mul, e, e', CylinderFunction.mul_apply]; ring⟩

theorem add : Val φ G a → Val φ G' b → Val φ (G + G') (a + b) := fun ⟨h, P, Q, n, e, v⟩ ⟨h', P', Q', n', e', v'⟩ =>
  ⟨h.add h', P * Q' + Q * P', Q * Q', by simp [n, n'], by simp only [map_mul, map_add, e, e']; ring, by
    filter_upwards [v, v'] with u e e'; simp only [map_mul, map_add, e, e', CylinderFunction.add_apply]; ring⟩

theorem smul (c : ℂ_[p]) (h : Val φ G a) : Val φ (c • G) (c • a) := by
  simpa only [Algebra.smul_def] using (const c).mul h

theorem prod (t : Finset I) {G : I → CylinderFunction ℂ_[p] R} {a : I → Ω} (h : ∀ i, Val φ (G i) (a i)) : Val φ (∏ i ∈ t, G i) (∏ i ∈ t, a i) :=
  Finset.prod_hom_rel (by simpa using const (φ := φ) 1) fun i _ _ => (h i).mul

theorem sum (t : Finset I) {G : I → CylinderFunction ℂ_[p] R} {a : I → Ω} (h : ∀ i, Val φ (G i) (a i)) : Val φ (∑ i ∈ t, G i) (∑ i ∈ t, a i) :=
  Finset.sum_hom_rel (by simpa using const (φ := φ) 0) fun i _ _ => (h i).add

theorem pow (n : ℕ) (h : Val φ G a) : Val φ (G ^ n) (a ^ n) := by simpa using prod (.range n) fun _ => h

theorem rename {φ : S →ₐ[ℂ_[p]] Ω} : Val (φ.comp f) G a → Val φ (CylinderFunction.rename f G) a := fun ⟨h, P, Q, n, e, v⟩ => by
  have : ∀ P : MvPolynomial R ℂ_[p], aeval id (P.rename f) = f (aeval id P) := fun P => by
    rw [MvPolynomial.aeval_rename, MvPolynomial.comp_aeval_apply]; rfl
  refine ⟨Pt.IsAnalyticNear.rename (f := f) h, P.rename f, Q.rename f, by rwa [this], by rwa [this, this], ?_⟩
  filter_upwards [((Pt.of φ).tendsto_comp f).eventually v] with u e
  simpa only [MvPolynomial.eval_rename, CylinderFunction.rename_apply] using e

theorem null (h : Val φ G a) (h' : Val φ G' b) (eq : a = b) {β : AlexanderSpanierDeRhamCochain p R} (hβ : β ∈ deRhamComplex.reg (.of φ)) (r0 : 0 < r) :
    AlexanderSpanierDeRhamCochain.fn G * β - AlexanderSpanierDeRhamCochain.fn G' * β ∈ (small r).null (.of φ) := by
  obtain ⟨h, P, Q, n, e, v⟩ : Val φ (G - G') 0 := by simpa [eq, sub_eq_add_neg] using h.add (h'.smul (-1))
  rw [← sub_mul, ← map_sub]
  refine AlexanderSpanierDeRhamCochain.fn_mul_small h (tendsto_zero_iff_norm_tendsto_zero.2 ?_) hβ r0
  have := ((Pt.of φ).tendsto_eval P).div ((Pt.of φ).tendsto_eval Q) (norm_ne_zero_iff.2 n)
  rw [Pt.of_apply, e, zero_mul, norm_zero, zero_div] at this
  refine this.congr' ?_
  filter_upwards [v, ((Pt.of φ).tendsto_eval Q).eventually_ne (norm_ne_zero_iff.2 n)] with u e n
  rw [Pi.div_apply, e, norm_mul, mul_div_cancel_right₀ _ n]
end Val

variable {α β : AlexanderSpanierDeRhamCochain p R}

theorem exact_congr {𝒞 : Cx (Pt p R) (AlexanderSpanierDeRhamCochain p R)} (h : 𝒞.Exact Z k α) (d : β ∈ 𝒞.deg k) (e : 𝒞.NullOn Z (β - α)) : 𝒞.Exact Z k β :=
  ⟨d, h.prim.imp fun _ h => ⟨h.1, fun x hx => by simpa using add_mem (e x hx) (h.2 x hx)⟩⟩

theorem deg_fn_mul (G) (h : β ∈ deRhamComplex.deg k) : AlexanderSpanierDeRhamCochain.fn G * β ∈ deRhamComplex.deg k := zero_add k ▸ AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn G) h

theorem fn_closed (h : deRhamComplex.Closed Z k β) (a : ∀ x ∈ Z, β ∈ deRhamComplex.null x ∨ x.IsAnalyticNear G) (r0 : 0 ≤ r) : (small r).Closed Z k (AlexanderSpanierDeRhamCochain.fn G * β) where
  deg := deg_fn_mul G h.deg
  reg x hx := (a x hx).elim (fun n => AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.mul_null _ n)) fun a => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_fn a) (h.reg x hx)
  supp := h.supp.imp fun _ h => ⟨h.1, h.2.1, fun x hx => AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.mul_null _ (h.2.2 x hx))⟩
  closed x hx := by
    change AlexanderSpanierDeRhamCochain.D _ ∈ _
    rw [AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_fn G)]
    exact add_mem ((a x hx).elim (fun n => AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.mul_null _ n))
      fun a => AlexanderSpanierDeRhamCochain.small_mono (AlexanderSpanierDeRhamCochain.reg_mul_small (h.reg x hx) (AlexanderSpanierDeRhamCochain.small_D_fn a)).2 le_rfl r0)
      (AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.null_smul (AlexanderSpanierDeRhamCochain.mul_null _ (h.closed x hx)) _))

theorem fn_exact (h : deRhamComplex.Exact Z k β) (a : ∀ x ∈ Z, x.IsAnalyticNear G) (r0 : 0 ≤ r) : (small r).Exact Z k (AlexanderSpanierDeRhamCochain.fn G * β) :=
  zero_add k ▸ ((AlexanderSpanierDeRhamCochain.fn_cocycle a).mul_exact₀ (h.toWeighted _)).exact_weighted_mono fun _ _ => ⟨le_rfl, r0⟩

theorem exact_sum {𝒞 : Cx (Pt p R) (AlexanderSpanierDeRhamCochain p R)} {t : Finset I} {α : I → AlexanderSpanierDeRhamCochain p R} (h : ∀ i ∈ t, 𝒞.Exact Z k (α i)) : 𝒞.Exact Z k (∑ i ∈ t, α i) :=
  Finset.sum_induction _ _ (fun _ _ => Cx.Exact.add) .zero h

theorem exact_smul (h : (small r).Exact Z k β) (r0 : 0 ≤ r) {c : ℂ_[p]} (l : ‖c‖ ≤ s) : (small (s * r)).Exact Z k (c • β) := by
  obtain rfl | c0 := eq_or_ne c 0
  · rw [zero_smul]; exact .zero
  · exact h.weighted_smul c0 fun _ _ => ⟨r0, by gcongr⟩

theorem descends_fn {U} {ψ : AlexanderSpanierDeRhamCochain p S} {H : CylinderFunction ℂ_[p] S} (h : Descends deRhamComplex deRhamComplex f Z' U Z k ψ β) (le : U ⊆ Z') (r0 : 0 < r)
    (v : ∀ (Ω : Geo p) (φ : S →ₐ[ℂ_[p]] Ω), .of φ ∈ U → ∃ a, Val (φ.comp f) G a ∧ (ψ ∈ deRhamComplex.null (.of φ) ∨ Val φ H a)) :
    Descends (small r) (small r) f Z' U Z k (AlexanderSpanierDeRhamCochain.fn H * ψ) (AlexanderSpanierDeRhamCochain.fn G * β) := by
  have key : ∀ x ∈ U, (x.comap f).IsAnalyticNear G ∧ (ψ ∈ deRhamComplex.null x ∨ x.IsAnalyticNear H) ∧ AlexanderSpanierDeRhamCochain.fn H * ψ - AlexanderSpanierDeRhamCochain.fn (CylinderFunction.rename f G) * ψ ∈ (small r).null x := by
    intro x hx
    obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    obtain ⟨a, v, n | v'⟩ := v Ω φ hx
    · exact ⟨v.1, .inl n, AlexanderSpanierDeRhamCochain.small_of_null (sub_mem (AlexanderSpanierDeRhamCochain.mul_null _ n) (AlexanderSpanierDeRhamCochain.mul_null _ n))⟩
    · exact ⟨v.1, .inr v'.1, v'.null v.rename rfl (h.top.reg _ (le hx)) r0⟩
  refine ⟨fn_closed h.top (fun x hx => ?_) r0.le, fun x hx => AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.mul_null _ (h.top_null x hx)),
    fn_closed h.base (fun x hx => ?_) r0.le, fun x hx => AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.mul_null _ (h.base_null x hx)), ?_⟩
  · by_cases m : x ∈ U
    exacts [(key x m).2.1, .inl (h.top_null x ⟨hx, m⟩)]
  · obtain ⟨x, m, rfl⟩ | m := em (x ∈ Pt.comap f '' U)
    exacts [.inr (key x m).1, .inl (h.base_null x ⟨hx, m⟩)]
  refine exact_congr (fn_exact (G := CylinderFunction.rename f G) h.eq (fun x m => (key x m).1.rename) r0.le)
    (sub_mem (deg_fn_mul _ h.top.deg) (AlexanderSpanierDeRhamCochain.deg_map (deg_fn_mul _ h.base.deg))) fun x m => ?_
  rw [map_mul, AlexanderSpanierDeRhamCochain.map_fn, mul_sub, sub_sub_sub_cancel_right]
  exact (key x m).2.2

theorem isProper_of (b : Function.Bijective f) (h : ∀ x : Pt p S, x.comap f ∈ Z ↔ x ∈ Z') : IsProper f Z' Z := by
  let e := AlgEquiv.ofBijective f b
  let H : Pt p S ≃ₜ Pt p R := ⟨⟨Pt.comap f, Pt.comap e.symm.toAlgHom, fun x => Pt.ext fun a => congrArg x (e.apply_symm_apply a),
    fun x => Pt.ext fun a => congrArg x (e.symm_apply_apply a)⟩, Pt.continuous_comap _, Pt.continuous_comap _⟩
  refine ⟨fun x => (h x).2, fun V l c => ?_⟩
  rw [above, Set.inter_eq_right.2 fun x (m : x ∈ Pt.comap f ⁻¹' V) => (h x).1 (l m)]
  exact H.isCompact_preimage.2 c

theorem growth [Fintype I] (t : I → R) {s : R} (h : s ∈ Submodule.span ℂ_[p] (.range t)) (a : ℂ_[p]) : ∀ᶠ C in atTop, ∀ Z (β : AlexanderSpanierDeRhamCochain p R), ∀ r > 0,
    deRhamComplex.Closed Z k β → (∀ i, (small r).Exact Z k (AlexanderSpanierDeRhamCochain.var (t i) * β)) → (small (C * r)).Exact Z k (a • (AlexanderSpanierDeRhamCochain.var s * β)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop ‖a * c i‖, eventually_gt_atTop 0] with C l C0 Z β r r0 hβ e
  refine exact_congr (exact_sum (t := .univ) fun i _ => exact_smul (e i) r0.le (l i)) (AlexanderSpanierDeRhamCochain.deg_smul (deg_fn_mul _ hβ.deg) a) fun x hx => ?_
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  simpa only [map_smul, map_sum, Finset.sum_mul, smul_mul_assoc, AlexanderSpanierDeRhamCochain.var] using ((Val.X (∑ i, c i • t i)).smul a).null
    (.sum .univ fun i => (Val.X (t i)).smul (a * c i)) (by simp [Finset.smul_sum, mul_smul]) (hβ.reg _ hx) (mul_pos C0 r0)

end ArtinSoluble.L.BerkovichSpaces.TraceEstimate
