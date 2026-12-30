import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AlexanderSpanierCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.DenseSubfield
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}

namespace AnalyticGerms₂
variable {x : Pt p R} {k : ℤ} {ω : Form ℂ_[p] R} {φ : AlexanderSpanierDeRhamCochain p R}

theorem mem_analyticForms : ω ∈ x.analyticForms ↔ ω ∈ forms (germs x.near) := (forall_congr' fun _ => Pt.isAnalytic_iff_mem_germs).trans mem_forms.symm
theorem mem_nullForms : ω ∈ x.nullForms ↔ ∀ᶠ u in x.near, val u ω = 0 := null_iff.symm

theorem nearOf_eq (y : Pt p S) (f : R →ₐ[ℂ_[p]] S) : nearOf y f = (y.comap f).near := by
  simp [Pt.near_eq, MvPolynomial.comp_aeval_apply]

theorem d_form : deRhamComplex.d (AlexanderSpanierDeRhamCochain.form ω) = AlexanderSpanierDeRhamCochain.form (Form.d ω) := AlexanderSpanierCochain₃.tot_cst ω
theorem d_nil : (deRhamComplex.d φ).val x [] = Form.d (φ.val x []) := AlexanderSpanierCochain₃.tot_nil φ x

theorem form_loc {G : AddSubgroup _} (h : ω ∈ G) : AlexanderSpanierDeRhamCochain.form ω ∈ AlexanderSpanierCochain₃.loc x G := ⟨_, univ_mem, fun _ _ l _ => by cases l; exacts [h, G.zero_mem]⟩

theorem chain_form (h : ω ∈ Form.deg k) (a : ω ∈ forms (germs x.near)) : deRhamComplex.Chain {x} k (AlexanderSpanierDeRhamCochain.form ω) :=
  ⟨⟨⟨{ω, 0}, Set.toFinite _, fun _ l => by cases l; exacts [.inl rfl, .inr rfl]⟩, fun _ l => by
    cases l; exacts [show ω ∈ _ by simpa, Submodule.zero_mem _]⟩, forall_eq.2 (form_loc (mem_analyticForms.2 a)), _, le_rfl, isCompact_singleton,
    fun _ h => (h.2 h.1).elim⟩

theorem IsClosedGerm.form (h : IsClosedGerm x.near k ω) : deRhamComplex.Closed {x} k (AlexanderSpanierDeRhamCochain.form ω) :=
  ⟨chain_form h.1 h.2, by rintro _ rfl; rw [d_form]; exact form_loc (mem_nullForms.2 h.3)⟩

theorem cl_val (h : deRhamComplex.Closed {x} k φ) : IsClosedGerm x.near k (φ.val x []) :=
  ⟨by simpa using h.deg.2 x [], mem_analyticForms.1 (AlexanderSpanierCochain₃.loc_nil (h.reg x rfl)), by rw [← mem_nullForms, ← d_nil]; exact AlexanderSpanierCochain₃.loc_nil (h.closed x rfl)⟩

theorem exact_iff (h : deRhamComplex.Closed {x} k φ) : deRhamComplex.Exact {x} k φ ↔ IsExactGerm x.near k (φ.val x []) := by
  refine ⟨fun ⟨_, b, c, e⟩ => ⟨b.val x [], by simpa using c.deg.2 x [], mem_analyticForms.1 (AlexanderSpanierCochain₃.loc_nil (c.reg x rfl)), ?_⟩, fun ⟨η, a, b, e⟩ => ?_⟩
  · simpa [d_nil, sub_eq_zero] using mem_nullForms.1 (AlexanderSpanierCochain₃.loc_nil (e x rfl))
  rw [← sub_add_cancel φ (AlexanderSpanierDeRhamCochain.form (φ.val x []))]
  refine (AlexanderSpanierDeRhamCochain.exact_point h).add ⟨(cl_val h).form.deg, _, chain_form a b, ?_⟩
  rintro _ rfl
  rw [d_form, ← map_sub]
  exact form_loc (mem_nullForms.2 (by simpa [sub_eq_zero]))

theorem proper_mk (m : Set.MapsTo (Pt.comap f) Z' Z) (h : ∀ V ⊆ Z, IsCompact V → ∃ K, IsCompact K ∧ K ⊆ Z' ∧ above f Z' V ⊆ K) : IsProper f Z' Z :=
  ⟨m, fun V a c => let ⟨K, k, l, l'⟩ := h V a c
    (show K ∩ Pt.comap f ⁻¹' V = above f Z' V from Set.ext fun _ => ⟨fun h => ⟨l h.1, h.2⟩, fun h => ⟨l' h, h.2⟩⟩) ▸
      k.inter_right (c.isClosed.preimage (Pt.continuous_comap f))⟩

theorem proper_nhds (h : IsProper f Z' Z) (hZ : IsSpace Z) {y : Pt p S} (m : y.comap f ∈ Z) : ∃ K ⊆ Z', IsCompact K ∧ K ∈ 𝓝[Z'] y :=
  let ⟨V, a, c, n⟩ := hZ _ m
  ⟨_, Set.inter_subset_left, h.compact V a c, inter_mem self_mem_nhdsWithin ((Pt.continuous_comap f).continuousWithinAt.tendsto_nhdsWithin h.maps n)⟩
end AnalyticGerms₂

theorem Pt.exists_const (x : Pt p ℂ_[p]) {k : ℤ} {φ : AlexanderSpanierDeRhamCochain p ℂ_[p]} (h : deRhamComplex.Closed {x} k φ) : ∃ c : ℂ_[p], deRhamComplex.Exact {x} k (φ - c • 1) := by
  have const (e : Ext ℂ_[p] Empty) : e ∈ (⊥ : Subalgebra ℂ_[p] _) := ExteriorAlgebra.induction (Subalgebra.algebraMap_mem _)
    (fun v => by rw [Subsingleton.elim v 0]; simp) (fun _ _ => mul_mem) (fun _ _ => add_mem) e
  obtain ⟨η, a, e⟩ := (AnalyticGerms₂.gen_of_adjoin (x := x) (v := Empty.elim) (Subsingleton.elim _ _)).surj (AnalyticGerms₂.cl_val h)
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (const (AnalyticGerms₂.val 0 η))
  have := (AnalyticGerms₂.exact_iff (h.sub a.rename.form)).2 e
  rw [show η = algebraMap _ _ c from AnalyticGerms₂.form_ext fun u => by rw [AlgHom.commutes, hc, Subsingleton.elim u 0], AlgHom.commutes, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one] at this
  exact ⟨c, this⟩

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ] {ρ : Γ →* S →ₐ[ℂ_[p]] S}
theorem Pt.DenseAt.bij {x : Pt p S} (h : x.DenseAt f) (k : ℤ) : deRhamComplex.Bij deRhamComplex (AlexanderSpanierDeRhamCochain.map f) {x.comap f} k {x} k := by
  have g : AnalyticGerms₂.Gen x f := fun s ε e => let ⟨a, b, l⟩ := h s ε e; ⟨.X a, .X b, by simpa only [MvPolynomial.aeval_X]⟩
  have cl (φ) (c : deRhamComplex.Closed {x.comap f} k φ) : deRhamComplex.Closed {x} k (AlexanderSpanierDeRhamCochain.map f φ) :=
    c.map (AnalyticGerms₂.proper_mk (by simp) fun _ _ _ => ⟨_, isCompact_singleton, le_rfl, Set.inter_subset_left⟩)
  refine ⟨cl, fun φ c => ?_, fun φ c => ?_⟩
  · rw [AnalyticGerms₂.exact_iff c, AnalyticGerms₂.exact_iff (cl φ c), ← AnalyticGerms₂.nearOf_eq, AlexanderSpanierDeRhamCochain.val_map]
    exact g.ex_iff (AnalyticGerms₂.nearOf_eq x f ▸ AnalyticGerms₂.cl_val c)
  · obtain ⟨η, a, e⟩ := g.surj (AnalyticGerms₂.cl_val c)
    rw [AnalyticGerms₂.nearOf_eq] at a
    exact ⟨_, a.form, (AnalyticGerms₂.exact_iff (c.sub (cl _ a.form))).2 e⟩

theorem IsIso.deRham_bijective_of_isIso (h : IsIso f Z' Z) (hZ : IsSpace Z) (k : ℤ) : deRhamComplex.Bij deRhamComplex (AlexanderSpanierDeRhamCochain.map f) Z k Z' k := by
  have loc {y : Pt p S} {a : AlexanderSpanierDeRhamCochain p R} {G : AddSubgroup (Form ℂ_[p] R)} {G' : AddSubgroup (Form ℂ_[p] S)} (H : ∀ ω ∈ G, Form.rename f ω ∈ G') :
      a ∈ AlexanderSpanierCochain₃.loc (y.comap f) G → AlexanderSpanierDeRhamCochain.map f a ∈ AlexanderSpanierCochain₃.loc y G' := fun ⟨_, n, h⟩ =>
    ⟨_, (Pt.continuous_comap f).tendsto y n, fun _ m _ l => H _ (h _ m _ (List.forall_mem_map.2 l))⟩
  have deg {k} {a : AlexanderSpanierDeRhamCochain p R} : a ∈ deRhamComplex.deg k → AlexanderSpanierDeRhamCochain.map f a ∈ deRhamComplex.deg k := fun ⟨⟨s, fin, m⟩, d⟩ =>
    ⟨⟨_, fin.image (Form.rename f), fun x l => ⟨_, m _ _, (AlexanderSpanierDeRhamCochain.val_map f a x l).symm⟩⟩, fun x l => by
      rw [AlexanderSpanierDeRhamCochain.val_map, AnalyticGerms₂.rename_eq, ← l.length_map (Pt.comap f)]; exact AnalyticGerms₂.subst_deg _ (d _ _)⟩
  have reg (y : Pt p S) (ω) : ω ∈ (y.comap f).analyticForms → Form.rename f ω ∈ y.analyticForms := by
    rw [AnalyticGerms₂.mem_analyticForms, AnalyticGerms₂.mem_analyticForms, ← AnalyticGerms₂.nearOf_eq]; exact AnalyticGerms₂.rename_mem
  have null (y : Pt p S) (ω) (h : ω ∈ (y.comap f).nullForms) : Form.rename f ω ∈ y.nullForms :=
    AnalyticGerms₂.mem_nullForms.2 (((y.tendsto_comp f).eventually (AnalyticGerms₂.mem_nullForms.1 h)).mono fun u e => by
      simp only [Function.comp_def] at e; simp only [AnalyticGerms₂.rename_eq, AnalyticGerms₂.val_subst, CylinderFunction.X_apply, e, map_zero])
  have := isSoft_deRham.bij_of_fibres hZ isSoft_deRham (fun _ m => AnalyticGerms₂.proper_nhds h.1 hZ (h.maps m)) (f := Pt.comap f) (n := 0)
    (T := (AlexanderSpanierDeRhamCochain.map f).toLinearMap.toAddMonoidHom) ⟨Pt.continuous_comap f, fun k a h => by rw [add_zero]; exact deg h,
      fun _ _ _ y _ => loc (reg y), fun _ _ _ y _ => loc (null y),
      fun _ a _ y _ _ => Set.mem_of_eq_of_mem (sub_eq_zero.2 (AlexanderSpanierDeRhamCochain.D_map f a)) (deRhamComplex.null y).zero_mem⟩
    h.maps (fun V a c => ⟨_, Set.inter_subset_left, h.compact V a c, fun y m k => (m.2 ⟨m.1, k⟩).elim⟩) (fun x m k => by
      obtain ⟨y, hy, rfl⟩ := h.bij.surjOn m
      rw [add_zero, show Z' ∩ Pt.comap f ⁻¹' {y.comap f} = {y} from Set.eq_singleton_iff_unique_mem.2 ⟨⟨hy, rfl⟩, fun _ k => h.bij.injOn k.1 hy k.2⟩]
      exact (h.dense y hy).bij k) k
  rwa [add_zero] at this

open Algebra.TensorProduct in
theorem IsAction.smooth [LocallyCompactSpace Γ] (h : IsAction ρ Z') (hZ : IsSpace Z') {k : ℤ} {φ : AlexanderSpanierDeRhamCochain p S} (hφ : deRhamComplex.Closed Z' k φ) :
    ∀ᶠ γ in 𝓝 1, deRhamComplex.Exact Z' k (AlexanderSpanierDeRhamCochain.map (ρ γ) φ - φ) := by
  obtain ⟨A, _, _, a, b, e, ea, eb, gen⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ_[p] A) (a b : S →ₐ[ℂ_[p]] A) (e : Γ → A →ₐ[ℂ_[p]] S),
      (∀ γ, (e γ).comp a = .id _ _) ∧ (∀ γ, (e γ).comp b = ρ γ) ∧ ∀ t, ∃ s : Finset (S × S), ∀ γ, e γ t = ∑ i ∈ s, i.1 * ρ γ i.2 :=
    ⟨TensorProduct ℂ_[p] S S, inferInstance, inferInstance, includeLeft, includeRight, fun γ => productMap (.id _ _) (ρ γ), by simp, by simp,
      fun t => (TensorProduct.exists_finset t).imp fun s e γ => by simp [e]⟩
  have pa (γ) (x : Pt p S) : (x.comap (e γ)).comap a = x := by rw [Pt.comap_comap, ea]; rfl
  have pb (γ) (x : Pt p S) : (x.comap (e γ)).comap b = x.comap (ρ γ) := by rw [Pt.comap_comap, eb]
  have cont {V} (le : V ⊆ Z') (c : IsCompact V) (K) : ContinuousOn (fun q : Γ × Pt p S => q.2.comap (e q.1)) (K ×ˢ V) := by
    refine Pt.isEmbedding.continuousOn_iff.2 (continuousOn_pi.2 fun t q _ => ?_)
    have t1 (s) : Tendsto (fun r : Γ × Pt p S => r.2 s) (𝓝[K ×ˢ V] q) (𝓝 (q.2 s)) := ((Pt.continuous_val s).comp continuous_snd).continuousWithinAt
    have t2 (s) : Tendsto (fun r : Γ × Pt p S => r.2 (ρ r.1 s - ρ q.1 s)) (𝓝[K ×ˢ V] q) (𝓝 0) := Metric.tendsto_nhds.2 fun ε pos =>
      eventually_nhdsWithin_iff.2 <| (((by fun_prop : Continuous fun r : Γ × Pt p S => q.1⁻¹ * r.1).tendsto' q 1 (by simp)).eventually
        (h.cont _ ((h.stable q.1).mono_left le).image_subset (c.image (Pt.continuous_comap _)) s ε pos)).mono fun r l m => by
          have := l _ ⟨_, m.2, rfl⟩
          rw [Pt.comap_apply, map_sub (ρ _), ← AlgHom.mul_apply, ← map_mul, mul_inv_cancel_left] at this
          rwa [Real.dist_0_eq_abs, abs_of_nonneg (Pt.nonneg _ _)]
    obtain ⟨s, hs⟩ := gen t
    refine (t1 (e q.1 t)).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_)
      ((tendsto_finset_sum s fun i _ => (t1 i.1).mul (t2 i.2)).trans_eq (by simp)))
    refine ((dist_comm _ _).trans_le (abs_sub_map_le_sub r.2 (e r.1 t) _)).trans ?_
    simp only [hs, ← Finset.sum_sub_distrib, ← mul_sub, ← map_mul r.2]
    exact Finset.le_sum_of_subadditive r.2 (by simp) (map_add_le_add _) _ _
  let W (K : Set Γ) (V : Set (Pt p S)) := Set.image2 (fun γ x => Pt.comap (e γ) x) K V
  have comp {K V} (k : IsCompact K) (le : V ⊆ Z') (c : IsCompact V) : IsCompact (W K V) := by
    simpa only [W, ← Set.image_prod] using (k.prod c).image_of_continuousOn (cont le c K)
  have ha {K} (k : IsCompact K) : IsProper a (W K Z') Z' := AnalyticGerms₂.proper_mk (by rintro _ ⟨γ, -, x, m, rfl⟩; rwa [pa]) fun V le c =>
    ⟨_, comp k le c, Set.image2_subset_left le, by rintro _ ⟨⟨γ, g, x, -, rfl⟩, m⟩; exact ⟨γ, g, x, pa γ x ▸ m, rfl⟩⟩
  have mb (K) : Set.MapsTo (Pt.comap b) (W K Z') Z' := by rintro _ ⟨γ, -, x, m, rfl⟩; rw [pb]; exact h.stable γ m
  have hb {K} (k : IsCompact K) : IsProper b (W K Z') Z' := AnalyticGerms₂.proper_mk (mb K) fun V le c => by
    have l := ((mb K⁻¹).mono_left (Set.image2_subset_left le)).image_subset
    refine ⟨_, comp k l ((comp k.inv le c).image (Pt.continuous_comap b)), Set.image2_subset_left l, ?_⟩
    rintro _ ⟨⟨γ, g, x, -, rfl⟩, m⟩
    exact ⟨γ, g, x, ⟨_, ⟨γ⁻¹, by simpa, _, m, rfl⟩, by rw [pb, pb, Pt.comap_comap, show (ρ γ).comp (ρ γ⁻¹) = 1 from map_mul_eq_one ρ (by simp)]; rfl⟩, rfl⟩
  have he {K γ} (k : IsCompact K) (g : γ ∈ K) : IsProper (e γ) Z' (W K Z') := AnalyticGerms₂.proper_mk (fun x m => ⟨γ, g, x, m, rfl⟩) fun V le c =>
    ⟨_, c.image (Pt.continuous_comap a), ((ha k).maps.mono_left le).image_subset, fun x m => ⟨_, m.2, pa γ x⟩⟩
  have cl {K} (k : IsCompact K) := (hφ.map (hb k)).sub (hφ.map (ha k))
  have pull (γ) : AlexanderSpanierDeRhamCochain.map (e γ) (AlexanderSpanierDeRhamCochain.map b φ - AlexanderSpanierDeRhamCochain.map a φ) = AlexanderSpanierDeRhamCochain.map (ρ γ) φ - φ := by simp only [map_sub, AlexanderSpanierDeRhamCochain.map_map, ea, eb, AlexanderSpanierDeRhamCochain.map_id]
  have sp {K} (k : IsCompact K) : IsSpace (W K Z') := fun _ m => AnalyticGerms₂.proper_nhds (ha k) hZ ((ha k).maps m)
  have c1 := isCompact_singleton (x := (1 : Γ))
  have iso : IsIso (e 1) Z' (W {1} Z') := ⟨he c1 rfl, ⟨(he c1 rfl).maps, (Function.LeftInverse.injective (pa 1)).injOn, Set.image2_singleton_left.le⟩,
    fun x _ s ε pos => ⟨a s, 1, by simpa [show e 1 (a s) = s from AlgHom.congr_fun (ea 1) s]⟩⟩
  have ex := ((iso.deRham_bijective_of_isIso (sp c1) k).exact _ (cl c1)).1 (by rw [pull, show ρ 1 = .id _ _ from ρ.map_one, AlexanderSpanierDeRhamCochain.map_id, sub_self]; exact .zero)
  obtain ⟨K₀, c0, n0⟩ := exists_compact_mem_nhds (1 : Γ)
  let ι := {K // IsCompact K ∧ K ∈ 𝓝 1 ∧ K ⊆ K₀}
  have small {U} (m : U ∈ 𝓝 1) : ∃ K : ι, K.1 ⊆ U :=
    let ⟨K, n, le, c⟩ := local_compact_nhds (inter_mem m n0); ⟨⟨K, c, n, fun _ m => (le m).2⟩, fun _ m => (le m).1⟩
  have : Nonempty ι := (small n0).nonempty
  refine (isSoft_deRham.exact_of_iInter (sp c0) (V := fun K : ι => W K Z') (fun K => ?_) (fun K K' => ?_) (cl c0) ?_).elim fun K x =>
    eventually_of_mem K.2.2.1 fun γ g => pull γ ▸ x.map (he K.2.1 g)
  · refine ⟨_, isClosed_closure, (Set.subset_inter (Set.image2_subset_right K.2.2.2) subset_closure).antisymm fun y m => ?_⟩
    obtain ⟨V, le, c, n⟩ := AnalyticGerms₂.proper_nhds (ha K.2.1) hZ ((ha c0).maps m.1)
    have : (𝓝[W K Z'] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 m.2
    exact le (c.isClosed.mem_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) n)
  · exact (small (inter_mem K.2.2.1 K'.2.2.1)).imp fun _ le => (Set.subset_inter_iff.1 le).imp Set.image2_subset_right Set.image2_subset_right
  suffices ⋂ K : ι, W K Z' = W {1} Z' by rwa [this]
  refine subset_antisymm (fun y m => ?_) (Set.subset_iInter fun K => Set.image2_subset_right (by simpa using mem_of_mem_nhds K.2.2.1))
  rw [Set.mem_iInter] at m
  have z := (ha c0).maps (m ⟨K₀, c0, n0, le_rfl⟩)
  have t : Continuous fun γ => (y.comap a).comap (e γ) :=
    (cont (Set.singleton_subset_iff.2 z) isCompact_singleton .univ).comp_continuous (.prodMk_left (y.comap a)) (by simp)
  refine ⟨1, rfl, _, z, tendsto_nhds_unique_of_frequently_eq (t.tendsto 1) tendsto_const_nhds (frequently_iff.2 fun n => ?_)⟩
  obtain ⟨K, le⟩ := small n
  obtain ⟨γ, g, x, -, rfl⟩ := m K
  exact ⟨γ, le g, by rw [pa]⟩
end ArtinSoluble.L.BerkovichSpaces
