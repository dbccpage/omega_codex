import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Topology Module Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.MotivicMarkedExtensions
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
variable {K Ω F : Type} [Field K] [Field Ω] [Algebra K Ω]
def FunctionsOfWeightAtMost (π : Γ →* Ω ≃ₐ[K] Ω) (ι : Ω →+* Qb p) (a : ℕ) : Set (Γ → ℂ_[p]) := {F | ∃ m : Set.Iic a, ∀ᶠ z in 𝓝 1 ⊓ 𝓟 (PairsOverPlace π ι), (fun e => z.2 • F (z.1⁻¹ * e)) = (zC p (padicCyclotomicChar z.2 : ℤ_[p]ˣ) ^ m.1)⁻¹ • F}
theorem span_ef_one_pow_le_span_ef (π : Γ →* Ω ≃ₐ[K] Ω) (ι : Ω →+* Qb p) (a : ℕ) : Submodule.span ℂ_[p] (FunctionsOfWeightAtMost π ι 1) ^ a ≤ .span _ (FunctionsOfWeightAtMost π ι a) := a.rec (Submodule.one_le.2 (Submodule.subset_span ⟨⟨0, Nat.le_refl 0⟩, .of_forall fun z => funext fun e => (smul_one z.2).trans (by simp)⟩)) fun a i =>
  (mul_le_mul_left i _).trans ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono (by
    rintro _ ⟨f, ⟨m, u⟩, g, ⟨n, v⟩, rfl⟩
    exact ⟨⟨m + n, Nat.add_le_add m.2 n.2⟩, (u.and v).mono fun z o => funext fun e => (smul_mul' ..).trans ((congrArg₂ (· * ·) (congrFun o.1 e) (congrFun o.2 e)).trans (by simp; ring))⟩)))
variable [NumberField K] [IsAlgClosure K Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] [IsTopologicalGroup Γ] {r : ℕ} {C : Fin r → IntermediateField Ω F} {ϖ : Γ → Ω → Ω} {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut F} {ρ : Γ → End ℂ_[p] (CurveHomProduct p C)}
  (m1 : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (m2 : ∀ e, IsCurvePermutingAction C (ϖ e) (σ e) (a e) (ρ e))
include m1 m2
set_option maxHeartbeats 800000 in
variable (K) in
theorem curve_action_continuous_rep_weight_le_one : FiniteDimensional ℂ_[p] (CurveHomProduct p C) ∧ (∃ ρ' : Γ →* End ℂ_[p] (CurveHomProduct p C), ρ' = ρ) ∧ (∀ l k v, Continuous fun e => (ρ e l k).1 v) ∧ ∀ _ : p ≠ 2, ∀ π : Γ →* Ω ≃ₐ[K] Ω, (∀ e, ϖ e = π e) → ∀ ι l k v, (fun e => (ρ e⁻¹ l k).1 v) ∈ Submodule.span ℂ_[p] (FunctionsOfWeightAtMost π ι 1) := by
  classical
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := Algebra.IsAlgebraic.trans ℚ K Ω
  choose g x _ b1 b2 using fun i => completeCurveMapsFreeValues_holds p Ω F (C i) ⟨(IsAlgClosed.lift : Ω →ₐ[ℚ] Qb p)⟩ (m1 i).1
  have vl e i k (h : σ e i = k) (γ : RingAut F) (o : ∀ z ∈ C i, γ z = a e i z) l (u : Ge (C i)) (v : Ge (C k)) (q : ∀ z, v.1 (γ z) = γ (u.1 z)) : (ρ e l k).1 v = (l i).1 u := by
    subst h
    let w : Ge (C i) := ⟨.ofRingEquiv (f := (a e i)⁻¹ * γ) fun z => (a e i).symm_apply_eq.2 (o z z.2), algEquiv_mem_geometricGroup _⟩
    exact ((m2 e i).2.2 l (w * u * w⁻¹) v fun z => ((congrArg v.1 (γ.apply_symm_apply _).symm).trans (q _)).trans ((a e i).apply_symm_apply _).symm).trans (hc_apply_conj (mem_hc_of_mem_span _) _ _)
  have bk e k (v : Ge (C k)) : ∃ i, σ e i = k ∧ ∃ u : Ge (C i), ∀ z, v.1 (a e i z) = a e i (u.1 z) := by
    obtain ⟨i, rfl⟩ := (σ e).surjective k
    exact ⟨i, rfl, exists_intertwining_geometric_element (m2 e) i v⟩
  have a1 i z (o : z ∈ C i) : z = a 1 i z := by simpa using ((m1 i).2 z o).2 1 1
  have o1 i z (o : z ∈ C i) : ∀ᶠ e in 𝓝 (1 : Γ), σ e i = i ∧ a e i z = z := ((m1 i).2 z o).1.mem_nhds ⟨by simp, (a1 i z o).symm⟩
  have r1 l k v : (ρ 1 l k).1 v = (l k).1 v := vl 1 k k (by simp) 1 (a1 k) l v v fun _ => rfl
  have rm e' e l k v : (ρ (e' * e) l k).1 v = (ρ e' (ρ e l) k).1 v := by
    obtain ⟨j, rfl, u', q'⟩ := bk e' k v
    obtain ⟨i, rfl, u, q⟩ := bk e j u'
    rw [(m2 e' _).2.2 _ _ _ q', (m2 e _).2.2 _ _ _ q]
    exact vl _ i _ (by simp) (a e' (σ e i) * a e i) (fun z o => (((m1 i).2 z o).2 e e').symm) l u v fun z => (q' _).trans (congrArg _ (q z))
  refine ⟨@Module.Finite.pi _ _ _ _ _ _ _ fun i => .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] (x i) ∘ₗ Submodule.subtype _) fun l m o => Subtype.ext ((b2 i).injOn (mem_hc_of_mem_span l) (mem_hc_of_mem_span m) o),
    ⟨⟨⟨ρ, by ext l k v; exact r1 ..⟩, fun _ _ => by ext l k v; exact rm ..⟩, rfl⟩, fun l k v => continuous_iff_continuousAt.2 fun e => ?_, fun p2 π hπ ι l k v => ?_⟩
  · suffices ∀ l, Tendsto (fun e => (ρ e l k).1 v) (𝓝 1) (𝓝 ((l k).1 v)) from ((this (ρ e l)).comp ((continuous_mul_const e⁻¹).tendsto' e 1 (by simp))).congr fun y => (rm ..).symm.trans (by simp)
    intro l s o
    obtain ⟨t, t1, t2⟩ := (mem_nhds_induced ..).1 ((((mem_hc_of_mem_span (l k)).1.comp (continuous_const_mul v)).tendsto' 1 _ (by simp)) o)
    obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff ..).1 t1
    have := (m1 k).1.2.2.2.1
    let B := Finset.univ.image fun i => (finBasis (C k) E i).1
    obtain ⟨J, hJ⟩ := N.exists_finset_algEquiv_inverting (C := C k) (B ∪ B.image v.1)
    refine mem_of_superset (f := 𝓝 (1 : Γ)) ((o1 k 0 (zero_mem _)).and (J.eventually_all.2 fun z _ => o1 k z z.2)) fun e ⟨⟨e1, _⟩, e2⟩ => ?_
    obtain ⟨w, hw⟩ := hJ (a e k) fun z m => (e2 z m).2
    have st z : a e k z ∈ C k ↔ z ∈ C k := by simpa only [e1] using (m2 e k).2.1 z
    let γ := w.toRingEquiv * a e k
    have q z (m : z ∈ C k) : γ z = a e k z := w.commutes ⟨_, (st z).2 m⟩
    let u : Ge (C k) := ⟨.ofRingEquiv (f := γ⁻¹ * v.1.toRingEquiv * γ) fun z => γ.symm_apply_eq.2 (v.1.commutes ⟨_, (congrArg (· ∈ C k) (q z z.2)).mpr ((st z).2 z.2)⟩), algEquiv_mem_geometricGroup _⟩
    have := t2 (a := v⁻¹ * u) (h fun z => LinearMap.congr_fun ((finBasis (C k) E).ext (f₁ := (v⁻¹ * u).1.toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun i => v.1.symm_apply_eq.2 (γ.symm_apply_eq.2
      ((congrArg v.1 (hw _ (by simp [B]))).trans (hw _ (by simp [B])).symm))) z)
    simpa [vl e k k e1 γ q l u v fun z => (γ.apply_symm_apply _).symm] using this
  let Φ : CurveHomProduct p C →ₗ[ℂ_[p]] Γ → ℂ_[p] := .pi fun e => .proj v ∘ₗ Submodule.subtype _ ∘ₗ .proj k ∘ₗ ρ e⁻¹
  change Φ l ∈ _
  rw [← Finset.univ_sum_single l, map_sum]
  refine sum_mem fun i _ => ?_
  have z (l : H1 p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i)))) : (fun x => algebraMap _ _ (l.1 x)) ∈ Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i)))) := Submodule.subset_span (let ⟨a, b, c⟩ := h1_mem.1 l.2
    ⟨(continuous_algebraMap _ _).comp a, fun x y => by simp [b], fun x o => by simp [c x o]⟩)
  choose b hb using fun k => (b1 i).2 (Pi.single k 1)
  obtain ⟨t, t1, t2⟩ := W.complete_curve_weights_zero_one p2 K ι (m1 i).1
  refine (Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _) (.comap (Φ ∘ₗ .single ℂ_[p] (fun i => Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) i) (.span _ (FunctionsOfWeightAtMost π ι 1)))).le (Submodule.mem_comap.2 ?_)
  rw [show l i = ∑ k, (l i).1 (x i k) • ⟨_, z (b k)⟩ from Subtype.ext ((b2 i).injOn (mem_hc_of_mem_span _) (mem_hc_of_mem_span _) (funext fun k => by
    simp [show ∀ j, (b j).1 (x i k) = _ from fun j => congrFun (hb j) k, Pi.single_apply, apply_ite, -Fintype.sum_sum_type])), map_sum]
  refine sum_mem fun j _ => ?_
  have := t2 (b j)
  rw [show rationalFormCombination Subtype.val (.single (b j) 1) = _ from (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)] at this
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.span_le.2 ?_ this)
  rintro _ ⟨⟨d, rfl⟩, m, mm, w⟩
  refine ⟨⟨_, sum_mem fun l _ => Submodule.smul_mem _ _ (z l)⟩, Submodule.subset_span ⟨⟨m, mm⟩, eventually_inf_principal.2 ?_⟩, rfl⟩
  filter_upwards [continuous_fst.continuousAt ((eventually_all.2 fun j => o1 j 0 (zero_mem _)).and (t.eventually_all.2 fun y o => o1 i y (t1 y o))), continuous_snd.continuousAt w] with ζ ⟨n4, n5⟩ n3 o
  refine (eq_inv_smul_iff₀ (pow_ne_zero _ ((padicCyclotomicChar ζ.2).isUnit.map (zC p)).ne_zero)).2 (funext fun e => ?_)
  obtain ⟨j, rfl, u, q⟩ := bk e⁻¹ k v
  obtain ⟨j', h, u', q'⟩ := bk ζ.1 j u
  obtain rfl := (n4 j').1.symm.trans h
  refine (congrArg (_ * ζ.2 • ·) ((congrArg (fun e => (ρ e _ _).1 v) (by simp)).trans ((rm e⁻¹ ζ.1 ..).trans (((m2 _ _).2.2 _ _ _ q).trans (vl _ _ _ h _ (fun _ _ => rfl) _ _ _ q'))))).trans (.trans ?_ ((m2 _ _).2.2 _ _ _ q).symm)
  obtain rfl | ne := eq_or_ne i j'
  · simp only [LinearMap.single_apply, Pi.single_eq_same]
    exact (n3 _ _ (m2 _ i).1 (hπ _ ▸ o) (fun y o => (n5 y o).2) _ _ q').symm
  simp only [LinearMap.single_apply, Pi.single_eq_of_ne' ne]
  exact mul_eq_zero_of_right _ (smul_zero ζ.2)
end ProPGrothendieck.MonodromyTensorLemmas.A
