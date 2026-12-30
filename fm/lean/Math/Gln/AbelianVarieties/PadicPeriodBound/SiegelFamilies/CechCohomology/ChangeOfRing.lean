import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.OneFibre

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Finset Matrix
variable {κ A R : Type} {g : ℕ} [CommRing A] [CommRing R]

lemma chB_map (f : A →+* R) (L : Subring A) (u : κ → κ → A) (s : Set κ) : (chB L u s).map f = chB (L.map f) (fun i j => f (u i j)) s := by
  rw [chB, chB, RingHom.map_closure, Set.image_union, Subring.coe_map]
  congr 2
  ext y
  exact ⟨fun ⟨_, ⟨i, h, j, e⟩, c⟩ => ⟨i, h, j, by rw [← c, e]⟩, fun ⟨i, h, j, e⟩ => ⟨_, ⟨i, h, j, rfl⟩, e.symm⟩⟩
lemma chB_mono {L L' : Subring A} (h : L ≤ L') (u : κ → κ → A) {s t : Set κ} (h' : s ⊆ t) : chB L u s ≤ chB L' u t :=
  Subring.closure_mono (Set.union_subset_union h fun _ ⟨i, a, b⟩ => ⟨i, h' a, b⟩)

variable {L : Subring A} {B : Set κ → Subring A} {ph : κ → Fin g → A}
lemma ind_pull {T : Type} {R : T → Type} [∀ t, CommRing (R t)] (f : ∀ t, A →+* R t) (L' : ∀ t, Subring (R t)) (B' : ∀ t, Set κ → Subring (R t))
    (h1 : ∀ t, ∀ x ∈ L, f t x ∈ L' t) (h2 : ∀ t s, ∀ x ∈ B s, f t x ∈ B' t s) (h3 : ∀ x, (∀ t, f t x = 0) → x = 0)
    (h : ∀ t, I1 (L' t) (B' t) (fun i k => f t (ph i k)) ∧ I2 (L' t) (B' t) fun i k => f t (ph i k)) : I1 L B ph ∧ I2 L B ph := by
  refine ⟨fun a e he => funext fun k => Subtype.ext (h3 _ fun t => ?_), fun N v hN hv => Matrix.ext fun k l => Subtype.ext (h3 _ fun t => ?_)⟩
  · refine congrArg Subtype.val (congrFun ((h t).1 (fun k => ⟨_, h1 t _ (a k).2⟩) (f t e) fun i => ?_) k)
    simpa [map_sum] using h2 t _ _ (he i)
  · refine congrArg Subtype.val (congrFun (congrFun ((h t).2 (of fun k l => ⟨_, h1 t _ (N k l).2⟩) (fun i => f t (v i)) ?_ fun i j => ?_) k) l)
    · ext k l
      have : N l k = -N k l := congrFun (congrFun hN k) l
      simp [this]
    · simpa [map_sum] using h2 t _ _ (hv i j)

variable {f : A →+* R} (hf : Function.Injective f)
include hf
lemma mem_inj {S : Subring A} {x : A} : f x ∈ S.map f ↔ x ∈ S := ⟨fun ⟨_, a, b⟩ => hf b ▸ a, fun h => ⟨x, h, rfl⟩⟩
lemma coh_pull (o : κ) (h : Coh (L.map f) (fun s => (B s).map f) fun i k => f (ph i k)) : Coh L B ph := by
  refine ⟨fun x hx => (mem_inj hf).1 (h.1 _ fun i => ⟨x, hx i, rfl⟩), fun v hv => ?_,
    ind_pull (T := Unit) (fun _ => f) (fun _ => L.map f) (fun _ s => (B s).map f) (fun _ x h => ⟨x, h, rfl⟩) (fun _ _ x h => ⟨x, h, rfl⟩) (fun x h => hf ((h ()).trans (map_zero f).symm)) fun _ => h.2.2⟩
  obtain ⟨a, e, he⟩ := h.2.1 (fun i => f (v i)) fun i j => ⟨_, hv i j, map_sub _ _ _⟩
  choose a' h1 h2 using fun k => Subring.mem_map.1 (a k).2
  obtain ⟨b, -, hb⟩ := he o
  refine ⟨fun k => ⟨a' k, h1 k⟩, v o - b - ∑ k, a' k * ph o k, fun i => (mem_inj hf).1 ?_⟩
  convert he i using 1
  simp only [map_sub, map_sum, map_mul, h2, hb]; ring
lemma coh_push (o : κ) (h : Coh L B ph) : Coh (L.map f) (fun s => (B s).map f) fun i k => f (ph i k) := by
  refine ⟨fun x hx => ?_, fun v hv => ?_, fun a e he => ?_, fun N v hN hv => ?_⟩
  · obtain ⟨y, -, rfl⟩ := hx o
    exact ⟨y, h.1 y fun i => (mem_inj hf).1 (hx i), rfl⟩
  · choose w h1 h2 using fun i => Subring.mem_map.1 (hv i o)
    obtain ⟨a, e, he⟩ := h.2.1 w fun i j => (mem_inj hf).1 (by rw [map_sub, h2, h2, sub_sub_sub_cancel_right]; exact hv i j)
    refine ⟨fun k => ⟨f (a k), _, (a k).2, rfl⟩, f e + v o, fun i => ⟨_, he i, ?_⟩⟩
    simp only [map_sub, map_sum, map_mul, h2]; ring
  · choose a' h1 h2 using fun k => Subring.mem_map.1 (a k).2
    obtain ⟨b, -, hb⟩ := he o
    have := h.2.2.1 (fun k => ⟨a' k, h1 k⟩) (b - ∑ k, a' k * ph o k) fun i => (mem_inj hf).1 (by
      convert he i using 1
      simp only [map_sub, map_add, map_sum, map_mul, h2, hb]; ring)
    exact funext fun k => Subtype.ext (by rw [← h2, show a' k = 0 from congrArg Subtype.val (congrFun this k), map_zero]; rfl)
  · choose a' h1 h2 using fun k l => Subring.mem_map.1 (N k l).2
    choose w h3 h4 using fun i => Subring.mem_map.1 (hv i o)
    have := h.2.2.2 (of fun k l => ⟨a' k l, h1 k l⟩) (fun i => w i - ∑ k, ∑ l, a' k l * ph i k * (ph i l - ph o l)) ?_ fun i j => (mem_inj hf).1 (by
      convert hv i j using 1
      simp only [of_apply, map_sub, map_add, map_sum, map_mul, h2, h4]; ring)
    · exact Matrix.ext fun k l => Subtype.ext (by
        rw [← h2, show a' k l = 0 from congrArg Subtype.val (congrFun (congrFun this k) l), map_zero]; rfl)
    · ext k l
      have : N l k = -N k l := congrFun (congrFun hN k) l
      exact hf (by simp [h2, this])
lemma flat_map {S : Subring A} (h : L ≤ S) (h' : L.map f ≤ S.map f) (H : (Subring.inclusion h).Flat) : (Subring.inclusion h').Flat := by
  have := (RingHom.Flat.comp (RingHom.Flat.of_bijective (f := (L.equivMapOfInjective f hf).symm.toRingHom) (RingEquiv.bijective _)) H).comp
    (RingHom.Flat.of_bijective (f := (S.equivMapOfInjective f hf).toRingHom) (RingEquiv.bijective _))
  convert this using 1
  refine RingHom.ext fun x => Subtype.ext ?_
  obtain ⟨x, rfl⟩ := (L.equivMapOfInjective f hf).surjective x
  simp
omit hf
lemma chart_condition_of_flat_inclusion [Fintype κ] {x : κ → Aˣ} (h : ∀ s, (Subring.inclusion (le_chartRing L (uu x) s)).Flat) (s : Finset κ) : Col (ChartSubmodule L x s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · intro J a v hv _
    rw [mem_chartSections_empty_iff.1 hv]; exact zero_mem _
  · letI := (Subring.inclusion (le_chartRing L (uu x) s)).toAlgebra
    haveI : Module.Flat L (chB L (uu x) s) := h s
    let f : chB L (uu x) s →ₗ[L] A := ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    convert col_flat f Subtype.val_injective using 1
    ext v
    exact (mem_chartSubmodule_iff hs).trans ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ y.2⟩

theorem spans_family_of_forall_maximal {τ : Type} [Fintype τ] [Fintype κ] [LinearOrder κ] [Nonempty κ] [IsNoetherianRing L] {x : κ → Aˣ}
    (h : ∀ s, (Subring.inclusion (le_chartRing L (uu x) s)).Flat) {r : ℕ} {η : τ → Finset κ → A}
    (hm : ∀ m : Ideal L, m.IsMaximal → CocyclesModIdealComeFrom (ChartSubmodule L x) r (LowDegreeSpanSubmodule L x r η) m) : Sp L x r η :=
  spans_iff_cocycles_le.2 (fam (chartSections_monotone L x) (chart_condition_of_flat_inclusion h) span_add_coboundary_le_ker le_sup_right (twistedGenerators_hasFiniteCechGroup _ _ _ _) (fun J => hf_smul J _) hm ⊥).bot

lemma zeta_mem {n : ℕ} {X : Dat A n g κ} (hG : X.Gen) (hR : X.Rules) (i j k) : X.ph i k - X.ph j k ∈ X.B {i, j} := by
  have h := hR.du j i k
  have : X.ph i k - X.ph j k = X.u i j * X.d (zi k) (X.u j i) := by rw [h.2.1, ← mul_assoc, hR.coc.2.2, hR.coc.2.1, one_mul]
  rw [this]
  have h2 := h.2.2
  rw [(hG.1 _).1] at h2 ⊢
  exact mul_mem (Subring.subset_closure (.inr ⟨i, by simp, j, rfl⟩)) (chB_mono le_rfl _ (by simp) h2)

lemma ex_pt {K L : Type} [Field K] [CommRing L] (j : K →+* ℂ) (f : K →+* L) (hf : f.FiniteType) (m : Ideal L) (hm : m.IsMaximal) :
    ∃ φ : L →+* ℂ, RingHom.ker φ = m ∧ ∀ c, φ (f c) = j c := by
  letI := f.toAlgebra
  letI := j.toAlgebra
  haveI : Algebra.FiniteType K L := hf
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing K (L ⧸ m)
  let ψ : (L ⧸ m) →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk m), ?_, fun c => ψ.commutes c⟩
  rw [RingHom.ker_comp_of_injective _ ψ.toRingHom.injective, Ideal.mk_ker]

end MumfordTateTateForms.LG.LevelRing.P
