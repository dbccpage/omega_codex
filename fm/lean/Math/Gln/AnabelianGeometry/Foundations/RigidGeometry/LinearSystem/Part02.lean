import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.PivotSubfield
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q

theorem span_subset_PK {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {n n₁ : ℕ} (ι : Fin n₁ → Fin n)
    (E : Set (Fin n → Rg)) (S : Set (Fin n₁ → L)) (hS : S ⊆ ProjectedKernel φ ι E) :
    ∀ y ∈ Submodule.span L S, y ∈ ProjectedKernel φ ι E := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨0, by simp, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, fun e he => by simp [mul_add, Finset.sum_add_distrib, ha e he, hb e he], rfl⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨r • a, fun e he => ?_, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i, φ (e i) * (r * a i) = r * ∑ i, φ (e i) * a i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring), ha e he, mul_zero]

theorem comp_mem_span_range {K : Type} [Field K] {α β κ : Type} (ι : α → β) (g : κ → β → K) (x : β → K)
    (hx : x ∈ Submodule.span K (Set.range g)) :
    (fun q => x (ι q)) ∈ Submodule.span K (Set.range fun j q => g j (ι q)) := by
  have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft K K ι) hx
  rw [← Set.range_comp] at this
  exact this

theorem linearSystem_first_property_holds : ProjectedKernelSpannedBySubring := by
  intro Ph _ Rg n n₁ ι E
  obtain ⟨D, B, hD, hB, hBk, hev⟩ := kernel_mem_span_of_system Rg E
  let G : Set (Fin n₁ → Ph) := (fun β q => (β (ι q) : Ph)) '' B
  have hGPK : G ⊆ ProjectedKernel Rg.subtype ι E := by
    rintro _ ⟨β, hβ, rfl⟩
    refine ⟨fun i => (β i : Ph), fun e he => ?_, rfl⟩
    have h1 : ((∑ i, e i * β i : Rg) : Ph) = 0 := by rw [hBk β hβ e he]; rfl
    simpa using h1
  have hPKG : ProjectedKernel Rg.subtype ι E ⊆ Submodule.span Ph G := by
    rintro _ ⟨a, ha, rfl⟩
    have hD' : Rg.subtype D ≠ 0 := by simpa using hD
    have hx := hev Ph Rg.subtype hD' a ha
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft Ph Ph ι) hx
    rw [Set.image_image] at this
    exact this
  obtain ⟨b, hbG, hbs, hbli⟩ := exists_linearIndependent Ph G
  have hbf : b.Finite := hbli.setFinite
  have := hbf.fintype
  let eqv := Fintype.equivFin b
  have hpre : ∀ x : b, ∃ β ∈ B, (fun q => (β (ι q) : Ph)) = x := fun x => hbG x.2
  choose β hβB hβ using hpre
  have hfam : (fun i q => ((β (eqv.symm i) (ι q) : Rg) : Ph)) = (Subtype.val : b → _) ∘ eqv.symm := by
    funext i; exact hβ _
  refine ⟨Fintype.card b, fun i q => β (eqv.symm i) (ι q), ?_, ?_⟩
  · rw [hfam]; exact hbli.comp _ eqv.symm.injective
  · rw [hfam, eqv.symm.surjective.range_comp, Subtype.range_coe, hbs]
    exact Set.Subset.antisymm (fun y hy => span_subset_PK _ ι E G hGPK y hy) hPKG

theorem Ke_holds₂ : PivotFamilyOverSubfield := by
  intro Ph _ k₂ n p V c π hV hpiv hG i q
  have hexp : ∀ v ∈ V, v = ∑ i', v (π i') • c i' := by
    rw [← hV]; intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨j, rfl⟩ := hv; simp [hpiv]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; exact congrArg₂ (· + ·) hx hy
    | smul r x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; exact congrArg _ hx
  have hci : c i ∈ V := hV ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨N, f, w, hw⟩ := Submodule.mem_span_set'.mp (hG hci)
  let y : Fin p → k₂.toSubring := fun i' => if i = i' then 1 else 0
  let g : Fin N → Fin p → k₂.toSubring := fun j i' => ⟨(w j : Fin n → Ph) (π i'), (w j).2.2 _⟩
  have hy : (fun i' => ((y i' : k₂.toSubring) : Ph)) ∈
      Submodule.span Ph (Set.range fun j i' => ((g j i' : k₂.toSubring) : Ph)) := by
    have h1 : (fun i' => ((y i' : k₂.toSubring) : Ph)) = ∑ j, f j • fun i' => ((g j i' : k₂.toSubring) : Ph) := by
      funext i'
      have := congrFun hw (π i')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, hpiv]
      simp only [y]; split_ifs <;> simp
    rw [h1]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨μ, a, hμ, ha⟩ := exists_mul_eq_sum_of_mem_span k₂.toSubring g y hy
  have hμ' : (μ : Ph) ≠ 0 := fun h => hμ (Subtype.ext h)
  let u : Fin n → Ph := ∑ j, ((a j : Ph) / μ) • (w j : Fin n → Ph)
  have huV : u ∈ V := Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (w j).2.1)
  have huk : ∀ q, u q ∈ k₂ := by
    intro q
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact k₂.sum_mem (fun j _ => k₂.mul_mem (k₂.div_mem (a j).2 μ.2) ((w j).2.2 q))
  have huπ : ∀ i', u (π i') = if i = i' then 1 else 0 := by
    intro i'
    have h2 := congrArg (fun r : k₂.toSubring => (r : Ph)) (ha i')
    simp only [y, g] at h2
    push_cast at h2
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : ∑ j, (a j : Ph) / μ * (w j : Fin n → Ph) (π i') = (∑ j, (a j : Ph) * (w j : Fin n → Ph) (π i')) / μ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h3, ← h2]
    field_simp
    split_ifs <;> simp
  have hu : u = c i := by
    rw [hexp u huV]; simp [huπ]
  rw [← hu]; exact huk q

theorem linearSystem_second_property_holds : BasisSpecializesOffFiniteSet := by
  intro Ph L T _ _ Rg ev hev n n₁ ι E p c hli hsp
  obtain ⟨D, B, hD, hB, hBk, hgen⟩ := kernel_mem_span_of_system Rg E
  obtain ⟨D₁, B₁, hD₁, _, hB₁k, hgen₁⟩ :=
    kernel_mem_span_of_system Rg (Set.range fun q : Fin n₁ => fun i : Fin p => c i q)
  have hB₁0 : ∀ β ∈ B₁, β = 0 := by
    intro β hβ
    have h2 := Fintype.linearIndependent_iff.mp hli (fun i => (β i : Ph)) (by
      funext q
      have h1 : ((∑ i, c i q * β i : Rg) : Ph) = 0 := by rw [hB₁k β hβ _ ⟨q, rfl⟩]; rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      push_cast at h1
      rw [← h1]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _))
    funext i; exact Subtype.ext (h2 i)
  haveI := hB.fintype
  have hc : ∀ i, ∃ (μ : Rg) (a : Fin n → Rg), μ ≠ 0 ∧ (∀ e ∈ E, ∑ j, e j * a j = 0) ∧
      ∀ q, μ * c i q = a (ι q) := by
    intro i
    have hci : (fun q => (c i q : Ph)) ∈ ProjectedKernel Rg.subtype ι E := by
      rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hci
    have hD' : Rg.subtype D ≠ 0 := by simpa using hD
    have hxB := hgen Ph Rg.subtype hD' x hx
    rw [Set.image_eq_range] at hxB
    have hxι := comp_mem_span_range ι _ x hxB
    have hy : (fun q => (c i q : Ph)) ∈ Submodule.span Ph
        (Set.range fun (β : B) q => (((β : Fin n → Rg) (ι q) : Rg) : Ph)) := by
      rw [hxe]; exact hxι
    obtain ⟨μ, a, hμ, ha⟩ := exists_mul_eq_sum_of_mem_span Rg (fun (β : B) q => (β : Fin n → Rg) (ι q)) (c i) hy
    refine ⟨μ, ∑ β : B, a β • (β : Fin n → Rg), hμ, ?_, ?_⟩
    · intro e he
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      rw [show ∑ j, e j * (a β * (β : Fin n → Rg) j) = a β * ∑ j, e j * (β : Fin n → Rg) j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring), hBk β β.2 e he, mul_zero]
    · intro q; rw [ha q]; simp [Finset.sum_apply]
  have hb : ∀ β : B, ∃ (ν : Rg) (a : Fin p → Rg), ν ≠ 0 ∧
      ∀ q, ν * (β : Fin n → Rg) (ι q) = ∑ i, a i * c i q := by
    intro β
    have hβV : (fun q => (((β : Fin n → Rg) (ι q) : Rg) : Ph)) ∈
        Submodule.span Ph (Set.range fun i q => (c i q : Ph)) := by
      have hm : (fun q => (((β : Fin n → Rg) (ι q) : Rg) : Ph)) ∈ ProjectedKernel Rg.subtype ι E := by
        refine ⟨fun j => (((β : Fin n → Rg) j : Rg) : Ph), fun e he => ?_, rfl⟩
        have h1 : ((∑ j, e j * (β : Fin n → Rg) j : Rg) : Ph) = 0 := by rw [hBk β β.2 e he]; rfl
        simpa using h1
      rw [← hsp] at hm; exact hm
    exact exists_mul_eq_sum_of_mem_span Rg c (fun q => (β : Fin n → Rg) (ι q)) hβV
  choose μ a hμ ha0 ha using hc
  choose ν b hν hb' using hb
  refine ⟨{t | ev t D = 0} ∪ {t | ev t D₁ = 0} ∪ (⋃ i, {t | ev t (μ i) = 0}) ∪
    ⋃ β : B, {t | ev t (ν β) = 0}, ?_, ?_⟩
  · exact (((hev D hD).union (hev D₁ hD₁)).union (Set.finite_iUnion fun i => hev _ (hμ i))).union
      (Set.finite_iUnion fun β => hev _ (hν β))
  · intro t ht
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at ht
    obtain ⟨⟨⟨htD, htD₁⟩, htμ⟩, htν⟩ := ht
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hker : ∀ e ∈ Set.range (fun q : Fin n₁ => fun i : Fin p => c i q),
          ∑ i, ev t (e i) * g i = 0 := by
        rintro _ ⟨q, rfl⟩
        have := congrFun hg q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        rw [← this]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      have hgs := hgen₁ L (ev t) htD₁ g hker
      have hle : Submodule.span L ((fun β i => ev t (β i)) '' B₁) ≤ ⊥ := by
        rw [Submodule.span_le]; rintro _ ⟨β, hβ, rfl⟩; simp [hB₁0 β hβ]; rfl
      have h0 := hle hgs
      rw [Submodule.mem_bot] at h0
      intro i; exact congrFun h0 i
    · ext y; constructor
      · intro hy
        refine span_subset_PK (ev t) ι E _ ?_ y hy
        rintro _ ⟨i, rfl⟩
        refine ⟨(ev t (μ i))⁻¹ • fun j => ev t (a i j), fun e he => ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          have h1 := congrArg (ev t) (ha0 i e he)
          simp only [map_sum, map_mul, map_zero] at h1
          rw [show ∑ j, ev t (e j) * ((ev t (μ i))⁻¹ * ev t (a i j)) =
              (ev t (μ i))⁻¹ * ∑ j, ev t (e j) * ev t (a i j) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring), h1, mul_zero]
        · funext q
          simp only [Function.comp, Pi.smul_apply, smul_eq_mul]
          rw [← ha i q, map_mul, ← mul_assoc, inv_mul_cancel₀ (htμ i), one_mul]
      · rintro ⟨x, hx, rfl⟩
        have hxB := hgen L (ev t) htD x hx
        have hm := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft L L ι) hxB
        refine (Submodule.span_le.mpr ?_) hm
        rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
        have key : (LinearMap.funLeft L L ι) (fun i => ev t (β i)) =
            (ev t (ν ⟨β, hβ⟩))⁻¹ • ∑ i, ev t (b ⟨β, hβ⟩ i) • fun q => ev t (c i q) := by
          funext q
          simp only [LinearMap.funLeft_apply, Function.comp, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          have h1 := congrArg (ev t) (hb' ⟨β, hβ⟩ q)
          simp only [map_sum, map_mul] at h1
          rw [← h1, ← mul_assoc, inv_mul_cancel₀ (htν _), one_mul]
        rw [key]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
