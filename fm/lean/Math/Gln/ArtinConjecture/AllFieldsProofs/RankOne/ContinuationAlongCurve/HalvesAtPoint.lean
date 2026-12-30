import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Induction.LocalBases
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem form_val_map {G ι A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (c : Form G ι A) (y : G → ι → A) :
    (c.map φ).val (fun g x => φ (y g x)) = φ (c.val y) := by
  simp [Form.val, Form.map, Finsupp.sum_mapRange_index, map_finsuppSum]

theorem form_val_eq {G ι A : Type} [CommRing A] (c : Form G ι A) (y : G → ι → A) :
    c.val y = Finsupp.linearCombination A (fun a : G × ι => y a.1 a.2) c := by
  simp [Form.val, Finsupp.linearCombination_apply, smul_eq_mul]

theorem form_val_sum_smul {G ι A κ : Type} [CommRing A] [Fintype κ] (a : κ → A) (c : κ → Form G ι A) (y : G → ι → A) :
    (∑ l, a l • c l).val y = ∑ l, a l * (c l).val y := by
  simp only [form_val_eq, map_sum, map_smul, smul_eq_mul]

theorem form_on_sum_smul {G ι Λ A κ : Type} [CommRing Λ] [CommRing A] [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
    [Fintype κ] (f : Λ →+* A) (r : MatRep G ι Λ) (a : κ → A) (c : κ → Form G ι A) (z : contCocycles Λ r.lin ∅) :
    (∑ l, a l • c l).on f r z = ∑ l, a l * (c l).on f r z :=
  form_val_sum_smul a c _

theorem form_val_singles {G A : Type} [CommRing A] (s : Finset G) (a : G → A) (y : G → Unit → A) :
    Form.val (∑ g ∈ s, Finsupp.single (g, ()) (a g)) y = ∑ g ∈ s, a g * y g () := by
  rw [form_val_eq, map_sum]
  simp [Finsupp.linearCombination_single, smul_eq_mul]

theorem tautologicalTwist_at_point {χ : F.G →* Rˣ} {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {ι : 𝕆 R →+* C} (pt : IsPoint ι)
    {χ₀ : Chars 𝒯.G C} (hχ₀ : ∀ g, (χ₀ g : C) = ι (δ g)) (y : Chars 𝒯.G C) (g : u.K.fixingSubgroup) :
    atU (ev pt y) (locTw 𝒯.π (cpt (.ofChar χ) u) g () ()) = ((χ₀ * y) (𝒯.π g) : C) := by
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  simp only [locTw, MatRep.twist_apply, cpt, MatRep.pull, MatRep.ofChar, ev, Iwasawa.mapCoeff_of, Iwasawa.mapCoeff_algebraMap]
  simp
  rw [show ∀ a b : Iwasawa (𝕆 R) 𝒯.G, L.ev ι (a * b) y = pt.evHom y (a * b) from fun _ _ => rfl, map_mul, IsPoint.evHom_apply,
    IsPoint.evHom_apply, ev_of, ev_algebraMap, ← hδ, ← hχ₀]
  simp [mul_comm]

example {ι : 𝕆 R →+* C} (pt : IsPoint ι) (y : Chars 𝒯.G C) : IsPoint (atU (𝒯 := 𝒯) (ev pt y)) := by
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  exact (pt.isPoint_evHom y).comp _
example : IsNoetherianRing (Iwasawa R 𝒯.G) := inferInstance
example : IsNoetherianRing (Iwasawa (CompletedUnramifiedIntegers p u.K) 𝒯.G) := inferInstance

theorem val_sum_def {G ι A : Type} [CommRing A] (c : Form G ι A) (y : G → ι → A) : c.val y = ∑ a ∈ c.support, c a * y a.1 a.2 := rfl

theorem lin_coord {G A : Type} [CommRing A] {n : ℕ} (cob : G → A) (zh : Fin n → G → A) (hs : Fin n → Form G Unit A)
    (kill : ∀ l, (hs l).val (fun g _ => cob g) = 0) (dual : ∀ l l', (hs l).val (fun g _ => zh l' g) = if l = l' then 1 else 0)
    (f : Form G Unit A) (fk : f.val (fun g _ => cob g) = 0) (v : G → A) (s : A) (x : Fin n → A)
    (hv : v = s • cob + ∑ l, x l • zh l) :
    f.val (fun g _ => v g) = ∑ l, f.val (fun g _ => zh l g) * (hs l).val (fun g _ => v g) := by
  have lin (c : Form G Unit A) : c.val (fun g _ => v g) = s * c.val (fun g _ => cob g) + ∑ l, x l * c.val (fun g _ => zh l g) := by
    subst hv
    simp only [val_sum_def]
    rw [Finset.mul_sum]
    have e : ∀ a ∈ c.support, c a * (s • cob + ∑ l, x l • zh l) a.1 = s * (c a * cob a.1) + ∑ l, x l * (c a * zh l a.1) := by
      intro a _
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hx (l) : (hs l).val (fun g _ => v g) = x l := by
    rw [lin, kill, mul_zero, zero_add]
    simp only [dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [lin, fk, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun l _ => by rw [hx, mul_comm]

omit [Fact (7 ≤ p)] [B.Over F.G] [Algebra (Z2 p) R] in
theorem exists_continuous_character_eq_comp {ι : 𝕆 R →+* C} (pt : IsPoint ι) {δ : 𝒯.G →* (𝕆 R)ˣ} (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) :
    ∃ χ₀ : Chars 𝒯.G C, ∀ g, (χ₀ g : C) = ι (δ g) := by
  have hc : IsCont (𝕆 R) fun g => ((δ g : (𝕆 R)ˣ) : 𝕆 R) := isCont_self_iff.2 fun n t => by
    obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (J := maximalIdeal (𝕆 R)) (χ := δ) (PComplete.mem_maximalIdeal p (𝕆 R)) hh n
    filter_upwards [((continuous_const_mul t⁻¹).tendsto' t 1 (by simp)).eventually U.mem_nhds_one] with g m
    have := Ideal.mul_mem_left _ (δ t).1 (hU _ m)
    rwa [mul_sub, mul_one, ← Units.val_mul, ← map_mul, mul_inv_cancel_left] at this
  have c1 : Continuous fun g => ι (δ g) := CharacterCase.continuous_of_isCont pt hc
  let f : 𝒯.G →* Cˣ := (Units.map ι.toMonoidHom).comp δ
  have : (fun g => ((f g)⁻¹ : Cˣ).1) = fun g => ι (δ g⁻¹) := funext fun g => by
    simp only [f, ← map_inv]; rfl
  have c2 : Continuous fun g => ((f g)⁻¹ : Cˣ).1 := by rw [this]; exact c1.comp continuous_inv
  exact ⟨⟨f, Units.continuous_iff.2 ⟨c1, c2⟩⟩, fun g => rfl⟩

omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem mem_cmType_iff {σ : Emb p u.K} {b : Bool} : σ ∈ cmType u.K b ↔ side σ = b := by simp [cmType]

omit [Fact (7 ≤ p)] in
theorem hsIdx_bijective (es : Half u × Unit ≃ cmType u.K !t) : Function.Bijective (hsIdx (u := u) t es) := by
  constructor
  · intro a b hab
    unfold hsIdx at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by simpa using congrArg Fin.val ((rig u t).injective (Subtype.ext hab)))
    · exfalso
      have h1 := mem_cmType_iff.1 (rig u t ⟨a, ha⟩).2
      have h2 := mem_cmType_iff.1 (es (⟨b - hu u, by have h := b.2; simp only [hu] at h hb ⊢; omega⟩, ())).2
      rw [hab] at h1; rw [h1] at h2; cases t <;> simp at h2
    · exfalso
      have h1 := mem_cmType_iff.1 (rig u t ⟨b, hb⟩).2
      have h2 := mem_cmType_iff.1 (es (⟨a - hu u, by have h := a.2; simp only [hu] at h ha ⊢; omega⟩, ())).2
      rw [hab] at h2; rw [h1] at h2; cases t <;> simp at h2
    · have := congrArg (fun q => (q.1 : ℕ)) (es.injective (Subtype.ext hab))
      simp only at this
      exact Fin.ext (by omega)
  · intro σ
    by_cases hs : side σ = t
    · refine ⟨⟨(rig u t).symm ⟨σ, mem_cmType_iff.2 hs⟩, by have h := ((rig u t).symm ⟨σ, mem_cmType_iff.2 hs⟩).2; simp only [hu] at h ⊢; omega⟩, ?_⟩
      unfold hsIdx
      rw [dif_pos (by exact ((rig u t).symm ⟨σ, mem_cmType_iff.2 hs⟩).2)]
      simp
    · have hs' : side σ = !t := by cases h : side σ <;> cases t <;> simp_all
      obtain ⟨q, hq⟩ := es.surjective ⟨σ, mem_cmType_iff.2 hs'⟩
      refine ⟨⟨hu u + q.1, by have h := q.1.2; simp only [hu] at h ⊢; omega⟩, ?_⟩
      unfold hsIdx
      rw [dif_neg (by simp)]
      rw [show σ = (es q : Emb p u.K) from by rw [hq]]
      congr 2
      ext
      simp

set_option maxHeartbeats 1000000 in
theorem far_point {χ : F.G →* Rˣ} {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} {V : MatRep u.K.fixingSubgroup Unit C}
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g)))
    (lh : IsLocalHom (baseCoefficientHom j)) (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (es : Half u × Unit ≃ cmType u.K !t)
    {e : Chars 𝒯.G C → cmType u.K t × Unit → u.K.fixingSubgroup → Unit → C} (ee : IsExps (𝒯 := 𝒯) t m V Fr (fun _ => k) e)
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G)) {φ₀ : Iwasawa (𝕆 R) 𝒯.G →+* C}
    (cf : IsCoord u (.ofChar χ) φ₀ fs) :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, ∃ P : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) C,
      (∀ i, ((fs i).map (ev pt.point y.2)).on (atU (ev pt.point y.2)) (locTw 𝒯.π (cpt (.ofChar χ) u)) =
        (∑ l, P i l • hsAt t (j := j) hh H es ι y.2 l).on (atU (ev pt.point y.2)) (locTw 𝒯.π (cpt (.ofChar χ) u))) ∧
      ∀ i a, ((fs i).map (ev pt.point y.2)).val (e y.2 (rig u t a, ())) =
        ∑ l, P i l * (hsAt t (j := j) hh H es ι y.2 l).val (e y.2 (rig u t a, ())) := by
  classical
  haveI := lh
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨χ₀, hχ₀⟩ := exists_continuous_character_eq_comp pt.point hh
  set ι' : CompletedUnramifiedIntegers p u.K →+* C := ι.comp (baseCoefficientHom j) with hι'
  have pt' : IsPoint ι' := pt.point.comp (baseCoefficientHom j)
  have hj : ∀ a : Blk.Unr p, ι' (CharacterCase.CharacterBoundary.unr u.K a) = algebraMap (PadicAlgCl p) C a := fun a => by
    rw [hι', RingHom.comp_apply, pt.wi, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C]; rfl
  obtain ⟨σl, hσl⟩ : ∃ σl : Fin (2 * hu u) ≃ Emb p u.K, ∀ l, σl l = hsIdx t es l :=
    ⟨Equiv.ofBijective _ (hsIdx_bijective (u := u) (t := t) es), fun _ => rfl⟩
  set zh : Chars 𝒯.G C → Emb p u.K → u.K.fixingSubgroup → C :=
    fun x σ g => ∑ l, 𝒯.E.val ι' (H.m σ l) x * L.ev ι' (H.z l g) x with hzh
  have e1 := H.val C ι' pt' hj
  have e2 := (Torus.isLocal 𝒯).strict C D.c
  have e3 : ∀ᶠ x in 𝒯.E.near C, ∀ σ τ, ∑ g ∈ (H.c σ).support, 𝒯.E.val ι' (H.c σ g) x * zh x τ g = if σ = τ then 1 else 0 := by
    have inner : ∀ σ l, ∀ᶠ x in 𝒯.E.near C, 𝒯.E.val ι' (ArtinSoluble.C.Gal.val (H.c σ) (⇑(algebraMap _ (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E)) ∘ H.z l)) x =
        ∑ g ∈ (H.c σ).support, 𝒯.E.val ι' (H.c σ g) x * L.ev ι' (H.z l g) x := fun σ l => by
      filter_upwards [Edge.val_sum 𝒯.E pt' (H.c σ).support (x := fun g => H.c σ g * algebraMap _ (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E) (H.z l g))
          fun g _ => (H.over_c σ g).mul (Bdry.isOver_algebraMap _),
        (Filter.eventually_all_finset (H.c σ).support).2 fun g _ =>
          Edge.val_mul 𝒯.E pt' (H.over_c σ g) (Bdry.isOver_algebraMap (H.z l g)),
        Edge.val_algebraMap 𝒯.E pt'] with x h1 h2 h3
      rw [show ArtinSoluble.C.Gal.val (H.c σ) (⇑(algebraMap _ (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E)) ∘ H.z l) =
        ∑ g ∈ (H.c σ).support, H.c σ g * algebraMap _ (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E) (H.z l g) from ArtinSoluble.C.Gal.val_eq _ _, h1]
      exact Finset.sum_congr rfl fun g hg => by rw [h2 g hg, h3]
    have ovV : ∀ σ l, Bdry.IsOver (ArtinSoluble.C.Gal.val (H.c σ) (⇑(algebraMap _ (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E)) ∘ H.z l)) := fun σ l =>
      (Bdry.dagger _ _).sum_mem fun g _ => (H.over_c σ g).mul (Bdry.isOver_algebraMap _)
    have outer : ∀ σ τ, ∀ᶠ x in 𝒯.E.near C,
        𝒯.E.val ι' (∑ l, H.m τ l * ArtinSoluble.C.Gal.val (H.c σ) (⇑(algebraMap _ (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E)) ∘ H.z l)) x =
        ∑ l, 𝒯.E.val ι' (H.m τ l) x * 𝒯.E.val ι' (ArtinSoluble.C.Gal.val (H.c σ) (⇑(algebraMap _ (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E)) ∘ H.z l)) x := fun σ τ => by
      filter_upwards [Edge.val_sum 𝒯.E pt' Finset.univ (x := fun l => H.m τ l * ArtinSoluble.C.Gal.val (H.c σ) (⇑(algebraMap _ (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E)) ∘ H.z l))
          fun l _ => (H.over_m τ l).mul (ovV σ l),
        Filter.eventually_all.2 fun l => Edge.val_mul 𝒯.E pt' (H.over_m τ l) (ovV σ l)] with x h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun l _ => h2 l
    have one : ∀ᶠ x in 𝒯.E.near C, 𝒯.E.val ι' (1 : Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E) x = 1 ∧ 𝒯.E.val ι' (0 : Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E) x = 0 := by
      filter_upwards [Edge.val_algebraMap 𝒯.E pt'] with x h
      constructor
      · rw [← map_one (algebraMap (Iwasawa (CompletedUnramifiedIntegers p u.K) 𝒯.G) (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E)), h]; exact (pt'.evHom x).map_one
      · rw [← map_zero (algebraMap (Iwasawa (CompletedUnramifiedIntegers p u.K) 𝒯.G) (Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E)), h]; exact (pt'.evHom x).map_zero
    filter_upwards [Filter.eventually_all.2 fun σ => Filter.eventually_all.2 fun l => inner σ l,
      Filter.eventually_all.2 fun σ => Filter.eventually_all.2 fun τ => outer σ τ, one] with x hi ho h1 σ τ
    have d := congrArg (fun a => 𝒯.E.val ι' a x) (H.dual σ τ)
    simp only [ho σ τ, hi] at d
    calc ∑ g ∈ (H.c σ).support, 𝒯.E.val ι' (H.c σ g) x * zh x τ g
        = ∑ l, 𝒯.E.val ι' (H.m τ l) x * ∑ g ∈ (H.c σ).support, 𝒯.E.val ι' (H.c σ g) x * L.ev ι' (H.z l g) x := by
          simp only [hzh, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 𝒯.E.val ι' (if σ = τ then 1 else 0) x := d
      _ = if σ = τ then 1 else 0 := by split_ifs <;> simp [h1.1, h1.2]
  have e4 : ∀ᶠ x in 𝒯.E.near C, ∀ σ, ∀ g ∈ (H.c σ).support,
      𝒯.E.val ι (𝒯.E.spec (baseCoefficientHom j) (H.c σ g)) x = 𝒯.E.val ι' (H.c σ g) x := by
    filter_upwards [Filter.eventually_all.2 fun σ => (Filter.eventually_all_finset (H.c σ).support).2 fun g _ =>
      Edge.val_map (C := C) 𝒯.E pt.point 𝒯.E.isHom_id (baseCoefficientHom j) (H.over_c σ g)] with x hx σ g hg
    exact hx σ g hg
  have e5 : ∀ᶠ y in 𝒯.E.near C, ∀ σ, ∀ g ∈ (H.c σ).support,
      𝒯.E.val ι (𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c σ g))) y = 𝒯.E.val ι (𝒯.E.spec (baseCoefficientHom j) (H.c σ g)) (χ₀ * y) := by
    filter_upwards [Filter.eventually_all.2 fun σ => (Filter.eventually_all_finset (H.c σ).support).2 fun g _ =>
      Edge.val_twist 𝒯.E pt.point δ hh χ₀ (fun q => by simp [hχ₀]) (Edge.isOver_map (baseCoefficientHom j) 𝒯.E.isHom_id (H.over_c σ g))] with x hx σ g hg
    exact hx σ g hg
  have hyp_ev : ∀ᶠ y in 𝒯.far 𝔈 t C m, y.2 ∈ 𝒯.hyp t C m := by
    unfold Torus.far
    exact Filter.Eventually.mono (Filter.mem_inf_of_right (Filter.mem_principal_self _)) fun y h => h.2.1
  have tx : Tendsto (fun y : Vec.Pt u.K × Chars 𝒯.G C => χ₀ * y.2) (𝒯.far 𝔈 t C m) (𝒯.E.near C) :=
    (𝒯.E.tendsto_mul χ₀).comp Torus.far_near
  filter_upwards [tx.eventually (e1.and (e2.and (e3.and e4))), Torus.far_near.eventually e5, hyp_ev] with y hv hv5 hm
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
  set x := χ₀ * y.2 with hx
  set ψ : u.K.fixingSubgroup →ₜ* Cˣ := x.comp 𝒯.π with hψ
  have nr : Blk.Near D.c (onUnits ψ) := hv2.near
  obtain ⟨b, hb⟩ := D.basis nr
  have hcl (σ) : CharacterCase.cl (onUnits ψ) (zh x σ) = D.h (onUnits ψ) σ := hv1 (onUnits ψ) (fun _ => rfl) σ
  have hz1 (l) : (fun g => L.ev ι' (H.z l g) x) ∈ CharacterCase.characterCocycles₃ ψ := by
    obtain ⟨c1, c2⟩ := Rep.Ind.mem_cocycleFam_empty_iff.1 (H.memCocycleFam l)
    refine CharacterCase.mem_characterCocycles_iff.2 ⟨CharacterCase.continuous_of_isCont (pt'.isPoint_evHom x) c2, fun g h => ?_⟩
    have := congrArg (pt'.evHom x) (c1 g h)
    simp only [map_add, map_mul, IsPoint.evHom_apply] at this
    have hl : L.ev ι' ((CharacterCase.locUniv (CompletedUnramifiedIntegers p u.K) 𝒯.π) g () ()) x = (ψ g : C) := by
      simp only [CharacterCase.locUniv, MatRep.ofChar, MatRep.twist_apply, Iwasawa.coe_univChar]
      simp
      rw [ev_of]
      rfl
    rw [this, hl]
  have hzc (σ) : zh x σ ∈ CharacterCase.characterCocycles₃ ψ := by
    have : zh x σ = ∑ l, 𝒯.E.val ι' (H.m σ l) x • fun g => L.ev ι' (H.z l g) x := by
      funext g; simp [hzh, Finset.sum_apply, smul_eq_mul]
    rw [this]; exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hz1 l)
  have hsv (l) (w : u.K.fixingSubgroup → Unit → C) : (hsAt t (j := j) hh H es ι y.2 l).val w =
      ∑ g ∈ (H.c (σl l)).support, 𝒯.E.val ι' (H.c (σl l) g) x * w g () := by
    simp only [hsAt, ← hσl]
    rw [form_val_singles]
    exact Finset.sum_congr rfl fun g hg => by rw [hv5 _ g hg, hv4 _ g hg]
  have hr (g) : ev pt.point y.2 ((atU (RingHom.id _)) (locTw 𝒯.π (cpt (.ofChar χ) u) g () ())) = (ψ g : C) :=
    tautologicalTwist_at_point hδ pt.point hχ₀ y.2 g
  have fk (i) : ((fs i).map (ev pt.point y.2)).val (fun g _ => (ψ g : C) - 1) = 0 := by
    have h1 := congrArg (ev pt.point y.2) (cf.cycle i (fun _ => 1))
    rw [map_zero, ← form_val_map] at h1
    refine Eq.trans ?_ h1
    congr 1; funext g q
    simp [Matrix.mulVec, dotProduct]
    cases q; exact (hr g).symm
  have kill (l) : (hsAt t (j := j) hh H es ι y.2 l).val (fun g _ => (ψ g : C) - 1) = 0 := by
    rw [hsv]
    refine Finset.sum_eq_zero fun g hg => ?_
    have k1 := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker ψ.toMonoidHom (H.comm _ g hg))
    have k2 : (ψ g : C) = 1 := congrArg Units.val k1
    simp [k2]
  have dual (l l') : (hsAt t (j := j) hh H es ι y.2 l).val (fun g _ => zh x (σl l') g) = if l = l' then 1 else 0 := by
    rw [hsv, hv3 (σl l) (σl l')]; simp [σl.injective.eq_iff]
  have span (v) (hv : v ∈ CharacterCase.characterCocycles₃ ψ) : ∃ (s : C) (c : Fin (2 * hu u) → C),
      v = s • (fun g => (ψ g : C) - 1) + ∑ l, c l • zh x (σl l) := by
    obtain ⟨s, hs⟩ := CharacterCase.eq_sum_of_cl D (R := C) (S := C) (f := RingHom.id C) (Blk.IsHom.id (p := p)) (fun g => rfl) nr
      (h := zh x) hzc hcl hv (σ := σl) (x := fun l => b.repr (CharacterCase.cl (onUnits ψ) v) (σl l)) (by
        conv_lhs => rw [← b.sum_repr (CharacterCase.cl (onUnits ψ) v)]
        rw [hb, ← σl.sum_comp])
    exact ⟨s, _, by simpa using hs⟩
  have main (i) (v) (hv : v ∈ CharacterCase.characterCocycles₃ ψ) : ((fs i).map (ev pt.point y.2)).val (fun g _ => v g) =
      ∑ l, ((fs i).map (ev pt.point y.2)).val (fun g _ => zh x (σl l) g) * (hsAt t (j := j) hh H es ι y.2 l).val (fun g _ => v g) := by
    obtain ⟨s, c, hsc⟩ := span v hv
    exact lin_coord _ _ _ kill dual _ (fk i) v s c hsc
  refine ⟨Matrix.of fun i l => ((fs i).map (ev pt.point y.2)).val (fun g _ => zh x (σl l) g), fun i => funext fun Z => ?_, fun i a => ?_⟩
  · have hZ : (fun g => atU (ev pt.point y.2) (Z.1 g ())) ∈ CharacterCase.characterCocycles₃ ψ := by
      have Z2 := Z.2
      refine CharacterCase.mem_characterCocycles_iff.2 ⟨CharacterCase.continuous_of_isCont ((pt.point.isPoint_evHom y.2).comp _) (Z2.cont.map (LinearMap.proj ())), fun g h => ?_⟩
      have := congrFun (Z2.mul g h) ()
      simp only [MatRep.tensor_apply] at this
      rw [this]
      simp [mvec, map_add, map_mul]
      have e1 : (((locTw 𝒯.π (cpt (.ofChar χ) u)) g *ᵥ Z.1 h) ()) = (locTw 𝒯.π (cpt (.ofChar χ) u)) g () () * Z.1 h () := by
        simp [Matrix.mulVec, dotProduct]
      rw [e1, map_mul, map_mul]
      congr 1
      exact hr g
    have hfun : (fun g => ⇑(atU (ev pt.point y.2)) ∘ Z.1 g) = fun g (_ : Unit) => atU (ev pt.point y.2) (Z.1 g ()) := rfl
    simp only [Form.on, hfun, form_val_sum_smul, Matrix.of_apply]
    exact main i _ hZ
  · have he : (fun g => e y.2 (rig u t a, ()) g ()) ∈ CharacterCase.characterCocycles₃ ψ := by
      have hpos := (ee.pos y.2 hm (rig u t a, ())).1
      refine CharacterCase.mem_characterCocycles_iff.2 ⟨(continuous_apply ()).comp hpos.1, fun g h => ?_⟩
      have := congrFun (hpos.2 g h) ()
      rw [this]
      have hVg : (V g () () : C) = (χ₀ (𝒯.π g) : C) := by rw [hV, hχ₀, hδ]; rfl
      have hψg : (ψ g : C) = (χ₀ (𝒯.π g) : C) * (y.2 (𝒯.π g) : C) := by simp [ψ, x]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul, hVg, hψg]
      ring
    have hfun : e y.2 (rig u t a, ()) = fun g (_ : Unit) => e y.2 (rig u t a, ()) g () := rfl
    rw [hfun, main i _ he]
    simp only [Matrix.of_apply]

end ArtinAllFieldsProofs.RankOneLaplace
