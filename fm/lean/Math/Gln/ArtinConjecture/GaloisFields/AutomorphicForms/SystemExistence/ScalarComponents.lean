import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.HeckeAction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.MonomialAtPlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k]

theorem norm_finprod_le {ι : Type} (f : ι → ℂ) (hfin : (Function.mulSupport f).Finite) (F : Finset ι) (b : ι → ℝ)
    (hb : ∀ v ∈ F, 1 ≤ b v) (hf : ∀ v, ‖f v‖ ≤ if v ∈ F then b v else 1) : ‖∏ᶠ v, f v‖ ≤ ∏ v ∈ F, b v := by
  set U : Finset ι := F ∪ hfin.toFinset
  rw [finprod_eq_prod_of_mulSupport_subset f (s := U) (fun v hv => Finset.mem_union_right _ (hfin.mem_toFinset.mpr hv))]
  rw [norm_prod]
  calc ∏ v ∈ U, ‖f v‖ ≤ ∏ v ∈ U, (if v ∈ F then b v else 1) :=
        Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) (fun v _ => hf v)
    _ = ∏ v ∈ F, b v := by
        rw [← Finset.prod_filter_mul_prod_filter_not U (fun v => v ∈ F)]
        have e1 : U.filter (fun v => v ∈ F) = F := by
          ext v; simp only [Finset.mem_filter, U, Finset.mem_union]; tauto
        rw [e1, Finset.prod_congr rfl (fun v hv => if_pos hv)]
        rw [Finset.prod_congr rfl (fun v hv => if_neg (Finset.mem_filter.mp hv).2), Finset.prod_const_one, mul_one]

theorem finprod_ne_zero_factor {ι : Type} (f : ι → ℂ) (hfin : (Function.mulSupport f).Finite) (h : ∏ᶠ v, f v ≠ 0)
    (v : ι) : f v ≠ 0 := by
  intro hv
  apply h
  rw [finprod_eq_prod_of_mulSupport_subset f (s := hfin.toFinset ∪ {v})
    (fun u hu => Finset.mem_union_left _ (hfin.mem_toFinset.mpr hu))]
  exact Finset.prod_eq_zero (Finset.mem_union_right _ (Finset.mem_singleton_self v)) hv

theorem act_act (g : GlobalChoices k) {N : ℕ} (s x u : RamanujanSelberg.G k N) : g.act s (x * u) = g.act (g.act s x) u := by
  unfold GlobalChoices.act
  rw [bar_mul, _root_.mul_inv_rev]
  group

theorem q_mem (v : (places k).V) : ((places k).q v : 𝓞 k) ∈ v.1.asIdeal := by
  show ((Ideal.absNorm v.1.asIdeal : ℕ) : 𝓞 k) ∈ v.1.asIdeal
  exact Ideal.absNorm_mem _

theorem q_mem_conj (v : (places k).V) : ((places k).q v : 𝓞 k) ∈ (conjOf v.1).asIdeal := by
  show ((Ideal.absNorm v.1.asIdeal : ℕ) : 𝓞 k) ∈ (conjOf v.1).asIdeal
  rw [← ArtinGaloisProofs.g1true.absNorm_conjOf]
  exact Ideal.absNorm_mem _

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem conjOf_ne_of_split {v : (places k).V} (h : (places k).split v) : conjOf v.1 ≠ v.1 := h

theorem above_card_split {v : (places k).V} (h : (places k).split v) (f : RamanujanSelberg.Pl k → ℝ) :
    ∏ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, f w = f v.1 * f (conjOf v.1) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.above
  rw [Finset.prod_insert (by rw [Finset.mem_singleton]; exact fun e => h e.symm), Finset.prod_singleton]

theorem T_le_deep (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (e : ℕ) :
    Tw.T e ≤ ∏ v ∈ ((W0 T Tw n gc).S : Finset (places k).V).filter (fun v => v.1 ∈ Tw.Sd),
      ((((places k).q v : ℕ) : ℝ) ^ e) ^ 2 := by
  set Fd : Finset (places k).V := ((W0 T Tw n gc).S : Finset (places k).V).filter (fun v => v.1 ∈ Tw.Sd)
  have hsub : Tw.Sd ⊆ Fd.biUnion ArtinGalois.AutomorphicHeckeAnalysis.Sx.above := by
    intro w hw
    obtain ⟨v, hv⟩ := exists_above w
    have hv1 : v.1 ∈ Tw.Sd := by
      rcases mem_above.mp hv with h | h
      · rw [← h]; exact hw
      · have : conjOf w ∈ Tw.Sd := by
          rw [ArtinGaloisProofs.g1true.conjOf_eq]; exact (Tw.splitD w hw).2 _ (ArtinGaloisProofs.g1true.isConjugatePlace_cv w)
        rw [h, ArtinGaloisProofs.g1true.conjOf_conjOf] at this; exact this
    have hvS : v ∈ (W0 T Tw n gc).S := (Finset.mem_subtype (p := Chosen)).mpr (Finset.mem_union_left _ hv1)
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hv1⟩, hv⟩
  unfold Tower.T
  calc ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ e ≤ ∏ w ∈ Fd.biUnion ArtinGalois.AutomorphicHeckeAnalysis.Sx.above, RamanujanSelberg.q w ^ e :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun w _ => by unfold RamanujanSelberg.q; positivity)
          (fun w _ _ => one_le_pow₀ (one_le_residueCard₂ w))
    _ = ∏ v ∈ Fd, ∏ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, RamanujanSelberg.q w ^ e := by
        rw [Finset.prod_biUnion]
        intro v _ v' _ hne
        rw [Function.onFun, Finset.disjoint_left]
        exact fun w hw hw' => hne (above_unique hw hw')
    _ = _ := by
        refine Finset.prod_congr rfl (fun v hv => ?_)
        have hvS := (Finset.mem_filter.mp hv).1
        rw [above_card_split (S_split T Tw n gc v hvS)]
        have hq : RamanujanSelberg.q (conjOf v.1) = RamanujanSelberg.q v.1 := by
          unfold RamanujanSelberg.q; rw [ArtinGaloisProofs.g1true.absNorm_conjOf]
        rw [hq, sq]
        rfl

theorem q_le_lenAt {μ : (places k).P →₀ ℕ} {v : (places k).V} (hv : v ∈ μ.support.image ArtinGalois.AW.Places.pl) :
    (places k).q v ≤ lenAt μ v := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  unfold lenAt
  have hp' : p ∈ μ.support.filter (fun p' => ArtinGalois.AW.Places.pl p' = ArtinGalois.AW.Places.pl p) :=
    Finset.mem_filter.mpr ⟨hp, rfl⟩
  calc (places k).q (ArtinGalois.AW.Places.pl p) ≤ ArtinGalois.AW.Places.nm p := by
        unfold ArtinGalois.AW.Places.nm
        exact Nat.le_self_pow (Nat.pos_iff_ne_zero.mp p.1.2.2.pos) _
    _ ≤ ArtinGalois.AW.Places.nm p ^ μ p := Nat.le_self_pow (Finsupp.mem_support_iff.mp hp) _
    _ ≤ _ := Finset.single_le_prod' (fun q _ => Nat.one_le_pow _ _ (by
        unfold ArtinGalois.AW.Places.nm; exact Nat.pow_pos (by have := q_ge_two (ArtinGalois.AW.Places.pl q); omega))) hp'

theorem prod_lenAt (μ : (places k).P →₀ ℕ) (F : Finset (places k).V) (hF : μ.support.image ArtinGalois.AW.Places.pl ⊆ F) :
    ∏ v ∈ F, lenAt μ v = ArtinGalois.AW.Places.len μ := by
  rw [← Finset.prod_subset hF (fun v _ hv => lenAt_eq_one hv)]
  unfold ArtinGalois.AW.Places.len Finsupp.prod
  exact (Finset.prod_fiberwise_of_maps_to (g := ArtinGalois.AW.Places.pl) (t := μ.support.image ArtinGalois.AW.Places.pl)
    (fun p hp => Finset.mem_image_of_mem _ hp) (fun p => ArtinGalois.AW.Places.nm p ^ μ p))

def rep (w : RamanujanSelberg.Pl k) : (places k).V := Classical.choose (exists_above w)
theorem mem_above_rep (w : RamanujanSelberg.Pl k) : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above (rep w) := Classical.choose_spec (exists_above w)

theorem prod_group {M : Type} [CommMonoid M] (T' : Finset (RamanujanSelberg.Pl k)) (hT : ∀ w ∈ T', conjOf w ∈ T') (f : RamanujanSelberg.Pl k → M) :
    ∏ w ∈ T', f w = ∏ v ∈ T'.image rep, ∏ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, f w := by
  have hset : T' = (T'.image rep).biUnion ArtinGalois.AutomorphicHeckeAnalysis.Sx.above := by
    ext w
    constructor
    · intro hw
      exact Finset.mem_biUnion.mpr ⟨rep w, Finset.mem_image_of_mem _ hw, mem_above_rep w⟩
    · intro hw
      obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
      have h1 := mem_above_rep w'
      rcases mem_above.mp hwv with e | e <;> rcases mem_above.mp h1 with e' | e'
      · rw [e, ← e']; exact hw'
      · rw [e, ← ArtinGaloisProofs.g1true.conjOf_conjOf (rep w').1, ← e']; exact hT _ hw'
      · rw [e, ← e']; exact hT _ hw'
      · rw [e, ← e']; exact hw'
  conv_lhs => rw [hset]
  rw [Finset.prod_biUnion]
  intro v _ v' _ hne
  rw [Function.onFun, Finset.disjoint_left]
  exact fun w hw hw' => hne (above_unique hw hw')

theorem z_prod (g : GlobalChoices k) (F' : Finset (places k).V) (zs : (places k).V → (RamanujanSelberg.Ad k)ˣ)
    (h1 : ∀ v ∈ F', (zs v).val * g.c (zs v).val = 1)
    (h2 : ∀ v ∈ F', ∀ w, w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v → (zs v).val.2 w = 1) :
    (∏ v ∈ F', zs v).val * g.c (∏ v ∈ F', zs v).val = 1 ∧
    (∀ v ∈ F', ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, (∏ v ∈ F', zs v).val.2 w = (zs v).val.2 w) ∧
    (∀ w, (∀ v ∈ F', w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) → (∏ v ∈ F', zs v).val.2 w = 1) := by
  have hc : ∀ w, (∏ v ∈ F', zs v).val.2 w = ∏ v ∈ F', (zs v).val.2 w := by
    intro w
    rw [Units.coe_prod]
    exact map_prod (ArtinGaloisProofs.GenericLocalComponent.adeleComponentAt w) _ _
  refine ⟨?_, fun v hv w hw => ?_, fun w hw => ?_⟩
  · rw [Units.coe_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one h1
  · rw [hc, Finset.prod_eq_single v (fun v' hv' hne => h2 v' hv' w (fun h' => hne (above_unique h' hw)))
      (fun h' => absurd hv h')]
  · rw [hc]
    exact Finset.prod_eq_one (fun v hv => h2 v hv w (hw v hv))

theorem component_scalarGL_mul_apply {N : ℕ} (w : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) (i j : Fin N) :
    (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val i j = z.val.2 w * (cpt w s).val i j := by
  rw [map_mul, Units.val_mul]
  show ((Matrix.diagonal fun a : Fin N => if (a : ℕ) < N then (z : RamanujanSelberg.Ad k) else 1).map (fun x => x.2 w) *
    (cpt w s).val) i j = _
  rw [Matrix.diagonal_map (by rfl), Matrix.diagonal_mul]
  simp [i.2]

end ArtinGaloisProofs.TestSystemExistence
