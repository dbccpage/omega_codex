import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOfDouble.RationalCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MeasureValuedCocycles Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
theorem bilinear_eq_zero_of_mem_span {K V : Type} [Field K] [AddCommGroup V] [Module K V] (D : V →ₗ[K] V →ₗ[K] K) {s : Set V} (h : ∀ x ∈ s, ∀ y ∈ s, D x y = 0) {x y : V}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s) : D x y = 0 :=
  (Submodule.span_le (p := LinearMap.ker (D x))).2 (fun y m => (Submodule.span_le (p := LinearMap.ker (D.flip y))).2 (fun x o => h x o y m) hx) hy
def rvB {K Q : Type} [Field K] {g : ℕ} (a b : Fin g → Q) : (Q → K) →ₗ[K] (Q → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun f f' => ∑ i, (f (a i) * f' (b i) - f (b i) * f' (a i)))
    (fun _ _ _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
theorem handle_bilinForm_eq_sum {K Q : Type} [Field K] {g : ℕ} (a b : Fin g → Q) (f f' : Q → K) : rvB a b f f' = ∑ i, (f (a i) * f' (b i) - f (b i) * f' (a i)) := rfl
variable {p : ℕ} [Fact p.Prime]
theorem tate_eq_zero_of_smul_eq_cyclotomic_mul₂ (hp : p ≠ 2) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (r : E →* padicAbsGaloisGroup p) (rc : Continuous r)
    (ro : IsOpen (r.range : Set (padicAbsGaloisGroup p))) (c : ℂ_[p]) (h : ∀ᶠ e in 𝓝 (1 : E), r e • c = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * c) : c = 0 := by
  obtain ⟨T, sT, oT, uT⟩ := mem_nhds_iff.1 (map_one r ▸ (wd_open r rc ro).image_mem_nhds h)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oT uT
  refine (HyperbolicCurves.tt_holds p N.toOpenSubgroup c hp).1 1 (fun σ m => ?_) one_ne_zero
  obtain ⟨e, he, rfl⟩ := sT (hN m)
  rw [zpow_one]
  exact he
variable {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q)
theorem mem_span_padic_characters_killing_cusps (f : Q →* Multiplicative ℂ_[p]) (c : Continuous f) (k : ∀ i, f (S.c i (ofAdd 1)) = 1) : (fun u => toAdd (f u)) ∈ Submodule.span ℂ_[p]
    {ψ : Q → ℂ_[p] | ∃ l : Q →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) ∧ ψ = fun u => zC p (toAdd (l u))} := by
  classical
  choose l l1 l2 l3 using fun i => CuspidalExtension.exists_padic_character_trivial_on_cusps S (Pi.single i 1) 0
  choose m m1 m2 m3 using fun i => CuspidalExtension.exists_padic_character_trivial_on_cusps S 0 (Pi.single i 1)
  have z := (isometry_zC (p := p)).continuous
  let f' : Q →* Multiplicative ℂ_[p] := .mk' (fun u => ofAdd (∑ i, (toAdd (f (S.a i)) * zC p (toAdd (l i u)) + toAdd (f (S.b i)) * zC p (toAdd (m i u))))) fun u v => by
    rw [← ofAdd_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by simp only [map_mul, toAdd_mul, map_add]; ring)
  have e : f = f' := continuous_hom_ext_of_topological_generators S.dense f f' c (continuous_ofAdd.comp (by fun_prop)) (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;> simp [f', l1, l2, l3, m1, m2, m3, k, Pi.single_apply, apply_ite])
  have e' : (fun u => toAdd (f u)) = ∑ i, (toAdd (f (S.a i)) • (fun u => zC p (toAdd (l i u))) + toAdd (f (S.b i)) • fun u => zC p (toAdd (m i u))) := by
    funext u
    rw [Finset.sum_apply]
    exact congrArg toAdd (DFunLike.congr_fun e u)
  rw [e']
  exact Submodule.sum_mem _ fun i _ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, l3 i, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, m3 i, rfl⟩))
theorem weightOne_of_weights_of_cyclotomic_form (hp : p ≠ 2) (h3 : 3 ≤ 2 * g + n) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Q) (r : E →* padicAbsGaloisGroup p)
    (rc : Continuous r) (ro : IsOpen (r.range : Set (padicAbsGaloisGroup p)))
    (hx : ∀ᶠ e in 𝓝 (1 : E), (∀ i, IsConj (S.c i (ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ))) (κ e (S.c i (ofAdd 1)))) ∧ ∀ l m : Q →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) →
      (∀ i t, m (S.c i t) = 1) → S.om (l ∘ κ e) (m ∘ κ e) = (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * S.om l m) (w : HasWeightsZeroOneAlong p (κ ·) r Set.univ) : W1 p κ r Set.univ := by
  classical
  by_contra n1
  have z := (isometry_zC (p := p)).continuous
  let A : Set (Q → ℂ_[p]) := {ψ | ∃ f : Q →* Multiplicative ℂ_[p], Continuous f ∧ (ψ = fun u => toAdd (f u)) ∧ ∀ᶠ e in 𝓝 (1 : E), ∀ u, ψ (κ e u) = r e • ψ u}
  have a1 : ∀ l : Q →ₜ* Multiplicative ℤ_[p], (fun u => zC p (toAdd (l u))) ∈ Submodule.span ℂ_[p] A := fun l => by
    let t : Q → (⊤ : OpenSubgroup Q) := fun u => ⟨u, trivial⟩
    have ct : Continuous t := continuous_id.subtype_mk _
    refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤ Submodule.comap (LinearMap.funLeft ℂ_[p] ℂ_[p] t) _)
      (w ⊤ (.mk' (fun u => ofAdd (zC p (toAdd (l u)))) fun u v => by simp [ofAdd_add]) (continuous_ofAdd.comp (by fun_prop))))
    rintro ψ ⟨c, a, k, hk, ev⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact Submodule.subset_span ⟨.mk' (fun u => ofAdd (ψ (t u))) fun u v => congrArg ofAdd (a (t u) (t v)), continuous_ofAdd.comp (c.comp ct), rfl,
        ev.mono fun e o u => by simpa using o trivial (t u) (t _) rfl⟩
    · have : ψ ∘ t = 0 := by_contra fun o => n1 ⟨ψ ∘ t, ⟨c.comp ct, fun _ m => absurd trivial m, fun u _ v _ => a (t u) (t v)⟩, o,
        ev.mono fun e o _ u => by simpa using o trivial (t u) (t _) rfl⟩
      show ψ ∘ t ∈ Submodule.span ℂ_[p] A
      rw [this]
      exact zero_mem _
  have a2 : ∀ ψ ∈ A, ∀ i, ψ (S.c i (ofAdd 1)) = 0 := by
    rintro _ ⟨f, c, rfl, ev⟩ i
    refine tate_eq_zero_of_smul_eq_cyclotomic_mul₂ hp r rc ro _ ((ev.and hx).mono fun e o => ?_)
    rw [← o.1]
    beta_reduce
    rw [← isConj_iff_eq.1 (f.map_isConj (o.2.1 i))]
    exact congrArg toAdd (DFunLike.congr_fun (continuous_hom_padicInt_ext_one (f.comp (S.c i).toMonoidHom) (.mk' (fun t => ofAdd (zC p (toAdd t) * toAdd (f (S.c i (ofAdd 1))))) fun u v => by
      simp [ofAdd_add, add_mul]) (c.comp (S.c i).continuous) (continuous_ofAdd.comp (by fun_prop)) (by simp)) _)
  rcases g with _ | g
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have := (CuspidalExtension.padicPowersInProPGroups_holds p).1
    obtain ⟨l, ⟨-, -, a3⟩, -⟩ := CuspidalExtension.surfaceUniversalProperty_holds p _ _ Q S (Multiplicative ℤ_[p]) (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 1 1 (Fin.cons (ofAdd 1) (Fin.cons (ofAdd 1)⁻¹ 1)) (by simp [CuspidalExtension.rel, List.ofFn_succ])
    have := (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ_[p]) (φ := fun _ => ℂ_[p]) (S.c 0 (ofAdd 1))))).2 (fun ψ o => a2 ψ o 0) (a1 l)
    simp [a3] at this
  · obtain ⟨l, l1, l2, -⟩ := CuspidalExtension.exists_padic_character_trivial_on_cusps S (Pi.single 0 1) 0
    obtain ⟨m, m1, m2, -⟩ := CuspidalExtension.exists_padic_character_trivial_on_cusps S 0 1
    have := bilinear_eq_zero_of_mem_span (rvB S.a S.b) (s := A) ?_ (a1 l) (a1 m)
    · simp [handle_bilinForm_eq_sum, l1, l2, m1, m2, Fin.sum_univ_succ] at this
    intro ψ o ψ' o'
    have b := a2 ψ o
    have b' := a2 ψ' o'
    obtain ⟨f, c, rfl, ev⟩ := o
    obtain ⟨f', c', rfl, ev'⟩ := o'
    refine tate_eq_zero_of_smul_eq_cyclotomic_mul₂ hp r rc ro _ (((ev.and ev').and hx).mono fun e o => ?_)
    have := bilinear_eq_zero_of_mem_span (rvB (κ e ∘ S.a) (κ e ∘ S.b) - zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) • rvB S.a S.b) (by
      rintro _ ⟨l, hl, rfl⟩ _ ⟨m, hm, rfl⟩
      simpa [handle_bilinForm_eq_sum, CuspidalExtension.ProPSurfaceGroup.om, sub_eq_zero] using congrArg (zC p) (o.2.2 l m hl hm)) (mem_span_padic_characters_killing_cusps S f c b) (mem_span_padic_characters_killing_cusps S f' c' b')
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at this
    rw [← this, handle_bilinForm_eq_sum, handle_bilinForm_eq_sum]
    refine (map_sum (galoisExtendCompletion (r e)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    have u := o.1.1
    have v := o.1.2
    simp only [Function.comp, u, v, map_sub, map_mul] at u v ⊢
    rfl
end ProPGrothendieck.MarkedSurfaceGroups
