import Gln.ArtinConjecture.AllFields.Lifts.PrincipalSeries.KoszulTower
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.WeylAction
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.LocalUnits
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.GaloisLifts.Fn.IwahoriGrading
open Function ArtinAllFields.Loc ArtinAllFields.Top
variable {N : ℕ} {F Λ A B : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] [CommRing Λ] [CommGroup A] [CommRing B] [Algebra Λ B]
  {U : Subgroup Fˣ} {q : (Fin N → Fˣ) →* A} (hU : IsDeep Λ U) (hq : ∀ t, q t = 1 ↔ ∀ i, t i ∈ U)
local notation "𝔾" => GL (Fin N) F
local notation "𝕍" => (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ)
include hU hq

theorem exists_frame : ∃ θ : 𝔾 → A, IsLocallyConstant θ ∧ (∀ g, ∀ n ∈ unip (Fin N) F, θ (g * n) = θ g) ∧ (∀ g t, θ (g * diag t) = θ g * q t) ∧
    ∃ C, IsCompact C ∧ ∀ g, θ g = 1 → g ∈ C * unip (Fin N) F := by
  have dec (g : 𝔾) : ∃ t w, ∃ a ∈ iwahoriSubgroupWithDiagonal (Fin N) U, ∃ n ∈ unip (Fin N) F, g = a * (perm w * diag t) * n := by
    obtain ⟨a, ha, _, ⟨t, w, rfl⟩, n, hn, e⟩ := iwasawa hU.1 g
    exact ⟨t ∘ w, w, a, ha, n, hn, by rwa [← IwahoriSchwartzHecke.diag_mul_perm]⟩
  obtain ⟨θ, key⟩ : ∃ θ : 𝔾 → A, ∀ t w, ∀ a ∈ iwahoriSubgroupWithDiagonal (Fin N) U, ∀ n ∈ unip (Fin N) F, θ (a * (perm w * diag t) * n) = q t := by
    choose T h using dec
    refine ⟨fun g => q (T g), fun t w a ha n hn => ?_⟩
    obtain ⟨w', a', ha', n', hn', e⟩ := h (a * (perm w * diag t) * n)
    dsimp only
    generalize T _ = t' at e ⊢
    obtain ⟨s, hs, k⟩ := monomial_unique hU.1 (mul_mem (inv_mem ha') ha) (.inr (IwahoriSchwartzHecke.unip_mul hn' (IwahoriSchwartzHecke.unip_inv hn))) ⟨_, _, IwahoriSchwartzHecke.perm_mul_diag t w⟩
      ⟨_, _, IwahoriSchwartzHecke.perm_mul_diag t' w'⟩ (by rw [mul_assoc a'⁻¹, eq_mul_inv_of_mul_eq e]; group)
    have col (w t j) : ∑ i, (perm w * diag t : 𝔾).val i j = t j := by simp only [IwahoriSchwartzHecke.mul_diag_apply]; simp [perm]
    rw [mul_assoc, ← map_mul] at k
    rw [show t' = t * s from funext fun j => Units.ext (by rw [← col w', k, col]), map_mul, (hq s).2 hs, mul_one]
  refine ⟨θ, (IsLocallyConstant.iff_eventually_eq _).2 ?_, ?_, ?_, _, (isCompact_maxCompact.mul ((Set.finite_range perm).isCompact.mul isCompact_maxCompact)), ?_⟩ <;>
    intro g <;> obtain ⟨t, w, a, ha, n, hn, rfl⟩ := dec g <;> rw [key t w a ha n hn]
  · filter_upwards [(continuous_mul_const (perm w * diag t * n)⁻¹).tendsto' (a * (perm w * diag t) * n) a (by group) ((isOpen_iwahori₈ hU.1).mem_nhds ha)] with x m
    exact (congrArg θ (by group)).trans (key t w _ m n hn)
  · exact fun _ m => by rw [mul_assoc _ n, key t w a ha _ (IwahoriSchwartzHecke.unip_mul hn m)]
  · exact fun s => by rw [← map_mul q, ← key (t * s) w a ha _ (IwahoriSchwartzHecke.unip_conj' s hn), map_mul]; congr 1; group
  · exact fun e => Set.mul_mem_mul (Set.mul_mem_mul (iwahori_le_maxCompact hU.1 ha) (Set.mul_mem_mul ⟨w, rfl⟩ (iwahori_le_maxCompact hU.1 (IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame hU.1 ((hq t).1 e))))) hn

variable [Module B (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ)] [IsScalarTower Λ B (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ)] {τ : A →* B}
  (hτ : ∀ t (v : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ), τ (q t) • v = tor Λ U t v)
include hτ

set_option maxHeartbeats 600000 in
theorem exists_average (su : Surjective q) {χ : Fin N → Fˣ →* Λˣ} {ψ : A →* Λ} (hψ : ∀ t, ψ (q t) = ∏ i, (χ i (t i) : Λ)) :
    ∃ (gr : 𝕍 →ₗ[Λ] A →₀ 𝕍) (a : 𝕍 →ₗ[Λ] lps χ), StageAnnihilator.Graded τ gr ∧ Surjective a ∧ (∀ g v, a (cosetRep Λ _ g v) = smoothPrincipalSeriesRep χ g (a v)) ∧
      ∀ v, a v = 0 ↔ v ∈ Ideal.span (.range fun x => τ x - algebraMap Λ B (ψ x)) • (⊤ : Submodule B 𝕍) := by
  obtain ⟨θ, lc, θn, θt, C, hC, θc⟩ := exists_frame hU hq
  have ext {v w : 𝕍} (h : ∀ g, integ Λ U v g = integ Λ U w g) : v = w := integ_injective hU (funext h)
  have mem (v : 𝕍) : integ Λ U v ∈ framedFlagSchwartzFunctions (Fin N) Λ U := (range_integ hU).le ⟨v, rfl⟩
  have ex (f) (h : f ∈ framedFlagSchwartzFunctions (Fin N) Λ U) : ∃ v : 𝕍, integ Λ U v = f := (range_integ hU).ge h
  have kt (t) (v : 𝕍) (g) : integ Λ U (τ (q t) • v) g = integ Λ U v (g * diag t⁻¹) := by rw [hτ, integ_tor hU, map_inv]
  have kρ (x) (v : 𝕍) (g) : integ Λ U (cosetRep Λ _ x v) g = integ Λ U v (x⁻¹ * g) := integ_smul x g v
  generalize integ (ι := Fin N) Λ U = k at ext mem ex kt kρ
  obtain ⟨gr, kg⟩ : ∃ gr : 𝕍 →ₗ[Λ] A →₀ 𝕍, ∀ v e, k (gr v e) = fun g => if θ g = e then k v g else 0 := by
    choose c h using fun v e => ex (fun g => if θ g = e then k v g else 0) ⟨lc.comp₂ (mem v).1 fun x y => if x = e then y else 0,
      fun g n m => by simp only [θn g n m, (mem v).2.1 g n m], fun g t m => by simp only [θt, (hq t).2 m, mul_one, (mem v).2.2.1 g t m],
      (mem v).2.2.2.imp fun _ h => ⟨h.1, fun _ m => h.2 (ite_ne_right_iff.1 m).2⟩⟩
    have fin (v) : (support (c v)).Finite := by
      obtain ⟨C, hC, s⟩ := (mem v).2.2.2
      refine (StageAnnihilator.finite_image lc hC).subset (support_subset_iff'.2 fun e n => ext fun g => by_contra fun z => n ?_)
      rw [h, map_zero] at z
      obtain ⟨rfl, z'⟩ := ite_ne_right_iff.1 z
      obtain ⟨x, m, n, u, rfl⟩ := s z'
      exact ⟨x, m, (θn x _ u).symm⟩
    refine ⟨⟨⟨fun v => .ofSupportFinite _ (fin v), ?_⟩, ?_⟩, h⟩ <;> refine fun _ _ => Finsupp.ext fun e => ext fun g => ?_ <;>
      simp [Finsupp.ofSupportFinite_coe, h, ite_add_ite]
  have G : StageAnnihilator.Graded τ gr := ⟨fun v => ext fun g => by
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single (θ g) (fun _ _ n => by simp [kg, n.symm]) (by simp +contextual)]; simp [kg],
    su.forall.2 fun t v e => ext fun g => by simp only [kg, kt, θt]; simp only [map_inv q, mul_inv_eq_iff_eq_mul, mul_comm e]⟩
  obtain ⟨m, hm⟩ : ∃ m : A → 𝕍 →ₗ[Λ] lps χ, ∀ e v g, (m e v).1 g = ψ (θ g / e)⁻¹ * k (τ (θ g / e) • v) g := by
    refine ⟨fun e => (LinearMap.pi fun g => ψ (θ g / e)⁻¹ • LinearMap.proj g ∘ₗ k ∘ₗ (τ (θ g / e) • LinearMap.id)).codRestrict _ fun v => ?_, fun _ _ _ => rfl⟩
    show (fun g => ψ (θ g / e)⁻¹ * k (τ (θ g / e) • v) g) ∈ lps χ
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun g n m => by simp only [θn g n m, (mem _).2.1 g n m], fun g t => ?_⟩
    · filter_upwards [lc.eventually_eq g, (mem (τ (θ g / e) • v)).1.eventually_eq g] with x a b
      rw [a, b]
    · dsimp only
      rw [θt, mul_comm (θ g), mul_div_assoc, τ.map_mul, mul_smul, kt, ← hψ, ← mul_assoc, ← map_mul, mul_inv, mul_inv_cancel_left, map_inv diag, mul_inv_cancel_right]
  have mt (e g) : ∃ t, θ (g * diag t) = e ∧ ∀ v, (m e v).1 g = ψ (q t) * k v (g * diag t) := by
    obtain ⟨t, h⟩ := su (θ g / e)
    exact ⟨t⁻¹, by rw [θt]; simp [h], fun v => by rw [hm, ← h, kt, map_inv q]⟩
  have mg (e v) : m e (gr v e) = m e v := Subtype.ext (funext fun g => by obtain ⟨t, a, b⟩ := mt e g; simp [b, kg, a])
  obtain ⟨a, a1, a2⟩ := G.integral m
  have af (v g) : (a v).1 g = ∑ᶠ e, (m e v).1 g := by
    rw [a1, finsum_eq_sum_of_support_subset (s := (gr v).support) _ (support_subset_iff'.2 fun e n => by rw [← mg, Finsupp.notMem_support_iff.1 n, map_zero]; rfl)]
    simp [mg]
  refine ⟨gr, a, G, fun f => ?_, fun x v => Subtype.ext (funext fun g => ?_), fun v => ⟨fun z => ?_, fun h => ?_⟩⟩
  · obtain ⟨f1, f2, f3⟩ := f.2
    simp only [← hψ] at f3
    obtain ⟨v, h⟩ := ex (fun g => if θ g = 1 then f.1 g else 0) ⟨lc.comp₂ f1 fun x y => if x = 1 then y else 0, fun g n m => by simp only [θn g n m, f2 g n m],
      fun g t m => by simp [θt, (hq t).2 m, ← f3 g t], C, hC, fun g m => θc g (ite_ne_right_iff.1 m).1⟩
    refine ⟨v, Subtype.ext (funext fun g => ?_)⟩
    have this (e) : (m e v).1 g = if e = 1 then f.1 g else 0 := by obtain ⟨t, a, b⟩ := mt e g; simp [b, h, a, f3]
    rw [af, finsum_eq_single _ 1] <;> simp +contextual [this]
  · show _ = (a v).1 (x⁻¹ * g)
    rw [af, af, ← finsum_comp_equiv (Equiv.divLeft (θ g)), eq_comm, ← finsum_comp_equiv (Equiv.divLeft (θ (x⁻¹ * g)))]
    refine finsum_congr (su.forall.2 fun t => ?_)
    simp only [hm, Equiv.divLeft_apply, div_div_cancel, kt, kρ, mul_assoc]
  · have : ∑ e ∈ (gr v).support, ψ e • τ e⁻¹ • gr v e = 0 := ext fun g => by
      by_cases h : θ g = 1
      · simpa [← G.eqv, kg, h, a1, mg, hm] using congr(($z).1 g)
      · simp [← G.eqv, kg, h]
    refine Set.mem_of_eq_of_mem (y := ∑ e ∈ (gr v).support, (τ e - algebraMap Λ B (ψ e)) • τ e⁻¹ • gr v e) ?_
      (sum_mem fun e _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨e, rfl⟩) trivial)
    simp only [sub_smul, algebraMap_smul, Finset.sum_sub_distrib, this]
    simp [smul_smul, ← map_mul, G.sum]
  · refine Submodule.smul_induction_on h (fun b h => ?_) (by simp +contextual)
    induction h using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ p q => exact fun v t => by rw [add_smul, map_add, p v t, q v t, add_zero]
    | smul _ _ _ p => exact fun v _ => by rw [smul_eq_mul, mul_comm, mul_smul, p _ trivial]
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      intro v _
      rw [sub_smul, map_sub, sub_eq_zero, algebraMap_smul, a.map_smul, a2, a1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => Subtype.ext (funext fun g => ?_)
      show _ = ψ x * (m e _).1 g
      rw [hm, hm, smul_smul, ← mul_assoc, ← map_mul, ← map_mul, div_mul_eq_div_div_swap, div_mul_cancel, inv_div, div_eq_mul_inv x]

omit hq in
set_option maxHeartbeats 600000 in
theorem exists_symm (two : IsUnit (2 : Λ)) (span : ∀ b, b ∈ Submodule.span Λ (.range fun t => τ (q t))) (w : Equiv.Perm (Fin N) → B →ₐ[Λ] B) (hw : ∀ s t, w s (τ (q t)) = τ (q (t ∘ s.symm)))
    {Δ : Type} [CommGroup Δ] [Fintype Δ] {δ : Δ →* B} (hig : Higman Λ 𝕍 δ) {π : (Fin N → units F) → Δ} (su : Surjective π) (hδ : ∀ t, δ (π t) = τ (q fun i => t i)) :
    ∃ (ρ : Representation B 𝔾 𝕍) (σ : Symm (Equiv.Perm (Fin N)) ρ δ (.of (cosetRep Λ (maxCompact (Fin N) F)))), σ.actB = w ∧ ∀ g v, ρ g v = cosetRep Λ _ g v := by
  have lin (f : 𝕍 →ₗ[Λ] 𝕍) (a : B →ₐ[Λ] B) (h : ∀ t v, f (τ (q t) • v) = a (τ (q t)) • f v) (b : B) (v) : f (b • v) = a b • f v := by
    induction span b using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ p q => simp [add_smul, p, q]
    | smul _ _ _ p => simp [p]
    | mem _ m => obtain ⟨t, rfl⟩ := m; exact h t v
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation B 𝔾 𝕍, ∀ g v, ρ g v = cosetRep Λ _ g v :=
    ⟨⟨⟨fun g => ⟨(cosetRep Λ _ g).toAddHom, lin _ (.id _ _) fun t v => by rw [AlgHom.id_apply, hτ, hτ]; exact (hecke_mapDomain_smul _ _ _ g v).symm⟩,
      LinearMap.ext fun v => congr($((cosetRep Λ _).map_one) v)⟩, fun a b => LinearMap.ext fun v => congr($((cosetRep Λ _).map_mul a b) v)⟩, fun _ _ => rfl⟩
  have h1 := StageAnnihilator.deep_units hU
  have fix (v : 𝕍) : v ∈ eqOn 𝕍 δ 1 ↔ integ Λ U v ∈ framedFlagSchwartzFunctions (Fin N) Λ (units F) := by
    have m : integ Λ U v ∈ framedFlagSchwartzFunctions (Fin N) Λ U := (range_integ hU).le ⟨v, rfl⟩
    rw [ChartAux.mem_one, su.forall]
    simp only [hδ, hτ, ← (integ_injective (ι := Fin N) hU).eq_iff, funext_iff, integ_tor hU, ← map_inv diag]
    exact ⟨fun h => ⟨m.1, m.2.1, fun g t u => h (fun i => ⟨_, inv_mem (u i)⟩) g, m.2.2.2⟩, fun h t g => h.2.2.1 g _ fun i => inv_mem (t i).2⟩
  obtain ⟨j, hj⟩ : ∃ j : (𝔾 ⧸ iwahoriSubgroupWithDiagonal (Fin N) (units F) →₀ Λ) ≃ₗ[Λ] eqOn 𝕍 δ 1, ∀ f, (j f).1 = hk Λ (iwahoriSubgroupWithDiagonal (Fin N) (units F)) (iwahoriSubgroupWithDiagonal (Fin N) U) 1 f := by
    have e := StageAnnihilator.integ_pull (n := Fin N) hU
    generalize hk Λ (iwahoriSubgroupWithDiagonal (Fin N) (units F)) (iwahoriSubgroupWithDiagonal (Fin N) U) 1 = l at e
    refine ⟨.ofBijective ⟨⟨fun f => ⟨l f, (fix _).2 ((range_integ h1).le ⟨f, (e f).symm⟩)⟩, fun _ _ => Subtype.ext (l.map_add _ _)⟩, fun _ _ => Subtype.ext (l.map_smul _ _)⟩
      ⟨fun a b h => integ_injective h1 ((e a).symm.trans (.trans congr(integ Λ U ($h).1) (e b))), fun v => ?_⟩, fun _ => rfl⟩
    obtain ⟨f, h⟩ := (range_integ h1).ge ((fix _).1 v.2)
    exact ⟨f, Subtype.ext (integ_injective hU ((e f).trans h))⟩
  have jw (s f) : (j (weyl Λ _ s f)).1 = weyl Λ U s (j f).1 := by rw [hj, hj]; exact congr($(weyl_comp_hecke_one h1 hU (.inl (StageAnnihilator.le_units hU.1)) s) f).symm
  obtain ⟨d, hd⟩ : ∃ d : Rep.of (eqRep Λ ρ δ 1) ⟶ .of (cosetRep Λ (maxCompact (Fin N) F)), ∀ f, d.hom (j f) = down Λ (units F) f := by
    refine ⟨Rep.ofHom ⟨down Λ (units F) ∘ₗ j.symm.toLinearMap, fun g => LinearMap.ext (j.surjective.forall.2 fun f => ?_)⟩, fun f => congrArg (down Λ _) (j.symm_apply_apply f)⟩
    have : eqRep Λ ρ δ 1 g (j f) = j (cosetRep Λ _ g f) := Subtype.ext ((hρ g (j f).1).trans (by rw [hj, hj]; exact (hecke_mapDomain_smul _ _ _ g f).symm))
    simp only [LinearMap.comp_apply, this, LinearEquiv.coe_coe, j.symm_apply_apply]; exact hecke_mapDomain_smul _ _ _ g f
  refine ⟨ρ, ⟨⟨⟨weyl Λ U, weyl_one⟩, weyl_mul hU⟩, w, fun s => lin (weyl Λ U s) _ fun t v => ?_, fun s g v => by rw [hρ, hρ]; exact hecke_mapDomain_smul _ _ _ g v, inferInstance, hig, d,
    fun f => (StageAnnihilator.down_split (n := Fin N) (Λ := Λ) h1.1).elim fun s e => ⟨_, (hd _).trans (e f)⟩, j.surjective.forall.2 fun f z => ?_,
    hk Λ (iwahoriSubgroupWithDiagonal (Fin N) (units F)) (iwahoriSubgroupWithDiagonal (Fin N) U) 1 ∘ₗ up Λ (units F), StageAnnihilator.up_split hU, j.surjective.forall.2 fun f => ?_⟩, rfl, hρ⟩
  · simpa [hw, hτ, comp_assoc] using congr($(tor_mul_weyl hU (t ∘ s.symm) s) v).symm
  · refine (iSup_le (a := Submodule.comap ((eqOn 𝕍 δ 1).subtype.restrictScalars Λ ∘ₗ j.toLinearMap)
      (.span Λ {y | ∃ w, ∃ x ∈ eqOn 𝕍 δ 1, y = weyl Λ U w x - x})) fun s => ?_) ((ker_down h1 two).le ((hd f).symm.trans z))
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨s, _, (j x).2, by simp [jw]⟩
  · rw [hd, LinearMap.comp_apply, ← hj, ← LinearMap.comp_apply (up Λ _), up_down h1]; simp [jw]

end ArtinAllFields.GaloisLifts.Fn.IwahoriGrading
