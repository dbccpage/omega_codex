import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
namespace ArtinAllFields.EF
open IsLocalRing ArtinSoluble.CA Filter
open ArtinSoluble.Iwasawa.Adic (series_ext exists_decomp sub_C_mem)

namespace SerAux
variable {O σ B A A' : Type} [CommRing O] [CommRing B] [Algebra O B] [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
section
open MvPowerSeries
unseal Ser Ser.X Ser.const
def emb (s : Finset σ) : s ↪ σ := .subtype _
theorem support_le {s : Finset σ} (x : MvPowerSeries s O) (d) (h : coeff d (rename (emb s) x) ≠ 0) : d.support ⊆ s := by
  obtain ⟨d, rfl⟩ := not_imp_comm.1 (coeff_rename_eq_zero _ x) h
  rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.support_embDomain]
  exact Finset.forall_mem_map.2 fun i _ => i.2
variable (O) in
noncomputable def inc (s : Finset σ) : MvPowerSeries s O →ₐ[O] Ser O σ :=
  (rename (emb s)).codRestrict (serAlg O σ) fun x => Algebra.subset_adjoin ⟨s, support_le x⟩
variable (O) in
noncomputable def res (s : Finset σ) : Ser O σ →ₐ[O] MvPowerSeries s O := AlgHom.comp (A := serAlg O σ) (killCompl (emb s)) (serAlg O σ).val
@[simp] theorem inc_X {s : Finset σ} (i : s) : inc O s (X i) = Ser.X O i.1 := Subtype.ext (rename_X (emb s) i)
theorem res_X {s : Finset σ} {i} (h : i ∈ s) : res O s (Ser.X O i) = X ⟨i, h⟩ := killCompl_X (e := emb s) ⟨i, h⟩
theorem res_inc {s : Finset σ} (x) : res O s (inc O s x) = x := killCompl_rename_app (e := emb s) x
theorem const_inc {s : Finset σ} (x) : Ser.const O (inc O s x) = constantCoeff x := constantCoeff_rename (emb s) x
theorem const_X (i : σ) : Ser.const O (Ser.X O i) = 0 := constantCoeff_X i
theorem inc_res (r : Ser O σ) : ∀ᶠ s in atTop, inc O s (res O s r) = r := by
  suffices ∀ x ∈ serAlg O σ, ∀ᶠ s in atTop, rename (emb s) (killCompl (emb s) x) = x from (this r.1 r.2).mono fun s h => Subtype.ext h
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | algebraMap c => exact .of_forall fun s => by simp only [AlgHom.commutes]
  | add x y _ _ a b => filter_upwards [a, b] with s a b; simp only [map_add, a, b]
  | mul x y _ _ a b => filter_upwards [a, b] with s a b; simp only [map_mul, a, b]
  | mem x h =>
    obtain ⟨t, h⟩ := h
    filter_upwards [eventually_ge_atTop t] with s le
    ext d
    by_cases hd : d.support ⊆ s
    · obtain ⟨d, rfl⟩ := (Finsupp.mem_range_embDomain_iff (emb s) d).2 fun i hi => ⟨⟨i, hd hi⟩, rfl⟩
      rw [coeff_embDomain_rename, coeff_killCompl]
    · rw [not_imp_comm.1 (support_le _ d) hd, not_imp_comm.1 (h d) fun l => hd (l.trans le)]
end
attribute [irreducible] inc res

theorem exists_inc (r : Ser O σ) : ∃ s x, inc O s x = r := (inc_res r).exists.imp fun _ h => ⟨_, h⟩
theorem ev_mem (i : σ) : ∀ᶠ s : Finset σ in atTop, i ∈ s := (eventually_ge_atTop {i}).mono fun _ => Finset.singleton_subset_iff.1
theorem isUnit_iff {r : Ser O σ} : IsUnit r ↔ IsUnit (Ser.const O r) := ⟨.map _, fun h => by
  obtain ⟨s, x, rfl⟩ := exists_inc r
  exact (MvPowerSeries.isUnit_iff_constantCoeff.2 (const_inc x ▸ h)).map _⟩

theorem tan_const {F : A →ₐ[O] B} {s d} (h : d ∈ Tan F s) (c) : d (algebraMap O A c) = 0 := by
  have : d 1 = 0 := by simpa using h.1 1 1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, this, smul_zero]
theorem tan_comp {F : A →ₐ[O] B} {s d} (h : d ∈ Tan F s) (G : A' →ₐ[O] A) : d ∘ₗ G.toLinearMap ∈ Tan (F.comp G) ∅ :=
  ⟨fun a b => by simp [h.1], by simp⟩
theorem exists_tan [Fintype σ] (F : MvPowerSeries σ O →ₐ[O] B) (a : σ → B) :
    ∃ d ∈ Tan F ∅, (∀ i, d (.X i) = a i) ∧ ∀ x, d x ∈ Ideal.span (.range a) := by
  classical
  refine ⟨∑ i, a i • F.toLinearMap ∘ₗ (MvPowerSeries.pderiv (R := O) i).toLinearMap,
    sum_mem fun i _ => Submodule.smul_mem _ _ ⟨fun x y => by simp, by simp⟩, fun i => ?_, fun x => ?_⟩
  · simp [MvPowerSeries.pderiv_X, Pi.single_apply]
  · rw [LinearMap.sum_apply]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

variable (J : Ideal B) [IsHausdorff J B]
theorem alg_ext [Finite σ] {F G : MvPowerSeries σ O →ₐ[O] B} (m : ∀ i, F (.X i) ∈ J) (h : ∀ i, F (.X i) = G (.X i)) : F = G :=
  AlgHom.coe_ringHom_injective (series_ext J m (fun a => (F.commutes a).trans (G.commutes a).symm) h)
theorem tan_ext [Fintype σ] {F : MvPowerSeries σ O →ₐ[O] B} (m : ∀ i, F (.X i) ∈ J) {d d'} (hd : d ∈ Tan F ∅) (hd' : d' ∈ Tan F ∅)
    (h : ∀ i, d (.X i) = d' (.X i)) (x) : d x = d' x := by
  have t := sub_mem hd hd'
  refine sub_eq_zero.1 (eq_zero_of_mem_pow J (x := (d - d') x) fun n => ?_)
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, e, -⟩ := exists_decomp x
    rw [e, map_add, map_sum, show (d - d') (.C _) = 0 from tan_const t x.constantCoeff, zero_add, pow_succ']
    refine sum_mem fun i _ => ?_
    rw [t.1, LinearMap.sub_apply, h, sub_self, mul_zero, zero_add]
    exact Ideal.mul_mem_mul (m i) (ih _)

theorem glue {a : σ → B} (m : ∀ i, a i ∈ J) (h : ∀ s : Finset σ, ∃ F : MvPowerSeries s O →ₐ[O] B, ∀ i, F (.X i) = a i) :
    ∃ f : Ser O σ →ₐ[O] B, ∀ i, f (Ser.X O i) = a i := by
  choose F hF using h
  have (r : Ser O σ) : ∃ b, ∀ᶠ s in atTop, b = F s (res O s r) := by
    obtain ⟨t, x, rfl⟩ := exists_inc r
    exact ⟨F t x, (eventually_ge_atTop t).mono fun s le => AlgHom.congr_fun
      (alg_ext J (G := (F s).comp ((res O s).comp (inc O t))) (fun i => hF t i ▸ m i) fun i => by simp [res_X (le i.2), hF]) x⟩
  choose f hf using this
  have k {r b} (h : ∀ᶠ s in atTop, F s (res O s r) = b) : f r = b := ((hf r).and h).exists.elim fun _ h => h.1.trans h.2
  exact ⟨⟨⟨⟨⟨f, k (by simp)⟩, fun x y => k (((hf x).and (hf y)).mono fun s h => by simp [h.1, h.2])⟩, k (by simp),
    fun x y => k (((hf x).and (hf y)).mono fun s h => by simp [h.1, h.2])⟩, fun c => k (by simp)⟩,
    fun i => k ((ev_mem i).mono fun s h => by rw [res_X h, hF])⟩
end SerAux

open SerAux
variable {O σ B : Type} [CommRing O] [IsCNL O] [CommRing B] [Algebra O B]

instance (priority := 100) AnalyticLocalRing.of_isCNL [IsCNL B] [IsLocalHom (algebraMap O B)] : AnalyticLocalRing O B :=
  ⟨‹_›, inferInstance, fun _ m => glue _ m fun _ => exists_eval (maximalIdeal B) _ fun _ => m _⟩

namespace Ser
instance instIsLocalRing : IsLocalRing (Ser O σ) :=
  have : IsLocalHom (const O (σ := σ)).toRingHom := ⟨fun _ => SerAux.isUnit_iff.2⟩
  (const O (σ := σ)).toRingHom.domain_isLocalRing
theorem mem_max_iff {r : Ser O σ} : r ∈ maximalIdeal _ ↔ const O r ∈ maximalIdeal O := SerAux.isUnit_iff.not
theorem inc_mem_max {s : Finset σ} {x} : inc O s x ∈ maximalIdeal _ ↔ x ∈ maximalIdeal _ := by
  rw [mem_max_iff, const_inc]; exact MvPowerSeries.isUnit_iff_constantCoeff.not.symm
instance : AnalyticLocalRing O (Ser O σ) := by
  have sep : IsHausdorff (maximalIdeal (Ser O σ)) (Ser O σ) := ⟨fun r h => by
    obtain ⟨s, e⟩ := (inc_res r).exists
    rw [← e, eq_zero_of_mem_pow (maximalIdeal _) (x := res O s r) fun n => ?_, map_zero]
    rw [← map_maximalIdeal_of_surjective (res O s).toRingHom fun x => ⟨_, res_inc x⟩, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (by simpa [SModEq.zero] using h n)⟩
  refine ⟨⟨fun c h => by simpa using h.map (const O)⟩, sep, fun a m => glue _ m fun s => ?_⟩
  obtain ⟨t, e⟩ := (eventually_all.2 fun i : s => inc_res (a i)).exists
  obtain ⟨F, hF⟩ := exists_eval (R := O) (maximalIdeal _) (fun i : s => res O t (a i)) fun i => inc_mem_max.1 (by rw [e]; exact m _)
  exact ⟨(inc O t).comp F, fun i => by rw [AlgHom.comp_apply, hF, e]⟩
theorem X_mem (i : σ) : X O i ∈ maximalIdeal _ := by rw [mem_max_iff, const_X]; exact zero_mem _
theorem sub_const_mem (r : Ser O σ) : r - algebraMap O _ (const O r) ∈ Ideal.span (Set.range (X O (σ := σ))) := by
  obtain ⟨s, x, rfl⟩ := exists_inc r
  rw [const_inc, ← (inc O s).commutes, ← map_sub, ← Ideal.mem_comap]
  refine Ideal.span_le.2 ?_ (sub_C_mem x)
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, inc_X]
  exact Ideal.subset_span ⟨_, rfl⟩
theorem sub_const_mem_max (r : Ser O σ) : r - algebraMap O _ (const O r) ∈ maximalIdeal _ := mem_max_iff.2 (by simp)
theorem exists_equiv [Finite σ] : ∃ e : Ser O σ ≃ₐ[O] MvPowerSeries σ O, ∀ i, e (X O i) = .X i := by
  have := Fintype.ofFinite σ
  have l : Function.LeftInverse (inc O (σ := σ) .univ) (res O _) := fun r => (eventually_atTop.1 (inc_res r)).elim fun s h => h _ s.subset_univ
  refine ⟨(AlgEquiv.ofBijective (res O _) ⟨l.injective, fun x => ⟨_, res_inc x⟩⟩).trans (MvPowerSeries.renameEquiv O (.subtypeUnivEquiv Finset.mem_univ)), fun i => ?_⟩
  change MvPowerSeries.renameEquiv O _ (res O _ _) = _
  simp [res_X (Finset.mem_univ i)]
theorem isCompleteNoetherianLocal_series_quotient {I : Ideal (Ser O σ)} (h : I ≠ ⊤) [IsNoetherianRing (Ser O σ ⧸ I)] : IsCNL (Ser O σ ⧸ I) := by
  have := Ideal.Quotient.nontrivial_iff.2 h
  suffices ∀ (Q : Type) [CommRing Q] [Nontrivial Q] [IsNoetherianRing Q] (π : Ser O σ →+* Q), Function.Surjective π → IsCNL Q from
    this _ _ Ideal.Quotient.mk_surjective
  intro Q _ _ _ π su
  have := IsLocalRing.of_surjective' π su
  have := su.isLocalHom
  have m {r} : π r ∈ maximalIdeal Q ↔ r ∈ maximalIdeal _ := (isUnit_map_iff π r).not
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (maximalIdeal Q)
  choose l hl using id su
  obtain ⟨s, e⟩ := (T.eventually_all.2 fun x _ => inc_res (l x)).exists
  refine isCNL_of_finite_of_isLocalRing (π.comp (inc O s).toRingHom) (finite_of_radical (maximalIdeal _) _ ?_ fun y => ?_)
  · refine (congrArg _ (le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) (hT.ge.trans (Submodule.span_le.2 fun x hx => ?_)))).trans
      (Ideal.IsPrime.radical inferInstance)
    · exact m.2 (inc_mem_max.2 hx)
    have := hT.le (Submodule.subset_span hx)
    rw [← hl x, ← e x hx] at this ⊢
    exact Ideal.mem_map_of_mem (π.comp (inc O s).toRingHom) (inc_mem_max.1 (m.1 this))
  · obtain ⟨r, rfl⟩ := residue_surjective.comp su y
    exact ⟨algebraMap O _ (const O r), (Ideal.Quotient.eq.2 (by simpa using m.2 (sub_const_mem_max r))).symm⟩

variable [IsLocalRing B] [AnalyticLocalRing O B] {a : σ → B} (f g : Ser O σ →ₐ[O] B)
theorem ev_X (h : ∀ i, a i ∈ maximalIdeal B) (i) : ev O a (X O i) = a i := by
  rw [ev, dif_pos (AnalyticLocalRing.ex a h)]; exact (AnalyticLocalRing.ex a h).choose_spec i
theorem isLocalHom_iff : IsLocalHom f ↔ ∀ i, f (X O i) ∈ maximalIdeal B := by
  refine ⟨fun h i u => X_mem i (h.1 _ u), fun h => ⟨fun r u => by_contra fun n => ?_⟩⟩
  have := AnalyticLocalRing.loc (O := O) (B := B)
  have k : f _ ∈ maximalIdeal B := (Ideal.span_le (I := (maximalIdeal B).comap f)).2 (Set.range_subset_iff.2 h) (sub_const_mem r)
  rw [map_sub, f.commutes, Submodule.sub_mem_iff_left _ (map_nonunit _ _ (mem_max_iff.1 n))] at k
  exact k u
theorem isLocalHom_of_res (h : ∀ b : B, ∃ c, b - algebraMap O B c ∈ maximalIdeal B) : IsLocalHom f := (isLocalHom_iff f).2 fun i => by
  have := AnalyticLocalRing.loc (O := O) (B := B)
  obtain ⟨c, hc⟩ := h (f (X O i))
  refine (Submodule.sub_mem_iff_left _ (map_nonunit _ c fun u => hc ?_)).1 hc
  rw [← f.commutes, ← map_sub]
  exact (SerAux.isUnit_iff.2 (by simpa [const_X] using u)).map f
instance isLocalHom_ser {τ : Type} (f : Ser O σ →ₐ[O] Ser O τ) : IsLocalHom f := isLocalHom_of_res f fun r => ⟨_, sub_const_mem_max r⟩

variable [IsLocalHom f]
theorem sub_mem {I : Ideal B} (h : ∀ i, f (X O i) - g (X O i) ∈ I) (r) : f r - g r ∈ I := by
  by_cases t : I = ⊤
  · simp [t]
  have m := (isLocalHom_iff f).1 ‹_›
  obtain ⟨s, x, rfl⟩ := exists_inc r
  obtain ⟨F, hF⟩ : ∃ F : MvPowerSeries (s ⊕ s) O →ₐ[O] B, ∀ i, F (.X i) = i.elim (fun i => f (X O i.1)) fun i => g (X O i.1) := by
    obtain ⟨e, he⟩ := exists_equiv (O := O) (σ := s ⊕ s)
    obtain ⟨F, hF⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (fun i : s => f (X O i.1)) fun i : s => g (X O i.1))
      (Sum.rec (fun i => m i) fun i => (Submodule.sub_mem_iff_right _ (m i)).1 (le_maximalIdeal t (h i)))
    exact ⟨F.comp e.symm, fun i => by simp [← he, hF]⟩
  have mX (i) : (.X i : MvPowerSeries (s ⊕ s) O) ∈ maximalIdeal _ := by simp [MvPowerSeries.isUnit_iff_constantCoeff]
  choose u hu using fun j : s → s ⊕ s => exists_eval (R := O) _ _ fun i => mX (j i)
  have := AnalyticLocalRing.sep (O := O) (B := B)
  have a := alg_ext (maximalIdeal B) (F := f.comp (inc O s)) (G := F.comp (u .inl)) (fun i => by rw [AlgHom.comp_apply, inc_X]; exact m i) fun i => by simp [hu, hF]
  have b := alg_ext (maximalIdeal B) (F := g.comp (inc O s)) (G := F.comp (u .inr))
    (fun i => by rw [AlgHom.comp_apply, inc_X]; exact (Submodule.sub_mem_iff_right _ (m i)).1 (le_maximalIdeal t (h i))) fun i => by simp [hu, hF]
  let π := Ideal.Quotient.mkₐ O (I.comap F)
  have := Ideal.Quotient.nontrivial_iff.2 (Ideal.comap_ne_top F t)
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I.comap F))
  have c := alg_ext (maximalIdeal _) (F := π.comp (u .inl)) (G := π.comp (u .inr))
    (fun i k => mX (.inl i) (hu .inl i ▸ (Ideal.Quotient.mk_surjective (I := I.comap F)).isLocalHom.1 _ k))
    fun i => Ideal.Quotient.eq.2 (by simpa [hu, hF] using h i)
  change f.comp (inc O s) x - g.comp (inc O s) x ∈ I
  rw [a, b]
  simpa using Ideal.Quotient.eq.1 (AlgHom.congr_fun c x)
theorem hom_ext (h : ∀ i, f (X O i) = g (X O i)) : f = g := AlgHom.ext fun r => sub_eq_zero.1 (sub_mem f g (I := ⊥) (fun i => sub_eq_zero.2 (h i)) r)
theorem inc_X_mem (s : Finset σ) (i) : f.comp (inc O s) (.X i) ∈ maximalIdeal B := by
  rw [AlgHom.comp_apply, inc_X]; exact (isLocalHom_iff f).1 ‹_› _
theorem exists_tan (a : σ → B) : ∃ d ∈ Tan f ∅, ∀ i, d (X O i) = a i := by
  have := AnalyticLocalRing.sep (O := O) (B := B)
  choose F T hF _ using fun s : Finset σ => SerAux.exists_tan (f.comp (inc O s)) fun i => a i
  have (r : Ser O σ) : ∃ b, ∀ᶠ s in atTop, b = F s (res O s r) := by
    obtain ⟨t, x, rfl⟩ := exists_inc r
    refine ⟨F t x, (eventually_ge_atTop t).mono fun s le => ?_⟩
    have k := tan_comp (T s) ((res O s).comp (inc O t))
    rw [← alg_ext _ (G := (f.comp (inc O s)).comp ((res O s).comp (inc O t))) (inc_X_mem f t) fun i => by simp [res_X (le i.2)]] at k
    exact SerAux.tan_ext _ (inc_X_mem f t) (T t) k (fun i => by simp [res_X (le i.2), hF]) x
  choose d hd using this
  have k {r b} (h : ∀ᶠ s in atTop, F s (res O s r) = b) : d r = b := ((hd r).and h).exists.elim fun _ h => h.1.trans h.2
  refine ⟨⟨⟨d, fun x y => k (((hd x).and (hd y)).mono fun s h => by simp [h.1, h.2])⟩, fun c x => k ((hd x).mono fun s h => by simp [h])⟩,
    ⟨fun x y => k ?_, by simp⟩, fun i => k ((ev_mem i).mono fun s h => by rw [res_X h, hF])⟩
  filter_upwards [hd x, hd y, inc_res x, inc_res y] with s a b c e
  simp [(T s).1, a, b, c, e]
theorem tan_mem {s d} (hd : d ∈ Tan f s) {I : Ideal B} (h : ∀ i, d (X O i) ∈ I) (r) : d r ∈ I := by
  have := AnalyticLocalRing.sep (O := O) (B := B)
  obtain ⟨t, x, rfl⟩ := exists_inc r
  obtain ⟨e, T, he, m⟩ := SerAux.exists_tan (f.comp (inc O t)) fun i => d (X O i.1)
  have := m x
  rw [SerAux.tan_ext _ (inc_X_mem f t) T (tan_comp hd _) (fun i => by simp [he])] at this
  exact Ideal.span_le.2 (Set.range_subset_iff.2 fun i => h _) this
theorem tan_ext {s s' d d'} (hd : d ∈ Tan f s) (hd' : d' ∈ Tan f s') (h : ∀ i, d (X O i) = d' (X O i)) : d = d' :=
  LinearMap.ext fun r => sub_eq_zero.1 (tan_mem f (d := d - d') (I := ⊥) ((Tan f ∅).sub_mem ⟨hd.1, by simp⟩ ⟨hd'.1, by simp⟩) (fun i => sub_eq_zero.2 (h i)) r)

end Ser
end ArtinAllFields.EF
