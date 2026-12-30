import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
noncomputable section
namespace ArtinAllFields.Pat
open ArtinSoluble Iwasawa IsLocalRing Filter

theorem los {I : Type} {𝒰 : Filter I} {X : I → Type} [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop}
    (h : ∀ x : ∀ i, X i, ∀ᶠ i in 𝒰, P i (x i)) : ∀ᶠ i in 𝒰, ∀ x, P i x :=
  (h fun i => Classical.epsilon (¬ P i ·)).mono fun i k x => by_contra fun n => Classical.epsilon_spec (p := (¬ P i ·)) ⟨x, n⟩ k

theorem StageUltrafilter₃.of_forall {P : StageIndex₂ → Prop} (h : ∀ j, ∀ᶠ m in NatHyperfilter, P (j, m)) : ∀ᶠ i in StageUltrafilter₃, P i := eventually_stageUltrafilter_iff.2 (.of_forall h)

theorem StageUltrafilter₃.free : ∃ ν : StageIndex₂ → ℕ, Tendsto ν StageUltrafilter₃ atTop := ⟨Prod.fst, tendsto_atTop.2 eventually_le⟩

theorem diagonal {I : Type} {𝒰 : Filter I} (free : ∃ ν : I → ℕ, Tendsto ν 𝒰 atTop) {P : I → ℕ → Prop} (h : ∀ n, ∀ᶠ i in 𝒰, P i n) :
    ∃ J : I → ℕ, Tendsto J 𝒰 atTop ∧ ∀ i, P i 0 → P i (J i) := by
  classical
  obtain ⟨ν, big⟩ := free
  exact ⟨fun i => Nat.findGreatest (P i) (ν i), tendsto_atTop.2 fun n => ((big.eventually_ge_atTop n).and (h n)).mono fun _ k =>
    Nat.le_findGreatest k.1 k.2, fun _ => Nat.findGreatest_spec (Nat.zero_le _)⟩

theorem map_eval_span {I ι : Type} {A : I → Type} [∀ i, CommRing (A i)] (g : ι → ∀ i, A i) (i) :
    (Ideal.span (.range g)).map (Pi.evalRingHom A i) = .span (.range (g · i)) := by rw [Ideal.map_span, ← Set.range_comp]; rfl

theorem mem_of_eval {I : Type} {A : I → Type} [∀ i, CommRing (A i)] {C : Ideal (∀ i, A i)} (fg : C.FG) {a : ∀ i, A i}
    (h : ∀ i, a i ∈ C.map (Pi.evalRingHom A i)) : a ∈ C := by
  obtain ⟨_, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.1 ((map_eval_span g i).le (h i))
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨fun k i => c i k, funext fun i => (Finset.sum_apply ..).trans (hc i)⟩

namespace IsLim
variable {I Λ : Type} {A : I → Type} [∀ i, CommRing (A i)] [CommRing Λ] [IsLocalRing Λ] {𝒰 : Ultrafilter I} {x : (∀ i, A i) →+* Λ}
  {𝔟 : Ideal Λ} (h : IsLim 𝒰 x)
include h

theorem congr {a b : ∀ i, A i} (e : ∀ᶠ i in 𝒰, a i = b i) : x a = x b := by
  obtain ⟨_, g, -, k⟩ := h.ker
  rw [← sub_eq_zero, ← map_sub, k]
  exact fun n => e.mono fun i e => by simp [e]

theorem exists_fg {X : I → Type} [∀ i, Nonempty (X i)] {f : ∀ i, X i → A i} (B : Ideal (∀ i, A i))
    (m : ∀ y : ∀ i, X i, (fun i => f i (y i)) ∈ B ⊔ RingHom.ker x) :
    ∃ C : Ideal (∀ i, A i), C.FG ∧ C ≤ RingHom.ker x ^ 2 ∧ ∀ i y, f i y ∈ (B ⊔ C).map (Pi.evalRingHom A i) := by
  obtain ⟨r, g, -, ker⟩ := h.ker
  let t (k : Option (Fin r)) := k.elim 0 g
  obtain ⟨J, big, hJ⟩ := diagonal h.free (P := fun i n => ∀ y, f i y ∈ B.map (Pi.evalRingHom A i) ⊔ .span (.range fun k => (t k i ^ n) ^ 2))
    fun n => los fun y => by
      obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.1 (m y)
      obtain ⟨l, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := .span (.range g)) (J := .span (.range fun k => (t k ^ n) ^ 2))
        (Ideal.span_le.2 (Set.forall_mem_range.2 fun k => ⟨n * 2, Ideal.subset_span ⟨some k, (pow_mul ..).symm⟩⟩))
        (Submodule.fg_span (Set.finite_range g))
      filter_upwards [(ker c).1 hc l] with i hi
      have := Ideal.map_mono (f := Pi.evalRingHom A i) le
      rw [Ideal.map_pow, map_eval_span, map_eval_span] at this
      exact Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem _ hb, _, this hi, congrFun e i⟩
  refine ⟨.span (.range fun k => (fun i => t k i ^ J i) ^ 2), Submodule.fg_span (Set.finite_range _),
    Ideal.span_le.2 (Set.forall_mem_range.2 fun k => Ideal.pow_mem_pow ((ker _).2 fun n => ?_) 2), fun i => ?_⟩
  · filter_upwards [big.eventually_ge_atTop n] with i hi
    refine Ideal.pow_le_pow_right hi (Ideal.pow_mem_pow ?_ _)
    cases k; exacts [Ideal.zero_mem _, Ideal.subset_span ⟨_, rfl⟩]
  · rw [Ideal.map_sup, map_eval_span]; exact hJ i (by simp)

variable [IsNoetherianRing Λ]

theorem exists_gen {X : I → Type} [∀ i, Nonempty (X i)] {f : ∀ i, X i → A i} (m : ∀ y : ∀ i, X i, (x fun i => f i (y i)) ∈ 𝔟) :
    ∃ (r : ℕ) (g : Fin r → ∀ i, A i), (∀ k, x (g k) ∈ 𝔟) ∧ ∀ i y, f i y ∈ Ideal.span (Set.range (g · i)) := by
  obtain ⟨_, b, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian 𝔟)
  obtain ⟨b, rfl⟩ := h.surj.comp_left b
  have e : Ideal.comap x (.span (.range (x ∘ b))) = .span (.range b) ⊔ RingHom.ker x := by
    rw [Set.range_comp, ← Ideal.map_span]; exact Ideal.comap_map_of_surjective x h.surj _
  obtain ⟨C, fg, le, k⟩ := h.exists_fg (f := f) (.span (.range b)) fun y => e.le (m y)
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 ((Submodule.fg_span (Set.finite_range b)).sup fg)
  refine ⟨r, g, fun k => e.ge (sup_le_sup_left (le.trans (Ideal.pow_le_self two_ne_zero)) _ (hg.le (Ideal.subset_span ⟨k, rfl⟩))),
    fun i y => (map_eval_span g i).le (Ideal.map_mono hg.ge (k i y))⟩

theorem into_span {s : ∀ i, Set (A i)} (ne : ∀ i, (s i).Nonempty) (m : ∀ a : ∀ i, A i, (∀ i, a i ∈ s i) → x a ∈ 𝔟) :
    Into x (fun i => .span (s i)) 𝔟 := fun a ha => by
  have := fun i => (ne i).to_subtype
  obtain ⟨r, g, hg, k⟩ := h.exists_gen (X := fun i => s i) (f := fun _ y => y.1) fun y => m _ fun i => (y i).2
  exact Ideal.span_le (I := 𝔟.comap x) |>.2 (Set.forall_mem_range.2 hg) (mem_of_eval (Submodule.fg_span (Set.finite_range g))
    fun i => (map_eval_span g i).ge (Ideal.span_le.2 (fun y hy => k i ⟨y, hy⟩) (ha i)))

theorem ker_le_sq : RingHom.ker x ≤ RingHom.ker x ^ 2 := fun a ha =>
  let ⟨C, fg, le, k⟩ := h.exists_fg (f := fun i (_ : Unit) => a i) ⊥ fun _ => Ideal.mem_sup_right ha
  le (mem_of_eval fg fun i => by simpa only [bot_sup_eq] using k i ())

theorem exists_mem_pow : ∃ G : ∀ i, Ideal (A i), ∀ (n : ℕ) a, x a ∈ maximalIdeal Λ ^ n ↔ ∀ᶠ i in 𝒰, a i ∈ G i ^ n := by
  classical
  obtain ⟨_, g, e, ker⟩ := h.ker
  simp only [← map_eval_span, ← Ideal.map_pow] at ker
  refine ⟨fun i => (Ideal.span (.range g)).map (Pi.evalRingHom A i), fun n a => ?_⟩
  simp only [← e, Set.range_comp, ← Ideal.map_span, ← Ideal.map_pow]
  rw [Ideal.mem_map_iff_of_surjective _ h.surj]
  refine ⟨fun ⟨b, m, e⟩ => ((ker (a - b)).1 (by simp [e]) n).mono fun i =>
    (Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem (Pi.evalRingHom A i) m)).1, fun k => ?_⟩
  exact ⟨fun i => if a i ∈ (Ideal.span (.range g) ^ n).map (Pi.evalRingHom A i) then a i else 0,
    mem_of_eval (Ideal.FG.pow (Submodule.fg_span (Set.finite_range _))) fun i => by split_ifs with k; exacts [k, zero_mem _],
    h.congr (k.mono fun _ k => if_pos k)⟩

theorem exists_limit {X : I → Type} [∀ i, Nonempty (X i)] (f : ℕ → ∀ i, X i → A i) (L : (∀ i, X i) → Λ)
    (m : ∀ n (y : ∀ i, X i), (x fun i => f n i (y i)) - L y ∈ maximalIdeal Λ ^ n) :
    ∃ J : I → ℕ, ∀ y : ∀ i, X i, (x fun i => f (J i) i (y i)) = L y := by
  obtain ⟨G, mem⟩ := h.exists_mem_pow
  obtain ⟨J, big, hJ⟩ := diagonal h.free (P := fun i n => ∀ l ≤ n, ∀ y, f n i y - f l i y ∈ G i ^ l) fun n =>
    (Set.finite_Iic n).eventually_all.2 fun l le => los fun y => by
      have := sub_mem (Ideal.pow_le_pow_right le (m n y)) (m l y)
      rwa [sub_sub_sub_cancel_right, ← map_sub, mem] at this
  refine ⟨J, fun y => sub_eq_zero.1 (IsHausdorff.haus' (I := maximalIdeal Λ) _ fun n => SModEq.zero.2 ?_)⟩
  rw [smul_eq_mul, Ideal.mul_top, ← Submodule.sub_mem_iff_left _ (m n y), sub_sub_sub_cancel_right, ← map_sub, mem]
  exact (big.eventually_ge_atTop n).mono fun i le => hJ i (by simp) n le _

theorem formallyEtale : x.FormallyEtale :=
  letI := x.toAlgebra
  (Algebra.FormallyEtale.iff_of_surjective h.surj).2 (le_antisymm Ideal.mul_le_left (h.ker_le_sq.trans (sq _).le))

end IsLim

variable {p : ℕ} [Fact p.Prime] {W Γ Δ : Type} [CommRing W] [IsCoef p W] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] {j : ℕ}

theorem Qt.pow_eq_one (g : Qt Γ j) : g ^ p ^ (j + 1) = 1 :=
  QuotientGroup.induction_on g fun g => (QuotientGroup.eq_one_iff (g ^ p ^ (j + 1))).2 ⟨g, rfl⟩

theorem eventually_powerSubgroup_le (U : OpenSubgroup Γ) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, pw Γ i.1 ≤ U := by
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_mem U
  filter_upwards [eventually_le k] with i hi
  rintro _ ⟨g, rfl⟩
  obtain ⟨c, hc⟩ := pow_dvd_pow p (show k ≤ i.1 + 1 by omega)
  rw [powMonoidHom_apply, hc, pow_mul']; exact hk _

theorem StageRing.p_pow : (p : StageRing W Γ j) ^ (j + 1) = 0 := by
  have f : W ⧸ Ideal.span {(p : W) ^ (j + 1)} →+* StageRing W Γ j := MonoidAlgebra.singleOneRingHom
  simpa only [map_pow, map_natCast, map_zero] using congrArg f (Ideal.Quotient.mk_singleton_self _)

theorem StageRing.nil : IsNilpotent (p : StageRing W Γ j) := ⟨_, StageRing.p_pow⟩

theorem StageRing.isLocalRing : IsLocalRing (StageRing W Γ j) := by
  have : Nontrivial (W ⧸ Ideal.span {(p : W) ^ (j + 1)}) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal W).ne_top (by rw [IsCoef.maximalIdeal_eq, ← Ideal.span_singleton_pow]; exact Ideal.pow_le_self j.succ_ne_zero))
  have : Nontrivial (StageRing W Γ j) := inferInstanceAs (Nontrivial (MonoidAlgebra _ _))
  exact .of_surjective' _ (red_surjective W Γ j)

theorem red_of (g : Γ) : red W Γ j (of W g) = StageRing.of W (g : Qt Γ j) := MonoidAlgebra.mapRingHom_single ..

theorem red_algebraMap (a : W) : red W Γ j (algebraMap W _ a) = algebraMap W _ a := MonoidAlgebra.mapRingHom_single ..

theorem StageRing.push_of (φ : Γ →ₜ* Δ) (g : Qt Γ j) : StageRing.push W j φ (StageRing.of W g) = StageRing.of W (Qt.map j φ g) := MonoidAlgebra.mapDomain_single

theorem StageRing.push_red (φ : Γ →ₜ* Δ) (a) : StageRing.push W j φ (red W Γ j a) = red W Δ j (Iwasawa.push W φ a) := by
  change MonoidAlgebra.mapDomainAlgHom W _ (Qt.map j φ) (MonoidAlgebra.mapRingHom _ _ (proj (pw Γ j) a)) =
    MonoidAlgebra.mapRingHom _ _ (proj (pw Δ j) _)
  rw [show proj (pw Δ j) (Iwasawa.push W φ a) = MonoidAlgebra.mapDomainAlgHom W _ (Qt.map j φ) (proj (pw Γ j) a) from
    proj_push φ _ _ (by rintro _ ⟨g, rfl⟩; exact ⟨φ g, (map_pow φ _ _).symm⟩) a]
  induction proj (pw Γ j) a using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add, a, b]
  | single => simp

theorem ultraLimitHom_eq_zero_iff {a : StageIndex₂ → W} : ultraLimitHom W a = 0 ↔ ∀ n : ℕ, ∀ᶠ i in StageUltrafilter₃, (p : W) ^ n ∣ a i :=
  ⟨fun e _ => (ultraLimitHom_mem_maximalIdeal_pow_iff W).1 (e ▸ zero_mem _), fun h => UltraRing.eq_zero (A := UltraRing W) fun n => (ultraLimitHom_mem_maximalIdeal_pow_iff W).2 (h n)⟩

theorem ultraLimitHom_congr {a b : StageIndex₂ → W} (h : ∀ᶠ i in StageUltrafilter₃, a i = b i) : ultraLimitHom W a = ultraLimitHom W b := by
  rw [← sub_eq_zero, ← map_sub, ultraLimitHom_eq_zero_iff]; exact fun _ => h.mono fun _ e => by simp [e]

theorem proj_limitIwasawa_eq_zero {μ : StageIndex₂ → Iwasawa W Γ} {U} :
    proj U (limitIwasawa W Γ μ) = 0 ↔ ∀ n : ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ g, (p : W) ^ n ∣ (proj U (μ i)).coeff g := by
  simp only [eventually_all]
  rw [forall_comm]
  simp only [← ultraLimitHom_eq_zero_iff, ← coeff_limitIwasawa W Γ μ U]
  exact ⟨fun e _ => by rw [e]; rfl, fun h => by ext g; exact h g⟩

theorem proj_limitIwasawa {μ : StageIndex₂ → Iwasawa W Γ} {U} {ι : Type} [Fintype ι] (g : ι → _) (a : ι → StageIndex₂ → W)
    (h : ∀ᶠ i in StageUltrafilter₃, proj U (μ i) = ∑ k, .single (g k) (a k i)) : proj U (limitIwasawa W Γ μ) = ∑ k, .single (g k) (ultraLimitHom W (a k)) := by
  classical
  ext q
  rw [coeff_limitIwasawa, ultraLimitHom_congr (b := ∑ k, if g k = q then a k else 0) (h.mono fun i e => by simp [e, Finsupp.single_apply, ite_apply])]
  simp [Finsupp.single_apply, apply_ite]

theorem exists_red (a : ∀ i : StageIndex₂, StageRing W Γ i.1) : ∃ μ : StageIndex₂ → Iwasawa W Γ, (fun i : StageIndex₂ => red W Γ i.1 (μ i)) = a :=
  Function.Surjective.piMap (fun i : StageIndex₂ => red_surjective W Γ i.1) a

theorem lim_algebraMap (a : StageIndex₂ → W) : (lim W Γ fun i => algebraMap W _ (a i)) = algebraMap _ _ (ultraLimitHom W a) := by
  simp only [← red_algebraMap, lim_red]
  exact Iwasawa.ext fun U => (proj_limitIwasawa (fun _ : Unit => 1) (fun _ => a) (by simp)).trans (by simp)

theorem lim_of {g : StageIndex₂ → Γ} {a : Γ} (h : Tendsto g StageUltrafilter₃ (nhds a)) : (lim W Γ fun i => StageRing.of W (g i : Qt Γ i.1)) = of (OO W) a := by
  simp only [← red_of, lim_red]
  refine Iwasawa.ext fun U => (proj_limitIwasawa (fun _ : Unit => a) (fun _ => 1) ?_).trans (by simp)
  have := (QuotientGroup.continuous_mk (N := U.toSubgroup)).continuousAt.tendsto.comp h
  rw [nhds_discrete, tendsto_pure] at this
  exact this.mono fun i e => by simp [← e]

theorem lim_algebraMap_padicInt [Algebra ℤ_[p] W] {g : StageIndex₂ → ℤ_[p]} {a : ℤ_[p]} (h : Tendsto g StageUltrafilter₃ (nhds a)) :
    (lim W Γ fun i => algebraMap ℤ_[p] _ (g i)) = algebraMap _ _ (padicIntHom p (OO W) a) := by
  simp only [IsScalarTower.algebraMap_apply ℤ_[p] W (StageRing W Γ _), lim_algebraMap]
  refine congrArg _ (sub_eq_zero.1 (UltraRing.eq_zero (A := UltraRing W) fun n => ?_))
  have d := Ideal.mem_span_singleton.1 (a.appr_spec n)
  have m : ultraLimitHom W ((fun i => algebraMap ℤ_[p] W (g i)) - (a.appr n : StageIndex₂ → W)) ∈ maximalIdeal _ ^ n := by
    rw [ultraLimitHom_mem_maximalIdeal_pow_iff]
    filter_upwards [h (Metric.closedBall_mem_nhds a (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-n : ℤ)))] with i hi
    simpa using map_dvd (algebraMap ℤ_[p] W) ((Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow (g i - a) n).1
      (mem_closedBall_iff_norm.1 hi))).add d)
  have m' : padicIntHom p (OO W) a - a.appr n ∈ maximalIdeal _ ^ n := by
    rw [IsCoef.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simpa using map_dvd (padicIntHom p (OO W)) d
  have := sub_mem m m'
  rwa [map_sub, map_natCast, sub_sub_sub_cancel_right] at this

theorem lim_push (φ : Γ →ₜ* Δ) (a : ∀ i : StageIndex₂, StageRing W Γ i.1) : (lim W Δ fun i => StageRing.push W i.1 φ (a i)) = push (OO W) φ (lim W Γ a) := by
  obtain ⟨μ, rfl⟩ := exists_red a
  simp only [StageRing.push_red, lim_red]
  refine Iwasawa.ext fun V => ?_
  let U := V.comap φ.toMonoidHom φ.continuous
  have := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  have key : ∀ {A : Type} [CommRing A] (μ : Iwasawa A Γ), proj V (push A φ μ) =
      ∑ q, .single (QuotientGroup.map U.toSubgroup V.toSubgroup φ.toMonoidHom le_rfl q) ((proj U μ).coeff q) := fun μ => by
    rw [proj_push φ U V fun _ h => h]
    conv_lhs => rw [show proj U μ = ∑ q, .single q ((proj U μ).coeff q) by ext; simp, map_sum]
    exact Finset.sum_congr rfl fun _ _ => MonoidAlgebra.mapDomain_single
  rw [proj_limitIwasawa _ _ (.of_forall fun i => key (μ i)), key]
  simp only [coeff_limitIwasawa]

theorem limitIwasawa_surjective : Function.Surjective (limitIwasawa W Γ) := fun y => by
  have sO : Function.Surjective (ultraLimitHom W) := fun a => by
    obtain ⟨a, rfl⟩ := UltraRing.mk_surjective a
    obtain ⟨a, rfl⟩ := UltraRing.mk_surjective.comp_left a
    exact ⟨fun i => a i.1 i.2, rfl⟩
  have : ∀ j, ∃ μ, ∀ l ≤ j, proj (pw Γ l) (limitIwasawa W Γ μ) = proj (pw Γ l) y := fun j => by
    obtain ⟨k, le⟩ := ((Set.finite_Iic j).eventually_all.2 fun l _ => eventually_powerSubgroup_le (pw Γ l)).exists
    choose a ha using fun q => sO ((proj (pw Γ k.1) y).coeff q)
    choose μ hμ using fun i => proj_surjective (pw Γ k.1) (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (a · i)))
    refine ⟨μ, fun l hl => ?_⟩
    simp only [← transition_proj (le l hl)]
    congr 1; ext q
    simp only [coeff_limitIwasawa, hμ]; exact ha q
  choose μ hμ using this
  have ev : ∀ j, ∀ᶠ i in StageUltrafilter₃, ∀ l ≤ j, ∀ g, (p : W) ^ j ∣ (proj (pw Γ l) ((μ j - μ l) i)).coeff g := fun j =>
    (Set.finite_Iic j).eventually_all.2 fun l hl => proj_limitIwasawa_eq_zero.1 (by rw [map_sub, map_sub, hμ j l hl, hμ l l le_rfl, sub_self]) j
  obtain ⟨J, big, hJ⟩ := diagonal StageUltrafilter₃.free ev
  refine ⟨fun i => μ (J i) i, Iwasawa.ext fun U => ?_⟩
  obtain ⟨k, le⟩ := (eventually_powerSubgroup_le U).exists
  simp only [← transition_proj le]
  congr 1
  rw [← hμ _ _ le_rfl, ← sub_eq_zero, ← map_sub, ← map_sub, proj_limitIwasawa_eq_zero]
  intro n
  filter_upwards [ev 0, big.eventually_ge_atTop n, big.eventually_ge_atTop k.1] with i a b c g
  exact (pow_dvd_pow _ b).trans (hJ i a _ c g)

variable (W Γ) in
theorem isLim : IsLim StageUltrafilter₃ (lim W Γ) := by
  refine ⟨fun y => let ⟨μ, e⟩ := limitIwasawa_surjective y; ⟨_, (lim_red W Γ μ).trans e⟩, StageUltrafilter₃.free, ?_⟩
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal (Iwasawa W Γ)))
  let c := (lim W Γ).comp (RingHom.pi fun i : StageIndex₂ => red W Γ i.1)
  have max : ∀ (O : Type) [CommRing O] [IsCoef p O],
      maximalIdeal (Iwasawa O Γ) = .span {(p : Iwasawa O Γ)} ⊔ .span (.range fun g => of O g - 1) := fun O _ _ => by
    simp [Iwasawa.maximalIdeal_eq, adicIdeal, augIdeal, IsCoef.maximalIdeal_eq (O := O), Ideal.map_span]
  have span : ∀ {R : Type} [CommRing R] (f : Iwasawa W Γ →+* R), Ideal.span (.range (f ∘ g)) = (maximalIdeal _).map f := fun f => by
    rw [Set.range_comp, ← Ideal.map_span, ← hg]
  have hc : Ideal.span (.range (c ∘ g)) = maximalIdeal _ := by
    have : ∀ g, c (of W g) = of _ g := fun g => (congrArg (lim W Γ) (funext fun _ => red_of g)).trans (lim_of tendsto_const_nhds)
    rw [span, max, max]
    simp [Ideal.map_sup, Ideal.map_span, ← Set.range_comp', this]
  refine ⟨r, fun k i => red W Γ i.1 (g k), hc, fun a => ⟨fun e n => ?_, fun h => ?_⟩⟩
  · obtain ⟨μ, rfl⟩ := exists_red a
    obtain ⟨U, hU⟩ := CyclicPatchedModules.isLetter_of (Λ := W) (G := Γ) n
    filter_upwards [(proj_limitIwasawa_eq_zero (μ := μ) (U := U)).1 (by rw [← lim_red, e, map_zero]) n] with i hi
    choose b hb using hi
    obtain ⟨ν, hν⟩ := proj_surjective U (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm b))
    have k : μ i - (p : W) ^ n • ν ∈ augIdeal W (U : Set Γ) := by
      rw [← ker_proj, RingHom.mem_ker, map_sub, map_smul, hν, sub_eq_zero]; ext q; exact hb q
    change _ ∈ Ideal.span (.range (red W Γ i.1 ∘ g)) ^ n
    rw [span, ← Ideal.map_pow]
    refine Ideal.mem_map_of_mem _ ((Submodule.sub_mem_iff_left _ ?_).1 (Ideal.span_le.2 ?_ k))
    · rw [Algebra.smul_def, map_pow, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ((max W).ge (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))) n)
    · rintro _ ⟨g, m, rfl⟩; simpa using hU 1 g m
  · classical
    refine IsHausdorff.haus' (I := maximalIdeal (Iwasawa (OO W) Γ)) _ fun n => SModEq.zero.2 ?_
    let u (i : StageIndex₂) : W := if a i ∈ Ideal.span (.range fun k => red W Γ i.1 (g k)) ^ n then 1 else 0
    have m := Ideal.mem_map_of_mem (lim W Γ) (mem_of_eval (C := Ideal.span (Set.range fun k (i : StageIndex₂) => red W Γ i.1 (g k)) ^ n)
      (a := (fun i : StageIndex₂ => algebraMap W (StageRing W Γ i.1) (u i)) * a) (Ideal.FG.pow (Submodule.fg_span (Set.finite_range _))) fun i => by
        rw [Ideal.map_pow, map_eval_span]; dsimp [u]; split_ifs <;> simp [*])
    rw [map_mul, lim_algebraMap, ultraLimitHom_congr (a := u) (b := 1) ((h n).mono fun _ k => if_pos k), map_one, map_one, one_mul,
      Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at m
    rw [smul_eq_mul, Ideal.mul_top, ← hc]; exact m

end ArtinAllFields.Pat
