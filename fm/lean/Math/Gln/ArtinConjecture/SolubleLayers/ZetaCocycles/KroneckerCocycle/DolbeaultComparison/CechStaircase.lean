import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.Atlas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open Matrix

variable {J Γ I : Type} [Fintype J] [DecidableEq J] [Group Γ] [MulAction Γ I] {ρ : Γ →* GL J ℂ} {A : Atlas ρ I} {d : ℕ} {o : Fin d ≃ J}
  {N : Submodule ℂ (Frac J)}

variable (A) in
theorem exists_partitions : ∃ (ι : Type) (_ : Fintype ι) (π : I × Option ι → I) (σ : ℕ → I × Option ι → SmoothFunctionRing (J → ℂ)), (∀ x, π (x, none) = x) ∧
    (∀ (γ : Γ) y, π (Prod.map (γ • ·) id y) = γ • π y) ∧ (∀ γ n x k, act (ρ γ) (σ n (x, k)) = σ n (γ • x, k)) ∧
    (∀ n y, tsupport (σ n y) ⊆ A.U (π y)) ∧ (∀ n y, ∀ a ∈ A.L, ∀ z, σ n y (z - a) = σ n y z) ∧
    (∀ n x k, σ n (x, k) 0 = if k = none then 1 else 0) ∧ ∀ x, ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ off A.Z δ, ∑ k, σ n (x, k) z = 1 := by
  obtain ⟨g, hg⟩ := exists_frame A.free
  obtain ⟨s, cov⟩ := IsAff.finite_subcover A.aff
  have := (lat A).discrete
  have df : ∀ {U}, Periodic A.L U → IsOpen U → Periodic A.L (U \ A.L) ∧ IsOpen (U \ A.L) := fun p o =>
    ⟨fun a ha z hz => ⟨p a ha z hz.1, mt (A.L.sub_mem_iff_left ha).1 hz.2⟩, o.sdiff isClosed_lat⟩
  choose σ sub pr one using fun (n : ℕ) x => exists_partition (lat A) (ι := Option (Option s))
    (·.elim (thickening (1 / (n + 1)) A.Z \ A.L) (·.elim (A.U x) (A.U · \ A.L))) (by
      rintro (_ | _ | i)
      exacts [df (fun a ha z hz => let ⟨x, m, l⟩ := mem_thickening_iff.1 hz; mem_thickening_iff.2 ⟨_, per_Z A a ha x m, by rwa [dist_sub_right]⟩)
        isOpen_thickening, ⟨per_U A x, (A.aff x).isOpen⟩, df (per_U A i) (A.aff i).isOpen]) fun z => by
      by_cases a : z ∈ A.L
      · exact ⟨some none, ((per_U A x).iff a z).1 (by simp [A.U_zero])⟩
      by_cases b : z ∈ A.Z
      · exact ⟨none, self_subset_thickening (by positivity) _ b, a⟩
      · obtain ⟨i, m, h⟩ := mem_iUnion₂.1 ((cov.trans A.cover).ge b); exact ⟨some (some ⟨i, m⟩), h, a⟩
  have z1 : ∀ n x, σ n x none 0 = 0 := fun n x => by_contra fun h => (sub n x none (subset_closure h)).2 A.L.zero_mem
  have z2 : ∀ n x i, σ n x (some (some i)) 0 = 0 := fun n x i => by_contra fun h => (sub n x (some (some i)) (subset_closure h)).2 A.L.zero_mem
  refine ⟨s, inferInstance, fun y => y.2.elim y.1 (g y.1 • ·.1), fun n y => act (ρ (g y.1)) (σ n ((g y.1)⁻¹ • y.1) (some y.2)), fun _ => rfl,
    by rintro γ ⟨x, _ | i⟩ <;> simp [hg, mul_smul], fun γ n x k => by ext; simp [act_apply, hg, mul_smul], fun n ⟨x, k⟩ z hz => ?_,
    fun n y a ha z => ?_, fun n x k => ?_, fun x δ p => ?_⟩
  · have := sub _ _ _ (tsupport_comp_subset_preimage (σ n ((g x)⁻¹ • x) (some k)) (f := ((ρ (g x))⁻¹.val *ᵥ ·)) (by fun_prop) hz)
    cases k; exacts [by simpa using A.U_smul (g x) _ _ this, by simpa using A.U_smul (g x) _ _ this.1]
  · simp only [act_apply, mulVec_sub, ← map_inv, pr _ _ _ _ (A.L_smul _ a ha)]
  · have := one n ((g x)⁻¹ • x) 0
    simp [z1, z2] at this
    cases k <;> simp [act_apply, this, z2]
  obtain ⟨η, q, h⟩ := off_smul A (g x) p
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q] with n l z hz
  rw [← one n ((g x)⁻¹ • x) ((ρ (g x))⁻¹.val *ᵥ z), eq_comm, Fintype.sum_option]
  exact add_eq_right.2 (by_contra fun k => let ⟨y, m, k⟩ := mem_thickening_iff.1 (sub n _ none (subset_closure k)).1; by linarith [h z hz y m])

theorem exists_cutOffTotalCocycle_cech (hd : d ≠ 0) {c} (hc : IsHolCocycle A o N c) : ∃ z, IsCutOffTotalCocycle A o N (fun v α => c (.ofFn v) α 0) z := by
  classical
  obtain ⟨ι, _, π, σ, π0, πs, σs, sub, pr, σ0, one⟩ := exists_partitions A
  have hol := fun α h => (hc.hol α h).map π
  choose f hf using fun n => choice N (fun α => Near (σ n) d fun s => c (s.map π) α)
    (fun _ _ _ _ a b s e z m => by simp only [map_add]; exact (a s e z m).add (b s e z m))
    (fun r _ _ a s e z m => by simp only [_root_.map_smul]; exact (a s e z m).const_smul r) fun α h => (hol α h).exists_near (sub n)
  have val := fun n α h s e z m => (hf n α h s e z m).eq_of_nhds
  have su : ∀ {n s z}, z ∈ supp (σ n) s → z ∈ meet A.U (s.map π) := fun m => List.forall_mem_map.2 fun y h => sub _ y (m y h)
  have cl : ∀ α ∈ N, ∀ l : List (I ⊕ (J → ℂ)), l.length = d + 1 → ∀ δ > 0, ∀ᶠ n in atTop, koszulCoboundary₂ (tot db) (stair (σ n) d (f n α)) l ∈ van (off A.Z δ) :=
    fun α h l e δ p => ((l.finite_toSet.preimage Sum.inl_injective.injOn).eventually_all.2 fun x _ => one x δ p).mono fun n k =>
      stair_closed (isOpen_off (closed_Z A)) (by simp) ((hol α h).near_hol (sub n) (hf n α h)) ((hol α h).near_cl (sub n) (hf n α h)) (by simpa using k) e
  refine ⟨fun n l => staircaseLinearMap d l (σ n) ∘ₗ f n, fun n l e => ?_, fun α h n l => ?_, cl, fun α h γ n l => ?_, fun α h v => .of_forall fun n => ?_,
    fun α h i δ p s => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd
    exact LinearMap.ext fun _ => stair_none e
  · let O := meet fun y => Function.support (σ n y)
    have pO : ∀ s, ∀ a ∈ A.L, ∀ F, ind (O s) (sh a F) = sh a (ind (O s) F) := fun s a ha =>
      ind_sh ((periodic_meet (fun y a ha z => by simp [pr n y a ha]) s).iff ha)
    have z : ∀ {U : Set (J → ℂ)} {F}, ind U F = 0 ↔ ∀ z ∈ U, F z = 0 := by intros; rw [funext_iff]; simp
    have fin : ∀ F, F ∈ (good (per A) sh).comap (ind (O []) ∘ₗ toFn) → F ∈ good (per A) tr := fun F =>
      good_quot (t := sh) (x := F) (ind (O []) ∘ₗ toFn) .id (fun F h => SmoothFunctionRing.ext fun x => (z (U := O [])).1 h x nofun) fun a ha F => ⟨tr a F, pO _ a ha F, rfl⟩
    have st := stair_mem (σ := σ n) (c := f n α) (n := d) (l := l) (fun s => (good (per A) sh).comap (ind (O s) ∘ₗ toFn))
    rw [LinearMap.comp_apply, staircaseLinearMap_apply]
    refine fin _ (st (fun s v F => ?_) (fun y s F => ?_) fun s e => ?_)
    · exact good_quot (ind (O s) ∘ₗ toFn) (ind (O s) ∘ₗ toFn ∘ₗ db v)
        (fun F h => z.2 (wd_van (isOpen_meet (fun y => (σ n y).cont.isOpen_support) s) v F (z.1 h)))
        fun a ha F => ⟨tr a F, pO _ a ha F, by simp only [LinearMap.comp_apply, ← tr_wd]; exact pO _ a ha (db v F)⟩
    · exact good_quot (ind (O (s ++ [y])) ∘ₗ toFn) (ind (O s) ∘ₗ toFn ∘ₗ LinearMap.mulLeft ℂ (σ n y))
        (fun F h => z.2 fun x m => mul_eq_zero.2 (or_iff_not_imp_left.2 fun k => z.1 h x (List.forall_mem_append.2 ⟨m, List.forall_mem_singleton.2 k⟩)))
        fun a ha F => ⟨tr a F, pO _ a ha F, .trans (congrArg (ind (O s)) (by ext; simp [pr n y a ha])) (pO _ a ha _)⟩
    have pU := fun a (ha : a ∈ A.L) => ind_sh ((periodic_meet (per_U A) (s.map π)).iff ha)
    have os : O s ⊆ supp (σ n) s := fun _ m y h => subset_closure (m y h)
    rw [Submodule.mem_comap, show (ind (O s) ∘ₗ toFn) (f n α s) = ind (O s) (c (s.map π) α) from indicator_congr fun x m => val n α h s e x (os m)]
    exact good_quot (t := sh) (ind (meet A.U (s.map π))) _ (fun F h => z.2 fun x m => z.1 h x (su (os m))) (fun a ha F => ⟨sh a F, pU a ha F, pO _ a ha F⟩)
      ⟨hc.uni α h _ (by simpa), fun ν k => (ind_nil fun F => by
        simp only [cv, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, _root_.map_smul]
        exact Finset.sum_congr rfl fun a m => by rw [pU a (A.kill_mem ν k a m)]).2 (hc.kill α h _ (by simpa) ν k)⟩
  · refine .trans (SmoothFunctionRing.ext fun z => ?_) (stair_map (c := f n α) (c' := fun s => act (ρ γ) (f n α (s.map (Prod.map (γ⁻¹ • ·) id)))) (act (ρ γ)) (γ • ·) _
      (act_dbar _) (σs γ n) fun s => by simp [Function.comp_def, Prod.map]).symm
    refine stair_congr isOpen_univ (fun s e z _ m => ?_) trivial
    have m' : (ρ γ)⁻¹.val *ᵥ z ∈ supp (σ n) (s.map (Prod.map (γ⁻¹ • ·) id)) := List.forall_mem_map.2 fun y k =>
      tsupport_comp_subset_preimage _ (f := ((ρ γ)⁻¹.val *ᵥ ·)) (by fun_prop)
        (show z ∈ tsupport (act (ρ γ) (σ n (γ⁻¹ • y.1, y.2))) by simpa [σs] using m y k)
    rw [val n _ (hc.stable γ α h) s e z m, act_apply, val n α h _ (by simpa) _ m']
    simpa [Function.comp_def, πs] using hc.smul α h _ (by simpa) γ _ (su m')
  · rw [LinearMap.comp_apply, staircaseLinearMap_apply, stair_head, Fintype.sum_eq_single (fun _ : Fin d => (none : Option ι)) fun k ne =>
      let ⟨i, e⟩ := Function.ne_iff.1 ne; by rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [σ0, e]), mul_zero],
      val n α h _ (by simp) 0 (List.forall_mem_ofFn_iff.2 fun i => subset_closure (by simp [σ0]))]
    simp [σ0, Function.comp_def, π0]
  have ft : ∀ n z, koszulCoboundary₂ (tot db) (stair (σ n) d (f n α)) (.inl i :: (List.ofFn (bs o)).map .inr) z =
      (-1) ^ d * res (bs o) (fun k => σ n (i, k)) (fun s => c (s.map fun k => π (i, k)) α) z := fun n z =>
    (foot_eq _ ((hol α h).near_hol (sub n) (hf n α h) · · z)).trans (congrArg _ (res_congr fun s e m => by
      rw [val n α h _ (by simpa) z (List.forall_mem_map.2 m)]; simp [Function.comp_def]))
  filter_upwards [one i δ p] with n on x hx
  obtain ⟨η, pol, q, l⟩ := (Eventually.and (hc.polar α h x hx _ fun k => π (i, k)) (Ioo_mem_nhdsGT p)).exists
  obtain ⟨m, om, c0⟩ := ((one i η q).and (cl α h (.inl i :: (List.ofFn (bs o)).map .inr) (by simp) η q)).exists
  obtain ⟨τ, hτ, -⟩ := exists_isInv o q x 0
  obtain ⟨g, hg, e⟩ := ((hc.hol α h).map fun k => π (i, k)).res_sub (isOpen_ann (x := x) (δ := δ)) (fun k => sub n (i, k)) (fun k => sub m (i, k))
    (fun z hz => on z (s.off p le_rfl hx hz.1 (not_le.1 hz.2))) (fun z hz => om z (s.off p l.le hx hz.1 (l.trans (not_le.1 hz.2)))) (bs o)
  have := triv_grow q l.le (pol _ (fun k => sub m (i, k)) (fun z hz => om z (s.off p l.le hx (lt_trans hz.1 (by linarith)) (not_le.1 hz.2))) τ (hτ η le_rfl))
    fun z a b => by
      have h1 := (ft m z).symm.trans (c0 z (s.off p l.le hx a b))
      have h2 := (tame_poly (fracs_le A (Λ := ⊤) (subset_univ _) (hc.le h)).1.1 x).van isOpen_ann
        ((hτ (max η (2 / 3 * dist z x)) le_sup_left).van o (lt_max_of_lt_left q)) z
        ⟨mem_ball.2 (by linarith [le_max_right η (2 / 3 * dist z x)]), not_le.2 (max_lt b (by linarith))⟩
      simpa [h2] using h1
  refine ⟨τ, hτ δ l.le, triv_congr (Submodule.smul_mem _ ((-1) ^ d) (add_mem this (show ⇑g ∈ _ from ⟨g, hg, fun _ _ => rfl⟩))) fun z _ => ?_⟩
  simp only [toFn_apply, SmoothFunctionRing.sub_apply, LinearMap.comp_apply, staircaseLinearMap_apply, ft]
  simp [← e]; ring

end ArtinSoluble.Z.K.DolbeaultComparison
