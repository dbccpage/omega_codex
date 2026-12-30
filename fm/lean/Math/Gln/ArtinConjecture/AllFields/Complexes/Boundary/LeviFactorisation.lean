import Gln.ArtinConjecture.AllFields.Complexes.Boundary.ParabolicPushforward
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd
open Matrix Module Ch ArtinAllFields.Cx Lc Md Topology
open Kron (IsTest IsDist)
open Zeta (lat inc Hyp)
variable {p n g : ℕ} [Fact p.Prime] [NeZero n] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {Ψ : ParabolicCoefficientSystem n K R b W} {c c' : Ker (n + 1) (n + 1) K R} {la : (Af K)ˣ → R}
  {s : List (SubspaceFlagVertex K (n + 1))} {r t : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1))}
  {a x : GA K (n + 1)} {m : LA n K}

namespace Md

theorem shares_nil {F : CoordSubspace K (n + 1)} : Shares ([] : List (SubspaceFlagVertex K (n + 1))) F := by simp [Shares]

theorem tw_mul (m m' : LA n K) : tw R X b (m * m') = tw R X b m * tw R X b m' := by
  cases b <;> simp [tw, mul_pow, mul_div_mul_comm]

theorem tw_eq_one (h₁ : eps p .univ R (X.cls m.1) = 1) (h₂ : eps p .univ R (X.cls m.2) = 1) : tw R X b m = 1 := by simp [tw, h₁, h₂]

theorem tw_emb (γ : GeneralLinearOver K n) (δ : GeneralLinearOver K 1) : tw R X b (X.emb γ, X.emb δ)⁻¹ = 1 := by
  have (x : Kˣ) : eps p (.univ : Set (Pl K)) R (princ x) = 1 := by simpa [eps] using eps_princ (p := p) (R := R) .univ x
  apply tw_eq_one <;> simp [X.cls_emb, this]

theorem tens_left {U U'} {π : Submodule R (GA K n → W)} {π'} {k} (h : k ∈ tens (coef S U π) (coef S U' π')) (t : LA n K) :
    (fun m => k (t * m)) ∈ tens (coef S U π) (coef S U' π') := by
  refine (Submodule.span_le (p := (tens _ _).comap (LinearMap.funLeft R W (t * ·)))).2 ?_ h
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact Submodule.subset_span ⟨_, coef_translate hf t.1, _, coef_translate hg t.2, rfl⟩

theorem tens_cut (le : S ⊆ S') {π : Submodule R (GA K n → W)} {π'} {k} (h : k ∈ tens (coef S (cong p K _) π) (coef S (cong p K _) π')) (t : LA n K) :
    {m : LA n K | t.1⁻¹ * m.1 ∈ lat p n S' ∧ t.2⁻¹ * m.2 ∈ lat p 1 S'}.indicator k ∈ tens (coef S (cong p K _) π) (coef S (cong p K _) π') := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, hf, g, hg, rfl⟩ := h
    exact Submodule.subset_span ⟨_, onLat_mem_coef le hf t.1, _, onLat_mem_coef le hg t.2, by ext m; simp [onLat_apply, Set.indicator_apply, ite_and]⟩
  | zero => simp
  | add _ _ _ _ h k => rw [Set.indicator_add']; exact add_mem h k
  | smul r _ _ h => rw [Pi.smul_def, Set.indicator_const_smul]; exact Submodule.smul_mem _ r h

variable {𝒮 : Submodule R (LA n K → W)} {f : GA K (n + 1) → W} {k : LA n K → W}

theorem infl_mem (h : k ∈ 𝒮) (x) : infl X S' b k x ∈ midCoef X S' b 𝒮 := Submodule.subset_span ⟨k, h, x, rfl⟩

theorem mid_ind {M : Type} [AddCommGroup M] [Module R M] (h : f ∈ midCoef X S' b 𝒮) (L : (GA K (n + 1) → W) → M) (lin : LinOn (midCoef X S' b 𝒮) L)
    {V : Submodule R M} (gen : ∀ k ∈ 𝒮, ∀ x, L (infl X S' b k x) ∈ V) : L f ∈ V := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨k, h, x, rfl⟩ := h; exact gen k h x
  | zero => simp [lin.zero]
  | add _ _ m m' h k => rw [lin.add _ m _ m']; exact add_mem h k
  | smul r _ m h => rw [lin.smul r _ m]; exact V.smul_mem r h

theorem mid_nil : (mid X S' b 𝒮 A).sub [] = midCoef X S' b 𝒮 := if_pos shares_nil

theorem mem_mid : f ∈ (mid X S' b 𝒮 A).sub s ↔ f = 0 ∨ Shares s (endSub n K b) ∧ f ∈ midCoef X S' b 𝒮 := by
  rw [mid_sub]; split_ifs with k <;> simp +contextual [k]

theorem onLat_add (f g : GA K (n + 1) → W) : onLat p S' x (f + g) = onLat p S' x f + onLat p S' x g := Set.indicator_add' ..
theorem onLat_smul (r : R) (f : GA K (n + 1) → W) : onLat p S' x (r • f) = r • onLat p S' x f := Set.indicator_const_smul ..

theorem exists_inv {G : Type} [Group G] (Q : Subgroup G) (D : G → Prop) (f : G → W) (h : ∀ t ∈ Q, ∀ a, D a → D (t * a) → f (t * a) = f a) :
    ∃ F : G → W, (∀ a, ∀ t ∈ Q, D (t * a) → F a = f (t * a)) ∧ (∀ a, (¬ ∃ t ∈ Q, D (t * a)) → F a = 0) ∧ ∀ t ∈ Q, ∀ a, F (t * a) = F a := by
  have (a : G) : ∃ w, (∀ t ∈ Q, D (t * a) → w = f (t * a)) ∧ ((¬ ∃ t ∈ Q, D (t * a)) → w = 0) := by
    by_cases ex : ∃ t ∈ Q, D (t * a)
    · obtain ⟨u, hu, d⟩ := id ex
      exact ⟨f (u * a), fun t ht k => by simpa [mul_assoc, d] using h _ (mul_mem hu (inv_mem ht)) _ k, (absurd ex ·)⟩
    · exact ⟨0, fun t ht k => (ex ⟨t, ht, k⟩).elim, fun _ => rfl⟩
  choose F h1 h2 using this
  refine ⟨F, h1, h2, fun t ht a => ?_⟩
  by_cases ex : ∃ u ∈ Q, D (u * (t * a))
  · obtain ⟨u, hu, d⟩ := ex
    rw [h1 _ u hu d, h1 a _ (mul_mem hu ht) (by rwa [mul_assoc]), mul_assoc]
  · rw [h2 _ ex, h2 a fun ⟨u, hu, d⟩ => ex ⟨_, mul_mem hu (inv_mem ht), by simpa [mul_assoc]⟩]

theorem infl_ext (lev : IsLev p S') (un : IsUnr p S' k) (sm : ∀ᶠ t in 𝓝 1, ∀ m, k (t * m) = k m) (x) :
    ∃ F ∈ coef S' (cong p K _) (⊤ : Submodule R _), infl X S' b k x = fun a => if part S' a ∈ adelicParabolic₂ n X b then F a else 0 := by
  obtain ⟨q, q0, sm⟩ := ((hasBasis_cong (K := K) (N := n)).prod_nhds (hasBasis_cong (K := K) (N := 1))).eventually_iff.1 sm
  obtain ⟨Q, Q0, hQ⟩ := hasBasis_cong.mem_iff.1 (Filter.inter_mem (eventually_lat (p := p) (S' := S') x)
    (Filter.inter_mem (hasBasis_cong.mem_of_mem q0.1) (hasBasis_cong.mem_of_mem q0.2)))
  obtain ⟨F, h1, h2, h3⟩ := exists_inv (cong Q K _) (part S' · ∈ adelicParabolic₂ n X b) (infl X S' b k x) fun t ht a d d' => by
    by_cases l : x⁻¹ * a ∈ lat p _ S'
    swap
    · rw [infl_off l, infl_off (mt ((hQ ht).1 a).1 l)]
    rw [map_mul, mul_mem_cancel_right d] at d'
    obtain ⟨w, u, e⟩ := d'
    obtain ⟨m, o⟩ := (exists_over lev).2 d
    have hu := hQ (part_mem_cong S' ht)
    rw [e] at hu
    refine (congrArg _ ?_).trans ((infl_right (a := part S' t * a) (mem_lat.1 (mul_mem (inv_mem l) (((hQ ht).1 a).2 l)))).trans ?_)
    · apply eq_of_parts S' <;> simp [part_part, mul_assoc]
    rw [e, infl_eq un (over_left w u o), infl_eq un o, if_pos l, if_pos ((hu.1 a).2 l)]
    exact sm ⟨(of_cell_mem_cong hu.2.1).1, (of_cell_mem_cong hu.2.2).2⟩ m
  refine ⟨F, ⟨fun _ => trivial, fun u hu a => ?_, hasBasis_cong.eventually_iff.2 ⟨Q, Q0, h3⟩,
    _, (isCompact_cong (p := p)).image (continuous_const_mul (part S'ᶜ x)), fun a ha => ?_⟩, funext fun a => ?_⟩
  · by_cases ex : ∃ t ∈ cong Q K _, part S' (t * a) ∈ adelicParabolic₂ n X b
    · obtain ⟨t, ht, d⟩ := ex
      rw [h1 a t ht d, h1 _ t ht (by simpa [part_part] using d), ← mul_assoc, infl_right hu]
    · rw [h2 a ex, h2 _ (by simpa [part_part] using ex)]
  · refine by_cases (fun ⟨t, ht, d⟩ => ?_) (h2 a)
    rw [h1 a t ht d, infl_off fun l => ha ⟨_, mem_lat.1 (((hQ ht).1 a).1 l), by simp⟩]
  · split_ifs with d
    · rw [h1 a 1 (one_mem _) (by rwa [one_mul]), one_mul]
    · exact infl_of_not (mt (exists_over lev).1 d)

theorem count_eq {T : Finset (GA K (n + 1) ⧸ lat p _ S')} (h : ∀ a : GA K (n + 1), ↑a ∉ T → f a = 0) (m) : count R X S' b f m =
    (tw R X b m).val • ∑ L ∈ T with ∃ w, (X.cell b w m : GA K (n + 1) ⧸ lat p _ S') = L, f (mix S' (levi m, L.out)) :=
  congrArg _ <| finsum_cond_eq_sum_of_cond_iff _ fun {L} ne => by
    have := not_imp_comm.1 (h _) ne
    rw [mk_mix, QuotientGroup.out_eq'] at this
    simp [this]

theorem mid_lattices (h : f ∈ midCoef X S' b 𝒮) : ∃ T : Finset (GA K (n + 1) ⧸ lat p _ S'), ∀ a : GA K (n + 1), ↑a ∉ T → f a = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨k, -, x, rfl⟩ := h; exact ⟨{(x : GA K (n + 1) ⧸ _)}, fun a h => infl_off fun l => h (by simp [QuotientGroup.eq.2 l])⟩
  | zero => simp
  | add _ _ _ _ h k => obtain ⟨T, h⟩ := h; obtain ⟨T', k⟩ := k; exact ⟨T ∪ T', by simp +contextual [h, k]⟩
  | smul r _ _ h => exact h.imp fun T h => by simp +contextual [h]

theorem count_lin : LinOn (midCoef X S' b 𝒮) (count R X S' b) := by
  refine ⟨fun f h g k => ?_, fun r f h => ?_⟩ <;> obtain ⟨T, h⟩ := mid_lattices h <;> funext m
  · obtain ⟨T', k⟩ := mid_lattices k
    rw [Pi.add_apply, count_eq (T := T ∪ T'), count_eq (T := T ∪ T'), count_eq (T := T ∪ T')] <;> simp +contextual [h, k, Finset.sum_add_distrib]
  · rw [Pi.smul_apply, count_eq h, count_eq (T := T) (by simp +contextual [h]), smul_comm r, Finset.smul_sum (r := r)]; rfl

theorem midCap_of_not (h : ¬ ∃ m, Over X S' b a m) : midCap R X S S' b s f a = 0 := infl_of_not h

end Md

variable (b) {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} (h : Ok H χ S') {k : LA n K → H.W} {f : GA K (n + 1) → H.W}

theorem Md.mcoef_left (m : k ∈ middleCoefficients b H χ) (t : LA n K) : (fun m => k (t * m)) ∈ middleCoefficients b H χ := by
  rw [mem_mcoef] at m ⊢
  convert Submodule.smul_mem (lcoef H χ) (tw R X b t)⁻¹.val (tens_left m t) using 1
  ext; simp [tw_mul, smul_smul]

namespace Ok
include h

theorem unr (m : k ∈ middleCoefficients b H χ) : IsUnr p S' k := fun u hu a => by
  have := ((End.mem_leviSpan h.step.toIsChar).1 ((mem_mcoef b H χ).1 m)).inv (Blk.pm S'ᶜ u) ⟨part_mem_cong _ hu.1, part_mem_cong _ hu.2⟩ a
  rw [show Blk.pm Sᶜ (Blk.pm S'ᶜ u) = Blk.pm S'ᶜ u by simp only [Blk.partPair_apply, part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 h.le)], tw_mul,
    tw_eq_one (m := Blk.pm S'ᶜ u), mul_one] at this
  · exact (Units.isUnit _).smul_left_cancel.1 this
  all_goals simp only [Blk.partPair_apply, cls_part]
  exacts [eps_unit _ _ h.lev.wild (isSUnit_cls X _ hu.1), eps_unit _ _ h.lev.wild (isSUnit_cls X _ hu.2)]

theorem smooth (m : k ∈ middleCoefficients b H χ) : ∀ᶠ t in 𝓝 1, ∀ m, k (t * m) = k m := by
  have e (N : ℕ) : ∀ᶠ a : GA K N in 𝓝 1, eps p .univ R (X.cls a) = 1 := by
    simpa using ((eps_smooth .univ h.step.nil X.totallyComplex).comp_continuous (continuous_cls (N := N) X)).eventually_eq 1
  filter_upwards [((End.mem_leviSpan h.step.toIsChar).1 ((mem_mcoef b H χ).1 m)).smooth, (e n).prod_nhds (e 1)] with t k e a
  simpa only [tw_mul, tw_eq_one e.1 e.2, one_mul, (Units.isUnit _).smul_left_cancel] using k a

theorem mid_left (m : f ∈ midCoef X S' b (middleCoefficients b H χ)) (hx : x ∈ adelicParabolic₂ n X b) : (fun a => f (x * a)) ∈ midCoef X S' b (middleCoefficients b H χ) := by
  obtain ⟨w, t, rfl⟩ := hx
  refine mid_ind m (fun f a => f (X.cell b w t * a)) ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩ fun k hk x => ?_
  rw [infl_left (h.unr b hk)]; exact infl_mem (mcoef_left b hk t) _

theorem endCocycle : (EndSystem b H χ).IsCocycle (X.leviSys S H.π χ H.𝓘) (fun γ => (split b γ.1).2) (leviVertex₂ b) (deg K * n) (X.endCap S b (X.cellTr n R S b)) :=
  h.step.isCocycle (Side.isCellTrace h.step.lev).cocycle

theorem valid : (MiddleSystem₂ b H χ S').Valid ∧ (LeviSystem H χ).Valid := by
  refine ⟨{ (h.step.shapiro b).1 with sub_anti := ?_, null_anti := ?_, sub_act := ?_, null_act := ?_ },
    { h.step.kunneth.1 with sub_anti := fun _ _ _ _ => le_rfl, sub_act := fun γ _ k m => tens_left m _ }⟩
  · exact fun t s _ le f m => mem_mid.2 ((mem_mid.1 m).imp_right (And.imp_left fun sh v k => sh v (le k)))
  · exact fun t s _ le f z a ⟨m, o, al⟩ => z a ⟨m, o, fun F sh => al F (shares_sub sh le)⟩
  · refine fun γ s f m => mem_mid.2 ((mem_mid.1 m).imp (by rintro rfl; rfl) (And.imp (fun sh => ?_) (h.mid_left b · (inv_mem (emb_mem γ)))))
    exact List.forall_mem_map.2 fun v m => ⟨_, sh v m, γ.2⟩
  · refine fun γ s f z a ⟨m, o, al⟩ => z _ ⟨_, over_act γ o, BorelIwasawa.inv_mul_mem_support_of_smul X ?_⟩
    rw [List.map_map] at al ⊢
    convert al using 3
    exact funext fun v => (congrArg Prod.fst ((h.endCocycle b).act γ v)).symm

theorem isSupp (𝓘) : X.IsSupp S' (X.allow S 𝓘) := fun I m I' sp => X.isSupp_allow h.step.lev I m I' fun v k => sp v (h.le k)

theorem isPar_end : IsPar X S' (X.allow S (Cx.step n H.𝓘 {b})) (EndSystem b H χ) := by
  refine ⟨h.lev, h.step.nil, h.isSupp _, End.valid_par, rfl, rfl, fun s => by rw [End.parSys_sub shares_nil]; rfl, fun _ _ _ _ _ => .rfl, ?_, ?_, ⊤, le_top, ?_⟩ <;>
    simp only [EndMap.mem_parSub shares_nil] <;> rintro f ⟨m, z⟩
  · refine fun t ht => ⟨coef_translate m t, fun a al => z _ (al.imp_right (.imp_right fun al => X.isSupp_allow h.step.lev _ al _ fun v hv => ?_))⟩
    rw [X.pos_stable (y := t.val) (a₁ := a) (a₂ := t * a) (F := (endSub n K b, endSub n K b)) (fun v _ i j _ => ?_)
      (fun v _ => val_mem_tri.2 ht v trivial) h.step.lev hv]
    · simp
    rw [Matrix.mul_assoc, ← Units.val_mul, Units.inv_mul]; simp [one_apply, Fin.val_inj]
  · exact fun x => ⟨onLat_mem_coef h.le m x, fun a al => by simp [onLat_apply, z a al]⟩
  · rw [BorelIwasawa.coef_enlarge h.le (isLv_congruence_group (p := p))] at m
    exact ⟨f, coef_mono le_rfl le_top m, by simp⟩

theorem mem_alive_iff_of_over₂ (ne : s ≠ []) (sh : Shares s (endSub n K b)) (o : Over X S' b a m) :
    a ∈ X.alive (X.allow S (Cx.step n H.𝓘 {b})) s ↔ m.1 ∈ X.alive (X.allow S H.𝓘) (s.map fun v => (leviVertex₂ b v).1) := by
  obtain ⟨w, u, -, rfl⟩ := o
  rw [← X.end_flag_iff_mem_alive_leviVx h.step.lev h.step.proper (Set.mem_singleton b) ne sh w m]
  exact forall₂_congr fun F _ => End.keeps_tri (fun v hv => by simpa [h.le hv] using blockTriangular_one) _ F _

theorem isPar_mid : IsPar X S' (X.allow S (Cx.step n H.𝓘 {b})) (MiddleSystem₂ b H χ S') := by
  have ex (f) (m : f ∈ midCoef X S' b (middleCoefficients b H χ)) :
      ∃ F ∈ coef S' (cong p K _) (⊤ : Submodule R _), f = fun a => if part S' a ∈ adelicParabolic₂ n X b then F a else 0 := by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨k, m, x, rfl⟩ := m; exact infl_ext h.lev (h.unr b m) (h.smooth b m) x
    | zero => exact ⟨0, zero_mem _, by ext; simp⟩
    | add _ _ _ _ e e' => obtain ⟨F, m, rfl⟩ := e; obtain ⟨F', m', rfl⟩ := e'; exact ⟨_, add_mem m m', by ext; simp [ite_add_zero]⟩
    | smul r _ _ e => obtain ⟨F, m, rfl⟩ := e; exact ⟨_, Submodule.smul_mem _ r m, by ext; simp⟩
  refine ⟨h.lev, h.step.nil, h.isSupp _, (h.valid b).1, rfl, rfl, ?_, ?_, ?_, ?_, _, le_rfl, ?_⟩ <;> rw [mid_nil]
  · exact fun _ => rfl
  · refine fun s ne sh f m => ⟨fun z a al => ?_, fun z a ⟨m, o, al⟩ => z a ((h.mem_alive_iff_of_over₂ b ne sh o).2 al)⟩
    by_cases o : ∃ m, Over X S' b a m
    · exact z a (o.imp fun m o => ⟨o, (h.mem_alive_iff_of_over₂ b ne sh o).1 al⟩)
    · obtain ⟨F, -, rfl⟩ := ex f m
      exact if_neg (mt (exists_over h.lev).2 o)
  · exact fun f m t => h.mid_left b m
  · refine fun f m x => mid_ind m (onLat p S' x) ⟨fun _ _ _ _ => onLat_add _ _, fun r _ _ => onLat_smul r _⟩ fun k hk y => ?_
    rw [onLat_infl]; split_ifs; exacts [infl_mem hk y, zero_mem _]
  · exact ex

theorem isMap : (MiddleSystem₂ b H χ S').IsMap (LeviSystem H χ) (fun γ => (split b γ.1).2) (leviVertex₂ b) (count R X S' b) := by
  have mem {s f} (m : f ∈ (MiddleSystem₂ b H χ S').sub s) : f ∈ midCoef X S' b (middleCoefficients b H χ) := (mem_mid.1 m).elim (· ▸ zero_mem _) And.right
  refine ⟨(h.endCocycle b).act, fun s _ => ⟨fun f m g k => count_lin.add f (mem m) g (mem k), fun r f m => count_lin.smul r f (mem m)⟩,
    fun γ s _ f m => ?_, fun s _ f m => mid_ind (mem m) _ count_lin fun k hk x => ?_, fun s _ f _ z m al => ?_⟩
  · obtain ⟨w, e⟩ := emb_eq_cell X γ
    have one := tw_emb (R := R) (X := X) (b := b) (split b γ.1).2.1 (split b γ.1).2.2
    obtain ⟨w', e'⟩ := cell_inv X b w (X.emb (split b γ.1).2.1, X.emb (split b γ.1).2.2)
    simp only [MiddleSystem₂, LeviSystem, mid, Bd.lev, e, e']
    generalize (X.emb (split b γ.1).2.1, X.emb (split b γ.1).2.2)⁻¹ = t at one
    refine funext fun y => sub_eq_zero.1 (mid_ind (V := ⊥) (mem m) (fun f => count R X S' b (fun a => f (X.cell b w' t * a)) y - count R X S' b f (t * y))
      ⟨fun f m g k => ?_, fun r f m => ?_⟩ fun k hk x => sub_eq_zero.2 ?_)
    · rw [sub_add_sub_comm]
      exact congrArg₂ (· y - · (t * y)) (count_lin.add _ (h.mid_left b m cell_mem) _ (h.mid_left b k cell_mem)) (count_lin.add f m g k)
    · rw [smul_sub]
      exact congrArg₂ (· y - · (t * y)) (count_lin.smul r _ (h.mid_left b m cell_mem)) (count_lin.smul r f m)
    rw [infl_left (h.unr b hk), count_infl (h.unr b hk), count_infl (h.unr b (mcoef_left b hk t)), tw_mul, one, one_mul]
    refine if_congr ?_ rfl rfl
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
    refine ⟨fun ⟨z, l⟩ => by rw [Blk.cell_mul] at l; exact ⟨_, l⟩, fun ⟨z, l⟩ => ?_⟩
    obtain ⟨u, e⟩ := cell_inv X b w' t
    rw [← mul_inv_cancel_left (X.cell b w' t) (X.cell b z _), e, Blk.cell_mul, inv_mul_cancel_left] at l
    exact ⟨_, l⟩
  · obtain ⟨w, t, l⟩ := exists_lat X b h.lev x
    refine Set.mem_of_eq_of_mem (funext fun m => ?_) (tens_cut h.le ((mem_mcoef b H χ).1 hk) t)
    rw [← infl_congr l, count_infl (h.unr b hk), Set.indicator_apply]
    exact if_congr exists_cell_lat rfl rfl
  · refine smul_eq_zero_of_right _ (finsum_mem_of_eqOn_zero ?_)
    rintro _ ⟨w, rfl⟩
    rw [List.map_map] at al
    exact z _ ⟨m, over_mix (w := w) (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm), al⟩

theorem endCap_mem (hf : f ∈ (EndSystem b H χ).sub []) (s x) :
    (fun m => (tw R X b m)⁻¹.val • X.endCap S b (X.cellTr n R S b) s (onLat p S' x f) m) ∈ middleCoefficients b H χ := by
  simp only [mem_mcoef, smul_smul, Units.mul_inv, one_smul]
  exact EndMap.endCap_mem h.step (Side.isCellTrace h.step.lev).cocycle s ((h.isPar_end b).cut f hf x)

theorem midCap_eq (hf : f ∈ (EndSystem b H χ).sub s) (o : Over X S' b a m) (t) :
    midCap R X S S' b t f a = (tw R X b m)⁻¹.val • X.endCap S b (X.cellTr n R S b) t (onLat p S' a f) m :=
  (infl_eq (h.unr b (h.endCap_mem b ((h.isPar_end b).mem_nil hf) t a)) o).trans (if_pos (by simp))

theorem midCap_sum {T : Finset (GA K (n + 1) ⧸ lat p _ S')} (z : ∀ a : GA K (n + 1), ↑a ∉ T → f a = 0) (s) : midCap R X S S' b s f =
    ∑ L ∈ T, infl X S' b (fun m => (tw R X b m)⁻¹.val • X.endCap S b (X.cellTr n R S b) s (onLat p S' L.out f) m) L.out := by
  ext a
  rw [Finset.sum_apply, Finset.sum_eq_single (a : GA K (n + 1) ⧸ lat p _ S') (fun L _ ne => infl_off (by rwa [← QuotientGroup.eq, QuotientGroup.out_eq']))]
  · have l := QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : GA K (n + 1) ⧸ lat p _ S'))
    rw [infl_congr l, onLat_congr l]; rfl
  · intro k
    rw [show onLat p S' (a : GA K (n + 1) ⧸ lat p _ S').out f = 0 from funext fun x => (onLat_out ..).trans (ite_eq_right_iff.2 fun e => z x (e ▸ k))]
    simp [infl, Side.endCap, integ_zero' X.odd h.step.nil]

theorem end_cut (hf : f ∈ (EndSystem b H χ).sub s) (x) : onLat p S' x f ∈ (EndSystem b H χ).sub s :=
  have P := h.isPar_end b
  P.mem_sub.2 ((P.mem_sub.1 hf).imp (by rintro rfl; simp [onLat]) (And.imp_right (P.cut f · x)))

theorem end_lattices (hf : f ∈ (EndSystem b H χ).sub s) : ∃ T : Finset (GA K (n + 1) ⧸ lat p _ S'), ∀ a : GA K (n + 1), ↑a ∉ T → f a = 0 :=
  coef_lattices h.le ((EndMap.mem_parSub shares_nil).1 ((h.isPar_end b).mem_nil hf)).1

theorem isCocycle : (EndSystem b H χ).IsCocycle (MiddleSystem₂ b H χ S') id id (deg K * n) (midCap R X S S' b) := by
  have E := h.endCocycle b
  refine ⟨⟨fun _ _ => rfl, fun t l => ⟨fun f hf g hg => funext fun a => ?_, fun r f hf => funext fun a => ?_⟩, fun γ t l f hf => funext fun a => ?_,
    fun s t _ _ f hf => ?_, fun s t le l f hf z a ⟨m, o, al⟩ => ?_⟩, fun s t le l f hf a ⟨m, o, al⟩ => ?_⟩
  · obtain ⟨m, o⟩ | o := em (∃ m, Over X S' b a m)
    · rw [Pi.add_apply, h.midCap_eq b hf o, h.midCap_eq b hg o, h.midCap_eq b (add_mem hf hg) o, onLat_add,
        (E.lin t l).add _ (h.end_cut b hf a) _ (h.end_cut b hg a), Pi.add_apply, smul_add]
    · simp [midCap_of_not o]
  · obtain ⟨m, o⟩ | o := em (∃ m, Over X S' b a m)
    · rw [Pi.smul_apply, h.midCap_eq b hf o, h.midCap_eq b (Submodule.smul_mem _ r hf) o, onLat_smul,
        (E.lin t l).smul r _ (h.end_cut b hf a), Pi.smul_apply, smul_comm]
    · simp [midCap_of_not o]
  · rw [mid_ρ, id]
    obtain ⟨m, o⟩ | o := em (∃ m, Over X S' b a m)
    · rw [h.midCap_eq b (End.valid_par.sub_act γ t f hf) o, h.midCap_eq b hf (over_act γ o), tw_mul, tw_emb, one_mul,
        show onLat p S' a ((EndSystem b H χ).ρ γ f) = (EndSystem b H χ).ρ γ (onLat p S' ((X.emb γ.1)⁻¹ * a) f) by ext x; simp [Side.parSys, onLat_apply, mul_assoc],
        E.eqv γ t l _ (h.end_cut b hf _)]
      rfl
    · rw [midCap_of_not o, midCap_of_not (mt (exists_over_left (inv_mem (emb_mem γ))).1 o)]
  · rw [List.map_id]
    refine mem_mid.2 (((h.isPar_end b).mem_sub.1 hf).imp (fun e => h.midCap_sum b (T := ∅) (by simp [e]) t) (And.imp_right fun m => ?_))
    obtain ⟨T, z⟩ := h.end_lattices b hf
    rw [h.midCap_sum b z]
    exact sum_mem fun L _ => infl_mem (h.endCap_mem b m t _) _
  · rw [List.map_id] at al
    exact (h.midCap_eq b hf o t).trans (smul_eq_zero_of_right _ (E.null s t le l _ (h.end_cut b hf a)
      (fun x k => Set.indicator_apply_eq_zero.2 fun _ => z x k) m (by rwa [List.map_map])))
  · rw [List.map_id] at al
    have := congrArg ((tw R X b m)⁻¹.val • ·) (mem_vanish.1 (E.closed s t le l _ (h.end_cut b hf a)) m (by rwa [List.map_map]))
    refine (ArtinSoluble.Z.K.map_cob (Pi.evalAddMonoidHom (fun _ => H.W) a) _ t).trans (.trans ?_ (this.trans (smul_zero _)))
    exact .trans (ArtinSoluble.Z.K.cob_congr fun u _ _ => h.midCap_eq b hf o u)
      (ArtinSoluble.Z.K.map_cob ((tw R X b m)⁻¹.val • Pi.evalAddMonoidHom (fun _ => H.W) m) (X.endCap S b (X.cellTr n R S b) · (onLat p S' a f)) t).symm

theorem isMap_lev : (LeviSystem H χ).IsMap (X.leviSys S H.π χ H.𝓘) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => Submodule.mem_sup_left,
    fun s _ _ _ z => by rwa [List.map_id]⟩

theorem isHom_toTens : IsHom 0 (toTens H χ) := by
  obtain ⟨v, -, k⟩ := h.step.kunneth
  have a := h.isMap_lev.isHom (h.valid true).2 v
  exact ⟨fun i x m => k.deg (add_zero i ▸ a.deg m), fun x => (k.comm _).trans (congrArg _ (a.comm x))⟩

theorem count_midCap (l : s.length = deg K * n + 1) (hf : f ∈ (EndSystem b H χ).sub s) :
    count R X S' b (midCap R X S S' b s f) = X.endCap S b (X.cellTr n R S b) s f := by
  obtain ⟨T, z⟩ := h.end_lattices b hf
  have mem := h.endCap_mem b ((h.isPar_end b).mem_nil hf) s
  conv_rhs => rw [← sum_onLat z, Pl.lin_sum ((h.endCocycle b).lin s l) fun L _ => h.end_cut b hf _]
  rw [h.midCap_sum b z, Pl.lin_sum count_lin fun L _ => infl_mem (mem _) _]
  refine Finset.sum_congr rfl fun L _ => funext fun m => ?_
  rw [count_infl (h.unr b (mem _)), smul_smul, Units.mul_inv, one_smul, ite_eq_left_iff, not_exists]
  exact fun e => by simp [Side.endCap, onLat_apply, e, integ_zero' X.odd h.step.nil]

theorem factor : H.endMap χ b ∘ₗ inc (EndSystem b H χ) _ = toTens H χ ∘ₗ toLev b H χ S' ∘ₗ toMid b H χ S' := by
  rw [toTens, Hyp.endMap, Side.endMap, LinearMap.comp_assoc, LinearMap.comp_assoc, EndMap.toLevi_comp h.step]
  refine congrArg _ (Sys.hom_ext fun s _ f m => ?_)
  have C := (h.isCocycle b).1
  simp only [LinearMap.comp_apply, toLev, toMid]
  rw [(h.endCocycle b).1.cap_of End.valid_par h.step.kunneth.1 m, C.cap_of End.valid_par (h.valid b).1 m]
  obtain z | ⟨ne, l⟩ := CapAux.faces (deg K * n) s
  · simp only [z, List.map_nil, Sys.of_nil, map_zero]
  have k := C.mem_take (h.valid b).1 m ne (List.Subset.refl _) l
  rw [List.map_id] at k ⊢
  rw [(h.isMap b).map_of k, h.isMap_lev.map_of ((h.isMap b).sub _ ne _ k), List.map_id, id,
    h.count_midCap b l (End.valid_par.sub_anti (List.ne_nil_of_length_eq_add_one l) (List.drop_subset _ _) m)]

end ArtinAllFields.Bd.Ok
