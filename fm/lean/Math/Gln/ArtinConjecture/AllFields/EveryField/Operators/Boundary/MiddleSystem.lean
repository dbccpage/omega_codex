import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.ParabolicPushforward
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LeviFactorisation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Levi
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Shapiro
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Bd
open Matrix Module Ch ArtinAllFields.Cx Lc Md Topology
open Kron (IsTest IsDist)
open Zeta (lat inc)
variable {p n n' g : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {Ψ : ParabolicSystem n n' K R b W} {c c' : Ker (n + n') (n + n') K R} {la : (Af K)ˣ → R}
  {s : List (SubspaceFlagVertex K (n + n'))} {r t : List (FibreVertex₂ K (n + n') × SubspaceFlagVertex K (n + n'))}
  {a x : GA K (n + n')} {m : LA n n' K} {σ : Submodule R (LA n n' K → W)}

namespace Md

theorem shares_nil {F : CoordSubspace K (n + n')} : Shares ([] : List (SubspaceFlagVertex K (n + n'))) F := by simp [Shares]

theorem tw_mul (m m' : LA n n' K) : tw R X b (m * m') = tw R X b m * tw R X b m' := by
  cases b <;> simp [tw, mul_pow, mul_div_mul_comm]

theorem tw_eq_one (h₁ : eps p .univ R (X.cls m.1) = 1) (h₂ : eps p .univ R (X.cls m.2) = 1) : tw R X b m = 1 := by simp [tw, h₁, h₂]

theorem tw_emb (γ : GeneralLinearOver K n) (δ : GeneralLinearOver K n') : tw R X b (X.emb γ, X.emb δ)⁻¹ = 1 := by
  have (x : Kˣ) : eps p (.univ : Set (Pl K)) R (princ x) = 1 := by simpa [eps] using eps_princ (p := p) (R := R) .univ x
  apply tw_eq_one <;> simp [X.cls_emb, this]

export ArtinAllFields.EF.Sh.Face (lcoef_left)
export ArtinAllFields.Bd.Md (exists_inv)

theorem lcoef_cut (le : S ⊆ S') {k} (h : k ∈ lcoef p S σ) (t : LA n n' K) :
    {m : LA n n' K | t.1⁻¹ * m.1 ∈ lat p n S' ∧ t.2⁻¹ * m.2 ∈ lat p n' S'}.indicator k ∈ lcoef p S σ := by
  obtain ⟨mem, inv, sm, C, c, z⟩ := h
  refine ⟨fun x => ?_, fun u hu a => ?_, ?_, C, c, fun a m => Set.indicator_apply_eq_zero.2 fun _ => z a m⟩ <;>
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul]
  · simp only [leviPart_apply, ← mul_assoc, mul_mem_cancel_right (part_mem_lat (p := p) le _)]
    split_ifs; exacts [mem x, σ.zero_mem]
  · rw [inv u hu]
    simp only [leviPart_apply, ← mul_assoc, mul_mem_cancel_right (cong_le_lat (S' := S') (part_mem_cong Sᶜ hu.1)),
      mul_mem_cancel_right (cong_le_lat (S' := S') (part_mem_cong Sᶜ hu.2))]
  · filter_upwards [sm, (eventually_lat (p := p) (S' := S') t.1).prod_nhds (eventually_lat (p := p) (S' := S') t.2)] with x e l a
    simp only [e, l.1, l.2]

omit [NeZero n] in
include X in
theorem inner_act {γ : GeneralLinearOver K n} {s : List (SubspaceFlagVertex K n)} (h : Inner (s.map (γ • ·))) : Inner s := by
  have : (1 : GA K n) ∈ X.alive ∅ (s.map (γ • ·)) := by rwa [Sh.Face.survivingSet_empty]
  have := BorelIwasawa.inv_mul_mem_support_of_smul X this
  rwa [Sh.Face.survivingSet_empty] at this

theorem valid_lev : (lev X (lcoef p S σ) A).Valid := by
  refine { (Sh.Face.valid_levi : (leviSys X S σ).Valid) with
    sub_anti := fun _ _ _ _ => le_rfl, sub_act := fun γ _ k m => lcoef_left m _, null_anti := ?_, null_act := fun γ s f z a ⟨al, i⟩ => ?_ }
  · exact fun t s _ le f z a al => z a ⟨fun F sh => al.1 F (shares_sub sh le), fun F sh => al.2 F (shares_sub sh le)⟩
  · rw [List.map_map] at al i
    exact z _ ⟨BorelIwasawa.inv_mul_mem_support_of_smul X (by rwa [List.map_map]), inner_act (X := X) (γ := γ.2) (by rwa [List.map_map])⟩

variable (n n' X b A) in
def Fibres (A₁ : Set (Pos K)) : Prop := ∀ ⦃s⦄, s ≠ [] → Shares s (endSub n n' K b) → ∀ w m, cell X b w m ∈ X.alive A₁ s ↔
  m.1 ∈ X.alive A (s.map fun v => (leviVertex b v).1) ∧ Inner (s.map fun v => (leviVertex b v).2)

theorem allows_off (hA : X.IsSupp S A) (F) : X.Allows A F (a * part Sᶜ x) ↔ X.Allows A F a := by
  have e (v) (hv : v ∈ S) : X.pos F (a * part Sᶜ x) v = X.pos F a v := by
    refine congrArg (Finset.map _) (Finset.filter_congr fun i _ => ?_)
    simp only [← val_evalGL, _root_.map_mul, evalGL_part, Set.mem_compl_iff, hv, not_true, if_false, mul_one]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩) <;> exact fun m => hA _ m _ fun v hv => by simp [e v hv]

variable {𝒮 : Submodule R (LA n n' K → W)} {f : GA K (n + n') → W} {k : LA n n' K → W}

theorem infl_mem (h : k ∈ 𝒮) (x) : infl X S' b k x ∈ midCoef X S' b 𝒮 := Submodule.subset_span ⟨k, h, x, rfl⟩

theorem mid_ind {M : Type} [AddCommGroup M] [Module R M] (h : f ∈ midCoef X S' b 𝒮) (L : (GA K (n + n') → W) → M) (lin : LinOn (midCoef X S' b 𝒮) L)
    {V : Submodule R M} (gen : ∀ k ∈ 𝒮, ∀ x, L (infl X S' b k x) ∈ V) : L f ∈ V := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨k, h, x, rfl⟩ := h; exact gen k h x
  | zero => simp [lin.zero]
  | add _ _ m m' h k => rw [lin.add _ m _ m']; exact add_mem h k
  | smul r _ m h => rw [lin.smul r _ m]; exact V.smul_mem r h

theorem mid_nil : (mid X S' b 𝒮 A).sub [] = midCoef X S' b 𝒮 := if_pos shares_nil

theorem mem_mid : f ∈ (mid X S' b 𝒮 A).sub s ↔ f = 0 ∨ Shares s (endSub n n' K b) ∧ f ∈ midCoef X S' b 𝒮 := by
  rw [mid_sub]; split_ifs with k <;> simp +contextual [k]

theorem onLat_add (f g : GA K (n + n') → W) : onLat p S' x (f + g) = onLat p S' x f + onLat p S' x g := Set.indicator_add' ..
theorem onLat_smul (r : R) (f : GA K (n + n') → W) : onLat p S' x (r • f) = r • onLat p S' x f := Set.indicator_const_smul ..

theorem infl_ext (lev : IsLev p S') (un : IsUnr p S' k) (sm : ∀ᶠ t in 𝓝 1, ∀ m, k (t * m) = k m) (x) :
    ∃ F ∈ coef S' (cong p K _) (⊤ : Submodule R _), infl X S' b k x = fun a => if part S' a ∈ adelicParabolic n n' X b then F a else 0 := by
  obtain ⟨q, q0, sm⟩ := ((hasBasis_cong (K := K) (N := n)).prod_nhds (hasBasis_cong (K := K) (N := n'))).eventually_iff.1 sm
  obtain ⟨Q, Q0, hQ⟩ := hasBasis_cong.mem_iff.1 (Filter.inter_mem (eventually_lat (p := p) (S' := S') x)
    (Filter.inter_mem (hasBasis_cong.mem_of_mem q0.1) (hasBasis_cong.mem_of_mem q0.2)))
  obtain ⟨F, h1, h2, h3⟩ := exists_inv (cong Q K _) (part S' · ∈ adelicParabolic n n' X b) (infl X S' b k x) fun t ht a d d' => by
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
  · by_cases ex : ∃ t ∈ cong Q K _, part S' (t * a) ∈ adelicParabolic n n' X b
    · obtain ⟨t, ht, d⟩ := ex
      rw [h1 a t ht d, h1 _ t ht (by simpa [part_part] using d), ← mul_assoc, infl_right hu]
    · rw [h2 a ex, h2 _ (by simpa [part_part] using ex)]
  · refine by_cases (fun ⟨t, ht, d⟩ => ?_) (h2 a)
    rw [h1 a t ht d, infl_off fun l => ha ⟨_, mem_lat.1 (((hQ ht).1 a).1 l), by simp⟩]
  · split_ifs with d
    · rw [h1 a 1 (one_mem _) (by rwa [one_mul]), one_mul]
    · exact infl_of_not (mt (exists_over lev).1 d)

theorem count_eq {T : Finset (GA K (n + n') ⧸ lat p _ S')} (h : ∀ a : GA K (n + n'), ↑a ∉ T → f a = 0) (m) : count R X S' b f m =
    (tw R X b m).val • ∑ L ∈ T with ∃ w, (cell X b w m : GA K (n + n') ⧸ lat p _ S') = L, f (mix S' (levi m, L.out)) :=
  congrArg _ <| finsum_cond_eq_sum_of_cond_iff _ fun {L} ne => by
    have := not_imp_comm.1 (h _) ne
    rw [mk_mix, QuotientGroup.out_eq'] at this
    simp [this]

theorem mid_lattices (h : f ∈ midCoef X S' b 𝒮) : ∃ T : Finset (GA K (n + n') ⧸ lat p _ S'), ∀ a : GA K (n + n'), ↑a ∉ T → f a = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨k, -, x, rfl⟩ := h; exact ⟨{(x : GA K (n + n') ⧸ _)}, fun a h => infl_off fun l => h (by simp [QuotientGroup.eq.2 l])⟩
  | zero => simp
  | add _ _ _ _ h k => obtain ⟨T, h⟩ := h; obtain ⟨T', k⟩ := k; exact ⟨T ∪ T', by simp +contextual [h, k]⟩
  | smul r _ _ h => exact h.imp fun T h => by simp +contextual [h]

theorem count_lin : LinOn (midCoef X S' b 𝒮) (count R X S' b) := by
  refine ⟨fun f h g k => ?_, fun r f h => ?_⟩ <;> obtain ⟨T, h⟩ := mid_lattices h <;> funext m
  · obtain ⟨T', k⟩ := mid_lattices k
    rw [Pi.add_apply, count_eq (T := T ∪ T'), count_eq (T := T ∪ T'), count_eq (T := T ∪ T')] <;> simp +contextual [h, k, Finset.sum_add_distrib]
  · rw [Pi.smul_apply, count_eq h, count_eq (T := T) (by simp +contextual [h]), smul_comm r, Finset.smul_sum (r := r)]; rfl

end Md

variable (b) (h : Ok R X S S' A) {k : LA n n' K → W} {f : GA K (n + n') → W}

theorem Md.mcoef_left (m : k ∈ twistedMidCoeffModule X b (lcoef p S σ)) (t : LA n n' K) : (fun m => k (t * m)) ∈ twistedMidCoeffModule X b (lcoef p S σ) := by
  rw [mem_mcoef] at m ⊢
  convert Submodule.smul_mem (lcoef p S σ) (tw R X b t)⁻¹.val (lcoef_left m t) using 1
  ext; simp [tw_mul, smul_smul]

namespace Ok
include h

theorem unr (m : k ∈ twistedMidCoeffModule X b (lcoef p S σ)) : IsUnr p S' k := fun u hu a => by
  have := ((mem_mcoef X b _).1 m).2.1 (pm S'ᶜ u) ⟨part_mem_cong _ hu.1, part_mem_cong _ hu.2⟩ a
  beta_reduce at this
  rw [show pm Sᶜ (pm S'ᶜ u) = pm S'ᶜ u by simp only [leviPart_apply, part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 h.le)], tw_mul,
    tw_eq_one (m := pm S'ᶜ u), mul_one] at this
  · exact (Units.isUnit _).smul_left_cancel.1 this
  all_goals simp only [leviPart_apply, cls_part]
  exacts [eps_unit _ _ h.lev.wild (isSUnit_cls X _ hu.1), eps_unit _ _ h.lev.wild (isSUnit_cls X _ hu.2)]

theorem smooth (m : k ∈ twistedMidCoeffModule X b (lcoef p S σ)) : ∀ᶠ t in 𝓝 1, ∀ m, k (t * m) = k m := by
  have e (N : ℕ) : ∀ᶠ a : GA K N in 𝓝 1, eps p .univ R (X.cls a) = 1 := by
    simpa using ((eps_smooth .univ h.nil X.totallyComplex).comp_continuous (continuous_cls (N := N) X)).eventually_eq 1
  filter_upwards [((mem_mcoef X b _).1 m).2.2.1, (e n).prod_nhds (e n')] with t k e a
  simpa only [tw_mul, tw_eq_one e.1 e.2, one_mul, (Units.isUnit _).smul_left_cancel] using k a

theorem mid_left (m : f ∈ midCoef X S' b (twistedMidCoeffModule X b (lcoef p S σ))) (hx : x ∈ adelicParabolic n n' X b) : (fun a => f (x * a)) ∈ midCoef X S' b (twistedMidCoeffModule X b (lcoef p S σ)) := by
  obtain ⟨w, t, rfl⟩ := hx
  refine mid_ind m (fun f a => f (cell X b w t * a)) ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩ fun k hk x => ?_
  rw [infl_left (h.unr b hk)]; exact infl_mem (mcoef_left b hk t) _

theorem valid : (MiddleSystem X S' b (lcoef p S σ) A).Valid ∧ (Bd.lev X (lcoef p S σ) A).Valid := by
  refine ⟨{ (Sh.Face.valid_par : (parSys X S b (⊥ : Submodule R (GA K (n + n') → W))).Valid) with
    sub_anti := ?_, null_anti := ?_, sub_act := ?_, null_act := ?_ }, valid_lev⟩
  · exact fun t s _ le f m => mem_mid.2 ((mem_mid.1 m).imp_right (And.imp_left fun sh v k => sh v (le k)))
  · exact fun t s _ le f z a ⟨m, o, al⟩ => z a ⟨m, o, fun F sh => al.1 F (shares_sub sh le), fun F sh => al.2 F (shares_sub sh le)⟩
  · refine fun γ s f m => mem_mid.2 ((mem_mid.1 m).imp (by rintro rfl; rfl) (And.imp (fun sh => ?_) (h.mid_left b · (inv_mem (emb_mem γ)))))
    exact List.forall_mem_map.2 fun v m => ⟨_, sh v m, γ.2⟩
  · rintro γ s f z a ⟨m, o, al, i⟩
    simp only [List.map_map, Function.comp_def, mid_act, Sh.Face.leviVx_smul γ.2] at al i
    exact z _ ⟨_, over_act γ o, BorelIwasawa.inv_mul_mem_support_of_smul X (by rwa [List.map_map]), inner_act (X := X) (γ := (split b γ.1).2.2) (by rwa [List.map_map])⟩

theorem isSupp {A₁} (hA : X.IsSupp S A₁) : X.IsSupp S' A₁ := fun I m I' sp => hA I m I' fun v k => sp v (h.le k)

theorem mem_alive_iff_of_over {A₁} (hA : X.IsSupp S A₁) (fb : Fibres n n' X b A A₁) (ne : s ≠ []) (sh : Shares s (endSub n n' K b)) (o : Over X S' b a m) :
    a ∈ X.alive A₁ s ↔ m.1 ∈ X.alive A (s.map fun v => (leviVertex b v).1) ∧ Inner (s.map fun v => (leviVertex b v).2) := by
  obtain ⟨w, u, -, rfl⟩ := o
  rw [← fb ne sh w m]
  exact forall₂_congr fun F _ => allows_off (h.isSupp hA) F

theorem isPar_mid {A₁} (hA : X.IsSupp S A₁) (fb : Fibres n n' X b A A₁) : IsPar X S' A₁ (MiddleSystem X S' b (lcoef p S σ) A) := by
  have ex (f) (m : f ∈ midCoef X S' b (twistedMidCoeffModule X b (lcoef p S σ))) :
      ∃ F ∈ coef S' (cong p K _) (⊤ : Submodule R _), f = fun a => if part S' a ∈ adelicParabolic n n' X b then F a else 0 := by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨k, m, x, rfl⟩ := m; exact infl_ext h.lev (h.unr b m) (h.smooth b m) x
    | zero => exact ⟨0, zero_mem _, by ext; simp⟩
    | add _ _ _ _ e e' => obtain ⟨F, m, rfl⟩ := e; obtain ⟨F', m', rfl⟩ := e'; exact ⟨_, add_mem m m', by ext; simp [ite_add_zero]⟩
    | smul r _ _ e => obtain ⟨F, m, rfl⟩ := e; exact ⟨_, Submodule.smul_mem _ r m, by ext; simp⟩
  refine ⟨h.lev, h.nil, h.isSupp hA, (h.valid b).1, rfl, rfl, ?_, ?_, ?_, ?_, _, le_rfl, ?_⟩ <;> rw [mid_nil]
  · exact fun _ => rfl
  · refine fun s ne sh f m => ⟨fun z a al => ?_, fun z a ⟨m, o, al⟩ => z a ((h.mem_alive_iff_of_over b hA fb ne sh o).2 al)⟩
    by_cases o : ∃ m, Over X S' b a m
    · exact z a (o.imp fun m o => ⟨o, (h.mem_alive_iff_of_over b hA fb ne sh o).1 al⟩)
    · obtain ⟨F, -, rfl⟩ := ex f m
      exact if_neg (mt (exists_over h.lev).2 o)
  · exact fun f m t => h.mid_left b m
  · refine fun f m x => mid_ind m (onLat p S' x) ⟨fun _ _ _ _ => onLat_add _ _, fun r _ _ => onLat_smul r _⟩ fun k hk y => ?_
    rw [onLat_infl]; split_ifs; exacts [infl_mem hk y, zero_mem _]
  · exact ex

theorem isMap : (MiddleSystem X S' b (lcoef p S σ) A).IsMap (Bd.lev X (lcoef p S σ) A) (fun γ => (split b γ.1).2) (leviVertex b) (count R X S' b) := by
  have mem {s f} (m : f ∈ (MiddleSystem X S' b (lcoef p S σ) A).sub s) : f ∈ midCoef X S' b (twistedMidCoeffModule X b (lcoef p S σ)) := (mem_mid.1 m).elim (· ▸ zero_mem _) And.right
  refine ⟨fun γ => Sh.Face.leviVx_smul γ.2, fun s _ => ⟨fun f m g k => count_lin.add f (mem m) g (mem k), fun r f m => count_lin.smul r f (mem m)⟩,
    fun γ s _ f m => ?_, fun s _ f m => mid_ind (mem m) _ count_lin fun k hk x => ?_, fun s _ f _ z m al => ?_⟩
  · obtain ⟨w, e⟩ := emb_eq_cell X γ
    have one := tw_emb (R := R) (X := X) (b := b) (split b γ.1).2.1 (split b γ.1).2.2
    obtain ⟨w', e'⟩ := cell_inv X b w (X.emb (split b γ.1).2.1, X.emb (split b γ.1).2.2)
    simp only [MiddleSystem, mid, Bd.lev, e, e']
    generalize (X.emb (split b γ.1).2.1, X.emb (split b γ.1).2.2)⁻¹ = t at one
    refine funext fun y => sub_eq_zero.1 (mid_ind (V := ⊥) (mem m) (fun f => count R X S' b (fun a => f (cell X b w' t * a)) y - count R X S' b f (t * y))
      ⟨fun f m g k => ?_, fun r f m => ?_⟩ fun k hk x => sub_eq_zero.2 ?_)
    · rw [sub_add_sub_comm]
      exact congrArg₂ (· y - · (t * y)) (count_lin.add _ (h.mid_left b m cell_mem) _ (h.mid_left b k cell_mem)) (count_lin.add f m g k)
    · rw [smul_sub]
      exact congrArg₂ (· y - · (t * y)) (count_lin.smul r _ (h.mid_left b m cell_mem)) (count_lin.smul r f m)
    rw [infl_left (h.unr b hk), count_infl (h.unr b hk), count_infl (h.unr b (mcoef_left b hk t)), tw_mul, one, one_mul]
    refine if_congr ?_ rfl rfl
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
    refine ⟨fun ⟨z, l⟩ => by rw [cell_mul] at l; exact ⟨_, l⟩, fun ⟨z, l⟩ => ?_⟩
    obtain ⟨u, e⟩ := cell_inv X b w' t
    rw [← mul_inv_cancel_left (cell X b w' t) (cell X b z _), e, cell_mul, inv_mul_cancel_left] at l
    exact ⟨_, l⟩
  · obtain ⟨w, t, l⟩ := exists_lat X b h.lev x
    refine Set.mem_of_eq_of_mem (funext fun m => ?_) (lcoef_cut h.le ((mem_mcoef X b _).1 hk) t)
    rw [← infl_congr l, count_infl (h.unr b hk), Set.indicator_apply]
    exact if_congr exists_cell_lat rfl rfl
  · refine smul_eq_zero_of_right _ (finsum_mem_of_eqOn_zero ?_)
    rintro _ ⟨w, rfl⟩
    rw [List.map_map, List.map_map] at al
    exact z _ ⟨m, over_mix (w := w) (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm), al⟩

end ArtinAllFields.EF.Op.Bd.Ok
