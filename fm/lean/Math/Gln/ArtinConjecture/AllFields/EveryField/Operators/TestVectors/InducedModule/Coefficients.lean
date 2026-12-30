import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.IdeleDependence
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.CoefficientMaps
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K R A₀ A B 𝒟 G M : Type} [Field K] [NumberField K] [CommRing R] [CommRing A₀] [CommRing A] [Algebra A₀ A] [Ring B] [Algebra R B]
  [AddCommGroup 𝒟] [Module A₀ 𝒟] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M] {X : Side p K} {S S' 𝔲 : Set (Pl K)}
  {L : At N G 𝔲} {J : Subgroup G} {σ H : G → B} {r : Representation A₀ (G × G) 𝒟} {v v' : 𝒟 →+ B} {a g : GA K N} {𝒟₀ : Type} [AddCommGroup 𝒟₀] {U : Subgroup (GA K N)}

variable (L S) in
def At.kap : GA K N →* G × GA K N := L.loc.prod (part Sᶜ)

theorem part_away (e : part 𝔲 g = 1) : part 𝔲 (part S g)⁻¹ = 1 := by rw [map_inv, part_part, Set.inter_comm, ← part_part, e]; simp

theorem off_mono (sub : S ⊆ S') (m : g ∈ off S (cong p K N)) : g ∈ off S' (cong p K N) := by
  simpa only [mem_off, part_part, Set.inter_eq_left.2 (Set.compl_subset_compl.2 sub)] using part_mem_cong S'ᶜ (mem_off.1 m)

theorem At.inc_off (le : 𝔲 ⊆ S) (g) : L.inc g ∈ off S (cong p K N) := by simp [mem_off, L.part_off g le]

namespace Ind
variable (I : Ind R L J σ) {f F : GA K N → I.V}

variable (p S) in
abbrev src : Submodule R (GA K N → I.V) := coef S (cong p K N) (Sh.indSub (Sh.idRel N R S) I.V)

variable (p S F) in
def Away : Prop := ∀ g ∈ off S (cong p K N), part 𝔲 g = 1 → ∀ a, F (a * g) = I.V.ρ (part S g)⁻¹ (F a)

variable (p S F) in
structure Eqv : Prop where
  one : ∀ a, I.β 1 (F a) = F a
  away : I.Away p S F
  inc : ∀ j ∈ J, ∀ a, F (a * L.inc j) = I.act j⁻¹ (F a)

variable (p S) in
def tgt : Submodule R (GA K N → I.V) where
  carrier := {F | I.Eqv p S F ∧ ∃ C, IsCompact C ∧ ∀ a, L.kap S a ∉ C → F a = 0}
  zero_mem' := ⟨⟨by simp, by simp [Away], by simp⟩, ∅, by simp⟩
  add_mem' := fun ⟨a, _, c, z⟩ ⟨a', _, c', z'⟩ => ⟨⟨by simp [a.one, a'.one], fun g m e => by simp [a.away g m e, a'.away g m e],
    fun j m => by simp [a.inc j m, a'.inc j m]⟩, _, c.union c', by simp +contextual [z, z']⟩
  smul_mem' := fun _ _ ⟨a, _, c, z⟩ => ⟨⟨by simp [a.one], fun g m e => by simp [a.away g m e], fun j m => by simp [a.inc j m]⟩, _, c, by simp +contextual [z]⟩

variable (F) in
def out (a : GA K N) : I.V := ∑ᶠ q : G ⧸ J, I.act q.out (F (a * L.inc q.out))

variable (r v) in
def test (c : 𝒟₀ →+ 𝒟) (f : GA K N → I.V) (a : GA K N) : 𝒟₀ →+ I.V := .mk' (fun D => I.loc r v (r ((L.loc a)⁻¹, (L.loc a)⁻¹) (c D)) (f a)) (by simp)

theorem test_apply (c : 𝒟₀ →+ 𝒟) (D) : I.test r v c f a D = I.loc r v (r ((L.loc a)⁻¹, (L.loc a)⁻¹) (c D)) (f a) := rfl

theorem test_congr {c c' : 𝒟₀ →+ 𝒟} (e : ∀ g D, v (r g (c D)) = v (r g (c' D))) : I.test r v c = I.test r v c' := by
  ext; simp only [test_apply, loc_eq, r_r, e]

variable {I}

theorem src_eq (m : f ∈ I.src p S) (h : g ∈ off S (cong p K N)) (a) : f (a * g) = I.V.ρ (part S g)⁻¹ (f a) := by
  have : I.V.ρ (part S g) (f (a * part S g)) = f a := by simpa using (m.1 a).1 (g, part S g, 1) ⟨rfl, rfl⟩ 1
  rw [← this, Representation.inv_self_apply, ← m.2.1 _ (mem_off.1 h) (a * part S g), part_part, Set.inter_self, mul_assoc, part_mul_compl]

theorem src_inc (le : 𝔲 ⊆ S) (m : f ∈ I.src p S) (a g) : f (a * L.inc g) = I.act g⁻¹ (f a) := by
  rw [src_eq m (At.inc_off le g), L.part_le g le, act, map_inv L.inc]

theorem smooth_of (e : ∀ g ∈ off S (cong p K N), ∀ a, f (a * g) = I.V.ρ (part S g)⁻¹ (f a)) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    have : ∀ᶠ g in 𝓝 1, f (a * g) = f a := by
      filter_upwards [(Tr.isOpen_off (S := S) (isLv_congruence_group (p := p))).mem_nhds (one_mem _),
        ((continuous_part S).inv.tendsto' (1 : GA K N) 1 (by simp)).eventually (I.smooth (f a))] with g m k using (e g m a).trans k
    simpa using ((continuous_const_mul a⁻¹).tendsto' a 1 (by simp)).eventually this

theorem mem_src (e : ∀ g ∈ off S (cong p K N), ∀ a, f (a * g) = I.V.ρ (part S g)⁻¹ (f a)) (su : ∃ C, IsCompact C ∧ ∀ a, part Sᶜ a ∉ C → f a = 0) : f ∈ I.src p S := by
  have eS (a g : GA K N) : f (a * part S g) = I.V.ρ (part S g)⁻¹ (f a) := by rw [e _ (Tr.part_mem_off subset_rfl), part_part, Set.inter_self]
  have sm := smooth_of e
  refine ⟨fun x => ⟨fun b m g => ?_, ?_, {1}, isCompact_singleton, fun g n => (n (g⁻¹, part S g⁻¹, 1) ⟨rfl, rfl⟩ (by simp)).elim⟩, fun u m a => ?_, ?_, su⟩
  · simp only [m.2, ← m.1, one_smul, map_mul, ← mul_assoc, eS _ b.1, Representation.self_inv_apply]
  · filter_upwards [(((continuous_part S).const_mul x).tendsto' (1 : GA K N) x (by simp)).eventually (sm.eventually_eq x)] with y k g
    rw [map_mul, ← mul_assoc, eS, k, eS]
  · rw [e _ (part_mem_cong _ (part_mem_cong _ m))]; simp [part_part]
  obtain ⟨C, c, z⟩ := su
  have := ((isCompact_cong (p := p)).mul c).eventually_forall_of_forall_eventually (x₀ := (1 : GA K N)) (P := fun x c => f (x * c) = f c) fun c _ => by
    filter_upwards [(sm.comp_continuous continuous_mul).eventually_eq (1, c), (sm.comp_continuous continuous_snd).eventually_eq (1, c)] with x a b
    exact a.trans (.trans (by simp) b.symm)
  filter_upwards [this, (isOpen_cong (p := p)).mem_nhds (one_mem _)] with x k m a
  rw [← part_mul_compl Sᶜ a, compl_compl, ← mul_assoc, eS, eS]
  by_cases n : part Sᶜ a ∈ (cong p K N : Set (GA K N)) * C
  · rw [k _ n]
  have (x) (m : x ∈ cong p K N) : f (x * part Sᶜ a) = 0 := z _ fun k => n ⟨_, inv_mem (part_mem_cong Sᶜ m), _, k, by simp [part_part]⟩
  rw [this x m, ← this 1 (one_mem _), one_mul]

theorem left_mem (g F) (m : F ∈ I.tgt p S) : (fun a => F (g * a)) ∈ I.tgt p S :=
  let ⟨e, _, c, z⟩ := m
  ⟨⟨fun _ => e.one _, fun h m k a => by simpa only [mul_assoc] using e.away h m k (g * a), fun j m a => by simpa only [mul_assoc] using e.inc j m (g * a)⟩,
    _, c.image (continuous_const_mul (L.kap S g)⁻¹), fun a n => z _ fun m => n ⟨_, m, by simp⟩⟩

theorem Eqv.cut (e : I.Eqv p S F) (le : 𝔲 ⊆ S) {T U} (h : ∀ g, L.loc g ∈ J ∧ g ∈ off S (cong p K N) → g ∈ off T U) (b) : I.Eqv p S (cutAt T U b F) := by
  refine ⟨fun a => ?_, fun g m k a => ?_, fun j m a => ?_⟩
  · simp [cutAt, apply_ite (I.β 1), e.one]
  · simp only [cutAt, ← mul_assoc, mul_mem_cancel_right (h g ⟨by simp [L.loc_one k], m⟩), e.away g m k]; split_ifs <;> simp
  · simp only [cutAt, ← mul_assoc, mul_mem_cancel_right (h (L.inc j) ⟨by simpa, At.inc_off le j⟩), e.inc j m]; split_ifs <;> simp

variable (le : 𝔲 ⊆ S) (hJ : Kron.IsTest .univ (J : Set G))
include hJ

theorem tgt_fin (m : F ∈ I.tgt p S) (a) : ∃ s : Finset (G ⧸ J), ∀ q ∉ s, F (a * L.inc q.out) = 0 :=
  let ⟨_, _, c, z⟩ := m
  (exists_cosets hJ.2 (c.image (continuous_fst.const_mul (L.loc a)⁻¹))).imp fun _ h q n => z _ fun m => h q n ⟨_, m, by simp [At.kap]⟩

theorem tgt_fin' (m : F ∈ I.tgt p S) (a) : (support fun q : G ⧸ J => I.act q.out (F (a * L.inc q.out))).Finite :=
  let ⟨s, h⟩ := tgt_fin hJ m a; s.finite_toSet.subset (support_subset_iff'.2 fun q n => by simp [h q n])

theorem map_out {I' : Ind R L J σ} (φ : I.V ⟶ I'.V) (m : F ∈ I.tgt p S) : φ.hom ∘ I.out F = I'.out (φ.hom ∘ F) :=
  funext fun a => (map_finsum φ.hom (tgt_fin' hJ m a)).trans (finsum_congr fun _ => Rep.hom_comm_apply φ _ _)

include le

theorem Eqv.cut_mem (e : I.Eqv p S F) (hU : L.Lvl X S' J U) (sub : S ⊆ S') (su : ∃ C, IsCompact C ∧ ∀ a, part Sᶜ a ∉ C → F a = 0) (b) : cutAt (S' \ 𝔲) U b F ∈ I.tgt p S :=
  let ⟨_, c, z⟩ := su
  ⟨e.cut le (fun _ m => (hU.2 _).2 (m.imp_right (off_mono sub))) b, _, (hJ.1.image (continuous_const_mul (L.loc b))).prod c,
    fun a n => ite_eq_right_iff.2 fun m => z a fun k => n ⟨⟨_, ((hU.2 _).1 m).1, by simp [At.kap]⟩, k⟩⟩

theorem out_mem (m : F ∈ I.tgt p S) : I.out F ∈ I.src p S := by
  obtain ⟨e, C, c, z⟩ := m
  refine mem_src (fun g m a => ?_) ⟨_, c.image continuous_snd, fun a n => finsum_eq_zero_of_forall_eq_zero fun q => ?_⟩
  · obtain ⟨g, h, k, rfl⟩ : ∃ b h, part 𝔲 b = 1 ∧ b * L.inc h = g := ⟨_, _, by simp [part_part], L.split g⟩
    rw [mul_mem_cancel_right (At.inc_off le h)] at m
    simp only [out]
    rw [← finsum_quotient_out_mul_left (fun x => I.act x (F (a * L.inc x))) (fun x j m => by simp [← mul_assoc, e.inc j m]) h, rho_finsum]
    refine finsum_congr fun q => ?_
    rw [mul_assoc, mul_assoc, ← map_mul, L.comm _ k, ← mul_assoc, e.away g m k, map_mul (part S), _root_.mul_inv_rev, map_mul I.V.ρ, Module.End.mul_apply,
      I.ρ_act (part_away k), L.part_le h le, ← map_inv L.inc, ← act]
    simp
  · rw [z _ fun m => n ⟨_, m, by simp [At.kap, L.part_off _ le]⟩, map_zero]

theorem isMap_out {𝒜} (h𝒜 : 𝒜 = ∅ ∨ 𝒜 = .univ) : (X.sys (I.tgt p S) 𝒜).IsMap (X.sys (I.src p S) 𝒜) id id I.out :=
  isMap_of h𝒜 ⟨fun _ m _ n => funext fun a => by simpa [out] using finsum_add_distrib (tgt_fin' hJ m a) (tgt_fin' hJ n a),
    fun c _ m => funext fun a => by simpa [out] using (smul_finsum' c (tgt_fin' hJ m a)).symm⟩ (by simp [out, mul_assoc]) fun _ => out_mem le hJ

theorem in_mem (f) (m : f ∈ I.src p S) : I.β 1 ∘ f ∈ I.tgt p S := by
  have e : I.Eqv p S (I.β 1 ∘ f) := ⟨by simp, fun g h k a => by simp only [Function.comp, src_eq m h, I.ρ_β (part_away k)],
    fun j h a => by simp only [Function.comp, src_inc le m, I.β_act (inv_mem h)]⟩
  obtain ⟨C, c, z⟩ := m.2.2.2
  have := isCompact_iff_compactSpace.1 c
  have fin := ((smooth_of fun _ => src_eq m).comp_continuous (continuous_subtype_val (p := (· ∈ C)))).range_finite
  choose s hs using I.fin
  refine ⟨e, _, (fin.isCompact_biUnion fun w _ => (s w).isCompact_biUnion fun q _ => hJ.1.smul q.out).prod c, fun a n => ?_⟩
  obtain k | k := em' (part Sᶜ a ∈ C)
  · simp [z a k]
  have : a = part Sᶜ a * L.inc (L.loc a) * part (S \ 𝔲) a := ga_ext fun v => by
    rw [L.inc_loc]
    by_cases h : v ∈ 𝔲
    · simp [h, le h]
    · by_cases k : v ∈ S <;> simp [h, k]
  rw [this, e.away _ (Tr.part_mem_off Set.diff_subset) (by simp [part_part]), Function.comp, src_inc le m, hs, map_zero]
  exact fun h => n ⟨Set.mem_iUnion₂.2 ⟨_, ⟨⟨_, k⟩, rfl⟩, Set.mem_iUnion₂.2 ⟨_, h, (mem_leftCoset_iff _).2 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))⟩⟩, k⟩

theorem isTest (hU : L.Lvl X S' J U) (sub : S ⊆ S') {ι : (Af K)ˣ → 𝒟₀ →+ 𝒟} {ρ} (hv : IsForm r J σ v) (h : IsCl X S' L r v ι ρ) :
    IsTest X S' 𝔲 U (fun x => I.test r v (ι x)) ρ (I.src p S) (I.tgt p S) where
  toIsLvl := hU.1
  source _ _ m := BorelIwasawa.coef_left m _
  target := left_mem
  cut b _ m := let ⟨e, _, c, z⟩ := m; e.cut_mem le hJ hU sub ⟨_, c.image continuous_snd, fun a n => z a fun k => n ⟨_, k, rfl⟩⟩ b
  lin _ := ⟨fun _ _ _ _ => by ext; simp [test_apply], fun _ _ _ => by ext; simp [test_apply]⟩
  maps f m x D := Eqv.cut_mem le hJ ⟨fun a => by simp only [test_apply, loc_eq, β_tr, one_mul],
    fun g h k a => by simp only [test_apply, src_eq m h, I.ρ_loc (part_away k), map_mul, L.loc_one k, mul_one],
    fun j h a => by simp only [test_apply, src_inc le m, ← I.loc_act hv (inv_mem h) j⁻¹, r_r, map_mul, L.loc_inc, _root_.mul_inv_rev]⟩ hU sub
    (m.2.2.2.imp fun _ => .imp_right fun z a n => by simp [test_apply, z a n])
  smooth := (IsLocallyConstant.iff_eventually_eq _).2 fun x => (h.smooth.eventually_eq x).mono fun _ e => I.test_congr (congrFun₂ e)
  unram x u k := I.test_congr (h.unram x u k)
  left f m := (((continuous_part 𝔲ᶜ).tendsto' (1 : GA K N) 1 (by simp)).eventually m.2.2.1).mono fun g k _ _ => by
    ext; simp [test_apply, k, L.loc_one (a := part 𝔲ᶜ g) (by simp [part_part])]
  right f m u k _ _ := by ext; simp [test_apply, ((BorelIwasawa.coef_enlarge sub isLv_congruence_group).le m).2.1 u k, L.loc_one (a := part S'ᶜ u) (by simp [part_part, ← Set.diff_eq, Set.diff_eq_empty.2 hU.1.le])]
  supp f m := ((BorelIwasawa.coef_enlarge sub isLv_congruence_group).le m).2.2.2.imp fun _ => .imp_right fun z _ a n => by ext; simp [test_apply, z a n]
  eqv f m γ x a D := by
    have (g k : G) : I.loc r v (r (g, k) (ι (x * part 𝔲ᶜ (princ (γ.1.det / γ.2.det))) (ρ γ D))) =
        I.loc r v (r (g, k) (r (L.loc (X.emb γ.1), L.loc (X.emb γ.2)) (ι x D))) := by simp only [loc_eq, r_r, h.eqv, mul_assoc]
    rw [test_apply, test_apply, this]
    clear this
    generalize X.emb γ.1 = b, X.emb γ.2 = c
    have : c⁻¹ * (mix 𝔲 (b, c) * a) = a * L.inc (L.loc (a⁻¹ * c⁻¹ * b * a)) := by rw [L.inc_loc, Tr.eq_iff 𝔲]; simp [part_part, mul_assoc]
    rw [this, src_inc le m]
    refine .trans ?_ ((I.loc_act hv J.one_mem (L.loc (a⁻¹ * c⁻¹ * b * a))⁻¹ _ _).trans (I.act_one _))
    simp [r_r, mul_assoc, L.loc_eq Tr.part_mix]

omit le hJ
variable {s : Finset (G ⧸ J)} (hs : ∀ q ∉ s, H q.out⁻¹ = 0) (hH : ∀ g ∈ J, ∀ h ∈ J, ∀ x, H (g * x * h) = σ h * H x * σ g)

variable (I H s) in
abbrev hecke : (GA K N → I.V) → GA K N → I.V := hk (fun q : s => I.β (H q.1.out⁻¹)) fun q => L.inc q.1.out

include hs hH

theorem hecke_eq (e : I.Eqv p S F) (a x) : I.hecke H s F (a * L.inc x) = ∑ᶠ q : G ⧸ J, I.β (H (q.out⁻¹ * x)) (F (a * L.inc q.out)) := by
  rw [← finsum_quotient_out_mul_left (fun g => I.β (H (g⁻¹ * x)) (F (a * L.inc g))) (fun g j m => ?_) x, finsum_eq_sum_of_eq_zero s (by simp +contextual [hs]), ← Finset.sum_coe_sort]
  · simp [hk, mul_assoc]
  · rw [show (g * j)⁻¹ * x = j⁻¹ * (g⁻¹ * x) * 1 by group, hH _ (inv_mem m) 1 J.one_mem, I.β_σ (inv_mem m) J.one_mem]
    simp [← mul_assoc, e.inc j m]

theorem hecke_mem (F) (m : F ∈ I.tgt p S) : I.hecke H s F ∈ I.tgt p S := by
  obtain ⟨e, C, c, z⟩ := m
  refine ⟨⟨by simp [hk], fun g m k a => ?_, fun j m a => ?_⟩, _, isCompact_iUnion fun q : s => c.image (continuous_mul_const (L.kap S (L.inc q.1.out))⁻¹),
    fun a n => Finset.sum_eq_zero fun q _ => ?_⟩
  · simp only [hk, map_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [mul_assoc, L.comm _ k, ← mul_assoc, e.away g m k, I.ρ_β (part_away k)]
  · have := hecke_eq hs hH e a 1
    simp only [map_one, mul_one] at this
    rw [hecke_eq hs hH e, this, act_finsum₂]
    refine finsum_congr fun q => ?_
    rw [← one_mul q.out⁻¹, hH 1 J.one_mem j m, I.β_σ J.one_mem m]; simp
  · rw [z _ fun m => n (Set.mem_iUnion.2 ⟨q, _, m, by simp⟩), map_zero]

include hJ in
theorem out_hecke (cpt : HasCompactSupport H) (T : I.V ⟶ I.V) (hT : ∀ w, T.hom (I.β 1 w) = ∑ᶠ q : G ⧸ J, I.act q.out (I.β (H q.out) w)) (F) (m : F ∈ I.tgt p S) :
    T.hom ∘ I.out F = I.out (I.hecke H s F) := by
  rw [map_out hJ T m]; ext a
  obtain ⟨t, z⟩ := tgt_fin hJ m a
  have (x : G) := (hecke_eq hs hH m.1 a x).trans (finsum_eq_sum_of_eq_zero t (by simp +contextual [z]))
  simp only [out, this, map_sum]
  rw [finsum_eq_sum_of_eq_zero t (by simp +contextual [z]), finsum_sum_comm _ _ fun q _ => ?_]
  · refine Finset.sum_congr rfl fun q _ => ?_
    conv_lhs => rw [Function.comp, ← m.1.one, hT, act_finsum₂]
    rw [← finsum_quotient_out_mul_left (fun x => I.act x (I.β (H (q.out⁻¹ * x)) (F (a * L.inc q.out)))) (fun g j m => ?_) q.out]
    · simp
    · rw [show q.out⁻¹ * (g * j) = 1 * (q.out⁻¹ * g) * j by group, hH 1 J.one_mem j m, I.β_σ J.one_mem m]; simp
  obtain ⟨u, h⟩ := exists_cosets hJ.2 (cpt.image (continuous_const_mul q.out))
  exact u.finite_toSet.subset (support_subset_iff'.2 fun x n => by
    rw [image_eq_zero_of_notMem_tsupport (f := H) fun k => h x n ⟨_, k, by simp⟩]; simp)

end ArtinAllFields.EF.Op.TestVectors₂.Ind
