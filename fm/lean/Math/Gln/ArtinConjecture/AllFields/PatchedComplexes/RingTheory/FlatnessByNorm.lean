import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.ExactPairs
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InductionStep
namespace ArtinAllFields.CyclicPatchedModules.LocalRingTheory
open Ideal IsLocalRing ArtinSoluble ArtinAllFields.CyclicPatchedModules.OneModule₂
open MonoidAlgebra (single)
variable {A Λ G : Type} [CommRing A] [CommRing Λ] [CommGroup G] [Fintype G] {b : Ideal A} {x y : A} {p : ℕ} {χ : G →* A}

theorem flat_of_simple [IsNoetherianRing Λ] [IsNoetherianRing A] (g : Λ →+* A) (𝔪 : Ideal Λ) (hj : 𝔪.map g ≤ jacobson ⊥)
    (H : ∀ (J : Ideal Λ) (k : ℕ) a, 𝔪 ^ k ≤ J → a ∉ J → (∀ m ∈ 𝔪, a * m ∈ J) → ∀ y, g a * y ∈ J.map g → y ∈ 𝔪.map g) : g.Flat := by
  have soc (J : Ideal Λ) (a) (n : a ∉ J) (k : ℕ) (h : ∀ m ∈ 𝔪 ^ k, a * m ∈ J) : ∃ r, a * r ∉ J ∧ ∀ m ∈ 𝔪, a * r * m ∈ J := by
    induction k with
    | zero => exact (n (by simpa using h 1)).elim
    | succ k ih =>
      by_cases! c : ∀ m ∈ 𝔪 ^ k, a * m ∈ J
      · exact ih c
      · exact c.imp fun r c => ⟨c.2, fun m hm => mul_assoc a r m ▸ h _ (pow_succ 𝔪 k ▸ mul_mem_mul c.1 hm)⟩
  have fin (J J' : Ideal Λ) (k : ℕ) (a y) (le : 𝔪 ^ k ≤ J) (h : ∀ z, a * z ∈ J → z ∈ J') (hy : g a * y ∈ J.map g) : y ∈ J'.map g := by
    induction J using WellFoundedGT.induction generalizing J' with | _ J ih
    by_cases n : a ∈ J
    · simp [J'.eq_top_iff_one.2 (h 1 (by simpa)), Ideal.map_top]
    obtain ⟨r, n, hr⟩ := soc J a n k fun m h => J.mul_mem_left _ (le h)
    let K : Ideal Λ := Submodule.comap (LinearMap.mulLeft Λ a) J
    have up {I J : Ideal Λ} {a z} (h : ∀ m ∈ I, a * m ∈ J) (hz : z ∈ I.map g) : g a * z ∈ J.map g :=
      map_mono (span_singleton_mul_le_iff.2 h) ((Ideal.map_mul ..).ge (mul_mem_mul (mem_map_of_mem _ (mem_span_singleton_self a)) hz))
    obtain ⟨w, hw⟩ := OneModule₂.mem_sup.1 <| map_sup'.ge <| ih (J ⊔ span {a * r}) (left_lt_sup.2 (by rwa [span_singleton_le_iff_mem])) (K ⊔ span {r})
      (le.trans le_sup_left) (fun z hz => OneModule₂.mem_sup.2 ((OneModule₂.mem_sup.1 hz).imp fun w h => show a * _ ∈ J by by_mem h)) (map_mono le_sup_left hy)
    have := H J k _ le n hr w (by rw [g.map_mul]; by_mem sub_mem hy (up (I := K) (J := J) (a := a) (fun _ => id) hw))
    refine map_mono (I := K) h ?_
    by_mem add_mem hw (up (J := K) (a := r) (fun m h => show a * _ ∈ J by by_mem hr m h) this)
  refine AdicCompletionLimits.flat_of_colon g fun J J' a y h hy => Quotient.eq_zero_iff_mem.1 ?_
  refine (iInf_pow_smul_eq_bot_of_le_jacobson (M := A ⧸ J'.map g) _ hj).le ((Submodule.mem_iInf _).2 fun k => ?_)
  obtain ⟨m, hm⟩ := AdicCompletionLimits.artin_rees 𝔪 h k
  have := fin _ _ m a y le_sup_right hm (map_mono le_sup_left hy)
  rw [Ideal.map_sup, Ideal.map_pow, Submodule.mem_sup] at this
  obtain ⟨u, hu, v, hv, rfl⟩ := this
  rw [map_add, Quotient.eq_zero_iff_mem.2 hu, zero_add, smul_top_eq_map]
  exact mem_map_of_mem _ hv

theorem exists_form {M : Type} [AddCommGroup M] [Module.Projective ℤ M] (J : AddSubgroup M) {n : ℕ} (hn : 0 < n) (h : ∀ x, n • x ∈ J) {a} (ha : a ∉ J) :
    ∃ ℓ : M →+ ℤ, (∀ x ∈ J, ↑n ∣ ℓ x) ∧ ¬ ↑n ∣ ℓ a := by
  obtain ⟨ψ, h0, h1⟩ : ∃ ψ : M →+ AddCircle (1 : ℚ), (∀ x ∈ J, ψ x = 0) ∧ ψ a ≠ 0 := by
    obtain ⟨ψ, e⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (mt (QuotientAddGroup.eq_zero_iff a).1 ha)
    exact ⟨AddMonoidHom.comp ψ (QuotientAddGroup.mk' J), fun x h => (congrArg ψ ((QuotientAddGroup.eq_zero_iff x).2 h)).trans (map_zero ψ), e⟩
  let f := LinearMap.toSpanSingleton ℤ (AddCircle (1 : ℚ)) (1 / n : ℚ)
  obtain ⟨ℓ, e⟩ := Module.projective_lifting_property f.rangeRestrict (ψ.toIntLinearMap.codRestrict _ fun x => by
    obtain ⟨m, -, e⟩ := (AddCircle.nsmul_eq_zero_iff hn).1 ((map_nsmul ψ ..).symm.trans (h0 _ (h x)))
    exact ⟨m, (natCast_zsmul _ m).trans ((AddCircle.natCast_div_mul_eq_nsmul ..).symm.trans e)⟩) f.surjective_rangeRestrict
  have k (x) : ↑n ∣ ℓ x ↔ ψ x = 0 := by
    rw [← show f (ℓ x) = ψ x from congr(($e x).1)]
    exact .trans (by rw [AddCircle.addOrderOf_period_div hn]; rfl) addOrderOf_dvd_iff_zsmul_eq_zero
  exact ⟨ℓ.toAddMonoidHom, fun x h => (k x).2 (h0 x h), mt (k a).1 h1⟩

variable (χ) in
noncomputable def ev : MonoidAlgebra ℤ G →+* A := (MonoidAlgebra.lift ℤ A G χ).toRingHom
variable (χ) in
def nm : A := ∑ g, χ g

@[simp] theorem ev_single (g n) : ev χ (single g n) = n * χ g := by simp [ev]
theorem ev_eq (x) : ev χ x = ∑ g, x.coeff g * χ g := by simp [ev, MonoidAlgebra.lift_apply, Finsupp.sum_fintype]

theorem ev_sub (x) : ev χ x - (ev 1 x : ℤ) ∈ AugmentationIdeal₃ χ := by
  simpa [ev_eq, mul_sub] using (AugmentationIdeal₃ χ).sum_mem (t := .univ) fun g _ => mul_mem_left _ ((x.coeff g : ℤ) : A) (sub_one_mem_augmentationIdeal χ g)

theorem norm_mul_eq_zero_of_mem_augmentationIdeal (h : x ∈ AugmentationIdeal₃ χ) : nm χ * x = 0 := (AI_le_iff_sub_one_mem (I := LinearMap.ker (LinearMap.mulLeft A (nm χ)))).2 (fun g => by
  simpa [nm, mul_sub, Finset.sum_mul, sub_eq_zero] using Equiv.sum_comp (.mulRight g) χ) h

theorem mem_q {φ : Λ →+* A} {J : Ideal Λ} : Ideal.Quotient.mk b x ∈ J.map ((Ideal.Quotient.mk b).comp φ) ↔ x ∈ b ⊔ J.map φ := by
  rw [← map_map, mem_quotient_iff_mem_sup, sup_comm]

theorem dvd_coeff {n : ℕ} {x : MonoidAlgebra ℤ G} (h : x ∈ span {(n : MonoidAlgebra ℤ G)}) (g) : ((x.coeff g : ℤ) : A) ∈ b ⊔ span {(n : A)} := by
  obtain ⟨w, rfl⟩ := mem_span_singleton.1 h
  exact mem_of_dvd _ (by rw [MonoidAlgebra.natCast_def]; simp) self_mem

section
variable (h : FlatOver b χ)
include h

theorem natCast_regular_of_flatOver {n : ℕ} (hn : n ≠ 0) : Reg b (n : A) := fun z k => by
  have fl := (RingHom.flat_algebraMap_iff (R := ℤ)).2 inferInstance |>.comp h
  rw [← Quotient.eq_zero_iff_mem] at k ⊢
  simpa using colon_map fl (b := ⊥) (𝔰 := ⊥) (x := (n : ℤ)) (z := Ideal.Quotient.mk b z) (by simp [hn]) (by simpa using k)

theorem mk_mem_map_of_flatOver {n : ℕ} {a} {J : Ideal (MonoidAlgebra ℤ G)} (H : ∀ z, a * z ∈ span {(n : MonoidAlgebra ℤ G)} → z ∈ J)
    (k : ev χ a * x ∈ b ⊔ span {(n : A)}) : Ideal.Quotient.mk b x ∈ J.map ((Ideal.Quotient.mk b).comp (ev χ)) :=
  colon_map h H ((mem_q (x := ev χ a * x) (φ := ev χ)).2 (by simpa [map_span]))

theorem colon_norm_sup_span_natCast (n : ℕ) : Col (b ⊔ span {(n : A)}) (nm χ) (b ⊔ span {(n : A)} ⊔ AugmentationIdeal₃ χ) := fun x => by
  refine ⟨fun k => sup_le (α := Ideal A) (le_sup_left.trans le_sup_left) map_comap_le (mem_q.1 (mk_mem_map_of_flatOver h (n := n) (a := ∑ g, single g 1) (fun z hz => ?_) (by simpa [nm] using k))), fun k => ?_⟩
  · refine mem_comap.2 (Submodule.mem_sup.2 ⟨_, dvd_coeff hz 1, _, ev_sub z, ?_⟩)
    rw [ev_eq (χ := 1), ← Equiv.sum_comp (.inv G)]
    simp [Finset.sum_mul]
  · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 k
    rw [mul_add, norm_mul_eq_zero_of_mem_augmentationIdeal hv, add_zero]
    exact mul_mem_left _ _ hu

theorem colon_norm_eq_sup_augmentationIdeal : Col b (nm χ) (b ⊔ AugmentationIdeal₃ χ) := by simpa using colon_norm_sup_span_natCast h 0

theorem mem_sup_span_norm_of_invariant (n : ℕ) (k : ∀ g, (χ g - 1) * x ∈ b ⊔ span {(n : A)}) : x ∈ b ⊔ span {(n : A)} ⊔ span {nm χ} := by
  classical
  let K (g : G) : Ideal (MonoidAlgebra ℤ G) := Submodule.comap (LinearMap.mulLeft _ (single g 1 - 1)) (span {(n : MonoidAlgebra ℤ G)})
  have H (s : Finset G) : Ideal.Quotient.mk b x ∈ (s.inf K).map ((Ideal.Quotient.mk b).comp (ev χ)) := by
    let _ := ((Ideal.Quotient.mk b).comp (ev χ)).toAlgebra
    have : Module.Flat (MonoidAlgebra ℤ G) (A ⧸ b) := h
    induction s using Finset.induction with
    | empty => simp [Ideal.map_top]
    | insert g s _ ih =>
      rw [Finset.inf_insert]
      exact Common.mem_map_inf (mk_mem_map_of_flatOver h (n := n) (a := single g 1 - 1) (fun _ => id) (by simpa using k g)) ih
  refine sup_le (le_sup_left.trans le_sup_left) (map_le_of_le_comap fun z hz => mem_comap.2 (OneModule₂.mem_sup.2 ⟨z.coeff 1, ?_⟩)) (mem_q.1 (H .univ))
  rw [ev_eq, nm, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Ideal.sum_mem _ fun g hg => mem_of_dvd _ ⟨-χ g, by simp [sub_mul]; ring⟩ (dvd_coeff (x := (single g 1 - 1) * z) (Finset.inf_le (f := K) hg hz) g)
end

theorem exists_norm_mul_sub_mem (h : FlatOver (b ⊔ span {x}) χ) (a : Ann (b ⊔ span {(p : A)}) y x) {z} (k : nm χ * z ∈ b ⊔ span {(p : A)} ⊔ span {y}) :
    ∃ v, nm χ * (z - y * v) ∈ b ⊔ span {(p : A)} := by
  obtain ⟨w, hw⟩ := OneModule₂.mem_sup.1 k
  obtain ⟨v, hv⟩ := OneModule₂.mem_sup.1 (mem_sup_span_norm_of_invariant h (x := w) p fun g => by
    rw [sup_right_comm, ← a]
    exact mem_of_dvd _ ⟨1 - χ g, by linear_combination z * norm_mul_eq_zero_of_mem_augmentationIdeal (sub_one_mem_augmentationIdeal χ g)⟩ hw)
  rw [sup_right_comm, ← a] at hv
  exact ⟨v, by by_mem add_mem hw hv⟩

variable [IsLocalRing A] [IsNoetherianRing A]

theorem isCohenMacaulay_quotient_sup_augmentationIdeal (h : FlatOver b χ) (cm : IsCM (A ⧸ b)) : IsCM (A ⧸ b ⊔ AugmentationIdeal₃ χ) := by
  by_cases ne : b ⊔ AugmentationIdeal₃ χ = ⊤
  · rw [ne]; infer_instance
  have := loc_quot (ne_top_of_le_ne_top ne le_sup_left)
  have := IsNoetherianRing.of_finite ℤ (MonoidAlgebra ℤ G)
  have : IsCM ℤ := .of_maximal fun P _ => ArtinAllFields.RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _
  have e : (RingHom.ker (ev (1 : G →* ℤ))).map (ev χ) = AugmentationIdeal₃ χ := le_antisymm
    (map_le_of_le_comap fun z (h : ev _ z = 0) => by simpa [h] using ev_sub (χ := χ) z)
    (AI_le_iff_sub_one_mem.2 fun g => mem_eq (mem_map_of_mem (ev χ) (x := single g 1 - 1) (by simp)) (by simp))
  rw [← cm_sup, ← e, map_map]
  have su : Function.Surjective (ev (1 : G →* ℤ)) := fun n => ⟨n, by simp⟩
  refine cm_map (f := (Ideal.Quotient.mk b).comp (ev χ)) h (.of_equiv (RingHom.quotientKerEquivOfSurjective su).symm) fun k => ne ?_
  rw [← e, eq_top_iff_one, ← mem_q, k]
  trivial

variable (pr : p.Prime) (hp : (p : A) ∈ maximalIdeal A) (pg : IsPGroup p G)
include pr hp pg

theorem AI_le_maximalIdeal : AugmentationIdeal₃ χ ≤ maximalIdeal A := AI_le_iff_sub_one_mem.2 fun g =>
  let ⟨k, e⟩ := pg g
  IsPrime.mem_of_pow_mem inferInstance _ (root_mem (k := k) pr hp (by rw [← χ.map_pow, e, χ.map_one]))

theorem flatOver_of_colon_norm (reg : Reg b (p : A)) (h : ∀ z, nm χ * z ∈ b ⊔ span {(p : A)} → z ∈ b ⊔ span {(p : A)} ⊔ AugmentationIdeal₃ χ) : FlatOver b χ := by
  have := IsNoetherianRing.of_finite ℤ (MonoidAlgebra ℤ G)
  let 𝔪 := (maximalIdeal A).comap (ev χ)
  have m1 : (p : MonoidAlgebra ℤ G) ∈ 𝔪 := by rwa [mem_comap, map_natCast]
  have m2 (g) : single g 1 - 1 ∈ 𝔪 := mem_comap.2 (mem_eq (AI_le_maximalIdeal pr hp pg (sub_one_mem_augmentationIdeal χ g)) (by simp))
  refine flat_of_simple ((Ideal.Quotient.mk b).comp (ev χ)) 𝔪 (map_le_of_le_comap fun z hz => mem_comap.2 (mem_jacobson_bot.2 ?_))
    fun J k a le n ha => Ideal.Quotient.mk_surjective.forall.2 fun y hy => mem_q.2 ?_
  · rintro ⟨w⟩
    exact (mem_jacobson_bot.1 (maximalIdeal_le_jacobson _ hz) w).map (Ideal.Quotient.mk b)
  refine sup_le (α := Ideal A) (sup_le' le_sup_left (mem_sup_right (by simpa using mem_map_of_mem (ev χ) m1)))
    (AI_le_iff_sub_one_mem.2 fun g => mem_sup_right (by simpa using mem_map_of_mem (ev χ) (m2 g))) (h y ?_)
  obtain ⟨ℓ, l1, l2⟩ := exists_form J.toAddSubgroup (pow_pos pr.pos k) (fun x => by simpa using J.mul_mem_right x (le (pow_mem_pow m1 k))) n
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, c * ev χ x = ∑ g, ℓ (x * single g⁻¹ 1) * χ g := by
    refine ⟨∑ g, ℓ (single g⁻¹ 1) * χ g, fun x => ?_⟩
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => simp [mul_add, a, b, add_mul, Finset.sum_add_distrib]
    | single t n =>
      have (g : G) : ℓ (single g n) = n * ℓ (single g 1) := by rw [← smul_eq_mul, ← map_zsmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [Finset.sum_mul]
      exact Fintype.sum_equiv (.mulRight t) _ _ fun g => by simp [this]; ring
  have l3 {x} (hx : x ∈ J) (g) : ℓ x * χ g ∈ b ⊔ span {(p : A) ^ k} :=
    mul_mem_right _ _ (mem_of_dvd _ (by simpa using (Int.castRingHom A).map_dvd (l1 x hx)) self_mem)
  have e1 : c * (ev χ a * y) ∈ b ⊔ span {(p : A) ^ k} := sup_le (c := Submodule.comap (LinearMap.mulLeft A c) (b ⊔ span {(p : A) ^ k}))
    (fun _ h => mem_sup_left (b.mul_mem_left c h)) (map_le_of_le_comap fun x hx =>
      show c * ev χ x ∈ b ⊔ span {(p : A) ^ k} from hc x ▸ Ideal.sum_mem _ fun g _ => l3 (J.mul_mem_right _ hx) g) (mem_q.1 hy)
  have e2 : c * ev χ a - ℓ a * nm χ ∈ b ⊔ span {(p : A) ^ k} := by
    rw [hc, nm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Ideal.sum_mem _ fun g _ => by simpa [mul_sub, sub_mul] using l3 (ha _ (m2 g⁻¹)) g
  obtain ⟨w, hw⟩ := OneModule₂.mem_sup.1 (sub_mem e1 (mul_mem_left _ y e2))
  obtain ⟨m, hm⟩ := l1 _ (ha _ m1)
  rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hm
  have pr' := Nat.prime_iff_prime_int.1 pr
  obtain ⟨u, v, e⟩ := (pr'.coprime_iff_not_dvd (n := m)).2 (by rintro ⟨m, rfl⟩; exact l2 ⟨m, mul_left_cancel₀ pr'.1 (by rw [hm]; ring)⟩)
  apply_fun (Int.cast : ℤ → A) at hm e
  push_cast at hm e
  exact OneModule₂.mem_sup.2 ⟨v * w + u * nm χ * y, reg_pow reg k _ (mem_of_dvd _ ⟨p * v, by
    linear_combination -v * nm χ * y * hm - p ^ k * nm χ * y * e⟩ hw)⟩

theorem flatOver_sup_span_of_ann (h : FlatOver b χ) (h' : FlatOver (b ⊔ span {x}) χ) (a : Ann b y x) (reg : Reg (b ⊔ span {y}) (p : A)) : FlatOver (b ⊔ span {y}) χ := by
  refine flatOver_of_colon_norm pr hp pg reg fun z hz => ?_
  rw [sup_right_comm b] at hz ⊢
  rw [sup_right_comm]
  exact OneModule₂.mem_sup.2 ((exists_norm_mul_sub_mem h' (ann_mod a reg) hz).imp fun _ => (colon_norm_sup_span_natCast h p _).1)

theorem flatOver_sup_span_of_regular (h : FlatOver b χ) (reg : Reg (b ⊔ span {(p : A)}) y) : FlatOver (b ⊔ span {y}) χ :=
  have r := reg_swap hp (natCast_regular_of_flatOver h pr.ne_zero) reg
  flatOver_sup_span_of_ann pr hp pg h (by simpa) (ann_zero.2 r.1) r.2

theorem flatOver_of_exactPair (h : FlatOver (b ⊔ span {x}) χ) (m : x ∈ maximalIdeal A) (a : Ann b x y ∧ Ann b y x) (reg : Reg b (p : A)) :
    FlatOver b χ ∧ FlatOver (b ⊔ span {y}) χ := by
  suffices k : FlatOver b χ from ⟨k, flatOver_sup_span_of_ann pr hp pg k h a.2 (reg_col a.1 reg)⟩
  refine flatOver_of_colon_norm pr hp pg reg (le_of_nakayama (N := Submodule.comap (LinearMap.mulLeft A (nm χ)) (b ⊔ span {(p : A)})) (N' := b ⊔ span {(p : A)} ⊔ AugmentationIdeal₃ χ) m fun z (hz : nm χ * z ∈ b ⊔ span {(p : A)}) => ?_)
  have c := (colon_norm_sup_span_natCast h p z).1
  rw [sup_right_comm b, sup_right_comm _ _ (AugmentationIdeal₃ χ)] at c
  obtain ⟨w, hw⟩ := OneModule₂.mem_sup.1 (c (mem_sup_left hz))
  obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.1 hw
  obtain ⟨v, hv⟩ := exists_norm_mul_sub_mem h (ann_mod a.2 (reg_col a.1 reg)) (z := w) ((ann_mod a.1 (reg_col a.2 reg) _).1
    (mem_eq (sub_mem hz (mul_mem_left _ (nm χ) hs)) (by linear_combination nm χ * e - norm_mul_eq_zero_of_mem_augmentationIdeal ht)))
  exact ⟨w - y * v, hv, by by_mem add_mem hw (mem_sup_left (mem_sup_left (b.mul_mem_left v (ann_mul a.1))))⟩

end ArtinAllFields.CyclicPatchedModules.LocalRingTheory
