import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
namespace ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} {O Λ G : Type} [CommRing O] [CommRing Λ] [CA.IsCNL Λ] [Algebra O Λ] [CommGroup G] [TopologicalSpace G] {l l' : G → Λ}

theorem letter_sub (h : IsLetter l) (h' : IsLetter l') : IsLetter (l - l') := by simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem closed {I : Ideal Λ} {x : Λ} (h : ∀ n : ℕ, x ∈ I ⊔ maximalIdeal Λ ^ n) : x ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine ((maximalIdeal Λ).iInf_pow_smul_eq_bot_of_isLocalRing (M := Λ ⧸ I) Ideal.IsPrime.ne_top').le ((Submodule.mem_iInf _).2 fun n => ?_)
  rw [Ideal.smul_top_eq_map]
  exact Ideal.mem_quotient_iff_mem_sup.2 (sup_comm I _ ▸ h n)

variable [hG : IsFiniteZpModule p G]
include hG
theorem integ_sub (h : IsLetter l) (h' : IsLetter l') (μ : Iwasawa Λ G) : integ μ (l - l') = integ μ l - integ μ l' := by
  rw [eq_sub_iff_add_eq, ← (letter_sub h h').integ_add μ h', sub_add_cancel]
theorem integ_congr (h : IsLetter l) (h' : IsLetter l') (μ : Iwasawa Λ G) {I : Ideal Λ} (m : ∀ g, l g - l' g ∈ I) (e : integ μ l ∈ I) : integ μ l' ∈ I :=
  (I.sub_mem_iff_right e).1 (integ_sub h h' μ ▸ (letter_sub h h').integ_mem μ m)

theorem integ_mem_open (h : IsLetter l) (C : Submodule O Λ) {n : ℕ} (o : ∀ x ∈ maximalIdeal Λ ^ n, x ∈ C) (m : ∀ g, l g ∈ C) (j : Iwasawa O G) :
    integ (mapCoeff G (algebraMap O Λ) j) l ∈ C := by
  obtain ⟨U, hU⟩ := h n
  refine (C.sub_mem_iff_left (C.sum_mem fun g _ => ?_)).1 (o _ (h.integ_spec _ n U (fun g => l g.out) fun g => ?_))
  · dsimp only; rw [coeff_proj_mapCoeff, ← Algebra.smul_def]; exact C.smul_mem _ (m _)
  · simpa using hU (g : G ⧸ U.toSubgroup).out _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ U.toSubgroup)))

variable [IsLocalRing O]
theorem step (h : IsLetter l) (N W : Ideal Λ) {n : ℕ} (o : maximalIdeal Λ ^ n ≤ N) (hp : maximalIdeal O ≤ N.comap (algebraMap O Λ)) :
    ∃ l', IsLetter l' ∧ (∀ g, l g - l' g ∈ W) ∧ ∀ j : Iwasawa O G, integ (mapCoeff G (algebraMap O Λ) j) l' ∈ W ⊔ N → integ (mapCoeff G (algebraMap O Λ) j) l' ∈ N := by
  have t : Module.IsTorsionBySet O (Λ ⧸ N) (maximalIdeal O) := fun x a => by
    rw [Algebra.smul_def]; exact mul_eq_zero_of_left (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_comap.1 (hp a.2))) x
  have : IsSemisimpleModule O (Λ ⧸ N) := by
    let _ := t.module
    let _ := Ideal.Quotient.field (maximalIdeal O)
    exact t.isSemisimpleModule_iff.1 inferInstance
  obtain ⟨C, hC⟩ := exists_isCompl ((W.map (Ideal.Quotient.mk N)).restrictScalars O)
  have (x : Λ ⧸ N) : ∃ w ∈ W, x - Ideal.Quotient.mk N w ∈ C := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top.ge (x := x) trivial)
    obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
    exact ⟨w, hw, by simpa⟩
  choose w a b using this
  have k : IsLetter (l - fun g => w (Ideal.Quotient.mk N (l g))) := letter_sub h fun _ => (h n).imp fun U e g u m => by
    simp only [Ideal.Quotient.eq.2 (o (e g u m)), sub_self, zero_mem]
  refine ⟨_, k, fun g => by simp [a], fun j m => Ideal.Quotient.eq_zero_iff_mem.1 (hC.inf_eq_bot.le ⟨Ideal.mem_quotient_iff_mem_sup.2 m, ?_⟩)⟩
  exact integ_mem_open k (C.comap (Ideal.Quotient.mkₐ O N).toLinearMap) (n := n) (fun x m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 (o m)])
    (fun g => b (Ideal.Quotient.mk N (l g))) j

theorem exists_congr (h : IsLetter l) {𝔞 𝔟 : Ideal Λ} (le : 𝔞 ≤ 𝔟) (hp : maximalIdeal O ≤ 𝔞.comap (algebraMap O Λ)) :
    ∃ l', IsLetter l' ∧ (∀ g, l g - l' g ∈ 𝔟) ∧ ∀ j : Iwasawa O G, integ (mapCoeff G (algebraMap O Λ) j) l ∈ 𝔟 → integ (mapCoeff G (algebraMap O Λ) j) l' ∈ 𝔞 := by
  choose! s a b c using fun n (l : G → Λ) (h : IsLetter l) =>
    step h (𝔞 ⊔ maximalIdeal Λ ^ (n + 1)) (maximalIdeal Λ ^ n ⊓ 𝔟) le_sup_right (hp.trans (Ideal.comap_mono le_sup_left))
  let m (n : ℕ) : G → Λ := n.rec l s
  have m1 (n) : IsLetter (m n) := by induction n with | zero => exact h | succ n ih => exact a n _ ih
  have m2 (k n) (e : k ≤ n) (g) : m k g - m n g ∈ maximalIdeal Λ ^ k ⊓ 𝔟 := by
    induction n, e using Nat.le_induction with
    | base => simp
    | succ n e ih => exact sub_add_sub_cancel (m k g) _ _ ▸ add_mem ih (inf_le_inf_right _ (Ideal.pow_le_pow_right e) (b n _ (m1 n) g))
  choose L hL using fun g => Adic.exists_lim (maximalIdeal Λ) (m · g) fun k n e => (m2 k n e g).1
  have k : IsLetter L := fun n => (m1 n n).imp fun U e g u hu => by convert sub_mem (add_mem (e g u hu) (hL g n)) (hL (g * u) n) using 1; ring
  refine ⟨L, k, fun g => closed fun n => sub_add_sub_cancel (l g) (m n g) _ ▸ Submodule.add_mem_sup (m2 0 n n.zero_le g).2 (hL g n),
    fun j e => closed fun n => integ_congr (m1 n) k _ (fun g => Ideal.mem_sup_right (hL g n)) ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    refine c n _ (m1 n) j (integ_congr (m1 n) (m1 (n + 1)) _ (fun g => Ideal.mem_sup_left (b n _ (m1 n) g)) ?_)
    exact ((sup_inf_assoc_of_le _ le).le.trans (sup_le (le_sup_of_le_right le_sup_left) le_sup_left))
      ⟨ih, integ_congr h (m1 n) _ (fun g => (m2 0 n n.zero_le g).2) e⟩

end ArtinAllFields.CyclicPatchedModules.PolarWords
