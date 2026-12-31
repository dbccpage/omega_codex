import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearFormDefs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.LetterLinearForms
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} {A B Λ Λ' G G' : Type} [CommRing A] [CommRing B] [CommRing Λ] [CA.IsCNL Λ] [CommRing Λ'] [CA.IsCNL Λ']
  [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G'] {U V : OpenSubgroup G} {l : G → Λ}

def rs (c : G ⧸ U.toSubgroup → A) : Level A U →+ A :=
  .mk' (fun y => y.coeff.sum fun g a => a * c g) fun x y => by simp [Finsupp.sum_add_index', add_mul]
@[simp] theorem riemannSum_single₂ (c : G ⧸ U.toSubgroup → A) (g a) : rs c (.single g a) = a * c g := by simp [rs]

theorem riemannSum_sub_mem (J : Ideal A) {c : G ⧸ U.toSubgroup → A} {d : G ⧸ V.toSubgroup → A} {l : G → A} (h : ∀ g, l g - c g ∈ J)
    (h' : ∀ g, l g - d g ∈ J) (μ) : rs c (proj U μ) - rs d (proj V μ) ∈ J := by
  simp only [← Ideal.Quotient.eq] at h h' ⊢
  rw [← transition_proj (inf_le_left : U ⊓ V ≤ U), ← transition_proj (inf_le_right : U ⊓ V ≤ V)]
  induction proj (U ⊓ V) μ using Level.induction with
  | single g a => rw [transition_single, transition_single]; simp [← h, ← h']
  | add x y a b => simp only [map_add, a, b]

theorem exists_openSubgroup_sub_mem_pow (h : IsLetter l) (n : ℕ) : ∃ U : OpenSubgroup G, ∀ g : G, l g - l (g : G ⧸ U.toSubgroup).out ∈ maximalIdeal Λ ^ n :=
  (h n).imp fun U H g => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    simpa [e] using neg_mem (H g u u.2)

theorem step (c : G ⧸ U.toSubgroup → Λ) : IsLetter fun g : G => c g := fun _ => ⟨U, fun g h m => by
  simp only [QuotientGroup.mk_mul_of_mem (s := U.toSubgroup) g m, sub_self, zero_mem]⟩

theorem spec (h : IsLetter l) (μ : Iwasawa Λ G) : ∀ (n : ℕ) (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup → Λ),
    (∀ g : G, l g - c g ∈ maximalIdeal Λ ^ n) → integ μ l - rs c (proj U μ) ∈ maximalIdeal Λ ^ n := by
  choose V hV using exists_openSubgroup_sub_mem_pow h
  obtain ⟨r, hr⟩ := Adic.exists_lim (maximalIdeal Λ) (fun n => rs (fun g => l g.out) (proj (V n) μ))
    fun m n e => riemannSum_sub_mem _ (hV m) (fun g => Ideal.pow_le_pow_right e (hV n g)) μ
  refine Classical.epsilon_spec (p := fun r => ∀ (n : ℕ) (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup → Λ),
    (∀ g : G, l g - c g ∈ maximalIdeal Λ ^ n) → r - rs c (proj U μ) ∈ maximalIdeal Λ ^ n) ⟨r, fun n U c e => ?_⟩
  simpa using sub_mem (riemannSum_sub_mem _ (c := fun g => l g.out) (hV n) e μ) (hr n)

theorem riemann (h : IsLetter l) (n : ℕ) : ∃ U : OpenSubgroup G, ∀ μ, integ μ l - rs (fun g => l g.out) (proj U μ) ∈ maximalIdeal Λ ^ n :=
  (exists_openSubgroup_sub_mem_pow h n).imp fun U H μ => spec h μ n U _ H

theorem dirac (h : IsLetter l) (a : Λ) (g : G) : integ (algebraMap Λ _ a * of Λ g) l = a * l g := eq_of_forall_mk_eq (maximalIdeal Λ) fun n => by
  obtain ⟨U, H⟩ := exists_openSubgroup_sub_mem_pow h n
  rw [Ideal.Quotient.eq.2 (spec h _ n U (fun g => l g.out) H), map_mul, proj_algebraMap]
  simp [Ideal.Quotient.eq.2 (H g)]

structure Cont (F : Iwasawa A G → Λ) : Prop where
  map_add : ∀ x y, F (x + y) = F x + F y
  small : ∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ μ, proj U μ = 0 → F μ ∈ maximalIdeal Λ ^ n

theorem cont (h : IsLetter l) : Cont fun μ => integ μ l where
  map_add x y := eq_of_forall_mk_eq (maximalIdeal Λ) fun n => by
    obtain ⟨U, H⟩ := riemann h n
    simp only [← Ideal.Quotient.eq] at H
    simp only [H, map_add]
  small n := (riemann h n).imp fun U H μ e => by simpa [e] using H μ

theorem map_pow_mem (f : Λ →+* Λ') [IsLocalHom f] {n : ℕ} {x} (h : x ∈ maximalIdeal Λ ^ n) : f x ∈ maximalIdeal Λ' ^ n :=
  pow_le_comap (map_maximalIdeal_le f) n h

namespace Cont
variable {F F' : Iwasawa A G → Λ} (h : Cont F)
include h
theorem add (h' : Cont F') : Cont fun μ => F μ + F' μ := ⟨fun x y => by rw [h.1, h'.1]; ring, fun n => by
  obtain ⟨U, a⟩ := h.2 n
  obtain ⟨V, b⟩ := h'.2 n
  exact ⟨U ⊓ V, fun μ e => add_mem (a μ (by rw [← transition_proj (inf_le_left : U ⊓ V ≤ U), e, map_zero]))
    (b μ (by rw [← transition_proj (inf_le_right : U ⊓ V ≤ V), e, map_zero]))⟩⟩
theorem mul (c : Λ) : Cont fun μ => c * F μ :=
  ⟨fun x y => by rw [h.1, mul_add], fun n => (h.2 n).imp fun _ a μ e => Ideal.mul_mem_left _ _ (a μ e)⟩
theorem map (f : Λ →+* Λ') [IsLocalHom f] : Cont fun μ => f (F μ) :=
  ⟨by simp [h.1], fun n => (h.2 n).imp fun _ a μ e => map_pow_mem f (a μ e)⟩
theorem coeff (f : B →+* A) : Cont fun μ => F (mapCoeff G f μ) :=
  ⟨by simp [h.1], fun n => (h.2 n).imp fun _ a μ e => a _ (by simp [e])⟩
theorem shift (ν) : Cont fun μ => F (ν * μ) :=
  ⟨by simp [mul_add, h.1], fun n => (h.2 n).imp fun _ a μ e => a _ (by simp [e])⟩
theorem pushed (φ : G' →ₜ* G) : Cont fun μ => F (push A φ μ) := ⟨by simp [h.1], fun n => by
  obtain ⟨V, a⟩ := h.2 n
  obtain ⟨U, b⟩ := exists_level φ V
  exact ⟨U, fun μ e => a _ (by rw [proj_push φ U V b, e, map_zero])⟩⟩

theorem eq (h' : Cont F') (e : ∀ a g, F (algebraMap A _ a * of A g) = F' (algebraMap A _ a * of A g)) (μ) : F μ = F' μ := by
  refine sub_eq_zero.1 (Adic.eq_zero (maximalIdeal Λ) fun n => ?_)
  obtain ⟨U, H⟩ := (h.add (h'.mul (-1))).2 n
  obtain ⟨ν, a, b⟩ : ∃ ν, proj U ν = proj U μ ∧ F ν = F' ν := by
    induction proj U μ using Level.induction with
    | single g a => exact ⟨_, by rw [map_mul, proj_algebraMap]; simp, e a g⟩
    | add x y a b =>
      obtain ⟨x, rfl, a⟩ := a
      obtain ⟨y, rfl, b⟩ := b
      exact ⟨x + y, by simp, by rw [h.1, h'.1, a, b]⟩
  rw [← sub_add_cancel μ ν, h.1, h'.1, b]
  convert H (μ - ν) (by simp [a]) using 1; ring
end Cont

theorem mem_of_near {𝔟 : Ideal Λ} {x : Λ} (h : ∀ n : ℕ, ∃ y ∈ 𝔟, x - y ∈ maximalIdeal Λ ^ n) : x ∈ 𝔟 := by
  refine Ideal.Quotient.eq_zero_iff_mem.1 (IsHausdorff.haus' (I := maximalIdeal Λ) _ fun n => SModEq.zero.2 ?_)
  obtain ⟨y, a, b⟩ := h n
  convert Submodule.smul_mem_smul b (Submodule.mem_top (R := Λ) (x := (1 : Λ ⧸ 𝔟))) using 1
  simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 a]

theorem limit {ι : Type} (Q : ℕ → (ι → G → Λ) → Prop) (h0 : Q 0 0)
    (hs : ∀ n k, (∀ i, IsLetter (k i)) → Q n k → ∃ k' : ι → G → Λ, ((∀ i, IsLetter (k' i)) ∧ Q (n + 1) k') ∧ ∀ i g, k i g - k' i g ∈ maximalIdeal Λ ^ n) :
    ∃ k : ι → G → Λ, (∀ i, IsLetter (k i)) ∧ ∀ n, ∃ k' : ι → G → Λ, ((∀ i, IsLetter (k' i)) ∧ Q n k') ∧ ∀ i g, k' i g - k i g ∈ maximalIdeal Λ ^ n := by
  choose! s s1 s2 using hs
  let K : ℕ → ι → G → Λ := Nat.rec 0 s
  have h : ∀ n, (∀ i, IsLetter (K n i)) ∧ Q n (K n) := Nat.rec ⟨fun _ => step (U := ⊤) fun _ => 0, h0⟩ fun n h => s1 n _ h.1 h.2
  choose k hk using fun i g => Adic.exists_lim (maximalIdeal Λ) (K · i g) fun m n e => by
    induction n, e using Nat.le_induction with
    | base => simp
    | succ n e ih =>
      rw [← sub_add_sub_cancel _ (K n i g)]
      exact add_mem ih (Ideal.pow_le_pow_right e (s2 n _ (h n).1 (h n).2 i g))
  refine ⟨k, fun i n => ((h n).1 i n).imp fun U H g u m => ?_, fun n => ⟨K n, h n, fun i g => hk i g n⟩⟩
  convert add_mem (H g u m) (sub_mem (hk i g n) (hk i (g * u) n)) using 1; ring

variable [hG : IsFiniteZpModule p G]
include hG

theorem dual_eq_zero {μ : Iwasawa A G} (reg : μ ∈ nonZeroDivisors _) (φ : (G → A) →ₗ[A] A)
    (h : ∀ (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup → A), φ (fun g => rs (fun h : G ⧸ U.toSubgroup => c (g * h)) (proj U μ)) = 0) (c : G ⧸ U.toSubgroup → A) :
    φ (fun g => c g) = 0 := by
  classical
  have ex : ∀ {U : OpenSubgroup G} {x y : Level A U}, (∀ c, rs c x = rs c y) → x = y := fun {U x y} h => by
    have : ∀ (x : Level A U) g, rs (fun h => if h = g then 1 else 0) x = x.coeff g := by simp +contextual [rs]
    ext g; rw [← this, h, this]
  have : ∀ U : OpenSubgroup G, ∃ y : Level A U, ∀ c, rs c y = φ fun g => c g := fun U => by
    have := Fintype.ofFinite (G ⧸ U.toSubgroup)
    let ψ := φ ∘ₗ LinearMap.funLeft A A (QuotientGroup.mk (s := U.toSubgroup))
    refine ⟨∑ g, .single g (ψ fun j => if g = j then 1 else 0), fun c => .trans ?_ (ψ.pi_apply_eq_sum_univ c).symm⟩
    simp [mul_comm]
  choose y hy using this
  let ν := Iwasawa.mk y fun U V le => ex fun c => by
    rw [hy]
    refine .trans ?_ (hy U (c ∘ QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) le))
    induction y U using Level.induction with
    | single g a => rw [transition_single, riemannSum_single₂, riemannSum_single₂]; rfl
    | add x y a b => simp only [map_add, a, b]
  have : ν = 0 := reg.2 _ (Iwasawa.ext fun U => ex fun c => by
    rw [map_zero, map_zero, ← h U c, ← hy U fun g => rs (fun h => c (g * h)) (proj U μ), map_mul, proj_mk]
    induction y U using Level.induction with
    | single g a =>
      rw [riemannSum_single₂]
      induction proj U μ using Level.induction with
      | single g a => simp [mul_assoc]
      | add x y a b => simp only [mul_add, map_add, a, b]
    | add x y a b => simp only [add_mul, map_add, a, b])
  rw [← hy, show y U = proj U ν from rfl, this, map_zero, map_zero]

theorem exists_openSubgroup_pow_dvd_sub [Fact p.Prime] {f : G → ℤ_[p]} (h : Continuous f) (n : ℕ) : ∃ U : OpenSubgroup G, ∀ g, ∀ u ∈ U, (p : ℤ_[p]) ^ n ∣ f (g * u) - f g := by
  have o : IsOpen {z : G × G | (p : ℤ_[p]) ^ n ∣ f (z.2 * z.1) - f z.2} :=
    (IsFiniteZpModule.isClopen_dvd n).2.preimage (f := fun z : G × G => f (z.2 * z.1) - f z.2) (by fun_prop)
  obtain ⟨U, H⟩ := IsFiniteZpModule.exists_openSubgroup (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun u g => (p : ℤ_[p]) ^ n ∣ f (g * u) - f g) fun g _ => o.mem_nhds (by simp))
  exact ⟨U, fun g u m => H m g trivial⟩

omit hG in
theorem mem_of_dvd [PComplete p Λ] {n : ℕ} {x : Λ} (h : (p : Λ) ^ n ∣ x) : x ∈ maximalIdeal Λ ^ n :=
  Ideal.mem_of_dvd _ h (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p Λ) n)

omit hG in
theorem of_adicCont [IsLocalRing A] {χ : G →* Aˣ} (h : AdicCont (maximalIdeal A) χ) : IsLetter fun g => (χ g : A) := fun n =>
  (h n).imp fun U H g u m => by simpa [mul_sub] using Ideal.mul_mem_left _ (χ g : A) (H u m)

variable [PComplete p Λ']

theorem univ_cont : AdicCont (maximalIdeal _) (univChar Λ' G) := by
  rw [Iwasawa.maximalIdeal_eq]; exact adicCont_univChar G _ (PComplete.mem_maximalIdeal p Λ')

variable (x : Pt Λ' G Λ) [IsLocalHom x]

theorem chr_cont : AdicCont (maximalIdeal Λ) x.chr := univ_cont.map x (map_maximalIdeal_le x)

theorem cont_pt : Cont x := ⟨map_add x, fun n => (chr_cont x n).imp fun U H _ e =>
  (augIdeal_le (I := (maximalIdeal Λ ^ n).comap x)).2 (fun g m => by rw [Ideal.mem_comap, map_sub, map_one]; exact H g m) ((ker_proj U).le e)⟩

end ArtinAllFields.CyclicPatchedModules.LetterLinearForms
