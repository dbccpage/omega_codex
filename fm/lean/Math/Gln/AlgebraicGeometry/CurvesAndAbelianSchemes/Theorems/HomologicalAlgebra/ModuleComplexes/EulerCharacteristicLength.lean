import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_Module_forall_eq_zero_and_mem_range_of_isWeaklyRegular_complex

set_option autoImplicit false

universe u v

open TensorProduct
open RingTheory.Sequence Pointwise

namespace WeaklyRegularAcyclicity

variable {R : Type u} [CommRing R]

theorem reg_zero {M : Type v} [AddCommGroup M] [Module R M] {x : R} (h : IsSMulRegular M x) {m : M}
    (hm : x • m = 0) : m = 0 :=
  h (show x • m = x • 0 by rw [hm, smul_zero])

theorem mem_smul_top {M : Type v} [AddCommGroup M] [Module R M] {x : R} {m : M}
    (h : m ∈ x • (⊤ : Submodule R M)) : ∃ m' : M, x • m' = m := by
  obtain ⟨m', -, hm'⟩ := (Submodule.mem_smul_pointwise_iff_exists m x ⊤).mp h
  exact ⟨m', hm'⟩

theorem smul_mem_smul_top {M : Type v} [AddCommGroup M] [Module R M] (x : R) (m : M) :
    x • m ∈ x • (⊤ : Submodule R M) :=
  Submodule.smul_mem_pointwise_smul m x ⊤ trivial

noncomputable def dBar {K : ℕ → Type v} [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (d : ∀ i, K i →ₗ[R] K (i + 1)) (x : R) (i : ℕ) :
    QuotSMulTop x (K i) →ₗ[R] QuotSMulTop x (K (i + 1)) :=
  Submodule.mapQ _ _ (d i) (by
    rintro m hm
    obtain ⟨m', rfl⟩ := mem_smul_top hm
    show d i (x • m') ∈ x • (⊤ : Submodule R (K (i + 1)))
    rw [map_smul]
    exact smul_mem_smul_top x (d i m'))

theorem dBar_mk {K : ℕ → Type v} [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (d : ∀ i, K i →ₗ[R] K (i + 1)) (x : R) (i : ℕ) (m : K i) :
    dBar d x i (Submodule.Quotient.mk m) = Submodule.Quotient.mk (d i m) := rfl

theorem core : ∀ (rs : List R) (K : ℕ → Type v) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (d : ∀ i, K i →ₗ[R] K (i + 1)) (_hdd : ∀ i (m : K i), d (i + 1) (d i m) = 0)
    (_regularDiagonalElement : ∀ i, IsWeaklyRegular (K i) rs)
    (_htor0 : 0 < rs.length → ∃ N : ℕ, ∀ r ∈ Ideal.ofList rs ^ N, ∀ z : K 0, d 0 z = 0 → r • z = 0)
    (_htor : ∀ j : ℕ, j + 1 < rs.length → ∃ N : ℕ, ∀ r ∈ Ideal.ofList rs ^ N, ∀ z : K (j + 1),
      d (j + 1) z = 0 → r • z ∈ LinearMap.range (d j)),
    (0 < rs.length → ∀ z : K 0, d 0 z = 0 → z = 0) ∧
    (∀ j : ℕ, j + 1 < rs.length → ∀ z : K (j + 1), d (j + 1) z = 0 → z ∈ LinearMap.range (d j))
  | [] => by
    intro K _ _ d _ _ _ _
    exact ⟨fun h => absurd h (by simp), fun j h => absurd h (by simp)⟩
  | x :: t => by
    intro K _ _ d hdd hreg htor0 htor
    have hlen : (x :: t).length = t.length + 1 := rfl
    have hx : ∀ i, IsSMulRegular (K i) x := fun i => ((isWeaklyRegular_cons_iff (K i) x t).mp (hreg i)).1
    have ht : ∀ i, IsWeaklyRegular (QuotSMulTop x (K i)) t := fun i =>
      ((isWeaklyRegular_cons_iff (K i) x t).mp (hreg i)).2
    have hxI : x ∈ Ideal.ofList (x :: t) := by
      rw [Ideal.ofList_cons]; exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self x)

    have hxk : ∀ (i k : ℕ) (m : K i), x ^ k • m = 0 → m = 0 := by
      intro i k
      induction k with
      | zero => intro m hm; simpa using hm
      | succ k ih => intro m hm; rw [pow_succ, mul_smul] at hm; exact reg_zero (hx i) (ih _ hm)

    have hIle : ∀ a b : ℕ, Ideal.ofList t ^ (a + b) ≤ Ideal.ofList (x :: t) ^ a * Ideal.ofList (x :: t) ^ b := by
      intro a b
      rw [pow_add]
      exact Ideal.mul_mono (Ideal.pow_right_mono (by rw [Ideal.ofList_cons]; exact le_sup_right) _)
        (Ideal.pow_right_mono (by rw [Ideal.ofList_cons]; exact le_sup_right) _)

    have hddb : ∀ (i : ℕ) (m : QuotSMulTop x (K i)), dBar d x (i + 1) (dBar d x i m) = 0 := by
      intro i m
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [dBar_mk, dBar_mk, hdd, Submodule.Quotient.mk_zero]

    have htorb : ∀ j : ℕ, j + 1 < t.length → ∃ N : ℕ, ∀ r ∈ Ideal.ofList t ^ N,
        ∀ zb : QuotSMulTop x (K (j + 1)), dBar d x (j + 1) zb = 0 → r • zb ∈ LinearMap.range (dBar d x j) := by
      intro j hj
      obtain ⟨N₁, h₁⟩ := htor j (by rw [hlen]; omega)
      obtain ⟨N₂, h₂⟩ := htor (j + 1) (by rw [hlen]; omega)
      refine ⟨N₁ + N₂, fun r hr zb hzb => ?_⟩
      refine Submodule.mul_induction_on (hIle N₁ N₂ hr) (fun s hs r hr => ?_)
        (fun a b ha hb => by rw [add_smul]; exact Submodule.add_mem _ ha hb)
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ zb
      have hdb : d (j + 1) b ∈ x • (⊤ : Submodule R (K (j + 1 + 1))) := by
        rw [← Submodule.Quotient.mk_eq_zero, ← dBar_mk]; exact hzb
      obtain ⟨c, hc⟩ := mem_smul_top hdb
      have hdc : d (j + 1 + 1) c = 0 := reg_zero (hx _) (by rw [← map_smul, hc, hdd])
      obtain ⟨e, he⟩ := h₂ r hr c hdc
      have hda : d (j + 1) (r • b - x • e) = 0 := by
        rw [map_sub, map_smul, map_smul, he, ← hc, smul_comm, sub_self]
      obtain ⟨f, hf⟩ := h₁ s hs (r • b - x • e) hda
      refine ⟨Submodule.Quotient.mk f, ?_⟩
      rw [dBar_mk, hf, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      rw [Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨-(s • e), trivial, ?_⟩
      rw [smul_sub, mul_smul, smul_neg, smul_comm s x e]
      abel

    have htor0b : 0 < t.length → ∃ N : ℕ, ∀ r ∈ Ideal.ofList t ^ N,
        ∀ zb : QuotSMulTop x (K 0), dBar d x 0 zb = 0 → r • zb = 0 := by
      intro ht0
      obtain ⟨N₀, h₀⟩ := htor0 (by rw [hlen]; omega)
      obtain ⟨N₁, h₁⟩ := htor 0 (by rw [hlen]; omega)
      refine ⟨N₀ + N₁, fun r hr zb hzb => ?_⟩
      refine Submodule.mul_induction_on (hIle N₀ N₁ hr) (fun s hs r hr => ?_)
        (fun a b ha hb => by rw [add_smul, ha, hb, add_zero])
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ zb
      have hdb : d 0 b ∈ x • (⊤ : Submodule R (K (0 + 1))) := by
        rw [← Submodule.Quotient.mk_eq_zero, ← dBar_mk]; exact hzb
      obtain ⟨c, hc⟩ := mem_smul_top hdb
      have hdc : d (0 + 1) c = 0 := reg_zero (hx _) (by rw [← map_smul, hc, hdd])
      obtain ⟨e, he⟩ := h₁ r hr c hdc
      have hda : d 0 (r • b - x • e) = 0 := by
        rw [map_sub, map_smul, map_smul, he, ← hc, smul_comm, sub_self]
      have ha0 := h₀ s hs (r • b - x • e) hda
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨s • e, trivial, ?_⟩
      rw [smul_sub, sub_eq_zero, ← mul_smul, smul_comm s x e] at ha0
      exact ha0.symm

    have IH := core t (fun i => QuotSMulTop x (K i)) (fun i => dBar d x i) hddb ht htor0b htorb

    have hinj : ∀ j : ℕ, j < t.length → ∀ w : K (j + 1), d (j + 1) w = 0 →
        x • w ∈ LinearMap.range (d j) → w ∈ LinearMap.range (d j) := by
      intro j hj w hw hxw
      obtain ⟨u, hu⟩ := hxw
      have hub : dBar d x j (Submodule.Quotient.mk u) = 0 := by
        rw [dBar_mk, hu, Submodule.Quotient.mk_eq_zero]; exact smul_mem_smul_top x w
      cases j with
      | zero =>
        have h0 := IH.1 hj (Submodule.Quotient.mk u) hub
        rw [Submodule.Quotient.mk_eq_zero] at h0
        obtain ⟨v, hv⟩ := mem_smul_top h0
        refine ⟨v, hx _ ?_⟩
        show x • d 0 v = x • w
        rw [← map_smul, hv, hu]
      | succ j' =>
        obtain ⟨vb, hvb⟩ := IH.2 j' hj (Submodule.Quotient.mk u) hub
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ vb
        rw [dBar_mk] at hvb
        have hvu : d j' v - u ∈ x • (⊤ : Submodule R (K (j' + 1))) := (Submodule.Quotient.eq _).mp hvb
        obtain ⟨v', hv'⟩ := mem_smul_top hvu
        refine ⟨-v', hx _ ?_⟩
        show x • d (j' + 1) (-v') = x • w
        rw [map_neg, smul_neg, ← map_smul, hv', map_sub, hdd, zero_sub, neg_neg, hu]

    refine ⟨fun h0 z hz => ?_, fun j hj z hz => ?_⟩
    · obtain ⟨N, hN⟩ := htor0 h0
      exact hxk 0 N z (hN _ (Ideal.pow_mem_pow hxI N) z hz)
    have hj' : j < t.length := by rw [hlen] at hj; omega
    obtain ⟨N, hN⟩ := htor j hj
    have hpeel : ∀ k : ℕ, x ^ k • z ∈ LinearMap.range (d j) → z ∈ LinearMap.range (d j) := by
      intro k
      induction k with
      | zero => intro h; simpa using h
      | succ k ih =>
        intro h
        rw [pow_succ', mul_smul] at h
        exact ih (hinj j hj' _ (by rw [map_smul, hz, smul_zero]) h)
    exact hpeel N (hN _ (Ideal.pow_mem_pow hxI N) z hz)

theorem isWeaklyRegular_of_flat {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M] {rs : List R}
    (h : IsWeaklyRegular R rs) : IsWeaklyRegular M rs :=
  ((TensorProduct.lid R M).isWeaklyRegular_congr rs).mp h.isWeaklyRegular_rTensor

end WeaklyRegularAcyclicity

theorem solution
    (R : Type u) [CommRing R] (rs : List R)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (hreg : ∀ i, RingTheory.Sequence.IsWeaklyRegular (K i) rs)
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (htors0 : ∃ N : ℕ, ∀ a ∈ Ideal.ofList rs ^ N, ∀ z : K 0, δ 0 z = 0 → a • z = 0)
    (htors : ∀ i, ∃ N : ℕ, ∀ a ∈ Ideal.ofList rs ^ N, ∀ z : K (i + 1), δ (i + 1) z = 0 →
      a • z ∈ LinearMap.range (δ i)) :
    (0 < rs.length → ∀ z : K 0, δ 0 z = 0 → z = 0) ∧
      ∀ i : ℕ, i + 1 < rs.length → ∀ z : K (i + 1), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i) :=
  WeaklyRegularAcyclicity.core rs K δ (fun i m => by
      have h := congrArg (fun f => f m) (hdd i)
      simpa using h)
    hreg (fun _ => htors0) (fun j _ => htors j)
end S_Module_forall_eq_zero_and_mem_range_of_isWeaklyRegular_complex
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.forall_eq_zero_and_mem_range_of_isWeaklyRegular_complex
    (R : Type u) [CommRing R] (rs : List R)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (hreg : ∀ i, RingTheory.Sequence.IsWeaklyRegular (K i) rs)
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (htors0 : ∃ N : ℕ, ∀ a ∈ Ideal.ofList rs ^ N, ∀ z : K 0, δ 0 z = 0 → a • z = 0)
    (htors : ∀ i, ∃ N : ℕ, ∀ a ∈ Ideal.ofList rs ^ N, ∀ z : K (i + 1), δ (i + 1) z = 0 →
      a • z ∈ LinearMap.range (δ i)) :
    (0 < rs.length → ∀ z : K 0, δ 0 z = 0 → z = 0) ∧
      ∀ i : ℕ, i + 1 < rs.length → ∀ z : K (i + 1), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_forall_eq_zero_and_mem_range_of_isWeaklyRegular_complex.solution
end
section
namespace FermatProofs.S_Module_exists_surjective_linearMap_ext_of_exact_of_free

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace FreeResolutionExt

variable {R : Type u} [CommRing R]
variable (P : ℕ → Type u) [∀ n, AddCommGroup (P n)] [∀ n, Module R (P n)]
  (e : ∀ n, P (n + 1) →ₗ[R] P n) (hee : ∀ n, e n ∘ₗ e (n + 1) = 0)

noncomputable abbrev cx : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (P n)) (fun n => ModuleCat.ofHom (e n))
    (fun n => by
      ext x
      have := congrArg (fun φ : P (n + 1 + 1) →ₗ[R] P n => φ x) (hee n)
      simpa using this)

theorem chainComplex_of_d_succ (j : ℕ) :
    ChainComplex.of.d (fun n => ModuleCat.of R (P n)) (fun n => ModuleCat.ofHom (e n)) (j + 1) j =
      ModuleCat.ofHom (e j) :=
  ChainComplex.of_d _ _ j

theorem chainComplex_of_d_one_zero :
    ChainComplex.of.d (fun n => ModuleCat.of R (P n)) (fun n => ModuleCat.ofHom (e n)) 1 0 =
      ModuleCat.ofHom (e 0) :=
  chainComplex_of_d_succ P e 0

theorem chainComplex_of_d_add_two_add_one (m : ℕ) :
    ChainComplex.of.d (fun n => ModuleCat.of R (P n)) (fun n => ModuleCat.ofHom (e n)) (m + 2) (m + 1) =
      ModuleCat.ofHom (e (m + 1)) :=
  chainComplex_of_d_succ P e (m + 1)

theorem cx_d_one_zero : (cx P e hee).d 1 0 = ModuleCat.ofHom (e 0) := chainComplex_of_d_succ P e 0

theorem auxiliaryClaim (j : ℕ) : (cx P e hee).d (j + 1) j = ModuleCat.ofHom (e j) := chainComplex_of_d_succ P e j

variable (X : Type u) [AddCommGroup X] [Module R X] (π0 : P 0 →ₗ[R] X) (hπ0 : π0 ∘ₗ e 0 = 0)

noncomputable def aug :
    cx P e hee ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R X) :=
  ((cx P e hee).toSingle₀Equiv _).symm
    ⟨ModuleCat.ofHom π0, by
      rw [cx_d_one_zero]
      ext x
      simpa using congrArg (fun φ : P 1 →ₗ[R] X => φ x) hπ0⟩

theorem aug_f_zero : (aug P e hee X π0 hπ0).f 0 = ModuleCat.ofHom π0 := by
  simp [aug, ChainComplex.toSingle₀Equiv]

theorem quasiIso_aug (hex : ∀ n, LinearMap.ker (e n) = LinearMap.range (e (n + 1)))
    (hker : LinearMap.ker π0 = LinearMap.range (e 0)) (hsurj : Function.Surjective π0) :
    QuasiIso (aug P e hee X π0 hπ0) where
  quasiIsoAt m := by
    induction m with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂, aug_f_zero,
          HomologicalComplex.shortComplexFunctor'_obj_f]
        rw [chainComplex_of_d_one_zero]
        have h__af := hker.symm
        simp at h__af
        exact h__af
      · rw [ModuleCat.epi_iff_surjective]
        simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂, aug_f_zero]
        exact hsurj
    | succ m _ =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
          HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff_range_eq_ker]
      simp only [HomologicalComplex.shortComplexFunctor'_obj_f, HomologicalComplex.shortComplexFunctor'_obj_g]
      erw [chainComplex_of_d_add_two_add_one, chainComplex_of_d_succ]
      exact (hex m).symm

variable [∀ n, Module.Projective R (P n)]
variable (hex : ∀ n, LinearMap.ker (e n) = LinearMap.range (e (n + 1)))
    (hker : LinearMap.ker π0 = LinearMap.range (e 0)) (hsurj : Function.Surjective π0)

noncomputable def res : ProjectiveResolution (ModuleCat.of R X) where
  complex := cx P e hee
  projective n := (ModuleCat.of R (P n)).projective_of_categoryTheory_projective
  π := aug P e hee X π0 hπ0
  quasiIso := quasiIso_aug P e hee X π0 hπ0 hex hker hsurj

variable (M : Type u) [AddCommGroup M] [Module R M]

noncomputable def toExt (j : ℕ) (f : P j →ₗ[R] M) (hf : f ∘ₗ e j = 0) :
    Abelian.Ext.{u} (ModuleCat.of R X) (ModuleCat.of R M) j :=
  (res P e hee X π0 hπ0 hex hker hsurj).extMk (ModuleCat.ofHom f) (j + 1) rfl (by
    change (cx P e hee).d (j + 1) j ≫ ModuleCat.ofHom f = 0
    rw [auxiliaryClaim]
    ext x
    simpa using congrArg (fun φ : P (j + 1) →ₗ[R] M => φ x) hf)

theorem toExt_add (j : ℕ) (f g : P j →ₗ[R] M) (hf : f ∘ₗ e j = 0) (hg : g ∘ₗ e j = 0) :
    toExt P e hee X π0 hπ0 hex hker hsurj M j (f + g) (by rw [LinearMap.add_comp, hf, hg, add_zero]) =
      toExt P e hee X π0 hπ0 hex hker hsurj M j f hf + toExt P e hee X π0 hπ0 hex hker hsurj M j g hg := by
  unfold toExt
  rw [ProjectiveResolution.add_extMk]
  rfl

theorem toExt_smul (j : ℕ) (r : R) (f : P j →ₗ[R] M) (hf : f ∘ₗ e j = 0) :
    toExt P e hee X π0 hπ0 hex hker hsurj M j (r • f) (by rw [LinearMap.smul_comp, hf, smul_zero]) =
      r • toExt P e hee X π0 hπ0 hex hker hsurj M j f hf := by
  unfold toExt
  rw [Abelian.Ext.smul_eq_comp_mk₀, ProjectiveResolution.extMk_comp_mk₀]
  congr 1

theorem toExt_surjective (j : ℕ) (α : Abelian.Ext.{u} (ModuleCat.of R X) (ModuleCat.of R M) j) :
    ∃ (f : P j →ₗ[R] M) (hf : f ∘ₗ e j = 0), toExt P e hee X π0 hπ0 hex hker hsurj M j f hf = α := by
  obtain ⟨f', hf', h⟩ := (res P e hee X π0 hπ0 hex hker hsurj).extMk_surjective α (j + 1) rfl
  have hf'' : (cx P e hee).d (j + 1) j ≫ f' = 0 := hf'
  rw [auxiliaryClaim] at hf''
  refine ⟨f'.hom, ?_, ?_⟩
  · ext x
    have := congrArg (fun φ => ModuleCat.Hom.hom φ x) hf''
    simp at this
    exact this
  · exact h

theorem toExt_eq_zero_iff (p : ℕ) (f : P (p + 1) →ₗ[R] M) (hf : f ∘ₗ e (p + 1) = 0) :
    toExt P e hee X π0 hπ0 hex hker hsurj M (p + 1) f hf = 0 ↔
      ∃ ψ : P p →ₗ[R] M, f = ψ ∘ₗ e p := by
  unfold toExt
  rw [ProjectiveResolution.extMk_eq_zero_iff _ _ _ _ _ p rfl]
  change (∃ g : (cx P e hee).X p ⟶ ModuleCat.of R M, (cx P e hee).d (p + 1) p ≫ g = ModuleCat.ofHom f) ↔ _
  rw [auxiliaryClaim]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.hom, ?_⟩
    have := congrArg ModuleCat.Hom.hom hg
    simpa [ModuleCat.hom_comp] using this.symm
  · rintro ⟨ψ, rfl⟩
    exact ⟨ModuleCat.ofHom ψ, by ext x; simp⟩

end FreeResolutionExt

namespace ExtSurjectionCocycles

variable (R : Type u) [CommRing R]
variable (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]

def kc {a b : ℕ} (h : a = b) : K a ≃ₗ[R] K b := h ▸ LinearEquiv.refl R (K a)

@[scoped simp] theorem degreeCast_self_eq_refl {a : ℕ} (h : a = a) : kc R K h = LinearEquiv.refl R (K a) := rfl

@[scoped simp] theorem degreeCast_self_apply {a : ℕ} (h : a = a) (x : K a) : kc R K h x = x := rfl

@[scoped simp] theorem degreeCast_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : K a) :
    kc R K h2 (kc R K h1 x) = kc R K (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem degreeCast_symm {a b : ℕ} (h : a = b) : (kc R K h).symm = kc R K h.symm := by
  subst h; rfl

@[scoped simp] theorem degreeCast_symm_apply {a b : ℕ} (h : a = b) (y : K b) :
    (kc R K h).symm y = kc R K h.symm y := by
  subst h; rfl

variable (δ : ∀ i, K i →ₗ[R] K (i + 1))

@[scoped simp] theorem delta_degreeCast {a b : ℕ} (h : a = b) (x : K a) :
    δ b (kc R K h x) = kc R K (congrArg (fun t => t + 1) h) (δ a x) := by
  subst h; rfl

variable (n : ℕ)

def ee (j : ℕ) : K (n + 1 - (j + 1)) →ₗ[R] K (n + 1 - j) :=
  if hj : j ≤ n then
    (kc R K (show n - j + 1 = n + 1 - j by omega)).toLinearMap ∘ₗ δ (n - j) ∘ₗ
      (kc R K (show n + 1 - (j + 1) = n - j by omega)).toLinearMap
  else if (j - n) % 2 = 0 then (kc R K (show n + 1 - (j + 1) = n + 1 - j by omega)).toLinearMap
  else 0

theorem reversedDifferential_of_le {j : ℕ} (hj : j ≤ n) : ee R K δ n j =
    (kc R K (show n - j + 1 = n + 1 - j by omega)).toLinearMap ∘ₗ δ (n - j) ∘ₗ
      (kc R K (show n + 1 - (j + 1) = n - j by omega)).toLinearMap := by
  rw [ee, dif_pos hj]

theorem reversedDifferential_apply_of_le {j : ℕ} (hj : j ≤ n) (x : K (n + 1 - (j + 1))) : ee R K δ n j x =
    kc R K (show n - j + 1 = n + 1 - j by omega) (δ (n - j) (kc R K (show n + 1 - (j + 1) = n - j by omega) x)) := by
  rw [reversedDifferential_of_le R K δ n hj]; rfl

theorem reversedDifferential_of_gt_even {j : ℕ} (hj : n < j) (hp : (j - n) % 2 = 0) : ee R K δ n j =
    (kc R K (show n + 1 - (j + 1) = n + 1 - j by omega)).toLinearMap := by
  rw [ee, dif_neg (by omega), if_pos hp]

theorem reversedDifferential_of_gt_odd {j : ℕ} (hj : n < j) (hp : (j - n) % 2 = 1) : ee R K δ n j = 0 := by
  rw [ee, dif_neg (by omega), if_neg (by omega)]

variable (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)

include hdd in
theorem hdd' (i : ℕ) (x : K i) : δ (i + 1) (δ i x) = 0 :=
  congrArg (fun φ : K i →ₗ[R] K (i + 1 + 1) => φ x) (hdd i)

include hdd in
theorem reversedDifferential_comp_eq_zero (j : ℕ) : ee R K δ n j ∘ₗ ee R K δ n (j + 1) = 0 := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rcases Nat.lt_or_ge n (j + 1) with h | h
  ·
    rcases Nat.lt_or_ge n j with h' | h'
    ·
      by_cases hp : (j - n) % 2 = 0
      · rw [reversedDifferential_of_gt_odd R K δ n h (by omega), LinearMap.zero_apply, map_zero]
      · rw [reversedDifferential_of_gt_odd R K δ n h' (by omega), LinearMap.zero_apply]
    ·
      rw [reversedDifferential_of_gt_odd R K δ n h (by omega), LinearMap.zero_apply, map_zero]
  ·
    rw [reversedDifferential_apply_of_le R K δ n h, reversedDifferential_apply_of_le R K δ n (by omega)]
    simp [hdd' R K δ hdd]

variable (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ z : K 0, δ 0 z = 0 → z = 0)
  (hex : ∀ i, i < n → ∀ z : K (i + 1), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i))

include eq_zero_of_refineMap_eq_zero_of_cocycle in
theorem eq_zero_of_delta_eq_zero_of_degree_zero (a : ℕ) (ha : a = 0) (y : K a) (hy : δ a y = 0) : y = 0 := by
  subst ha; exact eq_zero_of_refineMap_eq_zero_of_cocycle y hy

include hex in
theorem aux_ex (a i : ℕ) (hi : i < n) (ha : a = i + 1) (y : K a) (hy : δ a y = 0) :
    ∃ w : K i, kc R K ha.symm (δ i w) = y := by
  subst ha
  obtain ⟨w, hw⟩ := hex i hi y hy
  exact ⟨w, by simpa using hw⟩

include hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex in
theorem ker_resolutionMap_eq_range (j : ℕ) : LinearMap.ker (ee R K δ n j) = LinearMap.range (ee R K δ n (j + 1)) := by
  apply le_antisymm
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    rcases Nat.lt_or_ge n (j + 1) with h | h
    · rcases Nat.lt_or_ge n j with h' | h'
      · by_cases hp : (j - n) % 2 = 0
        · rw [reversedDifferential_of_gt_even R K δ n h' hp] at hz
          have : z = 0 := by simpa using hz
          subst this; exact Submodule.zero_mem _
        · refine ⟨kc R K (show n + 1 - (j + 1) = n + 1 - (j + 1 + 1) by omega) z, ?_⟩
          rw [reversedDifferential_of_gt_even R K δ n h (by omega)]
          simp
      ·
        obtain rfl : n = j := by omega
        rw [reversedDifferential_apply_of_le R K δ n le_rfl] at hz
        have hz' := congrArg (kc R K (show n + 1 - n = n - n + 1 by omega)) hz
        rw [degreeCast_trans, degreeCast_self_apply, map_zero] at hz'
        have := eq_zero_of_delta_eq_zero_of_degree_zero R K δ eq_zero_of_refineMap_eq_zero_of_cocycle (n - n) (by omega) _ hz'
        have : z = 0 := by simpa using congrArg (kc R K (show n - n = n + 1 - (n + 1) by omega)) this
        subst this; exact Submodule.zero_mem _
    ·
      rw [reversedDifferential_apply_of_le R K δ n (by omega : j ≤ n)] at hz
      have hz' := congrArg (kc R K (show n + 1 - j = n - j + 1 by omega)) hz
      rw [degreeCast_trans, degreeCast_self_apply, map_zero] at hz'
      obtain ⟨w, hw⟩ := aux_ex R K δ n hex (n - j) (n - (j + 1)) (by omega) (by omega) _ hz'
      refine ⟨kc R K (show n - (j + 1) = n + 1 - (j + 1 + 1) by omega) w, ?_⟩
      rw [reversedDifferential_apply_of_le R K δ n h]
      have hw' := congrArg (kc R K (show n - j = n + 1 - (j + 1) by omega)) hw
      simp only [degreeCast_trans, degreeCast_self_apply] at hw'
      simpa using hw'
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, reversedDifferential_comp_eq_zero R K δ n hdd, LinearMap.zero_apply]

def pi0 : K (n + 1 - 0) →ₗ[R] K (n + 1) ⧸ LinearMap.range (δ n) :=
  (LinearMap.range (δ n)).mkQ ∘ₗ (kc R K (show n + 1 - 0 = n + 1 by omega)).toLinearMap

theorem aux_pi0 (a b : ℕ) (ha : a = n) (hb : b = n + 1) (h1 : a + 1 = b) (y : K a) :
    kc R K hb (kc R K h1 (δ a y)) ∈ LinearMap.range (δ n) := by
  subst ha; subst hb; exact ⟨y, by simp⟩

theorem aux_pi0' (a b : ℕ) (ha : a = n) (hb : b = n + 1) (h1 : a + 1 = b) (z : K b)
    (hz : kc R K hb z ∈ LinearMap.range (δ n)) : ∃ y : K a, kc R K h1 (δ a y) = z := by
  subst ha; subst hb
  obtain ⟨y, hy⟩ := hz
  exact ⟨y, by simpa using hy⟩

theorem augmentation_comp_resolutionMap : pi0 R K δ n ∘ₗ ee R K δ n 0 = 0 := by
  ext x
  simp only [pi0, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply,
    reversedDifferential_apply_of_le R K δ n (Nat.zero_le n), Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact aux_pi0 R K δ n (n - 0) (n + 1 - 0) (by omega) (by omega) (by omega) _

theorem ker_pi0 : LinearMap.ker (pi0 R K δ n) = LinearMap.range (ee R K δ n 0) := by
  ext z
  simp only [pi0, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := aux_pi0' R K δ n (n - 0) (n + 1 - 0) (by omega) (by omega) (by omega) z hz
    refine ⟨kc R K (show n - 0 = n + 1 - 1 by omega) y, ?_⟩
    rw [reversedDifferential_apply_of_le R K δ n (Nat.zero_le n)]
    simpa using hy
  · rintro ⟨x, rfl⟩
    rw [reversedDifferential_apply_of_le R K δ n (Nat.zero_le n)]
    exact aux_pi0 R K δ n (n - 0) (n + 1 - 0) (by omega) (by omega) (by omega) _

theorem pi0_surjective : Function.Surjective (pi0 R K δ n) :=
  (Submodule.mkQ_surjective _).comp (kc R K (show n + 1 - 0 = n + 1 by omega)).surjective

end ExtSurjectionCocycles
p2m_reactivate "FermatProofs.S_Module_exists_surjective_linearMap_ext_of_exact_of_free.ExtSurjectionCocycles"

namespace FreeResolutionExt

theorem toExt_congr {R : Type u} [CommRing R]
    (P : ℕ → Type u) [∀ n, AddCommGroup (P n)] [∀ n, Module R (P n)]
    (e : ∀ n, P (n + 1) →ₗ[R] P n) (hee : ∀ n, e n ∘ₗ e (n + 1) = 0)
    (X : Type u) [AddCommGroup X] [Module R X] (π0 : P 0 →ₗ[R] X) (hπ0 : π0 ∘ₗ e 0 = 0)
    [∀ n, Module.Projective R (P n)]
    (hex : ∀ n, LinearMap.ker (e n) = LinearMap.range (e (n + 1)))
    (hker : LinearMap.ker π0 = LinearMap.range (e 0)) (hsurj : Function.Surjective π0)
    (M : Type u) [AddCommGroup M] [Module R M] (j : ℕ) {F G : P j →ₗ[R] M} (h : F = G)
    (hF : F ∘ₗ e j = 0) (hG : G ∘ₗ e j = 0) :
    toExt P e hee X π0 hπ0 hex hker hsurj M j F hF = toExt P e hee X π0 hπ0 hex hker hsurj M j G hG := by
  subst h; rfl

end FreeResolutionExt
p2m_reactivate "FermatProofs.S_Module_exists_surjective_linearMap_ext_of_exact_of_free.ExtSurjectionCocycles"

namespace ExtSurjectionCocycles

variable (R : Type u) [CommRing R]
variable (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)] [∀ i, Module.Free R (K i)]
variable (δ : ∀ i, K i →ₗ[R] K (i + 1)) (n : ℕ)
  (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
  (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ z : K 0, δ 0 z = 0 → z = 0)
  (hex : ∀ i, i < n → ∀ z : K (i + 1), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i))
variable (M : Type u) [AddCommGroup M] [Module R M]

scoped instance projP (j : ℕ) : Module.Projective R (K (n + 1 - j)) := Module.Projective.of_free

noncomputable def TE (j : ℕ) (f : K (n + 1 - j) →ₗ[R] M) (hf : f ∘ₗ ee R K δ n j = 0) :
    Abelian.Ext.{u} (ModuleCat.of R (K (n + 1) ⧸ LinearMap.range (δ n))) (ModuleCat.of R M) j :=
  FreeResolutionExt.toExt (fun j => K (n + 1 - j)) (ee R K δ n) (reversedDifferential_comp_eq_zero R K δ n hdd)
    (K (n + 1) ⧸ LinearMap.range (δ n)) (pi0 R K δ n) (augmentation_comp_resolutionMap R K δ n)
    (ker_resolutionMap_eq_range R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex) (ker_pi0 R K δ n) (pi0_surjective R K δ n) M j f hf

theorem cocycleToExt_congr (j : ℕ) {F G : K (n + 1 - j) →ₗ[R] M} (h : F = G)
    (hF : F ∘ₗ ee R K δ n j = 0) (hG : G ∘ₗ ee R K δ n j = 0) :
    TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M j F hF = TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M j G hG := by
  subst h; rfl

theorem inducedMap_add₂ (j : ℕ) (f g : K (n + 1 - j) →ₗ[R] M) (hf : f ∘ₗ ee R K δ n j = 0)
    (hg : g ∘ₗ ee R K δ n j = 0) (hfg : (f + g) ∘ₗ ee R K δ n j = 0) :
    TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M j (f + g) hfg =
      TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M j f hf + TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M j g hg :=
  FreeResolutionExt.toExt_add ..

theorem inducedMap_smul (j : ℕ) (r : R) (f : K (n + 1 - j) →ₗ[R] M) (hf : f ∘ₗ ee R K δ n j = 0)
    (hrf : (r • f) ∘ₗ ee R K δ n j = 0) :
    TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M j (r • f) hrf = r • TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M j f hf :=
  FreeResolutionExt.toExt_smul ..

theorem cocycleToExt_surjective (j : ℕ)
    (α : Abelian.Ext.{u} (ModuleCat.of R (K (n + 1) ⧸ LinearMap.range (δ n))) (ModuleCat.of R M) j) :
    ∃ (f : K (n + 1 - j) →ₗ[R] M) (hf : f ∘ₗ ee R K δ n j = 0), TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M j f hf = α := by
  obtain ⟨f, hf, h⟩ := FreeResolutionExt.toExt_surjective (fun j => K (n + 1 - j)) (ee R K δ n) (reversedDifferential_comp_eq_zero R K δ n hdd)
    (K (n + 1) ⧸ LinearMap.range (δ n)) (pi0 R K δ n) (augmentation_comp_resolutionMap R K δ n)
    (ker_resolutionMap_eq_range R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex) (ker_pi0 R K δ n) (pi0_surjective R K δ n) M j α
  exact ⟨f, hf, h⟩

theorem cocycleToExt_eq_zero_iff (p : ℕ) (f : K (n + 1 - (p + 1)) →ₗ[R] M) (hf : f ∘ₗ ee R K δ n (p + 1) = 0) :
    TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) f hf = 0 ↔ ∃ ψ : K (n + 1 - p) →ₗ[R] M, f = ψ ∘ₗ ee R K δ n p :=
  FreeResolutionExt.toExt_eq_zero_iff ..

omit hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex

omit [∀ i, Module.Free R (K i)] in
theorem aux_top (a c b : ℕ) (ha : 0 = a) (hc : 0 = c) (hb : c + 1 = b) (h2 : a = c)
    (f : K 0 →ₗ[R] M) :
    (∃ ψ : K b →ₗ[R] M, f ∘ₗ (kc R K ha).symm.toLinearMap =
        ψ ∘ₗ ((kc R K hb).toLinearMap ∘ₗ δ c ∘ₗ (kc R K h2).toLinearMap)) ↔
      ∃ ψ' : K 1 →ₗ[R] M, ψ' ∘ₗ δ 0 = f := by
  subst ha; subst hc; subst hb
  simp only [degreeCast_self_eq_refl, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
    LinearMap.id_comp]
  exact ⟨fun ⟨ψ, h⟩ => ⟨ψ, h.symm⟩, fun ⟨ψ, h⟩ => ⟨ψ, h.symm⟩⟩

omit [∀ i, Module.Free R (K i)] in
theorem comp_cast_differential_eq_zero_of_cocycle (i c a d : ℕ) (hc : i = c) (hd : i = d) (ha : i + 1 = a) (h1 : c + 1 = a) (h2 : d = c)
    (φ : K (i + 1) →ₗ[R] M) (hφ : φ ∘ₗ δ i = 0) :
    (φ ∘ₗ (kc R K ha).symm.toLinearMap) ∘ₗ ((kc R K h1).toLinearMap ∘ₗ δ c ∘ₗ (kc R K h2).toLinearMap) = 0 := by
  subst hc; subst hd; subst ha
  simpa only [degreeCast_self_eq_refl, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
    LinearMap.id_comp] using hφ

omit [∀ i, Module.Free R (K i)] in
theorem cocycle_of_comp_cast_differential_eq_zero (i c a d : ℕ) (hc : i = c) (hd : i = d) (ha : i + 1 = a) (h1 : c + 1 = a) (h2 : d = c)
    (F : K a →ₗ[R] M) (hF : F ∘ₗ ((kc R K h1).toLinearMap ∘ₗ δ c ∘ₗ (kc R K h2).toLinearMap) = 0) :
    (F ∘ₗ (kc R K ha).toLinearMap) ∘ₗ δ i = 0 := by
  subst hc; subst hd; subst ha
  simpa only [degreeCast_self_eq_refl, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
    LinearMap.id_comp] using hF

omit [∀ i, Module.Free R (K i)] in
theorem aux_ker (i a c b : ℕ) (ha : i + 1 = a) (hc : i + 1 = c) (hb : c + 1 = b) (h2 : a = c)
    (φ : K (i + 1) →ₗ[R] M) :
    (∃ ψ : K b →ₗ[R] M, φ ∘ₗ (kc R K ha).symm.toLinearMap =
        ψ ∘ₗ ((kc R K hb).toLinearMap ∘ₗ δ c ∘ₗ (kc R K h2).toLinearMap)) ↔
      ∃ ψ' : K (i + 2) →ₗ[R] M, φ = ψ' ∘ₗ δ (i + 1) := by
  subst ha; subst hc; subst hb
  simp only [degreeCast_self_eq_refl, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
    LinearMap.id_comp]

end ExtSurjectionCocycles
p2m_reactivate "FermatProofs.S_Module_exists_surjective_linearMap_ext_of_exact_of_free.ExtSurjectionCocycles"

open ExtSurjectionCocycles in
theorem solution
    (R : Type u) [CommRing R] (n : ℕ)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)] [∀ i, Module.Free R (K i)]
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ z : K 0, δ 0 z = 0 → z = 0)
    (hex : ∀ i, i < n → ∀ z : K (i + 1), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i))
    (M : Type u) [AddCommGroup M] [Module R M] :
    (∃ π : (K 0 →ₗ[R] M) →ₗ[R]
        Abelian.Ext (ModuleCat.of R (K (n + 1) ⧸ LinearMap.range (δ n))) (ModuleCat.of R M) (n + 1),
      Function.Surjective π ∧ LinearMap.ker π = LinearMap.range (LinearMap.lcomp R M (δ 0))) ∧
    ∀ i : ℕ, i < n →
      ∃ π : LinearMap.ker (LinearMap.lcomp R M (δ i) : (K (i + 1) →ₗ[R] M) →ₗ[R] (K i →ₗ[R] M)) →ₗ[R]
          Abelian.Ext (ModuleCat.of R (K (n + 1) ⧸ LinearMap.range (δ n))) (ModuleCat.of R M) (n - i),
        Function.Surjective π ∧
          ∀ φ, π φ = 0 ↔ ∃ ψ : K (i + 2) →ₗ[R] M, (φ : K (i + 1) →ₗ[R] M) = ψ ∘ₗ δ (i + 1) := by
  constructor
  ·
    let c0 : K 0 ≃ₗ[R] K (n + 1 - (n + 1)) := kc R K (by omega)
    have hz : ee R K δ n (n + 1) = 0 := reversedDifferential_of_gt_odd R K δ n (Nat.lt_succ_self n) (by omega)
    have hcoc : ∀ f : K 0 →ₗ[R] M, (f ∘ₗ c0.symm.toLinearMap) ∘ₗ ee R K δ n (n + 1) = 0 := fun f => by
      rw [hz, LinearMap.comp_zero]
    let π : (K 0 →ₗ[R] M) →ₗ[R]
        Abelian.Ext (ModuleCat.of R (K (n + 1) ⧸ LinearMap.range (δ n))) (ModuleCat.of R M) (n + 1) :=
      { toFun := fun f => TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (n + 1) (f ∘ₗ c0.symm.toLinearMap) (hcoc f)
        map_add' := fun f g => by
          rw [← inducedMap_add₂ R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (n + 1) _ _ (hcoc f) (hcoc g)
            (by rw [← LinearMap.add_comp]; exact hcoc (f + g))]
          exact cocycleToExt_congr R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (n + 1) (LinearMap.add_comp _ _ _) _ _
        map_smul' := fun r f => by
          simp only [RingHom.id_apply]
          rw [← inducedMap_smul R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (n + 1) r _ (hcoc f)
            (by rw [← LinearMap.smul_comp]; exact hcoc (r • f))]
          exact cocycleToExt_congr R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (n + 1) (LinearMap.smul_comp _ _ _) _ _ }
    refine ⟨π, ?_, ?_⟩
    · intro α
      obtain ⟨F, hF, hFa⟩ := cocycleToExt_surjective R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (n + 1) α
      refine ⟨F ∘ₗ c0.toLinearMap, ?_⟩
      change TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (n + 1) ((F ∘ₗ c0.toLinearMap) ∘ₗ c0.symm.toLinearMap)
        (hcoc (F ∘ₗ c0.toLinearMap)) = α
      rw [← hFa]
      exact cocycleToExt_congr R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (n + 1) (by ext x; simp) _ _
    · ext f
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      change TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (n + 1) (f ∘ₗ c0.symm.toLinearMap) (hcoc f) = 0 ↔ _
      rw [cocycleToExt_eq_zero_iff, reversedDifferential_of_le R K δ n le_rfl]
      exact aux_top R K δ M (n + 1 - (n + 1)) (n - n) (n + 1 - n) (by omega) (by omega) (by omega)
        (by omega) f
  · intro i hi
    obtain ⟨p, hp⟩ : ∃ p, n - i = p + 1 := ⟨n - i - 1, by omega⟩
    rw [hp]
    let cA : K (i + 1) ≃ₗ[R] K (n + 1 - (p + 1)) := kc R K (by omega)
    have hcoc : ∀ φ : LinearMap.ker (LinearMap.lcomp R M (δ i) : (K (i + 1) →ₗ[R] M) →ₗ[R] (K i →ₗ[R] M)),
        ((φ : K (i + 1) →ₗ[R] M) ∘ₗ cA.symm.toLinearMap) ∘ₗ ee R K δ n (p + 1) = 0 := fun φ => by
      rw [reversedDifferential_of_le R K δ n (by omega : p + 1 ≤ n)]
      exact comp_cast_differential_eq_zero_of_cocycle R K δ M i (n - (p + 1)) (n + 1 - (p + 1)) (n + 1 - (p + 1 + 1)) (by omega) (by omega)
        (by omega) (by omega) (by omega) φ (LinearMap.mem_ker.mp φ.2)
    let π : LinearMap.ker (LinearMap.lcomp R M (δ i) : (K (i + 1) →ₗ[R] M) →ₗ[R] (K i →ₗ[R] M)) →ₗ[R]
        Abelian.Ext (ModuleCat.of R (K (n + 1) ⧸ LinearMap.range (δ n))) (ModuleCat.of R M) (p + 1) :=
      { toFun := fun φ => TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) ((φ : K (i + 1) →ₗ[R] M) ∘ₗ cA.symm.toLinearMap) (hcoc φ)
        map_add' := fun φ ψ => by
          rw [← inducedMap_add₂ R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) _ _ (hcoc φ) (hcoc ψ)
            (by rw [← LinearMap.add_comp, ← Submodule.coe_add]; exact hcoc (φ + ψ))]
          exact cocycleToExt_congr R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) (by rw [Submodule.coe_add, LinearMap.add_comp]) _ _
        map_smul' := fun r φ => by
          simp only [RingHom.id_apply]
          rw [← inducedMap_smul R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) r _ (hcoc φ)
            (by rw [← LinearMap.smul_comp, ← Submodule.coe_smul]; exact hcoc (r • φ))]
          exact cocycleToExt_congr R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) (by rw [Submodule.coe_smul, LinearMap.smul_comp]) _ _ }
    refine ⟨π, ?_, ?_⟩
    · intro α
      obtain ⟨F, hF, hFa⟩ := cocycleToExt_surjective R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) α
      have hF' : (F ∘ₗ cA.toLinearMap) ∘ₗ δ i = 0 := by
        rw [reversedDifferential_of_le R K δ n (by omega : p + 1 ≤ n)] at hF
        exact cocycle_of_comp_cast_differential_eq_zero R K δ M i (n - (p + 1)) (n + 1 - (p + 1)) (n + 1 - (p + 1 + 1)) (by omega) (by omega)
          (by omega) (by omega) (by omega) F hF
      refine ⟨⟨F ∘ₗ cA.toLinearMap, LinearMap.mem_ker.mpr hF'⟩, ?_⟩
      change TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) ((F ∘ₗ cA.toLinearMap) ∘ₗ cA.symm.toLinearMap)
        (hcoc ⟨F ∘ₗ cA.toLinearMap, LinearMap.mem_ker.mpr hF'⟩) = α
      rw [← hFa]
      exact cocycleToExt_congr R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) (by ext x; simp) _ _
    · intro φ
      change TE R K δ n hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex M (p + 1) ((φ : K (i + 1) →ₗ[R] M) ∘ₗ cA.symm.toLinearMap) (hcoc φ) = 0 ↔ _
      rw [cocycleToExt_eq_zero_iff, reversedDifferential_of_le R K δ n (by omega : p ≤ n)]
      exact aux_ker R K δ M i (n + 1 - (p + 1)) (n - p) (n + 1 - p) (by omega) (by omega) (by omega)
        (by omega) φ
end S_Module_exists_surjective_linearMap_ext_of_exact_of_free
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory

theorem Module.exists_surjective_linearMap_ext_of_exact_of_free
    (R : Type u) [CommRing R] (n : ℕ)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)] [∀ i, Module.Free R (K i)]
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ z : K 0, δ 0 z = 0 → z = 0)
    (hex : ∀ i, i < n → ∀ z : K (i + 1), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i))
    (M : Type u) [AddCommGroup M] [Module R M] :
    (∃ π : (K 0 →ₗ[R] M) →ₗ[R]
        Abelian.Ext (ModuleCat.of R (K (n + 1) ⧸ LinearMap.range (δ n))) (ModuleCat.of R M) (n + 1),
      Function.Surjective π ∧ LinearMap.ker π = LinearMap.range (LinearMap.lcomp R M (δ 0))) ∧
    ∀ i : ℕ, i < n →
      ∃ π : LinearMap.ker (LinearMap.lcomp R M (δ i) : (K (i + 1) →ₗ[R] M) →ₗ[R] (K i →ₗ[R] M)) →ₗ[R]
          Abelian.Ext (ModuleCat.of R (K (n + 1) ⧸ LinearMap.range (δ n))) (ModuleCat.of R M) (n - i),
        Function.Surjective π ∧
          ∀ φ, π φ = 0 ↔ ∃ ψ : K (i + 2) →ₗ[R] M, (φ : K (i + 1) →ₗ[R] M) = ψ ∘ₗ δ (i + 1) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_exists_surjective_linearMap_ext_of_exact_of_free.solution
end
section
namespace FermatProofs.S_Module_subsingleton_ext_and_length_ext_eq_length_of_isWeaklyRegular_of_ofList_eq_maximalIdeal

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence IsLocalRing Pointwise

namespace ExtLengthRegularSequence

variable {R : Type u} [CommRing R]

noncomputable def postL {X Y Z : ModuleCat.{u} R} {n : ℕ} (β : Ext Y Z n) {a b : ℕ} (h : a + n = b) :
    Ext X Y a →ₗ[R] Ext X Z b where
  toFun e := e.comp β h
  map_add' e₁ e₂ := Ext.add_comp e₁ e₂ β h
  map_smul' r e := by simp [Ext.smul_comp]

noncomputable def preL {X Y Z : ModuleCat.{u} R} {n : ℕ} (α : Ext X Y n) {a b : ℕ} (h : n + a = b) :
    Ext Y Z a →ₗ[R] Ext X Z b where
  toFun e := α.comp e h
  map_add' e₁ e₂ := Ext.comp_add α e₁ e₂ h
  map_smul' r e := by simp [Ext.comp_smul]

@[scoped simp] theorem postL_apply {X Y Z : ModuleCat.{u} R} {n : ℕ} (β : Ext Y Z n) {a b : ℕ} (h : a + n = b)
    (e : Ext X Y a) : postL (X := X) β h e = e.comp β h := rfl
@[scoped simp] theorem extPrecompLinear_apply {X Y Z : ModuleCat.{u} R} {n : ℕ} (α : Ext X Y n) {a b : ℕ} (h : n + a = b)
    (e : Ext Y Z a) : preL (Z := Z) α h e = α.comp e h := rfl

noncomputable def ext0Equiv (N M : ModuleCat.{u} R) : Ext N M 0 ≃ₗ[R] (N →ₗ[R] M) :=
  (Ext.linearEquiv₀ (R := R) : Ext N M 0 ≃ₗ[R] (N ⟶ M)).trans
    (ModuleCat.homLinearEquiv (S := R) : (N ⟶ M) ≃ₗ[R] (N →ₗ[R] M))

section Rees

variable (N M : ModuleCat.{u} R) (x : R)

noncomputable abbrev gL (n : ℕ) : Ext N M n →ₗ[R] Ext N (ModuleCat.of R (QuotSMulTop x M)) n :=
  postL (Ext.mk₀ (M.smulShortComplex x).g) (add_zero n)

noncomputable abbrev dL (hx : IsSMulRegular M x) (n : ℕ) :
    Ext N (ModuleCat.of R (QuotSMulTop x M)) n →ₗ[R] Ext N M (n + 1) :=
  postL hx.smulShortComplex_shortExact.extClass (rfl : n + 1 = n + 1)

theorem comp_f_eq_zero (hN : x ∈ Module.annihilator R N) (n : ℕ) (e : Ext N M n) :
    e.comp (Ext.mk₀ (M.smulShortComplex x).f) (add_zero n) = 0 := by
  have h := Ext.postcomp_smul_id_eq_zero_of_mem_annihilator (M := M) hN n
  have h2 : (M.smulShortComplex x).f = x • 𝟙 M := rfl
  rw [h2]
  have := congrArg (fun φ => (AddCommGrpCat.Hom.hom φ) e) h
  simp at this
  exact this

theorem gL_injective (hx : IsSMulRegular M x) (hN : x ∈ Module.annihilator R N) (n : ℕ) :
    Function.Injective (gL N M x n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro e he
  have he' : e.comp (Ext.mk₀ (M.smulShortComplex x).g) (add_zero n) = 0 := he
  obtain ⟨e₁, rfl⟩ := Ext.covariant_sequence_exact₂ N hx.smulShortComplex_shortExact e he'
  exact comp_f_eq_zero N M x hN n e₁

theorem extConnectingMap_surjective (hx : IsSMulRegular M x) (hN : x ∈ Module.annihilator R N) (n : ℕ) :
    Function.Surjective (dL N M x hx n) := by
  intro e
  obtain ⟨e₃, he₃⟩ := Ext.covariant_sequence_exact₁ N hx.smulShortComplex_shortExact e
    (comp_f_eq_zero N M x hN (n + 1) e) rfl
  exact ⟨e₃, he₃⟩

theorem exact_extMap_connectingMap (hx : IsSMulRegular M x) (n : ℕ) :
    Function.Exact (gL N M x n) (dL N M x hx n) := by
  have := Ext.covariant_sequence_exact₃' N hx.smulShortComplex_shortExact n (n + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  exact this

theorem extConnectingMap_bijective (hx : IsSMulRegular M x) (hN : x ∈ Module.annihilator R N) (n : ℕ)
    (h0 : Subsingleton (Ext N M n)) : Function.Bijective (dL N M x hx n) := by
  refine ⟨?_, extConnectingMap_surjective N M x hx hN n⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro e he
  rw [LinearMap.mem_ker] at he
  obtain ⟨e', rfl⟩ := (exact_extMap_connectingMap N M x hx n e).mp he
  haveI := h0
  rw [Subsingleton.elim e' 0, map_zero]

end Rees

theorem ext_along_sequence (N : ModuleCat.{u} R) :
    ∀ (rs : List R) (M : ModuleCat.{u} R), IsWeaklyRegular M rs →
      (∀ r ∈ rs, r ∈ Module.annihilator R N) →
      (∀ i : ℕ, i < rs.length → Subsingleton (Ext N M i)) ∧
        Nonempty (Ext N M rs.length ≃ₗ[R] (N →ₗ[R] (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M))))
  | [], M, _, _ => by
    refine ⟨fun i hi => absurd hi (by simp), ⟨?_⟩⟩
    have q : (M : Type u) ≃ₗ[R] (M ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R M)) :=
      (Submodule.quotEquivOfEqBot _ (by simp)).symm
    have q' : (N →ₗ[R] M) ≃ₗ[R] (N →ₗ[R] (M ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R M))) :=
      LinearEquiv.congrRight q
    exact (ext0Equiv N M).trans q'
  | x :: t, M, hreg, hann => by
    have hx : IsSMulRegular M x := ((isWeaklyRegular_cons_iff M x t).mp hreg).1
    have ht : IsWeaklyRegular (ModuleCat.of R (QuotSMulTop x M)) t :=
      ((isWeaklyRegular_cons_iff M x t).mp hreg).2
    have hxN : x ∈ Module.annihilator R N := hann x (by simp)
    obtain ⟨IH1, ⟨IH2⟩⟩ := ext_along_sequence N t (ModuleCat.of R (QuotSMulTop x M)) ht
      (fun r hr => hann r (by simp [hr]))

    have van : ∀ i : ℕ, i < t.length + 1 → Subsingleton (Ext N M i) := by
      intro i hi
      cases i with
      | zero =>
        have : Subsingleton (N →ₗ[R] M) := hx.linearMap_subsingleton_of_mem_annihilator hxN
        exact (ext0Equiv N M).toEquiv.subsingleton_congr.mpr this
      | succ j =>
        have hj : j < t.length := by lia
        have := IH1 j hj
        exact (extConnectingMap_surjective N M x hx hxN j).subsingleton
    refine ⟨by simpa using van, ⟨?_⟩⟩
    have hb := extConnectingMap_bijective N M x hx hxN t.length (van t.length (by lia))
    have q' : (N →ₗ[R] (QuotSMulTop x M ⧸ (Ideal.ofList t • ⊤ : Submodule R (QuotSMulTop x M)))) ≃ₗ[R]
        (N →ₗ[R] (M ⧸ (Ideal.ofList (x :: t) • ⊤ : Submodule R M))) :=
      LinearEquiv.congrRight (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x t).symm
    have e1 : Ext N M (t.length + 1) ≃ₗ[R] Ext N (ModuleCat.of R (QuotSMulTop x M)) t.length :=
      (LinearEquiv.ofBijective _ hb).symm
    exact (e1.trans IH2).trans q'

noncomputable def extCongrLeft {X X' Y : ModuleCat.{u} R} (e : X ≅ X') (n : ℕ) : Ext X' Y n ≃ₗ[R] Ext X Y n where
  toLinearMap := preL (Ext.mk₀ e.hom) (zero_add n)
  invFun := preL (Ext.mk₀ e.inv) (zero_add n)
  left_inv a := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp a (zero_add n)) (zero_add n) = a
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  right_inv a := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp a (zero_add n)) (zero_add n) = a
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]

section Main

variable (R) [IsNoetherianRing R] [IsLocalRing R]

abbrev κ : ModuleCat.{u} R := ModuleCat.of R (R ⧸ maximalIdeal R)

abbrev R₀ : ModuleCat.{u} R := ModuleCat.of R R

def Good (g : ℕ) (X : ModuleCat.{u} R) : Prop :=
  (∀ i : ℕ, i ≠ g → Subsingleton (Ext X (R₀ R) i)) ∧
    Module.length R (Ext X (R₀ R) g) = Module.length R X

variable {R}

theorem good_of_iso {g : ℕ} {X X' : ModuleCat.{u} R} (e : X ≅ X') (h : Good R g X') : Good R g X := by
  refine ⟨fun i hi => (extCongrLeft e i).symm.toEquiv.subsingleton_congr.mpr (h.1 i hi), ?_⟩
  rw [← (extCongrLeft (Y := R₀ R) e g).length_eq, h.2, e.toLinearEquiv.length_eq]

theorem good_zero {g : ℕ} {X : ModuleCat.{u} R} (h : Subsingleton X) : Good R g X := by
  have hz : Limits.IsZero X := ModuleCat.isZero_of_subsingleton X
  have hp := hz.hasProjectiveDimensionLT_zero
  have hall : ∀ i : ℕ, Subsingleton (Ext X (R₀ R) i) := fun i =>
    HasProjectiveDimensionLT.subsingleton X 0 i (Nat.zero_le i) (R₀ R)
  refine ⟨fun i _ => hall i, ?_⟩
  haveI := hall g
  rw [Module.length_eq_zero, Module.length_eq_zero]

theorem length_κ : Module.length R (R ⧸ maximalIdeal R) = 1 := by
  haveI : IsSimpleModule R (R ⧸ maximalIdeal R) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, maximalIdeal.isMaximal R, ⟨LinearEquiv.refl R _⟩⟩
  exact Module.length_eq_one R _

noncomputable def homκEquiv : ((R ⧸ maximalIdeal R) →ₗ[R] (R ⧸ maximalIdeal R)) ≃ₗ[R] (R ⧸ maximalIdeal R) := by
  refine (LinearEquiv.ofBijective (LinearMap.mul R (R ⧸ maximalIdeal R)) ⟨?_, ?_⟩).symm
  · intro a b hab
    have := congrArg (fun φ : (R ⧸ maximalIdeal R) →ₗ[R] (R ⧸ maximalIdeal R) => φ 1) hab
    simpa using this
  · intro φ
    refine ⟨φ 1, ?_⟩
    apply LinearMap.ext
    intro c
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h1 : (Ideal.Quotient.mk (maximalIdeal R) c) = c • (1 : R ⧸ maximalIdeal R) := by
      rw [Algebra.smul_def, mul_one]; rfl
    conv_rhs => rw [h1, map_smul]
    simp [Algebra.smul_def, mul_comm]

theorem good_κ (rs : List R) (hreg : IsWeaklyRegular R rs)
    (hmax : Ideal.ofList rs = maximalIdeal R) : Good R rs.length (κ R) := by
  have hann : ∀ r ∈ rs, r ∈ Module.annihilator R (κ R) := by
    intro r hr
    have hr' : r ∈ maximalIdeal R := by
      rw [← hmax]; exact Ideal.subset_span hr
    change r ∈ Module.annihilator R (R ⧸ maximalIdeal R)
    rw [Ideal.annihilator_quotient]
    exact hr'
  have hreg' : IsWeaklyRegular (R₀ R) rs := hreg
  obtain ⟨hlow, ⟨etop⟩⟩ := ext_along_sequence (κ R) rs (R₀ R) hreg' hann

  have hq : (Ideal.ofList rs • ⊤ : Submodule R R) = maximalIdeal R := by
    rw [smul_eq_mul, Ideal.mul_top, hmax]
  have etop' : Ext (κ R) (R₀ R) rs.length ≃ₗ[R] (R ⧸ maximalIdeal R) :=
    etop.trans ((LinearEquiv.congrRight (Submodule.quotEquivOfEq _ _ hq)).trans homκEquiv)

  have hregR : IsRegular R rs := by
    refine ⟨hreg, ?_⟩
    rw [smul_eq_mul, Ideal.mul_top, hmax]
    exact (maximalIdeal.isMaximal R).ne_top.symm
  have hpd := ModuleCat.projectiveDimension_quotient_eq_length.{u} rs hregR
  have hlt : HasProjectiveDimensionLT (ModuleCat.of R (Shrink.{u} (R ⧸ Ideal.ofList rs))) (rs.length + 1) := by
    have := (projectiveDimension_le_iff (ModuleCat.of R (Shrink.{u} (R ⧸ Ideal.ofList rs))) rs.length).mp hpd.le
    exact this
  have eκ : (κ R) ≅ ModuleCat.of R (Shrink.{u} (R ⧸ Ideal.ofList rs)) :=
    ((Submodule.quotEquivOfEq _ _ hmax.symm).trans (Shrink.linearEquiv R (R ⧸ Ideal.ofList rs)).symm).toModuleIso
  have hltκ : HasProjectiveDimensionLT (κ R) (rs.length + 1) := hasProjectiveDimensionLT_of_iso eκ.symm _
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases Nat.lt_or_gt_of_ne hi with h | h
    · exact hlow i h
    · exact HasProjectiveDimensionLT.subsingleton (κ R) (rs.length + 1) i h (R₀ R)
  · rw [etop'.length_eq, length_κ]

theorem good_X₂ {g : ℕ} {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (h1 : Good R g S.X₁) (h3 : Good R g S.X₃) : Good R g S.X₂ := by

  let a : ∀ i : ℕ, Ext S.X₃ (R₀ R) i →ₗ[R] Ext S.X₂ (R₀ R) i := fun i => preL (Ext.mk₀ S.g) (zero_add i)
  let b : ∀ i : ℕ, Ext S.X₂ (R₀ R) i →ₗ[R] Ext S.X₁ (R₀ R) i := fun i => preL (Ext.mk₀ S.f) (zero_add i)
  let c : ∀ i : ℕ, Ext S.X₁ (R₀ R) i →ₗ[R] Ext S.X₃ (R₀ R) (i + 1) :=
    fun i => preL hS.extClass (add_comm 1 i)
  have hab : ∀ i, Function.Exact (a i) (b i) := fun i => by
    have := Ext.contravariant_sequence_exact₂' hS (R₀ R) i
    rw [ShortComplex.ab_exact_iff_function_exact] at this
    exact this
  have hbc : ∀ i, Function.Exact (b i) (c i) := fun i => by
    have := Ext.contravariant_sequence_exact₁' hS (R₀ R) i (i + 1) (add_comm 1 i)
    rw [ShortComplex.ab_exact_iff_function_exact] at this
    exact this
  have hca : ∀ i, Function.Exact (c i) (a (i + 1)) := fun i => by
    have := Ext.contravariant_sequence_exact₃' hS (R₀ R) i (i + 1) (add_comm 1 i)
    rw [ShortComplex.ab_exact_iff_function_exact] at this
    exact this
  have ha0 : Function.Injective (a 0) := by
    haveI := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi (R₀ R) S.g

  have hainj : ∀ i, (∀ j, j + 1 = i → Subsingleton (Ext S.X₁ (R₀ R) j)) → Function.Injective (a i) := by
    intro i hi
    cases i with
    | zero => exact ha0
    | succ j =>
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro e he
      obtain ⟨e', rfl⟩ := (hca j e).mp he
      haveI := hi j rfl
      rw [Subsingleton.elim e' 0, map_zero]

  have hbsurj : ∀ i, Subsingleton (Ext S.X₃ (R₀ R) (i + 1)) → Function.Surjective (b i) := by
    intro i hi e
    exact (hbc i e).mp (Subsingleton.elim _ _)
  refine ⟨fun i hi => ?_, ?_⟩
  ·
    haveI := h1.1 i hi
    haveI := h3.1 i hi
    refine ⟨fun e e' => ?_⟩
    obtain ⟨f, rfl⟩ := (hab i e).mp (Subsingleton.elim _ _)
    obtain ⟨f', rfl⟩ := (hab i e').mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim f f']
  ·
    have hinj : Function.Injective (a g) := hainj g (fun j hj => h1.1 j (by lia))
    have hsurj : Function.Surjective (b g) := hbsurj g (h3.1 (g + 1) (by lia))
    rw [Module.length_eq_add_of_exact (a g) (b g) hinj hsurj (hab g), h1.2, h3.2]

    have hf : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
    have hg : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
    have hfg : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    rw [Module.length_eq_add_of_exact S.f.hom S.g.hom hf hg hfg, add_comm]

theorem isFiniteLength_of_tors (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (htors : ∃ k : ℕ, ∀ a ∈ maximalIdeal R ^ k, ∀ z : N, a • z = 0) : IsFiniteLength R N := by
  obtain ⟨k, hk⟩ := htors

  have hk' : ∀ a ∈ maximalIdeal R ^ (k + 1), ∀ z : N, a • z = 0 := fun a ha z =>
    hk a (Ideal.pow_le_pow_right (Nat.le_succ k) ha) z

  have hmin : maximalIdeal R ∈ (maximalIdeal R ^ (k + 1)).minimalPrimes := by
    refine ⟨⟨(maximalIdeal.isMaximal R).isPrime, Ideal.pow_le_self (Nat.succ_ne_zero k)⟩, ?_⟩
    rintro q ⟨hq, hkq⟩ -
    haveI := hq
    exact Ideal.IsPrime.le_of_pow_le hkq
  haveI hI : IsArtinianRing (R ⧸ maximalIdeal R ^ (k + 1)) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hmin
  have hT : Module.IsTorsionBySet R N (↑(maximalIdeal R ^ (k + 1)) : Set R) := by
    rintro z ⟨a, ha⟩
    exact hk' a ha z
  letI : Module (R ⧸ maximalIdeal R ^ (k + 1)) N := hT.module
  haveI : IsScalarTower R (R ⧸ maximalIdeal R ^ (k + 1)) N := hT.isScalarTower
  haveI : Module.Finite (R ⧸ maximalIdeal R ^ (k + 1)) N :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R ^ (k + 1)) N
  haveI : IsArtinian (R ⧸ maximalIdeal R ^ (k + 1)) N := isArtinian_of_fg_of_artinian'
  have hlen : Module.length R N = Module.length (R ⧸ maximalIdeal R ^ (k + 1)) N :=
    Module.length_eq_of_surjective (M := N) Ideal.Quotient.mk_surjective
  rw [← Module.length_ne_top_iff, hlen]
  exact Module.length_ne_top

theorem good_of_isFiniteLength (rs : List R) (hreg : IsWeaklyRegular R rs)
    (hmax : Ideal.ofList rs = maximalIdeal R)
    (N : Type u) [AddCommGroup N] [Module R N] (hN : IsFiniteLength R N) :
    Good R rs.length (ModuleCat.of R N) := by
  obtain ⟨s, hs_bot, hs_top⟩ := isFiniteLength_iff_exists_compositionSeries.mp hN
  suffices H : ∀ k, Good R rs.length (ModuleCat.of R (s k)) by
    have htop := H (Fin.last _)
    rw [← RelSeries.last, hs_top] at htop
    exact good_of_iso (Submodule.topEquiv.symm.toModuleIso) htop
  intro k
  induction k using Fin.induction with
  | zero =>
    rw [← RelSeries.head, hs_bot]
    exact good_zero (by change Subsingleton (⊥ : Submodule R N); infer_instance)
  | succ i hi =>
    have hcov : s (Fin.castSucc i) ⋖ s i.succ := s.step i

    let f : s (Fin.castSucc i) →ₗ[R] s i.succ := Submodule.inclusion hcov.le
    have key : IsSimpleModule R (s i.succ ⧸ LinearMap.range f) := by
      rw [Submodule.range_inclusion, ← covBy_iff_quot_is_simple hcov.le]; exact hcov
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp key
    rw [eq_maximalIdeal hm] at e
    let g : s i.succ →ₗ[R] (R ⧸ maximalIdeal R) := e.toLinearMap ∘ₗ (LinearMap.range f).mkQ
    have hf : Function.Injective f := Submodule.inclusion_injective _
    have hg : Function.Surjective g := e.surjective.comp (Submodule.mkQ_surjective _)
    have hfg : Function.Exact f g :=
      LinearMap.exact_iff.mpr ((e.ker_comp (LinearMap.range f).mkQ).trans (LinearMap.range f).ker_mkQ)
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
        ext x; exact hfg.apply_apply_eq_zero x)
    have hS : S.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr hfg
        mono_f := (ModuleCat.mono_iff_injective S.f).mpr hf
        epi_g := (ModuleCat.epi_iff_surjective S.g).mpr hg }
    exact good_X₂ hS hi (good_κ rs hreg hmax)

end Main

end ExtLengthRegularSequence
p2m_reactivate "FermatProofs.S_Module_subsingleton_ext_and_length_ext_eq_length_of_isWeaklyRegular_of_ofList_eq_maximalIdeal.ExtLengthRegularSequence"

open ExtLengthRegularSequence in

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (rs : List R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R rs)
    (hmax : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (htors : ∃ k : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal R ^ k, ∀ z : N, a • z = 0) :
    (∀ i : ℕ, i ≠ rs.length → Subsingleton (Abelian.Ext (ModuleCat.of R N) (ModuleCat.of R R) i)) ∧
      Module.length R (Abelian.Ext (ModuleCat.of R N) (ModuleCat.of R R) rs.length) = Module.length R N :=
  good_of_isFiniteLength rs hreg hmax N (isFiniteLength_of_tors N htors)
end S_Module_subsingleton_ext_and_length_ext_eq_length_of_isWeaklyRegular_of_ofList_eq_maximalIdeal
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory

theorem Module.subsingleton_ext_and_length_ext_eq_length_of_isWeaklyRegular_of_ofList_eq_maximalIdeal
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (rs : List R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R rs)
    (hmax : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (htors : ∃ k : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal R ^ k, ∀ z : N, a • z = 0) :
    (∀ i : ℕ, i ≠ rs.length → Subsingleton (Abelian.Ext (ModuleCat.of R N) (ModuleCat.of R R) i)) ∧
      Module.length R (Abelian.Ext (ModuleCat.of R N) (ModuleCat.of R R) rs.length) = Module.length R N := by p2m_exact_reverting @_root_.FermatProofs.S_Module_subsingleton_ext_and_length_ext_eq_length_of_isWeaklyRegular_of_ofList_eq_maximalIdeal.solution
end
section
namespace FermatProofs.S_Module_length_quotient_range_eq_length_dual_quotient_of_isRegular_of_exact

set_option autoImplicit false

universe u

open TensorProduct
open CategoryTheory

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (n : ℕ) (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (hlen : rs.length = n + 1)
    (hmax : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Free R (K i)]
    (hbdd : ∀ i, n + 1 < i → Subsingleton (K i))
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ z : K 0, δ 0 z = 0 → z = 0)
    (hex : ∀ i, i < n → ∀ z : K (i + 1), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i))
    (htors : ∃ N : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal R ^ N, ∀ q : K (n + 1) ⧸ LinearMap.range (δ n), a • q = 0) :
    Module.length R (K (n + 1) ⧸ LinearMap.range (δ n)) =
      Module.length R (Module.Dual R (K 0) ⧸ LinearMap.range (δ 0).dualMap) := by

  obtain ⟨⟨π, hπsurj, hπker⟩, -⟩ :=
    Module.exists_surjective_linearMap_ext_of_exact_of_free R n K δ hdd eq_zero_of_refineMap_eq_zero_of_cocycle hex R

  obtain ⟨-, hlenExt⟩ :=
    Module.subsingleton_ext_and_length_ext_eq_length_of_isWeaklyRegular_of_ofList_eq_maximalIdeal R rs
      hreg.toIsWeaklyRegular hmax (K (n + 1) ⧸ LinearMap.range (δ n)) htors
  rw [hlen] at hlenExt
  rw [← hlenExt, ← LinearEquiv.length_eq (π.quotKerEquivOfSurjective hπsurj), hπker]
  rfl
end S_Module_length_quotient_range_eq_length_dual_quotient_of_isRegular_of_exact
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.length_quotient_range_eq_length_dual_quotient_of_isRegular_of_exact
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (n : ℕ) (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (hlen : rs.length = n + 1)
    (hmax : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Free R (K i)]
    (hbdd : ∀ i, n + 1 < i → Subsingleton (K i))
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ z : K 0, δ 0 z = 0 → z = 0)
    (hex : ∀ i, i < n → ∀ z : K (i + 1), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i))
    (htors : ∃ N : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal R ^ N, ∀ q : K (n + 1) ⧸ LinearMap.range (δ n), a • q = 0) :
    Module.length R (K (n + 1) ⧸ LinearMap.range (δ n)) =
      Module.length R (Module.Dual R (K 0) ⧸ LinearMap.range (δ 0).dualMap) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_length_quotient_range_eq_length_dual_quotient_of_isRegular_of_exact.solution
end
section
namespace FermatProofs.S_Module_exists_hom_dual_quotient_range_dualMap_linearEquiv_ker_lTensor_natural

set_option autoImplicit false

universe u

open TensorProduct

namespace HomDualCokernelKernel

variable {R : Type u} [CommRing R]

section one
variable {K : Type u} [AddCommGroup K] [Module R K] [Module.Finite R K] [Module.Free R K]

noncomputable def Φ (B : Type u) [AddCommGroup B] [Module R B] :
    B ⊗[R] K ≃ₗ[R] (Module.Dual R K →ₗ[R] B) :=
  (TensorProduct.comm R B K).trans
    ((TensorProduct.congr (Module.evalEquiv R K) (LinearEquiv.refl R B)).trans
      (dualTensorHomEquiv R (Module.Dual R K) B))

theorem Φ_tmul (B : Type u) [AddCommGroup B] [Module R B] (b : B) (x : K) (φ : Module.Dual R K) :
    Φ B (b ⊗ₜ[R] x) φ = φ x • b := by
  simp [Φ, dualTensorHomEquivOfBasis_apply, dualTensorHom_apply]

theorem Φ_apply_eq_rid_lTensor (B : Type u) [AddCommGroup B] [Module R B] (s : B ⊗[R] K) (φ : Module.Dual R K) :
    Φ B s φ = TensorProduct.rid R B (φ.lTensor B s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b x => rw [Φ_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht, map_add, map_add]

theorem Φ_naturality (B B' : Type u) [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
    (u : B →ₗ[R] B') (s : B ⊗[R] K) : Φ B' (u.rTensor K s) = u ∘ₗ Φ B s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    apply LinearMap.ext; intro φ
    rw [LinearMap.rTensor_tmul, Φ_tmul, LinearMap.comp_apply, Φ_tmul, map_smul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, LinearMap.comp_add]

end one

variable {K₀ K₁ : Type u} [AddCommGroup K₀] [Module R K₀] [Module.Finite R K₀] [Module.Free R K₀]
  [AddCommGroup K₁] [Module R K₁] [Module.Finite R K₁] [Module.Free R K₁]

theorem Φ_comp_dualMap (d : K₀ →ₗ[R] K₁) (B : Type u) [AddCommGroup B] [Module R B] (s : B ⊗[R] K₀) :
    (Φ B s) ∘ₗ d.dualMap = Φ B (d.lTensor B s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    apply LinearMap.ext; intro ψ
    rw [LinearMap.comp_apply, Φ_tmul, LinearMap.dualMap_apply, LinearMap.lTensor_tmul, Φ_tmul]
  | add s t hs ht => rw [map_add, LinearMap.add_comp, hs, ht, map_add, map_add]

theorem comp_dualMap_eq_zero_iff (d : K₀ →ₗ[R] K₁) (B : Type u) [AddCommGroup B] [Module R B] (s : B ⊗[R] K₀) :
    (Φ B s) ∘ₗ d.dualMap = 0 ↔ d.lTensor B s = 0 := by
  rw [Φ_comp_dualMap, LinearEquiv.map_eq_zero_iff]

end HomDualCokernelKernel

open HomDualCokernelKernel in
theorem solution
    (R : Type u) [CommRing R]
    (K₀ K₁ : Type u) [AddCommGroup K₀] [Module R K₀] [Module.Finite R K₀] [Module.Free R K₀]
    [AddCommGroup K₁] [Module R K₁] [Module.Finite R K₁] [Module.Free R K₁]
    (d : K₀ →ₗ[R] K₁) :
    ∃ e : ∀ (B : Type u) [AddCommGroup B] [Module R B],
        ((Module.Dual R K₀ ⧸ LinearMap.range d.dualMap) →ₗ[R] B) ≃ₗ[R] LinearMap.ker (d.lTensor B),
      (∀ (B B' : Type u) [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] (u : B →ₗ[R] B')
          (g : (Module.Dual R K₀ ⧸ LinearMap.range d.dualMap) →ₗ[R] B),
          ((e B' (u ∘ₗ g) : LinearMap.ker (d.lTensor B')) : B' ⊗[R] K₀) =
            u.rTensor K₀ ((e B g : LinearMap.ker (d.lTensor B)) : B ⊗[R] K₀)) ∧
      (∀ (B : Type u) [AddCommGroup B] [Module R B] (t : LinearMap.ker (d.lTensor B)) (φ : Module.Dual R K₀),
          (e B).symm t (Submodule.Quotient.mk φ) = TensorProduct.rid R B (φ.lTensor B (t : B ⊗[R] K₀))) := by
  have hker : ∀ (B : Type u) [AddCommGroup B] [Module R B]
      (g : (Module.Dual R K₀ ⧸ LinearMap.range d.dualMap) →ₗ[R] B),
      d.lTensor B ((Φ B).symm (g ∘ₗ (LinearMap.range d.dualMap).mkQ)) = 0 := by
    intro B _ _ g
    rw [← comp_dualMap_eq_zero_iff, LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro ψ
    show g ((LinearMap.range d.dualMap).mkQ (d.dualMap ψ)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range.mpr ⟨ψ, rfl⟩), map_zero]
  have hle : ∀ (B : Type u) [AddCommGroup B] [Module R B] (t : LinearMap.ker (d.lTensor B)),
      LinearMap.range d.dualMap ≤ LinearMap.ker (Φ B (t : B ⊗[R] K₀)) := by
    intro B _ _ t x hx
    obtain ⟨ψ, rfl⟩ := LinearMap.mem_range.mp hx
    have h := (comp_dualMap_eq_zero_iff d B (t : B ⊗[R] K₀)).mpr t.2
    exact congrArg (fun f : Module.Dual R K₁ →ₗ[R] B => f ψ) h
  let e : ∀ (B : Type u) [AddCommGroup B] [Module R B],
      ((Module.Dual R K₀ ⧸ LinearMap.range d.dualMap) →ₗ[R] B) ≃ₗ[R] LinearMap.ker (d.lTensor B) :=
    fun B _ _ =>
    { toFun := fun g => ⟨(Φ B).symm (g ∘ₗ (LinearMap.range d.dualMap).mkQ), hker B g⟩
      map_add' := fun g g' => Subtype.ext (by simp [LinearMap.add_comp])
      map_smul' := fun r g => Subtype.ext (by simp [LinearMap.smul_comp])
      invFun := fun t => (LinearMap.range d.dualMap).liftQ (Φ B (t : B ⊗[R] K₀)) (hle B t)
      left_inv := fun g => by
        apply LinearMap.ext
        intro q
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp [Submodule.liftQ_apply]
      right_inv := fun t => by
        apply Subtype.ext
        show (Φ B).symm ((LinearMap.range d.dualMap).liftQ (Φ B (t : B ⊗[R] K₀)) (hle B t) ∘ₗ
          (LinearMap.range d.dualMap).mkQ) = t
        rw [Submodule.liftQ_mkQ, LinearEquiv.symm_apply_apply] }
  refine ⟨e, ?_, ?_⟩
  · intro B B' _ _ _ _ u g
    show (Φ B').symm ((u ∘ₗ g) ∘ₗ (LinearMap.range d.dualMap).mkQ) =
      u.rTensor K₀ ((Φ B).symm (g ∘ₗ (LinearMap.range d.dualMap).mkQ))
    apply (Φ B').injective
    rw [LinearEquiv.apply_symm_apply, Φ_naturality, LinearEquiv.apply_symm_apply, LinearMap.comp_assoc]
  · intro B _ _ t φ
    show (LinearMap.range d.dualMap).liftQ (Φ B (t : B ⊗[R] K₀)) (hle B t) (Submodule.Quotient.mk φ) = _
    rw [Submodule.liftQ_apply]
    exact Φ_apply_eq_rid_lTensor B (t : B ⊗[R] K₀) φ
end S_Module_exists_hom_dual_quotient_range_dualMap_linearEquiv_ker_lTensor_natural
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.exists_hom_dual_quotient_range_dualMap_linearEquiv_ker_lTensor_natural
    (R : Type u) [CommRing R]
    (K₀ K₁ : Type u) [AddCommGroup K₀] [Module R K₀] [Module.Finite R K₀] [Module.Free R K₀]
    [AddCommGroup K₁] [Module R K₁] [Module.Finite R K₁] [Module.Free R K₁]
    (d : K₀ →ₗ[R] K₁) :
    ∃ e : ∀ (B : Type u) [AddCommGroup B] [Module R B],
        ((Module.Dual R K₀ ⧸ LinearMap.range d.dualMap) →ₗ[R] B) ≃ₗ[R] LinearMap.ker (d.lTensor B),
      (∀ (B B' : Type u) [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] (u : B →ₗ[R] B')
          (g : (Module.Dual R K₀ ⧸ LinearMap.range d.dualMap) →ₗ[R] B),
          ((e B' (u ∘ₗ g) : LinearMap.ker (d.lTensor B')) : B' ⊗[R] K₀) =
            u.rTensor K₀ ((e B g : LinearMap.ker (d.lTensor B)) : B ⊗[R] K₀)) ∧
      (∀ (B : Type u) [AddCommGroup B] [Module R B] (t : LinearMap.ker (d.lTensor B)) (φ : Module.Dual R K₀),
          (e B).symm t (Submodule.Quotient.mk φ) = TensorProduct.rid R B (φ.lTensor B (t : B ⊗[R] K₀))) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_exists_hom_dual_quotient_range_dualMap_linearEquiv_ker_lTensor_natural.solution
end
section
namespace FermatProofs.S_Module_nonempty_dual_quotient_range_dualMap_linearEquiv_quotient_of_forall_surjective_iff

set_option autoImplicit false

universe u

open TensorProduct

namespace SeesawPin29

variable {R : Type u} [CommRing R] [IsLocalRing R]

local notation "𝔪" => IsLocalRing.maximalIdeal R

section Core

variable {E : Type*} [AddCommGroup E] [Module R E]

omit [IsLocalRing R] in
theorem factor_mk {p p' : Ideal R} (h : p ≤ p') (x : R) :
    Submodule.factor h (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

theorem smul_eq_zero_of_mem {r : R} (hr : r ∈ 𝔪) (ψ : E →ₗ[R] R ⧸ 𝔪) : r • ψ = 0 := by
  ext x
  rw [LinearMap.smul_apply, LinearMap.zero_apply]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective 𝔪 (ψ x)
  rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ hr

theorem isUnit_of_mk_ne_zero {c : R} (hc : (Submodule.Quotient.mk c : R ⧸ 𝔪) ≠ 0) : IsUnit c := by
  by_contra h
  exact hc ((Submodule.Quotient.mk_eq_zero 𝔪).mpr ((IsLocalRing.mem_maximalIdeal c).mpr h))

theorem span_singleton_eq_top [Module.Finite R E] (ψ₀ : E →ₗ[R] R ⧸ 𝔪)
    (hU : ∀ ψ : E →ₗ[R] R ⧸ 𝔪, ∃ r : R, ψ = r • ψ₀) (e : E) (he : ψ₀ e ≠ 0) :
    Submodule.span R {e} = ⊤ := by
  classical
  letI : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪

  set N : Submodule R E := Submodule.span R {e} ⊔ 𝔪 • ⊤ with hN
  suffices hN' : N = ⊤ by
    have := Submodule.le_of_le_smul_of_le_jacobson_bot (N := Submodule.span R {e}) (N' := ⊤)
      (Module.Finite.fg_top (R := R) (M := E)) (IsLocalRing.maximalIdeal_le_jacobson ⊥) (by rw [← hN, hN'])
    exact top_le_iff.mp this
  by_contra hne

  have htors : Module.IsTorsionBySet R (E ⧸ N) 𝔪 := by
    rintro q ⟨r, hr⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hN]
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul hr Submodule.mem_top)
  letI : Module (R ⧸ 𝔪) (E ⧸ N) := htors.module
  haveI : IsScalarTower R (R ⧸ 𝔪) (E ⧸ N) := htors.isScalarTower
  have hq : ∃ q : E ⧸ N, q ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    rw [eq_top_iff]
    intro x _
    rw [← Submodule.Quotient.mk_eq_zero]; exact h _
  obtain ⟨q, hq⟩ := hq
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (R ⧸ 𝔪) (E ⧸ N), f q ≠ 0 := by
    by_contra h; push Not at h
    exact hq ((Module.forall_dual_apply_eq_zero_iff (R ⧸ 𝔪) q).mp h)
  let ψ : E →ₗ[R] R ⧸ 𝔪 := (f.restrictScalars R) ∘ₗ N.mkQ
  obtain ⟨r, hr⟩ := hU ψ
  have hψe : ψ e = 0 := by
    show f (Submodule.Quotient.mk e) = 0
    have : (Submodule.Quotient.mk e : E ⧸ N) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, hN]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
    rw [this, map_zero]

  have hrm : r ∈ 𝔪 := by
    by_contra hru
    have hu : IsUnit r := by
      by_contra h; exact hru ((IsLocalRing.mem_maximalIdeal r).mpr h)
    have h1 : r • ψ₀ e = 0 := by rw [← LinearMap.smul_apply, ← hr]; exact hψe
    apply he
    have := congrArg (fun z => ((hu.unit⁻¹ : Rˣ) : R) • z) h1
    simpa [smul_smul, IsUnit.val_inv_mul] using this
  have hψ0 : ψ = 0 := by rw [hr]; exact smul_eq_zero_of_mem hrm ψ₀
  apply hf
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
  exact LinearMap.congr_fun hψ0 x

variable [IsNoetherianRing R]

theorem core [Module.Finite R E] (I : Ideal R) (hI : I ≤ 𝔪) (hIN : ∃ N : ℕ, 𝔪 ^ N ≤ I)
    (ψ₀ : E →ₗ[R] R ⧸ 𝔪) (hψ₀ : ψ₀ ≠ 0) (hU : ∀ ψ : E →ₗ[R] R ⧸ 𝔪, ∃ r : R, ψ = r • ψ₀)
    (hW : ∀ (J' : Ideal R) (hJ' : J' ≤ 𝔪), (∃ N : ℕ, 𝔪 ^ N ≤ J') →
      ((∀ ψ : E →ₗ[R] R ⧸ 𝔪, ∃ φ : E →ₗ[R] R ⧸ J', (Submodule.factor hJ') ∘ₗ φ = ψ) ↔ I ≤ J')) :
    Nonempty (E ≃ₗ[R] R ⧸ I) := by
  classical

  obtain ⟨e, he⟩ : ∃ e : E, ψ₀ e ≠ 0 := by
    by_contra h; push Not at h; exact hψ₀ (LinearMap.ext fun x => by rw [h]; rfl)
  have hspan := span_singleton_eq_top ψ₀ hU e he

  let g : R →ₗ[R] E := LinearMap.toSpanSingleton R E e
  have hg1 : ∀ r : R, g r = r • e := fun r => rfl
  have hg : Function.Surjective g := by
    intro x
    have hx : x ∈ Submodule.span R {e} := by rw [hspan]; trivial
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨r, hr⟩
  set 𝔞 : Ideal R := LinearMap.ker g with h𝔞
  have hmem𝔞 : ∀ r : R, r ∈ 𝔞 ↔ r • e = 0 := fun r => by rw [h𝔞, LinearMap.mem_ker, hg1]
  let ε : (R ⧸ 𝔞) ≃ₗ[R] E := g.quotKerEquivOfSurjective hg
  have hε : ∀ r : R, ε (Submodule.Quotient.mk r) = r • e := fun r => g.quotKerEquivOfSurjective_apply_mk hg r
  have hεs : ε.symm e = Submodule.Quotient.mk 1 := by
    rw [LinearEquiv.symm_apply_eq, hε, one_smul]

  obtain ⟨N, hN⟩ := hIN
  have hm : 𝔪 ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hN1 : N ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.one_eq_top, top_le_iff] at hN
    exact hm (top_le_iff.mp (hN ▸ hI))

  have h𝔞m : 𝔞 ≤ 𝔪 := by
    intro a ha
    by_contra hu
    have hu' : IsUnit a := by by_contra h; exact hu ((IsLocalRing.mem_maximalIdeal a).mpr h)
    have h0 : e = 0 := by
      have := congrArg (fun x => ((hu'.unit⁻¹ : Rˣ) : R) • x) ((hmem𝔞 a).mp ha)
      simpa [smul_smul, IsUnit.val_inv_mul] using this
    exact he (by rw [h0, map_zero])

  have h1 : 𝔞 ≤ I := by
    obtain ⟨φ₀, hφ₀⟩ := ((hW I hI ⟨N, hN⟩).mpr le_rfl) ψ₀
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective I (φ₀ e)
    have hcu : IsUnit c := by
      apply isUnit_of_mk_ne_zero
      rw [← factor_mk hI c, hc, ← LinearMap.comp_apply, hφ₀]
      exact he
    intro a ha
    have h2 : a • φ₀ e = 0 := by rw [← map_smul, (hmem𝔞 a).mp ha, map_zero]
    rw [← hc, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at h2
    have := Ideal.mul_mem_right ((hcu.unit⁻¹ : Rˣ) : R) I h2
    rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at this

  have h2 : ∀ n : ℕ, I ≤ 𝔞 ⊔ 𝔪 ^ (n + 1) := by
    intro n
    have hJ' : 𝔞 ⊔ 𝔪 ^ (n + 1) ≤ 𝔪 := sup_le h𝔞m (Ideal.pow_le_self (Nat.succ_ne_zero n))
    refine (hW _ hJ' ⟨n + 1, le_sup_right⟩).mp fun ψ => ?_
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective 𝔪 (ψ e)
    refine ⟨c • ((Submodule.factor (le_sup_left : 𝔞 ≤ 𝔞 ⊔ 𝔪 ^ (n + 1))) ∘ₗ ε.symm.toLinearMap), ?_⟩
    apply LinearMap.ext_on hspan
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hεs, factor_mk,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, factor_mk, hc]

  have h3 : I ≤ 𝔞 := by
    intro x hx
    have hkr := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ 𝔞) 𝔪 hm
    have hxm : (Submodule.Quotient.mk x : R ⧸ 𝔞) ∈ ⨅ i : ℕ, (𝔪 ^ i • ⊤ : Submodule R (R ⧸ 𝔞)) := by
      rw [Submodule.mem_iInf]
      intro i
      rcases i with _ | n
      · rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial
      obtain ⟨a, ha, m, hm', hax⟩ := Submodule.mem_sup.mp (h2 n hx)
      rw [← hax, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero 𝔞).mpr ha, zero_add]
      have : (Submodule.Quotient.mk m : R ⧸ 𝔞) = m • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem_smul hm' Submodule.mem_top
    rw [hkr, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hxm
    exact hxm
  have h𝔞I : 𝔞 = I := le_antisymm h1 h3
  exact ⟨ε.symm.trans (Submodule.quotEquivOfEq 𝔞 I h𝔞I)⟩

end Core

section Dict

omit [IsLocalRing R] in
theorem mem_ker_lTensor_iff_baseChange {A : Type u} [CommRing A] [Algebra R A] {K₀ K₁ : Type u}
    [AddCommGroup K₀] [Module R K₀] [AddCommGroup K₁] [Module R K₁] (d : K₀ →ₗ[R] K₁) (z : A ⊗[R] K₀) :
    z ∈ LinearMap.ker (d.lTensor A) ↔ d.baseChange A z = 0 := by
  rw [LinearMap.mem_ker, ← LinearMap.baseChange_eq_ltensor]

end Dict

end SeesawPin29

open SeesawPin29 in
theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (K₀ K₁ : Type u) [AddCommGroup K₀] [Module R K₀] [Module.Finite R K₀] [Module.Free R K₀]
    [AddCommGroup K₁] [Module R K₁] [Module.Finite R K₁] [Module.Free R K₁]
    (d : K₀ →ₗ[R] K₁)
    (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R) (hIN : ∃ N : ℕ, IsLocalRing.maximalIdeal R ^ N ≤ I)
    (hU : Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
      (LinearMap.ker (d.baseChange (R ⧸ IsLocalRing.maximalIdeal R))) = 1)
    (hW : ∀ (J' : Ideal R) (hJ' : J' ≤ IsLocalRing.maximalIdeal R), (∃ N : ℕ, IsLocalRing.maximalIdeal R ^ N ≤ J') →
      ((∀ z : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] K₀, d.baseChange (R ⧸ IsLocalRing.maximalIdeal R) z = 0 →
          ∃ w : (R ⧸ J') ⊗[R] K₀, d.baseChange (R ⧸ J') w = 0 ∧
            LinearMap.rTensor K₀ (Submodule.factor hJ') w = z) ↔ I ≤ J')) :
    Nonempty ((Module.Dual R K₀ ⧸ LinearMap.range d.dualMap) ≃ₗ[R] (R ⧸ I)) := by
  classical
  set 𝔪 := IsLocalRing.maximalIdeal R with h𝔪
  obtain ⟨e, hnat, -⟩ := Module.exists_hom_dual_quotient_range_dualMap_linearEquiv_ker_lTensor_natural R K₀ K₁ d
  set E := Module.Dual R K₀ ⧸ LinearMap.range d.dualMap with hE

  obtain ⟨ψ₀, hψ₀, hU'⟩ : ∃ ψ₀ : E →ₗ[R] R ⧸ 𝔪, ψ₀ ≠ 0 ∧ ∀ ψ : E →ₗ[R] R ⧸ 𝔪, ∃ r : R, ψ = r • ψ₀ := by
    letI : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    haveI := Module.Free.of_divisionRing (R ⧸ 𝔪) (LinearMap.ker (d.baseChange (R ⧸ 𝔪)))
    obtain ⟨v, hv0, hv⟩ := (finrank_eq_one_iff' (K := R ⧸ 𝔪) (V := LinearMap.ker (d.baseChange (R ⧸ 𝔪)))).mp
      (by convert hU)
    have hvk : (v : (R ⧸ 𝔪) ⊗[R] K₀) ∈ LinearMap.ker (d.lTensor (R ⧸ 𝔪)) := by
      rw [mem_ker_lTensor_iff_baseChange]; exact v.2
    refine ⟨(e (R ⧸ 𝔪)).symm ⟨v, hvk⟩, ?_, fun ψ => ?_⟩
    · intro h
      apply hv0
      have := congrArg (e (R ⧸ 𝔪)) h
      rw [LinearEquiv.apply_symm_apply, map_zero] at this
      exact Subtype.ext (by rw [← Subtype.coe_mk v.1 hvk]; exact congrArg Subtype.val this ▸ rfl)
    · have hψk : ((e (R ⧸ 𝔪) ψ : LinearMap.ker (d.lTensor (R ⧸ 𝔪))) : (R ⧸ 𝔪) ⊗[R] K₀) ∈
          LinearMap.ker (d.baseChange (R ⧸ 𝔪)) := by
        rw [LinearMap.mem_ker, ← mem_ker_lTensor_iff_baseChange]; exact (e (R ⧸ 𝔪) ψ).2
      obtain ⟨c, hc⟩ := hv ⟨_, hψk⟩
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪 c
      refine ⟨r, ?_⟩
      apply (e (R ⧸ 𝔪)).injective
      rw [map_smul, LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      have := congrArg Subtype.val hc
      simp only [Submodule.coe_smul] at this
      rw [Submodule.coe_smul]
      rw [← this]
      exact (algebraMap_smul (R ⧸ 𝔪) r (v : (R ⧸ 𝔪) ⊗[R] K₀)).symm

  have hW' : ∀ (J' : Ideal R) (hJ' : J' ≤ 𝔪), (∃ N : ℕ, 𝔪 ^ N ≤ J') →
      ((∀ ψ : E →ₗ[R] R ⧸ 𝔪, ∃ φ : E →ₗ[R] R ⧸ J', (Submodule.factor hJ') ∘ₗ φ = ψ) ↔ I ≤ J') := by
    intro J' hJ' hN
    rw [← hW J' hJ' hN]
    constructor
    · intro H z hz
      have hz' : z ∈ LinearMap.ker (d.lTensor (R ⧸ 𝔪)) := by rw [mem_ker_lTensor_iff_baseChange]; exact hz
      obtain ⟨φ, hφ⟩ := H ((e (R ⧸ 𝔪)).symm ⟨z, hz'⟩)
      refine ⟨(e (R ⧸ J') φ : LinearMap.ker (d.lTensor (R ⧸ J'))), ?_, ?_⟩
      · rw [← mem_ker_lTensor_iff_baseChange]; exact (e (R ⧸ J') φ).2
      · rw [← hnat, hφ, LinearEquiv.apply_symm_apply]
    · intro H ψ
      have hψk : ((e (R ⧸ 𝔪) ψ : LinearMap.ker (d.lTensor (R ⧸ 𝔪))) : (R ⧸ 𝔪) ⊗[R] K₀) ∈
          LinearMap.ker (d.baseChange (R ⧸ 𝔪)) := by
        rw [LinearMap.mem_ker, ← mem_ker_lTensor_iff_baseChange]; exact (e (R ⧸ 𝔪) ψ).2
      obtain ⟨w, hw0, hw⟩ := H _ hψk
      have hw' : w ∈ LinearMap.ker (d.lTensor (R ⧸ J')) := by rw [mem_ker_lTensor_iff_baseChange]; exact hw0
      refine ⟨(e (R ⧸ J')).symm ⟨w, hw'⟩, ?_⟩
      apply (e (R ⧸ 𝔪)).injective
      apply Subtype.ext
      rw [hnat, LinearEquiv.apply_symm_apply]
      exact hw
  exact core I hI hIN ψ₀ hψ₀ hU' hW'
end S_Module_nonempty_dual_quotient_range_dualMap_linearEquiv_quotient_of_forall_surjective_iff
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.nonempty_dual_quotient_range_dualMap_linearEquiv_quotient_of_forall_surjective_iff
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (K₀ K₁ : Type u) [AddCommGroup K₀] [Module R K₀] [Module.Finite R K₀] [Module.Free R K₀]
    [AddCommGroup K₁] [Module R K₁] [Module.Finite R K₁] [Module.Free R K₁]
    (d : K₀ →ₗ[R] K₁)
    (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R) (hIN : ∃ N : ℕ, IsLocalRing.maximalIdeal R ^ N ≤ I)
    (hU : Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
      (LinearMap.ker (d.baseChange (R ⧸ IsLocalRing.maximalIdeal R))) = 1)
    (hW : ∀ (J' : Ideal R) (hJ' : J' ≤ IsLocalRing.maximalIdeal R), (∃ N : ℕ, IsLocalRing.maximalIdeal R ^ N ≤ J') →
      ((∀ z : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] K₀, d.baseChange (R ⧸ IsLocalRing.maximalIdeal R) z = 0 →
          ∃ w : (R ⧸ J') ⊗[R] K₀, d.baseChange (R ⧸ J') w = 0 ∧
            LinearMap.rTensor K₀ (Submodule.factor hJ') w = z) ↔ I ≤ J')) :
    Nonempty ((Module.Dual R K₀ ⧸ LinearMap.range d.dualMap) ≃ₗ[R] (R ⧸ I)) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_nonempty_dual_quotient_range_dualMap_linearEquiv_quotient_of_forall_surjective_iff.solution
end
section
namespace FermatProofs.S_Module_toNat_length_ker_add_sum_neg_one_pow_toNat_length_eq_neg_one_pow_mul_toNat_length_quotient

set_option autoImplicit false

universe u

open TensorProduct

namespace LocalAlternatingLength

variable {R : Type u} [CommRing R]

theorem isWeaklyRegular_of_flat {M : Type u} [AddCommGroup M] [Module R M] [Module.Flat R M] {rs : List R}
    (h : RingTheory.Sequence.IsWeaklyRegular R rs) : RingTheory.Sequence.IsWeaklyRegular M rs :=
  ((TensorProduct.lid R M).isWeaklyRegular_congr rs).mp h.isWeaklyRegular_rTensor

noncomputable def topEquiv {K : ℕ → Type u} [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (n : ℕ) (hK : LinearMap.ker (δ (n + 1)) = ⊤) :
    (LinearMap.ker (δ (n + 1)) ⧸ (LinearMap.range (δ n)).comap (LinearMap.ker (δ (n + 1))).subtype) ≃ₗ[R]
      (K (n + 1) ⧸ LinearMap.range (δ n)) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop _ hK) (by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, LinearEquiv.coe_coe,
      LinearEquiv.ofTop_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hK.symm ▸ Submodule.mem_top⟩, hx, rfl⟩)

end LocalAlternatingLength

open LocalAlternatingLength in
theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (g : ℕ) (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (hlen : rs.length = g)
    (hmax : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Free R (K i)]
    (hbdd : ∀ i, g < i → Subsingleton (K i))
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (N : ℕ)
    (htors0 : ∀ a ∈ IsLocalRing.maximalIdeal R ^ N, ∀ z : LinearMap.ker (δ 0), a • z = 0)
    (htors : ∀ (i : ℕ), ∀ a ∈ IsLocalRing.maximalIdeal R ^ N,
      ∀ q : LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype, a • q = 0)
    (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R) (hIN : IsLocalRing.maximalIdeal R ^ N ≤ I)
    (hU : Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
      (LinearMap.ker ((δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R))) = 1)
    (hW : ∀ (J' : Ideal R) (hJ' : J' ≤ IsLocalRing.maximalIdeal R), (∃ N : ℕ, IsLocalRing.maximalIdeal R ^ N ≤ J') →
      ((∀ z : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] K 0, (δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R) z = 0 →
          ∃ w : (R ⧸ J') ⊗[R] K 0, (δ 0).baseChange (R ⧸ J') w = 0 ∧
            LinearMap.rTensor (K 0) (Submodule.factor hJ') w = z) ↔ I ≤ J')) :
    ((Module.length R (LinearMap.ker (δ 0))).toNat : ℤ) +
        ∑ i ∈ Finset.range g, (-1) ^ (i + 1) *
          ((Module.length R (LinearMap.ker (δ (i + 1)) ⧸
            (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype)).toNat : ℤ) =
      (-1) ^ g * ((Module.length R (R ⧸ I)).toNat : ℤ) := by
  classical

  obtain ⟨eE⟩ := Module.nonempty_dual_quotient_range_dualMap_linearEquiv_quotient_of_forall_surjective_iff
    R (K 0) (K 1) (δ 0) I hI ⟨N, hIN⟩ hU hW
  have hlenE := eE.length_eq

  have hkertop : ∀ m : ℕ, g < m + 1 → LinearMap.ker (δ m) = ⊤ := by
    intro m hm
    haveI := hbdd (m + 1) hm
    exact eq_top_iff.mpr fun x _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  cases g with
  | zero =>

    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, one_mul]
    congr 2
    have h0 : LinearMap.ker (δ 0) = ⊤ := hkertop 0 (Nat.zero_lt_succ 0)
    haveI : Subsingleton (K 1) := hbdd 1 Nat.one_pos
    have hr : LinearMap.range (δ 0).dualMap = ⊥ := by
      rw [eq_bot_iff]
      rintro φ ⟨ψ, rfl⟩
      have : ψ = 0 := Subsingleton.elim _ _
      rw [this, map_zero]
      exact Submodule.zero_mem _
    obtain ⟨⟨ι, b⟩⟩ := (inferInstance : Module.Free R (K 0))
    haveI : Finite ι := Module.Finite.finite_basis b
    calc Module.length R (LinearMap.ker (δ 0))
        = Module.length R (K 0) := (LinearEquiv.ofTop _ h0).length_eq
      _ = Module.length R (Module.Dual R (K 0)) := b.toDualEquiv.length_eq
      _ = Module.length R (Module.Dual R (K 0) ⧸ LinearMap.range (δ 0).dualMap) :=
          (Submodule.quotEquivOfEqBot _ hr).symm.length_eq
      _ = Module.length R (R ⧸ I) := hlenE
  | succ n =>

    have hwreg : ∀ i, RingTheory.Sequence.IsWeaklyRegular (K i) rs := fun i =>
      isWeaklyRegular_of_flat hreg.toIsWeaklyRegular
    have hF1 := Module.forall_eq_zero_and_mem_range_of_isWeaklyRegular_complex R rs K hwreg δ hdd
      ⟨N, fun a ha z hz => by
        rw [hmax] at ha
        exact congrArg Subtype.val (htors0 a ha ⟨z, hz⟩)⟩
      (fun i => ⟨N, fun a ha z hz => by
        rw [hmax] at ha
        have h := htors i a ha (Submodule.Quotient.mk ⟨z, hz⟩)
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
        exact h⟩)
    rw [hlen] at hF1
    obtain ⟨hF10, hF1S⟩ := hF1

    have hH0 : Module.length R (LinearMap.ker (δ 0)) = 0 := by
      rw [Module.length_eq_zero_iff]
      refine ⟨fun a b => Subtype.ext ?_⟩
      rw [hF10 (Nat.zero_lt_succ n) a.1 a.2, hF10 (Nat.zero_lt_succ n) b.1 b.2]

    have hHmid : ∀ i, i < n → Module.length R (LinearMap.ker (δ (i + 1)) ⧸
        (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) = 0 := by
      intro i hi
      rw [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff, eq_top_iff]
      rintro ⟨z, hz⟩ -
      exact hF1S i (by omega) z hz

    have htop : Module.length R (LinearMap.ker (δ (n + 1)) ⧸
        (LinearMap.range (δ n)).comap (LinearMap.ker (δ (n + 1))).subtype) = Module.length R (R ⧸ I) := by
      rw [(topEquiv δ n (hkertop (n + 1) (by omega))).length_eq, ← hlenE]
      refine Module.length_quotient_range_eq_length_dual_quotient_of_isRegular_of_exact R n rs hreg hlen hmax K
        (fun i hi => hbdd i hi) δ hdd (hF10 (Nat.zero_lt_succ n)) (fun i hi => hF1S i (by omega)) ⟨N, ?_⟩
      intro a ha q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hx : x ∈ LinearMap.ker (δ (n + 1)) := by rw [hkertop (n + 1) (by omega)]; exact Submodule.mem_top
      have h := htors n a ha (Submodule.Quotient.mk ⟨x, hx⟩)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact h

    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => ?_), hH0, htop]
    · simp
    · rw [hHmid i (Finset.mem_range.mp hi)]
      simp
end S_Module_toNat_length_ker_add_sum_neg_one_pow_toNat_length_eq_neg_one_pow_mul_toNat_length_quotient
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.toNat_length_ker_add_sum_neg_one_pow_toNat_length_eq_neg_one_pow_mul_toNat_length_quotient
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (g : ℕ) (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (hlen : rs.length = g)
    (hmax : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Free R (K i)]
    (hbdd : ∀ i, g < i → Subsingleton (K i))
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (N : ℕ)
    (htors0 : ∀ a ∈ IsLocalRing.maximalIdeal R ^ N, ∀ z : LinearMap.ker (δ 0), a • z = 0)
    (htors : ∀ (i : ℕ), ∀ a ∈ IsLocalRing.maximalIdeal R ^ N,
      ∀ q : LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype, a • q = 0)
    (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R) (hIN : IsLocalRing.maximalIdeal R ^ N ≤ I)
    (hU : Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
      (LinearMap.ker ((δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R))) = 1)
    (hW : ∀ (J' : Ideal R) (hJ' : J' ≤ IsLocalRing.maximalIdeal R), (∃ N : ℕ, IsLocalRing.maximalIdeal R ^ N ≤ J') →
      ((∀ z : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] K 0, (δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R) z = 0 →
          ∃ w : (R ⧸ J') ⊗[R] K 0, (δ 0).baseChange (R ⧸ J') w = 0 ∧
            LinearMap.rTensor (K 0) (Submodule.factor hJ') w = z) ↔ I ≤ J')) :
    ((Module.length R (LinearMap.ker (δ 0))).toNat : ℤ) +
        ∑ i ∈ Finset.range g, (-1) ^ (i + 1) *
          ((Module.length R (LinearMap.ker (δ (i + 1)) ⧸
            (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype)).toNat : ℤ) =
      (-1) ^ g * ((Module.length R (R ⧸ I)).toNat : ℤ) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_toNat_length_ker_add_sum_neg_one_pow_toNat_length_eq_neg_one_pow_mul_toNat_length_quotient.solution
end
