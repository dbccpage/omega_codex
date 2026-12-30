import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]

theorem sum_mem_of_weights_ne (T : Module.End K N) (S Z : Submodule K N) (hS : ∀ e ∈ S, T e ∈ S) (hZ : ∀ e ∈ S, e ∈ Z → T e ∈ Z)
    (k : K) {G a : N} (hG : G ∈ S) (hk : G ∈ T.maxGenEigenspace k) (ha : a ∈ S) (hak : T a - k • a ∈ Z)
    {ι : Type} (A : Finset ι) (r : ι → N) (hr : ∀ i, r i ∈ S) (hn : ∀ i, ∃ μ, μ ≠ k ∧ T (r i) - μ • r i ∈ Z)
    (h : G - a - ∑ i ∈ A, r i ∈ Z) : ∑ i ∈ A, r i ∈ Z := by
  let T1 : Module.End K S := T.restrict hS
  let Z1 : Submodule K S := Z.comap S.subtype
  let T2 : Module.End K (S ⧸ Z1) := Z1.mapQ Z1 T1 fun e he => hZ e e.2 he
  have eig : ∀ (e : S) (μ : K), T e - μ • (e : N) ∈ Z → Z1.mkQ e ∈ T2.maxGenEigenspace μ := fun e μ he => by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact (Submodule.Quotient.mk_eq_zero Z1 (x := T1 e - μ • e)).2 he
  have gG : Z1.mkQ ⟨G, hG⟩ ∈ T2.maxGenEigenspace k := by
    have h1 : (⟨G, hG⟩ : S) ∈ T1.maxGenEigenspace k := by
      rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_restrict]; exact hk
    rw [Module.End.mem_maxGenEigenspace] at h1 ⊢
    obtain ⟨m, hm⟩ := h1
    have := Module.End.commute_pow_left_of_commute (f := Z1.mkQ) (g := T1 - k • 1) (g₂ := T2 - k • 1)
      (LinearMap.ext fun _ => rfl) m
    exact ⟨m, (LinearMap.congr_fun this _).trans (by rw [LinearMap.comp_apply, hm, map_zero])⟩
  let b : S := ∑ i ∈ A, ⟨r i, hr i⟩
  have hb : (b : N) = ∑ i ∈ A, r i := by simp [b]
  have e : Z1.mkQ b = Z1.mkQ ⟨G, hG⟩ - Z1.mkQ ⟨a, ha⟩ := by
    rw [← map_sub, eq_comm]
    refine (Submodule.Quotient.eq Z1).2 ?_
    show G - a - (b : N) ∈ Z
    rwa [hb]
  have d := Submodule.disjoint_def.1 (Module.End.independent_maxGenEigenspace T2 k) (Z1.mkQ b)
    (e ▸ Submodule.sub_mem _ gG (eig ⟨a, ha⟩ k hak)) (by
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨μ, h1, h2⟩ := hn i
      exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem h1 (eig ⟨r i, hr i⟩ μ h2)))
  rw [← hb]
  exact (Submodule.Quotient.mk_eq_zero Z1).1 d

theorem exists_glue_linear_forms {N' : Type} [AddCommGroup N'] [Module K N'] (res : N →ₗ[K] N') (S : ℕ →o Submodule K N)
    (y : ℕ → N →ₗ[K] K) (hc : ∀ i j, i ≤ j → ∀ e ∈ S i, y i e = y j e)
    (hk : ∀ j, ∀ e ∈ S j, res e = 0 → y j e = 0) : ∃ μ : N' →ₗ[K] K, ∀ j, ∀ e ∈ S j, μ (res e) = y j e := by
  choose n hn using fun e : (⨆ j, S j : Submodule K N) => (Submodule.mem_iSup_of_chain S e).1 e.2
  have key : ∀ (e : (⨆ j, S j : Submodule K N)) j, (e : N) ∈ S j → y (n e) e = y j e := fun e j he =>
    (hc _ _ (le_max_left _ j) _ (hn e)).trans (hc _ _ (le_max_right _ j) _ he).symm
  let L : (⨆ j, S j : Submodule K N) →ₗ[K] K :=
    { toFun := fun e => y (n e) e
      map_add' := fun a b => by
        have ha := S.monotone (le_max_left _ (n b)) (hn a)
        have hb := S.monotone (le_max_right (n a) _) (hn b)
        rw [key a _ ha, key b _ hb, key (a + b) _ (Submodule.add_mem _ ha hb), Submodule.coe_add, map_add]
      map_smul' := fun c a => by
        rw [key (c • a) _ (Submodule.smul_mem _ c (hn a)), Submodule.coe_smul, map_smul, RingHom.id_apply] }
  have : L ∈ LinearMap.range (res.domRestrict (⨆ j, S j)).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun e he => hk _ _ (hn e) he
  obtain ⟨μ, hμ⟩ := this
  exact ⟨μ, fun j e he => (LinearMap.congr_fun hμ ⟨e, Submodule.mem_iSup_of_mem j he⟩).trans (key _ j he)⟩

def weightZeroProjector (S : Module.End K N) : ℕ → Module.End K N
  | 0 => 1
  | n + 1 => (1 - ((n : K) + 1)⁻¹ • S) * weightZeroProjector S n

theorem weightZeroProjector_apply_eigenvector (S : Module.End K N) {e : N} {μ : K} (he : S e = μ • e) (n : ℕ) :
    weightZeroProjector S n e = (∏ i ∈ Finset.range n, (1 - ((i : K) + 1)⁻¹ * μ)) • e := by
  induction n with
  | zero => simp [weightZeroProjector]
  | succ n ih =>
    simp only [weightZeroProjector, Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, he, Finset.prod_range_succ]
    module

theorem weightZeroProjector_apply_of_nat_weight [CharZero K] (S : Module.End K N) {e : N} {k n : ℕ} (he : S e = (k : K) • e) (hk : k ≤ n) :
    weightZeroProjector S n e = if k = 0 then e else 0 := by
  rw [weightZeroProjector_apply_eigenvector S he]
  cases k with
  | zero => simp
  | succ k =>
    rw [if_neg k.succ_ne_zero, Finset.prod_eq_zero (i := k) (Finset.mem_range.2 hk), zero_smul]
    push_cast
    rw [inv_mul_cancel₀ (Nat.cast_add_one_ne_zero k), sub_self]

end AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
