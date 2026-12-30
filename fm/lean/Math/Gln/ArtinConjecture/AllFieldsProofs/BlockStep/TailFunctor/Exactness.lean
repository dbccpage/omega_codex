import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.AdicTailFunctor

open ArtinAllFields.EF.BlockStep₂ MvPowerSeries

open CategoryTheory

section Aux

variable {𝔒 : Type} [CommRing 𝔒]

theorem C_smul_Q_eq_zero [IsDomain 𝔒] {N : Type} [AddCommGroup N] [Module (DiscRing₂ 𝔒) N]
    [Module.Flat (DiscRing₂ 𝔒) N] {a b : ℕ} {c : 𝔒} (hc : c ≠ 0) (q : Q 𝔒 a b N)
    (h : (MvPowerSeries.C c : DiscRing₂ 𝔒) • q = 0) : q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ m =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).2
      (flat_colon _ (fun x hx => Ideal.mul_mem_left _ _ hx) (fun x hx => of_C_mul_mem hc hx) h)

variable {N N' : Type} [AddCommGroup N] [Module (DiscRing₂ 𝔒) N] [AddCommGroup N'] [Module (DiscRing₂ 𝔒) N']

theorem exists_sub_smul_mem (f : N →ₗ[DiscRing₂ 𝔒] N') (r : DiscRing₂ 𝔒) (hs : Function.Surjective f)
    (he : Function.Exact (fun v : N => r • v) f) {K : Ideal (DiscRing₂ 𝔒)} {n : N}
    (hn : f n ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N')) :
    ∃ m, n - r • m ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N) := by
  rw [← LinearMap.range_eq_top.2 hs, ← Submodule.map_top, ← Submodule.map_smul''] at hn
  obtain ⟨n₀, hn₀, hfn⟩ := Submodule.mem_map.1 hn
  obtain ⟨m, hm⟩ := (he (n - n₀)).1 (by rw [map_sub, hfn, sub_self])
  refine ⟨m, ?_⟩
  have e : r • m = n - n₀ := hm
  rw [e, sub_sub_cancel]
  exact hn₀

theorem apply_smul_eq_zero (f : N →ₗ[DiscRing₂ 𝔒] N') (r : DiscRing₂ 𝔒)
    (he : Function.Exact (fun v : N => r • v) f) (m : N) : f (r • m) = 0 :=
  (he _).2 ⟨m, rfl⟩

theorem levelLinearMap_surjective (f : N →ₗ[DiscRing₂ 𝔒] N') (r : DiscRing₂ 𝔒) (hs : Function.Surjective f)
    (he : Function.Exact (fun v : N => r • v) f) (a : ℕ) (y : C 𝔒 N' a) :
    ∃ x : C 𝔒 N a, levelLinearMap a f x = y := by
  classical
  have step : ∀ b n, (Submodule.Quotient.mk (f n) : Q 𝔒 a b N') = y.1 b →
      ∃ n', (Submodule.Quotient.mk (f n') : Q 𝔒 a (b + 1) N') = y.1 (b + 1) ∧
        (Submodule.Quotient.mk n' : Q 𝔒 a b N) = Submodule.Quotient.mk n := by
    intro b n hn
    obtain ⟨m', hm'⟩ := Submodule.Quotient.mk_surjective _ (y.1 (b + 1))
    obtain ⟨m, rfl⟩ := hs m'
    rw [← level_compat_succ y b, ← hm', πQ_mk] at hn
    obtain ⟨k, hk⟩ := exists_sub_smul_mem f r hs he (n := m - n)
      (by rw [map_sub]; exact (Submodule.Quotient.eq _).1 hn.symm)
    refine ⟨m - r • k, ?_, (Submodule.Quotient.eq _).2 (by rwa [sub_right_comm])⟩
    rw [map_sub, apply_smul_eq_zero f r he, sub_zero, hm']
  choose g hg1 hg2 using step
  let s : ∀ b, {n : N // (Submodule.Quotient.mk (f n) : Q 𝔒 a b N') = y.1 b} :=
    fun b => Nat.rec (motive := fun b => {n : N // (Submodule.Quotient.mk (f n) : Q 𝔒 a b N') = y.1 b})
      ⟨0, by rw [Q_zero (y.1 0)]; exact Q_zero _⟩ (fun b p => ⟨g b p.1 p.2, hg1 b p.1 p.2⟩) b
  refine ⟨⟨fun b => Submodule.Quotient.mk (s b).1, fun b => ?_⟩, Subtype.ext <| funext fun b => ?_⟩
  · rw [πQ_mk]
    exact hg2 b (s b).1 (s b).2
  · rw [levelLinearMap_mk a f _ b (m := (s b).1) rfl]
    exact (s b).2

theorem levelLinearMap_smul_eq_zero (f : N →ₗ[DiscRing₂ 𝔒] N') (r : DiscRing₂ 𝔒)
    (he : Function.Exact (fun v : N => r • v) f) (a : ℕ) (x : C 𝔒 N a) :
    levelLinearMap a f (r • x) = 0 := Subtype.ext <| funext fun b => by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
  have h : (r • x).1 b = Submodule.Quotient.mk (r • m) := by
    rw [Submodule.Quotient.mk_smul, hm]
    rfl
  rw [levelLinearMap_mk a f _ b h, apply_smul_eq_zero f r he]
  rfl

theorem exists_smul_of_levelLinearMap_eq_zero (f : N →ₗ[DiscRing₂ 𝔒] N') (r : DiscRing₂ 𝔒) (hs : Function.Surjective f)
    (he : Function.Exact (fun v : N => r • v) f) {a : ℕ}
    (inj : ∀ b, ∀ q : Q 𝔒 a b N, r • q = 0 → q = 0) (x : C 𝔒 N a) (hx : levelLinearMap a f x = 0) :
    ∃ y : C 𝔒 N a, r • y = x := by
  have hq : ∀ b, ∃ q : Q 𝔒 a b N, r • q = x.1 b := fun b => by
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
    have h0 : (Submodule.Quotient.mk (f n) : Q 𝔒 a b N') = 0 := by
      rw [← levelLinearMap_mk a f x b hn.symm, hx]
      rfl
    obtain ⟨m, hm⟩ := exists_sub_smul_mem f r hs he ((Submodule.Quotient.mk_eq_zero _).1 h0)
    refine ⟨Submodule.Quotient.mk m, ?_⟩
    rw [← hn, ← Submodule.Quotient.mk_smul]
    exact ((Submodule.Quotient.eq _).2 hm).symm
  choose q hq using hq
  refine ⟨⟨q, fun b => sub_eq_zero.1 (inj b _ ?_)⟩, Subtype.ext <| funext hq⟩
  rw [smul_sub, ← map_smul, hq, hq, level_compat_succ x b, sub_self]

end Aux

variable (𝔒 : Type) [CommRing 𝔒]

theorem G_quot [IsDomain 𝔒] (N N' : ModuleCat.{0} (DiscRing₂ 𝔒)) [Module.Flat (DiscRing₂ 𝔒) N] (f : N ⟶ N')
    (c : 𝔒) (hc : c ≠ 0) (hs : Function.Surjective f.hom)
    (he : Function.Exact (fun v : N => (MvPowerSeries.C c : DiscRing₂ 𝔒) • v) f.hom) :
    Function.Surjective ((TailFunctor 𝔒).map f).hom ∧
      Function.Exact (fun v : (TailFunctor 𝔒).obj N => (MvPowerSeries.C c : DiscRing₂ 𝔒) • v) ((TailFunctor 𝔒).map f).hom := by
  show Function.Surjective (Gmap f.hom) ∧
    Function.Exact (fun v : TailModule 𝔒 N => (MvPowerSeries.C c : DiscRing₂ 𝔒) • v) (Gmap f.hom)
  refine ⟨fun z => ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨a, y, rfl⟩ := exists_toDirectLimit_eq z
    obtain ⟨x, rfl⟩ := levelLinearMap_surjective f.hom _ hs he a y
    exact ⟨ofG 𝔒 N a x, tailMap_of _ a x⟩
  · obtain ⟨a, x, rfl⟩ := exists_toDirectLimit_eq z
    rw [tailMap_of] at hz
    obtain ⟨j, hj, hj0⟩ := exists_transition_eq_zero_of_toDirectLimit_eq_zero hz
    rw [← levelLinearMap_transition] at hj0
    obtain ⟨y, hy⟩ := exists_smul_of_levelLinearMap_eq_zero f.hom _ hs he
      (fun b q h => C_smul_Q_eq_zero hc q h) _ hj0
    refine ⟨ofG 𝔒 N j y, ?_⟩
    show (MvPowerSeries.C c : DiscRing₂ 𝔒) • ofG 𝔒 N j y = ofG 𝔒 N a x
    rw [← map_smul, hy, toDirectLimit_transition]
  · rintro ⟨v, rfl⟩
    obtain ⟨a, x, rfl⟩ := exists_toDirectLimit_eq v
    show Gmap f.hom ((MvPowerSeries.C c : DiscRing₂ 𝔒) • ofG 𝔒 N a x) = 0
    rw [← map_smul, tailMap_of, levelLinearMap_smul_eq_zero f.hom _ he, map_zero]

end ArtinAllFieldsProofs.AdicTailFunctor
