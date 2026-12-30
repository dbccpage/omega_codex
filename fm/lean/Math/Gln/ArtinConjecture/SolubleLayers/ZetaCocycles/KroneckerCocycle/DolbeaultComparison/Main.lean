import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.ThetaStaircase
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.CechStaircase

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open Matrix

variable {J Γ I : Type} [Fintype J] [DecidableEq J] [Group Γ] [MulAction Γ I] {ρ : Γ →* GL J ℂ} {A : Atlas ρ I} {d : ℕ} {o : Fin d ≃ J}
  {N : Submodule ℂ (Frac J)}

theorem IsCutOffTotalCocycle.compare (hd : d ≠ 0) (le : N ≤ A.fracs) (st : ∀ γ, ∀ α ∈ N, push (ρ γ) α ∈ N) {a b y z} (hy : IsCutOffTotalCocycle A o N a y)
    (hz : IsCutOffTotalCocycle A o N b z) : ∃ β : List I → Frac J →ₗ[ℂ] ℂ, IsCochain ρ β ∧ ∀ α ∈ N, ∀ v, a v α = b v α + cob (β · α) (.ofFn v) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd
  obtain ⟨i⟩ := nonempty A
  let _ : MulAction Γ (J → ℂ) := .compHom _ ((Units.coeHom _).comp ρ)
  obtain ⟨r, hr⟩ : ∃ r : Representation ℂ Γ (ℕ → SmoothFunctionRing (J → ℂ)), ∀ γ f, r γ f = fun n => act (ρ γ) (f n) :=
    ⟨⟨⟨fun γ => (act (ρ γ)).toLinearMap.compLeft ℕ, by ext; simp [act_apply]⟩, fun _ _ => by ext; simp [act_apply]⟩, fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : List (I ⊕ (J → ℂ)) → Frac J →ₗ[ℂ] ℕ → SmoothFunctionRing (J → ℂ), ∀ l α n, w l α n = y n l α - z n l α :=
    ⟨fun l => .pi fun n => y n l - z n l, fun _ _ _ => rfl⟩
  have w0 : ∀ l, fv l = .none → w l = 0 := fun l e => by ext; simp [hw, hy.none _ l e, hz.none _ l e]
  have dw : ∀ α l n, koszulCoboundary₂ (tot dbarOnSequences) (w · α) l n = koszulCoboundary₂ (tot db) (y n · α) l - koszulCoboundary₂ (tot db) (z n · α) l := fun α l n => by
    simp only [← koszulDifferential_sub₂, ← hw]; exact map_koszulDifferential (LinearMap.proj (φ := fun _ => SmoothFunctionRing (J → ℂ)) n) (by rintro (_ | _) _ <;> rfl)
  have sG : Stable dbarOnSequences r (eventuallyMemSequences (good (per A) tr)) :=
    ⟨fun v f h => Eventually.mono h fun _ => ops_good (wd_ops _ v), fun γ f h => hr γ f ▸ Eventually.mono h fun _ => act_good A γ⟩
  have sM : Stable dbarOnSequences r (shrink (per A) A.Z) := ⟨dbar_mem_shrink (closed_Z A), fun γ f h => hr γ f ▸ mem_shrink.2 fun δ p =>
    let ⟨η, q, k⟩ := off_smul A γ p; (mem_shrink.1 h η q).mono fun n h => ⟨act_good A γ h.1, fun z hz => h.2 _ (k z hz)⟩⟩
  have mem : ∀ α ∈ N, ∀ l, w l α ∈ eventuallyMemSequences (good (per A) tr) := fun α h l =>
    Eventually.of_forall fun n => hw l α n ▸ sub_mem (hy.mem α h n l) (hz.mem α h n l)
  have cl : ∀ α ∈ N, ∀ l, l.length = d + 1 + 1 → koszulCoboundary₂ (tot dbarOnSequences) (w · α) l ∈ shrink (per A) A.Z := fun α h l e => mem_shrink.2 fun δ p => by
    have : koszulCoboundary₂ (tot dbarOnSequences) (w · α) l ∈ eventuallyMemSequences _ := koszulDifferential_mem fun x t _ _ _ => tot_mem sG.op x (mem α h t)
    exact Eventually.and this (((hy.closed α h l e δ p).and (hz.closed α h l e δ p)).mono fun n k => by rw [dw]; exact (van _).sub_mem k.1 k.2)
  have dol := fun q => dolbeault_vanishing_complement (q := q) (P := per A) o (closed_Z A) (per_Z A) (sep_Z A) (lat A).span A.kill_one
  obtain ⟨e, e0, es, he⟩ := exists_invariant_hom (n := d) A.free sG sM shrink_le (fun v w b => funext fun _ => wd_comm v w _)
    (fun γ v f => by rw [hr, hr]; exact funext fun n => act_dbar _ v _) (fun q l y a b => dol q (by omega) y a b fun _ => by omega) i
    ⟨⟨fun γ => push (ρ γ), by ext; simp [push]⟩, fun _ _ => by ext; simp [push, mul_assoc]⟩ N st w w0 mem cl
    (fun α h γ l => funext fun n => by simp only [hr, hw, map_sub, ← hy.smul α h, ← hz.smul α h]; rfl) fun α h => by
      have k : ∀ l, koszulCoboundary₂ dbarOnSequences (fun l => w (.inl i :: l.map .inr) α) l = -koszulCoboundary₂ (tot dbarOnSequences) (w · α) (.inl i :: l.map .inr) := fun l => by
        simp [koszulCoboundary₂, koszulDifferential_map, w0 _ fv_inr_eq]
      refine dol d (by omega) _ (fun _ _ => mem α h _) (fun l e => k l ▸ neg_mem (cl α h _ (by simpa))) fun _ δ p s => ?_
      filter_upwards [hy.foot α h i δ p s, hz.foot α h i δ p s] with n a b x hx
      obtain ⟨⟨τ, t, a⟩, τ', t', b⟩ := And.intro (a x hx) (b x hx)
      convert add_mem (sub_mem b a) (Submodule.smul_mem _ ((-1) ^ (d + 1) * (d + 1).factorial : ℂ)
        (t'.op_sub o t (tame_poly (fracs_le A (Λ := ⊤) (subset_univ _) (le h)).1.1 x))) using 1
      simp only [k, Pi.neg_apply, dw, map_sub, map_neg, _root_.map_smul]; module
  obtain ⟨φ, hφ⟩ : ∃ φ : (ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ {f c}, (∀ᶠ n in atTop, (f : ℕ → ℂ) n = c) → φ f = c := by
    let C : ℂ →ₗ[ℂ] Germ (atTop : Filter ℕ) ℂ := ⟨⟨Germ.const, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    obtain ⟨G, hG⟩ := C.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun _ _ => Germ.const_inj.1)
    exact ⟨G ∘ₗ ⟨⟨Germ.ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun {f c} h => (congrArg G (Germ.coe_eq.2 h)).trans (LinearMap.congr_fun hG c)⟩
  let ψ := φ ∘ₗ (ev (0 : J → ℂ)).toLinearMap.compLeft ℕ
  refine ⟨fun s => ψ ∘ₗ e s, ⟨by simp [e0], fun γ s α => (congrArg ψ (es γ s α)).trans (congrArg φ (by ext; simp [hr, act_apply]))⟩, fun α h v => ?_⟩
  obtain ⟨δ, p, h0⟩ := zero_off A
  have : ψ (w ((List.ofFn v).map .inl) α - cob (e · α) (.ofFn v)) = 0 := hφ ((mem_shrink.1 (he α h _ List.length_ofFn) δ p).mono fun _ k => k.2 0 h0)
  rw [map_sub, map_cob, sub_eq_zero] at this
  exact eq_add_of_sub_eq' ((hφ (((hy.head α h v).and (hz.head α h v)).mono fun n k => congr($(hw _ α n) 0).trans (congrArg₂ (· - ·) k.1 k.2))).symm.trans this)

theorem IsHolCocycle.compare {c} (hc : IsHolCocycle A o N c) (hd : d ≠ 0) {H : I → Matrix J J ℂ} (hH : IsMetric ρ H) :
    ∃ β : List I → Frac J →ₗ[ℂ] ℂ, IsCochain ρ β ∧ ∀ α ∈ N, ∀ v : Fin d → I,
      (-1) ^ d * c (.ofFn v) α 0 = gauss (fun j => H (v (o.symm j))) α + cob (fun s => β s α) (.ofFn v) := by
  obtain ⟨y, hy⟩ := exists_cutOffTotalCocycle_cech hd hc
  obtain ⟨z, hz⟩ := exists_cutOffTotalCocycle_theta (o := o) hd hc.le hc.stable hH
  obtain ⟨β, h, e⟩ := hy.compare hd hc.le hc.stable hz
  exact ⟨(-1 : ℂ) ^ d • β, ⟨by simp [h.nil], by simp [h.smul]⟩, fun α a v => by simp [e α a v, cob_mul, mul_add, ← mul_assoc, ← mul_pow]⟩

end ArtinSoluble.Z.K.DolbeaultComparison
