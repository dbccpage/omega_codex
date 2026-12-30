import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.GaloisAction
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AbsoluteClass
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open Matrix Ch ArtinAllFields.Cx EquivariantOperator Function
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R W G : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  [Group G] [MulSemiringAction G K] {X : Side p K} {S : Set (Pl K)} {f : List (Set (GA K N) × G) → List (SubspaceFlagVertex K N) → ℤ}

theorem IsEqFund.one (hf : IsEqFund X f) : (tits K N).IsFund (dimX K N - 1) X.latAct X.good fun a => f (a.map (·, 1)) := by
  have st (a : List (Set (GA K N))) : stab (latActG G X) (a.map (·, 1)) = stab X.latAct a := by
    ext; simp only [Fn.mem_stab, List.forall_mem_map]; simp [latActG]
  have h := hf.fund
  refine ⟨⟨h.valid, fun γ a => h.good_act γ (a, 1), fun a x b y => ?_, h.nil, fun a g => ?_, fun γ a t => ?_, fun a g t x y => ?_⟩, fun a g => ?_⟩
  · rw [← st, ← st]; exact h.comm (a, 1) x (b, 1) y
  · simpa only [st, List.length_map] using h.per (a.map (·, 1)) (List.forall_mem_map.2 g)
  · rw [← h.eqv γ _ t, List.map_map, List.map_map]; rfl
  · rw [h.closed (a.map (·, 1)) (List.forall_mem_map.2 g) t x y, ArtinSoluble.Z.K.cob_map]
  · rw [← st]; exact h.dual (a, 1) g

def IsEqFund.sign (hf : IsEqFund X f) : ℤˣ := (zeta_abs hf.one).choose

theorem IsGalLev.eqZeta_htpy [Algebra ℤ_[p] R] (h : IsGalLev G X S) (ch : (p : R) = 0) (hf : IsEqFund X f) {e} (he : (eqSite N R G X S).IsCocycle (dimX K N - 1) e)
    {la : (Af K)ˣ → R} (cl : IsClassFn S la) {c : Ker N N K R} (hc : X.IsKernel c) (one : ∀ s, e (List.map (·, 1) s) = absKer c s) (π : Submodule R (GA K N → W)) :
    Htpy R 0 (eqZeta X S f e la (coef S (cong p K N) π))
      fun x => (hf.sign : ℤ) • Sys.map _ _ id id (X.zeta S c la (X.sys (coef S (cong p K N) π) .univ) (Sys.map _ _ Prod.fst id x)) := by
  have z := Side.isStdZ h.1 (ch ▸ .zero) hc cl
  have cy := isCocycle_absKer hc h.1
  obtain ⟨H, -, k⟩ := (zeta_abs hf.one).choose_spec R S _ _ _ c _ la z cy ⟨0, ⟨rfl, fun _ _ => .zero, by simp, by simp⟩, by simp⟩
  let Ψ := srcSys G X (coef S (cong p K N) π)
  have v : Ψ.Valid := valid_src
  have lin s (_ : s ≠ []) : LinOn (Ψ.sub s) id := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  have m (g : G → G) : Ψ.IsMap Ψ id (Prod.map id g) id := ⟨fun _ _ => rfl, lin, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ => id⟩
  have q : Ψ.IsMap (X.sys (coef S (cong p K N) π) .univ) id Prod.fst id :=
    ⟨fun _ _ => rfl, lin, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ (n : _ = _) a _ => congrFun n a⟩
  have a := ((m id).prism (m fun _ => 1) v v fun _ _ _ k => ⟨k, id⟩).left (h.isHom_eqZeta (π := π) ch hf he cl)
  have b := (Htpy.right (e' := 0) (q.isHom v X.valid_sys) ⟨_, k ⟨W, π, .univ, fun _ _ _ _ => trivial⟩⟩).zsmul hf.sign
  rw [show Ψ.map Ψ (Prod.map id id) id = .id from Sys.hom_ext fun s _ x hx => ((m id).map_of hx).trans (by simp)] at a
  refine (a.trans (.of_eq fun x => ?_)).trans b
  simp only [Function.comp_apply, LinearMap.smul_apply, smul_smul, IsEqFund.sign, Int.units_coe_mul_self, one_smul]
  refine Sys.Ch.ind (fun s φ hφ => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
  rw [(m _).map_of hφ, q.map_of hφ, eqZeta, (h.isCo_eqZeta ch hf he cl).desc_of (by exact hφ), Side.absZeta,
    (isCo_absZeta hf.one.1 z cy π).desc_of (by exact hφ), show s.map (Prod.map id fun _ => (1 : G)) = (s.map Prod.fst).map (·, 1) by rw [List.map_map]; rfl]
  refine Fib.pull_eq_of_coef _ fun u _ t r _ => ?_
  unfold cup eqPush
  simp only [Pl.coef, ← one, List.length_map, ← List.map_take, ← List.map_drop, List.map_map]; rfl

end ArtinAllFields.SphereSpectrum
