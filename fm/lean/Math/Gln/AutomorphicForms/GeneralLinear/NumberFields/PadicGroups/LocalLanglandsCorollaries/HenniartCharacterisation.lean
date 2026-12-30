import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.PairFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.SymmetricPowerFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace HenniartCharacterisation
variable {n m : ℕ} {φ φ' θ : CompletionLanglandsSubgroup t → ℂ}

theorem rankin_unique {le : m ≤ n} {π : Irr v n} {σ : Irr v m} {β β' E E'} (h : π.Rankin L.μ L.ψ L.ϖ le σ β E) (h' : π.Rankin L.μ L.ψ L.ϖ le σ β' E') (z : 0 ∉ β) (z' : 0 ∉ β') :
    β = β' ∧ E = E' := by
  obtain ⟨⟨e, c, h⟩, e', c', h'⟩ := And.intro h h'
  have := σ.nontrivial
  obtain rfl : e = e' := smul_left_injective ℂ one_ne_zero (c.symm.trans c')
  obtain rfl : β = β' := le_antisymm (Pairs.Locality.roots_le h h' z) (Pairs.Locality.roots_le h' h z')
  have e0 : e ≠ 0 := fun i => ((Group.isUnit (-1)).map σ.ρ).ne_zero (by rw [c, i, zero_smul])
  refine ⟨rfl, funext fun s => by_contra fun i => one_ne_zero (α := ℂ)
    (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ℂ => ℂ) s)) |>.2 ?_ (h.left.ge Pairs.Locality.one_mem) :)⟩
  rintro G ⟨d, hd, r⟩
  obtain ⟨_, _, r1, r2, x⟩ := h.equation d hd
  obtain ⟨_, _, r1', r2', x'⟩ := h'.equation d hd
  rw [CoherentFamilyUniqueness.ratio_eq r1 r, CoherentFamilyUniqueness.ratio_eq r2 r2'] at x
  rw [CoherentFamilyUniqueness.ratio_eq r1' r] at x'
  exact by_contra fun j => i (mul_left_cancel₀ (pow_ne_zero _ e0) (mul_right_cancel₀ j ((x s).symm.trans (x' s))))

variable (v ε φ φ') in
def Same : Prop := ∃ β E, Factors v ε φ β E ∧ Factors v ε φ' β E

variable (H : Ctx L R a ε par) (F : St_factors v t ε)
include H F
theorem iso [Footing] (z : 0 < n) {π π' : Irr v (n + 1)} (b : π.Tempered) (b' : π'.Tempered) (k : ∀ σ : Irr v n, σ.Tempered → Same v ε (par π * par σ) (par π' * par σ)) : π.Iso π' := by
  have S := H.set
  obtain ⟨A, -, f⟩ := S.fits b
  obtain ⟨A', -, f'⟩ := S.fits b'
  refine Lim.iso_of_fits f (Lim.space_ext (s_converse S n z _ _ (S.regular b f) (S.regular b' f') fun M hM => ?_) ▸ f')
  obtain ⟨M', ⟨σ, γ, g, s, -⟩, -, e⟩ := (S.symmetric₀ n M hM).1
  have c := S.global_tempered g
  have d := Lim.model_inv (B := M.toSpace) (S.regular c s) s (by rw [e]; exact ((Set.image_image ..).trans ((Set.image_congr fun w _ => Lim.bar_bar w).trans (Set.image_id _))).symm)
  obtain ⟨β, E, y, y'⟩ := k σ c
  obtain ⟨u, x, G⟩ := PairsLc.rankin H F n.le_succ S.std L.unif b c y
  obtain ⟨u', x', G'⟩ := PairsLc.rankin H F n.le_succ S.std L.unif b' c y'
  obtain rfl : u = u' := have := σ.nontrivial; smul_left_injective ℂ one_ne_zero (x.symm.trans x')
  rw [d, Lim.model_eq (S.regular b f) f] at G
  rw [d, Lim.model_eq (S.regular b' f') f'] at G'
  exact ⟨β, _, List.forall_mem_cons.2 ⟨G, List.forall_mem_singleton.2 G'⟩⟩

theorem same (P : St_parts t) (b : Eff φ) (b' : Eff φ') (u : NoMonodromy φ) (u' : NoMonodromy φ')
    (k : ∀ d ≤ n, ∀ σ, Automorphic.IsChar d σ → Irred σ → NoMonodromy σ → Same v ε (φ * σ) (φ' * σ)) (h : Automorphic.IsChar n θ) : Same v ε (φ * θ) (φ' * θ) := by
  obtain ⟨s, i, rfl⟩ := Cuspidal.UnitaryCharacterTheory.split ⟨n, h⟩
  refine s.sum_induction (fun θ => Same v ε (φ * θ) (φ' * θ)) (fun x y ⟨_, _, f, f'⟩ ⟨_, _, g, g'⟩ => ⟨_, _, mul_add φ x y ▸ F.add _ _ _ _ _ _ f g, mul_add φ' x y ▸ F.add _ _ _ _ _ _ f' g'⟩)
    ⟨0, 1, by simpa using F.zero, by simpa using F.zero⟩ fun x hx => ?_
  obtain ⟨σ, j, c, w, rfl⟩ := (P.irred x).1 (i x hx)
  obtain ⟨d, e⟩ := c.1
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hx
  have := Cuspidal.dim_le (e.mul (P.spin j)) h (by simpa using Cuspidal.eff_sum fun x m => (i x (Multiset.mem_cons_of_mem m)).1)
  obtain ⟨β, E, f, f'⟩ := k d (by nlinarith) σ e c w
  have o {φ : CompletionLanglandsSubgroup t → ℂ} (u : NoMonodromy φ) : NoMonodromy (φ * σ) := fun g g' z => congrArg₂ (· * ·) (u g g' z) (w g g' z)
  exact ⟨_, _, mul_assoc φ σ _ ▸ FlatLc.factors_sym H.set.place F (b.mul c.1) (o u) f j, mul_assoc φ' σ _ ▸ FlatLc.factors_sym H.set.place F (b'.mul c.1) (o u') f' j⟩

omit F in
theorem exists_cusp (z : 0 < n) (c : IsParameter n φ) (i : Irred φ) (u : NoMonodromy φ) : ∃ π : Irr v n, π.Tempered ∧ π.Supercuspidal ∧ par π = φ := by
  have B := H.built.bijection
  obtain ⟨π, rfl⟩ := B.surjective _ z c
  exact ⟨π, (B.tempered π).2 i.1, (B.supercuspidal π).2 ⟨u, 0, by simpa [BoundedParameterInverseRoots.nu_zero] using i⟩, rfl⟩
end HenniartCharacterisation

open HenniartCharacterisation in
theorem c_henniart [Footing] (H : Ctx L R a ε par) (F : St_factors v t ε) (P : St_parts t) (M : St_flat v t ε) : Characterised a ε par := by
  intro par' μ ψ ϖ s u h one k n
  obtain ⟨δ, hδ, H⟩ := H.change s u
  have B := H.built.bijection
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro π b c
  obtain _ | _ | n := n
  · exact absurd π.pos (lt_irrefl 0)
  · exact funext fun g => have := π.nontrivial; smul_left_injective ℂ one_ne_zero ((one π g b).symm.trans (CorrespondenceTransport.rank_one H.loc.correspondence π g))
  obtain ⟨x, i, w⟩ := h _ π b c
  obtain ⟨π', b', -, e⟩ := exists_cusp H π.pos x i w
  refine e.symm.trans ((B.injective ..).2 (iso H F n.succ_pos b' b fun τ d => e.symm ▸
    same H F P i.1 ((B.tempered π).1 b) w ((B.supercuspidal π).1 c).1 (fun m le σ y j o => ?_) (H.built.byLimits.isChar d)))
  obtain ⟨σ, d, d', rfl⟩ := exists_cusp H (j.pos y) (ParameterSlopeDecomposition.param_of_isChar y) j o
  obtain ⟨β, E, f, r⟩ := k _ m (Nat.lt_succ_of_le le) π σ b c d d'
  obtain ⟨⟨β', E'⟩, f'⟩ := (F.factors _ _ (F.closed _ _ _ _ (B.parameter π) (B.parameter σ)).2).exists
  obtain ⟨rfl, rfl⟩ := rankin_unique (L := ⟨μ, ψ, δ, ϖ, hδ, u⟩) r (PairsLc.rankin H F _ s u b d f') (fun z => (F.size _ _ _ 0 f 0 z).1 rfl) fun z => (F.size _ _ _ 0 f' 0 z).1 rfl
  exact ⟨β, E, by rwa [ih m (Nat.lt_succ_of_le le) σ d d'] at f, f'⟩

end GeneralLinearForms.LocalBijection
