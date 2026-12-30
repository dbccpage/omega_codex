import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.GaloisPoints.SingleCollision.FirstOrderExpansion
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointMinimality.Part01
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints.RegularPointClassFieldTheory
open ArtinSoluble ArtinSoluble.DiscreteCohomology BaseChange₃.UnitsAndCharacters
open Gal (Dec Wild)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {v : F.Prime} {G k : Type} [Field k] [CharP k p]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem exists_comb (r : ℤ_[p] →+* k) {ξ} (h : ξ ∈ Ch G k) (tor : ∀ g, IsOfFinOrder g → ξ g = 0) :
    ∃ (n : ℕ) (c : Fin n → k) (L : Fin n → G →* Multiplicative ℤ_[p]), ∀ g, ξ g = ∑ i, r (L i g).toAdd * c i := by
  obtain ⟨n, q, s, e, ker⟩ := IsFiniteZpModule.exists_torus (p := p) G
  refine ⟨n, fun i => ξ (s (.ofAdd (Pi.single i 1))), fun i => .mk' (fun g => .ofAdd ((q g).toAdd i)) (by simp), fun g => ?_⟩
  choose m _ c using fun l => PadicInt.exists_mem_range ((q g).toAdd l)
  simp only [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at c
  choose c hc using c
  have := tor (g / (s (.ofAdd c) ^ p * ∏ l, s (.ofAdd (Pi.single l 1)) ^ m l))
    ((ker _).2 (Multiplicative.toAdd.injective (funext fun l => by simp [e, ← hc, Pi.single_apply])))
  rw [additiveCharacter_div h, sub_eq_zero] at this
  simp [this, additiveCharacter_mul h, additiveCharacter_prod h, additiveCharacter_pow h, fun l => sub_eq_iff_eq_add.1 (hc l)]

omit [CharP k p] in
theorem kills_torsion (dp : S.IsDeep) (hS : S.Full) {ξ} (c : ξ ∈ Ch S.LevelClassGroup k) (h : ∀ v, Wild v → ∀ g ∈ Dec v, ξ (S.toCl g) = 0) (x) (o : IsOfFinOrder x) : ξ x = 0 := by
  have loc (v : S.primes) (x : v.1.H) (o : IsOfFinOrder x) : ξ (S.art (S.incl v x)) = 0 := by
    obtain w | d := dp _ (S.mem_primes.1 v.2)
    · obtain ⟨g, m, rfl⟩ := (chosenPlaceAbove₃ v.1).lc_surj x
      rw [← Ov.loc_eq, S.artin_loc (chosenPlaceAbove₃ v.1).mem_lev _ m]
      exact h v w g m
    · simp [free_deep d x o, additiveCharacter_one c]
  obtain ⟨s, hs⟩ := (BaseChange₃.hypU_of_full hS).split
  rw [← hs x, additiveCharacter_eq_sum_incl_proj (comp_mem_additiveCharacters c S.art) (s x)]
  exact Finset.sum_eq_zero fun v _ => loc v _ (((S.proj v).comp s).toMonoidHom.isOfFinOrder o)

omit [CharP k p] [IsFiniteZpModule p G] in
theorem logarithmic_derivative_mem_ch {x : ArtinAllFields.Pt ℤ_[p] G k} {δ} (hδ : δ ∈ Gal.Der x ∅) : (fun g => δ (Iwasawa.of ℤ_[p] g) / x (Iwasawa.of ℤ_[p] g)) ∈ Ch G k := fun g h => by
  have ne (g) : x (Iwasawa.of ℤ_[p] g) ≠ 0 := (x.chr g).ne_zero
  simp only [map_mul, hδ.2.1]
  rw [div_add_div _ _ (ne g) (ne h)]; ring

theorem der_comb [PComplete p k] {x : ArtinAllFields.Pt ℤ_[p] G k} {δ} (hδ : δ ∈ Gal.Der x ∅) (tor : ∀ g, IsOfFinOrder g → δ (Iwasawa.of ℤ_[p] g) / x (Iwasawa.of ℤ_[p] g) = 0) :
    ∃ (n : ℕ) (c : Fin n → k) (L : Fin n → G →* Multiplicative ℤ_[p]), ∀ μ, δ μ = ∑ i, c i * ArtinAllFields.Sheet.PadicTangentLemmas.tan x (L i) μ := by
  obtain ⟨n, c, L, e⟩ := exists_comb (padicIntHom p k) (logarithmic_derivative_mem_ch hδ) tor
  have t := ArtinAllFields.Sheet.PadicTangentLemmas.isDer_tan x
  have m : δ - ∑ i, c i • ArtinAllFields.Sheet.PadicTangentLemmas.tan x (L i) ∈ Gal.Der x ∅ := sub_mem hδ (sum_mem fun i _ => Submodule.smul_mem _ _ ⟨(t _).1, (t _).2, nofun⟩)
  have o (η g) : ArtinAllFields.Sheet.PadicTangentLemmas.tan x η (Iwasawa.of ℤ_[p] g) = x (Iwasawa.of ℤ_[p] g) * padicIntHom p k (η g).toAdd := by
    have := ArtinAllFields.Sheet.PadicTangentLemmas.tan_of x η g
    rwa [(t η).sub, (t η).one, sub_zero] at this
  let _ := x.toAlgebra
  have := Gal.Sd.der_zero (s := ∅) m
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at this
  refine ⟨n, c, L, this fun g => ?_⟩
  rw [(div_eq_iff (show x (Iwasawa.of ℤ_[p] g) ≠ 0 from (x.chr g).ne_zero)).1 (e g), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [o]; ring

omit [CharP k p] in
theorem tan_zeta [PComplete p k] (x : ArtinAllFields.Pt ℤ_[p] S.LevelClassGroup k) (L : S.LevelClassGroup →* Multiplicative ℤ_[p]) : ∃ η ∈ S.homs ℤ_[p],
    ArtinAllFields.Sheet.PadicTangentLemmas.tan x L S.zeta = x (S.zetaMul η) ∧ ArtinAllFields.Sheet.PadicTangentLemmas.tan x L S.zeta' = x (S.zetaMul (F.dε * η)) := by
  have m := comp_mem_homs (toAdd_hom_mem_Ch L)
  have f := Fld.Lev.isFn_of_mem m
  refine ⟨_, m, ((Fld.Lev.apply_zetaMul f x).trans (Fld.Lev.int_comp _ _)).symm, ?_⟩
  rw [Fld.Lev.apply_zetaMul (Fld.Lev.isFn_dε.mul f), ArtinAllFields.Sheet.PadicTangentLemmas.tan, ← Fld.Lev.int_comp]
  exact moment_moment_taylor₂ _ Fld.Lev.isFn_dε.continuous f.continuous x

variable (v) in
def toH : Dec v →ₜ* v.H := (ArtinSoluble.toCl v.D .univ).comp
  ⟨.mk' (fun g => ⟨g.1.1, g.2, g.1.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem lc_eq (g : Dec v) : (chosenPlaceAbove₃ v).lc g = toH v g := lc_ov_eq_toCl (v := v) ⟨g.1.1, g.2, g.1.2⟩

theorem toH_locRep (a : S.H) (v : S.primes) : toH v.1 ⟨_, Gal.Mx.locRep_mem a v⟩ = S.proj v a := Function.surjInv_eq (toCl_surjective v.1.D Set.univ) _

theorem exists_ne {y : v.H} {h : F.G → ZMod p} (r : Rec (chosenPlaceAbove₃ v) y h) {g} (m : g ∈ Dec v) (ne : h g ≠ 0) : ∃ χ ∈ Ch v.H (ZMod p), χ y ≠ 0 := by
  by_contra! z
  have := r.mem_B1.2 (exists_pow_iff.2 z)
  rw [mu_p, mem_B1_tr] at this
  exact ne (this g m)

theorem exists_local (w : F.IsWitness v.place) {ν : Dec v → ZMod p} (add : ∀ g h, ν (g * h) = ν g + ν h) (lc : IsLocallyConstant ν) {g : Dec v} (e : F.ε g = 1) (ne : ν g ≠ 0) :
    ∃ l : Dec v →ₜ* Multiplicative ℤ_[p], ∀ (a) (h : F.G → ZMod p), Rec (chosenPlaceAbove₃ v) (toH v a) h → (∀ g : Dec v, h g = PadicInt.toZMod (l g).toAdd) → ν a ≠ 0 := by
  obtain ⟨N, rfl⟩ : ∃ N : F.G → ZMod p, N ∘ Subtype.val = ν := Subtype.val_injective.surjective_comp_right ν
  have z : N ∈ DiscreteCohomology.Z1 (BaseChange₃.UnitsAndCharacters.tr F p) v.place.D := mem_Z1_of_continuous_of_cocycle
    (lc.continuous.comp (f := fun g : ↥(v.place.D ⊓ F.G) => (⟨⟨g, g.2.2⟩, g.2.1⟩ : Dec v)) ((continuous_subtype_val.subtype_mk _).subtype_mk _))
    fun a b ha hb => add ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨y, r⟩ := exists_rec (chosenPlaceAbove₃ v) (h := N) (by rwa [mu_p])
  obtain ⟨_, m, w'⟩ := id w
  obtain ⟨μ, cμ, nμ⟩ := exists_ne (rec_σ v) m w'
  have s : F.σ g = 0 := (F.σ_eq_zero_iff _).2 (by simp [show ArtinSoluble.eps p g.1.1 = 1 from e])
  obtain ⟨χ, cχ, nχ⟩ := exists_ne ((r.pow (μ (rt v)).val).mul ((rec_σ v).pow (-μ y).val)) g.2 (by rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]; simpa [s, nμ] using ne)
  simp only [additiveCharacter_mul cχ, additiveCharacter_pow cχ, ZMod.natCast_zmod_val] at nχ
  have c : μ (rt v) • χ - χ (rt v) • μ ∈ Ch v.H (ZMod p) := sub_mem (Submodule.smul_mem _ _ cχ) (Submodule.smul_mem _ _ cμ)
  obtain ⟨n, b, L, H⟩ := exists_comb PadicInt.toZMod c fun x o => by
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 ((torsion_witness w).le (x := x) o)
    rw [additiveCharacter_zpow c]; simp [mul_comm]
  obtain ⟨i, -, ni⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((H y).symm.trans_ne fun (h : _ * χ y - _ * μ y = 0) => nχ (by linear_combination h))
  refine ⟨.comp ⟨L i, IsFiniteZpModule.continuous _⟩ (toH v), fun a h ra e (z0 : N a = 0) => left_ne_zero_of_mul ni ?_⟩
  obtain ⟨ξ, cξ, eξ⟩ := (chosenPlaceAbove₃ v).exists_additiveCharacter_comp_lc z
  rw [eξ a a.2, Function.comp, lc_eq, ra.2 ξ cξ, ← localPairing_congr eξ, ← pr_flip z ra.1] at z0
  refine (r.2 (fun x => PadicInt.toZMod (L i x).toAdd) fun _ _ => by simp).trans (neg_eq_zero.2 ((localPairing_congr (fun g m => ?_) _).trans z0))
  rw [Function.comp, lc_eq ⟨g, m⟩, e ⟨g, m⟩]; rfl

end ArtinAllFields.EF.Sh.RegularPoints.RegularPointClassFieldTheory

namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {v : D.K.Prime} {B k : Type} [CommRing B] [Field k] [CharP k p]

def comp (w : Wild v) (a : S.H) : Dec v := ⟨locRep S a ⟨v, w.mem S⟩, Mx.locRep_mem a ⟨v, w.mem S⟩⟩

theorem exists_mu (hS : S.Large) (w : Wild v) : ∃ s ∈ S.U, S.kummerClass s = D.K.σ ∧ ↑(comp w s) ∈ Tors v ∧
    ∃ μ : Dec v → ZMod p, (∀ g h, μ (g * h) = μ g + μ h) ∧ IsLocallyConstant μ ∧ μ (comp w s) ≠ 0 := by
  obtain ⟨_, m, ne⟩ := D.f1 _ w
  obtain ⟨μ, c, ne⟩ := RegularPointClassFieldTheory.exists_ne (BaseChange₃.UnitsAndCharacters.rec_σ v) m ne
  refine ⟨BaseChange₃.UnitsAndCharacters.root S, BaseChange₃.UnitsAndCharacters.root_mem, BaseChange₃.UnitsAndCharacters.rel_root.kum_eq_of_rel (BaseChange₃.UnitsAndCharacters.surj_of_full hS.toFull) BaseChange₃.UnitsAndCharacters.root_mem, ⟨(comp w _).2, ?_⟩, fun g => μ (RegularPointClassFieldTheory.toH v g), BaseChange₃.UnitsAndCharacters.comp_mem_additiveCharacters c (RegularPointClassFieldTheory.toH v), ?_,
    (congrArg μ (RegularPointClassFieldTheory.toH_locRep (BaseChange₃.UnitsAndCharacters.root S) ⟨v, w.mem S⟩)).trans_ne ne⟩
  · exact (congrArg IsOfFinOrder (Mx.cl_locRep (BaseChange₃.UnitsAndCharacters.root S) ⟨v, w.mem S⟩)).mpr (BaseChange₃.UnitsAndCharacters.isOfFinOrder_rt v)
  · have := Fld.zpFinite_zmod (p := p)
    exact (IsLocallyConstant.iff_continuous _).2 ((BaseChange₃.UnitsAndCharacters.continuous_of_mem_Ch (p := p) c).comp (RegularPointClassFieldTheory.toH v).continuous)

theorem high_class (w : Wild v) {ν : Dec v → ZMod p} (add : ∀ g h, ν (g * h) = ν g + ν h) (lc : IsLocallyConstant ν) (h : ∃ g : Dec v, D.K.ε g = 1 ∧ ν g ≠ 0) :
    ∀ᶠ S in high A, ∃ a ∈ S.U, ν (comp w a) ≠ 0 ∧ ∃ ψ ∈ S.homs ℤ_[p], S.kummerClass a = BaseChange₃.bar ψ := by
  obtain ⟨g, e, ne⟩ := h
  obtain ⟨l, H⟩ := RegularPointClassFieldTheory.exists_local (D.f1 _ w) add lc e ne
  obtain ⟨L, rfl⟩ : ∃ L : ∀ u : D.K.Prime, Dec u →ₜ* Multiplicative ℤ_[p], L v = l := ⟨Function.update 1 v l, Function.update_self ..⟩
  obtain ⟨ψ, e, ev⟩ := far_hom (A := A) {v} (L ·.1) fun u => .inl (by rwa [Finset.mem_singleton.1 u.2])
  refine eventually_inf_principal.2 (ev.mono fun S m (hS : S.Large) => ?_)
  have su := BaseChange₃.UnitsAndCharacters.surj_of_full hS.toFull
  obtain ⟨a, u, k⟩ := BaseChange₃.UnitsAndCharacters.kummerClass_surjective su (η := BaseChange₃.bar ψ) ⟨fun _ _ => by simp [BaseChange₃.bar, m.1], fun g k => by simp [BaseChange₃.bar, m.2 g k]⟩
  have r := (BaseChange₃.UnitsAndCharacters.rel_kummer_of_mem_U BaseChange₃.UnitsAndCharacters.chosenPlaceAbove₃ su u).2 ⟨v, w.mem S⟩
  rw [← RegularPointClassFieldTheory.toH_locRep, k] at r
  exact ⟨a, u, H _ _ r fun g => congrArg PadicInt.toZMod (e ⟨v, Finset.mem_singleton_self v⟩ g), ψ, m, k⟩

theorem chain_rule (dp : S.IsDeep) (hS : S.Large) {x : S.Λ →+* k} {δ} (hδ : δ ∈ Gal.Der x ∅) (wild : ∀ v, Wild v → ∀ g ∈ Dec v, δ (Gap.dl S g) = 0) {a b : k}
    (h : ∀ η ∈ S.homs ℤ_[p], a * x (S.zetaMul η) + b * x (S.zetaMul (D.K.dε * η)) = 0) : a * δ S.zeta + b * δ S.zeta' = 0 := by
  have : PComplete p k := .of_mem ⊥ (CharP.cast_eq_zero k p)
  obtain ⟨n, c, L, e⟩ := RegularPointClassFieldTheory.der_comb hδ (RegularPointClassFieldTheory.kills_torsion dp hS.toFull (RegularPointClassFieldTheory.logarithmic_derivative_mem_ch hδ) fun v w g m => div_eq_zero_iff.2 (.inl (wild v w g m)))
  simp only [e, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨η, m, e1, e2⟩ := RegularPointClassFieldTheory.tan_zeta x (L i)
  rw [e1, e2]
  linear_combination c i * h η m

end ArtinAllFields.EF.Sh.RegularPoints
