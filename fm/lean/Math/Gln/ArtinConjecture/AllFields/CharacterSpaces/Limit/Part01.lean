import Gln.ArtinConjecture.AllFields.CharacterSpaces.Limit.Basic
noncomputable section
namespace ArtinAllFields.AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R']

section
variable {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] {y : Pt O Γ R} {I : Ideal (Iwasawa O Γ)}
theorem ker_up (h : I ≤ RingHom.ker y) (g : R →+* R') : I ≤ RingHom.ker (y.map g) := fun _ ha => (congrArg g (h ha)).trans g.map_zero
theorem ker_down {g : R →+* R'} (i : Function.Injective g) (h : I ≤ RingHom.ker (y.map g)) : I ≤ RingHom.ker y :=
  fun _ ha => (map_eq_zero_iff g i).1 (h ha)
theorem map_lin (g : R →+* R') (a : Γ) : 1 - Polynomial.C ((y.map g).chr a : R') * Polynomial.X = (1 - Polynomial.C (y.chr a : R) * Polynomial.X).map g := by simp
omit [IsCoef p O]
theorem unr_up {x : Pt O (T.Tor N) R} (h : T.Unr S x) (g : R →+* R') : T.Unr S (x.map g) :=
  fun w hw a ha i => Units.ext (by rw [Pt.coe_chr_map, h w hw a ha i]; exact g.map_one)
theorem unr_down {x : Pt O (T.Tor N) R} {g : R →+* R'} (inj : Function.Injective g) (h : T.Unr S (x.map g)) : T.Unr S x :=
  fun w hw a ha i => Units.ext (inj (by rw [← Pt.coe_chr_map, h w hw a ha i]; exact g.map_one.symm))
end

variable (S) in
structure IsAut (g : 𝔾 p) : Prop where
  mem : g ∈ E.E
  fld : ∀ a, g * a * g⁻¹ ∈ F.G ↔ a ∈ F.G
  lev : ∀ w : Place p, g • w ∈ S ↔ w ∈ S

namespace IsAut
variable {g g' : 𝔾 p} (A : IsAut S g) (A' : IsAut S g')
omit [IsCoef p O]
include A in
theorem inv : IsAut S g⁻¹ := ⟨inv_mem A.mem, fun a => by rw [← A.fld]; group, fun w => by rw [← A.lev, smul_inv_smul]⟩
abbrev onH : S.H →ₜ* S.H := S.levelConjugationHom S g fun a => (A.fld a).2
theorem cancel (e : g * g' = 1) (a : S.H) : A.onH (A'.onH a) = a := by
  refine DFunLike.congr_fun (S.hom_ext (f := (A.onH.comp A'.onH).toMonoidHom) (f' := .id _) fun w hw b hb => ?_) a
  show A.onH (A'.onH (S.loc w b)) = S.loc w b
  rw [levelConjugationHom_loc _ _ _ hw hb.2, levelConjugationHom_loc _ _ _ ((A'.lev w).2 hw) ((A'.fld b).2 hb.2), ← mul_smul, e, one_smul, eq_inv_of_mul_eq_one_left e]
  exact congrArg _ (by group)
theorem cancel_tor (e : g * g' = 1) : (torMap N A.onH).comp (torMap N A'.onH) = .id _ :=
  ContinuousMonoidHom.ext fun t => funext fun i => A.cancel A' e (t i)
theorem mem_U {a : S.H} (h : a ∈ S.U) : A.onH a ∈ S.U := by rw [S.mem_U, art_conjH_eq_conj_art _ _ _ A.lev, S.mem_U.1 h, map_one]
theorem image_U : A.onH '' S.U = S.U :=
  subset_antisymm (Set.image_subset_iff.2 fun _ => A.mem_U) fun a h => ⟨_, A.inv.mem_U h, A.cancel A.inv (mul_inv_cancel g) a⟩
variable (x : Pt O (S.Tor N) R)
theorem map_aug {f : S.H → S.Tor N} (h : ∀ a, torMap N A.onH (f a) = f (A.onH a)) :
    (augIdeal O (f '' S.U)).map (x.pull (torMap N A.onH)) = (augIdeal O (f '' S.U)).map x := by
  conv_rhs => rw [← A.image_U]
  simp only [Pt.map_augIdeal, Set.image_image, Pt.chr_pull, h]
theorem map_eis : (S.eis O N).map (x.pull (torMap N A.onH)) = (S.eis O N).map x := by
  simp only [eis, GlobalCharacterIdeal, Ideal.map_sup, Ideal.map_iSup, Ideal.map_span, Set.image_singleton, map_natCast, A.map_aug x (torMap_emb _ _)]
theorem map_bdry : (S.bdry O N).map (x.pull (torMap N A.onH)) = (S.bdry O N).map x := by
  rw [bdry, ← Ideal.mapHom_apply, ← Ideal.mapHom_apply, map_prod, map_prod]
  refine Finset.prod_congr rfl fun I _ => A.map_aug x fun a => ?_
  rw [torusElementOfFamily_const, torusElementOfFamily_const]
  exact funext fun i => (apply_ite A.onH _ _ _).trans (by rw [map_one])
theorem map_tors : (tors O _).map (x.pull (torMap N A.onH)) ≤ (tors O _).map x := by
  simp only [tors, Pt.map_augIdeal, Pt.chr_pull]
  exact Ideal.span_mono (Set.image_subset_iff.2 fun a h => ⟨_, (torMap N A.onH).toMonoidHom.isOfFinOrder h, rfl⟩)
theorem flat (h : x.Flat) : (x.pull (torMap N A.onH)).Flat := by
  have : Function.Bijective (push O (torMap N A.onH)) := Function.bijective_iff_has_inverse.2 ⟨push O (torMap N A.inv.onH),
    fun a => by rw [push_push, A.inv.cancel_tor A (inv_mul_cancel g), push_id], fun a => by rw [push_push, A.cancel_tor A.inv (mul_inv_cancel g), push_id]⟩
  exact .comp (.of_bijective this) h
end IsAut

variable [IsLocalRing R] [IsLocalRing R'] {D : Ends E O} {w : Place p}

theorem IsAut.near {g : 𝔾 p} (A : IsAut S g) {x : Pt O (S.Tor N) R} (h : S.Near x) {k : R →+* R'} [IsLocalHom k]
    (h' : S.Near ((x.pull (torMap N A.onH)).map k)) : S.Near (x.pull (torMap N A.onH)) :=
  ⟨by rw [A.map_eis]; exact h.1, by rw [← Pt.centre_map _ k]; exact h'.2⟩

theorem near_lower (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (le : S ≤ T) {x : Pt O (T.Tor N) R} (h : T.Near x) (un : T.Unr S x) {k : R →+* R'} [IsLocalHom k]
    (h' : S.Near ((x.pull (S.toTor T N le_rfl)).map k)) : S.Near (x.pull (S.toTor T N le_rfl)) :=
  (h.lower hS hT le un).2.2 (by rw [← Pt.centre_map _ k]; exact h'.2.seed)

section
variable (h : D.AtLevel S N) {x : Pt O (S.Tor N) R}
include h

theorem conj_le {g : 𝔾 p} (A : IsAut S g) {x'} (e : x' = x.pull (torMap N A.onH)) (hx : S.Near x) (hx' : S.Near x') :
    D.theory.T x' ≤ D.theory.T x ∧ D.theory.sheet x' ≤ D.theory.sheet x := by
  obtain ⟨B, _, _, _, u, k, _, hu, rfl⟩ := exists_fac hx
  rw [Pt.map_pull] at e
  subst e
  have hu' := A.near hu.near hx'
  have le : D.theory.T (u.pull (torMap N A.onH)) ≤ D.theory.T u := ideal_le_of_artinian_localHom fun C _ _ _ q _ z =>
    (on_map_iff_of_isArtinianRing h hu' q).1 (h.conj g A.mem A.fld A.lev _ _ (Pt.map_pull ..).symm ((on_map_iff_of_isArtinianRing h hu.near q).2 z) (nil_map hu'.seed q)).1
  rw [T_map h hu.near hx, T_map h hu' hx', sheet_map h hu.near hx, sheet_map h hu' hx']
  refine ⟨Ideal.map_mono le, Ideal.map_mono ?_⟩
  rw [sheet_eq_sat h hu.near hu.isAdicCompletion.flat, sheet_eq_sat h hu' (A.flat u hu.isAdicCompletion.flat), A.map_bdry]
  rw [T_eq_hat h hu', T_eq_hat h hu.near] at le
  exact fun r ⟨n, hn⟩ => ⟨n, fun b hb => sup_le_sup le (A.map_tors u) (hn b hb)⟩

theorem conj_eq {g : 𝔾 p} (A : IsAut S g) {x'} (e : x' = x.pull (torMap N A.onH)) (hx : S.Near x) (hx' : S.Near x') :
    D.theory.T x' = D.theory.T x ∧ D.theory.sheet x' = D.theory.sheet x := by
  have a := conj_le h A e hx hx'
  have b := conj_le h A.inv (by rw [e, Pt.pull_pull, A.cancel_tor A.inv (mul_inv_cancel g), Pt.pull_id]) hx' hx
  exact ⟨a.1.antisymm b.1, a.2.antisymm b.2⟩

theorem conj_hecke {g : 𝔾 p} (A : IsAut S g) {x'} (e : x' = x.pull (torMap N A.onH)) (hx : IsPointOfTheory D x) (hx' : S.Near x') (hw : w ∉ S) :
    D.theory.hecke x' (F.prime w) = D.theory.hecke x (F.prime (g • w)) := by
  replace hx' : IsPointOfTheory D x' := ⟨hx', (conj_eq h A e hx.1 hx').1.trans hx.2⟩
  obtain ⟨B, _, _, _, u, k, _, i, hu, rfl⟩ := exists_sub hx.1
  rw [Pt.map_pull] at e
  subst e
  have o := isPointOfTheory_of_map h hu i hx
  have o' := isPointOfTheory_of_map h (A.near hu hx'.1) i hx'
  have hw' := mt (A.lev w).1 hw
  rw [hecke_map h o'.1 hx' hw, hecke_map h hu hx hw']
  refine congrArg _ (polynomial_eq_of_artinian_localHom fun C _ _ _ q _ => ?_)
  rw [← o.hecke h q hw', ← o'.hecke h q hw]
  exact (h.conj g A.mem A.fld A.lev _ _ (Pt.map_pull ..).symm (o.art h q) (o'.art h q).nil).2 w hw

theorem central (hx : S.Near x) {a} (ha : a ∈ S.U) : (x.chr (fun _ => a) : R) - 1 ∈ D.theory.T x := by
  obtain ⟨B, _, _, _, u, g, _, -, hu, rfl⟩ := exists_sub hx
  rw [T_map h hu hx, Pt.coe_chr_map, ← g.map_one, ← map_sub]
  refine Ideal.mem_map_of_mem g (mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ z => ?_)
  rw [map_sub, ← Pt.coe_chr_map, h.central _ ((on_map_iff_of_isArtinianRing h hu q).2 ((Ideal.map_eq_bot_iff_le_ker q).2 z)) a ha]; simp

theorem hecke_deg (hx : IsPointOfTheory D x) (hw : w ∉ S) : (D.theory.hecke x (F.prime w)).coeff 0 = 1 ∧ (D.theory.hecke x (F.prime w)).natDegree ≤ N := by
  obtain ⟨B, _, _, _, u, g, _, i, hu, rfl⟩ := exists_sub hx.1
  have o := isPointOfTheory_of_map h hu i hx
  rw [hecke_map h hu hx hw, Polynomial.coeff_map, ← g.map_one]
  refine ⟨congrArg g (eq_of_artinian_localHom fun C _ _ _ q _ => ?_),
    Polynomial.natDegree_map_le.trans (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => eq_of_artinian_localHom fun C _ _ _ q _ => ?_)⟩
  · rw [← Polynomial.coeff_map, ← o.hecke h q hw, map_one, (h.hecke_deg _ (o.art h q) w hw).1]
  · rw [← Polynomial.coeff_map, ← o.hecke h q hw, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt ((h.hecke_deg _ (o.art h q) w hw).2.trans_lt hj)]

theorem hecke_bdd (hx : IsPointOfTheory D x) {k : ℕ} (hk : S.eis O N ^ k ≤ RingHom.ker x) :
    ∃ c ∉ x.centre, ∀ w ∉ S, ∀ i, x c * (D.theory.hecke x (F.prime w)).coeff i ∈ x.range := by
  obtain ⟨B, _, _, _, u, g, _, i, hu, rfl⟩ := exists_sub hx.1
  have nil : S.Nil u := ⟨hu.seed, k, ker_down i hk⟩
  have o : D.IsPointOfLocus D.e₀ u := ⟨nil, (T_eq h nil).symm.trans (isPointOfTheory_of_map h hu i hx).2⟩
  obtain ⟨c, hc, H⟩ := h.hecke_bdd u o
  refine ⟨c, by rwa [Pt.centre_map], fun w hw j => ?_⟩
  obtain ⟨a, e⟩ := H w hw j
  exact ⟨a, by rw [hecke_map h hu hx hw, hecke_eq h o hw, Polynomial.coeff_map, Pt.map_apply, Pt.map_apply, e, map_mul]⟩

theorem hecke_eis (h' : D.AtLevel S (N + 1)) {x : Pt O (S.Tor (N + 1)) R} (hx : IsPointOfTheory D x) (hρ : IsPointOfTheory D (x.pull (S.trunc N)))
    (z : S.GlobalCharacterIdeal O (Fin.last N) ≤ RingHom.ker x) (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) : D.theory.hecke x (F.prime w) =
      D.theory.hecke (x.pull (S.trunc N)) (F.prime w) * (1 - Polynomial.C (x.chr (S.glob (Fin.last N) (S.toCl φ)) : R) * Polynomial.X) := by
  obtain ⟨B, _, _, _, u, g, _, i, hu, rfl⟩ := exists_sub hx.1
  have o := isPointOfTheory_of_map h' hu i hx
  rw [Pt.map_pull] at hρ ⊢
  rw [hecke_map h' hu hx hw, hecke_map h hu.trunc hρ hw, map_lin, ← Polynomial.map_mul]
  refine congrArg _ (polynomial_eq_of_artinian_localHom fun C _ _ _ q _ => ?_)
  rw [Polynomial.map_mul, ← map_lin, ← o.hecke h' q hw, ← (isPointOfTheory_of_map h hu.trunc i hρ).hecke h q hw]
  exact h.hecke_eis _ (o.art h' q) (ker_up (ker_down i z) q) w hw φ hφ
end

variable (P : D.PartI) (hS : S.Large)
include P hS

theorem T_one {x : Pt O (S.Tor 1) R} (hx : S.Near x) : D.theory.T x = (S.GlobalCharacterIdeal O 0).map x := by
  have h : D.AtLevel S 1 := P.atLevel hS 0
  obtain ⟨B, _, _, _, u, g, _, -, hu, rfl⟩ := exists_sub hx
  rw [T_map h hu hx, ideal_map]
  refine congrArg _ (ideal_eq_of_artinian_localHom fun C _ _ _ q _ => ?_)
  rw [← T_map h hu (near_map hu q), T_eq h (nil_map hu.seed q), (P.one hS _ (nil_map hu.seed q)).1, ideal_map]

theorem sheet_one {x : Pt O (S.Tor 1) R} (hx : S.Near x) : D.theory.sheet x = (S.GlobalCharacterIdeal O 0 ⊔ tors O _).map x := by
  have h : D.AtLevel S 1 := P.atLevel hS 0
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := exists_fac hx
  have : S.bdry O 1 = ⊤ := by
    rw [bdry, show ({I | I ≠ ∅ ∧ I ≠ .univ} : Finset (Finset (Fin 1))) = ∅ by decide, Finset.prod_empty, Ideal.one_eq_top]
  rw [sheet_map h hu.near hx, ideal_map, sheet_eq_sat h hu.near hu.isAdicCompletion.flat, this, Ideal.map_top, Ends.hat₀, ← T_eq_hat h hu.near,
    T_one P hS hu.near, ← Ideal.map_sup]
  exact congrArg _ (le_antisymm (fun r ⟨k, hk⟩ => by simpa only [one_mul] using hk 1 (by rw [Ideal.top_pow]; trivial)) (le_sat _ _))

theorem hecke_one {x : Pt O (S.Tor 1) R} (hx : IsPointOfTheory D x) (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) :
    D.theory.hecke x (F.prime w) = 1 - Polynomial.C (x.chr (S.glob 0 (S.toCl φ)) : R) * Polynomial.X := by
  have h : D.AtLevel S 1 := P.atLevel hS 0
  obtain ⟨B, _, _, _, u, g, _, i, hu, rfl⟩ := exists_sub hx.1
  have o := isPointOfTheory_of_map h hu i hx
  rw [hecke_map h hu hx hw, map_lin]
  refine congrArg _ (polynomial_eq_of_artinian_localHom fun C _ _ _ q _ => ?_)
  rw [← map_lin, ← o.hecke h q hw]
  exact (P.one hS _ (o.art h q).nil).2 (o.art h q) w hw φ hφ

theorem raise (hT : T.Large) (uS : S.HasSplitArtinAndInjectiveUnits) (uT : T.HasSplitArtinAndInjectiveUnits) (le : S ≤ T) {x : Pt O (T.Tor (n + 2)) R} (hx : T.Near x) (un : T.Unr S x)
    {x₀} (e : x₀ = x.pull (S.toTor T _ le_rfl)) (h₀ : IsPointOfTheory D x₀) (reg : T.IsRegularPt x.centre) (reg₀ : S.IsRegularPt x₀.centre)
    (H : ∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      D.theory.hecke x₀ (F.prime w) = ∏ i, (1 - Polynomial.C (x.chr (T.emb i (T.loc w φ)) : R) * Polynomial.X)) :
    D.theory.T x = ⊥ ∧ ∀ w ∉ T, D.theory.hecke x (F.prime w) = D.theory.hecke x₀ (F.prime w) := by
  have h : D.AtLevel S (n + 2) := P.atLevel hS _
  have h' : D.AtLevel T (n + 2) := P.atLevel hT _
  obtain ⟨B, _, _, _, u, g, _, i, hu, rfl⟩ := exists_sub hx
  rw [Pt.map_pull] at e
  subst e
  replace un := unr_down i un
  rw [Pt.centre_map] at reg reg₀
  have o₀ := isPointOfTheory_of_map h (near_lower uS uT le hu un h₀.1) i h₀
  have key (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q] :=
    P.level hS hT le _ (nil_map hu.seed q) (unr_up un q) _ (Pt.map_pull ..).symm (o₀.art h q) (by rwa [Pt.centre_map]) (by rwa [Pt.centre_map])
      fun w hw hw' φ hφ => by
        have := H w hw hw' φ hφ
        simp only [map_lin, ← Polynomial.map_prod, hecke_map h o₀.1 h₀ hw', o₀.hecke h q hw'] at this ⊢
        rw [Polynomial.map_injective g i this]
  have o : IsPointOfTheory D u := ⟨hu, le_bot_iff.1 (ideal_le_of_artinian_localHom fun C _ _ _ q _ _ => (on_map_iff_of_isArtinianRing h' hu q).1 (key C q).1)⟩
  refine ⟨(o.map h' hx).2, fun w hw => ?_⟩
  have hw' : w ∉ S := fun m => hw (le m)
  rw [hecke_map h' hu (o.map h' hx) hw, hecke_map h o₀.1 h₀ hw']
  refine congrArg _ (polynomial_eq_of_artinian_localHom fun C _ _ _ q _ => ?_)
  rw [← o.hecke h' q hw, ← o₀.hecke h q hw', (key C q).2 w hw]

end ArtinAllFields.AdicCompletionLimits
