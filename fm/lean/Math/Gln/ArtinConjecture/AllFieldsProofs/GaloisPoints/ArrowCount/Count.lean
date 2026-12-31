import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.ArrowCount.LocalConditions
import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.YArrows2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA ArtinSoluble.Tate Module LinearMap

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}
  {A κ : Type} [CommRing A] [IsCNL A] [Field κ] [Algebra A κ]

theorem triv_tate_iff {ρ ρ' : MatRep F.K.toSubgroup Unit κ} (hr : ∀ g, ρ' g () () = ρ g⁻¹ () ()) (v : F.Prime) :
    Triv ρ' v ↔ Triv ρ v := by
  refine ⟨fun h g hg => ?_, fun h g hg => ?_⟩
  · have := h g⁻¹ (inv_mem hg); rwa [hr, inv_inv] at this
  · rw [hr]; exact h _ (inv_mem hg)

theorem d0_tate {ρ ρ' : MatRep F.K.toSubgroup Unit κ} (hr : ∀ g, ρ' g () () = ρ g⁻¹ () ()) (v : F.Prime) :
    d0 ρ' v = d0 ρ v := by
  classical
  unfold d0; rw [propext (triv_tate_iff hr v)]

theorem tate_entry {ρ : MatRep F.K.toSubgroup Unit κ} (hp : (p : κ) = 0) (g : F.K.toSubgroup) :
    ρ.tate A g () () = ρ g⁻¹ () () := by
  rw [MatRep.tate_eq_dual hp F.mu, MatRep.dual_apply, Matrix.transpose_apply]

theorem two_prime (hp : (p : κ) = 0) (h : (2 : κ) = 0) : p = 2 := by
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have h2 : ((2 : ℕ) : κ) = 0 := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff κ p 2).1 h2)

section
variable {S : F.Lev} (ρ : MatRep F.K.toSubgroup Unit κ) (hρ : ρ.IsRep A S.set) (hp : (p : κ) = 0)
  (sl sl' : F.Prime → κ) (v : F.Prime)
  (hs : Deep v → ρ (tau v) () () - 1 = sl v * (ρ (frob v) () () - 1))
  (hs' : Deep v → ρ.tate A (tau v) () () - 1 = sl' v * (ρ.tate A (frob v) () () - 1))
  (hsym : Deep v → Triv ρ v → sl' v = sl v)
include hρ hp hs hs' hsym

omit hs hs' hsym in
theorem hρ' : (ρ.tate A).IsRep A S.set := hρ.tate S.isLevel.pPlaces_subset

omit hs hs' hsym in
theorem hd : d0 (ρ.tate A) v = d0 ρ v := d0_tate (tate_entry hp) v

omit hs hs' hsym in
theorem hd' : d0 ((ρ.tate A).tate A) v = d0 (ρ.tate A) v := by rw [MatRep.tate_tate, hd ρ hρ hp]

omit hs hs' hsym in
theorem loc_tate (h : Triv ρ v) : (ρ.tate A).loc v.place = ρ.loc v.place := by
  refine MonoidHom.ext fun g => ?_
  ext a b
  change ρ.tate A (toK g) () () = ρ (toK g) () ()
  rw [tate_entry hp, h _ (localToGlobal_mem_decomposition v g), h _ (inv_mem (localToGlobal_mem_decomposition v g))]

theorem iso_triv (hv : Deep v) (ht : Triv ρ v) {c : ρ.localOneCocycles A v.place} {c' : (ρ.tate A).localOneCocycles A v.place}
    (hc : c ∈ line ρ v (sl v)) (hc' : c' ∈ line (ρ.tate A) v (sl' v)) : Tate.pair A c.1 c'.1 = 0 := by
  have el := loc_tate ρ hρ hp v ht
  have t : IsTate A (ρ.loc v.place) (ρ.loc v.place) := by
    have := hρ.isTate v.place
    rwa [el] at this
  have m : c'.1 ∈ ρ.localOneCocycles A v.place := by
    have : c'.1 ∈ contCocycles A ((ρ.tate A).loc v.place).lin ∅ := c'.2
    rw [el] at this
    exact this
  let d : ρ.localOneCocycles A v.place := ⟨c'.1, m⟩
  have hd0 : d ∈ line ρ v (sl v) := by
    change c'.1 (localTau v) () = sl v * c'.1 (frobL v) ()
    rw [← hsym hv ht]; exact hc'
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.1 (finrank_line hρ (hd ρ hρ hp v) hv (hs hv))
  obtain ⟨a, ha⟩ := he ⟨c, hc⟩
  obtain ⟨b, hb⟩ := he ⟨d, hd0⟩
  have ha' : c = a • e.1 := congrArg Subtype.val ha.symm
  have hb' : d = b • e.1 := congrArg Subtype.val hb.symm
  have z : Tate.pair A e.1.1 e.1.1 = 0 := by
    have h := t.pair_flip e.1.2 e.1.2
    have h2 : (2 : κ) * Tate.pair A e.1.1 e.1.1 = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.1 h
    refine (mul_eq_zero.1 h2).resolve_left fun h => F.odd ?_
    exact two_prime hp h
  change t.form κ c d = 0
  rw [ha', hb', map_smul, map_smul, LinearMap.smul_apply, IsTate.form_apply, z, smul_zero, smul_zero]

theorem isotropy (hv : Wild v ∨ Deep v) (side : Bool) {c : ρ.localOneCocycles A v.place} {c' : (ρ.tate A).localOneCocycles A v.place}
    (hc : c ∈ LocalCondition ρ v side sl) (hc' : c' ∈ LocalCondition (ρ.tate A) v (!side) sl') : Tate.pair A c.1 c'.1 = 0 := by
  classical
  have B : c.1 ∈ ρ.localOneCoboundaries v.place → Tate.pair A c.1 c'.1 = 0 := by
    rintro ⟨x, hx⟩
    rw [← hx]
    exact (hρ.isTate v.place).pair_cobd x c'.2
  have B' : c'.1 ∈ (ρ.tate A).localOneCoboundaries v.place → Tate.pair A c.1 c'.1 = 0 := by
    rintro ⟨x, hx⟩
    rw [← hx]
    exact (hρ.isTate v.place).pair_cobd' c.2 x
  unfold LocalCondition at hc hc'
  by_cases hw : Wild v
  · by_cases hu : up v = side
    · rw [if_pos ⟨hw, hu⟩] at hc; exact B hc
    · rw [if_pos ⟨hw, by revert hu; cases up v <;> cases side <;> simp⟩] at hc'; exact B' hc'
  · rw [if_neg (fun h => hw h.1), if_neg hw] at hc hc'
    have hD := hv.resolve_left hw
    by_cases ht : Triv ρ v
    · exact iso_triv ρ hρ hp sl sl' v hs hs' hsym hD ht hc hc'
    · refine B ?_
      obtain ⟨hf, e⟩ := finrank_localCocycles hρ (hd ρ hρ hp v)
      have := hf
      rw [d0, if_neg ht, zero_add, show Dual.pDeg F.G v.place = 0 from if_neg hw, add_zero] at e
      have h1 := finrank_B1' (v := v) hρ
      rw [d0, if_neg ht, add_zero] at h1
      have top : (ρ.localOneCoboundaries v.place).comap (ρ.localOneCocycles A v.place).subtype = ⊤ :=
        Submodule.eq_top_of_finrank_eq (h1.trans e.symm)
      exact (top.ge Submodule.mem_top : c ∈ (ρ.localOneCoboundaries v.place).comap (ρ.localOneCocycles A v.place).subtype)

theorem orth (hv : Wild v ∨ Deep v) (side : Bool) (x : (ρ.tate A).localOneCocycles A v.place)
    (h : ∀ c ∈ LocalCondition (A := A) ρ v side sl, Tate.pair A c.1 x.1 = 0) : x ∈ LocalCondition (ρ.tate A) v (!side) sl' := by
  classical
  unfold LocalCondition at h ⊢
  by_cases hw : Wild v
  · by_cases hu : up v = side
    · rw [if_neg, if_pos hw]; · trivial
      rintro ⟨-, h'⟩
      rw [hu] at h'
      cases side <;> simp at h'
    · rw [if_pos ⟨hw, by revert hu; cases up v <;> cases side <;> simp⟩]
      rw [if_neg (fun h => hu h.2), if_pos hw] at h
      exact (hρ.isTate v.place).symm.mem_range_cobd x.2 fun c hc => by
        change Tate.pair A x.1 c = 0
        rw [(hρ.isTate v.place).pair_flip hc x.2, h ⟨c, hc⟩ trivial, neg_zero]
  · rw [if_neg (fun h => hw h.1), if_neg hw] at h ⊢
    have hD := hv.resolve_left hw
    have e0 : Dual.pDeg F.G v.place = 0 := if_neg hw
    obtain ⟨hf', e'⟩ := finrank_localCocycles (hρ' ρ hρ hp) (hd' ρ hρ hp v)
    have := hf'
    rw [e0, add_zero, hd ρ hρ hp] at e'
    have l' := finrank_line (hρ' ρ hρ hp) (hd' ρ hρ hp v) hD (hs' hD)
    by_cases ht : Triv ρ v
    · rw [d0, if_pos ht] at e'
      obtain ⟨e, e1, -⟩ := finrank_eq_one_iff'.1 (finrank_line hρ (hd ρ hρ hp v) hD (hs hD))
      let f : (ρ.tate A).localOneCocycles A v.place →ₗ[κ] κ := (hρ.isTate v.place).form κ e.1
      have f0 : range f ≠ ⊥ := fun h0 => e1 <| by
        have : e.1.1 ∈ ρ.localOneCoboundaries v.place := (hρ.isTate v.place).mem_range_cobd e.1.2 fun c hc =>
          (Submodule.mem_bot κ).1 (h0 ▸ mem_range_self f ⟨c, hc⟩)
        rw [ht.B1_eq_bot, Submodule.mem_bot] at this
        exact Subtype.ext (Subtype.ext this)
      have h1 := f.finrank_range_add_finrank_ker
      have h2 : 1 ≤ finrank κ (range f) := Submodule.one_le_finrank_iff.2 f0
      have le : line (ρ.tate A) v (sl' v) ≤ ker f := fun c hc =>
        iso_triv ρ hρ hp sl sl' v hs hs' hsym hD ht e.2 hc
      have eq := Submodule.eq_of_le_of_finrank_le le (by rw [l']; omega)
      rw [eq]
      exact h e.1 e.2
    · rw [d0, if_neg ht] at e'
      rw [Submodule.eq_top_of_finrank_eq (l'.trans e'.symm)]
      trivial

end

theorem arith {a b L T T' s d : ℕ} (h : a + (s + d) = b + L) (h' : L + T = s + T' + d) : a + T = b + T' := by omega

open Classical in
def trivSet (S : F.Lev) (ρ : MatRep F.K.toSubgroup Unit κ) (side : Bool) : Finset F.Prime :=
  S.primes.filter fun v => Wild v ∧ up v = side ∧ Triv ρ v

section Global
variable {S : F.Lev} (hS : S.IsDeep) (ρ : MatRep F.K.toSubgroup Unit κ) (hρ : ρ.IsRep A S.set)
  (side : Bool) (sl : F.Prime → κ)
  (hs : ∀ w, Deep w → ρ (tau w) () () - 1 = sl w * (ρ (frob w) () () - 1))
  (hsl : ∀ w, Deep w → w.place ∉ S → sl w = 0)

abbrev arr : Submodule κ ((F.G → κ) × (F.Prime → κ)) :=
  Gal.arrows S A (fun g => ρ g () ()) sl side fun _ g => ρ g () () - 1

abbrev pl (S : F.Lev) : S.primes → Place p := fun v => v.1.place

abbrev LocalCocycleSubmodule : Submodule κ (∀ i : S.primes, ρ.localOneCocycles A (pl S i)) :=
  Submodule.pi Set.univ fun i : S.primes => LocalCondition ρ i.1 side sl

abbrev globalC : Submodule κ (F.G → Unit → κ) :=
  ((LocalCocycleSubmodule (S := S) ρ side sl).comap (locAll S.set A (pl S) ρ)).map (ρ.cocycles A S.set).subtype

omit [IsCNL A] in
theorem mem_arrows_iff {x : (F.G → κ) × (F.Prime → κ)} : x ∈ arr (A := A) (S := S) ρ side sl ↔
    (∀ g g', x.1 (g * g') = x.1 g + ρ g () () * x.1 g') ∧ IsCont A x.1 ∧ (∀ g ∈ inertiaOff F.G S.set, x.1 g = 0) ∧
    (∀ w, Deep w → x.1 (tau w) = sl w * x.1 (frob w)) ∧
    (∀ v, Wild v ∧ up v = side → ∀ g ∈ Dec v, x.1 g = (ρ g () () - 1) * x.2 v) ∧
    ∀ v, ¬ (Wild v ∧ up v = side) → x.2 v = 0 := Iff.rfl

include hS in
theorem wild_or_deep (v : S.primes) : Wild v.1 ∨ Deep v.1 := hS _ (S.mem_primes.1 v.2)

def Φ : arr (A := A) (S := S) ρ side sl →ₗ[κ] (F.G → Unit → κ) where
  toFun x g _ := x.1.1 g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hρ hS hs hsl

theorem range_Φ : range (Φ (A := A) (S := S) ρ side sl) = globalC (A := A) (S := S) ρ side sl := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨⟨h, s⟩, hx⟩, rfl⟩
    obtain ⟨hm, hc, hu, hd, hv, -⟩ := (mem_arrows_iff ρ side sl).1 hx
    refine ⟨⟨fun g _ => h g, ⟨fun g g' => funext fun _ => ?_, IsCont.pi fun _ => hc, fun g hg => funext fun _ => hu g hg⟩⟩,
      fun i _ => ?_, rfl⟩
    · rw [Pi.add_apply, lin_unit]; exact hm g g'
    · change _ ∈ LocalCondition (A := A) ρ i.1 side sl
      unfold LocalCondition
      split_ifs with h1 h2
      · have := hv i.1 h1
        exact (mem_B1 ρ _ _).2 ⟨s i.1, fun g => this _ (localToGlobal_mem_decomposition _ g)⟩
      · trivial
      · have hD := (wild_or_deep hS i).resolve_left h2
        change h (toK (localTau i.1)) = sl i.1 * h (toK (frobL i.1))
        rw [localToGlobal_localTau hD, localToGlobal_localFrobenius]
        exact hd _ hD
  · rintro _ ⟨⟨c, hc⟩, hL, rfl⟩
    have hL' : ∀ i : S.primes, _ ∈ LocalCondition ρ i.1 side sl := fun i => hL i trivial
    have ex : ∀ v : F.Prime, Wild v ∧ up v = side → ∃ x : κ, ∀ g ∈ Dec v, c g () = (ρ g () () - 1) * x := fun v hv => by
      have := hL' ⟨v, hv.1.mem S⟩
      rw [LocalCondition, if_pos hv] at this
      obtain ⟨x, hx⟩ := (mem_B1 ρ v _).1 this
      exact ⟨x, fun g hg => hx ⟨g, coe_mem hg, g.2⟩⟩
    let s : F.Prime → κ := fun v => if hv : Wild v ∧ up v = side then (ex v hv).choose else 0
    refine ⟨⟨(fun g => c g (), s), (mem_arrows_iff ρ side sl).2 ⟨fun g g' => ?_, hc.cont.apply (), fun g hg => ?_, fun w hw => ?_,
      fun v h => ?_, fun v h => dif_neg h⟩⟩, rfl⟩
    · change c (g * g') () = _
      rw [hc.mul, Pi.add_apply, lin_unit]
    · change c g () = 0
      rw [hc.unr g hg]; rfl
    · by_cases hm : w.place ∈ S
      · have := hL' ⟨w, S.mem_primes.2 hm⟩
        rw [LocalCondition, if_neg (fun h => hw.not_wild h.1), if_neg hw.not_wild] at this
        have e : c (toK (localTau w)) () = sl w * c (toK (frobL w)) () := this
        rwa [localToGlobal_localTau hw, localToGlobal_localFrobenius] at e
      · change c (tau w) () = sl w * c (frob w) ()
        rw [hsl w hw hm, zero_mul, hc.unr _ ⟨w.place, hm, ((isTau_tau hw.not_wild).1).1.1⟩]; rfl
    · intro g hg
      change c g () = _ * s v
      rw [show s v = (ex v h).choose from dif_pos h]
      exact (ex v h).choose_spec g hg

omit hρ hs hsl hS in
theorem ker_Φ : finrank κ (ker (Φ (A := A) (S := S) ρ side sl)) = (trivSet S ρ side).card ∧
    FiniteDimensional κ (ker (Φ (A := A) (S := S) ρ side sl)) := by
  classical
  let N := trivSet S ρ side
  have key : ∀ x : ker (Φ (A := A) (S := S) ρ side sl), x.1.1.1 = 0 ∧ ∀ v, v ∉ N → x.1.1.2 v = 0 := by
    rintro ⟨⟨⟨h, s⟩, hx⟩, h0⟩
    have e : h = 0 := funext fun g => congrFun (congrFun (h0 : (fun g (_ : Unit) => h g) = 0) g) ()
    refine ⟨e, fun v hv => ?_⟩
    obtain ⟨-, -, -, -, h5, h6⟩ := (mem_arrows_iff ρ side sl).1 hx
    by_cases hc : Wild v ∧ up v = side
    · have this := h5 v hc
      by_contra ne
      refine hv (Finset.mem_filter.2 ⟨hc.1.mem S, hc.1, hc.2, fun g hg => sub_eq_zero.1 ?_⟩)
      exact (mul_eq_zero.1 ((this g hg).symm.trans (congrFun e g))).resolve_right ne
    · exact h6 v hc
  have mem : ∀ f : N → κ, ((0 : F.G → κ), fun v => if h : v ∈ N then f ⟨v, h⟩ else 0) ∈ arr (A := A) (S := S) ρ side sl :=
    fun f => (mem_arrows_iff ρ side sl).2 ⟨by simp, .const 0, by simp, by simp, fun v _ g hg => by
        by_cases hv : v ∈ N
        · rw [(Finset.mem_filter.1 hv).2.2.2 g hg, sub_self, zero_mul]; rfl
        · dsimp only; rw [dif_neg hv, mul_zero]; rfl,
      fun v hc => by dsimp only; rw [dif_neg fun hv => hc ⟨(Finset.mem_filter.1 hv).2.1, (Finset.mem_filter.1 hv).2.2.1⟩]⟩
  let f : ker (Φ (A := A) (S := S) ρ side sl) ≃ₗ[κ] (N → κ) :=
    { toFun := fun x v => x.1.1.2 v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨⟨_, mem f⟩, rfl⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext (key x).1.symm (funext fun v => by
        dsimp only; split_ifs with h
        · rfl
        · exact ((key x).2 v h).symm)))
      right_inv := fun f => funext fun v => by simp }
  exact ⟨by rw [f.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe], f.symm.finiteDimensional⟩

theorem finite_C : FiniteDimensional κ (globalC (A := A) (S := S) ρ side sl) :=
  have := Selmer.finite_cocycles (E.complex.mono F.le) S.isLevel hρ
  inferInstance

theorem finiteDimensional_arrows : FiniteDimensional κ (arr (A := A) (S := S) ρ side sl) := by
  have := (ker_Φ (A := A) (S := S) ρ side sl).2
  have hC := finite_C hS ρ hρ side sl hs hsl
  rw [← range_Φ hS ρ hρ side sl hs hsl] at hC
  have : FiniteDimensional κ (range (Φ (A := A) (S := S) ρ side sl)) := hC
  have := Module.Finite.equiv (Φ (A := A) (S := S) ρ side sl).quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (ker (Φ (A := A) (S := S) ρ side sl))

theorem finrank_arrows : finrank κ (arr (A := A) (S := S) ρ side sl) =
    finrank κ (globalC (A := A) (S := S) ρ side sl) + (trivSet S ρ side).card := by
  have := finiteDimensional_arrows hS ρ hρ side sl hs hsl
  rw [← (ker_Φ (A := A) (S := S) ρ side sl).1, ← range_Φ hS ρ hρ side sl hs hsl]
  exact (Φ (A := A) (S := S) ρ side sl).finrank_range_add_finrank_ker.symm

end Global

section Symm
variable {S : F.Lev} (hS : S.IsDeep) (ρ : MatRep F.K.toSubgroup Unit κ) (hρ : ρ.IsRep A S.set) (hp : (p : κ) = 0)
  (side : Bool) (sl sl' : F.Prime → κ)
  (hs : ∀ w, Deep w → ρ (tau w) () () - 1 = sl w * (ρ (frob w) () () - 1))
  (hs' : ∀ w, Deep w → ρ.tate A (tau w) () () - 1 = sl' w * (ρ.tate A (frob w) () () - 1))
  (hsl : ∀ w, Deep w → w.place ∉ S → sl w = 0) (hsl' : ∀ w, Deep w → w.place ∉ S → sl' w = 0)
  (hsym : ∀ w, Deep w → Triv ρ w → sl' w = sl w)
include hS hρ hp hs hs' hsl hsl' hsym

omit hsl hsl' in
theorem dual_L : ((LocalCocycleSubmodule (S := S) ρ side sl).map (pairAll hρ (pl S))).dualCoannihilator =
    LocalCocycleSubmodule (A := A) (S := S) (ρ.tate A) (!side) sl' := by
  classical
  ext x
  simp only [Submodule.mem_dualCoannihilator, Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Submodule.mem_pi, Set.mem_univ, forall_const, pairAll_apply]
  constructor
  · intro h i
    refine orth ρ hρ hp sl sl' i.1 (hs _) (hs' _) (hsym _) (wild_or_deep hS i) side (x i) fun c hc => ?_
    have hi := h (Pi.single i c) fun j => by
      rcases eq_or_ne j i with rfl | ne
      · rw [Pi.single_eq_same]; exact hc
      · rw [Pi.single_eq_of_ne ne]; exact Submodule.zero_mem _
    rw [Finset.sum_eq_single i (fun j _ ne => ?_) (fun h => (h (Finset.mem_univ i)).elim)] at hi
    · rw [Pi.single_eq_same] at hi; exact hi
    · rw [Pi.single_eq_of_ne ne]
      exact LinearMap.map_zero₂ ((hρ.isTate _).form κ) _
  · intro h y hy
    exact Finset.sum_eq_zero fun i _ =>
      isotropy ρ hρ hp sl sl' i.1 (hs _) (hs' _) (hsym _) (wild_or_deep hS i) side (hy i) (h i)

theorem finrank_arrows_symm :
    finrank κ (arr (A := A) (S := S) ρ side sl) = finrank κ (arr (A := A) (S := S) (ρ.tate A) (!side) sl') := by
  classical
  have hK := E.complex.mono F.le
  have hρ' := hρ.tate S.isLevel.pPlaces_subset
  have hLc : ∀ x : ∀ i : S.primes, ρ.localOneCocycles A (pl S i), (∀ i, (x i).1 ∈ ρ.localOneCoboundaries (pl S i)) → x ∈ LocalCocycleSubmodule (S := S) ρ side sl := by
    intro x hx i _
    change _ ∈ LocalCondition (A := A) ρ i.1 side sl
    unfold LocalCondition
    split_ifs with h1 h2
    · exact hx i
    · trivial
    · exact cobd_line ((wild_or_deep hS i).resolve_left h2) (hs _ ((wild_or_deep hS i).resolve_left h2)) _ (hx i)
  have hfc := Tate.finrank_condition hK S.isLevel (isReps S) hρ (LocalCocycleSubmodule (S := S) ρ side sl) hLc
  rw [dual_L hS ρ hρ hp side sl sl' hs hs' hsym, Fintype.card_unit, mul_one, Fintype.card_coe,
    index_eq, Nat.mul_div_cancel_left _ two_pos] at hfc
  rw [finrank_arrows hS ρ hρ side sl hs hsl, finrank_arrows hS (ρ.tate A) hρ' (!side) sl' hs' hsl',
    Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq]
  have hT : ∀ (η : MatRep F.K.toSubgroup Unit κ) (s : Bool),
      (trivSet S η s).card = ∑ v ∈ S.primes, if Wild v ∧ up v = s then d0 η v else 0 := fun η s => by
    rw [trivSet, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold d0
    split_ifs <;> simp_all
  have hfd : ∀ i : S.primes, FiniteDimensional κ (ρ.localOneCocycles A (pl S i)) := fun i => (hρ.isTate _).finrank_contCocycles.1
  have eL : finrank κ (LocalCocycleSubmodule (A := A) (S := S) ρ side sl) = ∑ i : S.primes, finrank κ (LocalCondition (A := A) ρ i.1 side sl) := by
    have e : LocalCocycleSubmodule (A := A) (S := S) ρ side sl ≃ₗ[κ] ∀ i : S.primes, LocalCondition (A := A) ρ i.1 side sl :=
      { toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
        invFun := fun x => ⟨fun i => (x i).1, fun i _ => (x i).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, finrank_pi_fintype]
  have sumL : finrank κ (LocalCocycleSubmodule (A := A) (S := S) ρ side sl) + (trivSet S ρ side).card =
      S.primes.card + (trivSet S (ρ.tate A) (!side)).card + F.d := by
    rw [hT, hT, eL, Finset.sum_coe_sort S.primes fun v => finrank κ (LocalCondition (A := A) ρ v side sl), ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun v hv => finrank_localCondition hρ (hd ρ hρ hp v) side sl (wild_or_deep hS ⟨v, hv⟩) (hs v),
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_assoc]
    congr 1
    simp only [hd ρ hρ hp]
    rw [← sum_locDeg F (!side), ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr ?_ fun v hv => if_pos (mem_wildLev.1 (Finset.mem_filter.1 hv).1)
    ext v
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨_, h1, h2⟩ => ⟨mem_wildLev.2 h1, h2⟩, ?_⟩
    rintro ⟨h1, h2⟩
    exact ⟨(mem_wildLev.1 h1).mem S, mem_wildLev.1 h1, h2⟩
  exact arith hfc sumL

end Symm

end ArtinAllFieldsProofs.YArrows2
