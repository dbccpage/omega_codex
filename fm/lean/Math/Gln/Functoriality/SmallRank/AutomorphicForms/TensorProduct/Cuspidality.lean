import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section
variable {k M : Fld} [NumberField k] [NumberField M] {d : ℕ} {s : G} {σ : M ≃+* M} {η : Hecke k}
def IsLocalBaseChangeMap (C : CycExt k M d s σ η) (v : Pl k) (w : Pl M) (B : Cl (ptV k v) → Multiset (Cl (ptV M w))) : Prop :=
  (∀ (A : Isob k) (A' : Isob M), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → isobaricSupport A' w = (isobaricSupport A v).bind B) ∧
    (∀ a, Cu a → AllCuspidal (B a) ∧ rk (B a) = dm a ∧ ∀ χ : Chr (ptV k v), Continuous χ → B (tw χ a) = (B a).map (tw (cN C.le w χ))) ∧
    (∀ a b, Cu a → Cu b → ip (B a) (B b) = ((Finset.range d).filter fun j => a = tw (lch η v ^ j) b).card) ∧
    (∀ χ : Chr (ptV k v), Continuous χ → B (ch χ) = {ch (cN C.le w χ)}) ∧
    ∀ a, Cu a → ((∀ u, ‖(cc a u : ℂ)‖ = 1) → ∀ b ∈ B a, ∀ u, ‖(cc b u : ℂ)‖ = 1) ∧ B (mirrorClass a) = (B a).map mirrorClass ∧
      (tw (lch η v) a = a → ∀ b ∈ B a, dm a = d * dm b)
variable {C : CycExt k M d s σ η} {u : Pl k} {w : Pl M} {B : Cl (ptV k u) → Multiset (Cl (ptV M w))}
theorem exists_isLocalBaseChangeMap (I : In) [IsCMField k] [IsCMField M] (hk : IsUnramifiedCMField k) (hM : IsUnramifiedCMField M) (hd : d.Prime) (C : CycExt k M d s σ η)
    (h : ov C.le u = {w}) : ∃ B, IsLocalBaseChangeMap C u w B := I.locBC2 k M d s σ η C hd hk hM u w h
theorem ex_one_iff {x : Pt} {a : Cl x} : Ex a 0 ↔ ∀ u, ‖(cc a u : ℂ)‖ = 1 := by simp [Ex]
theorem supp_eq_singleton_of_cuspidal {a : Cl (ptV k u)} (h : Cu a) : supp a = {a} := h.supp
theorem isobaricSupport_baseChange_of_chars (hB : IsLocalBaseChangeMap C u w B) {X : Isob k} {X' : Isob M} (uX : Unit X) (uX' : Unit X') (wX : WBC C.le X X')
    {X₀ : Multiset (Chr (ptV k u))} (hX : ∀ χ ∈ X₀, Continuous χ) (e : isobaricSupport X u = X₀.map ch) :
    isobaricSupport X' w = (X₀.map (cN C.le w)).map ch := by
  rw [hB.1 X X' uX uX' wX, e, Multiset.bind_map, Multiset.map_map]
  rw [Multiset.bind_congr (g := fun χ => {ch (cN C.le w χ)}) fun χ m => hB.2.2.2.1 χ (hX χ m), Multiset.bind_singleton]
  rfl
theorem sing_B (hB : IsLocalBaseChangeMap C u w B) {a : Cl (ptV k u)} (cu : Cu a) (π₀ : CF k) {A₀ : Isob M} (uπ : Unit {π₀}) (uA : Unit A₀)
    (wA : WBC C.le {π₀} A₀) (e : localComponentClass π₀.f u = a) : isobaricSupport A₀ w = B a := by
  rw [hB.1 _ _ uπ uA wA, support_singleton_eq_local_support, e, cu.supp, Multiset.singleton_bind]
theorem unitarySupport_baseChange_of_twist (hB : IsLocalBaseChangeMap C u w B) (hw : und C.le w = u) {c a : Cl (ptV k u)} (ca : Cu a) {z : ℂ} (e : c = tw (nu _ z) a) (hc : Ex c 0)
    (hu : AllUnitaryChars (B a)) : AllUnitaryChars (B c) := fun b m => by
  have cc' : Cu c := e ▸ ca.tw (nu_cont z)
  have nb := (hB.2.2.2.2 c cc').1 (ex_one_iff.1 hc) b m
  rw [e, (hB.2.1 a ca).2.2 _ (nu_cont z)] at m
  obtain ⟨b', m', rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨χ, kχ, -, rfl⟩ := hu b' m'
  have kk : Continuous (cN C.le w (nu _ z) * χ) := (continuous_compNorm hw (nu_cont z)).mul kχ
  rw [twist_charClass] at nb ⊢
  exact ⟨_, kk, fun v => by simpa [centralChar_charClass kk] using nb v, rfl⟩
theorem unit_down (I : In) [IsCMField k] [IsCMField M] (hk : IsUnramifiedCMField k) (hM : IsUnramifiedCMField M) (hd : d.Prime) (C : CycExt k M d s σ η) (w : Pl M)
    {X Z A : Isob k} (uX : Unit X) (uZ : Unit Z) (W : IsWeakTensorProduct₂ X Z A)
    (pX : ∀ X', Unit X' → WBC C.le X X' → AllUnitaryChars (isobaricSupport X' w)) (pZ : ∀ Z', Unit Z' → WBC C.le Z Z' → AllUnitaryChars (isobaricSupport Z' w)) : Unit A := by
  have hb : ∀ A : Isob k, Unit A → ∃ A', Unit A' ∧ WBC C.le A A' := fun A uA =>
    let ⟨A', a, b, _⟩ := I.bc k M d s σ η C hd hk hM A uA; ⟨A', a, b⟩
  obtain ⟨X', uX', wX⟩ := hb X uX
  obtain ⟨Z', uZ', wZ⟩ := hb Z uZ
  obtain ⟨A', wA, dn, -⟩ := exists_weakBaseChange_nonunitary I C.le hb A w
  exact dn (b70 I M w X' Z' A' uX' uZ' (pX _ uX' wX) (pZ _ uZ' wZ) (wten_of_weak_base_change C.le W wX wZ wA)).1
theorem b7_core (I : In) [IsCMField k] [IsCMField M] (hk : IsUnramifiedCMField k) (hM : IsUnramifiedCMField M) (hd : d.Prime) (C : CycExt k M d s σ η)
    (hB : IsLocalBaseChangeMap C u w B) (hw : und C.le w = u) {X A : Isob k} (τ : CF k) (uX : Unit X) (uτ : τ.f.Unitary) (cτ : Cu (localComponentClass τ.f u))
    (pτ : AllUnitaryChars (B (localComponentClass τ.f u))) (pX : AllUnitaryChars (isobaricSupport X u)) (W : IsWeakTensorProduct₂ X {τ} A) :
    Unit A ∧ ∀ ρ ∈ A, ∀ b ∈ supp (localComponentClass ρ.f u), ∃ ψ : Chr (ptV k u), Continuous ψ ∧ b = tw ψ (localComponentClass τ.f u) := by
  have hb : ∀ A : Isob k, Unit A → ∃ A', Unit A' ∧ WBC C.le A A' := fun A uA =>
    let ⟨A', a, b, _⟩ := I.bc k M d s σ η C hd hk hM A uA; ⟨A', a, b⟩
  obtain ⟨X₀, hX₀, eX⟩ := exists_chars_of_allUnitaryChars pX
  obtain ⟨Q, hQ, eQ⟩ := exists_chars_of_allUnitaryChars pτ
  have cX := fun χ m => (hX₀ χ m).1
  have cQ := fun χ m => (hQ χ m).1
  have uT : Unit {τ} := unit_one.2 uτ
  have sT : ∀ T', Unit T' → WBC C.le {τ} T' → isobaricSupport T' w = B (localComponentClass τ.f u) := fun T' a b => sing_B hB cτ τ uT a b rfl
  have sX : ∀ X', Unit X' → WBC C.le X X' → isobaricSupport X' w = (X₀.map (cN C.le w)).map ch := fun X' a b => isobaricSupport_baseChange_of_chars hB uX a b cX eX
  have upsX : ∀ X', Unit X' → WBC C.le X X' → AllUnitaryChars (isobaricSupport X' w) := fun X' a b => by
    rw [sX X' a b]
    intro c m
    obtain ⟨_, m', rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨χ, m'', rfl⟩ := Multiset.mem_map.1 m'
    exact ⟨_, continuous_compNorm hw (cX χ m''), norm_characterCompNorm_eq_one (hX₀ χ m'').2, rfl⟩
  have uA : Unit A := unit_down I hk hM hd C w uX uT W upsX fun T' a b => by rw [sT T' a b]; exact pτ
  refine ⟨uA, fun ρ m b hb' => ?_⟩
  obtain ⟨A', uA', wA⟩ := hb A uA
  obtain ⟨X', uX', wX⟩ := hb X uX
  obtain ⟨T', uT', wT⟩ := hb {τ} uT
  have e := sup_core I uX' uT' (wten_of_weak_base_change C.le W wX wT wA) w (P := X₀.map (cN C.le w)) (Q := Q)
    (fun χ m => by
      obtain ⟨χ', m', rfl⟩ := Multiset.mem_map.1 m
      exact continuous_compNorm hw (cX χ' m')) cQ (sX X' uX' wX) ((sT T' uT' wT).trans eQ)
  have cb : Cu b := allCuspidal_support (by rw [rank_localComponent]; exact ρ.2) b hb'
  have ne : B b ≠ 0 := fun z => by
    have := (hB.2.1 b cb).2.1
    rw [z] at this
    have p := cb.pos
    simp [rk] at this
    omega
  obtain ⟨ξ, mξ⟩ := Multiset.exists_mem_of_ne_zero ne
  have m1 : ξ ∈ isobaricSupport A' w := by
    rw [hB.1 A A' uA uA' wA]
    exact Multiset.mem_bind.2 ⟨b, Multiset.mem_bind.2 ⟨ρ, m, hb'⟩, mξ⟩
  rw [e] at m1
  obtain ⟨α, mα, m2⟩ := Multiset.mem_bind.1 m1
  obtain ⟨β, mβ, rfl⟩ := Multiset.mem_map.1 m2
  obtain ⟨χ, mχ, rfl⟩ := Multiset.mem_map.1 mα
  have kχ := cX χ mχ
  have m3 : ch (cN C.le w χ * β) ∈ B (tw χ (localComponentClass τ.f u)) := by
    rw [(hB.2.1 _ cτ).2.2 χ kχ]
    refine Multiset.mem_map.2 ⟨ch β, ?_, twist_charClass _ _⟩
    rw [eQ]; exact Multiset.mem_map_of_mem _ mβ
  have ip0 : ip (B b) (B (tw χ (localComponentClass τ.f u))) ≠ 0 := fun z => scalarProduct_eq_zero_iff_disjoint.1 z _ mξ m3
  rw [hB.2.2.1 b _ cb (cτ.tw kχ)] at ip0
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero ip0)
  have kj : Continuous (lch η u ^ j) := localCharacter_npow η j u ▸ continuous_heckeChar_localChar _ _
  exact ⟨lch η u ^ j * χ, kj.mul kχ, by rw [← tw_tw]; exact (Finset.mem_filter.1 hj).2⟩
theorem rk_dvd {ρ : CF k} {u : Pl k} {N : ℕ} (h : ∀ b ∈ supp (localComponentClass ρ.f u), dm b = N) : N ∣ ρ.rk := by
  have p : 0 < dm (localComponentClass ρ.f u) := by rw [rank_localComponent]; exact ρ.2
  have e := rk_supp p
  rw [rank_localComponent] at e
  rw [← e]
  exact Multiset.dvd_sum fun a m => by
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
    rw [h b mb]
end
section
theorem b7 (I : In) : B7 := fun k _ _ hk u N a X A τ z hN hai uX uτ cl pX W => by
  obtain ⟨cu, dma, M, _, _, s, σ, η, C, w, π₀, A₀, ok, hov, -, uπ₀, cπ₀, uA₀, wA₀, pA₀⟩ := hai
  have hw : und C.le w = u := mem_placesOver₅.1 (hov ▸ Finset.mem_singleton_self w)
  obtain ⟨B, hB⟩ := exists_isLocalBaseChangeMap I hk ok.1 hN C hov
  have cτ : Cu (localComponentClass τ.f u) := cl ▸ cu.tw (nu_cont z)
  have pa : AllUnitaryChars (B a) := by
    rw [← sing_B hB cu π₀ (unit_one.2 uπ₀) uA₀ wA₀ cπ₀]; exact pA₀
  have pτ := unitarySupport_baseChange_of_twist hB hw cu cl (cc_unit uτ u) pa
  obtain ⟨uA, h⟩ := b7_core I hk ok.1 hN C hB hw τ uX uτ cτ pτ pX W
  refine ⟨uA, fun ρ m => rk_dvd (u := u) fun b hb => ?_⟩
  obtain ⟨ψ, kψ, rfl⟩ := h ρ m b hb
  rw [rank_class_twist kψ, cl, rank_class_twist (nu_cont _), dma]
theorem b7u (I : In) : B7u := fun k _ _ hk u N a A τ z hN hai uτ cl W => by
  obtain ⟨cu, dma, M, _, _, s, σ, η, C, w, π₀, A₀, ok, hov, -, uπ₀, cπ₀, uA₀, wA₀, pA₀⟩ := hai
  have hw : und C.le w = u := mem_placesOver₅.1 (hov ▸ Finset.mem_singleton_self w)
  obtain ⟨B, hB⟩ := exists_isLocalBaseChangeMap I hk ok.1 hN C hov
  have cτ : Cu (localComponentClass τ.f u) := cl ▸ cu.tw (nu_cont z)
  have pa : AllUnitaryChars (B a) := by
    rw [← sing_B hB cu π₀ (unit_one.2 uπ₀) uA₀ wA₀ cπ₀]; exact pA₀
  have pτ := unitarySupport_baseChange_of_twist hB hw cu cl (cc_unit uτ u) pa
  have ud : τ.f.dual.Unitary := (AutomorphicRepresentationsGL.cusps k _ τ.f).2.2.2.2.2.1 uτ
  have e1 : dualI {τ} = {cf τ.f.dual τ.2} := rfl
  refine unit_down I hk ok.1 hN C w (X := dualI {τ}) (Z := {τ}) (e1 ▸ unit_one.2 ud) (unit_one.2 uτ) W ?_ ?_
  · intro X' uX' wX
    have := sing_B hB cτ.dualClass_supercuspidal (cf τ.f.dual τ.2) (unit_one.2 ud) uX' (e1 ▸ wX) (localComponent_dual τ.f u)
    rw [this, (hB.2.2.2.2 _ cτ).2.1]
    intro c m
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨χ, kχ, nχ, rfl⟩ := pτ b mb
    exact ⟨χ⁻¹, TensorLocalData.cont_inv' kχ, fun v => by simp [nχ v], classDual_character χ⟩
  · intro Z' uZ' wZ
    rw [sing_B hB cτ τ (unit_one.2 uτ) uZ' wZ rfl]; exact pτ
end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
theorem pow_h {G : Type*} [CommGroup G] {a b : G} {i d : ℕ} (hb : b ^ d = 1) (e : a = b ^ i) : a ^ d = 1 := by
  rw [e, ← pow_mul, mul_comm, pow_mul, hb, one_pow]
theorem one_h {G : Type*} [CommGroup G] {a : G} {d d₁ : ℕ} (c : Nat.Coprime d d₁) (h : a ^ d = 1) (h₁ : a ^ d₁ = 1) : a = 1 :=
  orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes c (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one h₁))
theorem ne_h {G : Type*} [CommGroup G] {a : G} {d j : ℕ} (o : orderOf a = d) (h : j < d) (j0 : j ≠ 0) : a ^ j ≠ 1 := fun h1 => by
  have := orderOf_dvd_of_pow_eq_one h1
  rw [o] at this
  exact j0 (Nat.eq_zero_of_dvd_of_lt this h)
section
variable {k M : Fld} [NumberField k] [NumberField M] {d : ℕ} {s : G} {σ : M ≃+* M} {η : Hecke k}
  {C : CycExt k M d s σ η} {u : Pl k} {w : Pl M} {B : Cl (ptV k u) → Multiset (Cl (ptV M w))}
theorem allUnitaryChars_supI_of_weak_base_change (hB : IsLocalBaseChangeMap C u w B) (hw : und C.le w = u) {X : Isob k} {X' : Isob M} (uX : Unit X) (uX' : Unit X')
    (wX : WBC C.le X X') (pX : AllUnitaryChars (isobaricSupport X u)) : AllUnitaryChars (isobaricSupport X' w) := by
  obtain ⟨X₀, hX, e⟩ := exists_chars_of_allUnitaryChars pX
  rw [isobaricSupport_baseChange_of_chars hB uX uX' wX (fun χ m => (hX χ m).1) e]
  intro c m
  obtain ⟨_, m', rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨χ, m'', rfl⟩ := Multiset.mem_map.1 m'
  exact ⟨_, continuous_compNorm hw (hX χ m'').1, norm_characterCompNorm_eq_one (hX χ m'').2, rfl⟩
theorem one_of_sup (I : In) {w : Pl M} {T : Isob M} {c : Cl (ptV M w)} (cu : Cu c) (e : isobaricSupport T w = {c}) :
    ∃ ρ : CF M, T = {ρ} ∧ localComponentClass ρ.f w = c := by
  have ne : T ≠ 0 := fun z => by
    rw [z] at e; simp [isobaricSupport] at e
  obtain ⟨ρ, m⟩ := Multiset.exists_mem_of_ne_zero ne
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem m
  have p : 0 < dm (localComponentClass ρ.f w) := by rw [rank_localComponent]; exact ρ.2
  have e1 : supp (localComponentClass ρ.f w) + isobaricSupport R w = {c} := by simpa [isobaricSupport] using e
  have c1 := congrArg Multiset.card e1
  have c2 : 0 < (supp (localComponentClass ρ.f w)).card := Multiset.card_pos.2 (TensorLocalData.supp_ne p)
  rw [Multiset.card_add, Multiset.card_singleton] at c1
  have c3 : isobaricSupport R w = 0 := Multiset.card_eq_zero.1 (by omega)
  have R0 : R = 0 := Multiset.eq_zero_of_forall_notMem fun π m => by
    have p' : 0 < dm (localComponentClass π.f w) := by rw [rank_localComponent]; exact π.2
    obtain ⟨b, mb⟩ := Multiset.exists_mem_of_ne_zero (TensorLocalData.supp_ne p')
    have : b ∈ isobaricSupport R w := Multiset.mem_bind.2 ⟨π, m, mb⟩
    rw [c3] at this; simp at this
  have e2 : supp (localComponentClass ρ.f w) = {c} := by rwa [c3, add_zero] at e1
  subst R0
  have G := psi_good w
  refine ⟨ρ, rfl, (segment_first_statement_holds _ _ c G cu.pos (cu.gp G)).2.2.2 _ p (I.glob M _ ρ.f w ρ.2).2.2.2.2.1 ?_⟩
  rw [e2, cu.supp]
theorem B_single (P : Places) (hd : d.Prime) (hB : IsLocalBaseChangeMap C u w B) (hov : ov C.le u = {w}) {a : Cl (ptV k u)} {N : ℕ} (cu : Cu a)
    (hN : N.Prime) (ne : d ≠ N) (da : dm a = N) : ∃ c, Cu c ∧ dm c = N ∧ B a = {c} := by
  have ns : ¬ SplitIn C.le u := (not_splitIn_iff_placesOver_eq_singleton P C hd u).2 ⟨w, hov⟩
  have ord := orderOf_localCharacter_of_not_split P C hd ns
  have nz : B a ≠ 0 := fun z => by
    have := (hB.2.1 a cu).2.1
    rw [z] at this
    have p := cu.pos
    simp [rk] at this
    omega
  have fix : ∀ j ∈ Finset.range d, a = tw (lch η u ^ j) a → j = 0 := fun j mj e => by
    by_contra j0
    have hi : lch η u ^ j ≠ 1 := ne_h (G := Chr (ptV k u)) ord (Finset.mem_range.1 mj) j0
    have e1 := tw_of_pow hd (localCharacter_pow_degree_eq_one P C hd u) hi e.symm
    obtain ⟨b, mb⟩ := Multiset.exists_mem_of_ne_zero nz
    have e2 := (hB.2.2.2.2 a cu).2.2 e1 b mb
    have : d ∣ N := ⟨_, da ▸ e2⟩
    exact ne ((Nat.prime_dvd_prime_iff_eq hd hN).1 this)
  have c1 : (B a).card ≤ 1 := by
    refine (card_le_classScalarProduct_self (S := B a)).trans ?_
    rw [hB.2.2.1 a a cu cu]
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    rw [fix i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2, fix j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2]
  have c2 : (B a).card = 1 := le_antisymm c1 (Multiset.card_pos.2 nz)
  obtain ⟨c, e⟩ := Multiset.card_eq_one.1 c2
  refine ⟨c, (hB.2.1 a cu).1 c (by simp [e]), ?_, e⟩
  have := (hB.2.1 a cu).2.1
  rw [e] at this
  simpa [rk, da] using this
theorem exists_unique_place_over_compositum (P : Places) {M₁ K : Fld} [NumberField M₁] [NumberField K] {d₁ : ℕ} {s₁ t : G} {σ₁ : M₁ ≃+* M₁} {η₁ : Hecke k}
    {τ : K ≃+* K} (hd : d.Prime) (hd₁ : d₁.Prime) (ne : d ≠ d₁) (C : CycExt k M d s σ η) (C₁ : CycExt k M₁ d₁ s₁ σ₁ η₁)
    (D : CycExt M K d₁ t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le η₁)) {w₁ : Pl M₁} (hov : ov C.le u = {w}) (hov₁ : ov C₁.le u = {w₁}) :
    ∃ w₂, ov D.le w = {w₂} := by
  have hw : und C.le w = u := mem_placesOver₅.1 (hov ▸ Finset.mem_singleton_self w)
  refine (not_splitIn_iff_placesOver_eq_singleton P D hd₁ w).1 fun sp => ?_
  have e1 := (splitIn_iff P D hd₁ w).1 sp
  rw [localCharacter_nmH_eq_characterCompNorm hw] at e1
  obtain ⟨i, hi⟩ := (characterCompNorm_eq_one_iff P C hd hw (continuous_heckeChar_localChar η₁ u)).1 e1
  have n₁ : ¬ SplitIn C₁.le u := (not_splitIn_iff_placesOver_eq_singleton P C₁ hd₁ u).2 ⟨w₁, hov₁⟩
  have p1 : lch η₁ u ^ d₁ = 1 := localCharacter_pow_degree_eq_one P C₁ hd₁ u
  have p2 : lch η₁ u ^ d = 1 := pow_h (G := Chr (ptV k u)) (localCharacter_pow_degree_eq_one P C hd u) hi
  have cop : Nat.Coprime d d₁ := (Nat.coprime_primes hd hd₁).2 ne
  exact n₁ ((splitIn_iff P C₁ hd₁ u).2 (one_h (G := Chr (ptV k u)) cop p2 p1))
end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section
variable {k : Fld} [NumberField k] [IsCMField k]
theorem cusp_half (I : In) (F : Fl) (hk : IsUnramifiedCMField k) {u : Pl k} {N N' : ℕ} {a a'} {A : Isob k} {τ τ' : CF k} {z z' : ℂ} (hN : N.Prime)
    (hN' : N'.Prime) (ne : N ≠ N') (ha : AIt u N a) (ha' : AIt u N' a') (uτ : τ.f.Unitary) (uτ' : τ'.f.Unitary)
    (cl : localComponentClass τ.f u = tw (nu _ z) a) (cl' : localComponentClass τ'.f u = tw (nu _ z') a') (W : IsWeakTensorProduct₂ {τ} {τ'} A) :
    Unit A ∧ ∀ ρ ∈ A, N' ∣ ρ.rk := by
  obtain ⟨cu, dma, M, _, _, s, σ, η, C, w, π₀, A₀, ok, hov, hη, uπ₀, cπ₀, uA₀, wA₀, pA₀⟩ := ha
  obtain ⟨cu', dma', M₁, _, _, s₁, σ₁, η₁, C₁, w₁, π₁, A₁, ok₁, hov₁, hη₁, uπ₁, cπ₁, uA₁, wA₁, pA₁⟩ := ha'
  have hw : und C.le w = u := mem_placesOver₅.1 (hov ▸ Finset.mem_singleton_self w)
  have hw₁ : und C₁.le w₁ = u := mem_placesOver₅.1 (hov₁ ▸ Finset.mem_singleton_self w₁)
  have hM := ok.1
  have hM₁ := ok₁.1
  obtain ⟨B, hB⟩ := exists_isLocalBaseChangeMap I hk hM hN C hov
  have hb : ∀ A : Isob k, Unit A → ∃ A', Unit A' ∧ WBC C.le A A' := fun A uA =>
    let ⟨A', a, b, _⟩ := I.bc k M N s σ η C hN hk hM A uA; ⟨A', a, b⟩
  obtain ⟨c, cuc, dmc, eB⟩ := B_single F.places hN hB hov cu' hN' ne dma'
  obtain ⟨T₁, uT₁, wT₁⟩ := hb {π₁} (unit_one.2 uπ₁)
  have s₁' : isobaricSupport T₁ w = {c} := (sing_B hB cu' π₁ (unit_one.2 uπ₁) uT₁ wT₁ cπ₁).trans eB
  obtain ⟨π₂, rfl, cπ₂⟩ := one_of_sup I cuc s₁'
  have uπ₂ : π₂.f.Unitary := unit_one.1 uT₁
  obtain ⟨T', uT', wT'⟩ := hb {τ'} (unit_one.2 uτ')
  have cτ' : Cu (localComponentClass τ'.f u) := cl' ▸ cu'.tw (nu_cont z')
  have s' : isobaricSupport T' w = {tw (nu _ z') c} := by
    rw [sing_B hB cτ' τ' (unit_one.2 uτ') uT' wT' rfl, cl', (hB.2.1 a' cu').2.2 _ (nu_cont z'), eB, characterCompNorm_nu hw]
    rfl
  obtain ⟨τ₂, rfl, cτ₂⟩ := one_of_sup I (cuc.tw (nu_cont z')) s'
  have uτ₂ : τ₂.f.Unitary := unit_one.1 uT'
  obtain ⟨T, uT, wT⟩ := hb {τ} (unit_one.2 uτ)
  have cτ : Cu (localComponentClass τ.f u) := cl ▸ cu.tw (nu_cont z)
  have pa : AllUnitaryChars (B a) := by
    rw [← sing_B hB cu π₀ (unit_one.2 uπ₀) uA₀ wA₀ cπ₀]; exact pA₀
  have pT : AllUnitaryChars (isobaricSupport T w) := by
    rw [sing_B hB cτ τ (unit_one.2 uτ) uT wT rfl]
    exact unitarySupport_baseChange_of_twist hB hw cu cl (cc_unit uτ u) pa
  obtain ⟨i1, i2, t, t₁, τc, τ₁c, D, D₁, obj581, okD₁, -⟩ := F.comp k M M₁ N N' s σ η s₁ σ₁ η₁ C C₁ hN hN' ne hk ok ok₁
  obtain ⟨w₂, hw₂⟩ := exists_unique_place_over_compositum F.places hN hN' ne C C₁ D₁ hov hov₁
  obtain ⟨w₃, hw₃⟩ := exists_unique_place_over_compositum F.places hN' hN ne.symm C₁ C D hov₁ hov
  have hK := obj581.1
  have u₂ : und D₁.le w₂ = w := mem_placesOver₅.1 (hw₂ ▸ Finset.mem_singleton_self w₂)
  have le_eq : und C₁.le (und D.le w₂) = u := by
    rw [← placeUnder_trans C₁.le D.le w₂, show und (C₁.le.trans D.le) w₂ = und (C.le.trans D₁.le) w₂ from rfl, placeUnder_trans C.le D₁.le w₂, u₂, hw]
  have e₁ : und D.le w₂ = w₁ := by
    have : und D.le w₂ ∈ ov C₁.le u := mem_placesOver₅.2 le_eq
    rwa [hov₁, Finset.mem_singleton] at this
  have e₃ : w₂ = w₃ := by
    have : w₂ ∈ ov D.le w₁ := mem_placesOver₅.2 e₁
    rwa [hw₃, Finset.mem_singleton] at this
  subst e₃
  obtain ⟨A₂, uA₂, wA₂, -⟩ := I.bc M _ N' t₁ τ₁c _ D₁ hN' hM hK {π₂} (unit_one.2 uπ₂)
  obtain ⟨A₃, uA₃, wA₃, -⟩ := I.bc M₁ _ N t τc _ D hN hM₁ hK A₁ uA₁
  have W2 := ((I.wops k M C.le {π₁} 0 {π₂} 0).2 wT₁).2.2.2.2.2 _ D₁.le A₂ wA₂
  have W3 := ((I.wops k M₁ C₁.le {π₁} 0 A₁ 0).2 wA₁).2.2.2.2.2 _ D.le A₃ wA₃
  have e23 : A₂ = A₃ := I.smo _ A₂ A₃ uA₂ uA₃ (by
    filter_upwards [W2, W3] with v a b
    exact a.trans b.symm)
  obtain ⟨B₃, hB₃⟩ := exists_isLocalBaseChangeMap I hM₁ hK hN D hw₃
  have pA₂ : AllUnitaryChars (isobaricSupport A₂ w₂) := e23 ▸ allUnitaryChars_supI_of_weak_base_change hB₃ e₁ uA₁ uA₃ wA₃ pA₁
  have hunr : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le η₁).Unr w := fun x hx => by
    have := characterCompNorm_of_unramified hw (χ := lch η₁ u) hη₁ x hx
    rwa [← localCharacter_nmH_eq_characterCompNorm hw] at this
  have ai : AIt w N' c := ⟨cuc, dmc, _, i1, i2, t₁, τ₁c, _, D₁, w₂, π₂, A₂, okD₁, hw₂, hunr, uπ₂, cπ₂, uA₂, wA₂, pA₂⟩
  obtain ⟨A', wA, dn, dv⟩ := exists_weakBaseChange_nonunitary I C.le hb A w
  have := b7 I M hM w N' c T A' τ₂ z' hN' ai uT uτ₂ cτ₂ pT (wten_of_weak_base_change C.le W wT wT' wA)
  exact ⟨dn this.1, dv N' this.2⟩
theorem cuspT (I : In) (F : Fl) : TensorCuspidalityTwoPrimes := fun k _ _ hk u N N' a a' A τ τ' z z' hN hN' ne ha ha' uτ uτ' cl cl' W => by
  obtain ⟨uA, d'⟩ := cusp_half I F hk hN hN' ne ha ha' uτ uτ' cl cl' W
  obtain ⟨-, d⟩ := cusp_half I F hk hN' hN ne.symm ha' ha uτ' uτ cl' cl W.symm
  have r1 : τ.rk = N := by
    have := rank_localComponent τ.f u
    rw [cl, rank_class_twist (nu_cont _), ha.2.1] at this
    exact this.symm
  have r2 : τ'.rk = N' := by
    have := rank_localComponent τ'.f u
    rw [cl', rank_class_twist (nu_cont _), ha'.2.1] at this
    exact this.symm
  have r : rank A = N * N' := by rw [rkT I k _ _ _ W, rank_one, rank_one, r1, r2]
  have p : 0 < N * N' := Nat.mul_pos hN.pos hN'.pos
  have nz : A ≠ 0 := fun z => by
    have r0 : rank (0 : Isob k) = 0 := by simp [rank]
    rw [z, r0] at r; omega
  obtain ⟨σ, m⟩ := Multiset.exists_mem_of_ne_zero nz
  have cop : Nat.Coprime N N' := (Nat.coprime_primes hN hN').2 ne
  have dd : N * N' ∣ σ.rk := Nat.Coprime.mul_dvd_of_dvd_of_dvd cop (d σ m) (d' σ m)
  have le : N * N' ≤ σ.rk := Nat.le_of_dvd σ.2 dd
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem m
  have r3 : rank (σ ::ₘ R) = σ.rk + rank R := by simp [rank]
  have R0 : R = 0 := by
    by_contra h
    have := rank_pos h
    omega
  subst R0
  exact ⟨σ, uA σ m, rfl⟩
end
end AutomorphicTensorProduct
end
end
