import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ReductionOfLifts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Hensel
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletionNormal
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function Charts R.Setting

section
variable {β κ A A' : Type} [Fintype β] [DecidableEq β] [CommRing A] [CommRing A'] {Y : β → Bool} {Ω : (β → κ) → A} {a : β → κ} {b : Bool}

theorem mono_mem_cut (π : κ → κ) (ε : κ → A) {v} (h : v ∈ cut Y Ω (π ∘ a) b) : mono π ε v ∈ cut Y (monomialTensorAction π ε Ω) a b := fun k => by
  simp only [mono_apply, monomialTensorAction, mul_mul_mul_comm (ε _) (v _), h (π k), Finset.mul_sum, comp_update]
  refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self, mul_left_comm]
  congr 2
  exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]

theorem Alt.exists_lift (h : Alt Y Ω) (u : IsUnit (Ω a)) {g : A →+* A'} (hg : Surjective g) {v} (hv : v ∈ cut Y (g ∘ Ω) a b) :
    ∃ x ∈ cut Y Ω a b, g ∘ x = v := by
  have : RingHomSurjective g := ⟨hg⟩
  let G : (κ → A) →ₛₗ[g] κ → A' := ⟨⟨(g ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  exact cut_le (W := (cut Y Ω a b).map G) (Ω := g ∘ Ω) (u.map g) (fun j e => ⟨_, e ▸ h.col_mem a j, rfl⟩) hv

theorem Alt.of_map {g : A →+* A'} (hg : Injective g) (h : Alt Y (g ∘ Ω)) : Alt Y Ω := fun a i j n x z => (map_eq_zero_iff _ hg).1 (h a i j n x z)

theorem move_map {ι P : Type} (g : A →+* A') (c : ι → ι) (lab : ι → P) (s e v) :
    g ∘ move c (Sym.gauge A lab s) e v = move c (Sym.gauge A' lab s) e (g ∘ v) := by ext (k | k) <;> simp [flipCoef]
end

def Sym.Triv {P : Type} (s : Sym P) : Prop := s.2.1 = 1 ∧ ∃ d, ∀ z, s.2.2 z = d

theorem Sym.Triv.act {ι P : Type} [Fintype ι] {s : Sym P} (h : Sym.Triv s) (c : ι → ι) (lab : ι → P) :
    ∃ e : ℤˣ, ∀ {A : Type} [CommRing A] (v : (ι ⊕ ι → ι ⊕ ι) → A), Sym.act c lab s v = ((e : ℤ) : A) • v :=
  h.2.elim fun _ k => ⟨_, Sym.act_const h.1 fun _ => k _⟩

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.Slice D} [X.Principal] {L B : D.Layer} {Q Q' : Finset D.Probe} {y : D.Pt X.toSliceRing}

theorem isUnit_two (y : D.Pt X.toSliceRing) : IsUnit (2 : X.O y) := by
  have : IsUnit ((2 : ℕ) : Iwasawa X.Λbar D.Γ) := (CharP.isUnit_natCast_iff (p := p) Fact.out).2 fun h => by
    have := Nat.le_of_dvd two_pos h; have := D.seven_le; omega
  refine .of_map ((X.reduction D.Γ).red y) _ ?_
  simpa [map_ofNat] using this.map (algebraMap _ (Localization.AtPrime y.asIdeal))

namespace Data
variable (C : Data X)

variable (B Q y) in
structure HasAsymmetricFibre : Prop extends Bottom X B Q y where
  large : C.N B ≤ Q.card
  triv : ∀ s : Sym ((⊤ : D.Layer).Places Q), (∀ v, C.j.equiv B Q _ v ∈ trueFlag X.toSliceRing B Q y.asIdeal.ResidueField true →
    C.j.equiv B Q _ (move (cPl B Q) (Sym.gauge _ (under le_top) s) s.2.1 v) ∈ trueFlag X.toSliceRing B Q y.asIdeal.ResidueField true) → Sym.Triv s

theorem exists_large (h : Bottom X B Q y) (le : L ≤ B) (k : L.Splits Q) : ∃ Q', Q ⊆ Q' ∧ L.Splits Q' ∧ C.N L ≤ Q'.card ∧ C.HasAsymmetricFibre B Q' y := by
  obtain ⟨Q', s, n, k, suf, t⟩ := exists_fibre_stabiliser_scalar h.1 h.3 le k C.j (C.N L + C.N B)
  exact ⟨Q', s, k, by omega, ⟨h.1, h.2, suf⟩, by omega, fun s => t s.2.2 s.2.1⟩

theorem orbitSum_tensor_mem_range (h : Case X L Q) (n : C.N L ≤ Q.card) {Y} (hY : Fits L.r Y) (y m) :
    orbitSum₂ (cPl L Q) (under le_top) m (tensor (C.wK L Q) Y) ∈ Set.range (C.f y) :=
  ((C.rational h.1 h.2 n).tensor Y hY m).elim fun a e => ⟨_, (C.f_algebraMap a).trans e⟩

theorem reduce {x z} (e : C.f y z = C.i x) : C.ρ x = C.loc y ((X.reduction D.Γ).red y z) := by rw [← C.rho_apply_eq_loc_reduction, C.i_inj e]

abbrev fib (y : D.Pt X.toSliceRing) : Localization.AtPrime y.asIdeal →ₐ[Iwasawa X.Λbar D.Γ] y.asIdeal.ResidueField := IsScalarTower.toAlgHom _ _ _

variable {C}

theorem HasAsymmetricFibre.exists_tensor (h : C.HasAsymmetricFibre B Q y) : ∃ Y a Ω, Fits B.r Y ∧ IsUnit (Ω a) ∧ tensor (C.wK B Q) Y = C.f y ∘ Ω := by
  obtain ⟨Y, hY, reg, a, u⟩ := C.sound h.1
  suffices ∀ a, tensor (C.wK B Q) Y a ∈ Set.range (C.f y) by
    choose Ω e using this
    refine ⟨Y, a, Ω, hY, .of_map ((X.reduction D.Γ).red y) _ (C.isUnit_of_loc ?_), (funext e).symm⟩
    rw [tensor_map] at e u
    rwa [← C.reduce (e a)]
  choose Ω e using fun a => ((X.reduction D.Γ).red_surjective y).exists.1 (reg a)
  have u := C.isUnit_of_loc ((e a).symm ▸ u)
  refine mem_range_of_orbitSum (C.orbitSum_tensor_mem_range h.self h.large hY y) cPl_invol (isUnit_two y) under_cPl₂ (C.f_inj y) (.span {(X.reduction D.Γ).uO y})
    (((C.ρ.comp (.fst _ _)).eqLocus ((C.ρ.comp (C.oy y)).comp (.snd _ _))).map (C.i.prodMap (.id _))) ?_ (v₁ := Ω) (fun a => ?_) fun s hs => ?_
  · rintro x z ⟨⟨o, z'⟩, (k : C.ρ o = C.ρ (C.oy y z')), eq⟩
    obtain ⟨eq', rfl : z' = z⟩ := Prod.mk.inj eq
    rw [Ideal.mem_span_singleton, ← Reduction.red_eq_zero_iff, map_sub, sub_eq_zero]
    exact C.loc_inj y ((C.rho_apply_eq_loc_reduction _).symm.trans (k.symm.trans (C.reduce eq'.symm)))
  · rw [tensor_map] at e ⊢
    exact ⟨(tensor (C.w B Q) Y a, Ω a), ((C.rho_apply_eq_loc_reduction _).trans (e a)).symm, rfl⟩
  have cut {a} := C.mem_cut_iff h.1 hY (Ω := (X.reduction D.Γ).red y ∘ Ω) (a := a) (A := y.asIdeal.ResidueField) one_ne_zero
    ((one_smul _ _).trans (funext e)).symm
  have fix := (Sym.act_map (c := cPl B Q) (lab := under le_top) ((fib y).toRingHom.comp ((X.reduction D.Γ).red y)) s Ω).trans
    (funext fun a => sub_eq_zero.1 ((map_sub ((fib y).toRingHom.comp ((X.reduction D.Γ).red y)) _ (Ω a)).symm.trans
      ((IsLocalRing.residue_eq_zero_iff _).2 fun k => hs a (.of_map ((X.reduction D.Γ).red y) _ k))))
  change Sym.act _ _ s ((fib y).toRingHom ∘ (X.reduction D.Γ).red y ∘ Ω) = (fib y).toRingHom ∘ (X.reduction D.Γ).red y ∘ Ω at fix
  have u' := (IsLocalRing.residue_ne_zero_iff_isUnit _).1
    (right_ne_zero_of_mul (right_ne_zero_of_mul ((congrFun fix a).trans_ne (u.map (fib y)).ne_zero)))
  obtain ⟨x, hx⟩ := (h.triv s fun v hv => (cut u (fib y) _ _).1 (by
    rw [← fix, Sym.act_eq, cut_smul (isUnit_sign _)]
    exact mono_mem_cut _ _ ((cut u' (fib y) _ _).2 hv))).act (cPl B Q) (under le_top)
  rw [hx] at hs ⊢
  rcases Int.units_eq_one_or x with rfl | rfl
  · simp
  · refine (hs a ?_).elim
    convert ((isUnit_two y).mul (.of_map _ _ u)).neg using 1
    simp; ring

theorem HasAsymmetricFibre.triv_of_fix (h : C.HasAsymmetricFibre B Q y) (le : L ≤ B) (k : Case X L Q) (σ : C.K →+* C.K) (hσ : ∀ z, σ (C.f y z) = C.f y z) {Y a} (hY : Fits L.r Y)
    (ha : tensor (C.wK L Q) Y a ≠ 0) {s} (hs : σ ∘ tensor (C.wK L Q) Y = Sym.act (cPl L Q) (under le_top) s (tensor (C.wK L Q) Y)) : Sym.Triv s := by
  have G := C.good k
  have g := C.good h.self
  have fl := flag_eq_of_tensor (a := a) G.vec (G.map σ).vec G.rank (G.map σ).rank hY (by rw [tensor_map σ]; exact (map_ne_zero σ).2 ha)
    (flipPerm_invol cPl_invol s.2.1).surjective (isUnit_flipCoef (d := Sym.gauge C.K (under le_top) s) (fun _ => isUnit_sign _) s.2.1)
    ((tensor_map ..).trans (hs.trans (Sym.act_eq ..))) true
  obtain ⟨Y, a, Ω, hY, u, e⟩ := h.exists_tensor
  have e' : tensor (C.wK.map σ B Q) Y = C.f y ∘ Ω := by rw [tensor_map σ, e]; exact funext fun _ => hσ _
  have n := (u.map (C.f y)).ne_zero
  have cut := C.mem_cut_iff h.1 hY (Ω := (X.reduction D.Γ).red y ∘ Ω) one_ne_zero
    (by rw [tensor_map] at e ⊢; rw [one_smul]; exact funext fun a => C.reduce (congrFun e a).symm) (u.map _) (fib y) true
  refine h.triv s fun v hv => (cut _).1 ?_
  let π := (fib y).toRingHom.comp ((X.reduction D.Γ).red y)
  obtain ⟨x, hx, rfl⟩ := (Alt.of_map (C.f_inj y) (e ▸ alt_tensor g.vec Y)).exists_lift u (g := π)
    (IsLocalRing.residue_surjective.comp ((X.reduction D.Γ).red_surjective y)) ((cut v).2 hv)
  rw [← move_map]
  refine map_mem_cut (Ω := Ω) π ((map_mem_cut_iff (C.f_inj y)).1 ?_)
  rw [← map_mem_cut_iff (C.f_inj y), ← e, ← flag_eq_cut g.vec g.rank hY (by rwa [e])] at hx
  rw [← e', ← flag_eq_cut (g.map σ).vec (g.map σ).rank hY (by rwa [e']), move_map]
  refine (G.map σ).of_pull (g.map σ) le (fl.ge ⟨_, G.flag_pull le _ _ hx, ?_⟩)
  rw [move_pull, show Sym.gauge C.K (under le_top) s ∘ under le = Sym.gauge C.K (under le_top) s from funext fun z => by
    simp only [comp_apply, Sym.gauge, under_under]]

variable (C)

theorem tensor_mul_mem (h : Bottom X B Q y) (le : L ≤ B) (k : Case X L Q) {Y} (hY : Fits L.r Y) (a b) :
    tensor (C.w L Q) Y a * tensor (C.w L Q) Y b ∈ Set.range (C.oy y) := by
  obtain ⟨Q', s, sp, n, as⟩ := C.exists_large h le k.splits
  obtain ⟨c, u, Y', hY', x⟩ := C.exists_ext k s ⟨k.safe, sp, h.suff.inU, as.suff.simple⟩ hY
  choose g e _ using x
  have os := C.orbitSum_tensor_mem_range (k.mono s sp) n hY' y
  have int := isIntegralElem_of_orbitSum os cPl_invol (isUnit_two y)
  obtain ⟨z, hz⟩ := mem_range_of_fixed (C.f_inj y) ((int (g a)).mul _ (int (g b))) fun σ hσ => by
    by_cases z : tensor (C.wK L Q') Y' (g a) = 0
    · simp [z]
    obtain ⟨t, ht⟩ := exists_act_of_fix os σ hσ
    obtain ⟨x, hx⟩ := (as.triv_of_fix le (k.mono s sp) σ.toRingHom hσ hY' z ht).act (cPl L Q') (under le_top)
    have eq (a) : σ (tensor (C.wK L Q') Y' a) = (x : ℤ) * tensor (C.wK L Q') Y' a := congrFun (ht.trans (hx _)) a
    rw [map_mul, eq, eq, mul_mul_mul_comm, sign_mul_self, one_mul]
  rw [tensor_map, comp_apply, comp_apply, ← map_mul, e, e, ← C.oy_algebraMap_eq_o (y := y), mul_mul_mul_comm, ← map_mul] at hz
  have u := (X.reduction D.Γ).isUnit_algebraMap y u
  obtain ⟨v, hv⟩ := (u.mul u).exists_left_inv
  exact ⟨v * z, by rw [map_mul, C.i_inj hz, ← mul_assoc, ← map_mul, hv, map_one, one_mul]⟩

variable {C} in
theorem HasAsymmetricFibre.vec_fixed (h : C.HasAsymmetricFibre B Q y) (le : L ≤ B) (k : Case X L Q) (n : C.N L ≤ Q.card) {Y a} (hY : Fits L.r Y) (ha : tensor (C.wK L Q) Y a ≠ 0)
    (σ : C.K →+* C.K) (hσ : ∀ z, σ (C.f y z) = C.f y z) (h𝔸 : ∀ x ∈ C.𝔸, σ x = x) (hF : ∀ t J, C.i (C.F.lay L Q t J) ∈ C.𝔸) (t b) :
    σ (C.wK L Q t b) = C.wK L Q t b := by
  have G := C.good k
  have fix (t J) : σ (C.wK L Q t (sel J)) = C.wK L Q t (sel J) := h𝔸 _ (G.form t J ▸ hF t J)
  choose J nJ using G.exists_ne
  obtain ⟨s, hs⟩ := exists_act fun m => (orbitSum_map σ m _).trans (h𝔸 _ ((C.rational k.1 k.2 n).both m))
  obtain ⟨x, hx⟩ := (h.triv_of_fix le k σ hσ hY ha (s := s) (by
    let c (t : Bool) : C.K := cond t (s.1 : ℤ) 1
    rw [Sym.act_eq, ← show c true * c false = (s.1 : ℤ) from mul_one _] at hs ⊢
    rw [← both_map, ← both_monomialTensorAction, ← both_smul] at hs
    rw [← tensor_map, ← tensor_monomialTensorAction, ← tensor_smul]
    unfold tensor; rw [hs])).act (cPl L Q) (under le_top)
  have eq (a b) : σ (C.wK L Q true a) * σ (C.wK L Q false b) = (x : ℤ) * (C.wK L Q true a * C.wK L Q false b) :=
    (map_mul ..).symm.trans (congrFun (hs.trans (hx _)) (Sum.elim a b))
  have one := eq (sel (J true)) (sel (J false))
  rw [fix, fix, right_eq_mul₀ (mul_ne_zero (nJ _) (nJ _))] at one
  simp only [one, one_mul] at eq
  cases t
  · exact mul_left_cancel₀ (nJ true) (by rw [← eq, fix])
  · exact mul_right_cancel₀ (nJ false) (by rw [← eq, fix])

end Data
end ArtinSoluble.L.LagrangianBundles

