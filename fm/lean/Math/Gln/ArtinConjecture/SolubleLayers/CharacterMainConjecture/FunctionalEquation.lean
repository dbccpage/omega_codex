import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.UniformExponent

noncomputable section
namespace ArtinSoluble.C
open Iwasawa System Expansion PowerSeries MatRep Lines

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)} {w : Place p} {W κ ι : Type}
  [CommRing W] [Field κ] [Algebra W κ] [Algebra ℤ_[p] W] [CA.IsCNL W] [PComplete p W]

def Good (K : Subgroup (𝔾 p)) (T : Set (Place p)) : Prop :=
  ∀ w ∈ T \ pPlaces p, w.IsDeep K ∧ ∃ (φ : K) (l : Dir p (Cl K T)), w.IsFrob K φ ∧ l (toCl _ T φ) ≠ 1

theorem dagger_xi (hp : p ≠ 2) (hK : K ≤ E.E) (hT : IsLevel K T) (h : Good K.toSubgroup T) {d} (hd : IsDagger (W := W) (K := K) (T := T) d) :
    Associated (xi W E.star K T) (d (xi W E K T)) := by
  have := zpFinite hT
  have hr := isRep_universalChar W hT
  have e := (selIdeal_eq hK hT d.toAlgHom.toRingHom ⟨fun _ => (MulEquiv.isUnit_map d).1⟩
    (ρ := (ofChar (universalChar W K.toSubgroup T)).tate (Iwasawa W (Cl K.toSubgroup T))) fun g => by
      simp [tate_apply, hd g, epsChar_eq (PComplete.mem_maximalIdeal p _) ((algebraMap W (Iwasawa W (Cl K.toSubgroup T))).comp (algebraMap ℤ_[p] W))]
      rw [← map_inv, ← map_inv]; rfl).2
  have b : IsBalanced E.star K T E.star.ConjugatePlaces := .tilde hK hT
  rw [← E.star_Pbar_eq_P, Selmer.selIdeal_tate hp b hr, ← hr.span_selDet b] at e
  rw [xi, ← Selmer.XiTilde_eq_Xi (E := E.star) hp hK hT hr fun w hw => (h w hw).imp_right fun ⟨φ, l, a, b⟩ =>
    ⟨φ, a, by simpa using (isPrimitive_euler W b).mem_nonZeroDivisors⟩]
  exact Fitting.associated_of_span_eq e

variable (W K) in
def cyclotomicCharacterUnits₂ : K.toSubgroup →* Wˣ := (Units.map (algebraMap ℤ_[p] W).toMonoidHom).comp ((eps p).toMonoidHom.comp K.toSubgroup.subtype)

theorem coe_cyclotomicCharacterUnits (g) : (cyclotomicCharacterUnits₂ K W g : W) = algebraMap ℤ_[p] W (eps p g) := rfl

theorem exists_line (hp : p ≠ 2) (hK : K ≤ E.E) : ∃ (S : Set (Place p)) (m : Dir p (Cl K.toSubgroup S)), IsLevel K S ∧
    (∀ w ∈ S \ pPlaces p, w.IsDeep K) ∧ (∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ m (toCl _ S g) ≠ 1) ∧
    ∃ g : K.toSubgroup, eps p g = 1 ∧ m (toCl _ S g) ≠ 1 := by
  obtain ⟨T, _, m, hT, d, mp, two⟩ := exists_two_directions_ordinary hp hK (isLevel_pPlaces _)
  obtain ⟨m', e⟩ := Aux.exists_cl (S := {w ∈ T | ¬ TrivOn (m.comp (toCl _ T)).toMonoidHom w.D}) (m.comp (toCl _ T)) fun w hw g hg => by
    by_cases t : TrivOn (m.comp (toCl _ T)).toMonoidHom w.D
    · exact t g (w.I_le_D hg)
    · rw [ContinuousMonoidHom.comp_toFun, ← cl_coe, cl_eq_one_of_mem_I (fun a => hw ⟨a, t⟩) hg, map_one]
  replace e : ∀ g, m' (toCl _ _ g) = m (toCl _ T g) := fun g => by rw [← cl_coe, e _ g.2]; rfl
  obtain ⟨_, h, -, a, -, -, b⟩ := two _ (.inl rfl)
  refine ⟨_, m', isLevel_min hT fun w hw t => ?_, fun w hw => d w ⟨hw.1.1, hw.2⟩, fun w hw => ?_, h, a, by rw [e, b]; simp⟩
  · obtain ⟨g, a, b⟩ := mp w hw; simpa using b.symm.trans (t g a)
  · obtain ⟨g, a, b⟩ := not_forall₂.1 hw.2; exact ⟨g, a, e g ▸ b⟩

set_option maxHeartbeats 800000 in
theorem no_symmetry [IsDomain W] [CharZero W] (hp : p ≠ 2) (hK : K ≤ E.E) (c : Bool → K.toSubgroup →* Wˣ) (a : Bool → ℤ_[p]ˣ)
    (hc : ∀ i (g : K.toSubgroup), eps p g = 1 → c i g = 1)
    (h : ∀ T, IsLevel K.toSubgroup T → ∃ τ : Bool → Iwasawa W (Cl K.toSubgroup T) →ₐ[W] Iwasawa W (Cl K.toSubgroup T),
      (∀ i g, τ i (of W (toCl _ T g)) = algebraMap W _ (c i g) * of W (pw _ (a i : ℤ_[p]) (toCl _ T g))) ∧
      (Good K.toSubgroup T → Associated (τ true (xi W E K T)) (τ false (xi W E K T))))
    (n1 : c true = c false → (a true : ℤ_[p]) ≠ a false) (n2 : c true * c false ≠ cyclotomicCharacterUnits₂ K W) : False := by
  classical
  obtain ⟨S, m, hS, dS, mS, g₀, e₀, m₀⟩ := exists_line hp hK
  have := zpFinite hS
  choose τ hτ rel using h
  have : CA.IsCNL W⟦X⟧ := {}
  obtain ⟨κ, _, _, inj⟩ : ∃ (κ : Type) (_ : Field κ) (_ : Algebra W⟦X⟧ κ), Function.Injective (algebraMap W⟦X⟧ κ) :=
    ⟨FractionRing W⟦X⟧, _, _, IsFractionRing.injective _ _⟩
  have : CharZero κ := charZero_of_injective_ringHom (f := (algebraMap W⟦X⟧ κ).comp PowerSeries.C) (inj.comp C_injective)
  let U := fun (w : Wˣ) (t : ℤ_[p]) => algebraMap W⟦X⟧ κ (PowerSeries.C (w : W) * bin W W (.ofAdd t))
  have U1 : U 1 0 = 1 := by simp [U]
  have Um : ∀ w t w' t', U (w * w') (t + t') = U w t * U w' t' := by intros; simp [U, bin_mul]; ring
  have Ui : ∀ {w t w' t'}, U w t = U w' t' → w = w' ∧ t = t' := fun {w t w' t'} e => by
    obtain rfl : w = w' := Units.ext (by simpa using congrArg constantCoeff (inj e))
    exact ⟨rfl, padic_injective (algebraMap _ W) (by simpa [coeff_bin] using congrArg (coeff 1) (inj e))⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Bool → K.toSubgroup →* κˣ, ∀ i g, χ i g = U (c i g) (a i * (m (toCl _ S g)).toAdd) :=
    ⟨fun i => MonoidHom.toHomUnits ⟨⟨fun g => U (c i g) (a i * (m (toCl _ S g)).toAdd), by simp [U1]⟩, fun _ _ => by simp [mul_add, Um]⟩, fun _ _ => rfl⟩
  have ex : ∀ T, IsLevel K.toSubgroup T → ∀ k : S ⊆ T, ∃ f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] W⟦X⟧,
      ∀ g, f (of W g) = bin W W (m (Cl.map le_rfl k g)) := fun T hT k =>
    have := zpFinite hT
    ⟨⟨ser (aug W _) (m.comp (Cl.map le_rfl k)), fun _ => ser_algebraMap _ _ _⟩, fun g => (ser_of _ _ g).trans (by simp)⟩
  choose f hf using ex
  have loc : ∀ {T} (hT : IsLevel K.toSubgroup T) (j : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] W⟦X⟧), IsLocalHom j.toRingHom := fun hT j =>
    have := zpFinite hT
    have := IsLocalHom.of_surjective (constantCoeff.comp j.toRingHom) fun w => ⟨algebraMap W _ w, by simp⟩
    isLocalHom_of_comp _ constantCoeff
  have val : ∀ T hT k i g, algebraMap W⟦X⟧ κ (f T hT k (τ T hT i (of W (toCl _ T g)))) = χ i g := fun T hT k i g => by
    have := zpFinite hT
    simp [hτ, hχ, hf, U, map_padicPow₂, ← padicPower_ofAdd]
  have oc : ∀ i g, ofChar (χ i) g () () = χ i g := by simp
  have rep : ∀ i, (ofChar (χ i)).IsRep W⟦X⟧ S := fun i =>
    (selIdeal_eq hK hS _ (loc hS ((f S hS le_rfl).comp (τ S hS i))) fun g => .trans (by simp) (val S hS le_rfl i g).symm).1
  have tt : ∀ i g, (ofChar (χ i)).tate W⟦X⟧ g () () = U ((cyclotomicCharacterUnits₂ K W / c i) g) (-a i * (m (toCl _ S g)).toAdd) := fun i g => by
    rw [tate_ofChar, div_eq_iff (Units.ne_zero _), hχ, ← Um, epsChar_eq (by rw [mem_max, map_natCast]; exact PComplete.mem_maximalIdeal p W)
      (PowerSeries.C.comp (algebraMap _ W))]
    simp [U, coe_cyclotomicCharacterUnits]
  let ρ := ![ofChar (χ true), (ofChar (χ true)).tate W⟦X⟧, ofChar (χ false), (ofChar (χ false)).tate W⟦X⟧]
  let cs := ![c true, cyclotomicCharacterUnits₂ K W / c true, c false, cyclotomicCharacterUnits₂ K W / c false]
  let as : Fin 4 → ℤ_[p] := ![a true, -a true, a false, -a false]
  have hρ : ∀ i g, ρ i g () () = U (cs i g) (as i * (m (toCl _ S g)).toAdd) := fun i g => by
    fin_cases i <;> first | exact tt _ g | exact (oc _ g).trans (hχ _ g)
  have nt : ∀ i g, m (toCl _ S g) ≠ 1 → ρ i g () () ≠ 1 := fun i g h e => by
    rw [hρ, ← U1] at e
    exact mul_ne_zero (by fin_cases i <;> simp [as]) (by simpa using h) (Ui e).2
  have reg : ∀ i, ∀ w ∈ S, localInv (ρ i).lin w = ⊥ := fun i w hw => localInv_eq_bot ((mS w hw).imp fun g => And.imp_right (nt i g))
  obtain ⟨n, Q, cos, l1, l2, np⟩ := exists_not_proportional (ℓ := 1) (ℓ' := 1) hp (.xi hK hS) (isDeepCoset hS) (rep true) (rep false)
    (fun w hw => ⟨reg 0 w hw.1, reg 2 w hw.1⟩) (fun w hw => ⟨reg 1 w hw.1, reg 3 w hw.1⟩)
    (fun i => sah_testGroup_of_ne_one (ρ i) (fun g h e => by
      have : cyclotomicCharacterUnits₂ K W g = 1 := Units.ext (by simp [coe_cyclotomicCharacterUnits, e])
      rw [hρ]; fin_cases i <;> simp [cs, hc _ g e, h, this, U1]) (nt i g₀ m₀))
    (distinct (ρ := ρ) fun i j e => by
      simp only [hρ] at e
      have ec : cs i = cs j := MonoidHom.ext fun g => (Ui (e g)).1
      have ea : as i = as j := mul_right_cancel₀ (by simpa using m₀) (Ui (e g₀)).2
      have key : ∀ {G : Type} [CommGroup G] (x y z : G) (u v : ℤ_[p]ˣ) (i j), (x = y → (u : ℤ_[p]) ≠ v) → x * y ≠ z →
          ![x, z / x, y, z / y] i = ![x, z / x, y, z / y] j → ![(u : ℤ_[p]), -u, v, -v] i = ![(u : ℤ_[p]), -u, v, -v] j → i = j := by
        clear * -
        intro G _ x y z u v i j h1 h2
        have h3 := h2.symm
        fin_cases i <;> fin_cases j <;> simp [-div_eq_iff_eq_mul, CharZero.eq_neg_self_iff, CharZero.neg_eq_self_iff] <;>
          first | exact h1 | exact fun e => (h1 e.symm).symm | simp [eq_div_iff_mul_eq', div_eq_iff_eq_mul, mul_comm y x, h2, h3]
      exact key (c true) (c false) (cyclotomicCharacterUnits₂ K W) _ _ i j n1 n2 ec ea)
    (fun h => absurd ringChar.eq_zero h) (by simpa using isLineMat_one (R := κ) 1 1) (by simpa using isLineMat_one (R := κ) 1 1)
  have new := l1.new
  obtain ⟨M, hM⟩ : ∃ M : Subgroup (𝔾 p), ∀ g : K.toSubgroup, ↑g ∈ M ↔ m (toCl _ S g) = 1 :=
    ⟨(m.comp (toCl _ S)).toMonoidHom.ker.map K.toSubgroup.subtype, fun g => Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective⟩
  have hV := hS.union (isPrimeSet_primes _ Q)
  obtain ⟨Q₁, aux, d1, onto⟩ := Aux.exists_onto hp (E.complex.mono hK) hV (Aux.Generates.compl (M := M) fun le => m₀ ((hM g₀).1 (le ⟨g₀.2, e₀⟩)))
  have frob : ∀ w ∈ Q₁, ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ m (toCl _ S φ) ≠ 1 := fun w hw => by
    obtain ⟨φ, hφ⟩ := w.exists_isFrob K
    obtain ⟨a, ha, aK, e⟩ := aux.cl_frob hw hφ
    exact ⟨⟨φ, hφ.mem⟩, hφ, by rwa [← cl_of_mem, e S Set.subset_union_left, cl_of_mem aK, Ne, ← hM]⟩
  have hT := hV.union aux.primeSet
  have := zpFinite hT
  have k : S ⊆ S ∪ primes K Q ∪ Q₁ := fun _ h => .inl (.inl h)
  obtain ⟨v, hv⟩ := (rel _ hT (by
    rintro w ⟨hw | hw, wp⟩
    · obtain ⟨φ, hφ⟩ := w.exists_isFrob K
      obtain ⟨f, hf⟩ := onto.frob_basis (S := S ∪ primes K Q ∪ Q₁) (fun _ : Unit => w) _ (fun _ => hφ) (fun _ => hw) (by simp) Set.subset_union_right
      refine ⟨hw.elim (fun h => dS w ⟨h, wp⟩) fun h => ?_, ⟨φ, hφ.mem⟩, (IsFiniteZpModule.coord ()).comp f, hφ, by rw [← cl_of_mem]; simp [hf ()]⟩
      obtain ⟨i, g, rfl⟩ := mem_primes.1 h; exact (new.deep i).deep.smul g.2
    · obtain ⟨φ, hφ, h⟩ := frob w hw
      exact ⟨d1 w hw, φ, m.comp (Cl.map le_rfl k), hφ, by simpa using h⟩)).symm
  choose u hu D eD hD using fun i => xi_expansion (χ := χ i) (Q := Q) (E := E) (S := S) (A := W⟦X⟧) hp (by cases i; exacts [l2, l1]) hT Set.subset_union_left
    (fun w hw => (frob w (hw.1.resolve_left hw.2)).imp fun g => And.imp_right fun h e => by
      cases i; exacts [nt 2 g h ((oc _ g).trans (congrArg Units.val e)), nt 0 g h ((oc _ g).trans (congrArg Units.val e))]) _ (loc hT ((f _ hT k).comp (τ _ hT i))) (val _ hT k i)
  let z := (algebraMap W W⟦X⟧).comp (algebraMap ℤ_[p] W)
  refine np ⟨algebraMap W⟦X⟧ κ (z (a false) ^ n * f _ hT k v) * u false / (algebraMap W⟦X⟧ κ (z (a true) ^ n) * u true), fun J => ?_⟩
  obtain ⟨F, hF⟩ := onto.free Q new.deep (fun i => .inr (new.isReps.mem i)) new.inj hT.stable Set.subset_union_right
    fun i => .inl (.inr (new.isReps.mem i))
  obtain ⟨j, hj⟩ := IsFiniteZpModule.exists_lift (p := p) (Sum.elim (fun i : Fin n => Multiplicative.ofAdd (if i ∈ J then 1 else 0 : ℤ_[p]))
    fun i : Fin n => .ofAdd (-if i ∈ J then 0 else 1))
  have ld : ∀ i, Lead n (ser (f _ hT k) (j.comp F) (τ _ hT i (xi W E K _))) (z (a i) ^ n * f _ hT k (τ _ hT i (D i J))) := fun i => by
    have one : ∀ g ∈ testGroup K S, ∀ t, j (F (toCl _ _ g)) = .ofAdd t → Lead 1 (ser (f _ hT k) (j.comp F) (τ _ hT i (of W (toCl _ _ g) - 1))) (z (a i) * z t) := by
      intro g hg t e
      obtain ⟨g1, g2⟩ := mem_testGroup.1 hg
      convert lead_bin (W := W) (R := W⟦X⟧) (.ofAdd ((a i : ℤ_[p]) * t)) using 1
      · simp [hτ, hc i g g2, hf, map_padicPow₂, g1, e, padicPower_ofAdd]
      · exact (map_mul z _ _).symm
    have := (HasExpansion.of_eq ((f _ hT k).comp (τ _ hT i)).toRingHom (eD i)).lead ((ser (f _ hT k) (j.comp F)).comp (τ _ hT i).toRingHom)
      (fun _ => constantCoeff_ser _ _ _) (x := fun q => z (a i) * if q ∈ J then 1 else 0) (y := fun q => z (a i) * if q ∈ J then 0 else 1)
      (fun q => ?_) fun q => ?_
    · rwa [form_smul, form_indicator, Fintype.card_fin] at this
    · have := one (inK _ (Q q).τ) (mem_testGroup.2 ⟨by rw [← cl_coe, coe_τ (new.deep q), cl_tau (new.deep q) (new.not_mem q)],
        Place.eps_eq_one_of_mem_I (new.deep q).moving.not_mem_pPlaces (τ_mem_I (new.deep q))⟩) (if q ∈ J then 1 else 0)
        (by simp only [← cl_coe, coe_τ (new.deep q), hF, hj]; rfl)
      rwa [apply_ite z, z.map_one, z.map_zero] at this
    · obtain ⟨γ, hγ, e⟩ := cos q
      obtain ⟨b, h1, h2⟩ := one (inK _ (Q q).φ) (by rwa [e, inK_coe, mul_one]) (-if q ∈ J then 0 else 1)
        (by simp only [← cl_coe, coe_φ (new.deep q), hF, hj]; rfl)
      refine ⟨-b, ?_, by rw [map_neg, h2]; split_ifs <;> simp⟩
      rw [mul_neg, ← h1, ← map_neg, ← map_neg, neg_sub]; rfl
  have e := congrArg (algebraMap W⟦X⟧ κ) ((ld true).unique (by rw [← hv, map_mul]; exact (ld false).mul (.zero _)))
  have hD' : ∀ i, algebraMap W⟦X⟧ κ (f _ hT k (τ _ hT i (D i J))) = u i * (ofChar (χ i)).galVec W⟦X⟧ S (S \ E.P) Q (fun _ => 1) (Charts.sel J) := fun i => hD i J
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ((((a true).isUnit.map z).pow n).map _).ne_zero (hu true))]
  simp only [map_mul, hD', constantCoeff_ser] at e ⊢
  linear_combination e

variable [CharZero κ] [FaithfulSMul W κ] [IsAlgClosed κ] {Θ Θ' : ∀ (K : LimitField p) T, Iwasawa W (Cl K.toSubgroup T)}

theorem Zeta.main (H : Zeta E K κ Θ) (H' : Zeta E.star K κ Θ') (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1)
    (fe : ∀ T, IsLevel K.toSubgroup T → Good K.toSubgroup T → ∀ d, IsDagger d → Associated (Θ K T) (d (Θ' K T)))
    (hS : IsLevel K S) : Associated (Θ K S) (xi W E K S) := by
  have := IsDomain.of_faithfulSMul W κ
  have := (algebraMap W κ).charZero
  obtain ⟨a, ha⟩ := H.C9 mu hS
  obtain ⟨b, hb⟩ := H'.C9 mu hS
  suffices h : (a : ℤ_[p]) = 1 by
    have := zpFinite hS
    refine (ha S hS (by simp)).trans (.of_eq (endo_eq (p := p) _ (fun g => ?_) _))
    rw [push_of, h, padicPow_one₂]
  by_contra ne
  have h0 := isLevel_pPlaces K.toSubgroup
  have := zpFinite h0
  obtain ⟨e, he, cl⟩ : ∃ e : Cl K.toSubgroup (pPlaces p) →* Wˣ, (∀ g, e (toCl _ _ g) = cyclotomicCharacterUnits₂ K W g) ∧ ∀ x (t : ℤ_[p]), e x = 1 → e (pw _ t x) = 1 := by
    obtain ⟨d, hd⟩ := exists_dagger W mu h0
    refine ⟨(((aug W _).comp d.toAlgHom).toMonoidHom.comp (of W)).toHomUnits, fun g => Units.ext (by simp [hd g, coe_cyclotomicCharacterUnits]), fun x t h => Units.ext ?_⟩
    have := map_dvd (aug W _) (map_dvd d (euler_one_sub_dvd_one_sub_padicPow W t x))
    simp only [map_sub, map_one, show aug W _ (d (of W x)) = 1 from congrArg Units.val h, sub_self, zero_dvd_iff, sub_eq_zero] at this
    exact this.symm
  have inj : ∀ t : ℤ_[p], (∀ g, e (pw _ t (toCl _ _ g)) = 1) → t = 0 := fun t h => by
    by_contra n
    obtain ⟨g, -, o⟩ := exists_eps K E.v_mem
    have := cl _ (((PadicInt.unitCoeff n)⁻¹ : ℤ_[p]ˣ)) (h g)
    rw [← padicPow_mul₂, (Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec n), ← Nat.cast_pow, padicPow_natCast₃, map_pow, he] at this
    exact o (p ^ t.valuation) (NeZero.ne _) (padic_injective (algebraMap _ W) (by simpa [coe_cyclotomicCharacterUnits] using congrArg Units.val this))
  obtain ⟨B, hB⟩ : ∃ B : K.toSubgroup →* Wˣ, ∀ g, B g = e (pw _ (b : ℤ_[p]) (toCl _ _ g)) :=
    ⟨e.comp ((pw _ (b : ℤ_[p])).comp (toCl _ _)).toMonoidHom, fun _ => rfl⟩
  refine no_symmetry (W := W) H.odd H.le (fun i => cond i 1 (cyclotomicCharacterUnits₂ K W / B)) (fun i => cond i a b) (fun i g h => ?_) (fun T hT => ?_)
    (fun h k => ne (k.trans (sub_eq_zero.1 (inj (b - 1) fun g => ?_)))) fun h => b.ne_zero (inj _ fun g => ?_)
  · have h1 : cyclotomicCharacterUnits₂ K W g = 1 := Units.ext (by simp [coe_cyclotomicCharacterUnits, h])
    cases i <;> simp [h1, hB, cl _ _ ((he g).trans h1)]
  · have := zpFinite hT
    obtain ⟨d, hd⟩ := exists_dagger W mu hT
    have hd' : ∀ x, d (of W x) = algebraMap W _ (e (Cl.map le_rfl hT.pPlaces_subset x)) * of W x⁻¹ :=
      (toCl_surjective _ _).forall.2 fun g => by simp [hd g, he, coe_cyclotomicCharacterUnits]
    refine ⟨fun i => cond i (push W (pw _ (a : ℤ_[p]))) (d.toAlgHom.comp ((push W (pw _ (b : ℤ_[p]))).comp d.toAlgHom)), fun i g => ?_, fun gd => ?_⟩
    · cases i <;> simp [hd', map_padicPow₂, he, hB, div_eq_mul_inv, mul_assoc]
    · have dp : ∀ w ∈ T \ S, w.IsDeep K := fun w hw => (gd w ⟨hw.1, fun h => hw.2 (hS.pPlaces_subset h)⟩).1
      exact (ha T hT dp).symm.trans ((fe T hT gd d hd).trans (((hb T hT dp).trans ((dagger_xi H.odd H.le hT gd hd).map _)).map d))
  · have : cyclotomicCharacterUnits₂ K W g = B g := div_eq_one.1 (DFunLike.congr_fun h g).symm
    rw [hB, ← sub_add_cancel (b : ℤ_[p]) 1, padicPow_add₂, padicPow_one₂, map_mul, he] at this
    simpa using this
  · simpa [hB] using DFunLike.congr_fun h g

end ArtinSoluble.C
