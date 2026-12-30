import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.JetRepresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.Toral
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.AuxiliaryPrimes
noncomputable section
namespace ArtinSoluble.L.Crys.WideLevels
open Filter Topology
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C A : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R : Root p C A} {D D' : Setting p} (h : R.Above D) {T : Set (Place p)}

theorem pR_eq_of_above (h : R.Above D) : D.pR = R.D.pR := congrArg (pPlaces p ∪ ·) h.R_eq
theorem isRep : (R.ρ.res h.le).IsRep R.Λ D.pR := by rw [pR_eq_of_above h]; exact R.rep.res h.le
theorem null_vert (u : D.B.PrimesAboveP D.K) (j g) (k : ∀ f : u.K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], f g = 1) : vert h u.emb j g = 1 :=
  (congrArg (Units.map _) (null_of_crys u.K D.B.odd (vertex R.seed D.B u.emb h.le j) (fun x => R.seed.pro_p j _ (R.D.K_le_kF (dec_mem x h).2) (R.D.act_K1 (dec_K1 h.le x) j))
    _ (crys R.seed h.B_eq h.le u.emb_mem j) g k)).trans (map_one _)
theorem cls_wild (χ : D.GK →ₜ* Cˣ) : Cls fun g => Wild (χ g) (red h g) := fun a g k μ m => by
  rw [map_mul, map_mul] at m
  rw [map_conj]; exact k μ ((spectrum.units_conjugate (R := C) (u := (red h).toHomUnits a)).le m)

theorem comp_cyc_eq_algebraNorm {g} (u : (D.B.fld D.K g)ˣ) (n : ‖u.1‖ = 1) : (D.B.comp g (cyc C D) u).1 = algebraMap ℚ_[p] C (Algebra.norm ℚ_[p] u.1) := by
  have e : ‖Algebra.norm ℚ_[p] u.1‖ = 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod]; exact Finset.prod_eq_one fun σ _ => (LocalCharacterWeights.norm_emb σ _).trans n
  rw [Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.1 (ne_zero_of_eq_one e)), zpow_eq_one_iff_right₀ p.cast_nonneg (by simp [hp.out.ne_one])] at e
  change algebraMap ℚ_[p] C (eps p (D.B.dec g (art _ u))).1 = _
  rw [D.B.eps_dec, cyclotomicCharacter_artinMap, e, zpow_zero, mul_one]

theorem exists_base (u : D.B.PrimesAboveP D.K) : ∃ (b : u.K.fixingSubgroup) (y : Cˣ), (∀ k : ℤ, k ≠ 0 → ¬ IsOfFinOrder (y ^ k)) ∧ cyc C D (D.B.loc D.K u.emb b) = y ^ (2 : ℤ) ∧
    ∀ j, ∃ m : ℤ, vert h u.emb j b = y ^ m ∧ ↑R.D.basic.κ ∣ m ∧ -2 * D.basic.top ≤ m := by
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨a, a0, rk, pr⟩ := halves u.K
  obtain ⟨x, e⟩ : IsUnit ((p + 1 : ℕ) : u.K) := (Nat.cast_ne_zero.2 p.succ_ne_zero).isUnit
  obtain ⟨y, ey⟩ : IsUnit ((p + 1 : ℕ) : C) := (Nat.cast_ne_zero.2 p.succ_ne_zero).isUnit
  have n : ‖x.1‖ = 1 := by rw [e, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]; simp
  have m := D.B.place_mem u.emb
  refine ⟨art _ x, y ^ a, fun k k0 f => ?_, Units.ext ((comp_cyc_eq_algebraNorm x n).trans ?_), fun j => ⟨_, Units.ext ?_, (w_dvd R.seed m j true).add (w_dvd R.seed m j false), ?_⟩⟩
  · obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_zpow_eq_one.1 f
    obtain ⟨n, n0, e⟩ := ((isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero k0 n0, (zpow_mul _ _ _).trans e⟩).of_pow a0).exists_pow_eq_one
    rw [← Units.val_eq_one, Units.val_pow_eq_pow_val, ey, ← Nat.cast_pow, Nat.cast_eq_one] at e
    simp [n0.ne', hp.out.ne_zero] at e
  · rw [e, ← map_natCast (algebraMap ℚ_[p] u.K), Algebra.norm_algebraMap, rk, zpow_ofNat]; simp [ey, pow_mul']
  · rw [coe_vert, crys R.seed h.B_eq h.le u.emb_mem j x n, ← zpow_natCast y, zpow_comm, zpow_add]
    simp only [e, map_natCast]
    rw [pr fun t => ((p + 1 : ℕ) : PadicAlgCl p) ^ R.seed.w (D.B.place u.emb) j t]; simp [ey]
  · have := neg_le_of_abs_le (w_le R.seed m j true); have := neg_le_of_abs_le (w_le R.seed m j false); rw [h.basic_eq]; omega

variable (R D) in
def pivotConjugates : Set D.GK := {x | ∃ a ∈ R.D.K, x.1 = a * R.γ * a⁻¹}
variable (R) in
def q₀ : Set (Place p) := R.γ_mem.choose.prime R.D.K
theorem q₀_set (h : R.Above D) : IsPrimeSet D.K (q₀ R) := (Place.isPrimeSet_prime _ _).mono h.le
theorem q₀_disj (h : R.Above D) : Disjoint D.pR (q₀ R) := Set.disjoint_right.2 fun w ⟨a, m, e⟩ k => R.γ_mem.choose_spec.1 (by
  simpa only [← e, inv_smul_smul] using R.D.isGoodModulus_basePlaces.stable _ (inv_mem m) w (pR_eq_of_above h ▸ k))
theorem pivot_mem_decomposition (h : R.Above D) : ∀ x ∈ pivotConjugates R D, ∃ w ∈ q₀ R \ pPlaces p, x.1 ∈ w.D := fun x ⟨a, m, e⟩ =>
  ⟨_, ⟨⟨a, m, rfl⟩, fun k => Set.disjoint_left.1 (q₀_disj h) (.inl k) ⟨a, m, rfl⟩⟩, by
    rw [e, Place.mem_D, mul_smul, inv_smul_smul, mul_smul, Place.mem_D.1 R.γ_mem.choose_spec.2]⟩

variable (Y : Tor D.K T (pivotConjugates R D)) (g : D.IsGoodModulus T) (τ : D.GK) (b : ∀ u : D.B.PrimesAboveP D.K, u.K.fixingSubgroup)
def Clean (χ : Chars Y.G C) : Prop := ¬ IsOfFinOrder (χ (Y.tor τ)) ∧ (∀ u : D.B.PrimesAboveP D.K, Wild (χ (Y.tor (D.B.loc D.K u.emb (b u)))) (red h (D.B.loc D.K u.emb (b u)))) ∧
  ∀ w ∈ T \ pPlaces p, Has (fun g => Wild (χ (Y.tor g)) (red h g)) w

include g
theorem tor_eps (x) (e : Y.tor x = 1) : eps p x = 1 := null_eps D fun f k =>
  (Y.ker x).1 e f (fun w n x m => k x (Place.eps_eq_one_of_mem_I (fun m => n (g.toIsLevel.2 m)) m)) fun y ⟨a, _, e⟩ => k y (by simp [e, R.eps_γ])
theorem tor_ell (h : R.Above D) (x) (e : Y.tor x = 1) : D.B.ell x = 0 := by
  have le := Base.Over.le_E (B := D.B) (L := D.K.toSubgroup)
  obtain ⟨f, k⟩ := exists_int (fun x : D.GK => D.B.ell x) (D.B.continuous_ell.comp continuous_subtype_val) fun x y => D.B.ell_mul (le x.2) (le y.2)
  exact (k x).1 ((Y.ker x).1 e f (fun w n x m => (k x).2 (D.B.ell_unr (fun m => n (g.toIsLevel.2 m)) m)) fun y ⟨a, _, e⟩ => (k y).2 (by simp only [e, Base.ell_conj, h.B_eq, R.ell_γ, smul_zero]))

@[reducible] def level (o : ArtinSoluble.Aux.Onto D.K ℤ_[p] (pPlaces p ∪ q₀ R) T) (i : ∃ w ∈ T \ D.pR, τ.1 ∈ w.I) (ne : ∃ χ, Clean h Y τ b χ)
    (tame : ∃ l : Y.G →ₜ* Multiplicative ℤ_[p], l ≠ 1 ∧ ∀ (u : D.B.PrimesAboveP D.K) g, l (Y.tor (D.B.loc D.K u.emb g)) = 1) (ns : ∀ w ∈ T \ pPlaces p, Has (Y.tor · ≠ 1) w) : R.Level D :=
  haveI el := D.B.hasEll_of Y.onto (tor_ell Y g h)
  { toAbove := h, T, level := g.toIsLevel, modulus := g, G := Y.G, tor := Y.tor, onto := Y.onto, tame, τ, τ_mem := i, base := b
    tor_unr := fun x ⟨w, n, m⟩ => (Y.ker x).2 fun _ u _ => u w n x m
    tor_eps := tor_eps Y g
    through := fun a m => (Y.ker _).2 fun _ _ t => t _ ⟨a, m, congrArg Subtype.val (Lines.inK_of_mem (h.good a m).fst)⟩
    wide := Y.wide D.B g.toIsLevel o (pivot_mem_decomposition h)
    E := D.B.edge Y.tor
    ell := el.1
    units := rfl
    clean := {χ | Clean h Y τ b χ}
    nonempty := ne
    isOpen := fun χ k => by
      have z {x} {M : Matrix (ZMod p) (ZMod p) C} (k : Wild (χ x) M) : ∀ᶠ χ in characterZariskiNhds χ, Wild (χ x) M := M.finite_spectrum.eventually_all.2 fun μ m => zariski_eventually_not_isOfFinOrder p (k μ m)
      have := zariski_eventually_not_isOfFinOrder p (χ := χ) (g := Y.tor τ) (μ := 1)
      simp only [mul_one, Units.isOfFinOrder_val] at this
      exact (this k.1).and ((eventually_all.2 fun u => z (k.2.1 u)).and (ev_all (tame_set g) (fun χ : Chars Y.G C => cls_wild h (χ.comp Y.tor)) fun w m => (k.2.2 w m).mono fun _ => z))
    clean_mul := fun χ k ξ f => by
      have f : ∀ x, IsOfFinOrder (ξ x)⁻¹ := fun x => ((MonoidHom.mk' (fun ξ : Chars Y.G C => ξ x) fun _ _ => rfl).isOfFinOrder f).inv
      have z {x} {M : Matrix (ZMod p) (ZMod p) C} (k : Wild (χ x) M) : Wild (χ x * ξ x) M := fun μ m e => k μ m (by
        rw [Units.val_mul, mul_right_comm] at e; simpa using e.mul (Units.isOfFinOrder_val.2 (f x)))
      exact ⟨fun e => k.1 (by simpa using e.mul (f (Y.tor τ))), fun u => z (k.2.1 u), fun w m => (k.2.2 w m).mono fun _ => z⟩
    base_ne := fun χ k u => by rw [red_ψ h]; exact (wild_loc h).1 (k.2.1 _) _
    clean_τ := fun _ k => k.1
    clean_tame := fun χ k w m => (k.2.2 w m).imp fun x k => ⟨k.1, (g.deep w m.1 m.2).2 ⟨k.1, x.2⟩, (wild_red h).1 k.2⟩
    nonsplit := fun w m => (em (w ∈ pPlaces p)).elim (fun k => let ⟨x, i, m, n⟩ := D.B.exists_ell_ne D.K k; ⟨⟨x, m⟩, w.I_le_D i, fun e => n (tor_ell Y g h _ e)⟩) fun n => ns w ⟨m, n⟩ }

theorem special (o : ArtinSoluble.Aux.Onto D.K ℤ_[p] (pPlaces p ∪ q₀ R) T) (v : D.B.PrimesAboveP D.K) (l : Y.G →ₜ* Multiplicative ℤ_[p]) (t : ∀ (u : D.B.PrimesAboveP D.K) g, l (Y.tor (D.B.loc D.K u.emb g)) = 1)
    (i : ¬ IsOfFinOrder (l (Y.tor τ))) (ns : ∀ w ∈ T \ pPlaces p, Has (fun g => ¬ IsOfFinOrder (l (Y.tor g))) w) :
    ∃ b, ∀ j, ∃ χ, Clean h Y τ b χ ∧ (∀ x, χ (Y.tor (D.B.loc D.K v.emb x)) * vert h v.emb j x = cyc C D (D.B.loc D.K v.emb x)) ∧
      ∀ u ≠ v, ∀ x, χ (Y.tor (D.B.loc D.K u.emb x)) = cyc C D (D.B.loc D.K u.emb x) ^ (D.basic.top + 2) := by
  choose b y inf ey m em dv ge using exists_base h
  refine ⟨b, fun j => ?_⟩
  have ex := extend (M := Cˣ) (fun u : D.B.PrimesAboveP D.K => Y.tor.comp (D.B.loc D.K u.emb)) (Y.wide D.B g.toIsLevel o (pivot_mem_decomposition h)) v
  obtain ⟨E, e⟩ := BaseAux.descend _ Y.onto (cyc C D) fun x e => (congrArg (Units.map _) (tor_eps Y g x e)).trans (map_one _)
  obtain ⟨η, a, c⟩ := ex (vert h v.emb j * (cyc C D).comp (D.B.loc D.K v.emb) ^ (D.basic.top + 1)) fun x k => by
    have : cyc C D (D.B.loc D.K v.emb x) = 1 := (congrArg (Units.map _) (null_eps D (g := D.B.loc D.K v.emb x) fun f _ => k (f.comp (D.B.loc D.K v.emb)))).trans (map_one _)
    simp [this, null_vert h v j x k]
  obtain ⟨θ, k⟩ : ∃ θ : Chars Y.G C, ∀ x, (l x = 1 → θ x = 1) ∧ (IsOfFinOrder (θ x) → IsOfFinOrder (l x)) :=
    (Chars.exists_char_padicLog_eq (p := p) (l := fun x => algebraMap ℚ_[p] C ((l x).toAdd : ℤ_[p])) ((continuous_algebraMap ℚ_[p] C).comp (continuous_subtype_val.comp l.continuous)) (by simp)).imp
      fun θ k x => ⟨fun e => (k x).2 (by simp [e]), fun f => by rw [show l x = 1 by simpa using (k x).1.symm.trans (padicLog_eq_zero_of_isOfFinOrder (Units.isOfFinOrder_val.2 f))]; exact .one⟩
  let χ (n : ℕ) : Chars Y.G C := E ^ (D.basic.top + 2) * η⁻¹ * θ ^ n
  have ap : ∀ n x, χ n x = E x ^ (D.basic.top + 2) * (η x)⁻¹ * θ x ^ n := fun n x => by simp [χ]; try rfl
  clear_value χ
  obtain ⟨n, x, z⟩ := ((show ∀ᶠ n in atTop, ¬ IsOfFinOrder (χ n (Y.tor τ)) by simp only [ap]; exact ev_inf (.inr (mt (k _).2 i))).and
    (ev_all (tame_set g) (fun n => cls_wild h ((χ n).comp Y.tor)) fun w m => (ns w m).mono fun x f =>
      show ∀ᶠ n in atTop, Wild (χ n (Y.tor x)) _ by simp only [ap]; exact ev_wild _ _ (mt (k _).2 f))).exists
  refine ⟨χ n, (and_iff_right_of_imp fun ⟨a, c⟩ => ⟨x, fun u => (wild_loc h).2 fun i => ?_, z⟩).2 ⟨fun x => ?_, fun u n x => ?_⟩⟩
  rotate_right
  · rw [← Units.val_mul, Units.isOfFinOrder_val]
    obtain rfl | n := eq_or_ne u v
    · rw [eq_mul_inv_of_mul_eq (a _), ey, em, em, ← zpow_sub, ← zpow_add]
      refine inf _ _ fun e => ?_
      have := Int.le_of_dvd (by omega) ((dv u j).sub (dv u i)); have := κ_ge R.D; omega
    · rw [c u n, ey, em, ← zpow_natCast, ← zpow_mul, ← zpow_add]; exact inf _ _ (by have := ge u i; omega)
  · rw [ap, (k _).1 (t v x), e, show η (Y.tor (D.B.loc D.K v.emb x)) = _ from a x]; simp; group
  · rw [ap, (k _).1 (t u x), e, show η (Y.tor (D.B.loc D.K u.emb x)) = 1 from c u n x]; simp
end ArtinSoluble.L.Crys.WideLevels
