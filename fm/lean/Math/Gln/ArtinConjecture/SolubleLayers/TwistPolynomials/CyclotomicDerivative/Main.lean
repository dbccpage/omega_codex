import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CyclotomicDerivative.Algebra
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Unfolding
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.ResidueAxis
namespace ArtinSoluble.G.CyclotomicDerivative
open R Charts PlaceDescent Ctx
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι ι' σ σ' : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype σ']
  {χ χ₀ : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {π : ι' → ι} {v x y z : Place p} {W Z : Set (Place p)} {e : Bool} {g : 𝔾 p}

variable (D L) in
def hull (Z : Set (Place p)) : Set (Place p) := {y | ∃ z ∈ Z, y ∈ z.prime L ∨ y ∈ (D.c • z).prime L}

theorem mem_hull (h : z ∈ Z) : z ∈ hull D L Z := ⟨z, h, .inl (z.mem_prime_self _)⟩

theorem hull_ind {P : Place p → Prop} (h : ∀ z ∈ Z, P z) (s : ∀ g, g ∈ L ∨ g = D.c → ∀ y, P y → P (g • y)) : ∀ y ∈ hull D L Z, P y := by
  rintro _ ⟨z, hz, ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩⟩
  exacts [s g (.inl hg) _ (h z hz), s g (.inl hg) _ (s _ (.inr rfl) _ (h z hz))]

theorem cSet_hull (hL : IsFld D L) (h : Z.Finite) : IsCStablePrimeSet D L (hull D L Z) where
  stable g hg y := fun ⟨z, hz, a⟩ => ⟨z, hz, a.imp (mem_prime_trans (smul_mem_prime hg y)) (mem_prime_trans (smul_mem_prime hg y))⟩
  finite := (h.image Place.char).subset (Set.image_subset_iff.2 (hull_ind (fun z hz => ⟨z, hz, rfl⟩) fun _ _ _ a => by simpa using a))
  cStable y := fun ⟨z, hz, a⟩ => ⟨z, hz, a.symm.imp (fun a => mem_prime_trans (psmul hL.conj_mem a) (Fld.cc hL z)) (psmul hL.conj_mem)⟩

theorem cSet_prime (h : IsCStablePrimeSet D L W) (a : y ∈ z.prime L) (hz : z ∈ W) : y ∈ W := let ⟨g, hg, e⟩ := a; e ▸ h.stable g hg z hz
theorem cSet_mono (h : IsCStablePrimeSet D L W) (le : L' ≤ L) : IsCStablePrimeSet D L' W := ⟨⟨fun g hg => h.stable g (le hg), h.finite⟩, h.cStable⟩
theorem cSet_union (h : IsCStablePrimeSet D L W) (h' : IsCStablePrimeSet D L Z) : IsCStablePrimeSet D L (W ∪ Z) :=
  ⟨h.toIsPrimeSet.union h'.toIsPrimeSet, fun y => Or.imp (h.cStable y) (h'.cStable y)⟩

theorem disjoint_hull (hL : IsFld D L) (h : IsCStablePrimeSet D L W) (hz : z ∉ W) : Disjoint W (hull D L {z}) := Set.disjoint_left.2 <| by
  rintro y hy ⟨_, rfl, a | a⟩
  exacts [hz (cSet_prime h (mem_prime_symm a) hy), hz (cSet_prime h (mem_prime_symm (Fld.cc hL _)) (h.cStable _ (cSet_prime h (mem_prime_symm a) hy)))]

theorem isFld_K₂ : IsFld D D.K := IsLayer.isFld (.inl rfl)
theorem mem_Kc_of_mem_or_eq_c (hL : IsFld D L) (h : g ∈ L ∨ g = D.c) : g ∈ D.Kc := h.elim (fun a => D.setting_le_conjugationFixedField (hL.reached.le_K a)) (· ▸ D.conjugation_mem_conjugationFixedField)
theorem good_hull (hL : IsFld D L) (h : D.Good z) : ∀ y ∈ hull D L {z}, D.Good y :=
  hull_ind (by simpa) fun _ hg _ => (D.good_smul (D.basicData_Kc_le_F (mem_Kc_of_mem_or_eq_c hL hg))).2

theorem notMem_hull (hL : IsFld D L) (hi : Inert D L v) (h : D.Good z) : z ∉ hull D L {v} := by
  rintro ⟨_, rfl, a⟩
  exact not_inert hL.reached.le_K (.inr h) (inert_prime hL (a.elim id (mem_prime_trans · hi)) hi)

theorem line_hull (hL : IsLayer D L) (h : ∀ z ∈ Z, Line D z ∧ z.I ≤ L) : ∀ y ∈ hull D D.K Z, Line D y ∧ y.I ≤ L :=
  hull_ind h fun _ hg _ a => ⟨a.1.smul (mem_Kc_of_mem_or_eq_c isFld_K₂ hg), I_le_smul (hL.conj_mem _ (mem_Kc_of_mem_or_eq_c isFld_K₂ hg)) a.2⟩

theorem deg_hull (hL : IsLayer D L) (hL' : IsLayer D L') : ∀ y ∈ hull D D.K {z}, deg L L' y = deg L L' z :=
  hull_ind (by simp) fun _ hg _ => (deg_smul (hL.conj_mem _ (mem_Kc_of_mem_or_eq_c isFld_K₂ hg)) (hL'.conj_mem _ (mem_Kc_of_mem_or_eq_c isFld_K₂ hg))).trans

theorem split_hull (hL : IsLayer D L) (s : z.Split D.K L) (h : y ∈ hull D D.K {z}) : y.Split D.K L :=
  deg_eq_one.1 ((deg_hull (.inl rfl) hL y h).trans (deg_eq_one.2 s))

theorem line_single (l : Line D z) (s : z.Split D.K L) : ∀ y ∈ ({z} : Set _), Line D y ∧ y.I ≤ L := by
  rintro _ rfl; exact ⟨l, I_le_of_split s (Base.I_le l)⟩

open Classical in
variable (L) in
noncomputable def ind (z y : Place p) : ℤ := if y ∈ z.prime L then 1 else 0

theorem ind_prime (h : x ∈ y.prime L) : ind L z x = ind L z y := by
  classical exact if_congr ⟨mem_prime_trans (mem_prime_symm h), mem_prime_trans h⟩ rfl rfl

variable (D L) in
noncomputable def sgn (z y : Place p) : ℤ := ind L z y - ind L z (D.c • y)

theorem slopes_sgn (hL : IsFld D L) (z) : Slopes D L True (hull D L {z}) (sgn D L z) where
  zero y h := by
    rw [sgn, ind, ind, if_neg fun a => h ⟨z, rfl, .inl a⟩,
      if_neg fun a => h ⟨z, rfl, .inr (mem_prime_trans (mem_prime_symm (Fld.cc hL y)) (psmul hL.conj_mem a))⟩, sub_self]
  smul g hg y := by rw [sgn, ind_prime (smul_mem_prime hg y), ind_prime (psmul hL.conj_mem (smul_mem_prime hg y)), sgn]
  conj _ y := by rw [sgn, sgn, ind_prime (Fld.cc hL y), neg_sub]

theorem sgn_self (hL : IsFld D L) (h : D.Good z) : sgn D L z z = 1 := by
  have : D.c • z ∉ z.prime L := not_inert hL.reached.le_K (.inr h)
  simp [sgn, ind, this, Place.mem_prime_self]

variable (L W) in
structure Lists (w : ι → Place p) : Prop where
  distinct : Distinct L w
  mem : ∀ i, w i ∈ W
  surj : ∀ y ∈ W, ∃ i, y ∈ (w i).prime L

variable (C) in
def small : Ideal C.O where
  carrier := {x | ¬ x ∣ C.ζ - 1}
  zero_mem' a := ζ_ne C (zero_dvd_iff.1 a)
  add_mem' {x y} hx hy a := (ValuationRing.dvd_total x y).elim (fun d => hx ((dvd_add dvd_rfl d).trans a)) fun d => hy ((dvd_add d dvd_rfl).trans a)
  smul_mem' _ _ hx a := hx ((dvd_mul_left _ _).trans a)

theorem mk_eq {a b : C.O} : Ideal.Quotient.mk (small C) a = Ideal.Quotient.mk _ b ↔ ¬ a - b ∣ C.ζ - 1 := Ideal.Quotient.eq

variable (C) in
def cy (b : Bool) : C.UnitValuedFunctions := cond b C.cyc 1

variable (C L e) in
def Sharp (w : ι → Place p) (F : (Finset ι → C.O) → C.O) (χ : C.UnitValuedFunctions) : Prop :=
  F (C.A L (χ * cy C true) w e) - F (C.A L (χ * cy C false) w e) ∣ C.ζ - 1

variable (C L W) in
structure IsRegularAnticyclotomicTwistThrough (χ : C.UnitValuedFunctions) : Prop where
  fld : IsFld D L
  twist : C.IsTwist L χ
  anti : C.Anti L χ
  reg : C.Reg L χ
  through : ∀ y ∈ W, C.Through L χ y

theorem isFin_cyclotomic (hL : IsFld D L) (b) : C.IsFin L (cy C b) := by cases b; exacts [isFin_one hL.reached.le_K, (cyc_spec hL).2.1]
theorem IsRegularAnticyclotomicTwistThrough.reg_mul_cyclotomic (s : IsRegularAnticyclotomicTwistThrough C L W χ) (b) : C.Reg L (χ * cy C b) := by cases b; exacts [by simpa [cy] using s.reg, (reg_cyc s.fld s.reg).1]
theorem IsRegularAnticyclotomicTwistThrough.through_mul_cyclotomic (s : IsRegularAnticyclotomicTwistThrough C L W χ) (b) (h : y ∈ W) : C.Through L (χ * cy C b) y := by
  cases b; exacts [by simpa [cy] using s.through y h, through_cyc s.fld (s.through y h)]
theorem IsRegularAnticyclotomicTwistThrough.one (s : IsRegularAnticyclotomicTwistThrough C L W χ) (w : ι → Place p) (e b) : C.A L (χ * cy C b) w e ∅ = 1 := (s.reg_mul_cyclotomic b).A_empty w e

theorem IsRegularAnticyclotomicTwistThrough.of_dominates {ψ} (s : IsRegularAnticyclotomicTwistThrough C L' Z χ) (d : C.Dominates L W ψ χ) (le : L' ≤ L) (sub : W ⊆ Z) (t : C.IsTwist L ψ) (a : C.Anti L ψ) :
    IsRegularAnticyclotomicTwistThrough C L' W ψ :=
  ⟨s.fld, t.mono le, fun g hg => a g (le hg), (d.simple (w := Empty.elim) le s.reg nofun).1,
    fun y hy => (d.simple (w := fun _ : Unit => y) le s.reg fun _ => ⟨hy, s.through y (sub hy)⟩).2.1 ()⟩

theorem dom_Φ {T : ι → MvPowerSeries σ ℤ} (hT : ∀ i, (T i).constantCoeff = 0) {a b : Bool → Finset ι → C.O}
    (ha : ∀ x, a x ∅ = 1) (hb : ∀ x, b x ∅ = 1) (d : Dom (fun x : Bool × _ => a x.1 x.2) fun x => b x.1 x.2) (m q) :
    Φ T m q (a true) - Φ T m q (a false) ∣ Φ T m q (b true) - Φ T m q (b false) := by
  obtain ⟨P, hP⟩ := exists_poly hT m q
  simpa only [map_sub, MvPolynomial.aeval_rename, Function.comp_def, hP _ _ (ha _), hP _ _ (hb _)] using d (P.rename (true, ·) - P.rename (false, ·))

theorem climb {η : σ' → C.UnitValuedFunctions} (s : IsRegularAnticyclotomicTwistThrough C L W χ) (s₀ : IsRegularAnticyclotomicTwistThrough C L W χ₀) (hL' : IsFld D L') (G : IsGaloisExt L.toSubgroup L') (du : C.Dual L L' η)
    (un : ∀ y, Inert D L y → y.Unram L L') (hW : IsCStablePrimeSet D L W) (hI : ∀ y ∈ W, y.I ≤ L') (r : L = D.K → L' = D.Kω → C.Reg L (χ₀ * C.om))
    (o : Over L L' w w' π) (hw : ∀ i, w i ∈ W) (e) : ∃ ψ, IsRegularAnticyclotomicTwistThrough C L W ψ ∧ IsRegularAnticyclotomicTwistThrough C L' W ψ ∧ (∀ b, C.IsArtinFormalismSituation L L' η (ψ * cy C b) w w' π) ∧
      Dom (fun x : Bool × _ => C.A L (ψ * cy C x.1) w e x.2) fun x => C.A L (χ * cy C x.1) w e x.2 := by
  obtain ⟨n, u, c, hu, eW⟩ := hW.exists_lines fun y hy => ⟨(s.through y hy).line, (s.through y hy).unram⟩
  have s' : ∀ b, IsRegularAnticyclotomicTwistThrough C L W (cond b χ χ₀) := Bool.forall_bool.2 ⟨s₀, s⟩
  obtain ⟨ψ, t, -, d, a, -, mv, -⟩ := exists_dominates s.fld hu
    (fun b => ⟨(s' b).twist, (s' b).reg.nondeg, fun i => (s' b).through _ (eW ▸ mem_primesOf (Place.mem_prime_self _ _))⟩)
    (cSet_ram s.fld hL' G).finite (fun y hy => ⟨fun i => hy (un y i), fun i a => hy (inf_le_left.trans (hI y (eW ▸ mem_primesOf a)))⟩) bdd_empty
  rw [eW] at d
  have S := s.of_dominates (d true) le_rfl le_rfl t (a fun b => (s' b).anti)
  have m : C.MovesOn L L' ψ := fun y _ => or_iff_not_imp_left.2 (mv y)
  have S' : IsRegularAnticyclotomicTwistThrough C L' W ψ := ⟨hL', t.mono du.le, fun g hg => S.anti g (du.le hg),
    du.reg t.isChar m S.reg fun a b => (d false).reg L le_rfl _ (a ▸ isFin_omega) (r a b),
    fun y hy => through_up S.reg du.le (y.mem_prime_self _) (S.through y hy) (hI y hy)⟩
  refine ⟨ψ, S, S', fun b => ⟨du, o, t.isChar.mul ?_, fun y hy => (m y hy).imp_right (S.reg.isChar'.moves_iff le_rfl (isFin_cyclotomic s.fld b)).2,
    S'.reg_mul_cyclotomic b, fun a => S'.through_mul_cyclotomic b (cSet_prime hW (o.mem a) (hw _))⟩,
    (d true).dom (Bool × Finset ι) (fun _ => L) (cy C ·.1) (fun _ => e) (w '' ·.2) fun x =>
      ⟨le_rfl, isFin_cyclotomic s.fld _, s.reg_mul_cyclotomic _, Set.toFinite _, Set.forall_mem_image.2 fun i _ => ⟨hw i, s.through_mul_cyclotomic _ (hw i)⟩⟩⟩
  cases b; exacts [isChar_one s.fld.reached.le_K, (cyc_spec s.fld).1.isChar]

theorem psi_comp_eq_of_split {η : σ' → C.UnitValuedFunctions} (H : C.IsArtinFormalismSituation L L' η χ w w' π) (G : IsGaloisExt L.toSubgroup L') (t : ∀ i, C.Through L χ (w i))
    {T : ι → MvPowerSeries σ ℤ} (hT : ∀ i, (T i).constantCoeff = 0) (sp : ∀ i, T i ≠ 0 → (w i).Split L L') {u : ι → ℤ}
    (hu : ∀ i, u i ≠ 0 → deg L L' (w i) = L'.toSubgroup.relIndex L) {q} (sq : (w (π q)).Split L L') (uq : u (π q) = 0) (m) :
    Ψ (T ∘ π) m q (u ∘ π) (C.A L' χ w' e) = Ψ T m (π q) u (C.A L χ w e) := by
  have dn : C.down L L' χ w (cast C.O T) = cast C.O T := funext fun i => by
    by_cases h : T i = 0
    · simp [down, cast, h]
    · simp [down, t, deg_eq_one.2 (sp i h)]
  rw [Ψ, ← Fintype.sum_fiberwise π]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u i = 0
  · rw [Finset.sum_eq_zero fun a _ => by simp [a.2, h]]; simp [h]
  have := H.above.card_fibre G i
  rw [hu i h, mul_eq_right₀ (show L'.toSubgroup.relIndex L ≠ 0 from Subgroup.FiniteIndex.index_ne_zero), Nat.card_eq_one_iff_unique] at this
  obtain ⟨_, a, rfl⟩ := this
  have := H.hub MvPowerSeries.C e (cast C.O T) (isUnit_ev (T := T ∘ π) (fun _ => hT _) (H.reg.A_empty w' e)) (a := q) (z := a)
    (fun e => h (e ▸ uq)) sq (hu _ h) (t _)
  rw [dn] at this
  rw [Fintype.sum_subsingleton _ ⟨a, rfl⟩]
  exact congrArg (fun f : MvPowerSeries σ C.O => (u (π a) : C.O) * MvPowerSeries.coeff m f) this

theorem unfold [DecidablePred fun i => w i ∈ W] (s : IsRegularAnticyclotomicTwistThrough C L (W ∪ Z) χ) (s' : IsRegularAnticyclotomicTwistThrough C L' (W ∪ Z) χ) (G : IsGaloisExt L.toSubgroup L') (hW : IsCStablePrimeSet D L W) (hZ : IsCStablePrimeSet D L Z)
    (dj : Disjoint W Z) (gd : ∀ z ∈ Z, D.Good z) (dw : Distinct L' w) (mem : ∀ i, w i ∈ W ∪ Z) (all : ∀ z ∈ Z, ∃ i, z ∈ (w i).prime L')
    {u : Place p → ℤ} (hu : Slopes D L True Z u) {T : ι → MvPowerSeries σ ℤ} (hT : ∀ i, (T i).constantCoeff = 0)
    (T0 : ∀ i, w i ∉ W → T i = 0) (q : {i // w i ∈ W}) {m} (h : Sharp C L' e w (Ψ T m q (u ∘ w)) χ) :
    ∃ ψ, IsRegularAnticyclotomicTwistThrough C L W ψ ∧ IsRegularAnticyclotomicTwistThrough C L' W ψ ∧ Sharp C L' e (w ∘ Subtype.val) (Φ (T ∘ Subtype.val) m q) ψ := by
  obtain ⟨ψ, t, U, a, -⟩ := exists_unfolds True s.fld hW hZ dj (fun z hz => not_inert s.fld.reached.le_K (.inr (gd z hz))) s.twist s.reg
    s.through (fun _ => s.anti) bdd_empty
  have S' := s'.of_dominates U.dominates G.le Set.subset_union_left t (a trivial)
  refine ⟨ψ, s.of_dominates U.dominates le_rfl Set.subset_union_left t (a trivial), S', by_contra fun n => mk_eq.1 ?_ h⟩
  refine Ψ_congr hT C.red C.red_surjective (fun x => (C.isUnit_iff x).2) _ (hu.zero _ (Set.disjoint_left.1 dj q.2))
    (fun b => C.A L' (χ * cy C b) w e) (s'.one w e) fun x hx => mk_eq.2 fun d => n (dvd_trans ?_ d)
  simp only [← Φ_part (f := (Subtype.val : {i // w i ∈ W} → ι)) Subtype.val_injective fun i hi => T0 i fun a => hi ⟨⟨i, a⟩, rfl⟩]
  refine dom_Φ (fun _ => hT _) (a := fun b => C.A L' (ψ * cy C b) (w ∘ Subtype.val) e)
    (b := fun b => part Subtype.val (slope (C.A L' (χ * cy C b) w e) fun i => x * u (w i))) (S'.one _ e) (fun b => slope_empty (hx b)) ?_ m q
  simp only [A_comp]
  exact U.dom (fun y => x * u y) ⟨fun y h => by simp [hu.zero y h], fun g hg y => by rw [hu.smul g hg], fun _ y => by simp [hu.conj trivial]⟩
    L' G s'.fld ι w (Bool × Finset {i // w i ∈ W}) (cy C ·.1) (fun _ => e) (·.2.image Subtype.val)
    (fun x => ⟨G.le, isFin_cyclotomic s'.fld _, s'.reg_mul_cyclotomic _, fun z hz => ⟨(s'.through z (.inr hz)).unram, fun g a b => by
      simpa [(s'.through z (.inr hz)).unr g a b] using (s'.through_mul_cyclotomic x.1 (.inr hz)).unr g a b⟩, dw, mem,
      fun i => s'.through_mul_cyclotomic _ (mem i), fun z hz _ => all z hz⟩) all (fun _ => Finset.forall_mem_image.2 fun i _ => i.2) fun _ => hx _

variable {T : Place p → MvPowerSeries (Place p) ℤ} {S : Finset (Place p)}

variable (D L W T S) in
structure Adm : Prop extends Slopes D D.K True W T where
  cSet : IsCStablePrimeSet D D.K W
  line : ∀ y ∈ W, Line D y ∧ y.I ≤ L
  const : ∀ y, (T y).constantCoeff = 0
  split : ∀ y, T y ≠ 0 → y.Split D.K L
  closure : ∀ y, T y ∈ Subring.closure (MvPowerSeries.X '' W)
  val : ∀ z ∈ S, z ∈ W ∧ T z = .X z

theorem slopes_prime {B : Type} [CommRing B] {t : Place p → B} (h : Slopes D L True W t) (a : y ∈ z.prime L) : t y = t z :=
  let ⟨g, hg, e⟩ := a; e ▸ h.smul g hg z

theorem adm_zero (hL : IsLayer D L) (f : Z.Finite) (h : ∀ z ∈ Z, Line D z ∧ z.I ≤ L) : Adm D L (hull D D.K Z) 0 ∅ :=
  ⟨by constructor <;> simp, cSet_hull isFld_K₂ f, line_hull hL h, by simp, by simp, fun _ => zero_mem _, by simp⟩

variable (C e v L) in
def Claim : Prop := ∀ W T S, Adm D L W T S → v ∈ W → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (w : ι → Place p) (q χ : _),
  Lists L W w ∧ v ∈ (w q).prime L ∧ IsRegularAnticyclotomicTwistThrough C L W χ ∧ Sharp C L e w (Φ (T ∘ w) (∑ z ∈ S, .single z 1) q) χ

theorem Claim.next (h : Claim C L v e) (hL : IsLayer D L) (A : Adm D L W T S) (hv : v ∈ W) (l : Line D z) (gz : D.Good z)
    (sz : z.Split D.K L) (hz : z ∉ W) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (w : ι → Place p) (q χ : _),
      Lists L (W ∪ hull D D.K {z}) w ∧ v ∈ (w q).prime L ∧ IsRegularAnticyclotomicTwistThrough C L (W ∪ hull D D.K {z}) χ ∧ ∀ ψ, IsRegularAnticyclotomicTwistThrough C L (W ∪ hull D D.K {z}) ψ →
      (Dom (fun x : Bool × _ => C.A L (ψ * cy C x.1) w e x.2) fun x => C.A L (χ * cy C x.1) w e x.2) →
      Sharp C L e w (Ψ (T ∘ w) (∑ z ∈ S, .single z 1) q (sgn D D.K z ∘ w)) ψ := by
  classical
  have U := slopes_sgn (isFld_K₂ (D := D)) z
  have u0 : ∀ y ∈ W, sgn D D.K z y = 0 := fun y hy => U.zero y (Set.disjoint_left.1 (disjoint_hull isFld_K₂ A.cSet hz) hy)
  have zS : z ∉ S := fun a => hz (A.val z a).1
  obtain ⟨ι, _, _, w, q, χ, hw, hq, s, d⟩ := h (W ∪ hull D D.K {z}) (fun y => T y + .X z * (sgn D D.K z y : MvPowerSeries (Place p) ℤ)) (insert z S)
    { zero := fun y h => by simp [A.zero y (h ∘ .inl), U.zero y (h ∘ .inr)]
      smul := fun g hg y => by rw [A.smul g hg, U.smul g hg]
      conj := fun _ y => by rw [A.conj trivial, U.conj trivial, Int.cast_neg]; ring
      cSet := cSet_union A.cSet (cSet_hull isFld_K₂ (Set.toFinite _))
      line := fun y h => h.elim (A.line y) (line_hull hL (line_single l sz) y)
      const := by simp [A.const]
      split := fun y h => (em _).elim (split_hull hL sz) fun n => A.split y (by simpa [U.zero y n] using h)
      closure := fun y => add_mem (Subring.closure_mono (Set.image_mono Set.subset_union_left) (A.closure y))
        (mul_mem (Subring.subset_closure ⟨z, .inr (mem_hull rfl), rfl⟩) (intCast_mem _ _))
      val := (Finset.forall_mem_insert _ _ _).2 ⟨⟨.inr (mem_hull rfl), by simp [A.zero z hz, sgn_self isFld_K₂ gz]⟩,
        fun y hy => ⟨.inl (A.val y hy).1, by simp [(A.val y hy).2, u0 y (A.val y hy).1]⟩⟩ } (.inl hv)
  refine ⟨ι, ‹Fintype ι›, ‹DecidableEq ι›, w, q, χ, hw, hq, s, fun ψ s' dom => ?_⟩
  have E (b) := Φ_add (T := T ∘ w) (m := ∑ z ∈ S, .single z 1) (u := sgn D D.K z ∘ w) (q := q) (fun _ => A.const _) (z := z)
    (fun i => Subring.closure_mono (Set.image_mono (Set.subset_compl_singleton_iff.2 hz)) (A.closure _))
    (by simp [Finsupp.single_apply, zS]) (u0 _ (cSet_prime A.cSet (mem_prime_of_le hL.isFld.reached.le_K (mem_prime_symm hq)) hv)) (s'.one w e b)
  rw [Sharp, ← E, ← E]
  rw [Finset.sum_insert zS] at d
  exact (dom_Φ (by simp [A.const]) (a := fun b => C.A L (ψ * cy C b) w e) (b := fun b => C.A L (χ * cy C b) w e) (s'.one w e) (s.one w e) dom _ q).trans d

theorem st_of_nice (n : C.Nice D.K χ w) : IsRegularAnticyclotomicTwistThrough C D.K (primesOf D.K (Set.range w)) χ :=
  ⟨isFld_K₂, n.twist, n.anti, n.reg, by rintro y ⟨_, ⟨i, rfl⟩, a⟩; exact through_prime n.reg a (n.through i)⟩

theorem claim_K (hi : Inert D D.K v) : Claim C D.K v e := by
  classical
  intro W T S A hv
  obtain ⟨n, w, c, hw, rfl⟩ := A.cSet.exists_lines A.line
  have l : Lists D.K (primesOf D.K (Set.range w)) w :=
    ⟨hw.distinct, fun i => mem_primesOf (Place.mem_prime_self _ _), by rintro y ⟨_, ⟨i, rfl⟩, a⟩; exact ⟨i, a⟩⟩
  obtain ⟨q, hq⟩ := l.surj v hv
  obtain ⟨χ, a, N, hA, sp⟩ := C.base_cyc hw e
  choose f hf using fun z : S => l.surj z (A.val z z.2).1
  have val : ∀ z, T (w (f z)) = .X z.1 := fun z => (slopes_prime A.toSlopes (hf z)).symm.trans (A.val z z.2).2
  have anti : ∀ i, T (w (c i)) = -T (w i) := fun i => (slopes_prime A.toSlopes (hw.conj i)).symm.trans (A.conj trivial _)
  refine ⟨_, inferInstance, inferInstance, w, q, χ, l, hq, st_of_nice N, ?_⟩
  simp only [Sharp, cy, cond, mul_one]
  refine CyclotomicDerivative.base (T := T ∘ w) (fun _ => A.const _) (hw.invol isFld_K₂) ((hw.inert_iff q).1 (inert_prime isFld_K₂ (mem_prime_symm hq) hi)) (Finset.univ.image f)
    (Finset.forall_mem_image.2 fun z _ h => ?_) anti ?_ C.red (Base.two_ne C) (fun x => (C.isUnit_iff x).2) (by simp [red_ζ])
    (N.reg.A_empty w e) ((st_of_nice N).one w e true) hA sp
  · obtain ⟨y, -, e⟩ := Finset.mem_image.1 h
    have := congrArg (MvPowerSeries.coeff (.single z.1 1)) (anti (f z))
    rw [← e, val, val, map_neg, MvPowerSeries.coeff_index_single_self_X, MvPowerSeries.coeff_X] at this
    split at this <;> omega
  · rw [Finset.prod_image (g := f) fun x _ y _ e => Subtype.ext (MvPowerSeries.X_inj.1 ((val x).symm.trans (e ▸ val y))), ← S.sum_coe_sort]
    simp only [Function.comp, val, MvPowerSeries.X, MvPowerSeries.prod_monomial]; simp

theorem Claim.step (h : Claim C L v e) (hL : IsLayer D L) (hL' : IsLayer D L') (st : Step D L L') (sv : v.Split D.K L') : Claim C L' v e := by
  classical
  intro W T S A hv
  have le : L' ≤ L := st.galois.le
  have lK := st.lower.reached.le_K
  have spl {y : Place p} (s : y.Split D.K L') : y.Split L L' := fun g hg => s ⟨hg.1, lK hg.2⟩
  obtain ⟨z, lz, Iz, gz, nz, sz, dz⟩ : ∃ z, Line D z ∧ z.I ≤ L' ∧ D.Good z ∧ New W z ∧ z.Split D.K L ∧ deg L L' z = L'.toSubgroup.relIndex L :=
    let ⟨z, a, b⟩ := exists_new_split_hubs hL hL' st A.cSet.finite Unit
    ⟨z (.inl ()), (a _ st.upper le_rfl).line _, (a _ st.upper le_rfl).unram _, b _⟩
  have hz : z ∉ W := fun a => nz z a rfl
  have cZ := cSet_hull (isFld_K₂ (D := D)) (Set.finite_singleton z)
  have cU := cSet_union A.cSet cZ
  have dj := disjoint_hull isFld_K₂ A.cSet hz
  have U := slopes_sgn (isFld_K₂ (D := D)) z
  have ln : ∀ y ∈ W ∪ hull D D.K {z}, Line D y ∧ y.I ≤ L' := fun y h => h.elim (A.line y) (line_hull hL' (by rintro _ rfl; exact ⟨lz, Iz⟩) y)
  obtain ⟨ι, _, _, w, q, χ, hw, hq, s, d⟩ := h.next (T := T) (S := S) hL
    { A with line := fun y hy => ⟨(A.line y hy).1, (A.line y hy).2.trans le⟩, split := fun y hy => le_trans (A.split y hy) le } hv lz gz sz hz
  obtain ⟨χ₀, s₀, r₀⟩ : ∃ χ₀, IsRegularAnticyclotomicTwistThrough C L (W ∪ hull D D.K {z}) χ₀ ∧ (L = D.K → C.Reg L (χ₀ * C.om)) := by
    obtain rfl | n := eq_or_ne L D.K
    · obtain ⟨n, u, c, hu, e⟩ := cU.exists_lines fun y hy => ⟨(ln y hy).1, (ln y hy).2.trans le⟩
      obtain ⟨χ₀, N, r⟩ := C.base_reg hu
      exact ⟨χ₀, e ▸ st_of_nice N, fun _ => r⟩
    · exact ⟨χ, s, n.elim⟩
  obtain ⟨η, -, -, -, du⟩ := st.exists_char C
  obtain ⟨n, w', π, o⟩ := exists_over hw.distinct le
  obtain ⟨ψ, t, t', H, dom⟩ := climb s s₀ st.upper st.galois du st.unram (cSet_mono cU lK) (fun y hy => (ln y hy).2) (fun a _ => r₀ a) o hw.mem e
  obtain ⟨a, ha⟩ := o.surj q v hq
  obtain rfl : π a = q := hw.distinct _ _ (mem_prime_trans (mem_prime_symm hq) (mem_prime_trans (mem_prime_of_le le ha) (o.mem a)))
  have all : ∀ y ∈ W ∪ hull D D.K {z}, ∃ a, y ∈ (w' a).prime L' := fun y hy => let ⟨i, h⟩ := hw.surj y hy; o.surj i y h
  have cW := cSet_mono A.cSet (le.trans lK)
  have E (b) := psi_comp_eq_of_split (e := e) (H b) st.galois (fun i => t.through_mul_cyclotomic b (hw.mem i)) (T := T ∘ w) (fun _ => A.const _) (fun i h => spl (A.split _ h))
    (u := sgn D D.K z ∘ w) (fun i h => (deg_hull hL hL' _ (by_contra fun n => h (U.zero _ n))).trans dz)
    (split_prime st.galois (mem_prime_symm hq) (spl sv)) (U.zero _ (Set.disjoint_left.1 dj (cSet_prime A.cSet (mem_prime_of_le lK (mem_prime_symm hq)) hv)))
  rw [← show T ∘ w' = (T ∘ w) ∘ π from funext fun a => slopes_prime A.toSlopes (mem_prime_of_le lK (o.mem a)),
    ← show sgn D D.K z ∘ w' = (sgn D D.K z ∘ w) ∘ π from funext fun a => slopes_prime U (mem_prime_of_le lK (o.mem a))] at E
  obtain ⟨φ, f, -, sh⟩ := unfold (e := e) t' t' (gal_self L') cW (cSet_mono cZ (le.trans lK)) dj (good_hull isFld_K₂ gz) o.upper
    (fun a => cSet_prime cU (mem_prime_of_le lK (o.mem a)) (hw.mem _)) (fun y hy => all y (.inr hy)) (u := sgn D D.K z)
    ⟨U.zero, fun g hg => U.smul g (lK (le hg)), U.conj⟩ (T := T ∘ w') (fun _ => A.const _) (fun _ => A.zero _)
    ⟨a, cSet_prime cW (mem_prime_symm ha) hv⟩ (m := ∑ z ∈ S, .single z 1) (by rw [Sharp, E, E]; exact d ψ t dom)
  exact ⟨_, _, _, w' ∘ Subtype.val, _, φ, ⟨fun i j h => Subtype.ext (o.upper _ _ h), Subtype.prop,
    fun y hy => let ⟨b, h⟩ := all y (.inl hy); ⟨⟨b, cSet_prime cW (mem_prime_symm h) hy⟩, h⟩⟩, by exact ha, f, sh⟩

theorem claim (C : Ctx D) (e) (hL : IsLayer D L) (hi : Inert D L v) (sv : v.Split D.K L) : Claim C L v e :=
  IsLayer.induction (P := fun L => Claim C L v e) (.inl rfl) hL hL.isFld.reached.le_K (claim_K (mem_prime_of_le hL.isFld.reached.le_K hi))
    fun _ _ a b le _ st h => h.step a b st (le_trans sv le)

theorem exists_steep (C : Ctx D) (hL : IsLayer D L) {c} (hw : Lines D L w c) {i} (hi : c i = i) (sp : (w i).Split D.K L) (e) :
    ∃ χ, C.Passes L χ w ∧ C.Anti L χ ∧ C.coef L (χ * C.cyc) e {w i} ∣ C.ζ - 1 := by
  replace hi := (hw.inert_iff i).2 hi
  obtain ⟨κ, _, _, u, q, χ, -, hq, s, d⟩ := claim C e hL hi sp _ _ _
    (adm_zero hL (Set.finite_range w) (Set.forall_mem_range.2 fun i => ⟨hw.line i, hw.unram i⟩)) (mem_hull ⟨i, rfl⟩)
  have t (i) := s.through _ (mem_hull ⟨i, rfl⟩)
  have : ∀ χ, C.coef L χ e {w i} = C.coef L χ e {u q} := fun χ => by
    simpa only [A_single] using congrFun₂ (A_congr_prime (C := C) (χ := χ) fun _ : Unit => hq) e {()}
  rw [Sharp, Pi.zero_comp, Finset.sum_empty, Φ_zero (s.one ..), Φ_zero (s.one ..)] at d
  exact ⟨χ, ⟨s.twist, s.reg, t⟩, s.anti, by simpa [cy, A_single, ← this, coef_inert s.fld s.twist s.reg s.anti (t i) hi] using d⟩

theorem bracket_comm {B : Type} [CommRing B] (a : Finset ι → B) (i j) : br a i j = br a j i := by rw [br, br, Finset.pair_comm, mul_comm]

theorem bracket_congr_of_mem_prime (χ : C.UnitValuedFunctions) (e) (w' : ι' → Place p) (a b) {i j} (h : w' a ∈ (w i).prime L) (h' : w' b ∈ (w j).prime L) :
    br (C.A L χ w' e) a b = br (C.A L χ w e) i j := by
  have := congrArg (fun A => br (A e) true false) (A_congr_prime (C := C) (L := L) (χ := χ) (w := (cond · (w i) (w j)))
    (w₁ := (cond · (w' a) (w' b))) (Bool.forall_bool.2 ⟨h', h⟩))
  simpa only [br, Ctx.A, Finset.coe_pair, Finset.coe_singleton, Set.image_pair, Set.image_singleton, cond] using this

theorem tilt_eq {q i j} (hq : v ∈ (w q).prime L) (hi : z ∈ (w i).prime L) (hj : D.c • z ∈ (w j).prime L) (χ : C.UnitValuedFunctions) :
    C.tilt L χ e v z = br (C.A L χ w e) i q - br (C.A L χ w e) j q := by
  rw [tilt, bracket_congr_of_mem_prime χ e ![v, z, D.c • z] 0 1 hq hi, bracket_congr_of_mem_prime χ e ![v, z, D.c • z] 0 2 hq hj, bracket_comm _ i, bracket_comm _ j]

theorem sees_layer (C : Ctx D) (hL : IsLayer D L) (l : Line D v) (hi : Inert D L v) (sv : v.Split D.K L) (lz : Line D z) (gz : D.Good z)
    (sz : z.Split D.K L) : C.Sees L (z.prime D.K) v := fun e => by
  have lK := hL.isFld.reached.le_K
  have A := adm_zero hL (Set.toFinite _) (line_single l sv)
  obtain ⟨κ, _, _, w, q, χ, hw, hq, s, d⟩ := (claim C e hL hi sv).next hL A (mem_hull rfl) lz gz sz (notMem_hull isFld_K₂ (mem_prime_of_le lK hi) gz)
  specialize d χ s fun _ => dvd_rfl
  have cs (i) := (cSet_union A.cSet (cSet_hull isFld_K₂ (Set.finite_singleton z))).cStable _ (hw.mem i)
  choose c hc using fun i => hw.surj _ (cs i)
  have inv := Lines.invol ⟨fun i => (s.through _ (hw.mem i)).line, fun i => (s.through _ (hw.mem i)).unram, hw.distinct, hc⟩ s.fld
  have E : ∀ χ : C.UnitValuedFunctions, ∑ i, (sgn D D.K z ∘ w) i * br (C.A L χ w e) i q = ∑ i, ind D.K z (w i) * C.tilt L χ e v (w i) := fun χ => by
    simp only [fun i => tilt_eq (C := C) (e := e) hq (Place.mem_prime_self _ _) (hc i), Function.comp, sgn, Int.cast_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    exact congrArg _ (Fintype.sum_bijective c inv.bijective _ _ fun i => by rw [inv i, ind_prime (mem_prime_of_le lK (hc i))])
  rw [Sharp, Pi.zero_comp, Finset.sum_empty, Ψ_zero (s.one ..), Ψ_zero (s.one ..), E, E] at d
  refine by_contra fun n => mk_eq.1 ?_ d
  simp only [map_sum, map_mul, cy, cond, mul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i ∈ z.prime D.K
  · refine congrArg _ (mk_eq.2 fun d => n ⟨_, h, χ, good_hull isFld_K₂ gz _ ⟨z, rfl, .inl h⟩, ⟨s.twist, s.reg, fun j => s.through _ ?_⟩, s.anti, d⟩)
    fin_cases j; exacts [.inl (mem_hull rfl), hw.mem i, cs i]
  · simp [ind, h]

theorem exists_seesAll (C : Ctx D) (hL : IsLayer D L) {c} (hw : Lines D L w c) (sp : ∀ i, c i = i → (w i).Split D.K L) {F} (hF : Bdd F) :
    ∃ Z, C.SeesAll L Z w ∧ ∀ z ∈ Z, New F z ∧ z.Split D.K L := by
  obtain ⟨z, a, b⟩ := exists_free hL hF Unit
  obtain ⟨gz, nz, sz, -⟩ := b (.inl ())
  have lz := (a L hL.isFld le_rfl).line (.inl ())
  have ln := line_hull hL (line_single lz sz)
  exact ⟨hull D D.K {z (.inl ())}, ⟨cSet_mono (cSet_hull isFld_K₂ (Set.toFinite _)) hL.isFld.reached.le_K, ⟨_, mem_hull rfl⟩,
    fun y hy => ⟨(ln y hy).1, good_hull isFld_K₂ gz y hy, (ln y hy).2⟩,
    fun i hi e => (sees_layer C hL (hw.line i) hi (sp i ((hw.inert_iff i).1 hi)) lz gz sz e).imp fun y h => ⟨⟨_, rfl, .inl h.1⟩, h.2⟩⟩,
    fun y hy => ⟨hull_ind (P := New F) (by simpa) (by simp [New]) y hy, split_hull hL sz hy⟩⟩

theorem up {η : σ' → C.UnitValuedFunctions} (hL : IsFld D L) (hi : Inert D L v) (r : RealExt D L L') (du : C.Dual L L' η)
    (un : ∀ x, Inert D L x → x.Unram L L') (uz : z.Unram L L') {q} (hq : q ∈ v.prime L) (gz : D.Good z) (P : C.Passes L χ ![v, z, D.c • z])
    (an : C.Anti L χ) (d : C.tilt L (χ * C.cyc) e v z - C.tilt L χ e v z ∣ C.ζ - 1) :
    (v.Split L L' ∧ deg L L' z = L'.toSubgroup.relIndex L ∨ deg L L' v = L'.toSubgroup.relIndex L ∧ z.Split L L' →
      ∃ χ, D.Good z ∧ C.Passes L' χ ![q, z, D.c • z] ∧ C.Anti L' χ ∧ C.tilt L' (χ * C.cyc) e q z - C.tilt L' χ e q z ∣ C.ζ - 1) ∧
    (v.Split L L' → deg L L' z = L'.toSubgroup.relIndex L →
      ∃ χ, C.IsTwist L χ ∧ C.Anti L χ ∧ C.Reg L χ ∧ C.Reg L' χ ∧ C.coef L' (χ * C.cyc) e {q} ∣ C.ζ - 1) := by
  classical
  have hL' := r.isFld hL
  have G := gal_real r
  have cW := cSet_hull hL (Set.finite_singleton v)
  have cZ := cSet_hull hL (Set.finite_singleton z)
  have dj := disjoint_hull hL cW (notMem_hull hL hi gz)
  have vW : v ∈ hull D L {v} := mem_hull rfl
  have zZ : z ∈ hull D L {z} := mem_hull rfl
  have qW := cSet_prime cW hq vW
  have l : Lists L (hull D L {v} ∪ hull D L {z}) ![v, z, D.c • z] := by
    refine ⟨fun i j h => ?_, fun i => by fin_cases i; exacts [.inl vW, .inr zZ, .inr (cZ.cStable _ zZ)], ?_⟩
    · have n1 : z ∉ v.prime L := fun a => Set.disjoint_left.1 dj (cSet_prime cW a vW) zZ
      have n2 : D.c • z ∉ v.prime L := fun a => Set.disjoint_left.1 dj (cSet_prime cW a vW) (cZ.cStable _ zZ)
      have n3 : D.c • z ∉ z.prime L := not_inert hL.reached.le_K (.inr gz)
      have := And.intro h (mem_prime_symm h)
      fin_cases i <;> fin_cases j <;> first | rfl | simp [n1, n2, n3] at this
    · rintro y (⟨_, rfl, a⟩ | ⟨_, rfl, a | a⟩)
      exacts [⟨0, a.elim id (mem_prime_trans · hi)⟩, ⟨1, a⟩, ⟨2, a⟩]
  have s : IsRegularAnticyclotomicTwistThrough C L (hull D L {v} ∪ hull D L {z}) χ :=
    ⟨hL, P.twist, an, P.reg, fun y hy => let ⟨i, a⟩ := l.surj y hy; through_prime P.reg a (P.through i)⟩
  have hI {x : Place p} (a : x.I ≤ L) (b : x.Unram L L') : ∀ y ∈ hull D L {x}, y.I ≤ L' :=
    hull_ind (by rintro _ rfl g hg; exact b ⟨hg, a hg⟩) fun g hg _ => I_le_smul (hg.elim (G.conj_mem g) (· ▸ hL'.conj_mem))
  obtain ⟨n, w', π, o⟩ := exists_over l.distinct r.le
  obtain ⟨ψ, t, t', H, dom⟩ := climb s s hL' G du un (cSet_union cW cZ)
    (fun y hy => hy.elim (hI (P.through 0).unram (un v hi) y) (hI (P.through 1).unram uz y)) (fun a b => (not_Kω r.pPow a b).elim) o l.mem e
  replace d : C.tilt L (ψ * cy C true) e v z - C.tilt L (ψ * cy C false) e v z ∣ C.ζ - 1 := dvd_trans (by
    let X (b : Bool) (J : Finset (Fin 3)) : MvPolynomial (Bool × Finset (Fin 3)) ℤ := .X (b, J)
    simpa only [tilt, br, X, map_sub, _root_.map_mul, MvPolynomial.aeval_X, cy, cond, mul_one] using
      dom (br (X true) 0 1 - br (X true) 0 2 - (br (X false) 0 1 - br (X false) 0 2))) d
  have above (i y) (h : y ∈ (![v, z, D.c • z] i).prime L) : ∃ a, y ∈ (w' a).prime L' ∧ π a = i :=
    (o.surj i y h).imp fun a ha => ⟨ha, l.distinct _ _ (mem_prime_trans (mem_prime_symm h) (mem_prime_trans (mem_prime_of_le r.le ha) (o.mem a)))⟩
  obtain ⟨a, ha, pa⟩ := above 0 q hq
  have dg : ∀ i ≠ 0, deg L L' (![v, z, D.c • z] i) = deg L L' z := fun i h => by
    fin_cases i; exacts [(h rfl).elim, rfl, deg_smul hL.conj_mem hL'.conj_mem]
  constructor
  · intro cs
    obtain ⟨a1, h1, p1⟩ := above 1 z (z.mem_prime_self _)
    obtain ⟨a2, h2, p2⟩ := above 2 (D.c • z) (Place.mem_prime_self _ _)
    have E (b y) (hy : π y ≠ 0) : br (C.A L' (ψ * cy C b) w' e) y a = br (C.A L (ψ * cy C b) ![v, z, D.c • z] e) 0 (π y) := by
      have hub := fun a y => (H b).hub (a := a) (z := y) (.id C.O) e 0 (by simp [ev_at_zero, Ctx.P, t'.one])
      rw [show C.down L L' (ψ * cy C b) ![v, z, D.c • z] (0 : Fin 3 → C.O) = 0 by ext; simp [down], Pi.zero_comp,
        slope_zero (by exact t'.one ..), slope_zero (by exact t.one ..)] at hub
      have ne : a ≠ y := fun e => hy (e ▸ pa)
      rw [← pa]
      obtain ⟨x1, x2⟩ | ⟨x1, x2⟩ := cs
      · rw [bracket_comm _ (π a)]; exact hub a y ne (by rw [pa]; exact x1) ((dg _ hy).trans x2) (t.through_mul_cyclotomic b (l.mem _))
      · rw [bracket_comm]; exact hub y a ne.symm (deg_eq_one.1 ((dg _ hy).trans (deg_eq_one.2 x2))) (by rw [pa]; exact x1) (t.through_mul_cyclotomic b (l.mem _))
    have E' (b) : C.tilt L' (ψ * cy C b) e q z = C.tilt L (ψ * cy C b) e v z := by
      rw [tilt_eq ha h1 h2, E b a1 (by simp [p1]), E b a2 (by simp [p2]), p1, p2, tilt]
    rw [← E', ← E'] at d
    exact ⟨ψ, gz, ⟨t'.twist, t'.reg, fun i => t'.through _ (by fin_cases i; exacts [.inl qW, l.mem 1, l.mem 2])⟩, t'.anti, by simpa [cy] using d⟩
  intro sv dz
  have U := slopes_sgn hL z
  have u0 := U.zero v (Set.disjoint_left.1 dj vW)
  have E (b) : Ψ (σ := Unit) 0 0 a (sgn D L z ∘ w') (C.A L' (ψ * cy C b) w' e) = C.tilt L (ψ * cy C b) e v z := by
    rw [show sgn D L z ∘ w' = (sgn D L z ∘ ![v, z, D.c • z]) ∘ π from funext fun a => slopes_prime U (o.mem a), ← Pi.zero_comp π,
      psi_comp_eq_of_split (H b) G (fun i => t.through_mul_cyclotomic b (l.mem i)) (by simp) (by simp) (fun i h => (dg i (by rintro rfl; exact h u0)).trans dz)
        (by rw [pa]; exact sv) (by rw [pa]; exact u0), Ψ_zero (t.one ..), pa, tilt, bracket_comm _ 0 1, bracket_comm _ 0 2]
    simp [Fin.sum_univ_three, u0, U.conj trivial, sgn_self hL gz, sub_eq_add_neg]
  obtain ⟨φ, f, f', sh⟩ := unfold (e := e) t t' G cW cZ dj (good_hull hL gz) o.upper (fun a => cSet_prime (cSet_union cW cZ) (o.mem a) (l.mem _))
    (fun y hy => let ⟨i, h⟩ := l.surj y (.inr hy); o.surj i y h) U (σ := Unit) (T := 0) (by simp) (by simp)
    ⟨a, cSet_prime cW (mem_prime_of_le r.le (mem_prime_symm ha)) qW⟩ (m := 0) (by rwa [Sharp, E, E])
  have : ∀ χ, C.coef L' χ e {q} = C.coef L' χ e {w' a} := fun χ => by
    simpa only [A_single] using congrFun₂ (A_congr_prime (C := C) (χ := χ) fun _ : Unit => ha) e {()}
  rw [Sharp, Pi.zero_comp, Φ_zero (f'.one ..), Φ_zero (f'.one ..)] at sh
  exact ⟨φ, f.twist, f.anti, f.reg, f'.reg, by
    simpa [cy, A_single, ← this, coef_inert hL' f'.twist f'.reg f'.anti (f'.through q qW) (r.inert hL (inert_prime hL hq hi))] using sh⟩

end ArtinSoluble.G.CyclotomicDerivative
