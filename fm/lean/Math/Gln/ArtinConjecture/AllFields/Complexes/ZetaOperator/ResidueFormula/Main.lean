import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.LatticeCosets
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.Rigidity
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.KummerCharacter
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.LatticeCompositionStep
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.SlantProduct
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.Zeta.ResidueFormula
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Edge
open ParabolicAmalgam (adelesIntegralOffS)
attribute [-simp] Subgroup.coe_subtype coe_units_inv
variable {p n q r : ℕ} [Fact p.Prime] [NeZero q] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {a : GA K n × GA K 1} {a₁ : GA K n} {T : Set (Fin (n + 1))}

theorem nonempty_hom {R : Type} [CommRing R] {m : ℕ} (h : (m : R) = 0) : Nonempty (ZMod m →+* R) := ⟨ZMod.castHom (ringChar.dvd h) R⟩

theorem projective_stalk (ch : (p : R) = 0) (χ : (Af K)ˣ →* Rˣ) (s) : Module.Projective R ((cover X S χ a T).Stalk s) := by
  obtain ⟨ρ⟩ := nonempty_hom ch
  by_cases o : AmalgamFibre.Ok X S a T s
  · refine projective_span ρ ((fun U w => if idem S • w ∈ U then 1 else 0) '' {U : Set (Fin n → Af K) | Kron.IsTest .univ U}) _ _ ((if_pos o).trans ?_)
    rw [schwartzOnComponents, Set.image_image]; congr 1; ext φ; simp [Function.comp_def, eq_comm]
  · exact projective_span ρ ∅ _ _ ((if_neg o).trans (by simp))

theorem mem_homLat (w) : w ∈ homLat S a ↔ IsSIntegralVector S ((a.2.det⁻¹.val • w) ᵥ* a.1.val) := by
  rw [mem_latOf, homMat, _root_.mul_inv_rev, ← map_inv, ← map_inv, Units.val_mul, val_diag, contra_eq, val_inverseTranspose, inv_inv, ← mulVec_mulVec, mulVec_transpose]
  simp only [ParabolicAmalgam.idem_mem, Pi.inv_apply, diagonal_const_mulVec, IsSIntegralVector]

theorem subLat_iff {x y : GA K n} : SubLat S x y ↔ ∀ i, IsSIntegralVector S ((y⁻¹ * x).val i) := by simp only [SubLat, ParabolicAmalgam.idem_mem, IsSIntegralVector]

theorem exists_between (le : SubLat S a₁ a.1) {v} (hv : v ∉ S) (lt : ArtinSoluble.Z.K.Ad.val v (a.1⁻¹ * a₁).det.val < 1) : ∃ (a₂ : GA K n) (e : Fin n → Af K),
    SubLat S a₂ a.1 ∧ (a.1⁻¹ * a₂).det = (a.1⁻¹ * a₁).det * (unif v)⁻¹ ∧ (∀ x : adelesIntegralOffS S, x.1 • e ∈ homLat S (a₂, a.2) ↔ ArtinSoluble.Z.K.Ad.val v x.1 < 1) ∧
      ∀ w, w ∈ homLat S (a₁, a.2) ↔ ∃ x : adelesIntegralOffS S, w - x.1 • e ∈ homLat S (a₂, a.2) := by
  obtain ⟨E, e, h1, h2, h3, h4⟩ := exists_step hv _ (subLat_iff.1 le) lt
  obtain ⟨e, rfl⟩ : ∃ e', (a.2.det⁻¹.val • e') ᵥ* a₁.val = e :=
    ⟨a.2.det.val • e ᵥ* a₁⁻¹.val, by rw [smul_smul, Units.inv_mul, one_smul, vecMul_vecMul, Units.inv_mul, vecMul_one]⟩
  refine ⟨a₁ * E, e, subLat_iff.2 (by rwa [← mul_assoc]), by rw [← mul_assoc, _root_.map_mul, h1], fun x => ?_, fun w => ?_⟩
  · rw [← h3, mem_homLat, Units.val_mul, ← vecMul_vecMul, smul_comm, smul_vecMul x.1]
  · rw [mem_homLat, h4]
    exact exists_congr fun x => by rw [mem_homLat, Units.val_mul, ← vecMul_vecMul, smul_sub, sub_vecMul a₁.val, smul_comm _ x.1, smul_vecMul x.1]

variable (lev : IsLev p S) (ch : (p : R) = 0) (pos : n ≠ 0) {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K} {κ : X.KroneckerData R} (κ' : X.KroneckerData (Cyc R q))
  (ρ : ZMod q →+* R) (fr : Kˣ → Additive (S.unit K))

def nb (x : (cover X S (univ R (τ σ)) a T).Ch) (c : List (AmalgamVertex n K) → ((Fin n → Af K) → Cyc R q) → Cyc R q) (θ : List (Additive (S.unit K)) → R) : R :=
  Cyc.aug R q (cupProductEvaluation₂ (fun v : AmalgamVertex n K => fr v.u.det) x (deg K * n) c θ)

set_option maxHeartbeats 500000 in
include lev ch pos in
theorem residue_cosets (hfr : ∀ (g : S.unit K) x, fr (g * x) = .ofMul g + fr x) {x w : (cover X S (univ R (τ σ)) a .univ).Ch}
    {y : ∀ b, (cover X S (univ R (τ σ)) a {endPos n b}).Ch} (cy : d (y false) = 0)
    (eq : inc _ _ (y true) - inc _ _ (y false) = (∑ i : ZMod q, gr R i) • x + d w) (le : SubLat S a₁ a.1)
    {Y : Type} [AddCommGroup Y] [Fintype Y] (k : Additive (S.unit K) →+ Y) (ys : Y → Fin n → Af K) (ne : ∀ o, ys o ∉ homLat S (a₁, a.2))
    (hy : ∀ g o, ys (k (.ofMul g) + o) - (toInt g).1 • ys o ∈ homLat S (a₁, a.2)) :
    ∃ L Z, Residue (R := R) (tau S τ σ) k L Z ∧ ∀ θ, L (fun _ => θ) = ∑ o, nb fr x (valAt S (a₁, a.2) κ' (ys o)) θ ∧
      Z (fun _ => θ) = -nb fr (y false) (valAt S a κ' 0) θ := by
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero (Fintype.card_ne_zero : deg K ≠ 0) pos)
  replace hg : deg K * n = g + 1 := hg
  have ch' : (p : Cyc R q) = 0 := by rw [← map_natCast (algebraMap R _), ch, _root_.map_zero]
  have wt (γ : fibGrp X S a) : gr R (tau S τ σ (.ofMul (unitOf lev γ))) = univ R (τ σ) (toH S γ.1.1.m.2) := by
    simp only [gr, tau, unitOf, univ, toH, RankOneChains.onK, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, AddMonoidHom.mk'_apply, toMul_ofMul, ofAdd_toAdd, MonoidHom.coe_mk, OneHom.coe_mk]
  have hc T : IsFam (cover X S (univ R (τ σ)) a T) (fun γ => Additive.ofMul (unitOf lev γ)) (tau S τ σ) k (g + 1) fun o => valAt S (a₁, a.2) κ' (ys o) :=
    fun o s γ _ _ _ _ c _ => by rw [wt]; exact comb κ' lev pos le c (hy (unitOf lev γ) o)
  have h0 : IsFam (cover X S (univ R (τ σ)) a {endPos n false}) (fun γ => Additive.ofMul (unitOf lev γ)) (tau S τ σ) (0 : _ →+ Unit) (g + 1)
      fun _ => valAt S a κ' 0 := fun o s γ _ _ _ _ c _ => by rw [wt]; exact comb (y := 0) (y' := 0) κ' lev pos (subLat_self (a₁ := a.1)) c (by simp)
  have tr := isTrace_val (univ R (τ σ)) a κ' lev (by simp [ch']) pos false
  rw [hg] at tr
  have co o := (isCo_tcov_valAt_of_subLat (χ := univ R (τ σ)) κ' lev pos le (ys o)).sub (isCo_false κ' lev pos 0)
  have un (γ : fibGrp X S a) : unitOf lev γ = 1 ↔ γ.1.1.m = 1 := by
    rw [Prod.ext_iff, and_iff_right (show γ.1.1.m.1 = (1 : GeneralLinearOver K n × GeneralLinearOver K 1).1 from γ.2)]
    have (u : GeneralLinearOver K 1) : u.det = 1 ↔ u = 1 := ⟨fun h => Units.ext (Matrix.ext fun i j => by
      rw [i.eq_zero, j.eq_zero]; simpa using congrArg Units.val h), fun h => by simp [h]⟩
    exact Subtype.ext_iff.trans (this γ.1.1.m.2)
  have ep (x : (Af K)ˣ) : eps p .univ (Cyc R q) x = 1 := by
    obtain ⟨ζ, hζ⟩ := X.mu
    simpa [ch', sub_eq_zero] using X.dvd_eps (R := Cyc R q) .univ (m := 1)
      (fun v _ => ⟨_, by rw [pow_one]; exact hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective⟩) x
  obtain ⟨b, hb, db⟩ := IsFam.rigid (Φ := cover X S (univ R (τ σ)) a {endPos n false}) (Ψ := translationCovering X S (univ R (τ σ)) a false) (un := unitOf lev) (t := tau S τ σ) (κ := k) (g := g)
    (c := fun o s φ => valAt S (a₁, a.2) κ' (ys o) s φ - valAt S a κ' 0 s φ)
    (fun o s γ _ _ _ _ c l => (congrArg₂ (· - ·) (hc _ o s γ _ _ _ _ c l) (h0 () s γ _ _ _ _ c l)).trans (by ring)) ParabolicAmalgam.cover_valid (tcov_valid lev)
    (projective_stalk ch' _) (f := fun γ => ⟨γ.1.1, (un _).1 γ.2⟩) (f' := fun γ => ⟨⟨γ.1, congrArg Prod.fst γ.2⟩, (un _).2 γ.2⟩)
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, by simp, by simp⟩
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, by simp, by simp⟩ tr co
    (fun o s φ m => by rw [ArtinSoluble.Z.K.cob_sub, closed (χ := univ R (τ σ)) κ' lev pos m, closed (χ := univ R (τ σ)) κ' lev pos m, sub_zero])
    (fun o s φ l => by simp [valAt, integ, (κ'.cocycle (Fin n)).deg (s.map AmalgamVertex.kron) (by simpa [mul_comm n, hg] using l)])
    (fun o z cl => by
      rw [← sub_eq_zero.2 (at_false κ' lev pos le ep (ys o) cl), ← LinearMap.sub_apply, val_eq_valAt]
      refine LinearMap.congr_fun (Sys.hom_ext fun s _ φ m => ?_) z
      rw [(co o).desc_of m, LinearMap.sub_apply, (isCo_tcov_valAt_of_subLat κ' lev pos le _).desc_of m, (isCo_false κ' lev pos _).desc_of m])
  simp only [nb, hg]
  exact exists_residue (fr := fun v : AmalgamVertex n K => fr v.u.det) ParabolicAmalgam.cover_valid ParabolicAmalgam.cover_valid ParabolicAmalgam.cover_valid AmalgamCycle.isMap_inc AmalgamCycle.isMap_inc
    (fun γ v => (congrArg fr (_root_.map_mul GeneralLinearGroup.det _ _)).trans (hfr (unitOf lev γ) _)) cy eq (hc _)
    (fun _ _ _ m => closed (χ := univ R (τ σ)) κ' lev pos m) (fun o _ _ m => at_true (χ := univ R (τ σ)) κ' lev pos le m (ne o)) h0
    (fun _ _ m => closed (χ := univ R (τ σ)) κ' lev pos m) hb db

theorem wordCo_nil (η) : wordCo S σ τ η [] = 0 := by rcases η with _ | ⟨_ | _, _⟩ <;> simp [wordCo]

theorem wordCo_mul (g : GeneralLinearOver K 1) (η) (s : List (GeneralLinearOver K 1)) : wordCo S σ τ η (s.map (g * ·)) = wordCo S σ τ η s := by
  have k (u v : GeneralLinearOver K 1) : toH S (g * v / (g * u)) = toH S (v / u) := by simp
  induction η generalizing s with
  | nil => rcases s with _ | ⟨u, _ | _⟩ <;> simp [wordCo]
  | cons c η ih =>
    obtain _ | c := c
    · rcases s with _ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩ <;> simp only [List.map_cons, List.map_nil, wordCo, k]
      exact congrArg _ (ih (w :: s))
    · rcases s with _ | ⟨u, _ | ⟨v, s⟩⟩ <;> simp only [List.map_cons, List.map_nil, wordCo, k]
      exact congrArg _ (ih (v :: s))

section
variable {fr} (hfr : ∀ a x, tau S τ a (fr x) = (RankOneChains.onK S (τ a) x).toAdd)
include hfr

theorem wordCo_eq (η) (s : List (AmalgamVertex n K)) : (wordCo S σ τ η (s.map AmalgamVertex.u) : R) = word ρ σ (tau S τ) η (s.map fun v => fr v.u.det) := by
  have k a (u v : GeneralLinearOver K 1) : (τ a (toH S (v / u))).toAdd = tau S τ a (fr v.det - fr u.det) := by rw [_root_.map_sub, hfr, hfr, map_div, map_div]; rfl
  induction η generalizing s with
  | nil => rcases s with _ | ⟨u, _ | _⟩ <;> simp [wordCo, word, one]
  | cons c η ih =>
    obtain _ | c := c
    · rcases s with _ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩ <;>
        simp only [List.map_cons, List.map_nil, wordCo, k, word, cupTwoCochain, carry, Int.cast_zero, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      exact congrArg _ (ih (w :: s))
    · rcases s with _ | ⟨u, _ | ⟨v, s⟩⟩ <;> simp only [List.map_cons, List.map_nil, wordCo, k, word, muld_eq_mul1_sub, cupOneCochain₂, Int.cast_zero, Int.cast_mul, Int.cast_natCast]
      exact congrArg₂ _ (by rw [← map_natCast ρ, ZMod.natCast_zmod_val, ← _root_.map_sub]; rfl) (ih (v :: s))

include lev

theorem top_eq (η) (x : (cover X S (univ R (τ σ)) a T).Ch) : letI := Module.compHom R (Cyc.aug R q).toRingHom
    Sys.desc _ (fun s c => wordCo S σ τ η s * Cyc.aug R q c) (toUnits S _ a _ κ' x) = nb fr x (valAt S a κ' 0) (word ρ σ (tau S τ) η) := by
  rw [nb, cupProductEvaluation_apply, map_sum, AmalgamCycle.toUnits_eq, map_gen (AmalgamCycle.C κ' _ T (fibGrp X S a) _) x]
  simp only [cp, _root_.map_smul, ← wordCo_eq ρ hfr, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(AmalgamCycle.uInv_gen.toInv lev).C_of lev ((gen x).mem j), AmalgamCycle.cupCoveringVertex, cup, AmalgamCycle.gen, AmalgamCycle.of_one, List.map_map, val_eq_valAt]
  let _ := Module.compHom R (Cyc.aug R q).toRingHom
  refine Sys.IsCo.desc_of (Φ := unitSys X S (univ R (τ σ))) (η := fun s c => wordCo S σ τ η s * Cyc.aug R q c)
    ⟨by simp [wordCo_nil], fun s => .of_comb fun r u _ v _ => ?_, fun s u _ (z : u = 0) => by simp [z], fun γ s u _ _ => ?_⟩ trivial
  · show _ * Cyc.aug R q (r * u + v) = Cyc.aug R q r * _ + _
    rw [_root_.map_add, _root_.map_mul]; ring
  · show wordCo S σ τ η (s.map (γ.1 * ·)) * Cyc.aug R q (gr R (τ σ (toH S γ.1)).toAdd * u) = _
    rw [wordCo_mul, _root_.map_mul, aug_gr, one_mul]

include pos in
theorem num_eq (up : IsUp κ κ') (le : SubLat S a₁ a.1) (η) (x : (cover X S (univ R (τ σ)) a .univ).Ch) :
    num S a σ τ κ η a₁ (red R X S a _ _ x) = nb fr x (valAt S (a₁, a.2) κ' 0) (word ρ σ (tau S τ) η) := by
  have chg : IsChange (Cyc.aug R q).toRingHom.toSemilinearMap (cover X S (univ R (τ σ)) a .univ) (cover (R := R) X S 1 a .univ) := by
    refine ⟨rfl, fun γ φ => funext fun w => (_root_.map_mul (Cyc.aug R q) _ _).trans (congrArg (· * _) ?_), fun s φ m => ?_,
      fun s φ z w m => (congrArg (Cyc.aug R q) (show φ w = 0 from z w m)).trans (_root_.map_zero _)⟩
    · exact (_root_.map_mul (Cyc.aug R q) _ _).trans (congrArg₂ (· * ·) (aug_gr (R := R) (q := q) _) ((Cyc.aug R q).map_algebraMap (R := ℤ_[p]) _))
    · obtain rfl | ⟨o, k⟩ := sub_cases m
      · exact ParabolicAmalgam.mem_ite_bot.2 (.inl (funext fun _ => _root_.map_zero (Cyc.aug R q)))
      · exact ParabolicAmalgam.mem_ite_bot.2 (.inr ⟨o, ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.2 ((ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 k).comp (Cyc.aug R q) (_root_.map_zero _))⟩)
  have co : (cover (R := R) X S 1 a .univ).IsCo (cup (deg K * n) (fun s (c : R) => wordCo S σ τ η (s.map AmalgamVertex.u) * c) (val S (a₁, a.2) κ)) :=
    .of_comb ParabolicAmalgam.cover_valid (by simp [cup, wordCo_nil]) fun s _ γ r _ _ _ c => by
      have (t : List (AmalgamVertex n K)) : (t.map ((cover (R := R) X S 1 a .univ).act γ)).map AmalgamVertex.u = (t.map AmalgamVertex.u).map (γ.1.1.m.2 * ·) := by
        rw [List.map_map, List.map_map]; rfl
      simp only [cup, List.length_map, ← List.map_take, ← List.map_drop, this, wordCo_mul, smul_eq_mul,
        (val_cocycle a .univ κ lev le).1.comb ParabolicAmalgam.cover_valid c (List.drop_subset _ _)]
      ring
  rw [nb, cupProductEvaluation_apply, map_sum, map_gen (red R X S a _ _) x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m := (gen x).mem j
  generalize (gen x).s j = s, (gen x).a j = φ at m ⊢
  rw [red, chg.of m, num, co.desc_of (chg.sub _ _ m), cup, cp, _root_.map_smul, wordCo_eq ρ hfr, smul_eq_mul, val_eq_valAt]
  congr 1
  obtain rfl | ⟨o, k⟩ := sub_cases m
  · rw [Pi.comp_zero, LinearMap.map_zero, Function.const_zero, valAt_zero κ' lev, valAt_zero κ lev, _root_.map_zero]
  refine .trans ?_ (integ_mapₛₗ ((κ'.cocycle _).dist _ (allowed pos (ParabolicAmalgam.admissible_mono (List.drop_subset _ _) o))) (isSch_at k) (Cyc.aug R q).toRingHom.toSemilinearMap)
  exact congrArg₂ integ (funext fun U => by rw [up]; exact ((Cyc.aug R q).commutes _).symm) (funext fun w => by split_ifs; exacts [rfl, (LinearMap.map_zero _).symm])

end

include lev ch pos in
theorem main {u : Fin (r + 1) → Kˣ} {ψ : Fin (r + 1) → Chr p K} (hτ : IsBasis S u σ τ ψ) (up : IsUp κ κ') : ∃ c : Rˣ, ∀ (a : GA K n × GA K 1)
    (x w : (cover X S (univ R (τ σ)) a .univ).Ch) (y : ∀ b, (cover X S (univ R (τ σ)) a {endPos n b}).Ch), (∀ b, d (y b) = 0) →
    inc _ _ (y true) - inc _ _ (y false) = per R q 1 • x + d w → toUnits S _ a _ κ' x = 0 → ∀ η, CyclicPatchedModules.deg η = r → ∀ a₁, SubLat S a₁ a.1 →
      num S a σ τ κ η a₁ (red R X S a _ _ x) = c * top X S σ τ (toUnits S _ a _ κ' (y false)) *
        ∑ i, (CyclicPatchedModules.alt (some i :: η) : R) * (ψ i (X.cls (part Sᶜ (a₁ / a.1)))).toAdd.val := by
  obtain ⟨e, hq⟩ := hτ.pow
  obtain ⟨π⟩ := nonempty_hom ch
  obtain ⟨ρ⟩ := nonempty_hom (R := R) (m := q) (by simp [hq, ch])
  obtain ⟨fr, f1, f2⟩ := exists_frame hτ
  obtain ⟨c, hc⟩ := kummer X lev hτ ρ ch
  refine ⟨-c, fun a x w y cy eq x0 η hη a₁ le => ?_⟩
  rw [per_one π hq] at eq
  have cl : X.cls (part Sᶜ (a₁ / a.1)) = part Sᶜ (a.1⁻¹ * a₁).det := idele_ext fun v => by
    by_cases h : v ∈ S
    · simp [h]
    · simp [h, mt (side_sub (X := X) lev ·) h, div_eq_inv_mul]
  have cast (i : ZMod p) : (i.val : R) = π i := by rw [← map_natCast π, ZMod.natCast_zmod_val]
  rw [num_eq lev pos κ' ρ f2 up le, top, top_eq lev κ' ρ f2, cl]
  simp only [cast] at hc ⊢
  clear cl
  induction hD : (a.1⁻¹ * a₁).det using idele_induction generalizing a₁ with | _ D ih
  subst hD
  by_cases h : ∀ v ∉ S, ¬ArtinSoluble.Z.K.Ad.val v (a.1⁻¹ * a₁).det.val < 1
  · obtain ⟨un, iv⟩ := inv_int _ (subLat_iff.1 le) h
    have l : homLat S (a₁, a.2) = homLat S a :=
      le_antisymm (homLat_le (a := (a₁, a.2)) (a₁ := a.1) (subLat_iff.2 (by rwa [_root_.mul_inv_rev, inv_inv] at iv))) (homLat_le le)
    have k i : ψ i (part Sᶜ (a.1⁻¹ * a₁).det) = 1 := by simpa only [one_mul, _root_.map_one] using (hτ.cls i).unram 1 _ un
    rw [show valAt S (a₁, a.2) κ' 0 = valAt S a κ' 0 by unfold valAt; rw [l], ← top_eq lev κ' ρ f2, x0]
    simp only [k]; simp
  simp only [not_forall, not_not] at h
  obtain ⟨v, hv, lt⟩ := h
  obtain ⟨a₂, e, le₂, dt, ker, gen⟩ := exists_between le hv lt
  obtain ⟨F, _, _, res, card, su, kr⟩ := exists_res hv
  choose l hl using su
  have k2 (x z : adelesIntegralOffS S) : x.1 • e - z.1 • e ∈ homLat S (a₂, a.2) ↔ res x = res z := by
    rw [← sub_smul, ← sub_eq_zero, ← _root_.map_sub, kr]; exact ker (x - z)
  let f : S.unit K →* Fˣ := (res.toMonoidHom.comp toInt).toHomUnits
  obtain ⟨L, Z, re, LZ⟩ := residue_cosets lev ch pos κ' fr f1 (cy _) eq le₂ f.toAdditive (fun o => (l o.toMul).1 • e)
    (fun o => by rw [ker, ← kr, hl]; exact Units.ne_zero _) fun g o => by rw [smul_smul, ← Subring.coe_mul, k2, _root_.map_mul, hl, hl]; rfl
  have G := hc v hv Fˣ f (by rw [Fintype.card_units, card]) (fun x z => by
    rw [← ArtinSoluble.Z.K.Ad.val_alg, _root_.map_sub]
    exact Units.ext_iff.trans (Iff.trans (by rw [_root_.map_sub, sub_eq_zero]; rfl) (kr (toInt x - toInt z)))) L Z re η hη
  rw [(LZ _).1, (LZ _).2] at G
  have sp : nb fr x (valAt S (a₁, a.2) κ' 0) (word ρ σ (tau S τ) η) = ∑ o : F, nb fr x (valAt S (a₂, a.2) κ' ((l o).1 • e)) (word ρ σ (tau S τ) η) := by
    have cov w : w - 0 ∈ homLat S (a₁, a.2) ↔ ∃ o, w - (l o).1 • e ∈ homLat S (a₂, a.2) := by
      rw [sub_zero, gen]
      exact ⟨fun ⟨x, h⟩ => ⟨res x, by simpa using add_mem h ((k2 x _).2 (hl _).symm)⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩
    rw [nb, evl_congr_of_eq_on_sub _ ParabolicAmalgam.cover_valid x (by rcases η with _ | ⟨_ | _, _⟩ <;> rfl) fun s _ φ m =>
      partition (χ := univ R (τ σ)) κ' lev pos _ cov (fun i j => by simp only [k2, hl, imp_self]) m]
    simp only [nb, cupProductEvaluation_apply, cp, Finset.smul_sum, map_sum]
    exact Finset.sum_comm
  have su (t : F → R) : ∑ o, t o = t 0 + ∑ o : Additive Fˣ, t o.toMul :=
    (Fintype.sum_eq_add_sum_subtype_ne t 0).trans (congrArg _ (Equiv.sum_comp (Additive.toMul.trans unitsEquivNeZero) _).symm)
  have pv : part Sᶜ (unif v) = unif v := by rw [unif, part_part, Set.inter_eq_right.2 (by simpa)]
  rw [sp, su, G, ← valAt_congr κ' (y := 0) (by rw [sub_zero, ker, ← kr, hl]), ih v lt a₂ le₂ dt]
  generalize (a.1⁻¹ * a₁).det = D
  simp only [_root_.map_mul, map_inv, pv, toAdd_mul, toAdd_inv, _root_.map_add, _root_.map_neg, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Units.val_neg]
  ring

end ArtinAllFields.Zeta.ResidueFormula
