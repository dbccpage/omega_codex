import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.Twists
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.BilinearDensity
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Domination
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Unfolding
noncomputable section
namespace ArtinSoluble.G.Base
open R Charts

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {v : Place p} {χ χ' η : C.UnitValuedFunctions} {b : Bool} {S : Set (Place p)}
  {ι σ B : Type} [CommRing B] {w : ι → Place p} {c : ι → ι}

variable (C) in
def ob (b : Bool) : C.UnitValuedFunctions := cond b C.om 1

theorem isFin_boolCharacter (b : Bool) : C.IsFin D.K (ob C b) := by cases b; exacts [Ctx.isFin_one le_rfl, Ctx.isFin_omega]

theorem isPoint_mul_boolCharacter {f} (h : C.IsPoint D.K false S χ f) (b : Bool) : C.IsPoint D.K b S (χ * ob C b) f :=
  ⟨h.level, h.R_subset, fun _ => rfl, h.small, fun g hg => (h.eq g hg).trans (congrArg _ (by cases b <;> simp [ob, mul_assoc, Char.omega_mul_self]))⟩

theorem through_mul_boolCharacter (h : C.Through D.K χ v) (s : b = true → C.φ v ∈ D.Kω) : C.Through D.K (χ * ob C b) v := by
  cases b
  · simpa [ob]
  exact ⟨h.line, h.unram, fun g hI hg => by simp [ob, h.unr g hI hg, Char.om_eq_one_of_mem (D.inertia_mem_Kω (g := ⟨g, hg⟩) hI)],
    by simpa [ob, Char.om_eq_one_of_mem (s rfl)] using h.eq⟩

theorem mem_primesOf_range : v ∈ primesOf D.K.toSubgroup (Set.range w) ↔ ∃ i, v ∈ (w i).prime D.K := by simp [primesOf, Place.prime]

theorem self_mem_primesOf (i : ι) : w i ∈ primesOf D.K.toSubgroup (Set.range w) := mem_primesOf_range.mpr ⟨i, Place.mem_prime_self _ _⟩

theorem disjoint_of_new {z : σ → Place p} (n : ∀ a, New (Set.range w) (z a)) :
    Disjoint (primesOf D.K.toSubgroup (Set.range w)) (primesOf D.K.toSubgroup (Set.range z)) := by
  simp only [Set.disjoint_left, mem_primesOf_range]
  rintro _ ⟨i, g, -, rfl⟩ ⟨a, x, -, e⟩
  exact n a _ ⟨i, rfl⟩ (by simpa using congrArg Place.char e.symm)

theorem smul_mem_prime_iff {g} (hg : g ∈ D.K) {z : Place p} : g • v ∈ z.prime D.K ↔ v ∈ z.prime D.K :=
  ⟨fun ⟨a, ha, e⟩ => ⟨g⁻¹ * a, D.K.mul_mem (inv_mem hg) ha, by simp [mul_smul, e]⟩, fun ⟨a, ha, e⟩ => ⟨g * a, D.K.mul_mem hg ha, by rw [mul_smul, e]⟩⟩

theorem Norm.c_mem_iff (n : Norm D w c) (i : ι) : D.c • v ∈ (w (c i)).prime D.K ↔ v ∈ (w i).prime D.K := by
  have : ∀ v i, v ∈ (w i).prime D.K → D.c • v ∈ (w (c i)).prime D.K := by
    rintro _ i ⟨g, hg, rfl⟩
    simpa [mul_smul] using (smul_mem_prime_iff (D.conj_mem_K D.c_mem_F hg)).mpr (n.lines.conj i)
  exact ⟨fun h => by simpa [n.invol i, smul_smul, smul_mem_prime_iff (D.N_le_K D.c_sq)] using this _ _ h, this v i⟩

theorem map_pminor' [DecidableEq ι] {A : Type} [CommRing A] (f : A →+* B) (G : Matrix ι ι A) (J) : f (pminor G J) = pminor (G.map f) J := f.map_det _

theorem map_aeval' {A : Type} [CommRing A] {_ : Algebra ℤ A} (f : A →+* B) (x : ι → A) (g : MvPolynomial ι ℤ) :
    f (MvPolynomial.aeval x g) = MvPolynomial.aeval (fun i => f (x i)) g := by
  induction g using MvPolynomial.induction_on <;> simp [*]

namespace Pt
variable (P : Pt C)

def Regular : Prop := ∀ b, C.Reg D.K (P.χ * ob C b)

theorem moves_mul_boolCharacter_iff (b : Bool) : C.Moves D.K (P.χ * ob C b) v ↔ C.Moves D.K P.χ v := Ctx.IsChar'.moves_iff (.inl P.twist.isChar) le_rfl (isFin_boolCharacter b)

variable {P}

theorem Regular.isUnit (r : P.Regular) (e b) : IsUnit (P.f (C.X.Θ e b P.S)) :=
  C.I.Θ_K e b ▸ (r b).isUnit (isPoint_mul_boolCharacter P.point b) (fun v h _ _ => (P.moves_mul_boolCharacter_iff b).mpr (P.moves v h)) e

open Polynomial in
theorem through_sys (d : Distinct D.K w) (t : ∀ i, P.PassesThroughLine b (w i)) (e) : (C.X.sys e b).Through P.S (marks C w) (C.red.comp P.f.toRingHom) := by
  have key : ∀ v, P.PassesThroughLine b v → C.red.comp P.f.toRingHom ((C.X.sys e b).euler P.S v (C.φ v)) = 0 ∧
      C.red.comp P.f.toRingHom ((C.X.sys e b).cofactor P.S (Base.mk C v)) ≠ 0 := fun v t => by
    obtain ⟨α, hα, h0, hs⟩ := C.root_spec t.line
    replace h0 : C.red (α 0) = rt C v := congrArg _ h0
    have hφ := isFrob_fr C t.line
    have hH : (C.X.sys e b).H v = C.X.H v := by
      rw [C.X.sys_H e b t.line.deep.1.not_mem_pPlaces hφ, D.eulerPoly_deep (Nine.eps_frob t.line.deep hφ), t.branch]; simp
    have hv : ∀ Q : C.X.Λ[X], C.red.comp P.f.toRingHom (aeval (Iwasawa.of _ (cl D.K.toSubgroup P.S (C.φ v))) Q) =
        (Q.map (algebraMap _ C.O)).eval₂ C.red (rt C v : C.κ)⁻¹ := fun Q => by
      change C.red (P.f _) = _
      rw [← aeval_algHom_apply, P.point.eq _ (φ_mem C t.line), aeval_def, hom_eval₂, eval₂_map, ← Units.val_inv_eq_inv_val, ← t.eq, coe_η,
        coe_fr C t.line]; rfl
    rw [System.euler, System.cofactor, hv, hv, hH, Polynomial.map_mul, ← derivative_map, hα, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)]
    refine ⟨by simp [h0], ?_⟩
    simp [h0, eval₂_finset_prod, Finset.prod_eq_zero_iff]
    intro i hi x
    rw [sub_eq_zero, eq_comm, mul_inv_eq_one₀ (by simp)] at x
    exact hi (hs i (by rw [x, h0]))
  exact ⟨(kuriharaRichHypotheses_of_isPoint (isPoint_mul_boolCharacter P.point b) ((Ctx.IsChar'.nondeg_iff (.inl P.twist.isChar) le_rfl (isFin_boolCharacter b)).mpr P.nondeg) e).of_isUnit fun _ h => h.map C.red,
    fun i => C.isDeep (t i).line, fun i => (t i).notMem, fun i j g hg e => d i j ⟨g, hg, e⟩, fun i => (key _ (t i)).1, fun i => (key _ (t i)).2.isUnit⟩

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem Regular.truth (r : P.Regular) (d : Distinct D.K w) (t : ∀ i, P.PassesThroughLine b (w i)) (e) : IsUnit ((P.U b).selmerDetGenerator P.A P.S (P.Z e)) ∧
    ∀ J, (C.X.sys e b).kurihara P.S (marks C w) (C.red.comp P.f.toRingHom) J = C.red (P.f (C.X.Θ e b P.S)) * pminor (P.green (P.U b) w e) J :=
  C.I.laws.kurihara_green (f := C.red.comp P.f.toRingHom) (W := P.U b) (b := b) P.modulus (.id C.κ) (.id P.A) (fun r => (P.alg_mapCoeff r).symm) rfl
    (through_sys d t e) ((P.tw b).lined d t e) ((r.isUnit e b).map C.red)

theorem Regular.isUnit_selmerDet_of_regular (r : P.Regular) (b e) : IsUnit ((P.U b).selmerDetGenerator P.A P.S (P.Z e)) := (r.truth (w := Empty.elim) (·.elim) (·.elim) e).1

variable (P) in
structure Adj (χ' : C.UnitValuedFunctions) : Prop where
  twist : C.IsTwist D.K χ'
  anti : C.Anti D.K χ'
  good : C.IsGood D.K χ'
  red : ∀ g, C.red (χ' g) = C.red (P.χ g)
  reg : ∀ b, C.Reg D.K (χ' * ob C b)
  moves : ∀ v, ¬ C.Unr D.K χ' v → C.Moves D.K P.χ v

theorem Regular.exists_adj (r : P.Regular) (n : Norm D w c) (t : ∀ i, P.PassesThroughLine false (w i)) : ∃ χ', P.Adj χ' ∧ ∀ i, C.Through D.K χ' (w i) := by
  have hχ : C.IsChar' D.K P.χ := .inl P.twist.isChar
  obtain ⟨ν, tw, val, ram, an, -, cg⟩ := Ctx.exists_twist (isFld_K D) n.lines (fun i => (C.root (w i) * P.χ (C.φ (w i))) ^ (-1 : ℤ))
    (((Char.HasSmallOneUnitValues.of_finite fun i => C.root_oneUnit (n.line i)).mul (.of_finite fun i => P.twist.isChar.oneUnit _ (φ_mem C (n.line i)))).zpow (-1)).oneUnit
    (bdd_range w) (χ := fun _ : Unit => P.χ) fun _ => ⟨hχ, P.nondeg⟩
  replace an := an fun i => by
    obtain ⟨g, hg, e⟩ := n.lines.conj i
    rw [← C.root_smul (n.line _) g hg, ← Char.conj' hχ hg (φ_mem C (n.line _)), ← C.φ_smul (n.line _) g (D.setting_le_conjugationFixedField hg), e,
      C.root_c (n.line i), C.φ_smul (n.line i) _ D.conjugation_mem_conjugationFixedField, P.anti _ (φ_mem C (n.line i)), ← mul_inv, inv_zpow]
  replace cg := cg 1 (RingHom.ker C.red) fun i => by
    have := congrArg Units.val (t i).eq
    rw [coe_η, coe_fr C (n.line i)] at this
    simp [this, rt, ((C.root _).isUnit.map C.red).ne_zero]
  simp only [pow_one] at cg
  have unr : ∀ {v}, C.Unr D.K P.χ v → C.Unr D.K ν v → C.Unr D.K (P.χ * ν) v := fun a b g x y => by simp [a g x y, b g x y]
  refine ⟨P.χ * ν, ⟨P.twist.mul tw, fun g hg => by simp only [Pi.mul_apply, P.anti g hg, an g hg, mul_inv],
    fun v a b => unr (P.good v a b) ((ram v).resolve_right (b ·.1)), fun g => by simp [(RingHom.sub_mem_ker_iff _).mp (cg g)], fun b => ?_,
    fun v hv => (ram v).elim (fun u => P.moves v (.inr (hv <| unr · u))) (·.2.2 ())⟩,
    fun i => ⟨n.line i, I_le (n.line i), unr (unr_of_notMem (t i).notMem) (val i).1, by rw [Pi.mul_apply, (val i).2]; simp⟩⟩
  rw [mul_right_comm]
  exact ((r b).mul tw.isChar (RingHom.ker_ne_top C.red) (fun g _ => cg g) fun v _ => (ram v).imp_right fun h => (P.moves_mul_boolCharacter_iff b).mpr (h.2.2 ())).1

namespace Adj
variable (a : P.Adj χ')
include a

theorem level : IsLevel D.K (P.S ∪ cond' C χ') := P.level.union (isModulus_cond a.twist.isChar).toIsPrimeSet

theorem kurihara (fin : C.IsFin D.K η) (r : C.Reg D.K (χ' * η)) {f} (h : C.IsPoint D.K b (P.S ∪ cond' C χ') (χ' * η) f) (d : Distinct D.K w)
    (t : ∀ i, C.Through D.K (χ' * η) (w i)) (n : ∀ i, w i ∉ P.S ∪ cond' C χ') (e) :
    ∃ u, IsUnit u ∧ ∀ Dn, (C.X.sys e b).IsKurihara _ (marks C w) f.toRingHom Dn ↔ ∀ J, Dn J = u * C.A D.K (χ' * η) w e J := by
  refine ⟨_, r.isUnit h (fun v hv n _ => ?_) e, by simpa only [sys_K, mark_K] using r.isKurihara_iff h d t n e⟩
  rw [Ctx.IsChar'.moves_iff (.inl a.twist.isChar) le_rfl fin]
  simpa only [Ctx.Moves, a.red] using hv.elim (P.moves v) fun h => a.moves v (h.resolve_left n)

theorem P_eq (r : P.Regular) (d : Distinct D.K w) (t : ∀ i, P.PassesThroughLine b (w i)) (t' : ∀ i, C.Through D.K χ' (w i)) (e J) :
    C.red (C.A D.K (χ' * ob C b) w e J) = pminor (P.green (P.U b) w e) J := by
  obtain ⟨f, hf⟩ := exists_point a.twist.isChar a.level Set.subset_union_right
  have n : ∀ i, w i ∉ P.S ∪ cond' C χ' := fun i h => h.elim (t i).notMem (notMem_cond (t' i))
  obtain ⟨u, hu, k⟩ := a.kurihara (isFin_boolCharacter b) (a.reg b) (isPoint_mul_boolCharacter hf b) d (fun i => through_mul_boolCharacter (t' i) (t i).split) n e
  replace k := ((k _).mpr fun _ => rfl).map C.red
  rw [red_point P.point hf Set.subset_union_left a.red] at k
  have th := through_sys d t e
  have h := congrFun ((th.level a.level _ n).eq k)
  simp only [th.kurihara_level a.level _ n, (r.truth d t e).2, map_mul, ← mul_assoc] at h
  have h0 := h ∅
  rw [(a.reg b).A_empty, map_one, mul_one, pminor, Matrix.det_isEmpty, mul_one] at h0
  exact ((hu.map C.red).mul_left_cancel (h0 ▸ h J)).symm

end Adj

theorem Regular.unfold (r : P.Regular) (n : Norm D w c) (t : ∀ i, P.PassesThroughLine false (w i)) {z : σ → Place p} (hz : P.Tests (Set.range w) z) :
    ∃ χ' ψ, P.Adj χ' ∧ (∀ i, C.Through D.K χ' (Sum.elim w (pairs D z) i)) ∧ C.Nice D.K ψ w ∧ C.Reg D.K (ψ * C.om) ∧
      ∀ (t : σ → C.O) (S : Type) (η : S → C.UnitValuedFunctions) (e : S → Bool) (W : S → Type) [∀ s, Fintype (W s)] [∀ s, DecidableEq (W s)] (f : ∀ s, W s → ι)
        (J : ∀ s, Finset (W s)), (∀ s, Function.Injective (f s) ∧ C.IsFin D.K (η s) ∧ C.Reg D.K (χ' * η s)) →
        (∀ s i, C.Through D.K (χ' * η s) (Sum.elim (w ∘ f s) (pairs D z) i)) →
        (∀ s, IsUnit (ev (C.A D.K (χ' * η s) (Sum.elim (w ∘ f s) (pairs D z)) (e s)) (Sum.elim 0 (Sum.elim t (-t))))) →
        Dom (fun o : Option S => o.elim (C.ζ : C.O) fun s => C.A D.K (ψ * η s) (w ∘ f s) (e s) (J s)) fun o => o.elim (C.ζ : C.O) fun s =>
          slope (C.A D.K (χ' * η s) (Sum.elim (w ∘ f s) (pairs D z)) (e s)) (Sum.elim 0 (Sum.elim t (-t))) ((J s).image .inl) := by
  classical
  obtain ⟨χ', a, th⟩ := r.exists_adj (n.sum hz.norm hz.new) (Sum.rec t (hz.thr false))
  have r0 : C.Reg D.K χ' := by simpa [ob] using a.reg false
  have dj := disjoint_of_new (D := D) hz.new
  have gd : ∀ v ∈ primesOf D.K.toSubgroup (Set.range (pairs D z)), D.Good v := fun v hv => by
    obtain ⟨i, g, hg, rfl⟩ := mem_primesOf_range.mp hv
    exact (D.good_smul (D.K_le_F hg)).mpr (hz.good i)
  obtain ⟨ψ, tw, u, an, good, -⟩ := Ctx.exists_unfolds True (isFld_K D) (n.lines.cSet (isFld_K D)) (hz.norm.lines.cSet (isFld_K D)) dj
    (fun v hv => not_inert le_rfl (.inr (gd v hv))) a.twist r0 (by
      rintro v (h | h) <;> obtain ⟨i, g, hg, rfl⟩ := mem_primesOf_range.mp h
      exacts [(th (.inl i)).smul le_rfl (.inl a.twist.isChar) hg, (th (.inr i)).smul le_rfl (.inl a.twist.isChar) hg]) (fun _ => a.anti) (bdd_range w)
  have s := u.dominates.simple (w := w) le_rfl r0 fun i => ⟨self_mem_primesOf i, th (.inl i)⟩
  refine ⟨χ', ψ, a, th, ⟨⟨tw, s.1, s.2.1⟩, good a.good gd, an trivial⟩, u.dominates.reg _ le_rfl _ Ctx.isFin_omega (a.reg true),
    fun t S η e W _ _ f J h ht hu => ?_⟩
  let T : Place p → C.O := fun v => ∑ i, if v ∈ (pairs D z i).prime D.K then Sum.elim t (-t) i else 0
  have sl : Slopes D D.K True (primesOf D.K.toSubgroup (Set.range (pairs D z))) T := by
    refine ⟨fun v hv => Finset.sum_eq_zero fun i _ => if_neg fun h => hv (mem_primesOf_range.mpr ⟨i, h⟩),
      fun g hg v => by simp only [T, smul_mem_prime_iff hg], fun _ v => ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine (Fintype.sum_bijective _ hz.norm.invol.bijective _ _ fun i => ?_).symm
    simp only [hz.norm.c_mem_iff]
    cases i <;> split_ifs <;> simp
  have hT : ∀ s, T ∘ Sum.elim (w ∘ f s) (pairs D z) = Sum.elim (0 : W s → C.O) (Sum.elim t (-t)) := fun s => by
    ext (i | i)
    · exact sl.zero _ (Set.disjoint_left.mp dj (self_mem_primesOf _))
    · exact (Fintype.sum_eq_single i fun j hj => if_neg fun h => hj (hz.norm.distinct _ _ h)).trans (if_pos (Place.mem_prime_self _ _))
  have all : ∀ s, ∀ v ∈ primesOf D.K.toSubgroup (Set.range (pairs D z)), ∃ i, v ∈ (Sum.elim (w ∘ f s) (pairs D z) i).prime D.K :=
    fun s v hv => let ⟨i, h⟩ := mem_primesOf_range.mp hv; ⟨.inr i, h⟩
  have := u.dom' T sl D.K ⟨le_rfl, fun g hg x hx => D.conj_mem_K (D.K_le_F hg) hx⟩ (isFld_K D) S η e _ (fun s => Sum.elim (w ∘ f s) (pairs D z))
    (fun s => (J s).image .inl) (fun s => ⟨le_rfl, (h s).2.1, (h s).2.2, fun v hv => by
        obtain ⟨i, g, hg, rfl⟩ := mem_primesOf_range.mp hv
        have x := (th (.inr i)).smul le_rfl (.inl a.twist.isChar) hg
        have y := (ht s (.inr i)).smul le_rfl (h s).2.2.isChar' hg
        exact ⟨x.unram, fun g a b => by simpa [x.unr g a b] using y.unr g a b⟩,
      fun i j x => (h s).1.sumMap Function.injective_id ((n.sum hz.norm hz.new).distinct _ _ (by cases i <;> cases j <;> exact x)),
      by rintro (i | i); exacts [.inl (self_mem_primesOf _), .inr (self_mem_primesOf i)], ht s, fun v hv _ => all s v hv⟩) all
    (fun s => Finset.forall_mem_image.mpr fun i _ => self_mem_primesOf _) (by simpa only [hT] using hu)
  simp only [hT] at this
  convert this using 4 with _ s
  exact congrFun (Ctx.A_comp (w := Sum.elim (w ∘ f s) (pairs D z)) .inl _) _

end Pt
end ArtinSoluble.G.Base
