import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.TestLines
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenDeterminant
noncomputable section
namespace ArtinSoluble.G.Base
open R Matrix Setting.PointWeights MatRep

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {v z : Place p} {ι B : Type} {w : ι → Place p} {c : ι → ι} {b : Bool}

variable (C) in
def cond' (χ : C.UnitValuedFunctions) : Set (Place p) := D.pR ∪ {v | ¬ C.Unr D.K χ v}

theorem unr_of_notMem {χ : C.UnitValuedFunctions} (h : v ∉ cond' C χ) : C.Unr D.K χ v := not_not.mp fun e => h (.inr e)

theorem notMem_cond {χ : C.UnitValuedFunctions} (h : C.Through D.K χ v) : v ∉ cond' C χ := fun e => e.elim (notMem_exceptionalPlaces_of_line h.line) (· h.unr)

theorem isModulus_cond {χ : C.UnitValuedFunctions} (h : C.IsChar D.K χ) : D.IsModulus (cond' C χ) :=
  ⟨D.isGoodModulus_basePlaces.toIsLevel.union ⟨fun _ hg _ hv u => hv fun _ hI hx =>
    (Char.conj' (.inl h) hg hx).symm.trans (u _ (Place.conj_mem_I_smul.mpr hI) (D.conj_mem_K (D.K_le_F hg) hx)), h.bdd⟩, fun _ h => .inl (.inr h)⟩

theorem cStable_cond {χ : C.UnitValuedFunctions} (h : C.Anti D.K χ) : D.CStable (cond' C χ) := fun v =>
  Or.imp (D.conjStable_basePlaces v) fun hv u => hv fun x hI hx =>
    inv_eq_one.mp ((h x hx).symm.trans (u _ (Place.conj_mem_I_smul.mpr hI) (D.conj_mem_K D.c_mem_F hx)))

theorem exists_point {χ : C.UnitValuedFunctions} (h : C.IsChar D.K χ) {S : Set (Place p)} (hS : IsLevel D.K S) (le : cond' C χ ⊆ S) :
    ∃ f, C.IsPoint D.K false S χ f :=
  let ⟨_, _, e⟩ := h; e.exists_level hS (fun _ h => le (.inl (.inr h))) fun _ hv => unr_of_notMem fun e => hv (le e)

variable (C) in
structure Pt where
  χ : C.UnitValuedFunctions
  twist : C.IsTwist D.K χ
  anti : C.Anti D.K χ
  good : C.IsGood D.K χ
  nondeg : C.Nondeg D.K χ
  moves : ∀ v ∈ cond' C χ, C.Moves D.K χ v
  z₀ : Place p
  test : Test C z₀
  through : C.Through D.K χ z₀

variable (D) in
abbrev InducedSubgroupH : Subgroup D.GK := (CommutatorKernelV D).subgroupOf D.K

variable (C) in
abbrev marks (w : ι → Place p) (i : ι) : Marked p := mk C (w i)

variable (C B) in
abbrev rows [CommRing B] (w : ι → Place p) (i : ι) : ZMod p → B := Pi.single (idx C (w i)) 1

namespace Pt
variable (P : Pt C)

def S : Set (Place p) := cond' C P.χ

abbrev Z (e : Bool) : Set (Place p) := P.S \ (D.side e).P

theorem modulus : D.IsModulus P.S := isModulus_cond P.twist.isChar
theorem level : IsLevel D.K P.S := P.modulus.toIsLevel
theorem cStable : D.CStable P.S := cStable_cond P.anti
theorem bal (e : Bool) : IsBalanced (D.side e) D.K P.S (P.Z e) := .xi (Main.side_le D e) P.level

theorem c_Z (e : Bool) : ∀ v ∈ P.S \ P.Z e, D.c • v ∈ P.Z e := fun v hv =>
  ⟨P.cStable v hv.1, fun h => hv.2 ⟨hv.1, (((D.side e).smul_mem_P (by simpa using D.c_notMem_E)).mp h).2⟩⟩

instance : IsFiniteZpModule p (Cl D.K.toSubgroup P.S) := System.zpFinite P.level

abbrev A : Type := Iwasawa C.X.Λbar (Cl D.K.toSubgroup P.S)

def f : Iwasawa C.X.Λ (Cl D.K.toSubgroup P.S) →ₐ[C.X.Λ] C.O := (exists_point P.twist.isChar P.level le_rfl).choose

theorem point : C.IsPoint D.K false P.S P.χ P.f := (exists_point P.twist.isChar P.level le_rfl).choose_spec

theorem exists_bar : ∃ F : P.A →+* C.κ, ∀ r, F (Iwasawa.mapCoeff _ (Ideal.Quotient.mk C.X.𝔓) r) = C.red (P.f r) := by
  refine ⟨RingHom.liftOfSurjective _ (Iwasawa.mapCoeff_surjective Ideal.Quotient.mk_surjective) ⟨C.red.comp P.f.toRingHom, ?_⟩,
    RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  rw [Iwasawa.ker_mapCoeff _ (IsNoetherian.noetherian _), Ideal.mk_ker, Ideal.map_le_iff_le_comap]
  exact fun a ha => (congrArg C.red (P.f.commutes a)).trans ((C.red_algebraMap a).2 ha)

instance : Algebra P.A C.κ := P.exists_bar.choose.toAlgebra

theorem alg_mapCoeff (r) : algebraMap P.A C.κ (Iwasawa.mapCoeff _ (Ideal.Quotient.mk C.X.𝔓) r) = C.red (P.f r) := P.exists_bar.choose_spec r

theorem alg_alg (a : C.X.Λbar) : algebraMap P.A C.κ (algebraMap _ _ a) = C.bar a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← Iwasawa.mapCoeff_algebraMap, alg_mapCoeff, P.f.commutes]; rfl

def η : D.GK →* C.κˣ := (Units.map C.red.toMonoidHom).comp (Char.hom P.twist.isChar.map_mul)

theorem coe_η (g : D.GK) : (P.η g : C.κ) = C.red (P.χ g) := rfl

theorem alg_of (g : D.GK) : algebraMap P.A C.κ (Iwasawa.of _ (toCl _ P.S g)) = P.η g := by
  rw [← Iwasawa.mapCoeff_of (Ideal.Quotient.mk C.X.𝔓), alg_mapCoeff, ← cl_coe, P.point.eq g g.2]; rfl

theorem η_c (g : D.GK) : P.η (D.cK g) = (P.η g)⁻¹ := (congrArg (Units.map C.red.toMonoidHom) (P.anti g g.2)).trans (map_inv _ _)

theorem p_eq_zero : (p : P.A) = 0 := by rw [← map_natCast (algebraMap C.X.Λbar P.A), CharP.cast_eq_zero, map_zero]

def U (b : Bool) : MatRep D.GK (ZMod p) C.κ := (D.univ C.X.V b P.S).base C.κ

theorem U_eq (b : Bool) (g : D.GK) : P.U b g = (D.branch C.κ b g * P.η g : C.κˣ).1 • D.V (θ C) g := by
  ext i j
  change algebraMap P.A C.κ ((C.X.V.twist (D.branch _ b)).twistBy (toCl _ P.S) g i j) = _
  rw [twistBy_apply, map_mul, alg_of, alg_alg, ← V_bar, twist_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, D.map_branch, Units.val_mul, Matrix.map_apply]; ring

theorem U_K1 (b : Bool) {g : D.GK} (h : ↑g ∈ D.K1) : P.U b g = diagonal fun j => (P.η g * θ C (D.ξ j g) : C.κˣ).1 := by
  rw [U_eq, D.branch_Kω b (D.K1_le_Kω h), one_mul, D.V_K1 _ h, ← diagonal_smul]; rfl

theorem U_N (b : Bool) {g : D.GK} (h : ↑g ∈ D.N) : P.U b g = 1 := by
  have : (P.η g : C.κ) = 1 := by rw [← alg_of, D.map_N_of_le D.N_le_K (toCl _ P.S) h, map_one, map_one]
  simp [P.U_K1 b (D.N_le_K1 h), this, D.ξ_N h]

theorem isRep (b : Bool) : (P.U b).IsRep P.A P.S :=
  (Nine.isRep_twistBy (Slice.KuriharaSlice.isRep_branch C.X b P.level.pPlaces_subset) P.level).base C.κ

structure PassesThroughLine (b : Bool) (v : Place p) : Prop where
  line : Line D v
  notMem : v ∉ P.S
  eq : P.η (fr C v) = (rt C v)⁻¹
  split : b = true → C.φ v ∈ D.Kω

variable {P}

theorem thr (h : C.Through D.K P.χ v) (s : b = true → C.φ v ∈ D.Kω) : P.PassesThroughLine b v :=
  ⟨h.line, notMem_cond h, eq_inv_of_mul_eq_one_right (Units.ext (by
    simpa [rt, coe_η, coe_fr C h.line] using congrArg (fun u : C.Oˣ => C.red u) h.eq)), s⟩

theorem PassesThroughLine.branch (h : P.PassesThroughLine b v) (B : Type) [CommRing B] : D.branch B b (fr C v) = 1 := by
  cases b
  exacts [rfl, D.branch_Kω _ ((coe_fr C h.line).symm ▸ h.split rfl)]

variable [CommRing B] [Algebra C.κ B] [Algebra P.A B] {ν : D.GK →* Bˣ} {ρ ρ' : MatRep D.GK (ZMod p) B}

variable (P) in
structure IsCyclotomicTwist (b : Bool) (ν : D.GK →* Bˣ) (ρ : MatRep D.GK (ZMod p) B) : Prop where
  eq : ∀ g, ρ g = (ν g : B) • (P.U b g).map (algebraMap C.κ B)
  triv : ∀ g : D.GK, eps p g = 1 → ν g = 1
  rep : ρ.IsRep P.A P.S

variable (P) in
theorem tw (b : Bool) : P.IsCyclotomicTwist b 1 (P.U b) := ⟨by simp, by simp, P.isRep b⟩

variable (p B) in
def sym : Matrix (ZMod p) (ZMod p) B := .of fun i j => if j = -i then 1 else 0

namespace IsCyclotomicTwist
variable (h : P.IsCyclotomicTwist b ν ρ)
include h

theorem deep {g : D.GK} (e : eps p g = 1) : ρ g = (P.U b g).map (algebraMap C.κ B) := by simp [h.eq, h.triv g e]

theorem frob (t : P.PassesThroughLine b v) : ρ (fr C v) = (frobMat C v).map (algebraMap C.κ B) := by
  rw [h.deep (Nine.eps_frob t.line.deep (isFrob_fr C t.line)), U_eq, t.branch, one_mul, t.eq, frobMat]

theorem lined (d : Distinct D.K w) (t : ∀ i, P.PassesThroughLine b (w i)) (e : Bool) : ρ.Lined P.A (D.side e) P.S (P.Z e) (marks C w) (rows C B w) := by
  refine ⟨Nine.odd D, P.bal e, h.rep, ⟨fun i => C.isDeep (t i).line, fun i => (t i).notMem, fun i j g hg e => d i j ⟨g, hg, e⟩⟩, fun i => ?_⟩
  convert (frobMat_line C (t i).line).map (algebraMap C.κ B) using 1
  · simp
  · exact h.frob (t i)
  · ext; simp [Pi.single_apply]
  all_goals simp

theorem dualLines (t : ∀ i, P.PassesThroughLine b (w i)) : ρ.IsDualLines P.A (marks C w) (rows C B w) (rows C B w) := by
  refine ⟨fun i => I_le (t i).line, fun i => ?_, fun i ψ => ?_⟩
  · ext k
    simpa [h.frob (t i), Pi.single_apply] using congrArg (algebraMap C.κ B) (congrFun (frobMat_fixed C (t i).line) k)
  · obtain ⟨x, hx⟩ : (p : ℤ_[p]) ∣ (w i).tame (C.τ (w i)) - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [C.tame_τ (t i).line]
    simp [eq_add_of_sub_eq hx, P.p_eq_zero]

omit h in
theorem _root_.ArtinSoluble.G.Base.Pt.tate_eq (ρ : MatRep D.GK (ZMod p) B) : ρ.tate P.A = ρ.dual :=
  tate_eq_dual (by rw [← map_natCast (algebraMap P.A B), P.p_eq_zero, map_zero]) fun g hg => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.eps_K g hg]

theorem equiv (h' : P.IsCyclotomicTwist b ν⁻¹ ρ') (x y : D.GK) (e : D.c * x * D.c⁻¹ = y) : sym p B * ρ y = ρ'.tate P.A x * sym p B := by
  obtain rfl : D.cK x = y := Subtype.ext e
  have h1 : ν (D.cK x) = ν x := div_eq_one.mp ((map_div ν _ _).symm.trans (h.triv _ (by simp)))
  have h2 : D.branch C.κ b (D.cK x) = D.branch C.κ b x⁻¹ := by cases b <;> [rfl; (ext; rcases Int.units_eq_one_or (D.ω x) with e | e <;> simp [e])]
  ext i j
  trans ρ (D.cK x) (-i) j
  · simp [sym, mul_apply]
  trans ρ' x⁻¹ (-j) i
  · rw [h.eq, h'.eq, U_eq, U_eq, h1, h2, η_c, ← map_inv P.η, MonoidHom.inv_apply, map_inv ν, inv_inv]
    simp only [Matrix.smul_apply, Matrix.map_apply, D.V_cK_eq_V_inv_neg, neg_neg]
  · simp [sym, mul_apply, tate_eq, ← neg_eq_iff_eq_neg]

theorem polar_line (n : Norm D w c) (i : ι) : ∃ g : D.GK,
    (↑g * D.c) • marks C w i = ⟨w (c i), (C.τ (w (c i)))⁻¹, C.φ (w (c i))⟩ ∧ rows C B w i ᵥ* sym p B = rows C B w (c i) ᵥ* ρ g := by
  obtain ⟨g, hg, e⟩ : ∃ g ∈ D.N, w (c i) = g • D.c • w i := let ⟨g, hg, e⟩ := n.norm i; ⟨g⁻¹, inv_mem hg, eq_inv_smul_iff.mpr e⟩
  have l := n.line i
  have l' := l.smul D.conjugation_mem_conjugationFixedField
  have hK := D.N_le_K hg
  refine ⟨⟨g, hK⟩, ?_, ?_⟩
  · rw [e, C.τ_smul l' g hK, C.τ_c l, C.φ_smul l' g (D.setting_le_conjugationFixedField hK), C.φ_smul l _ D.conjugation_mem_conjugationFixedField]
    change Marked.mk _ _ _ = _
    simp [mul_smul, mul_assoc]
  · rw [h.deep (g := ⟨g, hK⟩) (D.eps_N hg), P.U_N b (g := ⟨g, hK⟩) hg]
    ext k
    simp [rows, e, idx_K1 C l' (D.N_le_K1 hg), idx_c C l, sym, Pi.single_apply, one_apply, eq_comm]

end IsCyclotomicTwist

variable (P)

theorem polar (b : Bool) (n : Norm D w c) : (P.U b).IsPolar P.A P.S (marks C w) (rows C C.κ w) (rows C C.κ w) D.c (sym p C.κ) c :=
  ⟨(isFld_K D).conj_mem, P.cStable.mem_of_c_smul P.level.stable, (P.tw b).equiv (by simpa using P.tw b), n.invol, (P.tw b).polar_line n⟩

theorem tate_K1 (b : Bool) {g : D.GK} (h : ↑g ∈ D.K1) : (P.U b).tate P.A g⁻¹ = P.U b g := by simp [tate_eq, P.U_K1 b h]

theorem regular (b : Bool) (hv : v ∈ P.S) : localInv (P.U b).lin v = ⊥ ∧ localInv ((P.U b).tate P.A).lin v = ⊥ := by
  obtain ⟨g, hD, hK, h1, hne⟩ := P.moves v hv
  have : ∀ x, P.U b ⟨g, hK⟩ *ᵥ x = x → x = 0 := fun x e => funext fun j => by
    have := congrFun e j
    rw [P.U_K1 b (g := ⟨g, hK⟩) h1, mulVec_diagonal] at this
    exact eq_zero_of_mul_eq_self_left (hne j) this
  refine ⟨eq_bot_iff.mpr fun x hx => this x (mem_localInv.mp hx ⟨g, hK⟩ hD), eq_bot_iff.mpr fun x hx => this x ?_⟩
  rw [← P.tate_K1 b (g := ⟨g, hK⟩) h1]
  exact mem_localInv.mp hx _ (inv_mem hD)

variable [Fintype ι] [DecidableEq ι]

def green (ρ : MatRep D.GK (ZMod p) B) (w : ι → Place p) : Pair ι B := fun e => ρ.green P.A P.S (P.Z e) (marks C w) (rows C B w)

theorem skewPair (n : Norm D w c) (t : ∀ i, P.PassesThroughLine b (w i)) (hΞ : ∀ e, IsUnit ((P.U b).selmerDetGenerator P.A P.S (P.Z e))) :
    SkewPair c (rk D D.K) (P.green (P.U b) w) :=
  ⟨fun e => ((P.tw b).lined n.distinct t e).green_skew ((P.tw b).dualLines t) (P.polar b n) (P.c_Z e),
    (((P.tw b).lined n.distinct t false).rank_le (P.bal true) (hΞ _).ne_zero (hΞ _).ne_zero (fun _ h => (P.regular b h.1).1)
      fun _ h => (P.regular b h).2).trans_eq (by rw [ZMod.card, mul_comm]; rfl)⟩

end Pt
end ArtinSoluble.G.Base
