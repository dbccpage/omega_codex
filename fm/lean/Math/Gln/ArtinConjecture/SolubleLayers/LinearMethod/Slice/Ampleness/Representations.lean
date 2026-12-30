import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.MarkedPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AmplenessDefs
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceAmpleness
open Matrix MatRep Function R.Setting.PointWeights
open G (Distinct New Spec SkewPair rk)
open G.Base (InducedSubgroupH bdd_union bdd_range xi_eq_one_of_mem eps_eq_one_of_mem conj_mem_of_mem)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {κ O O' ι σ : Type} [Field κ] [Infinite κ] [CharP κ p]
  [CommRing O] [CommRing O'] {v : Marked p} {w : ι → Marked p} {z : σ → Marked p} {c : ι → ι} {b : Bool} {F T : Set (Place p)}

variable (D) in
abbrev fr (v : Marked p) : D.GK := ArtinSoluble.Lines.inK D.K v.φ

theorem fr_eq {g : D.GK} (h : v.φ = g) : fr D v = g := by rw [fr, h, ArtinSoluble.Lines.inK_of_mem g.2]

theorem coe_fr (h : v.IsDeep D.K) : (fr D v : 𝔾 p) = v.φ := by rw [fr_eq (g := ⟨_, h.isFrob.mem⟩) rfl]

theorem isFrob_fr (h : v.IsDeep D.K) : v.w.IsFrob D.K (fr D v) := coe_fr h ▸ h.isFrob

theorem frobenius_conj_of_isDeep (h : v.IsDeep D.K) : fr D (cj D v) = D.cK (fr D v) := fr_eq (by simp [coe_fr h])

structure Sound (x : Pt X O) : Prop where
  inv : ∀ u ∈ x.T.S, ∃ (g : D.GK) (H : Polynomial X.Λ), ↑g ∈ u.D ∧ H.map (Ideal.Quotient.mk X.𝔓) = (X.V g).charpolyRev ∧
    ∀ b, H.eval₂ x.tw.coef (D.branch O b g * x.tw.ch g) ≠ 0
  ram : ∃ u ∉ pPlaces p, ∃ g : D.GK, ↑g ∈ u.I ∧ ∀ n > 0, x.tw.ch g ^ n ≠ 1

variable (M κ) in
structure AnticyclotomicAxisPoint where
  x : Pt X κ
  laws : M.Laws
  anti : x.Anti
  axis : ∀ a, x.tw.coef a = 0 ↔ a ∈ X.𝔓
  sound : Sound x
  z₀ : Marked p
  pivot : Pivot D z₀
  passes : x.Passes z₀

namespace AnticyclotomicAxisPoint
variable (P : AnticyclotomicAxisPoint M κ)

theorem near : P.x.Near := fun a h => Ne.isUnit (mt (P.axis a).1 h)

def bar : X.Λbar →+* κ := Ideal.Quotient.lift _ P.x.tw.coef fun a => (P.axis a).2

def θ : D.W →* κˣ := (Units.map (P.bar.comp X.axis₀).toMonoidHom).comp D.θ₀

theorem θ_injective : Injective P.θ := fun _ _ h => D.θ₀_injective (Units.ext (R.Nine.axis₀_injective X
  (RingHom.lift_injective_of_ker_le_ideal _ (fun a => (P.axis a).2) (fun a => (P.axis a).1) (congrArg Units.val h))))

theorem V_bar (g : D.GK) : (X.V g).map P.bar = D.V P.θ g := by rw [θ, ← D.V_map]; rfl

theorem eval_eq {H : Polynomial X.Λ} {g} (h : H.map (Ideal.Quotient.mk X.𝔓) = (X.V g).charpolyRev) (a) :
    H.eval₂ P.x.tw.coef a = (1 - a • D.V P.θ g).det := by
  rw [← V_bar, ← Amitsur.eval₂_charpolyRev, ← h, Polynomial.eval₂_map]; rfl

def S : Set (Place p) := P.x.T.S

theorem level : IsLevel D.K P.S := P.x.T.lv.level

theorem eval_H (d : v.IsDeep D.K) (n : v.w ∉ P.S) (a) : (X.H v.w).eval₂ P.x.tw.coef a = (1 - a • D.V P.θ (fr D v)).det :=
  P.eval_eq (P.laws.H_axis _ (fun h => n (Set.union_subset P.level.2 P.x.T.R_subset h)) _ (isFrob_fr d)) a

instance : IsFiniteZpModule p (Cl D.K.toSubgroup P.S) := System.zpFinite P.level

abbrev A : Type := Iwasawa X.Λbar (Cl D.K.toSubgroup P.S)

def f : Iwasawa X.Λ (Cl D.K.toSubgroup P.S) →+* κ := P.x.tw.iwasawaTwist

theorem exists_bar : ∃ F : P.A →+* κ, ∀ r, F (Iwasawa.mapCoeff _ (Ideal.Quotient.mk X.𝔓) r) = P.f r := by
  refine ⟨RingHom.liftOfSurjective _ (Iwasawa.mapCoeff_surjective Ideal.Quotient.mk_surjective) ⟨P.f, ?_⟩,
    RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  rw [Iwasawa.ker_mapCoeff _ (IsNoetherian.noetherian _), Ideal.mk_ker, Ideal.map_le_iff_le_comap]
  exact fun a => (P.axis a).2

instance alg : Algebra P.A κ := P.exists_bar.choose.toAlgebra

theorem alg_mapCoeff (r) : algebraMap P.A κ (Iwasawa.mapCoeff _ (Ideal.Quotient.mk X.𝔓) r) = P.f r := P.exists_bar.choose_spec r

theorem alg_alg (a : X.Λbar) : algebraMap P.A κ (algebraMap _ _ a) = P.bar a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← Iwasawa.mapCoeff_algebraMap, alg_mapCoeff]; rfl

def η : D.GK →* κˣ := ((algebraMap P.A κ).toMonoidHom.comp ((Iwasawa.of _).comp (toCl _ P.S).toMonoidHom)).toHomUnits

theorem alg_of (g : D.GK) : algebraMap P.A κ (Iwasawa.of _ (toCl _ P.S g)) = P.η g := rfl

theorem twistCharacter_point_eq (g : D.GK) : P.x.tw.ch g = P.η g := by
  rw [← alg_of, ← Iwasawa.mapCoeff_of (Ideal.Quotient.mk X.𝔓), alg_mapCoeff, ← cl_coe]; rfl

theorem η_c (g : D.GK) : P.η (D.cK g) = (P.η g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (Units.ext (by rw [Units.val_mul, ← twistCharacter_point_eq, ← twistCharacter_point_eq]; exact P.anti.character_conj_mul_eq_one_of_anticyclotomic g.2))

theorem η_ramKer {g : D.GK} (h : ↑g ∈ ramKer D.K P.S) : P.η g = 1 :=
  Units.ext (by rw [← alg_of, ← cl_coe, cl_eq_one_of_mem_ramKer h, MonoidHom.map_one, RingHom.map_one]; rfl)

def U (b : Bool) : MatRep D.GK (ZMod p) κ := (D.univ X.V b P.S).base κ

theorem U_eq (b : Bool) (g : D.GK) : P.U b g = (D.branch κ b g * P.η g : κˣ).1 • D.V P.θ g := by
  ext i j
  change algebraMap P.A κ ((X.V.twist (D.branch _ b)).twistBy (toCl _ P.S) g i j) = _
  rw [twistBy_apply, map_mul, alg_of, alg_alg, ← V_bar, twist_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, D.map_branch, Units.val_mul, Matrix.map_apply]; ring

theorem U_K1 (b : Bool) {g : D.GK} (h : ↑g ∈ D.K1) : P.U b g = diagonal fun j => (P.η g * P.θ (D.ξ j g) : κˣ).1 := by
  rw [U_eq, D.branch_Kω b (D.K1_le_Kω h), one_mul, D.V_K1 _ h, ← diagonal_smul]; rfl

theorem U_N (b : Bool) {g : D.GK} (h : ↑g ∈ D.N) : P.U b g = 1 := by
  have : (P.η g : κ) = 1 := by rw [← alg_of, D.map_N_of_le D.N_le_K (toCl _ P.S) h, map_one, map_one]
  simp [P.U_K1 b (D.N_le_K1 h), this, D.ξ_N h]

theorem isRep (b : Bool) : (P.U b).IsRep P.A P.S :=
  (R.Nine.isRep_twistBy (R.Slice.KuriharaSlice.isRep_branch X b P.level.pPlaces_subset) P.level).base κ

theorem tate_eq (ρ : MatRep D.GK (ZMod p) κ) : ρ.tate P.A = ρ.dual := tate_eq_dual (CharP.cast_eq_zero κ p) fun g hg => by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.eps_K g hg]

theorem U_c (b) (g : D.GK) (i j) : P.U b (D.cK g) (-i) (-j) = P.U b g⁻¹ j i := by
  have : D.branch κ b (D.cK g) = D.branch κ b g⁻¹ := by cases b <;> [rfl; (ext; rcases Int.units_eq_one_or (D.ω g) with e | e <;> simp [e])]
  rw [U_eq, U_eq, this, η_c, ← map_inv P.η]
  simp only [Matrix.smul_apply, D.V_cK_eq_V_inv_neg, neg_neg]

theorem polar (b) (g : D.GK) (x : ZMod p → κ) : (P.U b (D.cK g) *ᵥ x) ∘ Neg.neg = (P.U b).tate P.A g *ᵥ x ∘ Neg.neg :=
  funext fun i => (Fintype.sum_equiv (.neg _) _ _ fun j => by simp [tate_eq, U_c]).symm

theorem totReg (b) : Rep.Point.TotReg (K := D.K) P.A (P.U b) P.S := by
  have key (u : Place p) (hu : u ∈ P.S) (x) (h : ∀ g : D.GK, ↑g ∈ u.D → P.U b g *ᵥ x = x ∨ x ᵥ* P.U b g = x) : x = 0 := by
    obtain ⟨g, H, hg, e, n⟩ := P.sound.inv u hu
    replace n := n b
    rw [P.eval_eq e, twistCharacter_point_eq, ← Units.val_mul, ← U_eq] at n
    obtain h | h := h g hg
    exacts [eq_zero_of_mulVec_eq_zero n (by simp [sub_mulVec, h]), eq_zero_of_vecMul_eq_zero n (by simp [vecMul_sub, h])]
  refine ⟨D.K_complex, P.level, P.isRep b, fun u hu => ⟨eq_bot_iff.2 fun x h => key u hu x fun g k => .inl (mem_localInv.1 h g k),
    eq_bot_iff.2 fun x h => key u hu x fun g k => .inr ?_⟩⟩
  simpa [tate_eq, mulVec_transpose] using mem_localInv.1 h g⁻¹ (inv_mem k)

theorem tame : (P.S \ pPlaces p).Nonempty := by
  obtain ⟨u, hu, g, hg, n⟩ := P.sound.ram
  exact ⟨u, by_contra fun k => n 1 one_pos (by simp [twistCharacter_point_eq, P.η_ramKer (I_le_ramKer _ k ⟨hg, g.2⟩)]), hu⟩

structure PassesThroughLine₂ (b : Bool) (v : Marked p) : Prop extends P.x.Passes v where
  tame : v.w.tame v.τ = 1
  sq : v.φ * v.φ ∈ D.K1
  split : b = true → D.ω v.φ = 1

def idx (v : Marked p) : ZMod p := Classical.epsilon fun j => (P.U false (fr D v) * P.U false (fr D v)) j j = 1

variable {P}

theorem thr (h : P.x.Passes v) (t : v.w.tame v.τ = 1) (k : v.φ ∈ D.K1) (b) : P.PassesThroughLine₂ b v :=
  ⟨h, t, mul_mem k k, fun _ => (D.mem_Kω.1 (D.K1_le_Kω k)).2⟩

variable (P) in
theorem thr_toMarked (q : D.Probe) (b) : P.PassesThroughLine₂ b q.toMarked :=
  thr (P.laws.passes_toMarked_of_ch_eq_one P.near (P.anti.thru {q} q (by simp))) q.tame_τ q.φ_mem_K1 b

namespace PassesThroughLine₂
variable (h : P.PassesThroughLine₂ b v)
include h

theorem conj : P.PassesThroughLine₂ b (cj D v) := ⟨P.laws.passes_pairs P.anti (z := fun _ : Unit => v) (fun _ => h.toPasses) (.inr ()),
  (tame_conj_of_isDeep h.deep).trans h.tame, by rw [cj_φ, conj_mul]; exact D.conj_mem_K1 D.c_mem_F h.sq, fun e => by simp [h.split e]⟩

theorem frob : P.U b (fr D v) = P.U false (fr D v) := by
  cases b; rfl
  simp only [U_eq, D.branch_Kω _ (g := fr D v) (D.mem_Kω.2 ⟨(fr D v).2, (coe_fr h.deep).symm ▸ h.split rfl⟩)]

theorem spec : (∀ j, (P.U b (fr D v) * P.U b (fr D v)) j j = 1 ↔ j = P.idx v) ∧
    P.U b (fr D v) *ᵥ Pi.single (P.idx v) 1 = Pi.single (P.idx v) 1 ∧ IsLineMat 1 (P.U b (fr D v)) (Pi.single (P.idx v) 1) 0 0 := by
  have sq := P.U_K1 false (g := fr D v * fr D v) (by simpa [coe_fr h.deep] using h.sq)
  rw [map_mul] at sq
  have e := P.twistCharacter_point_eq (fr D v)
  rw [coe_fr h.deep] at e
  obtain ⟨j, h1, h2⟩ := exists_idx sq (f := ((X.H v.w).map P.x.tw.coef).comp (.C (P.η (fr D v)).1 * .X))
    (fun a => by simp [Polynomial.eval_map, P.eval_H h.deep h.notMem, U_eq, smul_smul, mul_comm a])
    (by simpa [Polynomial.eval_map, e] using h.root) (by simpa [Polynomial.eval_map, Polynomial.derivative_comp, e] using h.simple)
    (by simpa [Polynomial.eval_map, e] using h.neg)
  simpa only [h.frob, idx, sq, diagonal_apply_eq, h1, Classical.epsilon_singleton, implies_true, true_and] using h2

theorem idx_c {v'} (h' : P.PassesThroughLine₂ b v') (e : P.U b (fr D v') = P.U b (D.cK (fr D v))) : P.idx v' = -P.idx v := by
  have k : ↑(fr D v * fr D v) ∈ D.K1 := by simpa [coe_fr h.deep] using h.sq
  have := (h.spec.1 _).2 rfl
  rw [← map_mul, P.U_K1 b k, diagonal_apply_eq, Units.val_eq_one] at this
  rw [eq_comm, ← h'.spec.1, e, ← map_mul, ← map_mul, P.U_K1 b (g := D.cK _) (D.conj_mem_K1 D.c_mem_F k), diagonal_apply_eq, η_c, D.coe_conj_complexConjugation,
    D.ξ_c _ _ (D.K1_le_K k), neg_neg, map_inv, ← mul_inv, this]; rfl

theorem row (x) : (P.U b (fr D v) *ᵥ x) (P.idx v) = x (P.idx v) := by
  have := congrArg (· ⬝ᵥ x) h.spec.2.2.vecMul_φ
  simp only [← dotProduct_mulVec] at this
  simpa using this

end PassesThroughLine₂

variable (P) in
abbrev rows (w : ι → Marked p) (i : ι) : ZMod p → κ := Pi.single (P.idx (w i)) 1

theorem lined (d : Distinct D.K fun i => (w i).w) (t : ∀ i, P.PassesThroughLine₂ b (w i)) :
    (P.U b).Lined P.A D.E P.S (P.S \ D.E.P) w (P.rows w) :=
  ⟨D.p_ne_two, .xi D.K_le_E P.level, P.isRep b, ⟨fun i => (t i).deep, fun i => (t i).notMem, fun i j g hg e => d i j ⟨g, hg, e⟩⟩, fun i => (t i).spec.2.2⟩

theorem through [Fintype ι] [DecidableEq ι] (d : Distinct D.K fun i => (w i).w) (t : ∀ i, P.PassesThroughLine₂ b (w i)) (e) : (M.sys e b .K).Through P.x.tw w :=
  P.laws.through_K (fun i => (t i).toPasses) d (fun h i => (t i).split h) e

end AnticyclotomicAxisPoint
end ArtinSoluble.L.SliceTheory.SliceAmpleness
