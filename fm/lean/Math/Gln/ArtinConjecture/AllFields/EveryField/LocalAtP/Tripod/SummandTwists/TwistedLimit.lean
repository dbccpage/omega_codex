import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.FormalSmoothness
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.Newton
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.CyclotomicPowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.OpenSplitting
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open LocalAtP.Smo (prt partMatrix_partMatrix)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O J B B' Λ : Type} [CommRing O] {D : Setting p} {A : D.Cls} {n k k' : ℕ} {S : D.K.Lev} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)}
  {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {e' : Fin (k' + 1) → Fin (n + 1)} {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} [CommRing B] [CommRing B'] [CommRing Λ]
  {I : Set (Fin (n + 1))} {t : Fin n → B} {l : J → B} {τ : Fin n ⊕ J → B}
open Filter PowerSeries

theorem cl_twist {o} (m : o ∈ I) {y : Mat n B} {w : Mat n B'} (uy : IsUnit (y o o)) (uw : IsUnit (w o o)) :
    SummandTwists.IsEquationalCondition fun _ _ f h => ∃ a, prt I 1 (y.map f) = prt I a (w.map h) := by
  obtain ⟨u, hu⟩ := uy.exists_right_inv
  obtain ⟨v, hv⟩ := uw.exists_right_inv
  refine .congr (.all fun i => .all fun j => .eq (prt I u y i j) (prt I v w i j)) fun C _ f h => .trans ?_ (Matrix.ext_iff (M := (prt I u y).map f) (N := (prt I v w).map h)).symm
  replace hu := map_mul_eq_one f hu
  replace hv := map_mul_eq_one h hv
  rw [map_partMatrix, map_partMatrix]
  refine ⟨fun ⟨a, e⟩ => ?_, fun e => ⟨f (y o o) * h v, by rw [← partMatrix_partMatrix, ← e, partMatrix_partMatrix, hu]⟩⟩
  have : f (y o o) = a * h (w o o) := by simpa [prt, m] using congrFun₂ e o o
  rw [show h v = f u * a by linear_combination f u * a * hv - h v * hu + f u * h v * this, ← partMatrix_partMatrix, ← e, partMatrix_partMatrix, mul_one]

theorem cl_loc (L : RankInduction₂.Loc D.K n B) (L' : RankInduction₂.Loc D.K n B') : SummandTwists.IsEquationalCondition fun _ _ f h => L.map f = L'.map h :=
  .congr (.all fun a => .eq (L.co a) (L'.co a)) fun C _ f h => by
    rw [← (LeftInverse.injective RankInduction₂.Rep.loc_of_co).eq_iff, funext_iff]; simp only [RankInduction₂.Rep.loc_co_map]

theorem unit_coeff (ok : d.Ok) {y} : IsScaledMulUnit d t l y → IsUnit ((toMat t (scale d l y)).charpoly.coeff 0) := fun ⟨z, e⟩ =>
  isUnit_of_mul_isUnit_right (Matrix.det_eq_sign_charpoly_coeff (toMat t (scale d l y)) ▸
    Matrix.isUnit_det_of_right_inverse (B := toMat t (scale d l z)) (A := toMat t (scale d l y)) (by rw [← toMat_orderMul, ← ok.scale_mul, e, ok.scale_one, toMat_one]))

theorem TwistedSecondSummand.parameters_eq_of_twisted {f c : PlainUniversalRing O D J n → B} {χ} (T : TwistedSecondSummand d Q e e' f c χ) : TripodSolutions.parameters₂ ((uP O D J n).map f) = TripodSolutions.parameters₂ ((uP O D J n).map c) := by rw [TripodSolutions.parameters₂, T.loc, T.l]; rfl
theorem parameters_map_apply (f : B → B') (P : Pl D J n B) (q) : parameters₂ (P.map f) q = f (parameters₂ P q) := by cases q <;> rfl

theorem TwistedSecondSummand.isTwist {f c : PlainUniversalRing O D J n → B} {χ} (T : TwistedSecondSummand d Q e e' f c χ) (a : ∀ g, ((uP O D J n).map f).x g = ⟨((uP O D J n).map f).r g, 0⟩)
    (b : ∀ g, ((uP O D J n).map c).x g = ⟨((uP O D J n).map c).r g, 0⟩) : IsTwist (TripodSolutions.figureAux d Q e' ((uP O D J n).map f)) (TripodSolutions.figureAux d Q e' ((uP O D J n).map c)) := by
  simp only [TripodSolutions.figureAux, Pl.push, T.parameters_eq_of_twisted, a, b]
  exact ⟨rfl, fun g => exists_figureMatrix_eq_smul_of_prt_eq (T.r g), fun v => exists_figureMatrix_eq_smul_of_prt_eq (T.j v)⟩

theorem two₃ : Two (d₃ D) (Q₂ D) (.range (sIx D)) (ab D) (vx D 2) :=
  ⟨isFigure_ab ⟨2, rfl⟩ (Set.range_subset_iff.2 sIx_mem), isFigure_vx ⟨2, rfl⟩ (Set.range_subset_iff.2 sIx_mem), (Fintype.bijective_iff_injective_and_card _).2
    ⟨ab_mono.injective.sumElim vx_strictMono.injective fun i j => by simp [Fin.ext_iff]; omega, by simp [n₃]; omega⟩⟩

theorem vx_mem_range_vx_two_iff {a i} : vx D a i ∈ Set.range (vx D 2) ↔ a = 2 := by rw [mem_range_vx_iff]; fin_cases a <;> simp <;> omega

theorem shape_split [IsScal p O] [Algebra O B] {z : U₃ O D →ₐ[O] B} {μ} (sh : Shape μ z) (v g) :
    (((u₃ O D).map z).c v g).y = prt (.range (vx D 2)) 1 (((u₃ O D).map z).c v g).y := by
  have (m : Fin _) : ∃ a, m ∈ Set.range (vx D a) := by
    have : m.1 < 6 * D.b + 2 + 1 := m.2
    simp only [mem_range_vx_iff]; simp [Fin.exists_fin_succ]; omega
  ext i j
  obtain ⟨a, i, rfl⟩ := this i
  obtain ⟨b, j, rfl⟩ := this j
  simp only [prt, Matrix.of_apply, vx_mem_range_vx_two_iff, ite_self, one_mul, left_eq_ite_iff]
  exact fun ne => (sh.c v g a b i j).trans (if_neg fun e => ne (by rw [e]))

theorem TwistedSecondSummand.shape [IsScal p O] [Algebra O B] {y z : U₃ O D →ₐ[O] B} {μ : WildPrime D.K → ℤ} (T : TwistedSecondSummand (d₃ D) (Q₂ D) (ab D) (vx D 2) y z fun v g => epow O g (μ v))
    (loc : IsLocalHom y) (sh : Shape 0 z) : Shape μ y := by
  refine ⟨loc, ?_, fun q => by rw [← sh.parameterEqZeroIff, ← parameters_map_apply y, T.parameters_eq_of_twisted, parameters_map_apply], fun v g a b i j => ?_⟩
  · have (L : RankInduction₂.Loc D.K (n₃ D) B) (F : Flagged 1 L) {I χ} : Flagged 1 (auxiliaryLocalDatum₂ I χ L) :=
      ⟨F.w, fun v g i j o => by simp only [auxiliaryLocalDatum₂, prt, Matrix.of_apply, F.tri v g i j o, mul_zero, ite_self], fun v g i => by simp [auxiliaryLocalDatum₂, prt, F.chr]⟩
    rw [T.loc]; exact this _ sh.flag
  have e (i j) : y (((u₃ O D).c v g).y i j) = prt (.range (vx D 2)) (epow O g.1 (μ v)) (((u₃ O D).c v g).y.map z) i j := congrArg (fun L => (L.c v g).y i j) T.loc
  have o : epow O g.1 0 = (1 : B) := by simp [epow]
  simp only [e, prt, Matrix.of_apply, vx_mem_range_vx_two_iff, Matrix.map_apply, sh.c v g a b i j]
  by_cases h : a = b <;> by_cases k : b = 2 <;> simp only [h] <;> simp [k, o]

variable [IsScal p O]

variable (d Q e e') in
theorem cl_twistedSecondSummand (c : PlainUniversalRing O D J n →+* B) (χ : WildPrime D.K → D.K.G → B) : SummandTwists.IsEquationalCondition fun _ _ f h => TwistedSecondSummand d Q e e' f (fun a => h (c a)) fun v g => h (χ v g) := by
  have tw (y : Mat n (PlainUniversalRing O D J n)) (m : (y - 1) (e' 0) (e' 0) ∈ maximalIdeal _) :=
    have u : IsUnit (y (e' 0) (e' 0)) := isUnit_of_mem_nonunits_one_sub_self _ (by rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_mem_comm_iff] at m)
    cl_twist (Set.mem_range_self 0) (w := y.map c) u (u.map c)
  refine .congr (.and (cl_loc (uP O D J n).toLoc (auxiliaryLocalDatum₂ (.range e') χ ((uP O D J n).map c).toLoc)) <| .and (.all fun a => .eq ((uP O D J n).l a) (c ((uP O D J n).l a))) <|
    .and (.all fun g => tw ((uP O D J n).r g) (Pl.uP_mem' (.inr (.inr (g, e' 0, e' 0))))) <| .and (.all fun v => tw ((uP O D J n).j v).y (Pl.uP_mem' (.inl (.j v (.y (e' 0) (e' 0))))))
    (.all fun a => .eq (figureAlgHom O D d Q e a) (c (figureAlgHom O D d Q e a)))) fun C _ f h => ?_
  rw [twistedSecondSummand_iff, twistLocal_map, funext_iff]
  generalize uP O D J n = P
  rfl

theorem p_mem (E : Scal O) : (p : E.Λ) ∈ maximalIdeal E.Λ := by simpa only [map_natCast] using map_nonunit (algebraMap O E.Λ) _ IsScal.p_mem

variable (hp : (p : E.Λ) ∈ maximalIdeal E.Λ) (dv : ∀ a : E.Λ, a ≠ 0 → ∃ k, a ∣ (p : E.Λ) ^ k) (lev : D.IsLevel A.set S)
include hp dv lev

theorem Two.twist (h : Two d Q Z e e') (z : PlainUniversalRing O D J n →ₐ[O] E.Λ) (loc : IsLocalHom z) (g : Good S d (RingHom.ker z)) (fr : FreeAcross d D.K.G S (.range e') (RingHom.ker z))
    (zero : ∀ q ∈ Z, z (parameters₂ (uP O D J n) q) = 0) (sp : ∀ v g, (((uP O D J n).map z).c v g).y = prt (.range e') 1 (((uP O D J n).map z).c v g).y) (m : ℕ) (u : WildPrime D.K) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℤ, ∃ y : PlainUniversalRing O D J n →ₐ[O] E.Λ, (∀ r, (p : E.Λ) ^ m ∣ y r - z r) ∧ plainSolutionIdeal O d D.K.G S ≤ RingHom.ker y ∧
      TwistedSecondSummand d Q e e' y z fun v g => epow O g (if v = u then p ^ k * j else 0) := by
  obtain ⟨χ, γ, cont, const, tors, val⟩ := exists_char O D.K hp
  obtain ⟨a, ne, N⟩ := (cl_twistedSecondSummand d Q e e' (C.comp z.toRingHom) fun v g => if v = u then χ g else 1).newton (Std.isCNL_quotient_plainSolutionIdeal₂ ⟨h.left.ok, .inl rfl⟩) z g.mem (by
      simp only [RingHom.comp_apply, constantCoeff_C, apply_ite constantCoeff, const, map_one, ite_self]
      exact ⟨RankInduction₂.Loc.ext rfl (by simp only [auxiliaryLocalDatum₂, ite_self, one_mul]) rfl (funext₂ fun v g => El.ext (sp v g) rfl), rfl, fun _ => ⟨1, rfl⟩, fun _ => ⟨1, rfl⟩, fun _ => rfl⟩) (by
      rintro R R' f ρ o sq ⟨i, nil⟩ x rfl hx T
      refine h.step x loc hx lev g o fr sq ⟨((ρ.comp (Algebra.ofId _ _)).restrictScalars O).comp x.pt, x.pt, fun a => (congrArg R.r (hom_C ρ _)).trans (Lat.r_const _),
        (Lo.cj R x.pt).fin.imp fun M k => ⟨k.1, fun a => (congrArg (· ∈ M) (hom_C ρ (x.pt a))).mpr (k.2 a)⟩⟩ loc
        (fun a m => show ρ (C (x.pt a)) = 0 by rw [show x.pt a = 0 from g.mem m, map_zero, map_zero])
        (fun q m => (parameters_map_apply _ _ q).trans (show ρ (C (x.pt _)) = 0 by rw [zero q m, map_zero, map_zero]))
        (χ := fun v g => ρ (if v = u then χ g else 1)) ⟨by simp, fun v a b => by split <;> simp, fun v => ?_, fun v g m => by simp [tors _ g m]⟩ T
      split
      exacts [(IsCont.sum _ fun j _ => (cont j).smul (.const _)).congr fun g => (expand ρ nil _).symm, .const _])
  obtain ⟨i, hi⟩ := dv a ne
  filter_upwards [eventually_ge_atTop (i + m)] with k le j
  obtain ⟨c, hc⟩ : a * (p ^ m * p) ∣ epow O γ (p ^ k * j) - 1 :=
    (mul_dvd_mul_right hi _).trans (.trans (by rw [← pow_succ, ← pow_add]; exact pow_dvd_pow _ (by omega)) (dvd_epow O D.K γ k j))
  obtain ⟨y, ρ, x, near, mem, T⟩ := N (p ^ m * p * c) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hp))
  refine ⟨y, fun r => dvd_of_mul_right_dvd (dvd_of_mul_right_dvd (near r)), mem, (congrArg₂ (TwistedSecondSummand d Q e e' y) (funext fun a => ?_) (funext₂ fun v g => ?_)).mp T⟩
  · exact hom_C ρ _
  split
  exacts [val ρ _ (by rw [x, hc]; ring) g, by simp [epow]]

theorem twist₃ (z : U₃ O D →ₐ[O] E.Λ) (f) (γ : D.K.G) (g : Good S (d₃ D) (RingHom.ker z)) (fr : FreeAcross (d₃ D) D.K.G S (.range (vx D 2)) (RingHom.ker z))
    (sh : Shape 0 z) (ne : z f ≠ 0) (sp : Spread (((u₃ O D).map z).charpoly (d₃ D) γ)) : ∃ k : ℕ, ∀ (u : WildPrime D.K) (j : ℤ), ∃ z' : U₃ O D →ₐ[O] E.Λ,
      plainSolutionIdeal O (d₃ D) D.K.G S ≤ RingHom.ker z' ∧ Shape (fun v => if v = u then p ^ k * j else 0) z' ∧ z' f ≠ 0 ∧
      Spread (((u₃ O D).map z').charpoly (d₃ D) γ) ∧ z'.comp (leg O D (ab D)) = z.comp (leg O D (ab D)) ∧
      IsTwist (figureAux (d₃ D) (Q₂ D) (vx D 2) ((u₃ O D).map z')) (figureAux (d₃ D) (Q₂ D) (vx D 2) ((u₃ O D).map z)) := by
  have := sh.loc
  have : CharZero E.Λ := (algebraMap E.Λ E.κ).charZero
  have st : Std D (d₃ D) D.K.G := ⟨ok₃, .inl rfl⟩
  obtain ⟨m, m0, hf, hs⟩ := ((eventually_ne_atTop 0).and ((ne_open hp dv ne).and
    (spread_open hp dv (F := ((u₃ O D).map z).charpoly (d₃ D) γ) (unit_coeff ok₃ ((ok₃.units (Pl.uP_mem z)).r γ)) sp.1 sp.2))).exists
  refine (eventually_all.2 (two₃.twist hp dv lev z sh.loc g fr (fun q => (sh.parameterEqZeroIff q).2) (shape_split sh) m)).exists.imp fun k K u j => ?_
  obtain ⟨y, near, mem, T⟩ := K u j
  have loc : IsLocalHom y := (Ser.isLocalHom_iff y).2 fun i =>
    (Submodule.sub_mem_iff_left _ ((Ser.isLocalHom_iff z).1 sh.loc i)).1 (Ideal.mem_of_dvd _ ((dvd_pow_self _ m0).trans (near _)) hp)
  refine ⟨y, mem, T.shape loc sh, ne_zero_of_dvd_ne_zero ne (hf _ (near f)), hs _ (Matrix.charpoly_monic _).ne_zero
    ((Matrix.charpoly_natDegree_eq_dim _).trans (Matrix.charpoly_natDegree_eq_dim _).symm) ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => ?_), AlgHom.ext T.figureAux,
    T.isTwist ((st.plainSolutionIdeal_le y).1 mem).x ((st.plainSolutionIdeal_le z).1 g.mem).x⟩
  have (y : U₃ O D →ₐ[O] E.Λ) : ((u₃ O D).map y).charpoly (d₃ D) γ = _ := (map_charpoly (u₃ O D) y.toRingHom _).symm
  rw [Polynomial.coeff_sub, this, this, Polynomial.coeff_map, Polynomial.coeff_map]; exact near _
end ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
