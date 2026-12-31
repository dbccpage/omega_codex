import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreePointsSmooth
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.GoodLocus.FreenessDescent
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.GoodLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function Topology
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J R R' κ : Type} [Fintype J] {d : Exp J n} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} [CommRing R] [CommRing R'] [Field κ]

def toF (𝔭 : Ideal R) : R →+* FractionRing (R ⧸ 𝔭) := (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)
theorem toF_eq_zero_iff (𝔭 : Ideal R) (a) : toF 𝔭 a = 0 ↔ a ∈ 𝔭 := (IsFractionRing.to_map_eq_zero_iff (x := Ideal.Quotient.mk 𝔭 a)).trans Ideal.Quotient.eq_zero_iff_mem
theorem atP_eq_map_toF (𝔭 : Ideal (PlainUniversalRing O D J n)) : atP 𝔭 = (uP O D J n).map (toF 𝔭) := rfl
theorem charpoly_map (P : Pl D J n R) (f : R →+* R') (g) : (P.map f).charpoly d g = (P.charpoly d g).map f := (TwistedMatrixFreeness.map_charpoly P.t P.l f (P.r g)).symm

open Polynomial in
theorem exists_disc {F : R[X]} (m : F.Monic) : ∃ u, ∀ {κ : Type} [Field κ] (f : R →+* κ), (F.map f).Separable ↔ f u ≠ 0 := ⟨F.resultant F.derivative, fun f => by
  obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := f) (p := F.derivative))
  rw [← resultant_map_map, e, resultant_add_right_deg _ _ _ _ _ le_rfl, ← m.natDegree_map f, (m.map f).coeff_natDegree, one_pow, one_mul, ← isUnit_iff_ne_zero,
    isUnit_resultant_iff_isCoprime (m.map f), Separable, derivative_map]⟩

theorem conds_open [Algebra O R] (P : Pl D J n R) {𝔭 : Ideal R} [q : 𝔭.IsPrime] {w : R} (hw : w ∉ 𝔭) (ch : (p : R) ∉ 𝔭) (sp : SpansAt (fun g : D.Γ => P.r g) ⊤ 𝔭)
    (sep : ∀ v ∈ S.primes, ¬ Wild v → ((P.map (toF 𝔭)).charpoly d (frob v)).Separable) (av : P.Avoids O 1 𝔭) :
    ∃ u ∉ 𝔭, ∀ 𝔮 : Ideal R, 𝔮.IsPrime → u ∉ 𝔮 → w ∉ 𝔮 ∧ (p : R) ∉ 𝔮 ∧ SpansAt (fun g : D.Γ => P.r g) ⊤ 𝔮 ∧
      (∀ v ∈ S.primes, ¬ Wild v → ((P.map (toF 𝔮)).charpoly d (frob v)).Separable) ∧ P.Avoids O 1 𝔮 := by
  have : Finite (WildPrime D.K) := .of_injective (fun v => (⟨v.1, Wild.mem v.2 _⟩ : S.primes)) fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have ev {u : R} (h : u ∉ 𝔭) : ∀ᶠ x in 𝓝 (⟨𝔭, q⟩ : PrimeSpectrum R), u ∉ x.1 := (PrimeSpectrum.basicOpen u).2.mem_nhds h
  have back {Φ : Ideal R → Prop} (h : ∀ᶠ x in 𝓝 (⟨𝔭, q⟩ : PrimeSpectrum R), Φ x.1) : ∃ u ∉ 𝔭, ∀ 𝔮 : Ideal R, 𝔮.IsPrime → u ∉ 𝔮 → Φ 𝔮 := by
    obtain ⟨_, ⟨u, rfl⟩, a, b⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.1 h
    exact ⟨u, a, fun 𝔮 q n => @b ⟨𝔮, q⟩ n⟩
  obtain ⟨u, u0, su⟩ := exists_denom (toF 𝔭) ((spansAt_iff (toF 𝔭) (toF_eq_zero_iff 𝔭) _).1 sp)
  refine back ((ev hw).and ((ev ch).and (.and ((ev (mt (toF_eq_zero_iff 𝔭 u).2 u0)).mono fun x n => ⟨u, n, fun m _ => Submodule.mem_sup_left (su m)⟩)
    (.and (S.primes.eventually_all.2 fun v m => eventually_all.2 fun t => ?_) ?_))))
  · obtain ⟨u, h⟩ := exists_disc (F := P.charpoly d (frob v)) (Matrix.charpoly_monic _)
    simp only [charpoly_map] at sep ⊢
    exact (ev (mt (toF_eq_zero_iff 𝔭 u).2 ((h (toF 𝔭)).1 (sep v m t)))).mono fun x n => (h (toF x.1)).2 (mt (toF_eq_zero_iff _ u).1 n)
  · simp only [Par.Avoids, Pairwise, eventually_all]
    exact fun v i k ne => let ⟨g, h⟩ := av v ne; (ev h).mono fun x n => ⟨g, n⟩

theorem isOpen {𝔭 : Ideal (PlainUniversalRing O D J n)} (ok : d.Ok) (b : IsBig d A 𝔭) (l : ∃ S : A.Level, plainSolutionIdeal O d D.K.G S.1 ≤ 𝔭) (char : (p : PlainUniversalRing O D J n) ∉ 𝔭)
    (av : (uP O D J n).Avoids O 1 𝔭) : ∀ᶠ S in far A, ∃ u ∉ 𝔭, ∀ 𝔮 : Ideal _, 𝔮.IsPrime → plainSolutionIdeal O d D.K.G S ≤ 𝔮 → u ∉ 𝔮 → Good S d 𝔮 := by
  have h : Std D d D.K.G := ⟨ok, .inl rfl⟩
  have := b.prime
  obtain ⟨T, l⟩ := l
  filter_upwards [b.free h T.2 l fun _ => char, far_ge T.2, far_isLevel] with S fr le lev
  obtain ⟨w, hw, fr⟩ := FreeAt.isOpen h lev.1 b ((h.anti le).trans l) (fun _ => char) fr
  obtain ⟨u, hu, c⟩ := conds_open (S := S) (d := d) (uP O D J n) hw char b.spans
    (fun v m t => by rw [← atP_eq_map_toF]; exact b.sep v ((lev.1.mem _ (S.mem_primes.1 m)).resolve_left t)) av
  refine ⟨u, hu, fun 𝔮 q m n => ?_⟩
  obtain ⟨a, b, c, s, v⟩ := c 𝔮 q n
  rw [← atP_eq_map_toF] at s
  exact ⟨q, m, b, c, s, fr 𝔮 q m a, v⟩

theorem charpoly_dvd (h : IsFigure d Q Z e) (P : Pl D J n R) (z : ∀ q ∈ Z, parameters₂ P q = 0) (g) : (figureAux d Q e P).charpoly 0 g ∣ P.charpoly d g := by
  have a : (figureAux d Q e P).charpoly 0 g = ((figureMatrix d ∅ id (parameters₂ P) (P.r g)).submatrix e e).charpoly := by
    rw [Pl.charpoly, show ∀ l y, scale (0 : Exp Empty k) (R := R) l y = y from fun _ _ => by ext; simp [scale]]
    exact h.charpoly_eq (τ := parameters₂ P) (P.r g)
  have o {q i j} (m : q ∈ Z) (l : 0 < ex d q i j) : figureMatrix d ∅ id (parameters₂ P) (P.r g) i j = 0 :=
    mul_eq_zero_of_left (Finset.prod_eq_zero (i := q) (by simp) (by rw [z q m]; exact zero_pow l.ne')) _
  rw [a, Pl.charpoly, ← figureMatrix_empty, ← parameters₂]
  generalize figureMatrix d ∅ id (parameters₂ P) (P.r g) = M at o
  have b : (M.submatrix e e).charpoly = (M.charmatrix.toSquareBlockProp fun j => ∃ i, e i = j).det := by
    rw [← Matrix.det_submatrix_equiv_self (m := {j // ∃ i, e i = j}) (Equiv.ofInjective e h.inj)]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    show _ = M.charmatrix (e i) (e j)
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, h.inj.eq_iff]
  rw [b]
  obtain s | ⟨q, m, -, c | c⟩ := h.cut
  · exact ⟨_, Matrix.twoBlockTriangular_det _ _ fun i n => (n (s i)).elim⟩
  · exact ⟨_, Matrix.twoBlockTriangular_det' _ _ (by rintro _ ⟨i, rfl⟩ j n; rw [Matrix.charmatrix_apply_ne _ _ _ fun h => n ⟨i, h⟩, o m (c i j n)]; simp)⟩
  · exact ⟨_, Matrix.twoBlockTriangular_det _ _ (by rintro j n _ ⟨i, rfl⟩; rw [Matrix.charmatrix_apply_ne _ _ _ fun h => n ⟨i, h.symm⟩, o m (c i j n)]; simp)⟩

theorem exists_onto (h : IsFigure d Q Z e) (P : Pl D J n κ) (z : ∀ q, parameters₂ P q = 0 ↔ q ∈ Z) : ∃ F : Mat n κ →ₗ[κ] Mat k κ, Surjective F ∧
    (∀ x y, F (P.mul d x y) = (figureAux d Q e P).mul 0 (F x) (F y)) ∧ ∀ g, F (P.r g) = (figureAux d Q e P).r g := by
  have ne (i j : Fin (k + 1)) : mon d Qᶜ (parameters₂ P) (e i) (e j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q m o =>
    (pow_eq_zero_iff'.1 o).2 (h.unit q ((z q).1 (pow_eq_zero_iff'.1 o).1) (by simpa using m) i j)
  have om (t : Fin k → κ) (l : Empty → κ) (x y : Mat k κ) : triangularAlgebraMul t x y = scaledMul 0 t l x y := by ext; simp [triangularAlgebraMul, scaledMul]
  refine ⟨⟨⟨figureMatrix d Q e (parameters₂ P), fun _ _ => Matrix.ext fun _ _ => mul_add _ _ _⟩, fun _ _ => Matrix.ext fun _ _ => mul_left_comm _ _ _⟩,
    fun y => ⟨.of fun i j => (mon d Qᶜ (parameters₂ P) i j)⁻¹ * y (e.invFun i) (e.invFun j), Matrix.ext fun i j => (mul_inv_cancel_left₀ (ne i j) _).trans ?_⟩,
    fun x y => (h.mul (t := P.t) (l := P.l) (fun q => (z q).2) x y).trans (om ..), fun _ => rfl⟩
  rw [leftInverse_invFun h.inj i, leftInverse_invFun h.inj j]

theorem separable_and_free_of_figure (h : IsFigure d Q Z e) (P : Pl D J n R) (P' : Pl D Empty k R') (f : R' →+* R) (ef : P'.map f = figureAux d Q e P) (𝔭 : Ideal R) (𝔮 : Ideal R') (eq : 𝔮 = 𝔭.comap f)
    [𝔭.IsPrime] [𝔮.IsPrime] [IsCNL (R ⧸ 𝔭)] [IsCNL (R' ⧸ 𝔮)] [IsLocalRing R] (lf : IsLocalHom f) (hp : ¬ IsUnit (p : R)) (ch : (p : R) ∉ 𝔭)
    (z : ∀ q, parameters₂ P q ∈ 𝔭 ↔ q ∈ Z) (pl : IsPlainSolution d D.K.G (R ⧸ 𝔭) S (P.map (Ideal.Quotient.mk 𝔭))) (sp : SpansAt (fun g : D.Γ => P.r g) ⊤ 𝔭)
    (fr : (P.map (toF 𝔭)).Free d D.K.G (R ⧸ 𝔭) S .univ) : SpansAt (fun g : D.Γ => P'.r g) ⊤ 𝔮 ∧
      (∀ g, ((P.map (toF 𝔭)).charpoly d g).Separable → ((P'.map (toF 𝔮)).charpoly 0 g).Separable) ∧ (P'.map (toF 𝔮)).Free 0 D.K.G (R' ⧸ 𝔮) S .univ := by
  have lm := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
  obtain ⟨φ, inj, eφ⟩ : ∃ φ : R' ⧸ 𝔮 →+* R ⧸ 𝔭, Injective φ ∧ ∀ a, φ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) :=
    ⟨Ideal.quotientMap 𝔭 f eq.le, Ideal.quotientMap_injective' eq.ge, fun _ => rfl⟩
  have : IsLocalHom φ := ⟨Ideal.Quotient.mk_surjective.forall.2 fun a u => (lf.1 a (lm.1 _ (eφ a ▸ u))).map _⟩
  obtain ⟨ι, c⟩ : ∃ ι : FractionRing (R' ⧸ 𝔮) →+* FractionRing (R ⧸ 𝔭), ∀ a, ι (algebraMap _ _ a) = algebraMap _ _ (φ a) := ⟨IsFractionRing.map inj, IsLocalization.map_eq _⟩
  have e1 : P'.map ((toF 𝔭).comp f) = figureAux d Q e (P.map (toF 𝔭)) := by rw [← figure_map, ← ef]; rfl
  have e2 : (P'.map (toF 𝔮)).map ι = figureAux d Q e (P.map (toF 𝔭)) := .trans (congrArg P'.map (funext fun a => (c _).trans (congrArg _ (eφ a)))) e1
  have z (q : Fin n ⊕ J) : parameters₂ (P.map (toF 𝔭)) q = 0 ↔ q ∈ Z := by rw [← z, ← toF_eq_zero_iff]; cases q <;> rfl
  have sp : Submodule.span (FractionRing (R ⧸ 𝔭)) (.range fun g : D.Γ => (P.map (toF 𝔭)).r g) = ⊤ := (spansAt_iff (toF 𝔭) (toF_eq_zero_iff 𝔭) _).1 sp
  have inv (g : 𝔾 p) (m : g ∈ D.K.G) : (P.map (toF 𝔭)).mul d ((P.map (toF 𝔭)).r g) ((P.map (toF 𝔭)).r g⁻¹) = 1 := by
    have := congrArg (Matrix.map · (algebraMap (R ⧸ 𝔭) (FractionRing (R ⧸ 𝔭)))) ((pl.mul_K le_rfl ⟨g, m⟩ ⟨g, m⟩⁻¹).symm.trans (pl.junk _ (by simp)))
    exact ((map_scaledMul (algebraMap (R ⧸ 𝔭) (FractionRing (R ⧸ 𝔭)))).symm.trans this).trans (Matrix.map_one _ (map_zero _) (map_one _))
  generalize P.map (toF 𝔭) = X at *
  obtain ⟨F, o, mul, Fr⟩ := exists_onto h X z
  have hp : ¬ IsUnit (p : R ⧸ 𝔭) := fun u => hp (lm.1 p u)
  refine ⟨(spansAt_iff ((toF 𝔭).comp f) (fun a => by rw [eq]; exact toF_eq_zero_iff 𝔭 (f a)) _).2 ?_, fun g s => (Polynomial.separable_map ι).1 ?sep,
    free_descend (fun u => hp (by simpa using u.map φ)) φ ι c ?fre⟩
  · have := congrArg (Submodule.map F) sp
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.2 o] at this
    simp only [comp_def, Fr, ← e1] at this; exact this
  case sep => (first | rw [← charpoly_map, e2] | erw [← charpoly_map, e2]); exact s.of_dvd (charpoly_dvd h X (fun q => (z q).2) g)
  case fre => (first | rw [e2] | erw [e2]); exact free_quot hp (by simpa using mt (toF_eq_zero_iff 𝔭 p).1 ch) F o mul Fr h.ok inv sp fr

theorem good_comap_figureAlgHom {𝔭 : Ideal (PlainUniversalRing O D J n)} (g : Good S d 𝔭) (h : IsFigure d Q Z e) (z : ∀ q, parameters₂ (uP O D J n) q ∈ 𝔭 ↔ q ∈ Z) : Good S 0 (𝔭.comap (figureAlgHom O D d Q e)) := by
  have st : Std D d D.K.G := ⟨h.ok, .inl rfl⟩
  have q := g.prime
  have m := h.plainSolutionIdeal_le g.mem (fun q => (z q).2) (.inl rfl)
  have ef : (uP O D Empty k).map (figureAlgHom O D d Q e) = figureAux d Q e (uP O D J n) := h.map_eq (.id O (PlainUniversalRing O D J n))
  generalize figureAlgHom O D d Q e = f at *
  have := Smo.isCNL_quotient_of_le st q g.mem
  have := Smo.isCNL_quotient_of_le (⟨⟨nofun, nofun, nofun⟩, .inl rfl⟩ : Std D (0 : Exp Empty k) D.K.G) inferInstance m
  have : IsLocalHom (Ideal.Quotient.mkₐ O 𝔭) := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective).1⟩
  obtain ⟨a, b, c⟩ := separable_and_free_of_figure h (uP O D J n) (uP O D Empty k) f.toRingHom ef 𝔭 (𝔭.comap f) rfl ⟨fun a u => IsUnit.of_map f a u⟩
    (fun u => IsScal.p_mem (O := O) (by simpa using u.map (Ser.const O))) g.char z
    ((st.plainSolutionIdeal_le (Ideal.Quotient.mkₐ O 𝔭)).1 (g.mem.trans (Ideal.Quotient.mkₐ_ker O 𝔭).ge)) g.spans (by rw [← atP_eq_map_toF]; exact g.free)
  simp only [← atP_eq_map_toF] at b c
  refine ⟨inferInstance, m, by simpa using g.char, a, fun v m w => b _ (g.sep v m w), c, fun v i j ne => (g.avoids v (h.inj.ne ne)).imp fun g x => ?_⟩
  have δ (i : Fin (k + 1)) : f ((uP O D Empty k).δ v g i) = (uP O D J n).δ v g (e i) := congrArg (fun P : Pl D Empty k _ => P.δ v g i) ef
  rwa [Ideal.mem_comap, map_sub, map_mul, epow, f.commutes, δ, δ]

end ArtinAllFields.EF.LocalAtP.TripodSolutions.GoodLocus
