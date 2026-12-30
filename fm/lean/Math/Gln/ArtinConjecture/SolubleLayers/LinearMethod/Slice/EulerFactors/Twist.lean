import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.TwistByCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps

noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceEulerFactors
open Function KuriharaNumbers IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' L'' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup] [B.Over L''.toSubgroup]
  {Λ R R' ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  {T : KuriharaLevel L} {T' : KuriharaLevel L'} {T'' : KuriharaLevel L''} {g g' : 𝔾 p} (x : BoundaryTwist B L Λ R) {η : 𝔾 p → R} (θ : Sys B L Λ) {S : Set (Place p)}

theorem cl_pow' (h : g ∈ L.toSubgroup) (n : ℕ) : cl L S (g ^ n) = cl L S g ^ n := by rw [cl_of_mem h, cl_of_mem (pow_mem h _), ← map_pow]; rfl

theorem cl_eq_of (h : g ∈ L.toSubgroup) (h' : g' ∈ L.toSubgroup) (e : cl L S (g⁻¹ * g') = 1) : cl L S g = cl L S g' := by
  rw [cl_of_mem (mul_mem (inv_mem h) h')] at e
  rw [cl_of_mem h, cl_of_mem h', ← inv_mul_eq_one, ← map_inv, ← map_mul]; exact e

theorem down_down (h : L' ≤ L) (h' : L'' ≤ L') (k : T.S ⊆ T'.S) (k' : T'.S ⊆ T''.S) (r : Rg B Λ T'') :
    Fam.down B h k (.id Λ) (Fam.down B h' k' (.id Λ) r) = Fam.down B (h'.trans h) (k.trans k') (.id Λ) r := by
  have key : ∀ γ (c : (Fam.edge B L'' T''.S).IsHom (Fam.edge B L T.S) γ), γ = (Cl.map (K := L.toSubgroup) (L := L'.toSubgroup) h k).comp (Cl.map h' k') →
      Fam.down B h k (.id Λ) (Fam.down B h' k' (.id Λ) r) = Edge.map c (.id Λ) r := by rintro _ c rfl; exact Edge.map_map _ _ _ _ c r
  refine key _ _ (DFunLike.ext _ _ ((toCl_surjective _ _).forall.2 fun ⟨g, m⟩ => ?_))
  rw [← cl_of_mem m]
  exact (Cl.map_cl _ _ m).trans ((Cl.map_cl (L := L'.toSubgroup) h k (h' m)).symm.trans (congrArg (Cl.map _ _) (Cl.map_cl h' k' m).symm))

theorem ch_comp_down_eq (h : L' ≤ L) (k : x.T.S ⊆ T'.S) (m : g ∈ L') : BoundaryTwist.ch ⟨T', x.f.comp (Fam.down B h k (.id Λ))⟩ g = x.ch g :=
  congrArg x.f ((Edge.map_algebraMap ..).trans (congrArg _ (by
    rw [Iwasawa.mapCoeff_of, Iwasawa.push_of]; exact congrArg _ (Cl.map_cl _ _ m))))

theorem twistCharacter_res (h : L' ≤ L) (m : g ∈ L') : (x.res h).ch g = x.ch g := ch_comp_down_eq x h _ m
theorem ch_raise_eq (h : x.T ≤ T) (m : g ∈ L) : (x.raise h).ch g = x.ch g := ch_comp_down_eq x le_rfl _ m

theorem coef_res (h : L' ≤ L) : (x.res h).coef = x.coef := RingHom.ext fun a =>
  congrArg x.f ((Edge.map_algebraMap ..).trans (congrArg _ (by rw [Iwasawa.mapCoeff_algebraMap, AlgHom.commutes]; rfl)))

theorem res_res (h : L' ≤ L) (h' : L'' ≤ L') : (x.res h).res h' = x.res (h'.trans h) :=
  congrArg (BoundaryTwist.mk _) (RingHom.ext fun r => congrArg x.f (down_down h h' _ _ r))

theorem lower_norm {U : KuriharaLevel L} (h : L' ≤ L) (le : U ≤ T) (r : Rg B Λ (T.res h)) :
    lower le (KuriharaNumbers.norm T h r) = KuriharaNumbers.norm U h (lower (S := U.res h) (T := T.res h) le r) :=
  (down_down le_rfl h _ _ r).trans (down_down (T' := U.res h) h le_rfl _ _ r).symm

theorem raise_res (h : L' ≤ L) (le : x.T ≤ T) : (x.raise le).res h = (x.res h).raise (T := T.res h) le :=
  congrArg (BoundaryTwist.mk _) (RingHom.ext fun r => congrArg x.f (lower_norm h le r))

theorem twistCharacter_pow (m : g ∈ L) (n : ℕ) : x.ch (g ^ n) = x.ch g ^ n := by simp only [BoundaryTwist.ch, cl_pow' m, map_pow]
theorem twistCharacter_conj (m : g ∈ L.toSubgroup) (g') : x.ch (g * g' * g⁻¹) = x.ch g' := by rw [BoundaryTwist.ch, System.cl_conj m]; rfl
theorem isUnit_twistCharacter (g) : IsUnit (x.ch g) := ((Group.isUnit _).map (Iwasawa.of Λ)).map x.iwasawaTwist

theorem iw_euler_eq_eval (w g) : x.iwasawaTwist (θ.base.euler x.T.S w g) = (θ.H w).eval₂ x.coef (x.ch g) := Polynomial.hom_eval₂ ..

theorem iw_cofactor_eq_derivative_eval (q) : x.iwasawaTwist (θ.base.cofactor x.T.S q) = -x.ch q.φ * (θ.H q.w).derivative.eval₂ x.coef (x.ch q.φ) :=
  (Polynomial.hom_eval₂ ..).trans (by rw [Polynomial.eval₂_mul, Polynomial.eval₂_neg, Polynomial.eval₂_X]; rfl)

theorem fin_pow (h : T.IsFin η) (m : g ∈ L) : ∃ k : ℕ, η g ^ p ^ k = 1 :=
  let ⟨_, k, a, b⟩ := h; ⟨k, b g m ▸ DFunLike.congr_fun a (cl L T.S g)⟩

variable (B T) in
theorem exists_unit : ∃ g : L.toSubgroup, eps p g = 1 ∧ toCl _ T.S g ∈ (Fam.edge B L T.S).D ∧ B.ellRestrict L g ≠ 1 := by
  obtain ⟨c, (hc : c ∉ B.LimitFieldOfE), -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.1 B.index_EL_eq_two
  obtain ⟨x, i, ⟨a, b⟩, n⟩ := B.exists_ell_ne (L ⊓ L.comap (MulAut.conj c).toMonoidHom (IsTopologicalGroup.continuous_conj c)) (B.place_mem 1)
  have m (g) (y : L.toSubgroup) (h : y.1 ∈ (B.place g).I) : toCl _ T.S y ∈ unitsIn (toCl L.toSubgroup T.S) (pPlaces p) :=
    Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem (B.place_mem g) ⟨y, h, rfl⟩)
  refine ⟨⟨x, a⟩ / ⟨c * x * c⁻¹, b⟩, by simp, ?_, ?_⟩ <;> rw [map_div]
  · exact div_mem (m 1 _ i) (m (1 * c⁻¹) _ (by rw [B.place_mul, Place.mem_I_smul]; simpa [mul_assoc] using i))
  · refine div_ne_one.2 fun e : B.ell x = B.ell (c * x * c⁻¹) => n ?_
    simpa [B.ell_conj, Base.sign, hc, CharZero.eq_neg_self_iff] using e

theorem exists_closed [IsLocalRing R] (f : R' →+* R) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (j : R' →+* F),
    (∀ a ∈ (⊥ : Ideal R').jacobson, j a = 0) ∧ ∀ a, j a ≠ 0 → IsUnit (f a) := by
  obtain ⟨m, hm, le⟩ := ((maximalIdeal R).comap f).exists_le_maximal Ideal.IsPrime.ne_top'
  let _ := Ideal.Quotient.field m
  have z : ∀ a ∈ m, (algebraMap _ (AlgebraicClosure (R' ⧸ m))).comp (Ideal.Quotient.mk m) a = 0 := fun a h => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  exact ⟨_, _, AlgebraicClosure.isAlgClosed _, _, fun a h => z a (Ideal.mem_sInf.1 h ⟨bot_le, hm⟩), fun a => not_imp_comm.1 fun h => z a (le h)⟩

def Cyclo (H : Polynomial Λ) : Prop := ∀ (F : Type) [Field F] [IsAlgClosed F] (j : Λ →+* F), (∀ a ∈ maximalIdeal Λ, j a = 0) →
  ∀ z, H.eval₂ j z = 0 → IsOfFinOrder z

theorem exists_moving [IsLocalRing R] : ∃ (G : Type) (_ : CommGroup G) (_ : IsMulTorsionFree G) (a : Cl L.toSubgroup x.T.S →* G),
    (∃ g : L.toSubgroup, eps p g = 1 ∧ a (toCl _ _ g) ≠ 1) ∧ ∀ g, a (cl L x.T.S g) ≠ 1 → ∀ H, Cyclo H → IsUnit (H.eval₂ x.coef (x.ch g)) := by
  obtain ⟨F, _, _, j, j0, j1⟩ := exists_closed x.f
  let y : BoundaryTwist B L Λ F := ⟨x.T, j⟩
  obtain ⟨a, ha⟩ : ∃ a : Cl L.toSubgroup x.T.S →* Fˣ ⧸ CommGroup.torsion Fˣ, ∀ g, a g = 1 ↔ IsOfFinOrder (y.iwasawaTwist (Iwasawa.of Λ g)) :=
    ⟨(QuotientGroup.mk' _).comp (y.iwasawaTwist.toMonoidHom.comp (Iwasawa.of Λ)).toHomUnits, fun _ => (QuotientGroup.eq_one_iff _).trans Units.isOfFinOrder_val.symm⟩
  obtain ⟨g, g1, g2, g3⟩ := exists_unit B x.T
  refine ⟨_, _, inferInstanceAs (IsMulTorsionFree (Fˣ ⧸ CommGroup.torsion Fˣ)), a, ⟨g, g1, fun e => ?_⟩, fun g ne H h => ?_⟩
  · obtain ⟨n, n0, e⟩ := ((ha _).1 e).exists_pow_eq_one
    refine (((Fam.edge B L x.T.S).isUnit_of_sub_mem (x := Iwasawa.of Λ (toCl _ _ g ^ n) - 1) (pow_mem g2 n) ?_ (by simp)).map j).ne_zero
      (show y.iwasawaTwist _ = 0 by rw [map_sub, map_pow, map_pow, e, map_one, sub_self])
    rw [map_pow, Base.edge_ℓ, Base.HasEll.ellOn_apply]
    exact mt (pow_eq_one_iff_left n0.ne').1 g3
  · refine (congrArg IsUnit (Polynomial.hom_eval₂ H _ x.iwasawaTwist _)).mp (j1 _ fun e => ne ((ha _).2 (h F y.coef (fun a m => j0 _ ?_) _
      ((Polynomial.hom_eval₂ H _ y.iwasawaTwist _).symm.trans e))))
    exact IsAdicComplete.le_jacobson_bot ((Fam.edge B L x.T.S).𝕀 Λ) (Ideal.mem_map_of_mem _ (Edge.algebraMap_mem_I _ m))

variable {x θ} {Q : ι → Marked p} {F : BoundaryTwist B L Λ (PowerSeries R)} {a b : ι → R}

theorem arc_iff : x.IsArc F Q a b ↔ (∃ le : x.T ≤ F.T, F.map PowerSeries.constantCoeff = x.raise le) ∧ (∀ i, (Q i).w ∈ F.T.S) ∧
    (∀ c, F.coef c = .C (x.coef c)) ∧ (∀ i, (F.ch (Q i).τ).coeff 1 = x.ch (Q i).τ * a i) ∧ ∀ i, (F.ch (Q i).φ).coeff 1 = -(x.ch (Q i).φ * b i) := by
  refine ⟨fun h => ⟨⟨h.le, congrArg (BoundaryTwist.mk _) (RingHom.ext h.const)⟩, h.mem, h.arc.alg, h.arc.tau, h.arc.phi⟩, fun ⟨⟨le, e⟩, m, c, t, f⟩ => ?_⟩
  have k := RingHom.congr_fun (eq_of_heq (BoundaryTwist.mk.inj e).2)
  exact ⟨le, m, k, fun r => (k _).trans (congrArg x.f ((Edge.map_algebraMap ..).trans (congrArg _ (congrArg _ (by simp))))), c, t, f⟩

theorem arc_comp (h : x.IsArc F Q a b) (e : κ → ι) : x.IsArc F (fun i => Q (e i)) (fun i => a (e i)) fun i => b (e i) :=
  ⟨h.le, fun _ => h.mem _, h.const, h.arc.1, h.arc.2, fun _ => h.arc.3 _, fun _ => h.arc.4 _⟩

theorem arc_res (h : x.IsArc F Q a b) (le : L' ≤ L) {Q' : ι → Marked p} {d : ι → ℕ} (deep : ∀ i, (Q i).IsDeep L) (deep' : ∀ i, (Q' i).IsDeep L')
    (conj : ∀ i, ∃ g ∈ L, Q' i = ⟨g • (Q i).w, g * (Q i).τ * g⁻¹, g * (Q i).φ ^ d i * g⁻¹⟩) : (x.res le).IsArc (F.res le) Q' a fun i => d i * b i := by
  obtain ⟨⟨l, e⟩, m, c, t, f⟩ := arc_iff.1 h
  choose g hg eq using conj
  refine arc_iff.2 ⟨⟨l, (congrArg (BoundaryTwist.res · le) e).trans (raise_res x le l)⟩, fun i => eq i ▸ F.T.level.stable _ (hg i) _ (m i),
    by rwa [coef_res, coef_res], fun i => ?_, fun i => ?_⟩
  · rw [twistCharacter_res _ le (deep' i).isTau.1.2, twistCharacter_res _ le (deep' i).isTau.1.2, eq, twistCharacter_conj _ (hg i), twistCharacter_conj _ (hg i), t]
  · have k := (deep i).isFrob.1
    rw [twistCharacter_res _ le (deep' i).isFrob.1, twistCharacter_res _ le (deep' i).isFrob.1, eq, twistCharacter_conj _ (hg i), twistCharacter_conj _ (hg i), twistCharacter_pow _ k, twistCharacter_pow _ k,
      PowerSeries.coeff_one_pow, f, show (F.ch (Q i).φ).constantCoeff = _ from (congrArg (BoundaryTwist.ch · (Q i).φ) e).trans (ch_raise_eq x l k)]
    cases d i <;> simp; ring

variable [IsAdicComplete (maximalIdeal Λ) Λ]

theorem twistCharacter_mul (h : x.T.IsFin η) (m : g ∈ L) : (x.mul η).ch g = x.ch g * η g := (BoundaryTwist.isMul h).ch g m

theorem arc_mul (h : x.IsArc F Q a b) (deep : ∀ i, (Q i).IsDeep L) (fin : x.T.IsFin η) : (x.mul η).IsArc (F.mul (PowerSeries.C ∘ η)) Q a b := by
  obtain ⟨⟨l, e⟩, m, c, t, f⟩ := arc_iff.1 h
  have fin' := (fin.mono l).map PowerSeries.C
  refine arc_iff.2 ⟨⟨l, ?_⟩, m, by rwa [BoundaryTwist.coef_mul fin, BoundaryTwist.coef_mul fin'], fun i => ?_, fun i => ?_⟩
  · rw [BoundaryTwist.mul_map fin', e]; exact (BoundaryTwist.mul_raise fin l).symm
  · rw [twistCharacter_mul fin (deep i).isTau.1.2, twistCharacter_mul fin' (deep i).isTau.1.2, comp_apply, PowerSeries.coeff_mul_C, t]; ring
  · rw [twistCharacter_mul fin (deep i).isFrob.1, twistCharacter_mul fin' (deep i).isFrob.1, comp_apply, PowerSeries.coeff_mul_C, f]; ring

variable [Fintype ι] [DecidableEq ι]

theorem poly_map (h : θ.Through x Q) (u : IsUnit (θ.val x)) (j : R →+* R') (J) : θ.poly (x.map j) Q J = j (θ.poly x Q J) := by
  rw [Sys.poly, h.kuriharaNumber_map]
  exact (Ring.inverse_mul_eq_iff_eq_mul _ _ _ (u.map j)).2 (by rw [← map_mul, Sys.poly, Ring.mul_inverse_cancel_left _ _ u]; rfl)

theorem poly_raise (h : θ.Through x Q) (le : x.T ≤ T) (n : ∀ i, (Q i).w ∉ T.S) (u : IsUnit (θ.val (x.raise le))) (J) :
    θ.poly (x.raise le) Q J = θ.poly x Q J := by
  rw [Sys.poly, Ring.inverse_mul_eq_iff_eq_mul _ _ _ u, h.kuriharaNumber_raise le n]
  rw [h.norm.val_raise le] at u ⊢
  rw [mul_assoc, Sys.poly, Ring.mul_inverse_cancel_left _ _ (isUnit_of_mul_isUnit_right u)]

end ArtinSoluble.L.SliceTheory.SliceEulerFactors
