import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.QuarterRotation
import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.ReesTheorem
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.FarCycleOverGraph

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Limit FormsAsCovers.Graph Filter Topology NumberField Module MeasureTheory
open Tube (Stays duration coords view position)
open Bars (Whole Long)
open scoped Matrix
variable {n : ℕ} {c : Chain n}

theorem stays_int (s : Stays c) (U : GL (Fin n) ℤ) :
    Stays (Matrix.GeneralLinearGroup.map (Int.castRingHom 𝔸) U • c) ∧ duration c ≤ duration (Matrix.GeneralLinearGroup.map (Int.castRingHom 𝔸) U • c) := by
  obtain ⟨g, k, eg, e⟩ : ∃ g k, g.1 = U.1.map Int.cast ∧ Matrix.GeneralLinearGroup.map (Int.castRingHom 𝔸) U = Chain.join g k :=
    ⟨Matrix.GeneralLinearGroup.map (Int.castRingHom _) U, Matrix.GeneralLinearGroup.map (Int.castRingHom _) U, rfl, Units.ext rfl⟩
  have cast (v) : WithLp.toLp 2 (g.1 *ᵥ Tube.ι v) = Tube.ι (U.1 *ᵥ v) := by ext; simp [eg, Tube.ι, Matrix.mulVec, dotProduct]
  have key {t} (m : t + c.G ((Chain.join g k)⁻¹ • origin n) ∈ Tube.stay c (Tube.grid n)) : t ∈ Tube.stay (Chain.join g k • c) (Tube.grid n) :=
    ⟨(mem_times_smul ..).2 m.1, AddSubgroup.ext fun u => by
      obtain ⟨u, rfl⟩ : ∃ v : Euc (Fin n), WithLp.toLp 2 (g.1 *ᵥ v) = u := ⟨WithLp.toLp 2 (g⁻¹.1 *ᵥ u), by simp⟩
      rw [Tube.points_smul, m.2]
      refine ⟨fun ⟨v, e⟩ => ⟨_, e ▸ (cast v).symm⟩, fun ⟨v, e⟩ => ?_⟩
      obtain ⟨v, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 U.isUnit v
      exact ⟨v, WithLp.ofLp_injective 2 (Matrix.mulVec_injective_of_isUnit g.isUnit (WithLp.toLp_injective 2 ((cast v).trans e)))⟩⟩
  have s' : Stays (Chain.join g k • c) := s.2.elim fun t m => ⟨by simp [s.1], t - c.G ((Chain.join g k)⁻¹ • origin n), key (by rwa [sub_add_cancel])⟩
  rw [e]
  simp only [s.stay_eq, s'.stay_eq, Set.add_mem_Ico_iff_left] at key
  have := (Set.Ico_subset_Ico_iff (sub_lt_sub_right (sub_pos.1 s.duration_pos) _)).1 @key
  exact ⟨s', by unfold duration; linarith⟩

theorem exists_basis (F : Type) [Field F] [NumberField F] [IsGauss F] : ∃ (i : 𝓞 F) (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)),
    finrank ℚ F ≤ 2 ∧ ∀ a, (ω a = 1 ∨ ω a = i) ∧ i * ω a = (a.rev - a : ℤ) • ω a.rev := by
  obtain h | h := IsGauss.out F
  · have e := Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapRingEquiv (.ofBijective _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h)))
    rw [h]; exact ⟨0, (Basis.singleton _ ℤ).map e.toAddEquiv.toIntLinearEquiv, by simp⟩
  have z := IsCyclotomicExtension.zeta_spec 4 ℚ F
  have sq := (z.toInteger_isPrimitiveRoot.pow (a := 2) (b := 2) (by simp) rfl).eq_neg_one_of_two_right
  rw [show finrank ℚ F = 2 from IsCyclotomicExtension.Rat.finrank 4 F]
  exact ⟨z.toInteger, z.integralPowerBasis.basis.reindex (finCongr (z.integralPowerBasis_dim.trans (by decide))), by simp [← pow_two, sq]⟩

variable [HasField n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (n) in
structure Square extends Mates n where
  mat : GL (Fin n) ℚ
  block (i j : Fin n) : ((restrictionIndexEquiv n).symm i).1 ≠ ((restrictionIndexEquiv n).symm j).1 → mat.1 i j = 0
  mate (k : Fin (frank n)) (a : Fin (fdeg n)) : σ (restrictionIndexEquiv n (k, a)) = restrictionIndexEquiv n (k, a.rev)
  two : fdeg n ≤ 2
  root : Fld n
  conj : toMates.turn * (ratGL mat).1 = (ratGL mat).1 * multIn n 𝔸 root
  span : Submodule.span ℚ {1, root} = ⊤
  int : ∃ U : GL (Fin n) ℤ, ratGL ((coords n).mat⁻¹ * mat⁻¹) = Matrix.GeneralLinearGroup.map (Int.castRingHom 𝔸) U

omit [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem val_restrictionIndexEquiv (k a) : (restrictionIndexEquiv n (k, a)).1 = a + fdeg n * k := by simp [restrictionIndexEquiv]

instance : Nonempty (Square n) := by
  obtain ⟨i, ω, two, h⟩ : ∃ (i : 𝓞 (Fld n)) (ω : Basis (Fin (fdeg n)) ℤ _), fdeg n ≤ 2 ∧ _ := exists_basis (Fld n)
  obtain ⟨w, ew, rw⟩ : ∃ w : Basis (Fin (fdeg n)) ℚ (Fld n), (∀ a, w a = ω a) ∧ ∀ (x : 𝓞 (Fld n)) a, w.repr x a = ω.repr x a :=
    ⟨ω.localizationLocalization ℚ (nonZeroDivisors ℤ) _, by simp, by simp⟩
  let b := (Pi.basis fun _ : Fin (frank n) => w).reindex ((Equiv.sigmaEquivProd _ _).trans (restrictionIndexEquiv n))
  obtain ⟨m, em⟩ : ∃ m : GL (Fin n) ℚ, ∀ x k a, (m.1 *ᵥ restrictionCoordinates n x) (restrictionIndexEquiv n (k, a)) = w.repr (x k) a :=
    ⟨⟨_, _, b.toMatrix_mul_toMatrix_flip (restrictionBasis n), (restrictionBasis n).toMatrix_mul_toMatrix_flip b⟩, fun x k a => by
      rw [restrictionCoordinates, Basis.equivFun_apply, Basis.toMatrix_mulVec_repr]; simp [b]⟩
  let M : Mates n := ⟨fun j => restrictionIndexEquiv n (((restrictionIndexEquiv n).symm j).map id Fin.rev), by simp [Prod.map], (restrictionIndexEquiv n).surjective.forall.2 fun ⟨k, a⟩ => by simp [val_restrictionIndexEquiv]; omega, by
    simp only [(restrictionIndexEquiv n).surjective.forall, Prod.forall]; simp [Fin.ext_iff]
    exact two.lt_or_eq.imp (by omega) (by omega)⟩
  have mate (k a) : M.σ (restrictionIndexEquiv n (k, a)) = restrictionIndexEquiv n (k, a.rev) := by simp [M]
  refine ⟨M, m, (restrictionIndexEquiv n).surjective.forall₂.2 fun p q ne => ?_, mate, two, i, ?_, top_unique (w.span_eq.ge.trans (Submodule.span_mono ?_)), ?_⟩
  · have := em (restrictionBasis n (restrictionIndexEquiv n q)) p.1 p.2
    rw [restrictionCoordinates_restrictionBasis] at this; simp_all
  · have turn (x a) : w.repr (i * x) a = (a - a.rev : ℤ) * w.repr x a.rev := LinearMap.congr_fun (w.ext (f₁ := w.coord a ∘ₗ .mulLeft ℚ i.val) (f₂ := ((a - a.rev : ℤ) : ℚ) • w.coord a.rev) fun b => by
      change w.repr (i * w b) a = _ * w.repr (w b) _
      rw [ew, show (i * ω b : Fld n) = (i * ω b : 𝓞 (Fld n)) from rfl, rw, rw, (h b).2, map_zsmul]
      by_cases e : b = a.rev <;> simp [e, Fin.rev_eq_iff, -Fin.val_rev]) x
    suffices ∀ x, (M.turn * (ratGL m).1) *ᵥ rat (restrictionCoordinates n x) = ((ratGL m).1 * multIn n 𝔸 i) *ᵥ rat (restrictionCoordinates n x) from Matrix.ext_of_mulVec_single fun j => by
      convert this (restrictionBasis n j) using 2 <;> ext1 <;> simp [Pi.single_apply]
    have mul (t) : multIn n 𝔸 i *ᵥ rat t = rat (mult n i *ᵥ t) := funext fun j => by
      simp only [Matrix.mulVec, dotProduct, rat_apply, multIn_apply, map_sum, map_mul]
    refine fun x => funext ((restrictionIndexEquiv n).surjective.forall.2 fun ⟨k, a⟩ => ?_)
    simp only [← Matrix.mulVec_mulVec, mul, rationalGL_mulVec, mult_restrictionCoordinates, M.turn_mulVec, mate, rat_apply, em, Pi.smul_apply, smul_eq_mul, turn, map_mul, map_intCast, val_restrictionIndexEquiv]
    simp
  · rintro _ ⟨a, rfl⟩; obtain e | e := (h a).1 <;> simp [ew, e]
  let K : (Fin n → ℤ) ≃ₗ[ℤ] Fin n → ℤ := (coords n).vec.symm.toIntLinearEquiv.trans ((Pi.basis fun _ : Fin (frank n) => ω).reindex ((Equiv.sigmaEquivProd _ _).trans (restrictionIndexEquiv n))).equivFun
  obtain ⟨U, u⟩ : IsUnit (LinearMap.toMatrix' K.1) := Matrix.mulVec_surjective_iff_isUnit.1 fun v => ⟨K.symm v, by simp⟩
  have key (v : Fin n → ℤ) (j) : ((m * (coords n).mat).1 *ᵥ (v ·)) j = (U.1 *ᵥ v) j := by
    obtain ⟨v, rfl⟩ := (coords n).vec.surjective v
    obtain ⟨⟨k, a⟩, rfl⟩ := (restrictionIndexEquiv n).surjective j
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, (coords n).mat_vec, em, rw, u, LinearMap.toMatrix'_mulVec]; simp [K]
  refine ⟨U⁻¹, ?_⟩
  rw [← mul_inv_rev, map_inv, map_inv, inv_inj]
  exact Matrix.GeneralLinearGroup.ext fun j k => (congrArg (algebraMap ℚ 𝔸) (by simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using key (Pi.single k 1) j)).trans (map_intCast _ (U.1 j k))

variable (n) in
def squares : Square n := Classical.arbitrary _

namespace Square
variable (Q : Square n) {h : GL (Fin n) 𝔸}
omit [IsGauss (Fld n)]

theorem stable (f : c.IsFixed) (ball : ∀ s, Blocks.IsBall (ratGL Q.mat • c).fwd.1 s) : Q.Stable (ratGL Q.mat • c) := fun s x m => by
  have e := (Units.eq_mul_inv_iff_mul_eq _).2 Q.conj
  obtain z | z := eq_or_ne Q.root 0
  · simp [e, z]
  obtain k | k := Q.kind
  · convert zero_mem ((ratGL Q.mat • c).fwd.stab s); ext1; simp [Mates.turn_mulVec, k]
  replace e : Q.turn = (ratGL Q.mat * multGL n (.mk0 _ z) * (ratGL Q.mat)⁻¹).1 := by rw [e, Units.val_mul, Units.val_mul, val_multGL]; rfl
  exact e ▸ turn_mem (fun φ => by simp only [smul_val, mul_smul, inv_smul_smul, f _ _]) (e ▸ Q.turn_sq k) ball m

theorem linear (comm : Commute h.1 Q.turn) : (ratGL Q.mat)⁻¹ * h * ratGL Q.mat ∈ linearGL n := by
  refine mem_linearIn.2 fun a => Commute.eq ?_
  have s : SemiconjBy (ratGL Q.mat).1 (multIn n 𝔸 Q.root) Q.turn := Q.conj.symm
  have m : a ∈ Submodule.span ℚ {1, Q.root} := Q.span.ge Submodule.mem_top
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 m
  rw [map_add, map_smul, map_smul, map_one]
  exact ((Commute.one_right _).smul_right x).add_right (Commute.smul_right ((s.units_inv_symm_left.mul_left comm).mul_left s) y)

end Square

omit [IsGauss (Fld n)] in
theorem isFinite_of_smul {g : GL (Fin n) 𝔸} (h : IsFinite (g • c)) : IsFinite c := by
  rw [show g • c = view c (g⁻¹ * (ratGL (coords n).mat)⁻¹) by simp [view]] at h
  simpa [IsFinite, Tube.view_mirror_z, (absDet_pos g).ne'] using h

variable (P : Type) [PairPlaces n P] [NeZero n]

theorem bar_le_flat (Q : Square n) {h : GL (Fin n) 𝔸} {τ : P → ℝ} {I : Set ℝ} (two : 2 ≤ frank n) (whole : ∀ᶠ p in almost P, Whole (pair p).chain) (lin : h ∈ linearGL n)
    (flat : FlatOn {p | IsFinite (pair p).chain} τ) (zτ : ∀ p, 0 ≤ τ p) (op : IsOpen I) (le : ∀ σ ∈ I, ∀ p, graph (pair p).det σ ≤ τ p) :
    ∀ᶠ p in almost P, ∀ g ∈ interior {g | Q.Near g} ∩ {g | position (h⁻¹ * up g) ∈ I}, ((ratGL Q.mat * h) • (pair p).chain).z = 0 →
      Tri ((ratGL Q.mat * h) • (pair p).chain) g → ∀ ρ, Bar ((up g)⁻¹ • (ratGL Q.mat * h) • (pair p).chain) ρ → ρ ≤ τ p := by
  obtain ⟨r, er⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : frank n ≠ 0)
  have cont : Continuous fun g : GL (Fin n) ℝ => position (h⁻¹ * up g) := ((continuous_absDet.comp (by fun_prop)).log fun _ => (absDet_pos _).ne').neg
  set Ω := interior {g | Q.Near g} ∩ {g | position (h⁻¹ * up g) ∈ I}
  have near (g) (m : g ∈ Ω) := And.intro (interior_subset m.1 : g ∈ {g | Q.Near g}) (le _ m.2)
  have stable {p : P} {g} (t : Tri ((ratGL Q.mat * h) • (pair p).chain) g) : Q.Stable ((ratGL Q.mat * h) • (pair p).chain) := by
    rw [mul_smul] at t ⊢
    exact Q.stable ((pair p).fixed.smul lin) fun s => by simpa using isBall_smul (t.ball s) (up g)
  have two' := Q.two
  have F : Family (fun p : P => (ratGL Q.mat * h) • (pair p).chain) _ τ (fun k => restrictionIndexEquiv n (k.cast er.symm, 0)) (fun k => restrictionIndexEquiv n (k.cast er.symm, .rev 0)) Ω :=
    { hasUnits := .smul ⟨(PairPlaces.chains P).unit, (PairPlaces.chains P).bound⟩ _
      first := by simp [Fin.le_def, val_restrictionIndexEquiv]
      whole := whole.mono fun p w g => ⟨(w.smul _).smul g, isFinite_of_smul ∘ isFinite_of_smul⟩
      flat
      nonneg := zτ
      affine u m := by
        obtain ⟨φ, e⟩ := PairPlaces.exists_exponent m
        obtain ⟨W, f, l⟩ := (PairPlaces.dets P).exists_flat_le φ.2
        simp only [Pair.isFinite_det] at f l
        exact ⟨(ratGL Q.mat * h) • φ.1, W, f, fun p m => by rw [smul_val, inv_smul_smul]; simpa [e, Pair.val] using l p m⟩
      paired g m p t := by
        refine (stable t).paired (near g m).1 t ?_ ?_ <;> refine (restrictionIndexEquiv n).surjective.forall.2 fun ⟨k, a⟩ l => ⟨k.cast er, ?_⟩ <;>
          simp [Q.mate, Fin.le_def, val_restrictionIndexEquiv] at l <;> simp [Fin.ext_iff] <;> omega
      deep := (duration_le_order (P := P)).mono fun p B z g m t ρ bar => by
        have e : ∀ c : Chain n, 0 < c.zp 2 → c.zp 2 = c.anomaly 2 := fun c z => max_eq_left (by simpa [zp] using z : 0 < c.anomaly 2).le
        replace e := e _ z
        rw [e] at z ⊢
        obtain l | l := le_or_gt ρ (3 * ((ratGL Q.mat * h) • (pair p).chain).anomaly 2)
        · linarith [zτ p]
        obtain ⟨T, comm, det, s, long⟩ := (stable t).exists_tube (near g m).1 t z bar l
        obtain ⟨U, eU⟩ := Q.int
        replace s := stays_int s U
        have v : Matrix.GeneralLinearGroup.map (Int.castRingHom 𝔸) U • T⁻¹ • (ratGL Q.mat * h) • (pair p).chain = seen p ⟨_, mul_mem (inv_mem lin) (Q.linear comm)⟩ := by
          simp only [← eU, seen, view, smul_smul, map_mul, map_inv]; congr 1; group
        rw [v] at s
        have := (B _ s.1).trans (le_of_eq_of_le (by simp [Graph.order, position, det]) ((near g m).2 p))
        linarith [s.2] }
  exact F.le (by omega) (by omega) (isOpen_interior.inter (op.preimage cont))

end FormsAsCovers.Boundary.Lower
