import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
noncomputable section
open scoped NumberField
namespace ArtinSoluble.Z
open Filter Topology
open AutomorphicRepresentationsGL (Hecke)
open C.Zeta (pl grp)
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {ι : ℂ →+* ℂ_[p]} {j : PadicAlgCl p ≃+* ℂ}
  {η η' : Hecke K} {χ ψ : GQ → ℂ_[p]} {v : QPlace} {φ : GQ} {a : (K →+* ℂ) → ℤ}

namespace PadicHeckeCharacter
section
variable {A : Type} [NormedField A] {G G₁ : Subgroup GQ} {S : Set QPlace} {χ ψ : GQ → A}
theorem char_ne (h : IsChar G S χ) {g} (hg : g ∈ G) : χ g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := χ g⁻¹) (by rw [← h.mul _ hg _ (inv_mem hg), mul_inv_cancel, h.one])
theorem char_congr (h : IsChar G S χ) (e : ∀ g ∈ G, χ g = ψ g) : IsChar G S ψ :=
  ⟨h.cont.congr fun g m => (e g m).symm, (e 1 G.one_mem).symm.trans h.one,
    fun a x b y => by rw [← e a x, ← e b y, ← e _ (mul_mem x y), h.mul a x b y],
    fun v n i x y => (e i x).symm.trans (h.unr v n i x y)⟩
theorem char_mul (h : IsChar G S χ) (k : IsChar G S ψ) : IsChar G S (χ * ψ) :=
  ⟨h.cont.mul k.cont, by simp [h.one, k.one], fun a x b y => by simp [h.mul a x b y, k.mul a x b y]; ring,
    fun v n i x y => by simp [h.unr v n i x y, k.unr v n i x y]⟩
theorem char_zpow (h : IsChar G S χ) (m : ℤ) : IsChar G S (χ ^ m) :=
  ⟨h.cont.zpow₀ m fun _ x => .inl (char_ne h x), by simp [h.one], fun a x b y => by simp [h.mul a x b y, mul_zpow],
    fun v n i x y => by simp [h.unr v n i x y]⟩
theorem char_res (h : IsChar G S χ) (le : G₁ ≤ G) : IsChar G₁ S χ :=
  ⟨h.cont.mono le, h.one, fun a x b y => h.mul a (le x) b (le y), fun v n i x => h.unr v n i (le x)⟩
theorem char_coe {ν : GQ → PadicAlgCl p} : IsChar G S (fun g => (ν g : ℂ_[p])) ↔ IsChar G S ν := by
  have e := (algebraMap_isometry (PadicAlgCl p) ℂ_[p]).isEmbedding
  change IsChar G S (fun g => algebraMap _ ℂ_[p] (ν g)) ↔ _
  exact ⟨fun h => ⟨e.continuousOn_iff.2 h.cont, e.injective (by rw [h.one, map_one]),
      fun a x b y => e.injective (by rw [h.mul a x b y, map_mul]), fun v n i x y => e.injective (by rw [h.unr v n i x y, map_one])⟩,
    fun h => ⟨e.continuousOn_iff.1 h.cont, by rw [h.one, map_one], fun a x b y => by rw [h.mul a x b y, map_mul],
      fun v n i x y => by rw [h.unr v n i x y, map_one]⟩⟩
end

variable (K) in
abbrev pt (v : QPlace) : WeilDeligneTheory.Pt := AutomorphicRepresentationsGL.ptk K v.ideal v.isMaximal

variable (K) in
def recip (v : QPlace) : (pt K v).W →* (AdelicSymplecticBasics.Fv K (pl K v))ˣ := WeilDeligneTheory.weilReciprocityMap (pt K v)

theorem recip_surj : Function.Surjective (recip K v) := LocalCoefficients.Loc.WeilGroupRankOne.rc.surj (pt K v)
theorem norm_recip (w : (pt K v).W) : ‖(recip K v w).val‖ = ((LocalCorrespondence.lf (pl K v)).q : ℝ) ^ WeilDeligneTheory.deg K v.ideal w := by
  have := AutomorphicRepresentationsGL.La.abs_W LocalCoefficients.Loc.WeilGroupRankOne.rc _ w
  rwa [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, (WeilDeligneTheory.weil.phi _).2.2.2] at this
theorem mem_grp (w : (pt K v).W) : w.1 ∈ grp K := ((WeilDeligneTheory.weil.le _).2 w.2).2

theorem isFrob_iff : IsFrob (grp K) v φ ↔ CharactersWithLocalConditions.IsFrob K v.ideal φ⁻¹ := by
  have back : ∀ φ : GQ, CharactersWithLocalConditions.IsFrob K v.ideal φ⁻¹ → IsFrob (grp K) v φ := fun φ h =>
    C.Zeta.ArtinReciprocity.isFrob ((WeilDeligneTheory.isDeg_iff h).2 (by simp))
  refine ⟨fun ⟨m, a, ha, i⟩ => ?_, back φ⟩
  obtain ⟨Φ, hΦ, d⟩ : ∃ Φ : GQ, Φ⁻¹ ∈ (pt K v).W ∧ WeilDeligneTheory.deg (pt K v).k (pt K v).P Φ⁻¹ = 1 := by
    obtain ⟨a, b, -⟩ := WeilDeligneTheory.weil.phi (pt K v)
    have := WeilDeligneTheory.weil.mul _ _ a _ (inv_mem a)
    rw [mul_inv_cancel, (WeilDeligneTheory.weil.ker _ 1 (one_mem _)).1.2 (one_mem _)] at this
    exact ⟨_, inv_mem a, by omega⟩
  obtain ⟨m', b, hb, i'⟩ := back Φ ((WeilDeligneTheory.weil.ker _ _ hΦ).2.1 d)
  have k : ∀ n : ℕ, (a ^ n)⁻¹ * b ^ n ∈ v.I := fun n => by
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ, mul_assoc] using mul_mem (QPlace.conj_mem_I (inv_mem ha.mem_D) ih) (ha.isFrob_iff.1 hb)
  have I : φ⁻¹ * Φ ∈ WeilDeligneTheory.LocalInertiaGroup K v.ideal := ⟨show _ ∈ v.I by
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem i) (k (resDeg (grp K) v))) i', (grp K).mul_mem (inv_mem m) m'⟩
  have W := (WeilDeligneTheory.weil.le (pt K v)).1 I
  rw [← mul_inv_cancel_right φ⁻¹ Φ]
  exact (WeilDeligneTheory.weil.ker _ _ (mul_mem W hΦ)).2.1 (by rw [WeilDeligneTheory.weil.mul _ _ W _ hΦ, d, (WeilDeligneTheory.weil.ker _ _ W).1.2 I, zero_add])

theorem frob_recip (h : IsFrob (grp K) v φ) : ∃ m : φ ∈ (pt K v).W, ‖(recip K v ⟨φ, m⟩).val‖ = ((LocalCorrespondence.lf (pl K v)).q : ℝ)⁻¹ := by
  have d : WeilDeligneTheory.IsDeg K v.ideal φ (-1) := (WeilDeligneTheory.isDeg_iff (isFrob_iff.1 h)).2 (by simp)
  refine ⟨(WeilDeligneTheory.weil.mem (pt K v) _).2 ⟨_, d⟩, ?_⟩
  rw [norm_recip, ← zpow_neg_one]; exact congrArg _ (WeilDeligneTheory.weil.uniq (pt K v) _ _ d)

theorem tendsto_place_cofinite₃ : Tendsto (pl K) almostAll cofinite := le_cofinite_iff_eventually_ne.2 fun w => by
  refine eventually_map.2 (((eventually_gt_atTop (Ideal.absNorm w.asIdeal)).comap QPlace.char).mono ?_)
  rintro v h rfl
  refine h.not_ge (Nat.le_of_dvd (Form.FC.one_lt_q (LocalCorrespondence.lf (pl K v))).le ((v.natCast_mem_iff _).1 ?_))
  rw [← map_natCast (algebraMap (𝓞 K) AlgebraicIntegers₃)]; exact (pl K v).asIdeal.absNorm_mem

theorem eq_of_frob (h : ContinuousOn χ (grp K)) (k : ContinuousOn ψ (grp K))
    (e : ∀ᶠ v in almostAll, ∀ φ, IsFrob (grp K) v φ → χ φ = ψ φ) : ∀ g ∈ grp K, χ g = ψ g := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_comap.1 e)
  refine fun g => AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob LocalCoefficients.wlf.cheb inferInstance h k ⟨.range N, fun P hP o φ f => ?_⟩
  let v : QPlace := ⟨P, hP⟩
  exact hN _ (le_of_not_gt fun l => o _ (Finset.mem_range.2 l) v.char_prime v.char_mem) v rfl _ (isFrob_iff.2 f)

theorem algebraic (h : LocalCoefficients.Alg η a) (w b) : (η.loc w b : ℂ) ∈ algebraicClosure ℚ ℂ := by
  let ν : WeilDeligneTheory.IdeleGroup₄ K →* ℂˣ := η.χ * ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ ^ a τ
  have e : ∀ x, ν x = η.χ x * ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ x ^ a τ := fun x => by simp [ν]
  have c : Continuous ν := (η.cont.mul (continuous_finsetProd _ fun τ _ => (WeilDeligneTheory.R.iAt_cont τ).zpow _)).congr fun x => (e x).symm
  have p0 : ∀ x, LocalCoefficients.Gal.Pos x → ν (x, 1) = 1 := fun x p => by rw [e, h (x, 1) rfl p, ← Finset.prod_mul_distrib]; simp
  let H : Subgroup (WeilDeligneTheory.IdeleGroup₄ K) :=
    { carrier := {x | (ν x : ℂ) ∈ algebraicClosure ℚ ℂ}
      one_mem' := by simp
      mul_mem' := fun {x y} (a : (ν x : ℂ) ∈ algebraicClosure ℚ ℂ) b => by simpa using mul_mem a b
      inv_mem' := by simp }
  have mem : ∀ x, x ∈ H ↔ (ν x : ℂ) ∈ algebraicClosure ℚ ℂ := fun _ => .rfl
  have := QuotientGroup.discreteTopology (H.isOpen_of_mem_nhds
    (mem_of_superset (LocalCoefficients.Gal.open_ker c p0) fun x (k : _ = _) => (mem x).2 (by simp [k])))
  obtain ⟨C, hC, cov⟩ := LocalCoefficients.Gal.cov (k := K)
  have : Finite (WeilDeligneTheory.IdeleGroup₄ K ⧸ H) := Set.finite_univ_iff.1 <|
    (hC.image (QuotientGroup.continuous_mk (N := H))).finite_of_discrete.subset <| QuotientGroup.forall_mk.2 fun x _ => by
      obtain ⟨c, hc, u, y, hy, rfl⟩ := cov x
      refine ⟨c, hc, (QuotientGroup.mk_mul_of_mem _ ?_).symm⟩
      rw [mem, map_mul, p0 y hy, e, show η.χ (WeilDeligneTheory.principalIdele₄ K u) = 1 from η.triv u, one_mul, mul_one, Units.coe_prod]
      refine prod_mem fun τ _ => ?_
      rw [Units.val_zpow_eq_zpow_val, WeilDeligneTheory.R.archimedeanComponentAt_principal]
      exact zpow_mem (mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := ℚ) u.val).map τ.toRatAlgHom)) _
  have k := H.pow_index_mem (WeilDeligneTheory.R.atF w b)
  rw [mem, map_pow, Units.val_pow_eq_pow_val, mem_algebraicClosure_iff'] at k
  simpa [e, WeilDeligneTheory.R.iAt_fin _ (WeilDeligneTheory.R.localIdele_fst₃ _ _), LocalCoefficients.Lift.loc_eq_chi_atF, mem_algebraicClosure_iff'] using
    k.of_pow (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)

def Compat (ι : ℂ →+* ℂ_[p]) (j : PadicAlgCl p ≃+* ℂ) : Prop := ∀ z ∈ algebraicClosure ℚ ℂ, (j.symm z : ℂ_[p]) = ι z

theorem exists_coe {z : ℂ_[p]} (h : IsIntegral (PadicAlgCl p) z) : ∃ y : PadicAlgCl p, algebraMap _ _ y = z :=
  minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h))

theorem exists_compatible_embedding (ι : ℂ →+* ℂ_[p]) : ∃ j, Compat ι j := by
  choose f hf using fun z : algebraicClosure ℚ ℂ => exists_coe (z := ι z)
    ((mem_algebraicClosure_iff'.1 z.2).map_of_comp_eq (algebraMap ℚ (PadicAlgCl p)) ι (Subsingleton.elim _ _))
  have i := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  obtain ⟨j, hj⟩ := @AutomorphicRepresentationsGL.LB.ex_iota (algebraicClosure ℚ ℂ) _ _ (algebraicClosure.isAlgebraic ℚ ℂ) p _
    (.mk' ⟨⟨f, i (by rw [hf]; simp)⟩, fun a b => i (by simp only [map_mul, hf]; simp)⟩
      fun a b => i (by simp only [map_add, MonoidHom.coe_mk, OneHom.coe_mk, hf]; simp)) (algebraMap _ ℂ)
  exact ⟨j, fun z h => (congrArg _ (RingHom.congr_fun hj ⟨z, h⟩)).trans (hf ⟨z, h⟩)⟩

theorem char_of_rc {ν} (h : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke j η ν) : IsChar (grp K) .univ ν := ⟨h.1.2.2, h.1.2.1, h.1.1, by simp⟩
end PadicHeckeCharacter
open PadicHeckeCharacter

structure IsPadicAvatar₂ (ι : ℂ →+* ℂ_[p]) (η : Hecke K) (χ : GQ → ℂ_[p]) : Prop where
  char : IsChar (grp K) .univ χ
  loc : ∀ v : QPlace, v.char ≠ p → ∀ w : (pt K v).W, χ w = ι (η.loc (pl K v) (recip K v w))

namespace IsPadicAvatar₂
theorem of_rc (c : Compat ι j) (al : LocalCoefficients.Alg η a) {ν} (h : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke j η ν) : IsPadicAvatar₂ ι η fun g => (ν g : ℂ_[p]) :=
  ⟨char_coe.2 (char_of_rc h), fun v hv w => by
    rw [← c _ (algebraic al _ _)]
    exact congrArg _ (j.eq_symm_apply.2 (h.2 _ _ (mt (QPlace.char_eq_of_mem Fact.out) hv) w))⟩

theorem congr (h : IsPadicAvatar₂ ι η χ) (e : ∀ g ∈ grp K, χ g = ψ g) : IsPadicAvatar₂ ι η ψ :=
  ⟨char_congr h.char e, fun v hv w => (e _ (mem_grp w)).symm.trans (h.loc v hv w)⟩
theorem one : IsPadicAvatar₂ ι (.one K) 1 :=
  ⟨⟨continuousOn_const, rfl, by simp, by simp⟩, fun v _ w => by simp [Hecke.loc_apply, Hecke.one]⟩
theorem mul (h : IsPadicAvatar₂ ι η χ) (k : IsPadicAvatar₂ ι η' ψ) : IsPadicAvatar₂ ι (η.mul η') (χ * ψ) :=
  ⟨char_mul h.char k.char, fun v hv w => by simp [LocalCoefficients.Lift.mul_loc, h.loc v hv, k.loc v hv]⟩
theorem zpow (h : IsPadicAvatar₂ ι η χ) (n : ℤ) : IsPadicAvatar₂ ι (η.pow n) (χ ^ n) :=
  ⟨char_zpow h.char n, fun v hv w => by simp [LocalCoefficients.Lift.pow_loc, h.loc v hv]⟩

theorem unique (h : IsPadicAvatar₂ ι η χ) (k : IsPadicAvatar₂ ι η' χ) : η = η' := by
  have fin := Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simpa using (Fact.out : p.Prime).ne_zero)
  refine LocalCoefficients.Lift.heckeChar_eq_of_loc_eq fin.toFinset fun u hu x => ?_
  obtain ⟨v, rfl⟩ := C.Zeta.place_surjective_of_field K u
  obtain ⟨w, rfl⟩ := recip_surj x
  have hv : v.char ≠ p := fun e => hu (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2
    (show algebraMap (𝓞 K) AlgebraicIntegers₃ p ∈ v.ideal by rw [map_natCast, ← e]; exact v.char_mem)))
  exact Units.ext (ι.injective ((h.loc v hv w).symm.trans (k.loc v hv w)))

theorem unr_iff (h : IsPadicAvatar₂ ι η χ) (hv : v.char ≠ p) : η.Unr (pl K v) ↔ ∀ i ∈ grp K, i ∈ v.I → χ i = 1 := by
  have key : ∀ w : (pt K v).W, ‖(recip K v w).val‖ = 1 ↔ w.1 ∈ v.I := fun w => by
    rw [norm_recip, zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (by exact_mod_cast (Form.FC.one_lt_q _).ne')]
    exact (WeilDeligneTheory.weil.ker _ _ w.2).1.trans (and_iff_left (mem_grp w))
  refine ⟨fun u i m I => ?_, fun u => recip_surj.forall.2 fun w n => Units.ext (ι.injective ?_)⟩
  · rw [h.loc v hv ⟨i, (WeilDeligneTheory.weil.le (pt K v)).1 ⟨I, m⟩⟩, u _ ((key _).2 I)]; simp
  · rw [← h.loc v hv, u _ (mem_grp w) ((key w).1 n)]; simp

theorem frob (h : IsPadicAvatar₂ ι η χ) (hv : v.char ≠ p) (u : η.Unr (pl K v)) (f : IsFrob (grp K) v φ)
    {ϖ : (AdelicSymplecticBasics.Fv K (pl K v))ˣ} (hϖ : ‖ϖ.val‖ = ((LocalCorrespondence.lf (pl K v)).q : ℝ)⁻¹) : χ φ = ι (η.loc _ ϖ) := by
  obtain ⟨m, n⟩ := frob_recip f
  rw [h.loc v hv ⟨φ, m⟩, Form.FC.loc_congr u (n.trans hϖ.symm)]

theorem eqOn (h : IsPadicAvatar₂ ι η χ) (k : IsPadicAvatar₂ ι η ψ) : ∀ g ∈ grp K, χ g = ψ g :=
  eq_of_frob h.char.cont k.char.cont <| ((eventually_ne_atTop p).comap QPlace.char).mono fun v hv φ f =>
    (h.loc v hv ⟨φ, (frob_recip f).1⟩).trans (k.loc v hv _).symm

theorem exists_rChar (h : IsPadicAvatar₂ ι η χ) (c : Compat ι j) (al : LocalCoefficients.Alg η a) :
    ∃ ν, LocalCoefficients.IsRChar j η a ν ∧ ∀ g ∈ grp K, (((ν g).1 : PadicAlgCl p) : ℂ_[p]) = χ g :=
  (LocalCoefficients.rChar η a al j).imp fun _ k => ⟨k, (of_rc c al k.rc).eqOn h⟩
end IsPadicAvatar₂

theorem exists_padicAvatar (ι : ℂ →+* ℂ_[p]) (al : LocalCoefficients.Alg η a) : ∃ χ, IsPadicAvatar₂ ι η χ := by
  obtain ⟨j, c⟩ := exists_compatible_embedding ι
  obtain ⟨ν, h⟩ := LocalCoefficients.rChar η a al j
  exact ⟨_, .of_rc c al h.rc⟩

namespace Form
variable {π : Form} {η : Hecke π.K} {k : (π.K →+* ℂ) → ℤ}

theorem IsHecke.H_eq (h : π.IsHecke η k) (a : IsPadicAvatar₂ ι η χ) (hv : v.char ≠ p) (u : η.Unr (π.pl v)) (f : IsFrob π.G v φ) :
    π.H ι v = 1 - .C (χ φ) * .X := by
  obtain ⟨m, n⟩ := frob_recip f
  rw [H, h.euler_unr u n, a.loc v hv ⟨φ, m⟩]
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]; rfl

theorem IsHecke.isPadicAvatar_iff (h : π.IsHecke η k) : π.IsPadicAvatar ι χ ↔ IsPadicAvatar₂ ι η χ := by
  have back : ∀ χ, IsPadicAvatar₂ ι η χ → π.IsPadicAvatar ι χ := fun χ a => ⟨h.rank, a.char, by
    filter_upwards [(eventually_ne_atTop p).comap QPlace.char, tendsto_place_cofinite₃.eventually (BaseChangeAndInduction.eta_unr_ae η)] with v hv u φ f
    exact h.H_eq a hv u f⟩
  refine ⟨fun a => ?_, back χ⟩
  obtain ⟨ψ, b⟩ := exists_padicAvatar ι h.alg
  refine b.congr (eq_of_frob b.char.cont a.char.cont ?_)
  filter_upwards [a.frob, (back ψ b).frob] with v x y φ f
  simpa using (y φ f).symm.trans (x φ f)

theorem IsPadicAvatar.exists_hecke (a : π.IsPadicAvatar ι χ) : ∃ η k, π.IsHecke η k ∧ IsPadicAvatar₂ ι η χ := by
  obtain ⟨η, k, h⟩ := π.exists_isHecke a.rank
  exact ⟨η, k, h, h.isPadicAvatar_iff.1 a⟩

theorem IsPadicAvatar.loc (a : π.IsPadicAvatar ι χ) (hv : v.char ≠ p) : (π.Unr v ↔ ∀ i ∈ π.G, i ∈ v.I → χ i = 1) ∧
    (π.Unr v → ∀ φ, IsFrob π.G v φ → π.H ι v = 1 - .C (χ φ) * .X) ∧ (¬ π.Unr v → π.euler (π.pl v) = 1) := by
  obtain ⟨η, k, h, a⟩ := a.exists_hecke
  rw [h.unr_iff]
  exact ⟨a.unr_iff hv, fun u _ => h.H_eq a hv u, h.euler_ram⟩

end Form
end ArtinSoluble.Z
