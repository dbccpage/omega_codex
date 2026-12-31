import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Versal.JacobianPoint
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.SolutionMaps
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.PowerSeriesSolution
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.UniversalProperty
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.ApproximateSolutions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.UniversalRing
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.VersalSolution
open IsLocalRing ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Function Gal ArtinAllFieldsProofs.EventuallyVersal
open RankInduction₂ (WildPrime TamePrime far)
variable {p n j : ℕ} [Fact p.Prime] {D : Setting p} {y : Arc p n} {A : D.Cls} {S : D.K.Lev} {E : PField p} {R B k : Type} [CommRing R] [CommRing B] [Field k]

local instance instIsCNLPowerSeries_artinConjecture : IsCNL (PowerSeries k) := {}

def clozel_harris_taylor (η : Fin (n + 1) → R) (m : Mat n R) : Mat n R := ∑ i, η i • (m - 1) ^ i.1

theorem cht_map (f : R →+* B) (η) (m : Mat n R) : (clozel_harris_taylor η m).map f = clozel_harris_taylor (fun i => f (η i)) (m.map f) := (map_sum f.mapMatrix ..).trans <| Finset.sum_congr rfl fun i _ => by
  rw [RingHom.mapMatrix_apply, Matrix.map_smul' f _ _ (map_mul f), ← RingHom.mapMatrix_apply, map_pow, map_sub, map_one]; rfl
theorem cht_add_mul (η d) (t : R) (m : Mat n R) : clozel_harris_taylor (fun i => η i + t * d i) m = clozel_harris_taylor η m + t • clozel_harris_taylor d m := by simp only [clozel_harris_taylor, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem map_sub_one (f : R →+* B) (m : Mat n R) (i l) : (m.map f - 1) i l = f ((m - 1) i l) := by simp [Matrix.one_apply]

theorem sol_map [IsCNL R] [IsCNL B] {P : Sol D.K n R} (h : IsSol S P) (f : R →+* B) (l : IsLocalHom f) : IsSol S (P.map f) :=
  ⟨h.rep.map f l, fun v => (h.comp v).map f l, fun g m => by simp [h.unr g m],
    fun v => (congrArg f.mapMatrix (h.chart v)).trans (by rw [map_add, map_one]; exact congrArg _ (cht_map f ..)), fun v i u => h.η_res v i (l.1 _ u),
    fun v m => funext fun i => by simp [h.η_zero v m], fun v i c u => h.j_res v i c (l.1 _ (by rwa [← map_sub_one])), fun v g => by simp [← Matrix.map_mul, h.frame]⟩

variable (S y) in
structure IsBase (P : Sol D.K n (PowerSeries (ZMod p))) : Prop where
  sol : IsSol S P
  c : ∀ v g, P.c v g = 1
  x : ∀ g, P.x g = y g
  η : ∀ v : TamePrime D.K, y (tau v.1) = 1 → P.η v = 0

theorem exists_base (S₀ : A.Level) (hset : S₀.1.set ⊆ S.set) (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) : ∃ P, IsBase y S P := by
  have cong1 {a b : Mat n (PowerSeries (ZMod p))} (h : EveryFieldAutomorphy.Cong ((⊥ : Ideal (PowerSeries (ZMod p))) • ⊤) a b) : a = b := by simpa [EveryFieldAutomorphy.Cong] using h
  have hK (g : D.K.G) : g.1 ∈ D.k := D.K_le_k g.2
  have hch (v : TamePrime D.K) : ∃ η, y (tau v.1) = 1 + clozel_harris_taylor η (y (frob v.1)) ∧ (∀ i, ¬ IsUnit (η i)) ∧ (v.1 ∉ S.primes → η = 0) ∧ (y (tau v.1) = 1 → η = 0) := by
    have htau := (isTau_tau v.2).1
    by_cases h1 : y (tau v.1) = 1
    · exact ⟨0, by simp [clozel_harris_taylor, h1]⟩
    have hv : v.1.place ∈ S₀.1.set := by
      by_contra h
      exact h1 (cong1 (hy.unr _ h _ htau.1.1 (hK _)))
    have hv' : v.1 ∈ S.primes := (Fld.Lev.mem_primes S).2 (hset hv)
    have hA : v.1.place ∈ A.set := (S₀.2.mem _ hv).resolve_left v.2
    have hle : v.1.place.D ≤ D.K.G := (A.split _ hA).trans D.Γ_le_K
    have hle' : v.1.place.D ≤ D.k.toSubgroup := hle.trans D.K_le_k
    have hfrob := isFrob_frob v.1
    have hdeg : Place.resDeg D.k.toSubgroup v.1.place = Place.resDeg D.K.G v.1.place := by
      unfold Place.resDeg
      rw [inf_eq_left.2 hle, inf_eq_left.2 hle']
    have hq : (⟨v.1.place, (tau v.1 : 𝔾 p), (frob v.1 : 𝔾 p)⟩ : Marked p).IsOver D.k.toSubgroup := by
      refine ⟨A.moving _ hA, ⟨⟨htau.1.1, hK _⟩, fun σ hσ => htau.2 σ ⟨hσ.1, hle (Place.I_le_D _ hσ.1)⟩⟩, hK _, ?_⟩
      rw [hdeg]
      exact hfrob.2
    obtain ⟨e, he, hee⟩ := hy.chart _ hv hq
    obtain ⟨a, rfl⟩ := ArtinAllFieldsProofs.CayleyHamiltonChart.exists_chart he
    exact ⟨_, cong1 hee, fun i h => by simpa [hj.ne'] using h.map PowerSeries.constantCoeff, fun h => absurd hv' h, fun h => absurd h h1⟩
  choose η a b c d using hch
  exact ⟨⟨fun g => y g, η, 1, 1⟩, ⟨⟨fun g h => cong1 (hy.mul g (hK g) h (hK h)), hy.cont.comp (continuous_subtype_val.subtype_mk hK), fun g => hy.res g (hK g)⟩,
    fun v => ⟨by simp, .const _, by simp [IsResiduallyTrivial]⟩, fun g ⟨w, o, m⟩ => cong1 (hy.unr w (fun h => o (hset h)) g m (hK g)), a, b, c, by simp [IsResiduallyTrivial],
    fun v g => by simpa using hy.wild _ v.2 _ g.2 (hK _)⟩, fun _ _ => rfl, fun _ => rfl, d⟩

theorem map_eq {k' : Type} [Field k'] (a : ZMod p →+* k) (b : k →+* k') (c : ZMod p →+* k') (P : Sol D.K n (PowerSeries (ZMod p))) :
    (P.map (PowerSeries.map a)).map (PowerSeries.map b) = P.map (PowerSeries.map c) := by rw [Subsingleton.elim c (b.comp a)]; rfl

theorem IsBase.hub [IsLocalRing R] {P₀} (h : IsBase y S P₀) {P : Sol D.K n R} {f : R →+* Kb p} (l : IsLocalHom f) (e : P.map f = P₀.map (PowerSeries.map (algebraMap _ _))) : IsPowerSeriesPoint y P f :=
  ⟨l, fun g => (congrArg (·.x g) e).trans (by simp [h.x, yb]), fun v m i => (congrArg (·.η v i) e).trans (by simp [h.η v m])⟩

theorem eq_const [Finite k] (f : k →+* Kb p) (a) : f a = .C (f a).constantCoeff := by
  have : CharP (Kb p) p := charP_of_injective_ringHom (algebraMap (ZMod p) _).injective p
  have : CharP k p := f.charP f.injective p
  refine sub_eq_zero.1 (PowerSeries.ext fun m => PowerSeries.X_pow_dvd_iff.1 ?_ m (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
  obtain ⟨b, rfl⟩ := (bijective_iterateFrobenius k p m).2 a
  simp only [iterateFrobenius_def, map_pow, ← sub_pow_char_pow]
  exact pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp)) _

variable {L : Dom E} {c : Cmp D.K n L} {V : Type} [CommRing V] [IsCNL V] [Algebra L V] {P : Sol D.K n V}

variable (S c P) in
structure Univ : Prop where
  loc : IsLocalHom (algebraMap L V)
  sol : IsSol S P
  cmp : P.c = cmpMap (algebraMap L V) c
  res : ∀ u, ∃ a, ¬ IsUnit (u - algebraMap L V a)
  lift : ∀ {B : Type} [CommRing B] [Algebra L B] [IsCNL B] [IsLocalHom (algebraMap L B)] (Q : Sol D.K n B), IsSol S Q → Q.c = cmpMap (algebraMap L B) c →
    ∃ φ : V →ₐ[L] B, IsLocalHom φ ∧ P.map φ = Q ∧ ∀ φ' : V →ₐ[L] B, IsLocalHom φ' → P.map φ' = Q → φ' = φ

variable (R) in
theorem exists_disc [IsCNL R] [IsDomain R] : ∃ (T : Type) (_ : CommRing T) (_ : IsCNL T) (_ : IsDomain T) (C : R →+* T) (X : T), ∀ t ∈ maximalIdeal R, ∃ π : T →+* R, (∀ a, π (C a) = a) ∧ π X = t :=
  ⟨Smo.PS 1 R, _, {}, NoZeroDivisors.to_isDomain _, MvPowerSeries.C, .X 0, fun t m => (Smo.ev (.id R) (maximalIdeal R) (fun _ : Fin 1 => t) fun _ => m).imp fun _ h => ⟨h.1, h.2 0⟩⟩

theorem Univ.line (h : Univ S c P) [IsCNL R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra L R] (f g : V →ₐ[L] R) (lf : IsLocalHom f.toRingHom) (lg : IsLocalHom g.toRingHom)
    (ex : (P.map g.toRingHom).x = (P.map f.toRingHom).x) :
    ∃ 𝔯 : Ideal V, 𝔯.IsPrime ∧ 𝔯 ≤ RingHom.ker f ∧ 𝔯 ≤ RingHom.ker g ∧ ∀ a, algebraMap L R a = 0 → algebraMap L V a ∈ 𝔯 := by
  have l : IsLocalHom (algebraMap L R) := ⟨fun a u => h.loc.1 _ (lf.1 _ (by simpa))⟩
  have cm (f : V →ₐ[L] R) : (P.map f.toRingHom).c = cmpMap (algebraMap L R) c := by ext; simp [h.cmp, cmpMap]
  have a := sol_map h.sol _ lf; have b := sol_map h.sol _ lg; have cf := cm f; have ec := (cm g).trans cf.symm
  generalize ef : P.map f.toRingHom = Q at a ex cf ec
  generalize eg : P.map g.toRingHom = Q' at b ex ec
  obtain ⟨t, ir⟩ := IsDiscreteValuationRing.exists_irreducible R
  have dv {x x' : R} (m : x' - x ∈ maximalIdeal R) : ∃ d, x' = x + t * d := (Ideal.mem_span_singleton.1 (ir.maximalIdeal_eq.le m)).imp fun _ => eq_add_of_sub_eq'
  choose d hd using fun v i => dv (Ideal.sub_mem _ (b.η_res v i) (a.η_res v i))
  obtain ⟨e, he⟩ : ∃ e : _ → Mat n R, ∀ v, Q'.j v = Q.j v + t • e v := by
    choose e he using fun v i l => dv (x := Q.j v i l) (x' := Q'.j v i l) (by simpa using (maximalIdeal R).sub_mem (b.j_res v i l) (a.j_res v i l))
    exact ⟨e, fun v => Matrix.ext (he v)⟩
  have d0 (v) : clozel_harris_taylor (d v) (Q.x (frob v.1)) = 0 := by
    have : Q'.x _ = 1 + clozel_harris_taylor _ _ := b.chart v
    rw [ex, show Q.x (tau v.1) = 1 + clozel_harris_taylor _ _ from a.chart v, funext (hd v), cht_add_mul] at this
    simpa [ir.ne_zero] using this
  have e0 (v g) : Q.x (Subtype.val g) * e v = e v * Q.c v g := smul_right_injective _ ir.ne_zero (by simpa [ex, ec, he, mul_add, add_mul, a.frame] using b.frame v g)
  obtain ⟨T, _, _, _, C, X, ev⟩ := exists_disc R
  let := (C.comp (algebraMap L R)).toAlgebra
  have aC (x) : algebraMap L T x = C (algebraMap L R x) := rfl
  obtain ⟨o, oC, oX⟩ := ev 0 (zero_mem _)
  have lC : IsLocalHom C := ⟨fun a u => oC a ▸ u.map o⟩
  have ch (v) : clozel_harris_taylor (fun i => C (Q.η v i)) ((Q.x (frob v.1)).map C) = clozel_harris_taylor (fun i => C (Q.η v i) + X * C (d v i)) ((Q.x (frob v.1)).map C) := by
    rw [cht_add_mul, ← cht_map C (d v), d0]; simp
  have : IsLocalHom (algebraMap L T) := ⟨fun _ u => l.1 _ (lC.1 _ (by rwa [aC] at u))⟩
  have s := sol_map a _ lC
  let Y : Sol D.K n T := { Q.map C with η := fun v i => C (Q.η v i) + X * C (d v i), j := fun v => (Q.j v).map C + X • (e v).map (C : R →+* T) }
  obtain ⟨φ, lφ, eφ, -⟩ := h.lift Y ⟨s.rep, s.comp, s.unr, fun v => (s.chart v).trans (congrArg (1 + ·) (ch v)), fun v i u => a.η_res v i (by simpa [Y, oC, oX] using u.map o),
    fun v m => funext fun i => by simp [Y, a.η_zero v m, show d v i = 0 by simpa [a.η_zero v m, b.η_zero v m, ir.ne_zero] using hd v i],
    fun v i l u => a.j_res v i l (by simpa [Y, Matrix.one_apply, oC, oX] using u.map o), fun v g => by simp [Y, mul_add, add_mul, ← Matrix.map_mul, a.frame, e0]⟩ 
    ((congrArg (cmpMap (C : R →+* T)) cf).trans (funext₂ fun _ _ => Matrix.ext fun _ _ => (aC _).symm))
  have key (f : V →ₐ[L] R) (lf : IsLocalHom f.toRingHom) (t) (m : t ∈ maximalIdeal R) (H : ∀ π : T →+* R, (∀ a, π (C a) = a) → π X = t → Y.map π = P.map f.toRingHom) :
      RingHom.ker φ ≤ RingHom.ker f := fun x z => by
    obtain ⟨π, πC, πX⟩ := ev t m
    obtain ⟨_, -, -, un⟩ := h.lift _ (sol_map h.sol _ lf) (cm f)
    rw [un f ⟨lf.1⟩ rfl, ← un (AlgHom.comp ⟨π, fun x => (congrArg π (aC x)).trans (πC _)⟩ φ) ⟨fun _ u => lφ.1 _ ((IsLocalHom.of_surjective π fun a => ⟨_, πC a⟩).1 _ u)⟩ (by rw [← H π πC πX, ← eφ]; rfl)]
    exact (congrArg π z).trans π.map_zero
  refine ⟨_, RingHom.ker_isPrime φ, key f lf 0 (zero_mem _) fun π a b => ?_, key g lg t ir.not_isUnit fun π a b => ?_, fun a z => by simp [aC, z]⟩
  · rw [ef]; ext <;> simp [Y, a, b]
  · rw [eg]; ext <;> simp [Y, a, b, ex, ec, hd, he]

theorem Univ.fin (h : Univ S c P) : Finite (ResidueField V) := have := h.loc
  .of_surjective (ResidueField.map (algebraMap L V)) (residue_surjective.forall.2 fun u => (h.res u).elim fun a m => ⟨residue _ a, (Ideal.Quotient.eq.2 m).symm⟩)

theorem local_of_finite [IsLocalRing R] [IsLocalRing B] {f : R →+* B} (h : f.Finite) : IsLocalHom f :=
  ⟨fun _ u => by_contra fun m => (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f h.to_isIntegral (maximalIdeal B))).ge m u⟩

theorem local_after [IsLocalRing R] [IsLocalRing B] {f : R →+* B} (h : f.Finite) {C : Type} [CommRing C] [IsLocalRing C] (g : B →+* C) (l : ∀ a, IsUnit (g (f a)) → IsUnit a) : IsLocalHom g :=
  have : IsLocalHom (g.comp f) := ⟨l⟩
  ⟨fun _ u => by_contra fun m => (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f h.to_isIntegral ((maximalIdeal C).comap g)
    (by rw [Ideal.comap_comap, maximalIdeal_comap]; infer_instance))).ge m u⟩

theorem emb [Finite k] (κ : ZMod p →+* k) : Nonempty (k →+* AlgebraicClosure (ZMod p)) := let := κ.toAlgebra; ⟨(IsAlgClosed.lift : k →ₐ[ZMod p] _).toRingHom⟩

theorem Univ.exists_dom (h : Univ S c P) (𝔅 : Ideal V) [𝔅.IsPrime] : (∃ β : V →+* PadicAlgCl p, 𝔅 ≤ RingHom.ker β) →
    ∃ (B : Dom E) (i : L →ₐ[IntegerSubring₂ E] B) (π : V →+* B), Surjective π ∧ RingHom.ker π = 𝔅 ∧ ∀ a, π (algebraMap L V a) = i a := fun ⟨β, k⟩ => by
  have su := Ideal.Quotient.mk_surjective (I := 𝔅)
  have := isCNL_of_surjective_of_nontrivial _ su; have l := IsLocalHom.of_surjective _ su; have := h.fin; have := L.fd
  let := ((algebraMap L (V ⧸ 𝔅)).comp (algebraMap (IntegerSubring₂ E) L)).toAlgebra
  exact ⟨{ R := V ⧸ 𝔅, char := (Ideal.Quotient.lift _ β k).charZero, fin := DomainFamilyAlgebra.finite_res _ (.of_surjective _ su), loc := ⟨fun _ u => L.loc.1 _ (h.loc.1 _ (l.1 _ u))⟩ },
    ⟨algebraMap L (V ⧸ 𝔅), fun _ => rfl⟩, _, su, Ideal.mk_ker, fun _ => rfl⟩

variable (h : Univ S c P) {P₀ : Sol D.K n (PowerSeries (ZMod p))} (b₀ : IsBase y S P₀) {κ : ZMod p →+* ResidueField L} (f : V →ₐ[L] PowerSeries (ResidueField L)) (lf : IsLocalHom f)
  (ef : P.map f = P₀.map (PowerSeries.map κ))
include h b₀ lf ef
attribute [local instance] RingHom.ker_isPrime

theorem Univ.branch (fb : Fib L (Localization.AtPrime (RingHom.ker f))) (l : L.Pt) : ∃ 𝔭 : Ideal V, 𝔭.IsPrime ∧ (∀ a, algebraMap V (Localization.AtPrime (RingHom.ker f)) a = 0 → a ∈ 𝔭) ∧
    (∀ a ∈ 𝔭, algebraMap V (Localization.AtPrime (RingHom.ker f)) a ∈ (RingHom.ker l.f).map (algebraMap L _)) ∧
    ∀ a, (∀ β : V →+* PadicAlgCl p, 𝔭 ≤ RingHom.ker β → (∀ x, β (algebraMap L V x) = l.f x) → Near S y (P.map β) → β a = 0) → a ∈ 𝔭 := by
  obtain ⟨E', -, _, m⟩ := l.finite
  let i : L →+* IntegerSubring₂ E' := l.f.codRestrict (IntegerSubring₂ E') fun a => ⟨m a, l.le a⟩
  have fi : i.Finite := .of_comp_finite (f := (algebraMap _ _).comp (DomainFamilyAlgebra.zp E)) (by convert DomainFamilyAlgebra.finite_padicInt_integers E'; exact RingHom.ext fun a => Subtype.ext (l.lin _))
  let := i.toAlgebra
  have : Module.Finite L (IntegerSubring₂ E') := fi
  have : IsLocalHom (algebraMap L (IntegerSubring₂ E')) := local_of_finite fi
  obtain ⟨B, _, _, u, o, F, fu, inj, uo, Fu, k₁, k₂⟩ := exists_branch _ (IntegerSubring₂ E') f (RingHom.ker f).primeCompl (fun _ => id) fb
  rw [← RingHom.ker_comp_of_injective _ (IntegerSubring₂ E').subtype_injective] at k₂
  have : IsCNL B := isCNL_of_finite_of_isDomain u fu
  have lu := local_of_finite fu
  have := h.fin
  let 𝔅 : Dom E' :=
    { R := B, alg := o.toAlgebra, char := (RingHom.charZero_iff inj).1 inferInstance, fin := DomainFamilyAlgebra.finite_res u fu, loc := local_after fi o fun a v => h.loc.1 _ (lu.1 _ (by rwa [uo])) }
  obtain ⟨σ⟩ : Nonempty (ResidueField (IntegerSubring₂ E') →+* AlgebraicClosure (ZMod p)) := emb ((algebraMap _ _).comp κ)
  have lF := local_after fu F fun a v => lf.1 _ (.of_map (PowerSeries.map (algebraMap (ResidueField L) (ResidueField (IntegerSubring₂ E')))) _ (Fu a ▸ v))
  have hb := b₀.hub (P := P.map u) (f := (PowerSeries.map σ).comp F) inferInstance (by
    rw [← map_eq κ (σ.comp (algebraMap _ _)), ← ef]
    exact congrArg P.map (funext fun a => congrArg (PowerSeries.map σ) (Fu a)))
  exact ⟨_, RingHom.ker_isPrime u, k₁, k₂, fun a H => 𝔅.dense (u a) fun b _ => H (b.f.comp u) (fun _ z => (congrArg b.f z).trans b.f.map_zero) (fun x => (congrArg b.f (uo x)).trans (b.lin _))
    ⟨E', 𝔅, P.map u, b, sol_map h.sol u lu, rfl, fun v g r s => ⟨i (c v g r s), (uo _).symm.trans (congrArg (fun c => u (c v g r s)) h.cmp.symm)⟩, _, hb.1, hb.2, hb.3⟩⟩

theorem Univ.exists_prime (jac : ∀ g, IsPowerSeriesPoint y P g → (∀ a ∈ maximalIdeal L, g (algebraMap L V a) = 0) → Jacobian (algebraMap L V) (RingHom.ker g)) :
    ∃ 𝔅 : Ideal V, 𝔅.IsPrime ∧ (∀ g, IsPowerSeriesPoint y P g → (∀ a ∈ maximalIdeal L, g (algebraMap L V a) = 0) → ∀ 𝔭 ≤ RingHom.ker g, 𝔭.IsPrime → 𝔅 ≤ 𝔭) ∧
      ∀ Z, L.Dense Z → ∀ a, (∀ l, Z l → ∀ β : V →+* PadicAlgCl p, 𝔅 ≤ RingHom.ker β → (∀ x, β (algebraMap L V x) = l.f x) → Near S y (P.map β) → β a = 0) → a ∈ 𝔅 := by
  have : IsLocalHom f.toRingHom := ⟨lf.1⟩
  have hb (σ) := b₀.hub (P := P) (f := (PowerSeries.map σ).comp f.toRingHom) inferInstance (by rw [← map_eq κ σ, ← ef]; rfl)
  have fa (a) : f (algebraMap L V a) = .C (residue L a) := (f.commutes a).trans PowerSeries.algebraMap_apply
  have f0 (a) (m : a ∈ maximalIdeal L) : f (algebraMap L V a) = 0 := by rw [fa, (residue_eq_zero_iff a).2 m, map_zero]
  have fb : Fib L (Localization.AtPrime (RingHom.ker f)) := (emb κ).elim fun σ => fib_of (by
    have := jac _ (hb σ) fun a m => (congrArg (PowerSeries.map σ) (f0 a m)).trans (map_zero _)
    rwa [RingHom.ker_comp_of_injective _ (PowerSeries.map_injective σ σ.injective)] at this) f0
  choose 𝔭 pr k₁ k₂ de using h.branch b₀ f lf ef fb
  choose C mC lC using fun a => fb.content (algebraMap V _ a)
  have le {l a} (m : a ∈ 𝔭 l) : C a ≤ RingHom.ker l.f := lC a 1 ((Ideal.ne_top_iff_one _).1 fb.prime.1) _ (by rw [one_mul]; exact k₂ l a m)
  have z {a} (e : C a = ⊥) : algebraMap V (Localization.AtPrime (RingHom.ker f)) a = 0 := by simpa [e] using mC a
  refine ⟨RingHom.ker (algebraMap V (Localization.AtPrime (RingHom.ker f))), ⟨RingHom.ker_ne_top _, fun {a b} m => Or.imp z z (Ideal.mul_eq_bot.1 (eq_bot_iff.2 fun x mx =>
    L.dense x fun l _ => (RingHom.ker_isPrime l.f).mul_le.2 (((pr l).2 (k₁ l _ m)).imp le le) mx))⟩, fun g hg g0 𝔮 l q x m => ?_,
    fun Z d a H => z (eq_bot_iff.2 fun x m => d x fun l ml => le (de l a fun β k => H l ml β fun _ m => k (k₁ l _ m)) m)⟩
  let := (g.comp (algebraMap L V)).toAlgebra
  let ι : ResidueField L →+* Kb p := Ideal.Quotient.lift _ (g.comp (algebraMap L V)) g0
  let σ := PowerSeries.constantCoeff.comp ι
  obtain ⟨𝔯, r, r₁, r₂, r₀⟩ := h.line (R := Kb p) ⟨(PowerSeries.map σ).comp f.toRingHom, fun a =>
    (congrArg (PowerSeries.map σ) (fa a)).trans ((PowerSeries.map_C ..).trans (eq_const ι (residue L a)).symm)⟩ ⟨g, fun _ => rfl⟩ (hb σ).1 hg.1 (funext fun x => (hg.x x).trans ((hb σ).x x).symm)
  obtain ⟨s, e⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker f).primeCompl _ x).1 m
  obtain ⟨I, mI, lI⟩ := (fib_of (jac g hg g0) g0).content (algebraMap V _ x)
  obtain rfl := eq_bot_iff.2 (lI (algebraMap V _ s) (fun k => by
    rw [IsScalarTower.algebraMap_eq L V, ← Ideal.map_map, IsLocalization.algebraMap_mem_map_algebraMap_iff (RingHom.ker g).primeCompl] at k
    obtain ⟨t, nt, k⟩ := k
    exact (r.2 ((Ideal.map_le_iff_le_comap (K := 𝔯)).2 (fun a m => r₀ a (g0 a m)) k)).elim (fun m => nt (r₂ m))
      fun m => s.2 (PowerSeries.map_injective σ σ.injective (Eq.trans (r₁ m) (map_zero _).symm))) ⊥ (by simp [← map_mul, e]))
  obtain ⟨t, e⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker g).primeCompl _ x).1 (Ideal.map_bot.le mI)
  exact (q.2 (e ▸ zero_mem 𝔮)).resolve_left fun m => t.2 (l m)

variable (y S) in
def Smooth : Prop := ∀ (E : PField p) (L : Dom E) (c : Cmp D.K n L), (∀ v, IsLift (c v)) → DetTrivialOnTorsion c → ∀ [IsCNL (ArtinAllFieldsProofs.EventuallyVersal.U c S)] g, IsPowerSeriesPoint y (uSol c S) g →
  (∀ a ∈ maximalIdeal L, g (algebraMap L _ a) = 0) → Jacobian (algebraMap L (ArtinAllFieldsProofs.EventuallyVersal.U c S)) (RingHom.ker g)

omit h b₀ lf ef in
theorem sol_of_bot (s : IsSol S (P.map (Ideal.Quotient.mk ⊥))) : IsSol S P :=
  have := (RingEquiv.quotientBot V).toRingHom.domain_nontrivial
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := (⊥ : Ideal V)))
  sol_map s (RingEquiv.quotientBot V).toRingHom (.of_surjective _ (RingEquiv.surjective _))

omit h b₀ lf ef in
theorem univ_of (hc : ∀ v, IsLift (c v)) [i : IsCNL (ArtinAllFieldsProofs.EventuallyVersal.U c S)] : Univ S c (uSol c S) :=
  have u := ArtinAllFieldsProofs.EventuallyVersal.univ L c hc S (Ideal.Quotient.nontrivial_iff.1 inferInstance)
  ⟨ArtinAllFieldsProofs.EventuallyVersal.isLocalHom_algebraMap L c S, sol_of_bot (u.2.2 ⊥ bot_ne_top), rfl, u.2.1, ArtinAllFieldsProofs.EventuallyVersal.lift L c S⟩

omit h lf ef in
theorem Smooth.versal (sm : Smooth y S) : Versal S y := fun E L c hc ok => by
  have : CharP (ResidueField L) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff (p : L)).2 L.p_nonunit)
  have κ := ZMod.castHom (dvd_refl p) (ResidueField L)
  have : IsCNL (PowerSeries (ResidueField L)) := {}
  have z (a) (m : ¬ IsUnit a) : algebraMap L (PowerSeries (ResidueField L)) a = 0 := 
    PowerSeries.algebraMap_apply.trans ((congrArg PowerSeries.C ((residue_eq_zero_iff a).2 m)).trans (map_zero _))
  have : IsLocalHom (algebraMap L (PowerSeries (ResidueField L))) := ⟨fun a u => by_contra fun m => u.ne_zero (z a m)⟩
  obtain ⟨f, lf, ef, -⟩ := ArtinAllFieldsProofs.EventuallyVersal.lift L c S _ (sol_map b₀.sol (PowerSeries.map κ) inferInstance) (funext₂ fun v g =>
    .trans (by simp [b₀.c]) (sub_eq_zero.1 (Matrix.ext fun i l => (map_sub_one (algebraMap L (PowerSeries (ResidueField L))) (c v g) i l).trans (z _ ((hc v).res g i l)))).symm)
  have cnl := (ArtinAllFieldsProofs.EventuallyVersal.univ L c hc S (Ideal.Quotient.nontrivial_iff.1 f.toRingHom.domain_nontrivial)).1
  have h := univ_of (S := S) hc
  obtain ⟨𝔅, pr, un, de⟩ := h.exists_prime b₀ f lf ef (sm E L c hc ok)
  obtain ⟨B, i, π, su, rfl, πi⟩ := h.exists_dom 𝔅 (by_contra fun no => 𝔅.primeCompl.one_mem (de _ L.dense 1 fun _ _ β k => (no ⟨β, k⟩).elim))
  have lπ := IsLocalHom.of_surjective π su
  have pt (l : L.Pt) (β : _ →+* PadicAlgCl p) (k : RingHom.ker π ≤ RingHom.ker β) (e : ∀ x, β (algebraMap L _ x) = l.f x) : ∃ b : B.Pt, b.f.comp π = β ∧ ∀ a, b.f (i a) = l.f a := by
    obtain ⟨g, rfl⟩ : ∃ g : B →+* _, g.comp π = β := ⟨π.liftOfSurjective su ⟨β, k⟩, RingHom.liftOfRightInverse_comp ..⟩
    simp only [RingHom.comp_apply, πi] at e
    obtain ⟨b, rfl⟩ := B.exists_pt g fun a => by rw [← i.commutes, e, l.lin]
    exact ⟨b, rfl, e⟩
  refine ⟨B, i, (uSol c S).map π, ⟨fun a u => h.loc.1 _ (lπ.1 _ (by rwa [πi]))⟩, sol_map h.sol π lπ, fun v g => Matrix.ext fun _ _ => πi _, fun l Q nr e => ?_,
    fun Z d => su.forall.2 fun a H => de Z d a fun l m β k e nr => ?_⟩
  · obtain ⟨β, hβ, rfl, g, hg, g0, 𝔭, q, l₁, l₂⟩ := near_pt S L c hc l Q nr e
    obtain ⟨b, rfl, e'⟩ := pt l β ((un g hg g0 𝔭 l₁ q).trans l₂) hβ.onL
    exact ⟨b, e', rfl⟩
  · obtain ⟨b, rfl, e'⟩ := pt l β k e
    exact H b ⟨nr, l, m, e'⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.VersalSolution
