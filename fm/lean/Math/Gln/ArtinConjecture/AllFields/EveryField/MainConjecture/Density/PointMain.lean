import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.PointSum
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Main
noncomputable section
open scoped Matrix Classical
namespace ArtinAllFields.EF.MC.ParallelDensity.PointIntegrality
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri frob)
open RankInduction₂ LocalAtP
variable {p n : ℕ} [hp : Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : ParallelDensity.Mark D S} {O R κ : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Field κ]
  {A : D.Cls} {X : Set (RankInduction₂.WildPrime D.K)} {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : MC.Rep p n R} {Y : ParallelSolutionData M n R} {g a : 𝔾 p}

theorem sat_le {U : Type} [CommRing U] {J 𝔭 𝔮 : Ideal U} (h : 𝔮.IsPrime) (l : J ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : sat J 𝔭 ≤ 𝔮 :=
  Ideal.span_le.2 fun _ ⟨u, a, b⟩ => (h.mem_or_mem (l b)).resolve_left (mt (@l' u) a)

theorem exists_under {U : Type} [CommRing U] {J 𝔭 𝔮 : Ideal U} [𝔭.IsPrime] [𝔮.IsPrime] (h : sat J 𝔭 ≤ 𝔮) : ∃ 𝔯 : Ideal U, 𝔯.IsPrime ∧ J ≤ 𝔯 ∧ 𝔯 ≤ 𝔭 ∧ 𝔯 ≤ 𝔮 := by
  obtain ⟨𝔯, q, l, d⟩ := J.exists_le_prime_disjoint (𝔭.primeCompl ⊔ 𝔮.primeCompl) <| Set.disjoint_left.2 fun r m k => by
    obtain ⟨a, na, b, nb, rfl⟩ := Submonoid.mem_sup.1 k
    exact nb (h (Ideal.subset_span ⟨a, na, m⟩))
  exact ⟨𝔯, q, l, fun r m => by_contra fun k => Set.disjoint_left.1 d m (Submonoid.mem_sup_left k), fun r m => by_contra fun k => Set.disjoint_left.1 d m (Submonoid.mem_sup_right k)⟩

theorem exists_frobenius_eq_conj_marked_mul_inertia (i : M.Q) : ∃ v : TamePrime D.K, v.1.place ∈ (Place.ofSeq p (M.q i)).prime D.F ∧ v.1.place ∈ S ∧
    ∃ a τ : D.K.G, τ.1 ∈ v.1.place.I ∧ frob v.1 = a * ⟨_, (M.isFrob i).mem⟩ * a⁻¹ * τ := by
  have m := D.K.mover_mem (.ofSeq p (M.q i))
  have e := D.K.mover_smul (.ofSeq p (M.q i))
  have f := (M.isFrob i).smul m
  rw [e] at f
  exact ⟨⟨D.K.prime (.ofSeq p (M.q i)), fun (w : _ ∈ pPlaces p) => (M.tame.mem i).2 (by rw [← e] at w; simpa using w)⟩, ⟨_, D.K_le_F m, e⟩, e ▸ (S.smul_mem_iff m).2 (M.tame.mem i).1,
    ⟨_, m⟩, _, by exact (f.isFrob_iff.1 (Gal.isFrob_frob _)).1, (mul_inv_cancel_left ..).symm⟩

variable [Algebra ℤ_[p] R]

theorem η_iff (k : IsMarkingDictionary P Y) {i} {v : TamePrime D.K} (m : v.1.place ∈ (Place.ofSeq p (M.q i)).prime D.F) {I : Ideal R} : (∀ a, P.η v a ∈ I) ↔ ∀ a, Y.η i a ∈ I := by
  simpa [Ideal.span_le, Set.range_subset_iff] using congrArg (· ≤ I) (k.η i v m)

theorem isLocal (h : Hyp S A X 𝔭 P Z) (k : IsMarkingDictionary P Y) {B : Type} [CommRing B] [IsCNL B] {π : R →+* B} {T} (G : ThinLocus.Good T (P.map π)) (z : (p : B) = 0) : IsLocalHom π := by
  have nr {y : Mat n R} (h : Near (y.map π)) (i k) : π ((y - 1) i k) ∈ maximalIdeal B := by simpa [Matrix.one_apply, apply_ite π] using h i k
  refine ⟨fun r u => by_contra fun m => DensityDictionary.spans h k ((maximalIdeal B).comap π) (by simp [z]) (fun j => k.t ▸ G.small (.inl (.loc (.t j))))
    (fun g _ => nr (k.x ▸ PlainSolution.r_near G g)) (fun i => nr ?_) (fun i => (exists_frobenius_eq_conj_marked_mul_inertia i).elim fun v m => (η_iff k m.1).1 fun a => G.small (.inl (.η v a))) m u⟩
  obtain ⟨v, g, -, -, e⟩ := k.j i
  rw [e, Gal.map_orderMul]; exact PlainSolution.near_mul (PlainSolution.r_near G g) (PlainSolution.j_near G _)

section
variable {B : Type} [CommRing B] [IsCNL B] [IsDomain B] [Algebra O B] {f : PlainUniversalRing O D Empty n →ₐ[O] B} [IsLocalHom f] {T : D.K.Lev}

theorem fac (su : Function.Surjective f) {C : Type} [CommRing C] (g : _ →+* C) (l : ∀ a, f a = 0 → g a = 0) :
    ∃ k : B →+* C, (∀ a, k (f a) = g a) ∧ ∀ P : Pl D Empty n _, P.map g = (P.map f).map k := by
  obtain ⟨k, rfl⟩ : ∃ k : B →+* C, k.comp f.toRingHom = g := ⟨f.toRingHom.liftOfSurjective su ⟨g, l⟩, f.toRingHom.liftOfRightInverse_comp ..⟩
  exact ⟨k, fun _ => rfl, fun _ => rfl⟩

theorem exists_factor_atPrime_of_ker_le (su : Function.Surjective f) (lp : RingHom.ker f ≤ 𝔭) : ∃ ψ : B →+* _, atP 𝔭 = ((uP O D Empty n).map f).map ψ :=
  (fac su ((algebraMap _ (FractionRing (_ ⧸ 𝔭))).comp (Ideal.Quotient.mk 𝔭)) fun r m => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (lp m), map_zero]).imp fun _ e => e.2 _

theorem good_mono {Q : Pl D Empty n B} (G : ThinLocus.Good T Q) (l : T ≤ S) : ThinLocus.Good S Q := { G with pl := { G.pl with
  unr := fun g ⟨w, a, m⟩ => G.pl.unr g ⟨w, fun m => a (l m), m⟩, η_zero := fun v m => G.pl.η_zero v fun k => m (S.mem_primes.2 (l (T.mem_primes.1 k))) } }

theorem sep_eq (Q : Pl D Empty n R) (π : R →+* B) {C : Type} [CommRing C] (ψ : B →+* C) (g) :
    ((Q.map π).map ψ).charpoly 0 g = ((toMat Q.t (Q.r g)).charpoly.map π).map ψ := by
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, Gal.map_toMat, Gal.map_toMat, Pl.charpoly,
    show ∀ l (y : Mat n C), scale (0 : Exp Empty n) l y = y from fun _ _ => by ext; simp [scale]]; rfl

variable (ge : conditionSolutionIdeal O 0 D.F (.diag { modp := True }) T ≤ RingHom.ker f)
include ge

theorem cut (C) : ({ cut := C } : Cond D.K).ideal O (uP O D Empty n).toLoc ≤ RingHom.ker f :=
  (ThinLocus.cut_le (𝔠 := .diag { modp := True }) fun _ => Set.subset_univ _).trans (le_sup_right.trans ge)

theorem good : ThinLocus.Good T ((uP O D Empty n).map f) := (ThinLocus.good_iff f).1 (sup_le (le_sup_left.trans ge) (cut ge _))

theorem p_zero : (p : B) = 0 := by simpa using ge (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.modp (p : O) trivial (PComplete.mem_maximalIdeal p O))))

theorem on_family (lp : RingHom.ker f ≤ 𝔭) (U : Lo.IsUnobstructedBasePoint 𝔭 X S) (l : T ≤ S) (h : Hyp S A X 𝔭 P Z) : ∃ π : R →+* B, (uP O D Empty n).map f = P.map π := by
  obtain ⟨Δ, q, gΔ, -, -, -, e⟩ := U.exists_diag ThinLocus.par_free ((cut ge _).trans lp)
  have l : parallelLocus 0 𝔭 {} S ≤ RingHom.ker f := (sat_le q (Lo.pall_le_pall_diag.trans gΔ) e.ge).trans
    (e.ge.trans (sat_le (RingHom.ker_isPrime f) (sup_le (le_sup_left.trans ((ThinLocus.good_iff f).2 (good_mono (good ge) l))) (cut ge _)) lp))
  have := h.emb
  generalize parallelLocus 0 𝔭 {} S = I, uP O D Empty n = Q at l this ⊢
  obtain ⟨ι, -, e⟩ := this
  exact ⟨(Ideal.Quotient.lift _ f.toRingHom l).comp ι, congrArg (Pl.map (Ideal.Quotient.lift _ f.toRingHom l)) e.symm⟩
end

theorem sum (H : MC.HasSum A 𝔭) (b : IsPBase 0 A 𝔭 X) : ∀ᶠ S in RankInduction₂.far A, ∀ (R : Type) [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] P (Z : MC.Rep p n R) (M : ParallelDensity.Mark D S) (Y : ParallelSolutionData M n R),
    Hyp S A X 𝔭 P Z → IsMarkingDictionary P Y → ∃ 𝔵 : Ideal R, 𝔵.IsPrime ∧ ParallelDensity.IsSum Y 𝔵 := by
  obtain ⟨S₀, γ, s, -, -, an, ram, fr, loc, le, H⟩ := H
  have := b.prime
  have := RingHom.ker_isPrime s
  obtain ⟨𝔯, pr, ge, lp, ls⟩ := exists_under le
  obtain ⟨B, _, _, _, _, f, _, rfl, su, -⟩ := ThinLocus.exists_point (p := p) (ThinLocus.isCNL_quotient_plainSolutionIdeal n O S₀.1) (le_sup_left.trans ge) pr
  have G := good ge
  have p0 := p_zero ge
  obtain ⟨σ, hσ, eσ⟩ := fac su s.toRingHom ls
  obtain ⟨ψ, eψ⟩ := exists_factor_atPrime_of_ker_le su lp
  have : IsLocalHom σ := ⟨su.forall.2 fun a u => (loc.1 a (by rwa [hσ] at u)).map f⟩
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.1).2 ((map_natCast (residue O) p).symm.trans ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p O)))
  filter_upwards [Lo.eventually_far_un b, far_ge S₀.2] with S U lS R _ _ _ P Z M Y h k
  obtain ⟨π, e⟩ := on_family ge lp U lS h
  generalize uP O D Empty n = Q at H G eψ e
  rw [show Q.map s = _ from eσ Q] at H
  rw [e] at H G eψ
  obtain ⟨st, sj, sx⟩ := H
  obtain ⟨-, -, _, _, -⟩ := h.ring
  have := isLocal h k G p0
  have hx : ∀ g ∈ D.k.toSubgroup, (Y.x g).map (σ.comp π) = .diagonal fun i => bin ((residue O).comp (padicIntHom p O)) (p ^ i.1 * γ g) := k.x ▸ sx
  refine ⟨_, RingHom.ker_isPrime _, isSum k.sl an hx (DensityDictionary.spans h k) (k.t ▸ st) (fun i => ?_) (fun w m => (ram w m).imp fun _ e => ⟨⟨e.1.1, K_le D e.1.2⟩, e.2⟩)
    ⟨RingHom.ker π, fun r m => (congrArg σ m).trans σ.map_zero, RingHom.ker_isPrime _, by simpa, fun i => ?_⟩⟩
  · obtain ⟨v, g, m, -, e⟩ := k.j i
    exact ⟨g, m, by rw [e, Gal.map_orderMul, show (P.j _).y.map (σ.comp π) = 1 from sj v, Gal.orderMul_one, k.x]⟩
  obtain ⟨v, m, mS, a, τ, mi, ef⟩ := exists_frobenius_eq_conj_marked_mul_inertia i
  by_cases c : v.1 ∈ S₀.1.primes
  · refine ⟨_, .inr rfl, tame_sum k.sl an hx i fun z => fr _ c v.2 ?_⟩
    let χ : D.K.G →* Multiplicative ℤ_[p] := .mk' (fun g => .ofAdd (γ g)) fun a b => an.add _ (K_le D a.2) _ (K_le D b.2)
    change χ _ = 1
    rw [ef, map_mul, map_mul, map_mul, map_inv, mul_inv_cancel_comm, show χ τ = 1 from an.unr _ (fun k => k.elim v.2 id) _ (K_le D τ.2) mi, mul_one]; exact z
  refine ⟨_, .inl rfl, (η_iff k m).1 (congrFun (G.pl.η_zero v c)), sep_of (ψ.comp π) ?_ fun r m => (congrArg ψ m).trans ψ.map_zero⟩
  have ec : (cp Y (frob v.1)).map π = (cp Y (ofSeq p (M.φ i))).map π := by
    rw [← charpoly_conj_of_atLim k.sl (K_le D a.2) (K_le D (M.isFrob i).mem), ← Matrix.charpoly_map, ← Matrix.charpoly_map, Gal.map_toMat, Gal.map_toMat, ef, Subgroup.coe_mul,
      k.sl.mul _ (K_le D (Subtype.property _)) _ (K_le D τ.2), Gal.map_orderMul, show (Y.x τ).map π = 1 from k.x ▸ G.pl.unr τ ⟨_, mt S₀.1.mem_primes.2 c, mi⟩, Gal.orderMul_one]; rfl
  have sep := b.sep v.1 (DensityDictionary.cls h ⟨mS, v.2⟩)
  rw [← Polynomial.map_map, ← cp, ← ec, cp, k.t, k.x]
  rwa [eψ, sep_eq] at sep

theorem exists_integral (h : Hyp S A X 𝔭 P Z) (k : IsMarkingDictionary P Y) (H : ∀ c (Λ : Type) [CommRing Λ] [IsCNL Λ] (f : Λ →+* R), IsLocalHom f → (∀ v i, P.η v i ∈ f.range) →
    (∀ (v : WildPrime D.K) (g : Gal.Dec v.1) i, g.1.1 ∈ v.1.place.I → P.δ v g i ∈ f.range) → f.IsIntegralElem (P.dat.co c)) :
    ∃ (σ : Type) (_ : Finite σ) (y : σ → R), (∀ I : Ideal R, (∀ v i, Y.η v i ∈ I) → ∀ a, y a ∈ I) ∧ ∀ (Λ : Type) [CommRing Λ] [IsCNL Λ] (f : Λ →+* R) [IsLocalHom f],
      (∀ a, y a ∈ f.range) → (∀ v a i, Y.c v (M.u v a) i i ∈ f.range) → ∀ g ∈ D.k, ∀ i, f.IsIntegralElem ((toMat Y.t (Y.x g)).charpoly.coeff i) := by
  refine ⟨S.primes.subtype (¬ Gal.Wild ·) × Fin (n + 1), inferInstance, fun a => P.η a.1.1 a.2, fun I m a => ?_, fun Λ _ _ f l η wt g m => ?_⟩
  · obtain ⟨i, e⟩ := M.tame.surj a.1.1.1.place ⟨S.mem_primes.1 (Finset.mem_subtype.1 a.1.2), a.1.1.2⟩
    exact (η_iff k e).2 (m i) _
  have := h.ring.1
  let := f.toAlgebra
  refine integral (Λ := Λ) k.sl (fun v i => ?_) m
  rw [k.t, k.x, ← show (P.x (frob v.1)).y = P.r _ from congrArg (·.y) ((GenericTangent.good h).pl.x _)]
  refine H (.a v i) Λ f l (fun v i => ?_) (δ_mem h k f wt)
  by_cases c : v.1 ∈ S.primes
  · exact η (⟨v, Finset.mem_subtype.2 c⟩, i)
  · rw [(GenericTangent.good h).pl.η_zero v c]; exact zero_mem _

end ArtinAllFields.EF.MC.ParallelDensity.PointIntegrality
