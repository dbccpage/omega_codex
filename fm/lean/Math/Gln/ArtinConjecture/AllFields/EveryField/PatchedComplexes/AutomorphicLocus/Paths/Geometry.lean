import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Paths.Polydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus.LocusPaths
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O B R : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing R]
  [Algebra O B] {j : Fin n} {a b : Fin (n + 1)}

theorem exists_compl [IsRegularLocalRing R] (𝔴 : Ideal R) [𝔴.IsPrime] : ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : IsCNL C) (ι : R →+* C),
    Injective ι ∧ (∀ r, IsUnit (ι r) ↔ r ∉ 𝔴) ∧ ∀ 𝔮 ≤ 𝔴, 𝔮.IsPrime → ∃ q : PrimeSpectrum C, q.1.comap ι = 𝔮 := by
  have := RegularLocalRings.isRegularRing R
  have := RegularLocalRings.isDomain R
  obtain ⟨A, _, _, _, _⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A), IsLocalization.AtPrime A 𝔴 ∧ IsRegularLocalRing A :=
    ⟨Localization.AtPrime 𝔴, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨C, _, _, _, _, _, _⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C), IsDomain C ∧ IsCNL C ∧ Module.Flat A C ∧ IsLocalHom (algebraMap A C) :=
    ⟨AdicCompletion (maximalIdeal A) A, inferInstance, inferInstance, @RegularLocalRings.isDomain _ _ (RegularLocalRings.adicCompletion Ideal.IsPrime.ne_top'), {}, inferInstance, inferInstance⟩
  have : Module.FaithfullyFlat A C := .of_flat_of_isLocalHom
  refine ⟨C, _, ‹_›, ‹_›, (algebraMap A C).comp (algebraMap R A),
    (FaithfulSMul.algebraMap_injective A C).comp (IsLocalization.injective A 𝔴.primeCompl_le_nonZeroDivisors),
    fun r => (isUnit_map_iff (algebraMap A C) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff A 𝔴 r), fun 𝔮 l pr => ?_⟩
  obtain ⟨q, e⟩ := (Set.ext_iff.1 (PrimeSpectrum.localization_comap_range A 𝔴.primeCompl) ⟨𝔮, pr⟩).2 (Set.disjoint_left.2 fun _ a b => a (l b))
  obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := C) q
  exact ⟨q, congrArg (·.1) e⟩

theorem mem_left {x y : B} : x ∈ Ideal.span {x, y} := Ideal.subset_span (.inl rfl)
theorem mem_right {x y : B} : y ∈ Ideal.span {x, y} := Ideal.subset_span (.inr rfl)

namespace Model
section
variable {v : WildPrime F} {W : WildPrime F → ℕ → Option ℤ} {𝔶 : Ideal (𝒰 O F n)} {S : F.Lev} (M : Model O B W v a b (𝔶.comap (RankInduction₂.toLoc O F n)))
abbrev 𝔩 : Ideal B := .span {algebraMap O B M.ϖ, M.w}
abbrev 𝔪 : Ideal B := .span {algebraMap O B M.ϖ, M.y}
abbrev div (c : B) : Ideal B := .span {algebraMap O B M.ϖ + M.w * c}

theorem div_le (c) : M.div c ≤ M.𝔩 := (Ideal.span_singleton_le_iff_mem _).2 (add_mem mem_left (Ideal.mul_mem_right _ _ mem_right))
theorem div_le' {c} (m : c ∈ M.𝔪) : M.div c ≤ M.𝔪 := (Ideal.span_singleton_le_iff_mem _).2 (add_mem mem_left (Ideal.mul_mem_left _ _ m))
theorem eps_mem {Q : Ideal B} (m : algebraMap O B M.ϖ ∈ Q) (g : F.G) (h) : epow O g h - 1 ∈ Q := by
  simpa only [map_sub, map_one, epow] using scal_mem M.irr m (FlaggedLoci.eps_mem g h)

theorem cross (ad : Adj j a b) [IsDomain R] (γ : B →+* R) (k : ∀ r, γ r = 0 ↔ r ∈ M.𝔩) : IsCross (((uL O F n).map M.f).map γ) v j := by
  have fo := M.form
  generalize (uL O F n).map M.f = P at fo
  have ϖ0 := (k _).2 mem_left
  have w0 := (k _).2 mem_right
  have y0 := mt (k _).1 M.co.yl
  have ne := ad.ne
  have δ (u g i) : (P.map γ).δ u g i = γ (M.χ u g i) := by simp [fo.δ, apply_ite γ, ϖ0, w0]
  have c (u g i l) : ((P.map γ).c u g).y i l = (if i = l then γ (M.χ u g i) else 0) +
      γ (M.s u g) * ((if a = i ∧ b = l then γ M.y else 0) + if b = i ∧ a = l then γ M.y ^ 4 else 0) := by
    rw [RankInduction₂.Loc.map_c, El.map_y, fo.c, map_mat]; simp [mat, FrameChangeMatrix, ϖ0, w0, matrixUnit_apply, Matrix.diagonal_apply, mul_add]
  have ab : j.castSucc = a ∧ j.succ = b ∨ j.castSucc = b ∧ j.succ = a := by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; unfold Adj at ad; omega
  refine ⟨by simpa using (k _).2 (scal_mem M.irr mem_left (IsScal.p_mem (O := O))), by simpa [fo.w_eq], by ext; simp [fo.t, w0], fun u g i => ?_,
    fun u g t => by simp [fo.tors u g t], fun u i l lt no => ?_, fun g => ?_, ?_⟩ <;> simp only [c, δ]
  · simp [show ¬ (a = i ∧ b = i) by omega, show ¬ (b = i ∧ a = i) by omega]
  · have := j.castSucc_lt_succ
    have no (e : u = v) : ¬ (a = i ∧ b = l) ∧ ¬ (b = i ∧ a = l) ∧ ¬ (a = l ∧ b = i) ∧ ¬ (b = l ∧ a = i) := by simp only [e, true_and] at no; omega
    refine ⟨fun g => ?_, not_forall.1 fun e => ?_⟩
    · by_cases e : u = v
      · simp [no e, lt.ne, lt.ne']
      · simp [fo.off u e, lt.ne, lt.ne']
    · obtain ⟨e, _⟩ := M.sep u i l lt.ne fun g => (k _).1 (by rw [map_sub, e, sub_self])
      have := no e; omega
  · rcases ab with e | e <;> simp only [e, fo.eq]
  choose ν hν using fo.nat
  replace hν (g) : γ (M.s v g) = γ (M.χ v g b) * (ν g).val := by simpa only [map_sub, map_mul, map_natCast, sub_eq_zero] using (k _).2 (hν g)
  refine ⟨ν, fo.one.imp fun g h => ⟨h.1, fun z => (h.2.2.map γ).ne_zero (by simp [hν, z])⟩, ?_⟩
  rcases ab with e | e <;> simp only [e, ne, ne.symm, and_self, if_true, if_false, hν, fo.eq]
  · exact ⟨_, y0, _, pow_ne_zero 4 y0, fun g => ⟨by ring, by ring⟩⟩
  · exact ⟨_, pow_ne_zero 4 y0, _, y0, fun g => ⟨by ring, by ring⟩⟩

theorem loc_eq {φ : 𝒰 O F n →+* R} {β : B →+* R} (e : ∀ r, β (M.f r) = φ (RankInduction₂.toLoc O F n r)) : (uS O F n).toLoc.map φ = ((uL O F n).map M.f).map β := by
  rw [← map_toLoc]; exact (congrArg (uL O F n).map (funext e)).symm

theorem germ [IsRegularLocalRing B] (h : SmoothAt (RankInduction₂.toLoc O F n) (locs O F n) (sols O n S) 𝔶) : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsRegularLocalRing Λ) (φ : 𝒰 O F n →+* Λ) (β : B →+* Λ),
    LocalRingUniversalProperty.IsGerm (sols O n S ⊔ (Ideal.comap M.f ⊥).map (RankInduction₂.toLoc O F n)) 𝔶 φ ∧ (∀ r, β (M.f r) = φ (RankInduction₂.toLoc O F n r)) ∧
      ∀ {Q : Ideal B}, IsRegularLocalRing (B ⧸ Q) → Q ≤ M.𝔩 ∨ Q ≤ M.𝔪 → (Q.map β).IsPrime ∧ ∀ r, β r ∈ Q.map β ↔ r ∈ Q := by
  have sm {Q : Ideal B} (r : IsRegularLocalRing (B ⧸ Q)) (l : Q ≤ M.𝔩 ∨ Q ≤ M.𝔪) : RegAt (sols O n S ⊔ (Q.comap M.f).map (RankInduction₂.toLoc O F n)) 𝔶 ∧
      (sat (sols O n S ⊔ (Q.comap M.f).map (RankInduction₂.toLoc O F n)) 𝔶).comap (RankInduction₂.toLoc O F n) = Q.comap M.f := by
    have le : Q.comap M.f ≤ _ := (Ideal.comap_mono (by rcases l with l | l <;> exact l.trans (Ideal.span_mono (by simp [Set.insert_subset_iff])))).trans M.le
    have s := h.sup le
    rw [sup_of_le_right (M.loc.trans (Ideal.ker_le_comap _))] at s
    exact ⟨s.regAt' (.of_ringEquiv (RingEquiv.ofBijective (Ideal.quotientMap Q M.f.toRingHom le_rfl) ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective M.onto⟩).symm),
      s.comap_sat.trans ((sat_le ((prime_of_reg r).comap _) le_rfl le).antisymm (le_sat (h.prime.comap _)))⟩
  obtain ⟨Λ, _, _, _, φ, g⟩ := LocalRingUniversalProperty.exists_germ (sm (.of_ringEquiv (RingEquiv.quotientBot B).symm) (.inl bot_le)).1
  obtain ⟨β, e⟩ : ∃ β : B →+* Λ, β.comp M.f.toRingHom = φ.comp (RankInduction₂.toLoc O F n).toRingHom :=
    ⟨_, M.f.toRingHom.liftOfSurjective_comp M.onto ⟨φ.comp (RankInduction₂.toLoc O F n).toRingHom, fun r m => g.zero (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m))⟩⟩
  have e' : ∀ r, β (M.f r) = φ (RankInduction₂.toLoc O F n r) := RingHom.congr_fun e
  refine ⟨Λ, _, ‹_›, φ, β, g, e', fun {Q} r l => ?_⟩
  obtain ⟨reg, co⟩ := sm r l
  have mem (x) : φ x ∈ Q.map β ↔ x ∈ sat (sols O n S ⊔ (Q.comap M.f).map (RankInduction₂.toLoc O F n)) 𝔶 := by
    rw [← g.mem_map (sup_le_sup_left (Ideal.map_mono (Ideal.comap_mono bot_le)) _), Ideal.map_sup,
      (Ideal.map_eq_bot_iff_le_ker φ (I := sols O n S)).2 fun r m => g.zero (Ideal.mem_sup_left m), bot_sup_eq]
    conv_lhs => rw [← Q.map_comap_of_surjective M.f.toRingHom M.onto, Ideal.map_map, e, ← Ideal.map_map]
    rfl
  refine ⟨⟨fun t => reg.isPrime_sat.one_notMem ((mem _).1 (t.ge trivial)), fun {x y} => ?_⟩, M.onto.forall.2 fun x => by rw [e', mem]; exact SetLike.ext_iff.1 co x⟩
  obtain ⟨x, u, hu, rfl⟩ := g.assoc x
  obtain ⟨y, v, hv, rfl⟩ := g.assoc y
  rw [mul_mul_mul_comm, Ideal.unit_mul_mem_iff_mem _ (hu.mul hv), Ideal.unit_mul_mem_iff_mem _ hu, Ideal.unit_mul_mem_iff_mem _ hv, ← map_mul, mem, mem, mem]
  exact reg.isPrime_sat.mem_or_mem

variable (S) in
structure IsFlaggedSolution₂ (π : 𝒰 O F n →+* R) (γ : B →+* R) : Prop where
  out : Out (up v.1) b a
  sol : sols O n S ≤ RingHom.ker π
  alg : ∀ o, π (algebraMap O _ o) = γ (algebraMap O _ o)
  w : π (uS O F n).w = 0
  t : ∀ i, π ((uS O F n).t i) = γ (algebraMap O B M.ϖ * M.w)
  δ : ∀ u g i, π ((uS O F n).δ u g i) = γ (M.χ u g i + if b = i then M.y ^ 2 * (algebraMap O B M.ϖ + M.w * M.y) * M.s u g else 0)
  c : ∀ u g i k, π (((uS O F n).c u g).y i k) = γ (mat' a b (algebraMap O B M.ϖ) M.w M.y (M.χ u g) (M.s u g) i k)
  tors : ∀ (u : WildPrime F) (g : Dec u.1), ↑g ∈ Tors u.1 → ((uS O F n).c u g).map π = 1

theorem exists_flagged_of_toLoc_eq [IsCNL R] (ad : Adj j a b) (out : Out (up v.1) b a) (θ : 𝒰 O F n →+* R) (γ : B →+* R) (l : sols O n S ≤ RingHom.ker θ)
    (alg : ∀ o, θ (algebraMap O _ o) = γ (algebraMap O _ o)) {z} (z0 : z = 0) (e : ((uS O F n).map θ).toLoc = { ((uL O F n).map M.f).map γ with w := z })
    (w : IsUnit (γ M.w)) (y : ¬ IsUnit (γ M.y)) : ∃ π, M.IsFlaggedSolution₂ S π γ ∧ (∀ r, π (data O F n r) = θ (data O F n r)) ∧
      (∀ r, π (toRep O F n r) = θ (toRep O F n r)) ∧ ∀ r, IsUnit (θ r) → IsUnit (π r) := by
  classical
  obtain ⟨ζ, hζ⟩ := w.neg.dvd (a := γ M.y)
  obtain ⟨π, s, q, d, r, c⟩ := exists_reframe θ l ad (ζ := ζ) (fun u => y (hζ ▸ w.neg.mul u)) fun u => if u = v then 1 else 0
  have fo := M.form
  generalize (uL O F n).map M.f = P at fo e
  generalize (uS O F n).map θ = T at q e
  obtain ⟨T, _, _, _⟩ := T
  obtain rfl : T = _ := e
  have t : γ ∘ P.t = fun _ => γ (algebraMap O B M.ϖ) * γ M.w := by ext; simp [fo.t]
  have k (u g) : ((uS O F n).c u g).map π = unipotentConj (γ ∘ P.t) (1 + ((if u = v then 1 else 0 : ℕ) * ζ) • ee b a) ((P.c u g).map γ) := congrArg (·.c u g) q
  refine ⟨π, ⟨out, s, fun o => by simpa [alg] using d (algebraMap O _ o), (congrArg (·.w) q).trans z0, fun i => (congrArg (·.t i) q).trans (congrArg γ (congrFun fo.t i)),
    fun u g i => (congrArg (·.δ u g i) q).trans (congrArg γ (fo.δ u g i)), fun u g => ?_, fun u g m => ?_⟩, d, r, fun r => ?_⟩
  · suffices (((uS O F n).c u g).map π).y = (mat' a b (algebraMap O B M.ϖ) M.w M.y (M.χ u g) (M.s u g)).map γ from congrFun₂ this
    rw [k, t, map_mat']
    refine ad.mat_conj ?_ (by rw [El.map_y, fo.c, map_mat])
    rcases eq_or_ne u v with rfl | ne
    exacts [.inr (by simp [fo.eq, hζ]), .inl (by simp [fo.off u ne, ne])]
  · rw [k, fo.tors u g m, El.map_one, (ad.uni _).uconj_one]
  · rw [← residue_ne_zero_iff_isUnit, c, residue_ne_zero_iff_isUnit]; exact id

namespace IsFlaggedSolution₂
variable {M} {π : 𝒰 O F n →+* R} {γ : B →+* R} (h : M.IsFlaggedSolution₂ S π γ) {q : Ideal R}
include h
theorem ne : a ≠ b := fun e => by simpa [e, Out] using h.out
theorem off (u g) {i k} (ne : i ≠ k) : π (((uS O F n).c u g).y i k) = γ (if a = i ∧ b = k then M.y * M.s u g else 0) := by
  rw [h.c]; congr 1; simp [mat', matrixUnit_apply, ne, show ¬ (b = i ∧ b = k) by omega]
theorem eps (g : F.G) (m) : π (epow O g m) = γ (epow O g m) := h.alg _

theorem all_le {𝔠 : RankInduction₂.Cond F} (tie : 𝔠.tie = ∅) (cut : ¬ Across (𝔠.cut v) a b) (z : γ (algebraMap O B M.ϖ) ∈ q ∨ 𝔠.zero = ∅ ∧ ¬ 𝔠.modp)
    (wt : ∀ u i m, 𝔠.wt u i = some m → W u i = some m ∧ γ (algebraMap O B M.ϖ + M.w * M.y) ∈ q) : 𝔠.all O n S ≤ q.comap π := by
  refine sup_le (h.sol.trans (Ideal.ker_le_comap _)) (Ideal.span_le.2 fun r e => Ideal.mem_comap.2 ?_)
  have ne := h.ne
  cases e with
  | w => simp [h.w]
  | tri u g i k o =>
    rw [h.off u g (by rintro rfl; simp [Out] at o)]
    rcases eq_or_ne u v with rfl | e
    · rw [if_neg, map_zero]; exacts [zero_mem _, fun e => (Count.out_iff.1 h.out).asymm (Count.out_iff.1 (e.1 ▸ e.2 ▸ o))]
    · simp [M.form.off u e]
  | chr u g i => simp [h.c, h.δ, mat', matrixUnit_apply, show ¬ (a = i ∧ b = i) by omega]
  | tors u g i t => rw [show π (((uS O F n).c u g).e i) = 0 from congrArg (·.e i) (h.tors u g t)]; exact zero_mem _
  | wt u g i m e t =>
    rw [map_sub, h.δ, h.eps, M.wt u g i m (wt _ _ _ e).1 t, map_add, add_sub_cancel_left, ← Ideal.mem_comap]
    split_ifs; exacts [Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (wt _ _ _ e).2), zero_mem _]
  | zero i m => rw [h.t, map_mul]; exact q.mul_mem_right _ (z.resolve_right fun e => e.1.le m)
  | cut u g i k o =>
    rw [h.off u g (Fin.ne_of_val_ne (FlaggedLoci.across_ne o))]
    rcases eq_or_ne u v with rfl | e
    · rw [if_neg, map_zero]; exacts [zero_mem _, fun e => cut (e.1 ▸ e.2 ▸ o)]
    · simp [M.form.off u e]
  | half u g i k m _ => exact (tie.le m).elim
  | tie u g i k m => exact (tie.le m).elim
  | modp o m u => rw [h.alg]; exact scal_mem (I := q.comap γ) M.irr (z.resolve_right fun e => e.2 m) u

theorem pair {c} (hq : ∀ r, γ r ∈ q ↔ r ∈ M.div c) {u i k} (m) (ne : i ≠ k) (e : ∀ g, (uS O F n).δ u g i - epow O g.1 m * (uS O F n).δ u g k ∈ q.comap π) :
    u = v ∧ (i = a ∧ k = b ∨ i = b ∧ k = a) := M.sep u i k ne fun g => by
  specialize e g
  rw [Ideal.mem_comap, map_sub, map_mul, h.δ, h.δ, h.eps, ← map_mul, ← map_sub, hq] at e
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa only [map_sub, map_mul, map_add, apply_ite (Ideal.Quotient.mk M.𝔩), (Ideal.Quotient.eq_zero_iff_mem (I := M.𝔩)).2 mem_left,
    (Ideal.Quotient.eq_zero_iff_mem (I := M.𝔩)).2 mem_right, Ideal.Quotient.eq.2 (M.eps_mem (Q := M.𝔩) mem_left g.1 m), zero_mul, mul_zero, add_zero,
    map_zero, ite_self, map_one, one_mul] using Ideal.Quotient.eq_zero_iff_mem.2 (M.div_le c e)

theorem seed [q.IsPrime] (hq : ∀ r, γ r ∈ q ↔ r ∈ M.div 0) (le : q.comap π ≤ 𝔶) : RankInduction₂.Nice (RankInduction₂.Cond.all O n { zero := .univ, modp := True } S) (q.comap π) 𝔶 := by
  have ϖm : algebraMap O B M.ϖ ∈ M.div 0 := Ideal.subset_span (by simp)
  refine ⟨inferInstance, h.all_le rfl (by simp [Across]) (.inl ((hq _).2 ϖm)) (by simp), le, fun u i k ne => not_forall.1 fun e => ?_⟩
  obtain ⟨rfl, ik⟩ := h.pair hq 1 ne e
  obtain ⟨g, -, -, un⟩ := M.form.one
  have one : epow O g.1 1 - 1 ∈ q.comap π := by simpa [h.eps] using (hq _).2 (M.eps_mem ϖm g.1 1)
  replace e : (uS O F n).δ u g i - (uS O F n).δ u g k ∈ q.comap π := LocalRingUniversalProperty.of_eq (add_mem (e g) (Ideal.mul_mem_right ((uS O F n).δ u g k) _ one))
  replace e : (uS O F n).δ u g b - (uS O F n).δ u g a ∈ q.comap π := by
    rcases ik with ik | ik <;> rw [ik.1, ik.2] at e; exacts [sub_mem_comm_iff.1 e, e]
  rw [Ideal.mem_comap, map_sub, h.δ, h.δ, ← map_sub, hq, if_pos rfl, if_neg h.ne.symm, add_zero, M.form.eq, add_sub_cancel_left, Ideal.mul_unit_mem_iff_mem _ un, sq] at e
  have pr := prime_of_reg (M.co.one 0)
  have y : M.y ∉ M.div 0 := fun m => M.co.yl (M.div_le 0 m)
  exact pr.mul_notMem (pr.mul_notMem y y) (mt (Ideal.add_mem_iff_right _ ϖm).1 (pr.mul_notMem (fun m => M.co.wm (M.div_le' (zero_mem _) m)) y)) e
end IsFlaggedSolution₂
end

theorem IsFlaggedSolution₂.coll {D : Setting p} {v : WildPrime D.K} {W} {𝔶 : Ideal (𝒰 O D.K n)} {S} {M : Model O B W v a b (𝔶.comap (RankInduction₂.toLoc O D.K n))} {π} {γ : B →+* R}
    (h : M.IsFlaggedSolution₂ S π γ) (ad : Adj j a b) {q : Ideal R} [q.IsPrime] (hq : ∀ r, γ r ∈ q ↔ r ∈ M.div M.y) (le : q.comap π ≤ 𝔶) :
    RankInduction₂.Inner (RankInduction₂.Cond.coll { wt := W } v j 𝔶 S) (q.comap π) 𝔶 := by
  have pr := prime_of_reg (M.co.one M.y)
  have τ := Ideal.mem_span_singleton_self (algebraMap O B M.ϖ + M.w * M.y)
  have y : M.y ∉ M.div M.y := fun m => M.co.yl (M.div_le _ m)
  have w : M.w ∉ M.div M.y := fun m => M.co.wm (M.div_le' mem_right m)
  have ϖ : algebraMap O B M.ϖ ∉ M.div M.y := fun m => pr.mul_notMem w y ((Ideal.add_mem_iff_right _ m).1 τ)
  have sc {o} (m : algebraMap O _ o ∈ q.comap π) : o = 0 := by
    rw [Ideal.mem_comap, h.alg, hq] at m
    exact by_contra fun ne => ϖ ((eq_maximalIdeal ((pr.comap (algebraMap O B)).isMaximal fun e => ne (e.le m))).ge M.irr.1)
  have eq (g) {i k} (e : i = a ∧ k = b ∨ i = b ∧ k = a) : (uS O D.K n).δ v g i - (uS O D.K n).δ v g k ∈ q.comap π := by
    suffices (uS O D.K n).δ v g b - (uS O D.K n).δ v g a ∈ q.comap π by rcases e with e | e <;> rw [e.1, e.2]; exacts [sub_mem_comm_iff.1 this, this]
    rw [Ideal.mem_comap, map_sub, h.δ, h.δ, ← map_sub, hq, if_pos rfl, if_neg h.ne.symm, add_zero, M.form.eq, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ τ)
  unfold Adj at ad
  refine ⟨⟨inferInstance, sat_le inferInstance (sup_le (h.all_le rfl ?_ (.inr ⟨rfl, id⟩) fun _ _ _ e => ⟨e, (hq _).2 τ⟩) (Ideal.span_le.2 ?_)) le, le,
    fun u i k ne => not_forall.1 fun e => ?_⟩, fun m => NeZero.ne p (Nat.cast_eq_zero.1 (sc (by rwa [map_natCast]))), fun i => ?_, fun u i k lt e => ?_⟩
  · exact fun ⟨i, m, e⟩ => m ⟨rfl, by omega⟩
  · rintro _ ⟨g, rfl | ⟨t, i, k, rfl⟩⟩
    · exact eq g (by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega)
    · exact Ideal.ker_le_comap π ((RankInduction₂.Rep.val_map π _ (.y i k)).symm.trans (by rw [h.tors v g t, RankInduction₂.Rep.val_one]))
  · obtain ⟨rfl, ik⟩ := h.pair hq 1 ne e
    obtain ⟨bs⟩ := nonempty_locBasis D.f1 u.2
    have m : (epow O (bs.g 0).1 1 - 1) * (uS O D.K n).δ u (bs.g 0) k ∈ q.comap π := LocalRingUniversalProperty.of_eq (sub_mem (eq (bs.g 0) ik) (e (bs.g 0)))
    rw [Ideal.mul_unit_mem_iff_mem _ (isUnit_of_mem_nonunits_one_sub_self _ (sub_mem_comm_iff.1 (RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal (O := O) (.loc (.par (.δ u (bs.g 0) k))))))] at m
    have z : padicIntHom p O (D.K.ε (bs.g 0).1 - 1) = 0 := sc (by simpa only [epow, zpow_one, map_sub, map_one] using m)
    rw [D.K.ε_eq, add_sub_cancel_left, map_mul, map_natCast, mul_eq_zero, Nat.cast_eq_zero] at z
    exact bs.witness (PadicInt.ker_toZMod.ge fun un => (un.map (padicIntHom p O)).ne_zero (z.resolve_left (Nat.cast_ne_zero.1 D.K.cast_q_ne_zero)))
  · rw [Ideal.mem_comap, h.t, hq]; exact pr.mul_notMem ϖ w
  · obtain ⟨rfl, ik⟩ := h.pair hq 0 lt.ne (u := u) (by simpa only [epow, zpow_zero, Units.val_one, map_one, one_mul] using e)
    obtain ⟨g, -, -, un⟩ := M.form.one
    refine ⟨by omega, g, ?_⟩
    rw [Ideal.mem_comap, map_add, h.off _ _ lt.ne, h.off _ _ lt.ne', ← map_add, hq]
    rcases ik with e | e <;> simpa only [e, h.ne, and_self, false_and, if_true, if_false, zero_add, add_zero, Ideal.mul_unit_mem_iff_mem _ un]

end ArtinAllFields.EF.Sh.AutomorphicLocus.LocusPaths.Model
