import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.GenericPoint
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.FlaggedSolution
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.GaloisDefs
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O : Type} [CommRing O] [IsScal p O]
  {𝔭 𝔮 𝔶 𝔷 : Ideal (𝒰 O D.K n)} {i l : Fin (n + 1)} {𝔠 : Cond D.K}

theorem p_mem (m : 𝔠.modp) : (p : 𝒰 O D.K n) ∈ 𝔠.ideal O (uS O D.K n).toLoc := by
  rw [← map_natCast (algebraMap O _)]; exact Cond.Eqn.mem (.modp _ m (PComplete.mem_maximalIdeal p O))

structure Flags (M : Model S 𝔭) where
  ψ : Y n (.std D.K .univ) S →+* M.B
  [loc : IsLocalHom ψ]
  pt : (upt n _ S).map ψ = fp ((uS O D.K n).map M.f)

attribute [instance] Flags.loc

namespace Model
variable (M : Model S 𝔭)

theorem flags (lev : D.IsLevel A.set S) (le : 𝔠.ideal O (uS O D.K n).toLoc ≤ 𝔭) : Nonempty (Flags M) :=
  let ⟨ψ, _, e⟩ := (isLocPt_fp (O := O) (𝔠 := 𝔠) M.sol (fun v m => (lev.mem _ (S.mem_primes.1 m)).imp_right deep_of_mem) M.t M.char (small M.f)
    (by rw [Sol.map_toLoc, ← Cond.map_ideal, Ideal.map_eq_bot_iff_le_ker]; exact fun a m => (M.ker a).2 (le m))).exists_hom
  ⟨⟨ψ, e⟩⟩

theorem diag_eq (v : WildPrime D.K) (g : Dec v.1) (i) : M.f (((uS O D.K n).x g).y i i) = M.f (((uS O D.K n).c v g).y i i) := by
  have u : IsUnit ((((uS O D.K n).map M.f).j v).y i i) := by
    simpa [Sol.co, ElementCoordinate.val] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (small M.f (.j v (.y i i))))
  have := congrArg (·.y i i) (M.sol.frame v g)
  simp only [M.t, groupMul_y_eq_algebraMul, Gal.Det.triangularAlgebraMul_zero_apply_diag] at this
  exact u.mul_left_cancel ((mul_comm ..).trans this)

theorem torus (ψ : Y n (.std D.K .univ) S →+* M.B) [IsLocalHom ψ] {z : Point (Y n (.std D.K .univ) S)} (ker : z.ker = RingHom.ker ψ) (h0 : I0 n _ S ≤ z.ker)
    (χ : ∀ i g, ψ ((upt n _ S).χ i g) = M.f (((uS O D.K n).x g).y i i)) (h : S ≤ T) (hT : T.Large) :
    ∃ x : ArtinAllFields.Pt ℤ_[p] (T.Tor (n + 1)) (𝒰 O D.K n ⧸ 𝔭), (∀ g i, x.chr (T.glob i (T.toCl g)) = Ideal.Quotient.mk 𝔭 (((uS O D.K n).x g).y i i)) ∧
      T.eis ℤ_[p] _ ≤ RingHom.ker x ∧ T.ratios (RingHom.ker x) = (z.at h).characterRatioPrimes ∧ RingHom.ker x = (z.at h).specialFibrePrime.comap (Y0.torus n _ T) := by
  obtain ⟨π, hπ⟩ : ∃ π : M.B →+* 𝒰 O D.K n ⧸ 𝔭, ∀ a, π (M.f a) = Ideal.Quotient.mk 𝔭 a :=
    ⟨_, M.f.toRingHom.liftOfSurjective_comp_apply M.surj ⟨Ideal.Quotient.mk 𝔭, fun a z => Ideal.Quotient.eq_zero_iff_mem.2 ((M.ker a).1 z)⟩⟩
  obtain ⟨x, e, H⟩ := exists_torus (z := z.at h) (ψ.comp (lower n _ h)) (congrArg (Ideal.comap (lower n _ h)) ker) hT ((I0_le_at h).2 h0)
  refine ⟨π.comp x, fun g i => (congrArg π (e g i)).trans (by rw [RingHom.comp_apply, ← GPt.χ_map, universalPoint_map_lower, χ, hπ]), ?_⟩
  rwa [RingHom.ker_comp_of_injective x ((injective_iff_map_eq_zero π).2 (M.surj.forall.2 fun a => by simp only [hπ, M.ker, Ideal.Quotient.eq_zero_iff_mem, imp_self]))]

end Model

namespace Flags
variable {M : Model S 𝔭} (K : Flags M)

def z : Point (Y n (.std D.K .univ) S) := ⟨(algebraMap M.B M.z.k).comp K.ψ⟩

theorem ker : K.z.ker = RingHom.ker K.ψ := RingHom.ker_comp_of_injective K.ψ (IsFractionRing.injective M.B M.z.k)
theorem ψ_χ (i g) : K.ψ ((upt n _ S).χ i g) = M.f (((uS O D.K n).x g).y i i) := congrArg (·.χ i g) K.pt
theorem x_eq : K.z.pt.x = M.Q.x := congrArg (fun P => (P.map (algebraMap M.B M.z.k)).x) K.pt
theorem χ_eq : K.z.pt.χ = M.Q.χ := congrArg (fun P => (P.map (algebraMap M.B M.z.k)).χ) K.pt
theorem zero : I0 n _ S ≤ K.z.ker := I0_le_iff.2 ⟨K.ker.ge ((map_natCast K.ψ p).trans M.char), funext fun j => K.ker.ge (RingHom.mem_ker.2 (congrFun (congrArg GPt.t K.pt) j))⟩
theorem spans (h : IsBase A 𝔶) (le : 𝔭 ≤ 𝔶) : K.z.pt.Spans := by unfold GPt.Spans; rw [K.x_eq]; exact M.spans h le

theorem corank (h : IsBase A 𝔶) (le : 𝔭 ≤ 𝔶) (lev : D.IsLevel A.set S ∧ S.IsDeep) (hS : S.Large) (lt : i < l)
    (free : ∀ v, Wild v → ∃ g ∈ Dec v, M.Q.χ i g ≠ M.Q.χ l g) : K.z.corank i l = M.z.corank i l := by
  have sep (w) (m : w ∈ S.primes) : ∃ g ∈ Dec w, M.Q.χ i g ≠ M.Q.χ l g :=
    (lev.1.mem _ (S.mem_primes.1 m)).elim (free w) fun a => ⟨_, frob_mem w, fun e => h.sep a lt.ne (le (M.eq_iff.1 e))⟩
  have := (spots_prime K.zero i l).1
  have := (spots_prime M.zero i l).1
  rw [← corank_spots lev.2 hS K.zero lt (by rw [K.χ_eq]; exact sep), ← corank_spots lev.2 hS M.zero lt (M.χ_eq ▸ sep)]
  simp only [spots_congr K.ψ M.φ K.ker (Ideal.ext fun _ => M.mem_ker) K.zero M.zero fun i g => (K.ψ_χ i g).trans (M.φ_χ i g).symm]

theorem ker_le {N : Model T 𝔮} (L : Flags N) (h : S ≤ T) (le : 𝔮 ≤ 𝔭) {U} (h' : T ≤ U) : (L.z.at h').ker ≤ (K.z.at (h.trans h')).ker := by
  obtain ⟨-, π, hπ, -⟩ := M.exists_map N h le
  have := IsLocalHom.of_surjective π (M.surj.forall.2 fun a => ⟨_, hπ a⟩)
  have e : K.ψ.comp (lower n _ h) = π.comp L.ψ := Y.hom_ext (by
    rw [Univ.map_comp, Univ.map_comp, universalPoint_map_lower, K.pt, L.pt, fp_map]; exact congrArg (fun f => fp ((uS O D.K n).map f)) (funext hπ).symm)
  refine fun a (z : lower n _ h' a ∈ L.z.ker) => show lower n _ (h.trans h') a ∈ K.z.ker from ?_
  rw [ker, RingHom.mem_ker] at z ⊢
  rw [← lower_comp n _ h h']
  exact (RingHom.congr_fun e _).trans (by simp [z])

end Flags

theorem far_fibre (h : IsBase A 𝔶) (lev : D.IsLevel A.set S) (q : 𝔷.IsPrime) (ge : sols O n S ≤ 𝔷) (le : 𝔷 ≤ 𝔶) (hp : (p : 𝒰 O D.K n) ∈ 𝔷)
    (ht : ∀ j, (uS O D.K n).t j ∈ 𝔷) : ∃ 𝔭 : D.K.Lev → Ideal (𝒰 O D.K n), ∀ᶠ T in far A, (𝔭 T).IsPrime ∧ (𝔭 T).comap (toLoc O D.K n) = 𝔷.comap (toLoc O D.K n) ∧
      𝔭 T = sat (sols O n T ⊔ (𝔷.comap (toLoc O D.K n)).map (toLoc O D.K n)) 𝔷 ∧ 𝔭 T ≤ 𝔷 ∧ Nonempty (Model T (𝔭 T)) := by
  refine ⟨fun T => sat (sols O n T ⊔ (𝔷.comap (toLoc O D.K n)).map (toLoc O D.K n)) 𝔷, ?_⟩
  filter_upwards [h.eventually_isUnobstructed, far_ge lev, far_isLevel] with T U ST lev
  replace ge := (sols_anti ST).trans ge
  have pr := (regAt_fibre (U.smooth.mono q ge le) hp).isPrime_sat
  have l := sat_le q (sup_le ge (Ideal.map_comap_le (f := toLoc O D.K n))) le_rfl
  have e := (Ideal.comap_mono (f := toLoc O D.K n) l).antisymm (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans (le_sat q)))
  refine ⟨pr, e, rfl, l, nonempty_model lev.1 pr (le_sup_left.trans (le_sat q)) (by simpa [hp] using Ideal.ext_iff.1 e p) fun j => ?_⟩
  rw [← RankInduction₂.map_toLoc] at ht ⊢
  exact e.ge (ht j)

theorem exists_chain (h : IsBase A 𝔶) (lev : D.IsLevel A.set S) (N : RankInduction₂.Nice (Cond.all O n { zero := .univ, modp := True } S) 𝔷 𝔶) :
    ∃ 𝔰 ≤ 𝔷, 𝔰.comap (toLoc O D.K n) = 𝔷.comap (toLoc O D.K n) ∧ ∀ᶠ T in high A, AutomorphicLocus.ChainAt T T.IsLink 𝔰 := by
  obtain ⟨ge, cz⟩ := sup_le_iff.1 N.ge
  obtain ⟨𝔭, H⟩ := far_fibre h lev N.prime ge N.le (cz (p_mem trivial)) fun j => cz (Cond.Eqn.mem (.zero j trivial))
  obtain ⟨S, ⟨⟨pr, e, -, le, ⟨M⟩⟩, acc, lev⟩, hS⟩ := (((H.and ((far_corank h N.prime N.le _ (H.mono fun _ h => h.2.2)).and far_isLevel)).filter_mono high_le).and
    (q := fun S => S.Large) (mem_inf_of_right (mem_principal_self _))).exists
  have c := cz
  rw [← RankInduction₂.FlaggedLoci.map_ideal, Ideal.map_le_iff_le_comap, ← e, ← Ideal.map_le_iff_le_comap, RankInduction₂.FlaggedLoci.map_ideal] at c
  obtain ⟨K⟩ := M.flags lev.1 c
  have free {i l : Fin (n + 1)} (lt : i < l) (v) (w : Wild v ∨ v.place ∈ A.set) : ∃ g ∈ Dec v, M.Q.χ i g ≠ M.Q.χ l g := by
    refine w.elim (fun w => ?_) fun a => ⟨_, frob_mem v, fun e => h.sep a lt.ne (N.le (le (M.eq_iff.1 e)))⟩
    obtain ⟨g, no⟩ := N.avoids ⟨v, w⟩ lt.ne
    have eq {a b} (m : a - b ∈ 𝔭 S) : M.f a = M.f b := by rwa [← sub_eq_zero, ← map_sub, M.ker]
    have δ (i) := (M.diag_eq ⟨v, w⟩ g i).trans (eq (c (Cond.Eqn.mem (.chr ⟨v, w⟩ g i))))
    have ε := c (Cond.Eqn.mem (.modp _ trivial (RankInduction₂.FlaggedLoci.eps_mem (O := O) g.1 1)))
    rw [map_sub, map_one] at ε
    exact ⟨g, g.2, fun e => no (le ((M.ker _).1 (by rw [map_sub, map_mul, epow, eq ε, map_one, one_mul, ← δ, ← δ, eq (M.eq_iff.1 e), sub_self])))⟩
  refine ⟨_, le, e, ?_⟩
  replace le := le.trans N.le
  filter_upwards [high_le (far_ge lev.1), mem_inf_of_right (mem_principal_self _), eventually_all.2 fun i => eventually_all.2 fun l =>
    eventually_imp_distrib_left.2 fun lt : i < l => high_pos lev.1 hS K.zero (K.spans h le) lt (by rw [K.χ_eq]; exact free lt)
      ((K.corank h le lev hS lt fun v w => free lt v (.inl w)).trans_le (acc i l lt M fun v w => free lt v (.inl w)))] with T ST hT pos
  obtain ⟨x, chr, eis, rat, -⟩ := M.torus K.ψ K.ker K.zero K.ψ_χ ST hT
  refine ⟨pr, (sols_anti ST).trans M.le, c (Cond.Eqn.mem .w), fun j => c (Cond.Eqn.mem (.zero j trivial)), fun v g i => c (Cond.Eqn.mem (.chr v g i)), x, chr, eis, ?_⟩
  rw [rat]
  exact fun i l => ⟨fun e => (pos i l (by omega) ST).1 e, fun e => (pos i l (by omega) ST).2 e⟩

theorem isSeedAt (h : IsBase A 𝔶) (b : ℕ) : ∀ᶠ S in far A, ∀ T, S ≤ T → T.Large → D.IsLevel A.set T → ∀ k η,
    Sh.IsSeedAt T ⟨(uS O D.K n).t, (uS O D.K n).x, k, η⟩ ((seedCond D b).locus 𝔶 S) := by
  have at' {S} (U : IsUnobstructed₃ 𝔶 S) : (seedCond D b).At 𝔶 := U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ m => m.elim⟩
  have N {S} (U : IsUnobstructed₃ 𝔶 S) := U.nice (at' U)
  have c {S} (U : IsUnobstructed₃ 𝔶 S) := (sup_le_iff.1 (N U).ge).2
  have eq {S} (U : IsUnobstructed₃ 𝔶 S) : (seedCond D b).locus 𝔶 S = sat ((seedCond D b).all O n S) 𝔶 :=
    (U.locus_le_diag (at' U)).antisymm (sat_mono le_rfl (U.nice_diag (at' U)).le)
  have mod {S} (U : IsUnobstructed₃ 𝔶 S) (lev : D.IsLevel A.set S) :=
    nonempty_model lev (N U).prime (sup_le_iff.1 (N U).ge).1 (c U (p_mem trivial)) fun j => c U (Cond.Eqn.mem (.zero j trivial))
  have acc := far_corank (𝔭 := (seedCond D b).locus 𝔶) h h.prime le_rfl ((seedCond D b).ideal O (uL O D.K n))
    ((h.eventually_isUnobstructed.and far_isLevel).mono fun S ⟨U, lev⟩ => ⟨by rw [RankInduction₂.FlaggedLoci.map_ideal]; exact eq U, (N U).le, mod U lev.1⟩)
  obtain ⟨S₀, ⟨acc, U₀, lev₀⟩, hS⟩ := (((acc.and (h.eventually_isUnobstructed.and far_isLevel)).filter_mono high_le).and (q := fun S => S.Large) (mem_inf_of_right (mem_principal_self _))).exists
  obtain ⟨M⟩ := mod U₀ lev₀.1
  obtain ⟨K⟩ := M.flags lev₀.1 (c U₀)
  have apart (v) (w : Wild v ∨ v.place ∈ A.set) (I J : Finset (Fin (n + 1))) (e : ∀ g ∈ Dec v, D.K.ε g = 1 → ∏ i ∈ I, M.Q.χ i g = ∏ i ∈ J, M.Q.χ i g) : I = J := by
    simp only [show ∀ i g, M.Q.χ i g = algebraMap M.B M.z.k (M.f (((uS O D.K n).x g).y i i)) from fun _ _ => rfl, ← map_prod, M.eq_iff] at e
    refine w.elim (fun w => apart_wild U₀ w fun g m ε => (eq U₀).le (e g m ε)) fun a => Finset.ext fun i => ?_
    have := congrFun ((h.indep v a).eq (a := fun i => if i ∈ I then 1 else 0) (b := fun i => if i ∈ J then 1 else 0) fun ⟨g, m, no⟩ =>
      no (by simpa using (N U₀).le (e g m ((deep_of_mem a).2 ⟨m, g.2⟩)))) i
    by_cases m : i ∈ J <;> simpa [m] using this
  have free {i l : Fin (n + 1)} (lt : i < l) (v) (w : Wild v) : ∃ g ∈ Dec v, M.Q.χ i g ≠ M.Q.χ l g := by
    by_contra! e; exact lt.ne (Finset.singleton_inj.1 (apart v (.inl w) _ _ fun g m _ => by simpa using e g m))
  obtain ⟨S₁, lev₁, seed⟩ := eventually_far.1 (eventually_inf_principal.1 (high_seed lev₀.1 hS K.zero (K.spans h (N U₀).le)
    (fun v w I J _ e => apart v w I J (by simp only [δ_eq_χ K.zero, K.χ_eq] at e; exact e))
    fun i l lt => (K.corank h (N U₀).le lev₀ hS lt (free lt)).trans_le (acc i l lt M (free lt))))
  filter_upwards [h.eventually_isUnobstructed, far_isLevel, far_ge lev₀.1, far_ge lev₁] with S U lev l₀ l₁ T ST hT levT k η
  obtain ⟨M'⟩ := mod U lev.1
  obtain ⟨L⟩ := M'.flags lev.1 (c U)
  have dp : T.IsDeep := let ⟨V, l, v⟩ := ((far_ge levT).and far_isLevel).exists; fun w m => v.2 w (l m)
  have s := isSeed_of_le dp hT ((I0_le_at ST).2 L.zero) (K.ker_le L l₀ (locus_mono le_rfl l₀ U₀ U (at' U).1 (at' U)) ST)
    (by rw [Point.pt_at]; exact L.spans h (N U).le) (seed T levT (l₁.trans ST) hT _)
  obtain ⟨x, chr, eis, rat, ker⟩ := M'.torus L.ψ L.ker L.zero L.ψ_χ ST hT
  obtain ⟨u, hu, sp⟩ := (spans_map (k := ℚ) (Q := gp (uS O D.K n)) h.prime h.spans).1
  have pr := (N U).prime
  exact ⟨pr, fun j => c U (Cond.Eqn.mem (.zero j trivial)), ⟨u, fun m => hu ((N U).le m), sp⟩, x, chr, ⟨RingHom.ker_isPrime x, eis, rat ▸ s.seed⟩, rat ▸ s.chain,
    fun I f l => s.regular I ⟨f, l.trans ker.le⟩⟩

end ArtinAllFields.EF.Sh.RegularPoints
