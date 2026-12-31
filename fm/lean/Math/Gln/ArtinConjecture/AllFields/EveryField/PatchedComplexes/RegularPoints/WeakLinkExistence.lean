import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.WildSymbol
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Classes
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Edge
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Main
import Gln.ArtinConjecture.AllFields.GaloisPoints.SingleCollision.TripleProductPoles
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O B C : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing C]
  {𝔭 𝔶 𝔷 : Ideal (𝒰 O D.K n)} {i l : Fin (n + 1)} {v : WildPrime D.K} {j : Fin n} {b : Gal.Frame D.K}
open AutomorphicLocus TrivSqZeroExt

variable (i l) in
theorem exists_ratio [IsLocalRing C] (φ : Y n b S →+* C) [IsLocalHom φ] {Q} (e : (upt n b S).map φ = dg Q) (hp : (p : C) = 0) : ∃ x : S.Λ →+* C, IsLocalHom x ∧
    (∀ g, x (Gap.dl S g) = Q.χ i g * Q.χ l g⁻¹) ∧ ∀ μ y, Ideal.Quotient.mk _ y = Y0.ratio b S i l μ → x μ = φ y := by
  have le : I0 n b S ≤ RingHom.ker φ := by
    have t (j) : φ ((upt n b S).t j) = 0 := congrFun (congrArg GPt.t e) j
    simp [I0, fibre, Ideal.span_le, Set.insert_subset_iff, Set.range_subset_iff, t, hp]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Y0 n b S →+* C, ∀ y, ψ (Ideal.Quotient.mk _ y) = φ y := ⟨Ideal.Quotient.lift _ φ le, fun _ => rfl⟩
  have : IsLocalHom ψ := ⟨Ideal.Quotient.mk_surjective.forall.2 fun y u => (IsUnit.of_map φ y (hψ y ▸ u)).map _⟩
  obtain ⟨_, sp⟩ := Gap.ratio_spec (n := n) b S i l
  refine ⟨ψ.comp (Y0.ratio b S i l), inferInstance, fun g => ?_, fun μ y h => by rw [RingHom.comp_apply, ← h, hψ]⟩
  rw [RingHom.comp_apply, sp, hψ, GPt.ratio, map_mul, ← GPt.χ_map, ← GPt.χ_map, e, dg_character_eq, dg_character_eq]

theorem selmerCorank_extend {k : Type} [Field k] [IsCNL B] [IsCNL C] [Algebra B k] [Algebra C k] (φ : C →+* B) [IsLocalHom φ]
    (e : ∀ a, algebraMap C k a = algebraMap B k (φ a)) {ρ : MatRep D.K.G Unit k} (h : ρ.IsRep C S.set) : selmerCorank B S ρ = selmerCorank C S ρ := by
  let := φ.toAlgebra
  have : IsLocalHom (algebraMap C B) := ‹_›
  have : IsScalarTower C B k := .of_algebraMap_eq e
  have bal := IsBalanced.xi D.K.le S.isLevel
  obtain ⟨m, _, u, -, P, -⟩ := h.exists_square bal
  exact ((h.presents_H1_extend B S.isLevel.1 bal.stable P).equiv k).finrank_eq.symm.trans (P.equiv k).finrank_eq

structure Side (P : RankInduction₂.Loc D.K n B) (v : WildPrime D.K) (j : Fin n) (i l : Fin (n + 1)) : Prop where
  pos : (i, l) = bif up v.1 then (j.castSucc, j.succ) else (j.succ, j.castSucc)
  off : ∀ u ≠ v, ∀ g, (P.c u g).y i l = 0
  col : ∀ g, (P.c v g).y i i = (P.c v g).y l l
  ne : ∀ g, (P.c v g).y j.castSucc j.succ ≠ 0 → (P.c v g).y i l ≠ 0
  adj : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1
  sym : s(i, l) = s(j.castSucc, j.succ)

theorem exists_side [IsDomain B] {P : RankInduction₂.Loc D.K n B} (x : IsCross P v j) : ∃ i l, Side P v j i l := by
  obtain ⟨ν, -, β, hβ, γ, hγ, H⟩ := x.entry
  have off (u) (h : u ≠ v) := (x.off u _ _ j.castSucc_lt_succ (h ·.1)).1
  cases u : up v.1
  · exact ⟨j.succ, j.castSucc, by simp [u], fun u h g => (off u h g).2, by simp [x.chr, x.eq], by simp [H, hβ, hγ], .inr rfl, Sym2.eq_swap⟩
  · exact ⟨j.castSucc, j.succ, by simp [u], fun u h g => (off u h g).1, by simp [x.chr, x.eq], fun _ => id, .inl rfl, rfl⟩

theorem high_entry [IsCNL B] [IsDomain B] [CharP B p] {P : RankInduction₂.Loc D.K n B} (h : RankInduction₂.IsLoc P) (x : IsCross P v j) :
    ∀ᶠ S in high A, ∃ a ∈ S.U, (P.c v (comp v.2 a)).y j.castSucc j.succ ≠ 0 ∧ ∃ ψ ∈ S.homs ℤ_[p], S.kummerClass a = BaseChange₃.bar ψ := by
  obtain ⟨ν, ne, β, hβ, γ, -, H⟩ := x.entry
  obtain ⟨ι, hι⟩ : ∃ ι : ZMod p →+* B, ∀ a, a.val = ι a := ⟨ZMod.castHom dvd_rfl B, ZMod.natCast_val⟩
  simp only [hι] at H
  have mul (g g') : P.δ v (g * g') j.succ = P.δ v g j.succ * P.δ v g' j.succ := by simp only [← x.chr, (h.comp v).mul, x.t, groupMul_y_eq_algebraMul, Gal.Det.triangularAlgebraMul_zero_apply_diag]
  have inv (g) : P.δ v g j.succ * P.δ v g⁻¹ j.succ = 1 := by rw [← mul, ← x.chr]; simp [(h.comp v).one]
  have nz (g) := mul_ne_zero hβ (left_ne_zero_of_mul_eq_one (inv g))
  refine (high_class v.2 (fun g g' => ι.injective (mul_left_cancel₀ (nz (g * g')) ?_)) ?_ ne).mono fun S => Exists.imp fun a =>
    And.imp_right (And.imp_left fun z => (H _).1.trans_ne (mul_ne_zero (nz _) ((map_ne_zero ι).2 z)))
  · rw [← (H _).1, (h.comp v).mul, x.t, groupMul_y_eq_algebraMul, orderMul_zero_apply_of_adjacent (.inl rfl)]
    simp only [H, x.chr, x.eq, mul, map_add]; ring
  · have c : IsCont B fun g => β * ι (ν g) := (((h.comp v).cont (.y j.castSucc j.succ)).mul ((h.chr v j.succ).cont.comp continuous_inv)).congr fun g => by
      simp [ElementCoordinate.val, j.castSucc_lt_succ.ne, H]; linear_combination β * ι (ν g) * inv g
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
    filter_upwards [eventually_all.2 fun a => eventually_imp_distrib_left.2 fun e : ν g ≠ a =>
      (c.isOpen_ne (β * ι a)).eventually_mem (x := g) fun z => e (ι.injective (mul_left_cancel₀ hβ z))] with y H
    exact by_contra fun e => H _ (Ne.symm e) rfl

theorem exists_dualMap (f : B →+* C) : ∃ ι : DualNumber B →+* DualNumber C, (∀ a, (ι a).fst = f a.fst) ∧ ∀ a, (ι a).snd = f a.snd :=
  ⟨.mk' ⟨⟨fun a => inl (f a.fst) + inr (f a.snd), by simp⟩, fun _ _ => by ext <;> simp⟩ fun _ _ => by ext <;> simp, fun _ => add_zero _, fun _ => zero_add _⟩

theorem diag_frame [IsLocalRing B] {P : Sol D.K n B} (h : IsSol S P) (t : P.t = 0) (m : ∀ a, P.co a ∈ maximalIdeal B) (u : WildPrime D.K) (g : Dec u.1) (i) :
    (gp P).χ i g = (P.c u g).y i i := by
  have ju : IsUnit ((P.j u).y i i) := by simpa [Sol.co, ElementCoordinate.val] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (m (.j u (.y i i))))
  exact ju.mul_left_cancel (by simpa only [gp, GPt.χ, t, groupMul_y_eq_algebraMul, Gal.Det.triangularAlgebraMul_zero_apply_diag, mul_comm ((P.x g).y i i)] using congrArg (·.y i i) (h.frame u g))

theorem weak_of_link {𝔮 : Ideal S.Λ} (h : S.IsLink 𝔮) : WeakLink S 𝔮 := ⟨h.zeta_mem, h.zeta'_mem, fun a b H => h.smooth a b 0 1 (by simpa using H)⟩

namespace Model
variable (M : Model S 𝔭) (h : IsBase A 𝔶) (le : 𝔭 ≤ 𝔶) (lev : D.IsLevel A.set S ∧ S.IsDeep)
include h le lev

theorem sep (ne : i ≠ l) (w) (m : w ∈ S.primes) (d : Deep w) : M.Q.χ i (frob w) ≠ M.Q.χ l (frob w) := fun e =>
  h.sep ((lev.1.mem _ (S.mem_primes.1 m)).resolve_left d.not_wild) ne (le (M.eq_iff.1 e))

set_option maxHeartbeats 800000 in
theorem weakLink (hS : S.Large) (U : IsUnobstructed₃ 𝔶 S) (cr : IsCross ((uS O D.K n).map M.f).toLoc v j) (one : M.z.corank j.castSucc j.succ ≤ 1)
    (cl : ∃ a ∈ S.U, M.f (((uS O D.K n).c v (comp v.2 a)).y j.castSucc j.succ) ≠ 0 ∧ ∃ ψ ∈ S.homs ℤ_[p], S.kummerClass a = BaseChange₃.bar ψ) :
    WeakLink S (M.z.characterRatioPrimes j.castSucc j.succ) := by
  obtain ⟨i, l, sd⟩ := exists_side cr
  have il : i ≠ l := by have := sd.adj; omega
  have inj := IsFractionRing.injective M.B M.z.k
  have dp (w) (m : w ∈ S.primes) : Wild w ∨ Deep w := (lev.1.mem _ (S.mem_primes.1 m)).imp_right deep_of_mem
  have ex {C : Type} [CommRing C] {x : S.Λ →+* C} {P : Sol D.K n C} (e : ∀ g, x (Gap.dl S g) = (gp P).χ j.castSucc g * (gp P).χ j.succ g⁻¹) (g) :
      x (Gap.dl S (bif up v.1 then g else g⁻¹)) = (P.x g).y i i * (P.x g⁻¹).y l l := by
    have := sd.pos
    cases u : up v.1 <;> simp only [u, cond, Prod.mk.injEq] at this <;> simp only [cond, e, this, gp, GPt.χ, inv_inv, mul_comm]
  obtain ⟨x, _, xg, xφ⟩ := exists_ratio j.castSucc j.succ M.φ (Q := gp ((uS O D.K n).map M.f)) (by rw [M.pt, diagonalPoint_map, characterPoint_map]; rfl) M.char
  obtain ⟨X, eX⟩ : ∃ X, (algebraMap M.B M.z.k).comp x = X := ⟨_, rfl⟩
  have ker : M.z.characterRatioPrimes j.castSucc j.succ = RingHom.ker X := Ideal.ext fun μ => by
    obtain ⟨y, e⟩ := Ideal.Quotient.mk_surjective (Y0.ratio (.std D.K .univ) S j.castSucc j.succ μ)
    refine (Gap.mem_specialFibrePrime_iff_val (f := Y0.ratio _ S j.castSucc j.succ μ) M.zero).trans ?_
    rw [← e, RingHom.mem_ker, ← eX, RingHom.comp_apply, xφ μ y e, ← M.zf]; rfl
  have ck : HasSelmerCorankLeOne X := fun ρ rep e => by
    let := X.toAlgebra
    obtain ⟨ρ', rep', e'⟩ := exists_ratioRep M.zero j.castSucc j.succ
    obtain rfl : ρ = ρ' := by ext g ⟨⟩ ⟨⟩; rw [e, e', ← eX, RingHom.comp_apply, xg, map_mul, GPt.ratio, M.χ_eq]; rfl
    rwa [← selmerCorank_extend x (RingHom.congr_fun eX.symm) rep, selmerCorank_extend M.φ M.zf rep',
      ← corank_eq_selmerCorank M.zero lev.2 j.castSucc_lt_succ (M.χ_eq ▸ M.sep h le lev j.castSucc_lt_succ.ne) ρ e']
  obtain ⟨a, ha, na, ψ, hψ, kum⟩ := cl
  replace na := (map_ne_zero_iff _ inj).2 (sd.ne _ na)
  obtain ⟨s, hs, ks, tors, μ, add, lc, nμ⟩ := exists_mu hS v.2
  replace tors := cr.tors v _ tors
  obtain ⟨g₀, -, n₀⟩ := GaloisPointDerivations.exists_χ_ne (M.spans h le) il
  obtain ⟨f, ef, z, H⟩ := follows_sol hS (algebraMap M.B M.z.k) (.id _) x (by rwa [eX]) M.sol M.t (small M.f) sd.adj (ex xg) dp (M.sep h le lev il) ⟨g₀, n₀⟩ sd.off sd.col ⟨_, na⟩
  have fa : f (locRep S a ⟨v, v.2.mem S⟩) ≠ 0 := left_ne_zero_of_mul ((ef _).trans_ne na)
  have fs : f (locRep S s ⟨v, v.2.mem S⟩) = 0 := by have := ef (comp v.2 s); rw [tors] at this; simpa [il, comp] using this
  specialize H a ha s hs
  simp only [eX, ks, fs, mul_zero, add_zero, mul_eq_zero_iff_right fa] at H z
  have hp : (p : S.Λ) ∈ RingHom.ker X := by simp
  have nψ : X (S.zetaMul ψ) ≠ 0 := fun e => one_ne_zero (H 1 0 (by
    rw [one_mul, zero_mul, add_zero]
    exact (BaseChange₃.zetaMul_mem_congr hp (Fld.Lev.isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full hS.1) ha).1) (BaseChange₃.ConicCount.isDer_hom hψ).fn 
      (Eq.trans (funext fun g => (map_natCast PadicInt.toZMod _).trans (ZMod.natCast_zmod_val (S.kummerClass a g))) kum)).2 e))
  rw [ker]
  have z' : X S.zeta' = 0 := (BaseChange₃.dzeta_σ_mem hp).1 (H (X (S.zetaDifferential D.K.σ)) (-X (S.zetaDifferential (S.kummerClass a))) (by ring))
  refine ⟨z, z', fun α β rel => ?_⟩
  simp only [RingHom.mem_ker, map_add, map_mul] at rel ⊢
  suffices e : X β = 0 from ⟨by simpa [e, nψ] using rel ψ hψ, e⟩
  obtain ⟨d, hd, dt, dz, dc⟩ := M.bends cr U le add lc
  obtain ⟨F, _, F1, F2⟩ := RankInduction₂.FlaggedLoci.exists_dual hd
  have := RankInduction₂.FlaggedLoci.isCNL_dualNumber (B := M.B)
  have Fz {r} (a : M.f r = 0) (c : d r = 0) : F r = 0 := TrivSqZeroExt.ext ((F1 r).trans a) ((F2 r).trans c)
  have sol := (sols_le_ker F).1 fun r m => Fz ((M.ker r).2 (M.le m)) (hd.2 r m)
  have t : ((uS O D.K n).map F).t = 0 := funext fun j => Fz (congrFun M.t j) (dt j)
  have ch : (p : DualNumber M.B) = 0 := by ext <;> simp
  obtain ⟨φ, _, eφ⟩ := (isLocPt_diagonalPoint sol dp t ch (small F)).exists_hom
  obtain ⟨x', _, xg', xφ'⟩ := exists_ratio j.castSucc j.succ φ eφ ch
  have loc (C : Type) [CommRing C] : IsLocalHom (fstHom C C C).toRingHom := ⟨fun _ => isUnit_iff_isUnit_fst.2⟩
  have red : (fstHom M.B M.B M.B).toRingHom.comp φ = M.φ := Y.hom_ext (by
    simp only [Univ.map_comp, eφ, M.pt, diagonalPoint_map, characterPoint_map]; exact congrArg (fun f => dg (gp ((uS O D.K n).map f))) (funext F1))
  obtain ⟨ι, ι1, ι2⟩ : ∃ ι : DualNumber M.B →+* DualNumber M.z.k, (∀ a, (ι a).fst = algebraMap _ _ a.fst) ∧ ∀ a, (ι a).snd = algebraMap _ _ a.snd := exists_dualMap _
  have x1 (μ) : (ι (x' μ)).fst = X μ := by
    obtain ⟨y, e⟩ := Ideal.Quotient.mk_surjective (Y0.ratio (.std D.K .univ) S j.castSucc j.succ μ)
    rw [← eX, RingHom.comp_apply, xφ μ y e, xφ' μ y e, ← red, ι1]; rfl
  have : CharP (DualNumber M.z.k) p := (Algebra.charP_iff M.z.k _ p).1 inferInstance
  have val (r) : (fstHom M.z.k M.z.k M.z.k).toRingHom (ι (F r)) = algebraMap _ _ (M.f r) := (ι1 _).trans (congrArg _ (F1 r))
  obtain ⟨f, ef, z, H⟩ := follows_sol hS ι (fstHom M.z.k M.z.k M.z.k).toRingHom x' (by convert ck; exact RingHom.ext x1) sol t (small F) sd.adj (ex xg') dp
    (fun w m d e => M.sep h le lev il w m d ((val _).symm.trans (e.trans (val _)))) ⟨g₀, fun e => n₀ ((val _).symm.trans (e.trans (val _)))⟩
    (fun u ne g => Fz (sd.off u ne g) (dz u g i l (.inl ne)))
    (fun g => TrivSqZeroExt.ext ((F1 _).trans ((sd.col g).trans (F1 _).symm)) (by simp [F2, dz v g _ _ (.inr rfl)])) ⟨_, (val _).trans_ne na⟩
  have := chain_rule lev.2 hS (x := X) (δ := fun μ => (ι (x' μ)).snd) ⟨by simp, fun _ _ => by simp [x1, mul_comm], by simp⟩ (fun u w g m => by
    have e (i) {g} (m : g ∈ Dec u) : ((gp ((uS O D.K n).map F)).χ i g).snd = 0 :=
      (congrArg snd (diag_frame sol t (small F) ⟨u, w⟩ ⟨g, m⟩ i)).trans ((F2 _).trans (dz _ _ _ _ (.inr rfl)))
    simp only [ι2, xg', DualNumber.snd_mul, e _ m, e _ (inv_mem m), mul_zero, zero_mul, add_zero, map_zero]) rel
  rw [show ι (x' S.zeta) = 0 from z, snd_zero, mul_zero, zero_add] at this
  refine (mul_eq_zero.1 this).resolve_right fun e => ?_
  have dσ : ι.comp x' (S.zetaDifferential D.K.σ) = 0 := (BaseChange₃.dzeta_σ_mem (𝔭 := RingHom.ker (ι.comp x')) (by simp)).2 (TrivSqZeroExt.ext ((x1 _).trans z') e)
  have fs : f (comp v.2 s) = 0 := by simpa [comp] using H s hs s hs 1 0 (by rw [ks, dσ]; simp)
  obtain ⟨γ, hγ, eγ⟩ := dc i l sd.sym
  have e : (ι (F (((uS O D.K n).c v (comp v.2 s)).y i l))).snd = 0 := (congrArg snd (ef (comp v.2 s))).symm.trans (by rw [fs, zero_mul]; rfl)
  rw [ι2, F2, eγ, map_eq_zero_iff _ inj, show M.f (((uS O D.K n).c v (comp v.2 s)).y l l) = 1 by simpa using congrArg (·.y l l) tors] at e
  exact (map_ne_zero (ZMod.castHom dvd_rfl M.B)).2 nμ (by simpa [hγ] using e)

end Model

theorem exists_good (h : IsBase A 𝔶) (lev : D.IsLevel A.set S) [q : 𝔷.IsPrime] (ge : sols O n S ≤ 𝔷) (zy : 𝔷 ≤ 𝔶)
    (x : IsCross ((uS O D.K n).toLoc.map (Ideal.Quotient.mk 𝔷)) v j) :
    ∃ 𝔰 ≤ 𝔷, 𝔰.comap (toLoc O D.K n) = 𝔷.comap (toLoc O D.K n) ∧ ∀ᶠ T in high A, ChainAt T (WeakLink T) 𝔰 := by
  obtain ⟨𝔭, H⟩ := far_fibre h lev q ge zy (Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ p).trans x.char)) fun j => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun x.t j)
  have gen := H.mono fun _ h => h.2.2
  obtain ⟨S, ⟨⟨pr, e, -, le, ⟨M⟩⟩, acc, own, lev⟩, hS⟩ := (((H.and ((far_corank h q zy _ gen).and ((arrows_mem_own_or_arrows_mem_own h q zy _ gen j.castSucc_lt_succ).and far_isLevel))).filter_mono
    high_le).and (q := fun S => S.Large) (mem_inf_of_right (mem_principal_self _))).exists
  have cr {T} (N : Model T (𝔭 S)) : IsCross ((uS O D.K n).map N.f).toLoc v j :=
    isCross_congr _ N.f.toRingHom (fun a => Ideal.Quotient.eq_zero_iff_mem.trans ((N.ker _).trans (Ideal.ext_iff.1 e a)).symm) x
  have one : M.z.corank j.castSucc j.succ ≤ 1 :=
    (own M).elim (M.corank_cross (cr M) rfl) fun o => (corank_symm M.zero lev.2 _ _).trans_le (M.corank_cross (cr M) Sym2.eq_swap o)
  refine ⟨_, le, e, ?_⟩
  replace le := le.trans zy
  filter_upwards [high_le ((far_ge lev.1).and (h.eventually_isUnobstructed.and far_isLevel)), mem_inf_of_right (mem_principal_self _), high_entry M.sol.1 (cr M),
    eventually_all.2 fun i => eventually_all.2 fun l => eventually_imp_distrib_left.2 fun no : i < l ∧ ¬ (i = j.castSucc ∧ l = j.succ) =>
      have free (u w) := M.free (cr M) no.1 ⟨u, w⟩ (no.2 ·.2)
      M.high_edge h le lev.1 hS no.1 rfl (fun u => ((cr M).off u i l no.1 (no.2 ·.2)).1) (cr M).tors free (acc i l no.1 M free)] with T ⟨ST, U, levT⟩ hT cl pos
  obtain ⟨x, chr, eis, rat, -⟩ := M.torus M.φ (Ideal.ext fun _ => M.mem_ker) M.zero M.φ_χ ST hT
  have t (j) := (M.ker _).1 (congrFun M.t j)
  refine ⟨pr, (sols_anti ST).trans M.le, (M.ker _).1 (cr M).w, t, fun v g i => M.eq_iff.1 (congrArg _ ((cr M).chr v g i)), x, chr, eis, ?_⟩
  rw [rat]
  refine fun i l => ⟨fun e => ?_, fun e => (pos i l ⟨by omega, by rintro ⟨rfl, rfl⟩; simp at e⟩ ST).2 e⟩
  by_cases no : i = j.castSucc ∧ l = j.succ
  swap; · exact weak_of_link ((pos i l ⟨by omega, no⟩ ST).1 e)
  obtain ⟨rfl, rfl⟩ := no
  obtain ⟨N⟩ := nonempty_model levT.1 pr ((sols_anti ST).trans M.le) ((M.ker _).1 ((map_natCast M.f p).trans M.char)) t
  obtain ⟨-, π, hπ, lo⟩ := M.exists_map N ST le_rfl
  have ker : (M.z.at ST).ker = N.z.ker := Ideal.ext fun y => (M.mem_ker (a := lower n _ ST y)).trans (by
    obtain ⟨a, e⟩ := N.surj (N.φ y)
    rw [N.mem_ker, lo, ← e, hπ, M.ker, N.ker])
  rw [show (M.z.at ST).characterRatioPrimes = N.z.characterRatioPrimes by simp only [Point.characterRatioPrimes, Point.specialFibrePrime, ker]]
  obtain ⟨J, op⟩ := openOn_corank (b := .std D.K .univ) (S := T) j.castSucc j.succ 1
  exact N.weakLink h le levT hT U (cr N) ((op _ N.zero).2 (ker ▸ (op _ (ker ▸ N.zero)).1 ((corank_at M.zero ST levT.2 _ _).trans_le one)))
    (cl.imp fun a => And.imp_right (And.imp_left (mt fun z => (M.ker _).2 ((N.ker _).1 z))))

end ArtinAllFields.EF.Sh.RegularPoints
