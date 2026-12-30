import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.GaloisDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.WeakLinks.Part01
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function Polynomial Fld.Lev
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {O₀ O Q : Type} [CommRing O₀] [IsCoef p O₀] [CommRing O] [IsScal p O] [CommRing Q]

theorem exists_toCl_eq_artin (h : S.H) : ∃ g, S.toCl g = S.art h := Quot.mk_surjective _
def elt (h : S.H) : D.K.G := (exists_toCl_eq_artin h).choose

def torusPointCharacters (x : ArtinAllFields.Pt O (S.Tor (n + 1)) Q) (i : Fin (n + 1)) : S.H →* Qˣ := x.chr.comp (S.emb i).toMonoidHom

omit [IsScal p O] in
theorem chr_eq (x : ArtinAllFields.Pt O (S.Tor (n + 1)) Q) (a) : x.chr a = ∏ i, torusPointCharacters x i (a i) :=
  (congrArg x.chr (Finset.univ_prod_mulSingle a).symm).trans (map_prod ..)

theorem sol_Q [Nontrivial Q] (P : RankInduction₂.Sol D.K n Q) (v) : P.dat.Q v = (P.mat (frob v.1) - 1).charpoly := by
  conv_rhs => rw [(Matrix.charpoly_monic _).as_sum, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range]
  rfl

theorem numbers_diag [Nontrivial Q] {P : RankInduction₂.Sol D.K n Q} (h : RankInduction₂.IsSol S P) (t : P.t = 0) (c : ∀ v g i, (P.c v g).y i i = P.δ v g i) (u : ∀ v i, IsUnit ((P.j v).y i i)) {ψ : Fin (n + 1) → S.H →* Qˣ}
    (sm : ∀ i a, ¬ IsUnit ((ψ i a).1 - 1)) (e : ∀ v ∈ S.primes, ∀ g ∈ Dec v, ∀ i, ψ i (S.loc v.place g) = (P.x g).y i i) : Purity₃.Numbers S P.dat ψ := by
  refine ⟨sm, fun v g i => ?_, fun v m => ?_, fun v m i => ?_⟩
  · have := congrArg (·.y i i) (h.frame v g)
    simp only [groupMul_y_eq_algebraMul, t, triangularAlgebraMul_zero_diag] at this
    exact (e _ (v.2.mem S) _ g.2 i).trans (((u v i).mul_left_cancel ((mul_comm ..).trans this)).trans (c v g i))
  · simp only [e _ m _ (frob_mem _), sol_Q]
    rw [show P.mat (frob v.1) = toMat P.t (P.x (frob v.1)).y from rfl, t, Matrix.charpoly_of_upperTriangular]
    · simp [toMat]
    · intro i k (l : k < i)
      have : Gal.wt (0 : Fin n → Q) i k = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩) (if_pos ⟨le_rfl, l⟩)
      simp [toMat, l.ne', this]
  · have pw (y : Mat n Q) (k) : opow 0 y k i i = y i i ^ k := by 
      induction k with
      | zero => rw [opow, pow_zero, pow_zero]; exact Matrix.one_apply_eq i
      | succ k ih => rw [opow, pow_succ, pow_succ, ← ih]; exact triangularAlgebraMul_zero_diag (opow 0 y k) y i
    rw [e _ m _ (frob_mem _), e _ m _ (tau_mem v.2), h.chart, t]
    simp [orderPolyShift, RankInduction₂.poly, Matrix.sum_apply, pw, eval_finset_sum, RankInduction₂.Sol.dat]

theorem seed_ratios [IsDomain Q] {x : ArtinAllFields.Pt O₀ (S.Tor (n + 1)) Q} (eis : S.eis ℤ_[p] _ ≤ RingHom.ker x.zp)
    (h : ∀ i k : Fin (n + 1), (i.1 + 1 = k.1 → WeakLink S (S.ratios (RingHom.ker x.zp) i k)) ∧ (i.1 + 1 < k.1 → S.zeta ∉ S.ratios (RingHom.ker x.zp) i k)) :
    S.IsWeakSeedPoint (RingHom.ker x) ∧ S.ratios (RingHom.ker x.zp) = S.ratios (RingHom.ker x) := by
  have e : S.ratios (RingHom.ker x.zp) = S.ratios (RingHom.ker x) := funext₂ fun i l =>
    show RingHom.ker (x.zp.pull (S.glob i / S.glob l)).zp = RingHom.ker (x.pull (S.glob i / S.glob l)).zp by rw [ArtinAllFields.Pt.zp_eq_self_of_padicInt (x.zp.pull _), x.zp_pull_comm]
  have z : (p : Q) = 0 := by simpa using eis p_mem_eis
  have := RingHom.ker_isPrime x
  rw [e] at h
  refine ⟨⟨this, sup_le (by simpa) (iSup_le fun i => IU_le_ker_iff.2 (by simpa using IU_le_ker_iff.1 ((IU_le_eis_ideal i).trans eis))), fun k pos => ?_⟩, e⟩
  obtain ⟨i, e⟩ : ∃ i : Fin (n + 1), i.1 + 1 = k := ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩
  have l := (h i k).1 e
  exact ⟨i, by omega, ⟨inferInstance, by simpa, l.1, l.2, l.3⟩, fun j lt m => by_contra fun ne => (h j k).2 (by omega) m⟩

variable {𝔷 : Ideal (𝒰 O D.K n)}

theorem isCNL_quotient_of_sols_le [q : 𝔷.IsPrime] (h : sols O n S ≤ 𝔷) : IsCNL (𝒰 O D.K n ⧸ 𝔷) := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective h)

theorem diag_small (g i) : ((uS O D.K n).x g).y i i - 1 ∈ maximalIdeal _ := by
  have : (((uS O D.K n).x g).y - 1) i i ∈ maximalIdeal _ := RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal (.x g (.y i i))
  simpa using this

theorem sol_dat [IsCNL Q] [Algebra O Q] (u : 𝒰 O D.K n →ₐ[O] Q) [IsLocalHom u] (h : sols O n S ≤ RingHom.ker u) :
    (uT O D.K n).map (u.comp (data O D.K n)) = ((uS O D.K n).map u).dat ∧ rel₀ O n S ≤ RingHom.ker (u.comp (data O D.K n)) := by
  have e : (uT O D.K n).map (u.comp (data O D.K n)) = ((uS O D.K n).map u).dat := .trans (by rw [← map_data]; rfl) (RankInduction₂.Sol.dat_map _ u.toRingHom).symm
  have s := (sols_le_ker u).1 h
  have : IsLocalHom (u.comp (data O D.K n)) := ⟨fun _ k => .of_map (data O D.K n) _ (.of_map u _ k)⟩
  have k : (∀ v i, RankInduction₂.IsChar fun g => ((uS O D.K n).map u).dat.δ v g i) ∧ ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, ((uS O D.K n).map u).dat.η v i = 0 :=
    ⟨s.chr, fun v m => congrFun (s.η_zero v m)⟩
  rw [← e] at k
  exact ⟨e, (rel₀_le_ker _).2 k⟩

omit [IsScal p O] in
theorem characters_eq_of_eisenstein_le_ker [PComplete p O] (large : S.Large) {y : ArtinAllFields.Pt O (S.Tor (n + 1)) Q} (eis : S.eis O _ ≤ RingHom.ker y) {g h} (e : S.toCl g = S.art h) (i) :
    torusPointCharacters y i h = y.chr (S.glob i (S.toCl g)) := by
  have := IU_le_ker_iff.1 ((IU_le_eis_ideal i).trans eis) (h / S.sec (S.toCl g)) (show S.art _ = 1 by rw [_root_.map_div, (BaseChange₃.hypU_of_full large.toFull).artin_section, e, div_self'])
  rwa [_root_.map_div, _root_.map_div, div_eq_one] at this

variable (O₀) in
theorem ChainAt.exists_numbers {L} (c : ChainAt S L 𝔷) (large : S.Large) (wk : ∀ 𝔭, L 𝔭 → WeakLink S 𝔭) [IsCNL Q] [IsDomain Q] (u : 𝒰 O D.K n →+* Q) [l : IsLocalHom u]
    (ker : RingHom.ker u = 𝔷) : ∃ ψ, CharP Q p ∧ Purity₃.Numbers S ((uT O D.K n).map (u.comp (data O D.K n).toRingHom)) ψ ∧
      (∀ g h, S.toCl g = S.art h → ∀ i, ψ i h = u (((uS O D.K n).x g).y i i)) ∧ ∀ x : ArtinAllFields.Pt O₀ (S.Tor (n + 1)) Q, torusPointCharacters x = ψ →
      S.IsWeakSeedPoint (RingHom.ker x) ∧ ∀ i k : Fin (n + 1), i.1 + 1 = k.1 → L (S.ratios (RingHom.ker x) i k) := by
  subst ker
  obtain ⟨y₀, hy₀, H⟩ := c.chain
  have hy (g i) : (y₀.map u.kerLift).chr (S.glob i (S.toCl g)) = u (((uS O D.K n).x g).y i i) := congrArg u.kerLift (hy₀ g i)
  rw [← show RingHom.ker (y₀.map u.kerLift) = RingHom.ker y₀ from RingHom.ker_comp_of_injective _ u.kerLift_injective] at H
  generalize y₀.map u.kerLift = y at hy H
  obtain ⟨eis, link⟩ := H
  obtain ⟨_, u, rfl⟩ : ∃ (_ : Algebra O Q) (u' : 𝒰 O D.K n →ₐ[O] Q), u'.toRingHom = u := letI := (u.comp (algebraMap O _)).toAlgebra; ⟨this, ⟨u, fun _ => rfl⟩, rfl⟩
  have : IsLocalHom u := ⟨l.1⟩
  have z : (p : Q) = 0 := by simpa using eis p_mem_eis
  have hp : (p : Q) ∈ maximalIdeal Q := z ▸ zero_mem _
  have e (g h) (k : S.toCl g = S.art h) (i) : torusPointCharacters y i h = u (((uS O D.K n).x g).y i i) := by rw [characters_eq_of_eisenstein_le_ker large eis k, hy]; rfl
  have sm (i h) : (torusPointCharacters y i h).1 - 1 ∈ maximalIdeal Q := by
    obtain ⟨g, k⟩ := exists_toCl_eq_artin h
    exact fun un => diag_small (O := O) g i (.of_map u _ (by rwa [map_sub, map_one, ← e g h k]))
  obtain ⟨dat, rel⟩ := sol_dat u c.sol
  have nb := numbers_diag ((sols_le_ker u).1 c.sol) (funext c.t) (fun v g i => (RingHom.sub_mem_ker_iff u).1 (c.chr v g i))
    (fun v i => IsUnit.map u (x := ((uS O D.K n).j v).y i i) (isUnit_of_mem_nonunits_one_sub_self _ (by
      have : (((uS O D.K n).j v).y - 1) i i ∈ maximalIdeal _ := RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal (.j v (.y i i))
      simpa only [Matrix.sub_apply, Matrix.one_apply_eq, neg_sub, mem_maximalIdeal] using neg_mem this)))
    sm fun v m g d => e g _ (S.artin_loc (S.mem_primes.1 m) g d).symm
  rw [← dat] at nb
  refine ⟨torusPointCharacters y, (CharP.charP_iff_prime_eq_zero Fact.out).2 z, nb, e, fun x k => ?_⟩
  have := PComplete.of_mem _ hp
  have s : ArtinAllFields.Pt.Small p y.chr := ⟨maximalIdeal Q, inferInstance, hp, fun a => by
    rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, chr_eq, Units.coe_prod, map_prod]
    exact Finset.prod_eq_one fun i _ => (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (sm i _)⟩
  obtain rfl : x.zp = y := (ArtinAllFields.Pt.ofChr_eq _ s (RingHom.congr_fun ((padicIntHom_unique (x.zp.comp (algebraMap _ _))).trans (padicIntHom_unique _).symm)) fun a => by
    rw [← ArtinAllFields.Pt.coe_chr, x.character_padicIntPoint, chr_eq, k, chr_eq]).trans (y.ofChr_chr s)
  exact (seed_ratios eis fun i k => (link i k).imp_left (wk _ ∘ ·)).imp_right fun e i k => by rw [← e]; exact (link i k).1

end ArtinAllFields.EF.Sh.AutomorphicLocus
