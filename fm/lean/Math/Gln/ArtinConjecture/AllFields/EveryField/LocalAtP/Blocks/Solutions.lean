import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.JetLifting
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericArcClosure
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericBlock
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.LocalBlocks₂
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open RealPair (locAt)
variable {E : Scal O} {R : ArtinLocalAlgebra E.κ} {V : ℕ → Ideal (𝔹 O D)} {m b : ℕ} {B : Type} [CommRing B] {𝔠 : Cond D.K}

theorem sh_id : (sh 0 : Fin (n + 1) → Fin (n + 1)) = id := by funext i; simp [sh]

theorem block_tri {Q : Loc D.K (2 * D.b) B} (h : ∀ (v : DistinguishedWildPrimes D) g, Lo.ys Q v g ∈ Gal.tri _ B (up v.1.1)) : Q.block D 0 = ⟨Q.w, fun v => Q.δ v, fun v => Lo.ys Q v⟩ :=
  Blk.ext rfl (by simp only [Loc.block, sh_id]; rfl) ((congrArg Blk.c (block_flag (t := Q.t) h)).trans (funext₂ fun _ _ => nm_diag_self _))

theorem sat_jets {U : Type} [CommRing U] [Algebra O U] {I 𝔮 : Ideal U} (q : 𝔮.IsPrime) (n : IsCNL (U ⧸ I)) (J : ℕ → Ideal U) (l : ∀ k, I ≤ J k) (m : ℕ) :
    ∃ u ∉ 𝔮, ∀ (E : Scal O) (R) (x : Tay E U R), x.pt u ≠ 0 → ∀ k ≤ m, J k ≤ x.ker → sat (J k) 𝔮 ≤ x.ker := by
  choose u hu H using fun k => unif q inferInstance (l k)
  refine ⟨∏ k ≤ m, u k, fun h => let ⟨k, _, h⟩ := q.prod_mem_iff.1 h; hu k h, fun E R x ne k le c r m => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at ne
  exact sat_le_ker x c (Ideal.subset_span ⟨u k, ne k (Finset.mem_Iic.2 le), H k r m⟩)

theorem unmixed (h : RankInduction₂.IsLocal V (genericBlockIdeal O D)) (B : Bases O A) (s : IsSeg D 0 n b) (m) : ∀ᶠ S in far A, ∀ 𝔮, RealPair.Onto b S (B.P 0 n b S) 𝔮 → ∃ u ∉ 𝔮,
    ∀ (E : Scal O) (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ), z u ≠ 0 → ∀ k ≤ m, HasArc V k → ∀ {R} (x : Tay E (PlainUniversalRingEmpty O D n) R), x.pt = z → parallelPartIdeal V S k n b ≤ x.ker →
      sat (parallelPartIdeal V S k n b) (B.P 0 n b S) ≤ x.ker := by
  filter_upwards [RealPair.exists_generic B h s, RealPair.onto_P B s, Lo.eventually_far_un (B.isBase 0 n)] with S gen o un 𝔮 o'
  obtain ⟨u, hu, H⟩ := sat_jets (O := O) o'.prime un.smooth.isCompleteNoetherianLocal_quotient₄ (fun k => parallelPartIdeal V S k n b) (fun _ => by rw [parallelPartIdeal]; exact le_sup_left) m
  refine ⟨u, hu, ?_⟩
  intro E z ne k le a R x pt c
  rw [← pt] at ne
  obtain rfl | pos := k.eq_zero_or_pos
  · have := RealPair.pow_mem_parallelPartIdeal (m := 0) (S := S) h s.le
    rw [pow_zero, ← Ideal.eq_top_iff_one] at this
    exact le_top.trans (this.ge.trans c)
  obtain ⟨_, _, y, e, l, len⟩ := gen k a pos
  rw [o.ker h e l len, ← o'.ker h e l len]
  exact H E R x ne k le c

variable {z : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] E.Λ} (l : IsLocalHom z) (ge : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ RingHom.ker z)
include l ge

theorem block_comps : z.comp (blockP O D _ 0) = (z.comp (comps O D _)).comp (bL O D) := by
  have := RealPair.loc_comp l (blockP O D _ 0)
  have e : (uQ O D Empty _).map (comps O D (2 * D.b)) = { (uP O D Empty _).toLoc with t := 0 } := by
    rw [comps, Lo.map_comp, Lo.map_plainLocalToUniversal]
    refine congrArg (fun P : Pl D _ _ _ => P.toLoc) (Pl.map_hom (O := O) (P := { uP O D Empty (2 * D.b) with t := 0 }) fun a => ?_)
    have := Pl.uP_mem' (O := O) (D := D) (J := Empty) a
    rcases a with ((_ | _ | _) | _ | _ | _) | _
    exacts [this, zero_mem _, this, this, this, this, this]
  have t (v : DistinguishedWildPrimes D) (g) : Lo.ys (locAt z) v g ∈ Gal.tri _ E.Λ (up v.1.1) := fun i k o => RealPair.eqn_of ge (.tri v.1 g i k o)
  have : IsLocalHom (algebraMap O E.Λ) := ⟨fun a u => by simpa using (IsUnit.of_map z (algebraMap O _ a) (by rwa [z.commutes])).map (Ser.const O)⟩
  refine algHom_ext_of_block_eq ((RealPair.map_block (by omega) z).trans ?_)
  rw [bL, bk_comp_hom_eq_map (small_iff.1 (Rep.block_mem D RealPair.uQ_co_mem_maximalIdeal (by omega))), block_map]
  show _ = (((uQ O D Empty _).map (comps O D _)).map z).block D 0
  rw [e, block_tri t, block_tri]
  exacts [rfl, t]

variable (h : RankInduction₂.IsLocal V (genericBlockIdeal O D))
include h

set_option maxHeartbeats 800000 in
theorem on_c (gb : genericBlockIdeal O D ≤ RingHom.ker (z.comp (blockP O D _ 0))) (x : Tay E _ R) (pt : x.pt = z.comp (toK O D Empty _)) (le : conditionSolutionIdeal O 0 D.K.G {} S ≤ x.ker)
    (c : x.sol.toPar = x.const.toPar) : onC V S (m + 1) _ 0 ≤ x.ker := by
  have s : RealPair.Sols S D.K.G R x _ := ⟨pt, le_sup_left.trans le⟩
  have pl := (s.isPlainSolution_of_sols (RealPair.loc_comp l _) RealPair.std_zero_K_G).toIsPlainLocalData
  have id : Cond.ideal O {} x.sol.toLoc = ⊥ := (Lo.ideal_le_ker x.f).1 (le_sup_right.trans le)
  have fl := Lo.flag_of id pl.c_one (fun v => (RealPair.hom_tw.1 (RealPair.hom_nrm pl v)).2.1) pl.c_cont pl.δ_tors
  have t : ordinaryBlockIdeal O D ≤ RingHom.ker (x.pt.comp (blockP O D _ 0)) := by
    have : (toK O D Empty _).comp (blockP O D (2 * D.b) 0) = blockP O D _ 0 := by
      rw [blockP, RealPair.block_comp (P := (uP O D Empty (2 * D.b)).toLoc) (by omega) (fun a => Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := 2 * D.b) (.inl (.loc a)))
        (congrArg (fun P : Pl D _ _ _ => P.toLoc) RealPair.map_toK_eq_toK)]
      generalize uP O D Empty (2 * D.b) = P
      exact congrArg _ rfl
    rw [pt, AlgHom.comp_assoc, this]; exact le_sup_left.trans (triangular_sup_parallel_le_genericBlockIdeal.trans gb)
  have e₁ : bk (x.comp (blockP O D _ 0)).f = x.sol.block D 0 := RealPair.map_block (by omega) x.f
  have e₂ : bk (cst R (x.pt.comp (blockP O D _ 0))).f = x.const.block D 0 := RealPair.map_block (by omega) ((Algebra.algHom O E.Λ R).comp x.pt)
  have e₃ := block_tri (D := D) (Q := x.sol.toLoc) fun v => (fl.loc v.1).tri
  obtain ⟨y, py, bl, e⟩ := exists_with (cst R (x.pt.comp (blockP O D _ 0))) (RealPair.loc_comp (pt ▸ RealPair.loc_comp l _) _) ((le_sup_left.trans t).trans cst_ker)
    (c := (x.sol.block D 0).c) (fun v => by rw [e₃]; exact ⟨(fl.loc v).mul, (fl.loc v).cont⟩) fun v g => by
      rw [← e₁]; ext i k; exact (x.res _).trans (Lat.r_const _).symm
  replace e : bk y.f = x.sol.block D 0 := by
    rw [e, e₂]; exact Blk.ext (congrArg Par.w c).symm (funext₃ fun v g i => (congrArg (·.δ v g (sh 0 i)) c).symm) rfl
  have chr (v g i) := sub_eq_zero.1 (id.le (Cond.Eqn.mem (.chr v g i)))
  have ty : ordinaryBlockIdeal O D ≤ y.ker := (triangularBlockIdeal_le_ker_iff y.f).2 ⟨bl, by rw [e, e₃]; exact ⟨id.le (Cond.Eqn.mem .w), fun v g => (fl.loc v).tri g, fun v => chr v⟩⟩
  refine s.onC (RealPair.loc_comp l _) ⟨⟨pl.c_e, fun v g i k le _ => ?_⟩, by omega, y,
    (le_ordinaryBlockIdeal h).trans ((sat_ordinaryBlockIdeal (RingHom.ker_isPrime y.pt) (ty.trans (ker_le y)) (by simpa using p_ne E)).ge.trans (sat_le_ker y ty)), e⟩
  have tri := (fl.loc v).tri g
  rw [RealPair.nrm, RealPair.tw]
  obtain rfl | lt := le.eq_or_lt
  · rw [if_pos (Eq.refl k)]; cases up v.1 <;> exact chr v g k
  · rw [if_neg lt.ne']; cases u : up v.1 <;> rw [u] at tri
    exacts [tri k i lt, tri i k lt]

theorem exists_sol (sp : RealPair.Space D.F (RealPair.Sols S D.F · · z)) (t : ∀ j, (locAt z).t j ≠ 0) (y : Tay E (𝔹 O D) R) (pt : y.pt = z.comp (blockP O D _ 0))
    (mem : V m ⊔ parallelBlockIdeal O D ≤ y.ker) : ∃ x : Tay E _ R, x.pt = z ∧ parallelPartIdeal V S m _ 0 ≤ x.ker ∧ x.comp (blockP O D _ 0) = y ∧ ∀ v ∉ DistinguishedWildPrimes D, x.sol.δ v = x.const.δ v := by
  obtain ⟨mem, par⟩ := sup_le_iff.1 mem
  have ly : IsLocalHom y.pt := pt ▸ RealPair.loc_comp l _
  have bl := (h.ge _).trans mem
  have le : 0 + 2 * D.b ≤ 2 * D.b := by omega
  have fl := RealPair.IsFlaggedDatum.of l RealPair.std_zero_F ge
  have sm {B : Type} [CommRing B] (M : Mat (2 * D.b) B) : Summands₂.sm 0 (2 * D.b) M = M := show M.submatrix _ _ = _ by rw [sh_id]; rfl
  have J := jet_blk y ly bl
  have N := fl.isPlLoc (w := (bk y.f).w) (t := 1) (Y := RealPair.yb y) (fun v m => by
    unfold RealPair.yb RealPair.nb; simp only [dif_pos m]
    exact RealPair.hom_tw.2 ⟨J.one ⟨v, m⟩, fun a b => (J.mul ⟨v, m⟩ a b).trans (RealPair.omul_one_eq_mul ..).symm, (isBlockRepresentation_jet y ly bl ⟨v, m⟩).cont⟩) fun v m _ => RealPair.link_yb_of_parB_le_ker par m
  have res : (RealPair.near (locAt z) (bk y.f).w 1 (RealPair.yb y)).map R.r = (locAt z).map (algebraMap _ _) := by
    refine (RealPair.near_map (R' := Form.base E.κ) R.r).trans ?_
    rw [show R.r (bk y.f).w = 0 from (y.res _).trans (by rw [pt, show z.comp _ _ = 0 from (congrArg Blk.w (RealPair.map_block le z)).trans fl.w, map_zero])]
    exact fl.const (R := Form.base E.κ) (fun j => by rw [if_neg (t j)]; exact map_one R.r) fun v m g => (RealPair.yb_map_eq_sm_nrm_map fl le pt m g).trans (by rw [sm]; rfl)
  have tri := fl.tri (b := 0) (w := (bk y.f).w) (t := 1) (Y := RealPair.yb y) (by intros; omega)
  have bc : ((RealPair.near (locAt z) (bk y.f).w 1 (RealPair.yb y)).block D 0).c = (bk y.f).c := by
    rw [RealPair.block_near le (funext fun j => Summands₂.blockParameter_eq le _ j)]
    funext v g; simp only [sm, RealPair.yb, RealPair.nb, dif_pos v.2, RealPair.tw_tw]
  have cst : (RealPair.near (locAt z) (bk y.f).w 1 (RealPair.yb y)).toPar = ⟨(bk y.f).w, fun v g i => algebraMap _ _ ((locAt z).δ v g i)⟩ := rfl
  generalize RealPair.near _ _ _ (RealPair.yb y) = L at N res tri bc cst
  obtain ⟨δ, on, off⟩ : ∃ δ : ∀ v : WildPrime D.K, Dec v.1 → Fin (2 * D.b + 1) → R, (∀ v m, δ v = (bk y.f).δ ⟨v, m⟩) ∧ ∀ v ∉ DistinguishedWildPrimes D, δ v = L.δ v :=
    ⟨fun v => if m : v ∈ DistinguishedWildPrimes D then (bk y.f).δ ⟨v, m⟩ else L.δ v, fun _ m => dif_pos m, fun _ m => dif_neg m⟩
  have chr (v i) : (∀ a b, δ v (a * b) i = δ v a i * δ v b i) ∧ IsCont E.Λ (δ v · i) ∧ ∀ g : Dec v.1, g.1 ∈ Tors v.1 → δ v g i = 1 := by
    by_cases m : v ∈ DistinguishedWildPrimes D
    · obtain ⟨B, _, Q, _, k, -, e⟩ := exists_lat y ly bl
      have k := k.chr ⟨v, m⟩ i
      rw [on v m, ← e]
      exact ⟨fun a b => congrArg B.val (k.mul a b), (Lat.cont_iff B).1 k.cont, fun g t => congrArg B.val (k.tors g t)⟩
    · rw [off v m]; exact ⟨fun a b => N.δ_mul v a b i, N.δ_cont v i, fun g => N.δ_tors v g i⟩
  obtain ⟨x, s, -, e⟩ := sp.lift (R' := Form.base E.κ) (f := R.r) (L := { L with δ := δ }) (RealPair.sols_const ge) Lo.r_onto
    ⟨fun v a b i => (chr v i).1 a b, fun v i => (chr v i).2.1, fun v g i => (chr v i).2.2 g, N.c_e, N.c_one, N.c_mul, N.c_cont, fun v c g k e => ⟨(N.link v c g k e).1, by
      dsimp only
      by_cases m : v ∈ DistinguishedWildPrimes D
      · rw [on v m, on _ ((Lo.base_mem_VV_iff v).2 m), ← Lo.pull_iff.2 e, ← map_inv, ← apply_ite (Lo.pull v)]
        exact (congrArg (·.δ ⟨v, m⟩ g) ((parallelBlockIdeal_le_ker_iff y.f).1 par)).symm
      · rw [off v m, off _ (mt (Lo.base_mem_VV_iff v).1 m)]; exact (N.link v c g k e).2⟩⟩
    (Eq.trans (b := L.map R.r) (Loc.ext rfl (funext₃ fun v g i => show R.r (δ v g i) = R.r (L.δ v g i) by
      by_cases m : v ∈ DistinguishedWildPrimes D
      · have : z.comp (blockP O D _ 0) ((uB O D).δ ⟨v, m⟩ g i) = (locAt z).δ v g (sh 0 i) := congrArg (·.δ ⟨v, m⟩ g i) (RealPair.map_block le z)
        rw [on v m, cst, Blk.map_δ, y.res, pt, this, sh_id]; exact (Lat.r_const _).symm
      · rw [off v m]) rfl rfl) res)
  have eb : bk y.f = x.sol.block D 0 := by
    rw [e]; exact Blk.ext (congrArg Par.w cst).symm (funext fun v => by simp only [Loc.block, sh_id]; exact (on v v.2).symm) bc.symm
  refine ⟨x, s.pt, s.parallelPartIdeal_le_ker l ⟨?_, le, y, mem, eb⟩, RealPair.block_eq le (s.pt ▸ l) eb, fun v m => ?_⟩ <;> rw [e]
  · refine ⟨tri.e, fun v g i k a b => ?_⟩
    dsimp only; rw [off v (mt b (by omega))]; exact tri.low v g i k a b
  · refine (off v m).trans ?_
    rw [cst, ← s.pt]; rfl

end ArtinAllFields.EF.LocalAtP.LocalBlocks₂
