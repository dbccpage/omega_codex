import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.ArcExtension
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericBlock
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O U : Type} [CommRing O] [CommRing U] [Algebra O U] {D : Setting p} {A : D.Cls} {n k b m : ℕ} {S : D.K.Lev} {E : Scal O} {R : ArtinLocalAlgebra E.κ}
  {V : ℕ → Ideal (𝔹 O D)}

theorem sat_cancel {I 𝔮 : Ideal U} (q : 𝔮.IsPrime) {u r} (hu : u ∉ 𝔮) (h : u * r ∈ sat I 𝔮) : r ∈ sat I 𝔮 :=
  let ⟨_, hv, m⟩ := (mem_sat q).1 h; (mem_sat q).2 ⟨_, q.mul_notMem hv hu, by rwa [mul_assoc]⟩

theorem jet_unit (x : Tay E U R) {u} (h : u ∉ RingHom.ker x.pt) : IsUnit (x.f u) :=
  Lat.unit_iff_r.2 ((x.res u).trans_ne ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.2 h))

theorem sat_le_ker {x : Tay E U R} {I 𝔮 : Ideal U} (q : 𝔮.IsPrime) (le : RingHom.ker x.pt ≤ 𝔮) (h : I ≤ x.ker) : sat I 𝔮 ≤ x.ker := fun _ m =>
  let ⟨_, hu, m⟩ := (mem_sat q).1 m; (jet_unit x (mt (@le _) hu)).mul_right_eq_zero.1 ((map_mul x.f _ _).symm.trans (h m))

theorem sat_eq_ker {x : Tay E U R} {I 𝔮 : Ideal U} {w} (q : 𝔮.IsPrime) (le : RingHom.ker x.pt ≤ 𝔮) (h : I ≤ x.ker) (len : ∀ j, x.f w ^ j = 0 ↔ m ≤ j) (hw : w ^ m ∈ I)
    (fib : RingHom.ker x.pt ≤ sat (.span {w} ⊔ I) 𝔮) : sat I 𝔮 = x.ker := by
  refine (sat_le_ker q le h).antisymm fun r (z : x.f r = 0) => ?_
  have key (j) (l : j ≤ m) : ∃ u ∉ 𝔮, ∃ s, u * r - w ^ j * s ∈ I := by
    induction j with
    | zero => exact ⟨1, q.one_notMem, r, by simp⟩
    | succ j ih =>
      obtain ⟨u, hu, s, m⟩ := ih (by omega)
      obtain ⟨v, hv, e⟩ := (mem_sat q).1 (@fib s (by_contra fun n => by
        have : x.f _ = 0 := h m
        simp only [map_sub, map_mul, z, mul_zero, zero_sub, neg_eq_zero, (jet_unit x n).mul_left_eq_zero, map_pow, len] at this; omega))
      obtain ⟨a, c, hc, e⟩ := Ideal.mem_span_singleton_sup.1 e
      refine ⟨_, q.mul_notMem hv hu, a, ?_⟩
      convert I.add_mem (I.mul_mem_left v m) (I.mul_mem_left (w ^ j) hc) using 1; linear_combination -w ^ j * e
  obtain ⟨u, hu, s, e⟩ := key m le_rfl
  exact (mem_sat q).2 ⟨u, hu, (I.sub_mem_iff_left (I.mul_mem_right s hw)).1 e⟩

variable [IsScal p O]
theorem blk_ideal_le (le : b + 2 * D.b ≤ n) {P : Loc D.K n U} {φ : 𝔹 O D →ₐ[O] U} (e : (uB O D).map φ = P.block D b) {I : Ideal U} (tri : ∀ {r}, r ∈ ordinaryBlockIdeal O D → φ r ∈ I)
    (bt : ∀ {r}, BlockTri D b P r → r ∈ I) (he : ∀ v g j, (P.c v g).e j ∈ I) (can : ∀ i k r, wt (blockParameter₂ b (2 * D.b) P.t) i k * r ∈ I → r ∈ I) :
    (RankInduction₂.blk D b).ideal O P ≤ I := by
  have ins {v} {i : Fin (n + 1)} (h : ¬ (RankInduction₂.blk D b).wt v i = none) : v ∈ DistinguishedWildPrimes D ∧ ∃ a : Fin (2 * D.b + 1), sh b a = i :=
    let ⟨_, h⟩ := Option.ne_none_iff_exists'.1 h
    have h := (Lo.blk_wt.1 h).1
    ⟨h.1, Summands₂.sh_surj le i h.2.1 (by omega)⟩
  have δ (v g i) : φ ((uB O D).δ v g i) = P.δ v g (sh b i) := congrArg (·.δ v g i) e
  have c (v g i k) : φ ((uB O D).c v g i k) = (P.block D b).c v g i k := congrArg (·.c v g i k) e
  refine Ideal.span_le.2 fun r (h : Cond.Eqn O _ P r) => show r ∈ I from ?_
  cases h with
  | w => rw [← show φ (uB O D).w = P.w from congrArg Blk.w e]; exact tri (Ideal.mem_sup_right (Ideal.subset_span (.inl rfl)))
  | tri v g i k o =>
    refine by_cases (fun h => bt (.tri v g i k o h)) fun h => ?_
    obtain ⟨m, i, rfl⟩ := ins (not_or.1 h).1; obtain ⟨-, k, rfl⟩ := ins (not_or.1 h).2
    have := tri (Ideal.mem_sup_right (Ideal.subset_span (.inr ⟨⟨v, m⟩, g, i, k, .inl ⟨by simpa only [Out, Fin.lt_def, Summands₂.sh_val le, add_lt_add_iff_left] using o, rfl⟩⟩)))
    simp only [c, block_c, nrm, tw] at this
    split_ifs at this <;> exact can _ _ _ this
  | chr v g i =>
    refine by_cases (fun h => bt (.chr v g i h)) fun h => ?_
    obtain ⟨m, i, rfl⟩ := ins h
    have := tri (Ideal.mem_sup_right (Ideal.subset_span (.inr ⟨⟨v, m⟩, g, i, i, .inr rfl⟩)))
    simp only [map_sub, δ, c, block_c, nrm, tw] at this
    split_ifs at this <;> simpa [toMat_apply, wt_of_le] using this
  | tors => apply he
  | wt v g i h a hg =>
    obtain ⟨m, i, rfl⟩ := ins (Option.ne_none_iff_exists'.2 ⟨_, a⟩)
    have a : (RankInduction₂.blk D 0).wt v i = some h := Lo.blk_wt.2 ⟨⟨m, by omega⟩, by rw [← (Lo.blk_wt.1 a).2, Summands₂.sh_val le]; push_cast; ring⟩
    have : (uB O D).δ ⟨v, m⟩ g i - epow O g.1 h ∈ blks O D := by
      simp only [blks, Submodule.mem_iInf]
      exact fun B _ _ _ f _ k => (RingHom.sub_mem_ker_iff f).2 ((k.wt ⟨v, m⟩ g i h a hg).trans (f.commutes _).symm)
    simpa only [map_sub, δ, epow, AlgHom.commutes] using tri (Ideal.mem_sup_left this)
  | zero _ h | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => cases h
  | cut _ _ _ _ h => obtain ⟨_, ⟨⟩, _⟩ := h

theorem blockP_mem_parallelPartIdeal (le : b + 2 * D.b ≤ n) {r} (h : r ∈ V m) : blockP O D n b r ∈ parallelPartIdeal V S m n b := by
  have e : (uB O D).map ((toK O D Empty n).comp (blockP O D n b)) = (uB O D).map (blockP O D n b) := by
    have k {B : Type} [CommRing B] (P : Pl D Empty n B) : P.toK.block D b = P.block D b := rfl
    rw [map_block le, map_blockP le, ← k, ← map_toK_eq_toK]; rfl
  rw [Ser.hom_ext (blockP O D n b) ((toK O D Empty n).comp (blockP O D n b)) fun a => by
    simpa only [Rep.blk_co_map, uB, Rep.blk_co_of] using congrArg (·.co a) e.symm]
  exact Ideal.mem_sup_right (Ideal.mem_map_of_mem (toK O D Empty n) (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ h)))

variable (S b) in
structure Onto (𝔓 𝔮 : Ideal (PlainUniversalRingEmpty O D n)) : Prop where
  le : b + 2 * D.b ≤ n
  prime : 𝔮.IsPrime
  ge : 𝔓 ≤ 𝔮
  eq : sat (conditionSolutionIdeal O 0 D.F (RankInduction₂.blk D b) S) 𝔮 = 𝔓
  blk : 𝔮.comap (blockP O D n b) = genericBlockIdeal O D
  t : ∀ j, (uP O D Empty n).t (Summands₂.ed le j) ∉ 𝔮

theorem noeth {𝔶 𝔓 : Ideal (PlainUniversalRingEmpty O D n)} {𝔠} (h : IsLocus 𝔶 𝔠 S 𝔓) : IsNoetherianRing (_ ⧸ 𝔓) :=
  FlaggedLoci.noeth (le_sup_left.trans h.min.1.2) (have := (std_zero_F (D := D) (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S); inferInstance)

variable (B : Bases O A)
theorem locus_P (n) : ∀ᶠ S in far A, ∀ b, IsLocus (B.pt 0 n) (RankInduction₂.blk D b) S (B.P 0 n b S) :=
  (Lo.eventually_far_un (B.isBase 0 n)).mono fun _ U _ => U.isLocus Lo.par_blk (Lo.blk_core.trans U.core)
theorem locus_Z (s : IsSeg D 0 n b) : ∀ᶠ S in far A, IsLocus (B.pt 0 _) (Bases.zCond D 0 n b) S (B.Z 0 n b S) :=
  (Lo.eventually_far_un (B.isBase 0 _)).mono fun _ U => U.isLocus (Lo.par_z s.le) (Lo.z_core.trans U.core)

theorem leg_iff {Φ : ℕ → Prop} : (∀ b' ∈ [b, n + 1 + b], Φ b') ↔ ∀ i, Φ (leg n b i) := by simp [leg]
theorem seg_leg (s : IsSeg D 0 n b) (i) : IsSeg D 0 (n + n + 1) (leg n b i) :=
  ⟨s.start, (s.len.add s.len).trans (dvd_of_eq (by omega)), by fin_cases i; exacts [s.block, s.len.add s.block], by have := leg_cases (n := n) (b := b) i; have := s.le; omega⟩

theorem onto_P (s : IsSeg D 0 n b) : ∀ᶠ S in far A, Onto b S (B.P 0 n b S) (B.P 0 n b S) := by
  filter_upwards [locus_P B n, B.block_P s] with S P e
  have P := P b
  exact ⟨s.le, P.min.1.1, le_rfl, (P.smooth _ P.min.1.1 le_rfl P.le P.avoids).2, e, fun j => (P.t_mem _).1⟩

theorem onto_Z (s : IsSeg D 0 n b) : ∀ᶠ S in far A, ∀ i, Onto (leg n b i) S (B.P 0 _ (leg n b i) S) (B.Z 0 n b S) := by
  filter_upwards [locus_P B (n + n + 1), locus_Z B s, B.block_Z s, B.P_le_Z s] with S P Z e le i
  have le : ∀ i, B.P 0 _ (leg n b i) S ≤ B.Z 0 n b S := Fin.forall_fin_two.2 (sup_le_iff.1 le)
  refine ⟨(seg_leg s i).le, Z.min.1.1, le i, ((P _).smooth _ Z.min.1.1 (le i) Z.le Z.avoids).2, leg_iff.1 e i, fun j h => ?_⟩
  have : leg n b i + j = n := (Z.t_mem _).1 h
  have := leg_cases (n := n) (b := b) i; have := s.le; omega

theorem exists_above (s : IsSeg D 0 n b) : ∀ᶠ S in far A, ∀ (E : Scal O) (z : _ →ₐ[O] E.Λ), IsLocalHom z → RingHom.ker z = B.Z 0 n b S → ∀ R (x : Tay E _ R),
    x.pt = z.comp (subSolutionHom O D _ 0 n) → B.P 0 n b S ≤ x.ker → ∃ y : Tay E _ R, y.pt = z ∧ RingHom.ker z ≤ y.ker ∧ x = y.comp (subSolutionHom O D _ 0 n) := by
  have h := B.isBase 0 (n + n + 1)
  have hs (s) := Lo.base_sub (Lo.off_le n s) h
  rw [show subSolutionHom O D (n + n + 1) 0 n = Lo.sb O D _ (Lo.off n false) n by rw [Lo.sb]; rfl]
  filter_upwards [locus_P B n, locus_Z B s, Lo.eventually_far_un (hs true), far_isLevel, Lo.far_across (a := 0) (b := b) h, Lo.eventually_far_un h] with S P Z U1 lev fr U E f l e R x pt hx
  rw [← e] at Z
  obtain ⟨pr, hf⟩ := Z.min.1
  replace hx := (P b).min.1.2.trans hx
  have sep {s} {x : Tay E _ R} (e : x.pt = f.comp (Lo.sb O D _ (Lo.off n s) n)) : Lo.Sep S x.prime := Lo.sep_of (hs s) lev.1 (by rw [Tay.prime, e]; exact fun _ m => Z.le m)
  obtain ⟨x', pt', hx', tie⟩ := Lo.exists_second f hf (U1.smooth.mono (RingHom.ker_isPrime _) (fun _ m => hf (Lo.pall_le_comap_sb (𝔠 := Bases.zCond D 0 n b) (𝔠' := {})
    (Lo.off_le n true) (fun _ => Lo.ends_eq) nofun nofun nofun nofun id (Ideal.mem_sup_left m))) fun _ m => Z.le m) x pt hx
  obtain ⟨y, rfl, hy, sub⟩ := Lo.exists_link f hf s.le lev.1 (h.toIsBig.mono pr Z.le) (fr _ Z.le pr hf) (fun _ m => hf ((U.rel pr hf Z.le).le m)) Z.avoids (Lo.sep_of h lev.1 Z.le)
    (cond · x' x) (Bool.forall_bool.2 ⟨pt, pt'⟩) (Bool.forall_bool.2 ⟨hx, hx'⟩) (Bool.forall_bool.2 ⟨sep pt, sep pt'⟩) tie
  exact ⟨y, rfl, (Z.smooth _ pr le_rfl Z.le Z.avoids).2.ge.trans (sat_le_ker pr le_rfl hy),
    Lo.jet_ext (pt ▸ loc_comp l _) pt hx (fun _ m => hy (Lo.first_le m)) (sep pt) sub (Lo.isSub (Lo.off_le n _) y.f.toRingHom)⟩

variable (hV : RankInduction₂.IsLocal V (genericBlockIdeal O D)) {𝔓 𝔮 : Ideal (PlainUniversalRingEmpty O D n)}
include hV

theorem hasArc_mono (h : HasArc V m) (le : k ≤ m) : HasArc V k := fun j lt e => by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
  have l : V k ⊔ parallelBlockIdeal O D ≤ Submodule.comap (LinearMap.mulLeft (𝔹 O D) ((uB O D).w ^ d)) (V (d + k) ⊔ parallelBlockIdeal O D) :=
    sup_le (fun r m => Ideal.mem_sup_left ((hV.pow_mul d k r).2 m)) fun r m => Ideal.mem_sup_right (Ideal.mul_mem_left _ _ m)
  have l : sat (V k ⊔ parallelBlockIdeal O D) (genericBlockIdeal O D) ≤ Submodule.comap (LinearMap.mulLeft (𝔹 O D) ((uB O D).w ^ d)) (sat (V (d + k) ⊔ parallelBlockIdeal O D) (genericBlockIdeal O D)) :=
    Ideal.span_le.2 fun r ⟨u, hu, m⟩ => Ideal.subset_span ⟨u, hu, by rw [LinearMap.mulLeft_apply, mul_left_comm]; exact l m⟩
  exact h (d + j) (by omega) (by rw [pow_add]; exact l e)

theorem pow_mem_parallelPartIdeal (le : b + 2 * D.b ≤ n) : (uP O D Empty n).w ^ m ∈ parallelPartIdeal V S m n b := by
  have := blockP_mem_parallelPartIdeal (S := S) le ((hV.pow_mul m 0 1).2 (by rw [hV.zero]; trivial))
  rwa [mul_one, map_pow, show blockP O D n b (uB O D).w = (uP O D Empty n).w from congrArg Blk.w (map_blockP le)] at this

theorem Onto.fibre (h : Onto b S 𝔓 𝔮) (m) : 𝔓 ≤ sat (.span {(uP O D Empty n).w} ⊔ parallelPartIdeal V S m n b) 𝔮 := by
  have q := h.prime
  have l : parallelPartIdeal V S m n b ≤ sat (.span {(uP O D Empty n).w} ⊔ parallelPartIdeal V S m n b) 𝔮 := le_sup_right.trans (le_sat q)
  have he (v g j) : ((uP O D Empty n).c v g).e j ∈ parallelPartIdeal V S m n b := Ideal.mem_sup_left (by
    simp only [plainSolutionIdeal, Ser.cut, Submodule.mem_iInf]; exact fun B _ _ _ f _ k => congrFun (k.c_e v g) j)
  have bt {B : Type} [CommRing B] {P : Pl D Empty n B} {f : B →+* B} (e : P.map f = P.toK) {r} (h : BlockTri D b P.toLoc r) : f r = r ∨ ∃ v g j, (P.c v g).e j = r := by
    cases h with
    | tri v g i k => exact .inl (congrArg (fun P => (P.c v g).y i k) e)
    | chr v g i => exact .inl ((map_sub f _ _).trans (congrArg (fun P => (P.c v g).y i i - P.δ v g i) e))
    | tors => exact .inr ⟨_, _, _, rfl⟩
  intro r hr
  obtain ⟨u, hu, e⟩ := (mem_sat q).1 (h.eq.ge hr)
  refine sat_cancel q hu (sup_le (le_sup_left.trans l) (blk_ideal_le h.le (map_blockP h.le) (fun {r} t => ?_) (fun t => l ?_) (fun v g j => l (he v g j))
    fun i k r => sat_cancel q (𝔮.primeCompl.prod_mem fun j _ => ?_)) e)
  · obtain ⟨u, hu, s, e⟩ := hV.flatAt m r (hV.one.ge (triB_le_ordB t))
    refine (mem_sat q).2 ⟨blockP O D n b u, fun m => hu (h.blk.le m), Ideal.mem_span_singleton_sup.2 ⟨blockP O D n b s, _, blockP_mem_parallelPartIdeal h.le e, ?_⟩⟩
    rw [map_sub, map_mul, map_mul, show blockP O D n b (uB O D).w = (uP O D Empty n).w from congrArg Blk.w (map_blockP h.le), mul_comm, add_sub_cancel]
  · obtain e | ⟨v, g, j, rfl⟩ := bt (f := (toK O D Empty n).toRingHom) map_toK_eq_toK t
    exacts [by rw [← e]; exact Ideal.mem_sup_right (Ideal.mem_map_of_mem (toK O D Empty n) (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span t)))), he v g j]
  · split; exacts [by rw [Summands₂.blockParameter_eq h.le]; exact h.t j, one_mem _]

theorem Onto.ker (h : Onto b S 𝔓 𝔮) {x : Tay E _ R} (e : RingHom.ker x.pt = 𝔓) (le : parallelPartIdeal V S m n b ≤ x.ker) (len : ∀ j, x.sol.w ^ j = 0 ↔ m ≤ j) :
    sat (parallelPartIdeal V S m n b) 𝔮 = x.ker := sat_eq_ker h.prime (e.trans_le h.ge) le len (pow_mem_parallelPartIdeal hV h.le) (e.trans_le (h.fibre hV m))

theorem arc_at (h : HasArc V m) (pos : 0 < m) {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (l : IsLocalHom z) (e : (RingHom.ker z).comap (blockP O D n b) = genericBlockIdeal O D) :
    ∃ (R : _) (y : Tay E _ R), y.pt = z.comp (blockP O D n b) ∧ IsArc m y ∧ V m ⊔ parallelBlockIdeal O D ≤ y.ker :=
  let ⟨_, hu, h⟩ := h.exists_arc hV pos; h E _ (loc_comp l _) e.ge fun m => hu (e.le m)

theorem exists_generic (s : IsSeg D 0 n b) : ∀ᶠ S in far A, ∀ m, HasArc V m → 0 < m →
    ∃ (E : Scal O) (R : _) (x : Tay E _ R), RingHom.ker x.pt = B.P 0 n b S ∧ parallelPartIdeal V S m n b ≤ x.ker ∧ ∀ j, x.sol.w ^ j = 0 ↔ m ≤ j := by
  filter_upwards [locus_P B n, B.block_P s, Lo.eventually_far_un (B.isBase 0 n)] with S P e U m h pos
  replace P := P b
  generalize B.P 0 n b S = 𝔓 at *
  obtain ⟨pr, ge⟩ := P.min.1
  have := noeth P
  obtain ⟨E, z, l, rfl, -⟩ := exists_scal (p := p) (𝔭 := 𝔓) P.p_mem.1 Polynomial.monic_one
  obtain ⟨R, y, pt, a, le⟩ := arc_at hV h pos l e
  obtain ⟨x, pt, c, w⟩ := exists_parallelPartIdeal_le_ker l (.of l std_zero_F ge) s.le pt a P.avoids (le_sup_right.trans le) ge
    (space_sols l std_zero_F (U.smooth.mono pr (le_sup_left.trans ge) P.le)) (fun j => (P.t_mem j).1) (le_sup_left.trans le)
  exact ⟨E, R, x, by rw [pt], c, by rw [w]; exact a.len⟩

theorem eventually_parallelPartIdeal_le (s : IsSeg D 0 n b) : ∀ᶠ S in far A, ∀ m, HasArc V m → 0 < m → parallelPartIdeal V S m n b ≤ B.P 0 n b S :=
  (exists_generic B hV s).mono fun _ h m a pos r hr =>
    let ⟨E, _, x, e, le, _⟩ := h m a pos
    e.le ((FaithfulSMul.algebraMap_eq_zero_iff E.Λ E.κ).1 (by rw [← x.res, show x.f r = 0 from le hr, map_zero]))

theorem sat_one (s : IsSeg D 0 n b) : ∀ᶠ S in far A, HasArc V 1 → sat (parallelPartIdeal V S 1 n b) (B.P 0 n b S) = B.P 0 n b S := by
  filter_upwards [eventually_parallelPartIdeal_le B hV s, onto_P B s] with S le o a
  exact (sat_le o.prime (le 1 a one_pos) le_rfl).antisymm ((o.fibre hV 1).trans (sat_mono
    (sup_le ((Ideal.span_singleton_le_iff_mem _).2 (by simpa only [pow_one] using pow_mem_parallelPartIdeal (m := 1) (S := S) hV s.le)) le_rfl) le_rfl))

end ArtinAllFields.EF.LocalAtP.RealPair
