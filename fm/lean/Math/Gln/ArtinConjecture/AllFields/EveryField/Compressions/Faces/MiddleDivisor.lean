import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GenericSummands
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.GermDescent
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FlatRibbon
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}
section
variable {R R' : Type} [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R'] {P : Loc D.K n R} {𝔠 : Cond D.K}

theorem zeros_le {I Z} (l : 𝔠.ideal O P ≤ I) (t : ∀ j : Fin n, j.1 ∈ Z → P.t j ∈ I) : Cond.ideal O { 𝔠 with zero := Z } P ≤ I := by
  have m {r} (h : 𝔠.Eqn O P r) := l h.mem
  refine Ideal.span_le.2 fun r (e : Cond.Eqn O _ _ r) => ?_
  cases e
  exacts [m .w, m (.tri _ _ _ _ ‹_›), m (.chr ..), m (.tors _ _ _ ‹_›), m (.wt _ _ _ _ ‹_› ‹_›), t _ ‹_›, m (.cut _ _ _ _ ‹_›), m (.half _ _ _ _ ‹_› ‹_›),
    m (.tie _ _ _ _ ‹_›), m (.modp _ ‹_› ‹_›)]

def Differ (P : Loc D.K n R) (i k : Fin (n + 1)) (I : Ideal R) : Prop := ∀ v, ∃ g, P.δ v g i - P.δ v g k ∉ I
theorem differ_comap {f : R →ₐ[O] R'} {Q} (e : P.map f = Q) {i k} {I : Ideal R'} : Differ P i k (I.comap f) ↔ Differ Q i k I := by
  subst e; simp only [Differ, Ideal.mem_comap, map_sub]; rfl
theorem Differ.par {i k I} (h : Differ P i k I) (l : 𝔠.ideal O P ≤ I) : Differ (Lo.parLoc P) i k I := fun v => by
  obtain ⟨g, ne⟩ := h (base D v)
  have c (i) := l (Cond.Eqn.chr _ g i).mem
  obtain ⟨g, rfl⟩ := Lo.pull_onto g
  refine ⟨if up v.1 then g else g⁻¹, fun m => ne ?_⟩
  convert add_mem (sub_mem m (c i)) (c k) using 1
  by_cases u : up v.1 <;> simp [Lo.parLoc, Lo.flag, Lo.par, Lo.ys, u]

variable {i k : Fin (n + n + 1 + 1)} (ne : k.1 % (n + 1) ≠ i.1 % (n + 1))
include ne
theorem differ_diag (h : 𝔠.Valid (n + n + 1)) : Differ (uL O D.K _) i k (𝔠.diag.loc O _) := fun v => by
  have q := h.prime_diag (O := O) D.f1
  obtain ⟨B, _, _, _, f, _, ker, dom, -⟩ := JetLifting.exists_quot (p := p) (I := locs O D.K (n + n + 1)) (J := 𝔠.diag.loc O _) inferInstance le_sup_left q.ne_top
  have := dom q
  have := JetLifting.local_alg (p := p) f
  refine ⟨⟨frob v.1, frob_mem _⟩, fun e => ?_⟩
  choose ν a b using FlaggedLoci.exists_unram (F := D.K)
  obtain ⟨u, hu, H⟩ := Cond.Valid.exists_tan (𝔠 := 𝔠.diag) ⟨h.gap, h.tie⟩ D.f1 q le_rfl (h.avoids D.f1)
  obtain ⟨d, hd, -, x⟩ := H f ker.ge 0 (fun w g m => if m.1 % (n + 1) = i.1 % (n + 1) then algebraMap O B (padicIntHom p O (ν w.1 g).toAdd) else 0)
    ⟨fun _ _ => rfl, fun w g g' => by ext m; simp [ite_add_ite], fun w m => by
      split_ifs; exacts [(IsCont.padic IsScal.p_mem (padicIntHom p O) (continuous_toAdd.comp (ν w.1).continuous)).localHom (algebraMap O B), .const 0],
      fun w g m => by ext; simp [Pres.hom_tors _ m], fun w g m _ e => by simp [a _ g e], fun w m g j => by
      rw [sh, Fin.val_ofNat, Nat.mod_mod_of_dvd _ ⟨2, by omega⟩, show (n + n + 1) / 2 = n by omega, Nat.add_mod_left]⟩
  refine ((Group.isUnit ⟨frob v.1, frob_mem _⟩).map (FlaggedLoci.chr ker.ge v i)).ne_zero ?_
  simpa [x, b, ne, show f u ≠ 0 from fun z => hu (ker.le z), FlaggedLoci.chr_apply] using hd.2 _ e

theorem differ_par {𝔭 : Ideal (PlainUniversalRingEmpty O D (n + n + 1))} {X} (U : Lo.IsUnobstructedBasePoint 𝔭 X S) (c : IsPar 𝔠 (n + n + 1)) (l : 𝔠.ideal O (uP O D Empty _).toLoc ≤ 𝔭) :
    Differ (uP O D Empty _).toLoc i k (parallelLocus 0 𝔭 𝔠 S) := by
  obtain ⟨_, q, dg, -, -, e, rfl⟩ := U.exists_diag c l
  have := (differ_diag (O := O) ne c.1).par (𝔠 := 𝔠.diag) (O := O) le_sup_right
  rw [← differ_comap Lo.map_ret, ← Lo.ploc_eq_comap_ret c.diag, ← e, differ_comap Lo.map_plainLocalToUniversal] at this
  exact fun v => (this v).imp fun _ => mt (sat_le q (Lo.pall_le_pall_diag.trans dg) le_rfl ·)
end

theorem sub_δ {c k} (l : c + k ≤ n) (v g i) : subMap O D.K n c k ((uS O D.K k).δ v g i) = (uS O D.K n).δ v g (sh c i) := congrArg (·.δ v g i) (map_subMap (O := O) l)

theorem nice_summand {c k} (l : c + k ≤ n) {I 𝔮 𝔶 : Ideal (𝒰 O D.K n)} (N : RankInduction₂.Nice I 𝔮 𝔶) : RankInduction₂.Nice (RankInduction₂.summand I c k) (RankInduction₂.summand 𝔮 c k) (RankInduction₂.summand 𝔶 c k) :=
  ⟨N.prime.comap _, Ideal.comap_mono N.ge, Ideal.comap_mono N.le, fun v i j ne => (N.avoids v ((Summands₂.sh_inj l).ne ne)).imp fun g h m => h <| by
    have := Ideal.mem_comap.1 m
    rwa [map_sub, map_mul, sub_δ l, sub_δ l, FlaggedLoci.map_epow] at this⟩

theorem nice_sub {𝔭 : Ideal (PlainUniversalRingEmpty O D n)} {X 𝔶} {𝔠 𝔠' : Cond D.K} (U : Lo.IsUnobstructedBasePoint 𝔭 X S) (ba : JetLifting.Based S) (V : IsUnobstructed₃ 𝔶 S) (l : LocalAtP.Lifts 𝔶 𝔭) (c : IsPar 𝔠 n)
    (le : 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔭) (v : 𝔠'.Valid n) (h : 𝔠'.ideal O (uS O D.K n).toLoc ≤ 𝔠.ideal O (uS O D.K n).toLoc) :
    letI 𝔮 := JetLifting.lifts S ((parallelLocus 0 𝔭 𝔠 S).comap (toK O D Empty n)); RankInduction₂.Nice (𝔠'.locus 𝔶 S) 𝔮 𝔶 ∧ LocalAtP.Lifts 𝔮 (parallelLocus 0 𝔭 𝔠 S) :=
  (JetLifting.nice_par U ba V l c le).imp_left fun N =>
    { N with ge := (locus_mono h le_rfl V V v ⟨c.1, le_sup_right.trans ((JetLifting.all_le (JetLifting.pall_le_comap_toK (U.isLocus c le).min.1.2)).trans N.le)⟩).trans N.ge }

theorem exists_zeros {𝔭 : Ideal (PlainUniversalRingEmpty O D n)} {X} {𝔠 : Cond D.K} (U : Lo.IsUnobstructedBasePoint 𝔭 X S) (c : IsPar 𝔠 n) (l : 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔭) : ∃ 𝔡 : Cond D.K, IsPar 𝔡 n ∧
    𝔡.ideal O (uP O D Empty n).toLoc ≤ 𝔭 ∧ 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔡.ideal O (uP O D Empty n).toLoc ∧ (∀ j, j ∈ 𝔡.zero) ∧ (𝔡.modp → 𝔠.modp) :=
  ⟨{ 𝔠 with zero := .univ }, ⟨⟨c.gap, c.tie⟩, c.wt, c.cut, c.mem⟩, zeros_le l fun j _ => U.core (Ideal.mem_sup_left (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j trivial)))),
    zeros_le (𝔠 := { 𝔠 with zero := .univ }) (Z := 𝔠.zero) le_rfl fun j _ => Cond.Eqn.mem (.zero j trivial), fun _ => trivial, id⟩

theorem univ_le {𝔠 : Cond D.K} (h : ∀ j, j ∈ 𝔠.zero) : Cond.ideal O { zero := .univ } (uS O D.K n).toLoc ≤ 𝔠.ideal O (uS O D.K n).toLoc :=
  zeros_le (𝔠 := {}) (Z := .univ) (JetComparison.nil_le (O := O) (n := n) (𝔠 := 𝔠)) fun j _ => Cond.Eqn.mem (.zero j (h _))
theorem std_univ : Cond.Std (D := D) { zero := .univ } n (n + 1) := ⟨JetComparison.std_nil.1, nofun⟩

theorem nice_univ {c k} (l : c + k ≤ n) {𝔶 : Ideal (𝒰 O D.K n)} (y : IsBase A 𝔶) : ∀ᶠ S in far A, ∀ 𝔯, RankInduction₂.Nice (Cond.locus { zero := .univ } 𝔶 S) 𝔯 𝔶 →
    RankInduction₂.Nice (Cond.locus { zero := .univ } (RankInduction₂.summand 𝔶 c k) S) (RankInduction₂.summand 𝔯 c k) (RankInduction₂.summand 𝔶 c k) := by
  filter_upwards [y.eventually_isUnobstructed, y.summand_locus l] with S V su 𝔯 N
  have e := su { zero := .univ } (V.at_of_std std_univ) rfl fun _ _ _ => trivial
  rw [show Cond.shift (F := D.K) { zero := .univ } c = { zero := .univ } from rfl] at e
  exact { nice_summand l N with ge := e.ge.trans (nice_summand l N).ge }

theorem edgeDivisor_ribbon {V : ℕ → Ideal (𝔹 O D)} (hV : RankInduction₂.IsLocal V (genericBlockIdeal O D)) (𝔜 : Chain O A) (C : Cut n) (h : b + 2 * D.b ≤ C.k) : ∀ᶠ S in far A,
    letI 𝔦 := (edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt 0 n) S
    ∃ G, IsRibbon (uS O D.K n).w G 𝔦 ∧ FlatAt (uS O D.K n).w (galois V (𝔜.pt 0 n) (C.c + b) S) 𝔦 ∧ ∀ m, galois V (𝔜.pt 0 n) (C.c + b) S m ⊔ RankInduction₂.tIdeal O D n {C.edge} ≤ G m ∧
      galois V (𝔜.pt C.c C.k) b S m ≤ (G m).comap (C.constituentSubMap O _) ∧ 𝔦.comap (C.other O _) ≤ (G m).comap (C.other O _) := by
  filter_upwards [(𝔜.base 0 n).eventually_isUnobstructed, (𝔜.base (0 + C.c') C.k').eventually_isUnobstructed, 𝔜.edgeDivisor_summands 0 C h] with S U U₂ ⟨e₁, e₂⟩
  rw [zero_add] at e₁
  obtain ⟨G, R, hG⟩ := hV.ribbon_edgeDivisor U C h
  have l₁ (m) : galois V (𝔜.pt C.c C.k) b S m ≤ (G m).comap (C.constituentSubMap O _) := Branches₂.sat_le_comap R (C.constituentSubMap O D.K).toRingHom (hG m).2.1 e₁.le
  have l₂ (m) : Cond.locus {} (𝔜.pt (0 + C.c') C.k') S ≤ (G m).comap (C.other O _) :=
    Branches₂.sat_le_comap R (C.other O D.K).toRingHom (hG m).2.2 (e₂.le.trans (U₂.locus_le_diag (U₂.at_of_std Branches₂.std_sheet)))
  have fl := Branches₂.flat_at ⟨hV.1, hV.ge, hV.flat⟩ U (show C.c + b + 2 * D.b ≤ n by have := Summands₂.cut_le C; omega) (Branches₂.std_edgeDivisor _ C.edge) (fun _ => rfl) id (j := C.edge) rfl
    (by cases c : C.first <;> simp only [Cut.c, Cut.edge, c, cond] <;> omega)
  exact ⟨G, R, fl, fun m => ⟨(hG m).1, l₁ m, e₂.trans_le (l₂ m)⟩⟩

theorem half_edge (σ) : (Cut.half n σ).edge = n := by cases σ <;> rfl

section
variable {𝔜 : Chain O A} {B : Bases O A} (h : B.Under 𝔜) (s : IsSeg D 0 n b) (σ : Bool)
include h s

theorem nice_Z : ∀ᶠ S in high A, letI 𝔮 := JetLifting.lifts S ((B.Z 0 n b S).comap (toK O D Empty _))
    RankInduction₂.Nice ((edgeDivisor D ((Cut.half n σ).c + b) (Cut.half n σ).edge).locus (𝔜.pt 0 (n + n + 1)) S) 𝔮 (𝔜.pt 0 _) ∧ LocalAtP.Lifts 𝔮 (B.Z 0 n b S) := by
  filter_upwards [high_le (Lo.eventually_far_un (B.isBase 0 (n + n + 1))), high_le (𝔜.base 0 (n + n + 1)).eventually_isUnobstructed, high_le JetLifting.far_based] with S (U : Lo.IsUnobstructedBasePoint _ _ _) V B
  exact nice_sub U B V (h 0 _) (isPar_z s) (Lo.z_core.trans U.core) (Branches₂.std_edgeDivisor _ _).valid
    (zeros_le (Lo.blk_le_z s.le (by cases σ; exacts [.inr rfl, .inl rfl])) fun j e => Cond.Eqn.mem (.zero j (Eq.trans e (half_edge σ))))

theorem exists_lift : ∀ᶠ S in high A, letI C := Cut.half n σ; letI 𝔶 := RankInduction₂.summand (𝔜.pt 0 (n + n + 1)) C.c' n
    ∃ 𝔮 𝔯, Ideal.IsPrime 𝔮 ∧ (edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt 0 (n + n + 1)) S ≤ 𝔮 ∧ LocalAtP.Lifts 𝔮 (B.Z 0 n b S) ∧
      RankInduction₂.Inner (Cond.locus {} 𝔶 S) (𝔮.comap (C.other O _)) 𝔶 ∧ 𝔮.comap (C.other O _) ≤ 𝔯 ∧ RankInduction₂.Nice (Cond.locus { zero := .univ } 𝔶 S) 𝔯 𝔶 ∧ (p : 𝒰 O D.K n) ∉ 𝔯 := by
  have l : (Cut.half n σ).c' + n ≤ _ := Summands₂.cut_le' (Cut.half n σ)
  have hc : (Cut.half n σ).c' = 0 ∨ (Cut.half n σ).c' = n + 1 := by cases σ; exacts [.inl rfl, .inr rfl]
  have y := 𝔜.base 0 (n + n + 1)
  filter_upwards [high_le (Lo.eventually_far_un (B.isBase 0 (n + n + 1))), high_le y.eventually_isUnobstructed, high_le JetLifting.far_based, nice_Z h s σ, high_le (nice_univ l y),
    high_le (𝔜.edgeDivisor_summands 0 (.half n σ) s.le), high_le ((𝔜.akin 0 _ _ _ l).locus_eq (y.summand l) (𝔜.base _ _))] with S (U : Lo.IsUnobstructedBasePoint _ _ _) (V : IsUnobstructed₃ _ _) ba ⟨N, li⟩ su ⟨_, e⟩ ak
  have z := isPar_z s
  have lz := (Lo.z_core (b := b)).trans U.core
  obtain ⟨𝔠, c, lc, zc, all, ch⟩ := exists_zeros U z lz
  obtain ⟨M, lm⟩ := nice_sub U ba V (h 0 _) c lc std_univ.valid (univ_le all)
  have M' := su _ M
  have le : JetLifting.lifts S ((B.Z 0 n b S).comap (toK O D Empty _)) ≤ JetLifting.lifts S ((parallelLocus 0 (B.pt 0 (n + n + 1)) 𝔠 S).comap (toK O D Empty _)) := sup_le_sup_left (Ideal.map_mono (Ideal.comap_mono (U.mono c lc z zc))) _
  generalize JetLifting.lifts S ((B.Z 0 n b S).comap (toK O D Empty _)) = 𝔮 at N li le
  generalize JetLifting.lifts S ((parallelLocus 0 (B.pt 0 (n + n + 1)) 𝔠 S).comap (toK O D Empty _)) = 𝔯 at M' lm le
  have ch : (p : 𝒰 O D.K n) ∉ 𝔯.comap (subMap O D.K _ (Cut.half n σ).c' n) := by
    have := SetLike.ext_iff.1 lm (p : PlainUniversalRingEmpty O D (n + n + 1))
    simp only [Ideal.mem_comap, map_natCast] at this ⊢
    exact fun m => ch ((U.isLocus c lc).p_mem.1 (this.1 m))
  have ge := ((ak _ _ JetComparison.std_nil).trans e.symm).trans_le (Ideal.comap_mono N.ge)
  have ot : 𝔮.comap ((Cut.half n σ).other O _) = RankInduction₂.summand 𝔮 (Cut.half n σ).c' n := Ideal.ext fun r => by
    have := 𝔮.mem_of_dvd ((Cut.half n σ).other_sub r) (N.ge ((Branches₂.nice V (Branches₂.std_edgeDivisor _ _)).ge (Ideal.mem_sup_right (Cond.Eqn.mem .w))))
    exact ⟨fun m => (𝔮.sub_mem_iff_right m).1 this, fun m => (𝔮.sub_mem_iff_left m).1 this⟩
  have li' (r) : plainToLadder O D _ r ∈ 𝔮 ↔ toK O D Empty _ r ∈ B.Z 0 n b S := SetLike.ext_iff.1 li r
  refine ⟨𝔮, _, N.prime, N.ge, li, ?_, ot.trans_le (Ideal.comap_mono le), M', ch⟩
  rw [ot] at ge ⊢
  generalize (Cut.half n σ).c' = c at l hc ge ch
  refine ⟨{ nice_summand l N with ge := ge }, fun m => ch (le m), fun (j : Fin n) m => ?_, fun v (i k : Fin (n + 1)) lt m => ?_⟩
  · have lt : c + j < n + n + 1 := by omega
    have e : subMap O D.K _ c n ((uS O D.K n).t j) = (uS O D.K _).t ⟨_, lt⟩ := (congrArg (·.t j) (map_subMap (O := O) (D := D) l)).trans (dif_pos lt)
    have := Ideal.mem_comap.1 m
    rw [e, ← JetLifting.f_t JetLifting.map_plainToLadder, li', JetLifting.f_t JetLifting.map_toK_eq_plain] at this
    have : c + j = n := ((U.isLocus z lz).t_mem _).1 this
    omega
  · obtain ⟨g, ne⟩ := differ_par (i := sh c i) (k := sh c k) (by
      rw [Summands₂.sh_val l, Summands₂.sh_val l]; rcases hc with rfl | rfl <;> simpa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt k.2, Fin.val_inj] using lt.ne') U z lz v
    have := Ideal.mem_comap.1 (m g)
    rw [map_sub, sub_δ l, sub_δ l, ← JetLifting.f_δ JetLifting.map_plainToLadder, ← JetLifting.f_δ JetLifting.map_plainToLadder, ← map_sub, li', map_sub, JetLifting.f_δ JetLifting.map_toK_eq_plain, JetLifting.f_δ JetLifting.map_toK_eq_plain] at this
    exact (ne this).elim
end

theorem ribbon_cut {R U : Type} [CommRing R] [CommRing U] (f : R →+* U) {w G Y} (g : IsRibbon (f w) G Y) {I 𝔭 : Ideal R} (q : 𝔭.IsPrime) (l : I ≤ (G m).comap f)
    (pw : w ^ m ∈ I) (h : Y.comap f ≤ sat (I ⊔ .span {w}) 𝔭) : (G m).comap f ≤ sat I 𝔭 := by
  suffices ∀ k ≤ m, ∀ r, f r ∈ G k → ∃ u ∉ 𝔭, ∃ s, u * r - w ^ k * s ∈ I from fun r h =>
    have ⟨u, hu, s, e⟩ := this m le_rfl r h; (mem_sat q).2 ⟨u, hu, (I.sub_mem_iff_left (I.mul_mem_right _ pw)).1 e⟩
  intro k
  induction k with
  | zero => exact fun _ r _ => ⟨1, q.one_notMem, r, by simp⟩
  | succ k ih =>
    intro le r hr
    obtain ⟨u, hu, s, e⟩ := (LocalRingUniversalProperty.sat_sup q).1 (h (g.one.le (g.anti (by omega) hr)))
    obtain ⟨v, hv, t, e'⟩ := ih (by omega) s ((g.mul _ _).1 (by simpa using sub_mem (Ideal.mul_mem_left _ (f u) hr) (g.anti le (l e))))
    exact ⟨v * u, q.mul_notMem hv hu, t, LocalRingUniversalProperty.of_eq (add_mem (I.mul_mem_left v e) (I.mul_mem_left w e'))⟩

open Pat (OO) in
theorem exists_ribbon {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {X : Ctx W A} (ok : X.Ok) (s : IsSeg D 0 n b) (σ) (s' : IsSeg D 0 (n + n + 1) ((Cut.half n σ).c + b)) :
    ∀ᶠ S in high A, letI C := Cut.half n σ; letI 𝔦 := (edgeDivisor D (C.c + b) C.edge).locus (X.𝔜.pt 0 (n + n + 1)) S; X.Smooth _ (C.c + b) S (X.B.Z 0 n b S) →
    ∃ G, IsRibbon (uS _ D.K _).w G 𝔦 ∧ FlatAt (uS _ D.K _).w (galois X.V (X.𝔜.pt 0 _) (C.c + b) S) 𝔦 ∧ ∀ m,
      galois X.V (X.𝔜.pt 0 _) (C.c + b) S m ⊔ RankInduction₂.tIdeal _ D _ {C.edge} ≤ G m ∧ galois X.V (X.𝔜.pt C.c n) b S m ≤ (G m).comap (C.constituentSubMap _ _) ∧
      𝔦.comap (C.other _ _) ≤ (G m).comap (C.other _ _) ∧ ∃ f, toK _ D Empty _ f ∉ X.B.Z 0 n b S ∧
        ∀ r, plainToLadder _ D _ r ∈ G m → f * r ∈ onC X.V S m _ (C.c + b) ⊔ .span {(uP _ D Empty (n + n + 1)).t ⟨n, by omega⟩} := by
  filter_upwards [high_le (X.𝔜.base 0 (n + n + 1)).eventually_isUnobstructed, high_le (edgeDivisor_ribbon ok.loc X.𝔜 (.half n σ) s.le),
    high_le JetLifting.far_based, nice_Z ok.under s σ, ok.ribbon s'] with S (U : IsUnobstructed₃ _ _) ⟨G, R, fl, hG⟩ ba ⟨N, li⟩ ⟨ribbonData, pl⟩ sm
  refine ⟨G, R, fl, fun m => ⟨(hG m).1, (hG m).2.1, (hG m).2.2, ?_⟩⟩
  have ge := (sup_le_iff.1 (hG m).1).1
  have tm (m) := (sup_le_iff.1 (hG m).1).2
  obtain ⟨noeth, pl, -⟩ := pl m
  rw [half_edge] at R N tm
  generalize (Cut.half n σ).c + b = b' at R N ge pl sm ribbonData noeth
  have q : (overK (X.B.Z 0 n b S)).IsPrime := sm.prime.comap _
  obtain ⟨T, hT⟩ : ∃ T, Ideal.span {(uP (OO W) D Empty (n + n + 1)).t ⟨n, by omega⟩} = T := ⟨_, rfl⟩
  have tm (m) : T ≤ (G m).comap (plainToLadder _ D _) := by
    rw [← hT, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, JetLifting.f_t JetLifting.map_plainToLadder]; exact tm m (Ideal.subset_span ⟨_, rfl, rfl⟩)
  have t (j : Fin (n + n + 1)) (e : j.1 = n) : (uP (OO W) D Empty _).t j ∈ T := hT.le (Ideal.subset_span (congrArg _ (Fin.ext e)))
  rw [hT]
  have ⟨p₁, p₂⟩ := sup_le_iff.1 ((JetComparison.parallelIdeal_le_comap_locus U JetComparison.std_blk).trans (le_sup_left (a := X.PlainLocus _ b' S) (b := T)))
  have pa : conditionSolutionIdeal (OO W) 0 D.K.G (edgeDivisor D b' n) S ≤ X.PlainLocus _ b' S ⊔ T := sup_le p₁ (zeros_le (𝔠 := RankInduction₂.blk D b') (Z := {n}) p₂ fun j e => Ideal.mem_sup_right (t j e))
  rw [← show (plainToLadder (OO W) D (n + n + 1)).toRingHom (uP _ D Empty _).w = (uS _ D.K _).w from congrArg (·.w) (JetLifting.map_plainToLadder (O := OO W) (D := D) (n := n + n + 1))] at R
  have trans {I J} (l : I ≤ sat J (overK (X.B.Z 0 n b S))) : sat (I ⊔ T) (overK (X.B.Z 0 n b S)) ≤ sat (J ⊔ T) (overK (X.B.Z 0 n b S)) := fun r h =>
    have ⟨_, u, h⟩ := (mem_sat q).1 h; EF.Smo.sat_cancel u (sup_le (l.trans (sat_mono le_sup_left le_rfl)) (le_sup_right.trans (le_sat q)) h)
  refine LocalRingUniversalProperty.uniform q ((ribbon_cut _ R (I := X.C _ b' m S ⊔ T) q (sup_le (pl.trans_le (Ideal.comap_mono ge)) (tm m)) (Ideal.mem_sup_left (BranchToFlatRibbon.w_pow ribbonData m)) fun r h => ?_).trans
    (trans fun r h => (mem_sat q).2 ((sm.cut m).imp fun _ k => ⟨k.1, k.2 r h⟩)))
  have := JetComparison.descend ba N.prime (𝔞 := X.PlainLocus _ b' S ⊔ T) (JetComparison.good_sheet U (le_sup_of_le_left (Ideal.comap_mono (JetComparison.sheet_le U))))
    (sup_le_sup_left (Ideal.map_mono (sup_le sm.reg.le fun r h => Eq.le li (N.ge (R.one.le (tm 1 h))))) _) (r := r)
    (sat_mono (JetLifting.all_le pa) le_rfl ((U.sat_eq (U.at_of_std (Branches₂.std_edgeDivisor b' n)) N).ge h))
  rw [sup_right_comm]
  exact trans (fun r h => (LocalRingUniversalProperty.sat_sup q).2 (sm.flat m r (ribbonData.one.ge h))) (sat_mono le_rfl (Eq.ge li) this)

end ArtinAllFields.EF.Rat.CompressionFaces
