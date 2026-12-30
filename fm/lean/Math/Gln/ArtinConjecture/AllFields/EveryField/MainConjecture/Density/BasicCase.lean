import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Chart
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.AbstractGroupSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.MatrixRepresentation
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {B : Type} [CommRing B] [IsCNL B] {t : Fin n → B} {x c : 𝔾 p → Mat n B}
  {l : Empty → B} {w : Place p} {g γ : 𝔾 p} {j y z : Mat n B} {P Q : LocalAtP.Pl D Empty n B}
open DensityLemmas

namespace PlainSolution
open Gal RankInduction₂ LocalAtP
open scoped Classical

theorem near_mul (a : Near y) (b : Near z) : Near (triangularAlgebraMul t y z) := by rw [DensityLemmas.near_iff] at *; simp [map_orderMul, a, b]
theorem near_tr (a : Near y) : Near yᵀ := by rw [DensityLemmas.near_iff] at *; simp [Matrix.transpose_map, a]
theorem near_one : Near (1 : Mat n B) := by simp [Near]
theorem cancel (a : Near j) (e : triangularAlgebraMul t j y = triangularAlgebraMul t j z) : y = z := Matrix.transpose_injective (near_cancel (t := t) (near_tr a) (by rw [← orderMul_transpose, e, orderMul_transpose]))
theorem near_star (a : Near y) : Near (LocalAtP.star D 0 t l g y) := by rw [DensityLemmas.near_iff, isAssociativeExponents_zero.map_star _ (isAssociativeExponents_zero.unit_of_res a), DensityLemmas.near_iff.1 a, isAssociativeExponents_zero.star_one]
theorem st_mul (a : Near y) (b : Near z) : LocalAtP.star D 0 t l g (triangularAlgebraMul t y z) = triangularAlgebraMul t (LocalAtP.star D 0 t l g y) (LocalAtP.star D 0 t l g z) := by
  rw [← dmul_zero_exp_eq_omul (l := l)]; exact isAssociativeExponents_zero.star_mul (isAssociativeExponents_zero.unit_of_res a) (isAssociativeExponents_zero.unit_of_res b)

variable (D t x c w j) in
structure IsFlaggedFrame : Prop where
  near : Near j
  loc : IsTri (w.D ⊓ D.k) t c
  frame : ∀ g ∈ w.D ⊓ D.k, triangularAlgebraMul t (x g) j = triangularAlgebraMul t j (c g)

theorem IsFlaggedFrame.smul {T} (h : IsFlaggedFrame D t x c w j) (hx : IsResiduallyTrivialRep D.k T t x) (m : γ ∈ D.k) : IsFlaggedFrame D t x (fun g => c (γ⁻¹ * g * γ⁻¹⁻¹)) (γ • w) (triangularAlgebraMul t (x γ) j) := by
  have k : ∀ g ∈ (γ • w).D ⊓ D.k, γ⁻¹ * g * γ⁻¹⁻¹ ∈ w.D ⊓ D.k := fun g a => by rw [inv_inv]; exact ⟨Place.mem_D_smul.1 a.1, D.k.mul_mem (D.k.mul_mem (D.k.inv_mem m) a.2) m⟩
  refine ⟨near_mul (hx.near γ m) h.near, ⟨⟨fun g a => h.loc.near _ (k g a), fun g a u b => ?_,
    fun i j => (h.loc.cont i j).comp (f := fun g : ↥((γ • w).D ⊓ D.k) => ⟨_, k g g.2⟩) (by fun_prop), by simp⟩, fun g a => h.loc.upper _ (k g a), fun g a o => h.loc.tors _ (k g a) ?_⟩, fun g a => ?_⟩
  · rw [← h.loc.mul _ (k g a) _ (k u b)]; group
  · have : IsOfFinOrder (Cl.conj (S := .univ) (T := .univ) _ k (fun _ _ => Set.mem_univ _) _) := MonoidHom.isOfFinOrder _ o
    rwa [Cl.conj_cl _ _ a] at this
  rw [orderMul_assoc, ← h.frame _ (k g a), ← orderMul_assoc, ← orderMul_assoc, ← hx.mul _ a.2 _ m, ← hx.mul _ m _ (k g a).2]; group

section
variable (G : ThinLocus.Good S P)
include G

theorem r_near (g) : Near (P.r g) := fun i k => G.small (.inr (.inr (g, i, k)))
theorem j_near (v) : Near (P.j v).y := fun i k => G.small (.inl (.j v (.y i k)))
theorem r_mul (a : g ∈ D.F) (b : γ ∈ D.F) : P.r (g * γ) = triangularAlgebraMul P.t (P.r g) (LocalAtP.star D 0 P.t P.l g (P.r γ)) := by rw [G.pl.mul g a γ b, Pl.mul, dmul_zero_exp_eq_omul]
theorem r_c (a : g ∈ D.F) : P.r (g * (complexConjugation p)⁻¹) = P.r g := by
  rw [inv_eq_of_mul_eq_one_left (complexConjugation_sq₂ (p := p)), r_mul G a D.c_mem, G.pl.junk (complexConjugation p) (by simp), isAssociativeExponents_zero.star_one, orderMul_one]
theorem frame (v : WildPrime D.K) (g : Dec v.1) : triangularAlgebraMul P.t (P.r g.1) (P.j v).y = triangularAlgebraMul P.t (P.j v).y (P.c v g).y := by simpa only [Pl.mul, dmul_zero_exp_eq_omul] using G.pl.frame v g
theorem link (v) : (P.j v).y = triangularAlgebraMul P.t (P.r (carry D v)) (LocalAtP.star D 0 P.t P.l (carry D v) (P.j (base D v)).y) := by rw [G.pl.j_link v (Lo.carry_spec v).1, Pl.mul, dmul_zero_exp_eq_omul]

omit G in
theorem st_c (a : Near y) : triangularAlgebraMul t (LocalAtP.star D 0 t l (complexConjugation p) y)ᵀ y = 1 := by
  simpa [dmul_zero_exp_eq_omul, orderMul_transpose] using congrArg Matrix.transpose (isAssociativeExponents_zero.mul_star (t := t) (l := l) (ChartTransfer₂.c_E (D := D)) (isAssociativeExponents_zero.unit_of_res a))

theorem isParallelRep_of_pComplete [PComplete p B] : IsPr D.k S.set P.t P.r :=
  ⟨⟨fun g _ => r_near G g, fun g a h b => by rw [r_mul G a.1 b.1, star_of_mem a.2], fun i k => (G.pl.cont i k).comp (continuous_inclusion (D.k_le_F : (D.k : Set (𝔾 p)) ⊆ D.F)),
    fun w n g m => TwistedMatrixFreeness.Fam.unr ⟨isAssociativeExponents_zero, .inr rfl, PComplete.mem_maximalIdeal p B, G.pl, r_near G⟩ ⟨g, m.2⟩ ⟨w, n, m.1⟩⟩, fun g m => by
    rw [r_c G (mul_mem D.c_mem m.1), r_mul G D.c_mem m.1, G.pl.junk (complexConjugation p) (by simp), one_orderMul, st_c (r_near G g)]⟩

theorem fl (v : WildPrime D.K) (u : up v.1) : ∃ c, IsFlaggedFrame D P.t P.r c v.1.place (P.j v).y := by
  let e (g : ↥(v.1.place.D ⊓ D.k)) : Dec v.1 := ⟨⟨g, Smo.mem_K v g.2.1 g.2.2.1⟩, g.2.1⟩
  obtain ⟨c, h⟩ : ∃ c : 𝔾 p → Mat n B, ∀ g m, c g = (P.c v (e ⟨g, m⟩)).y := ⟨fun g => if m : _ then (P.c v (e ⟨g, m⟩)).y else 1, fun g m => dif_pos m⟩
  refine ⟨c, j_near G v, ⟨⟨fun g m => h g m ▸ fun i k => G.small (.inl (.loc (.c v _ (.y i k)))), fun g a k b => ?_, fun i k => ?_, by simp⟩,
    fun g m => h g m ▸ u ▸ G.tri v _, fun g m o i => ?_⟩, fun g m => h g m ▸ frame G v (e ⟨g, m⟩)⟩
  · rw [h g a, h k b, h _ (mul_mem a b), ← dmul_zero_exp_eq_omul (l := P.l), ← G.pl.c_mul]; rfl
  · simp only [fun g : ↥(v.1.place.D ⊓ D.k) => h g g.2]; exact (G.pl.c_cont v i k).comp (f := e) (by fun_prop)
  rw [show v.1.place.D ⊓ D.k = v.1.D from le_antisymm (fun g m => ⟨m.1, Smo.mem_K v m.1 m.2.1⟩) fun g m => ⟨m.1, D.K_le_k m.2⟩] at o
  rw [h g m, G.chr]; exact G.pl.δ_tors v _ i ⟨m.1, o⟩

theorem ext (G' : ThinLocus.Good S Q) (t : P.t = Q.t) (x : ∀ g ∈ D.k, P.r g = Q.r g) (j : ∀ v, (P.j (base D v)).y = (Q.j (base D v)).y)
    (η : ∀ v : TamePrime D.K, v.1.place ∈ S → P.η v = Q.η v) : P = Q := by
  have l : P.l = Q.l := Subsingleton.elim ..
  have r : P.r = Q.r := funext fun g => by
    by_cases m : g ∈ D.F
    · by_cases e : g ∈ D.E.E
      · exact x g ⟨m, e⟩
      rw [← r_c G m, x _ (ChartTransfer₂.mul_c m e), r_c G' m]
    rw [G.pl.junk g (.inl m), G'.pl.junk g (.inl m)]
  replace j (v) : (P.j v).y = (Q.j v).y := by rw [link G, link G', t, l, r, j]
  have c (v g) : (P.c v g).y = (Q.c v g).y := cancel (t := P.t) (j_near G v) (by rw [← frame G, t, r, j, frame G'])
  refine Pl.ext (G.w.trans G'.w.symm) (funext₃ fun v g i => by rw [← G.chr, c, G'.chr]) t (funext₂ fun v g => El.ext (c v g) (by rw [G.pl.c_e, G'.pl.c_e]))
    (funext fun g => by rw [G.pl.x, G'.pl.x, r]) (funext fun v => ?_) (funext fun v => El.ext (j v) (by rw [G.pl.j_e, G'.pl.j_e])) l r
  by_cases m : v.1 ∈ S.primes
  exacts [η v (S.mem_primes.1 m), by rw [G.pl.η_zero v m, G'.pl.η_zero v m]]

omit G in
theorem smul_P (m : g ∈ D.E.E) : g • w ∈ D.E.P ↔ w ∈ D.E.P :=
  have st := (D.E.isPrimeSet_P le_rfl).stable
  ⟨fun a => by simpa using st g⁻¹ (inv_mem m) _ a, st g m _⟩

theorem flags {Z : MC.Rep p n B} (h : MC.IsRep D.E D.K.G S.set Z) (t : Z.t = P.t) (x : Z.x = P.r) (j : ∀ v : WildPrime D.K, Z.j v.1.place = (P.j v).y) (u) (m : γ ∈ D.F) :
    ∃ b ∈ tri n B (γ ∈ D.E.E), Z.j (γ • (base D u).1.place) = triangularAlgebraMul P.t (triangularAlgebraMul P.t (P.r γ) (LocalAtP.star D 0 P.t P.l γ (P.j (base D u)).y)) b := by
  have wild : γ • (base D u).1.place ∈ pPlaces p := (Place.Aux.char_smul γ _).trans (base D u).2
  obtain ⟨v, g, mg, e⟩ := Smo.exists_wp D wild
  have b := (Lo.base_base u).symm.trans (Smo.base_eq (mul_mem (D.K_le_F mg) m) ((mul_smul ..).trans e))
  rw [b] at e wild ⊢
  obtain ⟨mc, ec⟩ := Lo.carry_spec v
  obtain ⟨κ, rfl⟩ := mul_right_surjective (carry D v) γ
  simp only [mul_smul, ec] at e wild m ⊢
  rw [mul_mem_cancel_right mc] at m
  have k : κ ∈ D.K.G := (mul_mem_cancel_left mg).1 (Smo.mem_K v ((mul_smul ..).trans e) (mul_mem (D.K_le_F mg) m))
  have kE : κ ∈ D.E.E := D.K.le k
  obtain ⟨b, tr, e, -⟩ := h.flag _ wild _ (inv_mem k)
  refine ⟨b, by simpa [mul_mem_cancel_left kE, Lo.carry_E, smul_P kE, up] using tr, ?_⟩
  rw [inv_smul_smul, j, t, x] at e
  rw [r_mul G m mc, ← isAssociativeExponents_zero.star_star (isAssociativeExponents_zero.unit_of_res (j_near G _)), star_of_mem kE, star_of_mem kE, orderMul_assoc _ (P.r κ), ← link G, orderMul_assoc, ← e, ← orderMul_assoc]
  have := r_mul G m (inv_mem m)
  rw [star_of_mem kE, G.pl.junk _ (by simp)] at this
  rw [← this, one_orderMul]

end

theorem good_zero : ThinLocus.Good S (.of fun _ => 0 : Pl D Empty n B) :=
  have e (v g) : ((.of fun _ => 0 : Pl D Empty n B).c v g).y = 1 := add_zero _
  ⟨fun c => by rw [Pl.co_of]; exact zero_mem _, .zero isAssociativeExponents_zero, rfl, fun v g i k o => e v g ▸ Matrix.one_apply_ne (by rintro rfl; simp [Out] at o),
    fun v g i => by rw [e, Matrix.one_apply_eq]; exact (sub_eq_zero.1 (Pl.co_of (D := D) (J := Empty) (fun _ => (0 : B)) (.inl (.loc (.par (.δ v g i)))))).symm⟩

theorem build [PComplete p B] (h : IsPr D.k S.set t x) (ht : ∀ j, t j ∈ maximalIdeal B) (Φ : WildPrime D.K → Mat n B → Prop)
    (H : ∀ v, base D v = v → ∃ c j, IsFlaggedFrame D t x c v.1.place j ∧ Φ v j)
    (ch : ∀ v : TamePrime D.K, v.1.place ∈ S → ∃ η : _ → B, (∀ i, η i ∈ maximalIdeal B) ∧ x (tau v.1) = 1 + orderPolyShift t η (x (Gal.frob v.1))) :
    ∃ P, ThinLocus.Good S P ∧ P.t = t ∧ (∀ g ∈ D.k, P.r g = x g) ∧ ∀ v, Φ (base D v) (P.j (base D v)).y := by
  choose! c j fl H using H
  choose! η ηm ch using ch
  have md {v : WildPrime D.K} (g : Dec v.1) : g.1.1 ∈ v.1.place.D ⊓ D.k := ⟨g.2, D.K_le_k g.1.2⟩
  obtain ⟨y, F, hy⟩ : ∃ y, Lo.Flag {} B B t y ∧ ∀ v g, y (base D v) g = c (base D v) g.1.1 := by
    refine ⟨fun v g => if base D v = v then c v g.1.1 else 1, ⟨by simp, by simp, fun v => ?_⟩, fun v g => if_pos (Lo.base_base v)⟩
    split_ifs with e
    · have k := (fl v e).loc
      exact ⟨fun g => by rw [show up v.1 from e ▸ Lo.up_base v]; exact k.upper _ (md g), apply_one_of_isResiduallyTrivialRep k.1, fun g h => (k.mul _ (md g) _ (md h)).trans (triangularAlgebraMul_eq_mul_of_triangular _ (k.upper _ (md g)) (k.upper _ (md h))),
        fun i j => (k.cont i j).comp (f := fun g : Dec v.1 => ⟨_, md g⟩) (by fun_prop), fun g i o => k.tors _ (md g) (by
          rw [show v.1.place.D ⊓ D.k = v.1.D from le_antisymm (fun g m => ⟨m.1, Smo.mem_K v m.1 m.2.1⟩) fun g m => ⟨m.1, D.K_le_k m.2⟩]; exact o.2) i,
        by simp, by simp [Across], by simp, by simp⟩
    exact ⟨fun _ i k o => Matrix.one_apply_ne (by rintro rfl; simp [Out] at o), rfl, by simp, fun _ _ => .const _, by simp, by simp, by simp [Across], by simp, by simp⟩
  replace fl (v) := fl _ (Lo.base_base v)
  obtain ⟨l⟩ : Nonempty (Empty → B) := inferInstance
  let pr (g) := if g ∈ D.E.E then g else g * (complexConjugation p)⁻¹
  have mpr {g} (m : g ∈ D.F) : pr g ∈ D.k := by unfold pr; split_ifs with e; exacts [⟨m, e⟩, ChartTransfer₂.mul_c m e]
  obtain ⟨r, hr, off⟩ : ∃ r : 𝔾 p → Mat n B, (∀ g ∈ D.F, r g = x (pr g)) ∧ ∀ g ∉ D.F, r g = 1 := ⟨fun g => if g ∈ D.F then x (pr g) else 1, fun _ m => if_pos m, fun _ m => if_neg m⟩
  have rk (g) (m : g ∈ D.k) : r g = x g := (hr g m.1).trans (congrArg x (if_pos m.2))
  have rK (g : D.K.G) := rk g (D.K_le_k g.2)
  have nr (g) : Near (r g) := by by_cases m : g ∈ D.F; exacts [hr g m ▸ h.near _ (mpr m), off g m ▸ near_one]
  have mul (g) (a : g ∈ D.F) (k) (b : k ∈ D.F) : r (g * k) = triangularAlgebraMul t (r g) (LocalAtP.star D 0 t l g (r k)) := by
    rw [hr g a, hr k b, hr _ (mul_mem a b)]
    by_cases e : g ∈ D.E.E
    · rw [star_of_mem e, ← h.mul _ (mpr a) _ (mpr b)]; simp [pr, ChartTransfer₂.mul_E, e, mul_assoc]
    rw [isAssociativeExponents_zero.star_eq e (z := x (complexConjugation p * pr k * (complexConjugation p)⁻¹)) (by simpa [dmul_zero_exp_eq_omul, orderMul_transpose] using congrArg Matrix.transpose (h.par _ (mpr b))),
      ← h.mul _ (mpr a) _ (D.galois_k.conj_mem _ D.c_mem _ (mpr b))]
    have : (complexConjugation p)⁻¹ * (complexConjugation p)⁻¹ = 1 := by rw [← mul_inv_rev, complexConjugation_sq₂, inv_one]
    by_cases f : k ∈ D.E.E <;> simp [pr, ChartTransfer₂.mul_E, e, f, mul_assoc, this]
  have ny (v g) : Near (y (base D v) g) := hy v g ▸ (fl v).loc.near _ (md g)
  have np (v g) : Near (Lo.par y v g) := by unfold Lo.par; split_ifs; exacts [ny _ _, near_tr (ny _ _)]
  have F' := F.parallel ThinLocus.par_free
  refine ⟨⟨⟨Lo.flag t (Lo.par y), fun g => ⟨r g, 0⟩, fun v => if v.1.place ∈ S then η v else 0, fun v => ⟨triangularAlgebraMul t (r (carry D v)) (LocalAtP.star D 0 t l (carry D v) (j (base D v))), 0⟩⟩, l, r⟩,
    ⟨?_, ⟨F'.isPlLoc Lo.par_par, ?_, ?_, fun i k => ?_, fun _ => rfl, fun g ⟨w, n, m⟩ => (rK g).trans (h.unr w n g ⟨m, D.K_le_k g.2⟩), fun v => ?_,
      fun v m => if_neg (mt S.mem_primes.2 m), fun _ => rfl, fun v g => ?_, fun v _ => ?_⟩, rfl, fun v => (F'.loc v).tri, fun _ _ _ => rfl⟩, rfl, rk, fun v => ?_⟩
  · rintro ((((_ | ⟨v, g, i⟩) | j | ⟨v, g, _ | _⟩) | ⟨g, _ | _⟩ | ⟨v, i⟩ | ⟨v, _ | _⟩) | a | a)
    exacts [zero_mem _, by have := np v g i i; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this, ht j, np v g _ _, zero_mem _, nr _ _ _, zero_mem _,
      by show (if _ then η v else 0) i ∈ _; split_ifs with m; exacts [ηm v m i, zero_mem _], near_mul (nr _) (near_star (fl v).near) _ _, zero_mem _, a.elim, nr _ _ _]
  all_goals simp only [Pl.mul, Lo.flag, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow]
  · rintro g (m | rfl | rfl)
    exacts [off g m, (rk 1 (one_mem _)).trans (apply_one_of_isResiduallyTrivialRep h.1), by simp [hr _ D.c_mem, pr, ChartTransfer₂.c_E, apply_one_of_isResiduallyTrivialRep h.1]]
  · exact mul
  · have : Continuous pr := .if (fun g m => (D.E.E.isClopen.frontier_eq.le m).elim) continuous_id (by fun_prop)
    simp only [fun g : D.F.toSubgroup => hr g g.2]; exact (h.cont i k).comp (f := fun g : D.F.toSubgroup => ⟨_, mpr g.2⟩) ((this.comp continuous_subtype_val).subtype_mk _)
  · rw [rK, rK]; split_ifs with m
    exacts [ch v m, by simpa using h.unr _ m _ ⟨(isTau_tau v.2).1.1.1, D.K_le_k (tau v.1).2⟩]
  · have mc := (Lo.carry_spec v).1
    rw [← F.star_eq (l := l), orderMul_assoc, ← st_mul (fl v).near (ny _ _), hy, ← (fl v).frame _ (md _), ← rK, st_mul (nr _) (fl v).near, ← orderMul_assoc, ← orderMul_assoc,
      ← mul _ mc _ (md _).2.1, ← Lo.pull_iff.1 rfl, mul _ (md g).2.1 _ mc, star_of_mem (md g).2.2]
  all_goals rw [show carry D (base D v) = 1 from if_pos (Lo.base_base v), star_of_mem (one_mem _), rk 1 (one_mem _), apply_one_of_isResiduallyTrivialRep h.1, one_orderMul, Lo.base_base]
  exact H _ (Lo.base_base v)

end PlainSolution

end ArtinAllFields.EF.MC.ParallelDensity
