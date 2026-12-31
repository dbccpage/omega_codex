import Gln.GaussianModel.ArthurParameters.Trace.Limit.NeighbouringChamber
import Gln.GaussianModel.ArthurParameters.Trace.Limit.Comparison
import Gln.GaussianModel.ArthurParameters.Trace.Limit.LimitDegrees
import Gln.GaussianModel.ArthurParameters.Trace.Limit.ConeCycles
import Gln.GaussianModel.ArthurParameters.Trace.IwahoriAction

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Limit
open Cartan Chevalley Word Function RamanujanBound Variety Chow
open Trace (Mor unit ch bundle Localises)
open Satake (walk)
open scoped MatrixGroups LaurentSeries
variable {ι n k K : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {C : Cartan ι}
  {G : Chevalley C n} {u w w' : List C.Node} {Y Z : Variety k} [Y.Projective] [Z.Projective]

def numerical (z : Chow.Cycle Y) : Y.G →+ Chow.Sym Y.G → ℂ := .mk' (fun g P => degree z (c₁ g * P)) fun _ _ => by ext; simp [add_mul]

theorem numerical_step {y : Y.Point} {z} (o : z ∈ Chow.on (.Ici y)) (f : Mor Y (G.B u k)) (g : Mor Y (G.B w k)) {i j} (a : i < u.length) (b : j < w.length) (e : u[i] = w[j])
    (h : ∀ x ≥ y, IsMax x → ∀ d ≤ 1, ch (i + d) (f x) = ch (j + d) (g x)) : numerical z (f.deg (unit i)) = numerical z (g.deg (unit j)) := by
  obtain ⟨c, ne, sys⟩ := Trace.exists_systems k G
  let hodge (u : List C.Node) (i : ℕ) : Fin u.length → ℤ := fun l => if l < i then c u[l] else 0
  have same (d) (l : d ≤ 1) : numerical z (f.deg (hodge u (i + d))) = numerical z (g.deg (hodge w (j + d))) := funext fun P => by
    obtain ⟨σ, _, S, T, p, q, iff⟩ := sys u w (i + d) (by omega) (j + d) (by omega)
    have up := isUpperSet_Ici y; have l := ((Mor.of T.map).comp g).lift up
    have := ((isMap_id up).pulls_iff l.1 (Set.mapsTo_id _) (((Mor.of S.map).comp f).lift up)
      fun x m c => ((iff _ _ (f.isMax c) (g.isMax c)).2 (h x m c d ‹_›)).symm).1 (l.pulls (1 : ℤ)) z o P
    have one {u : List C.Node} (g : (G.B u k).G) : zmultiplesHom _ g 1 = g := one_zsmul g
    rw [← one (hodge u _), ← one (hodge w _)]; simpa only [degree_chern, Mor.comp_deg, Mor.of_deg, System.map_deg, p, q] using! this
  have step {u : List C.Node} {i} (l : i < u.length) : c u[i] • unit i = hodge u (i + 1) - hodge u (i + 0) := funext fun x => by
    simp only [hodge, unit, Pi.smul_apply, Pi.sub_apply]; split_ifs <;> first | omega | simp [*]
  refine zsmul_right_injective (ne u[i]) ?_
  simp only [← map_zsmul]; rw [step a, e, step b]; simp only [map_sub, same 1 le_rfl, same 0 zero_le_one]

theorem exists_frobenius (F : Twist k) (u) : ∃ f : Mor (G.B u k) (G.B u k), (∀ g, f.deg g = F.q • g) ∧ ∀ m, f (Trace.pt G u m) = Trace.pt G u (m.map F.frob) := by
  obtain ⟨p, _ | e, prime, z, h⟩ := F.exists_pow
  · exact ⟨.of (.id _), by simp [← h], fun m => (Variety.Map.pt_id _).trans (congrArg _ (by ext; simp [Gal.map, ← h]))⟩
  have := Fact.mk prime; have := (CharP.charP_iff_prime_eq_zero prime).2 z
  let f : Trace.Frob k := ⟨p, e + 1, e.succ_pos⟩
  exact ⟨f.mor u, fun g => h ▸ f.mor_deg g, fun m => (f.mor_pt m).trans (congrArg _ (congrArg m.map (RingHom.ext fun a => (f.σ_apply a).trans (congrArg (a ^ ·) h))))⟩

theorem exists_translate (u) : ∀ (D : List C.Node) (r : Gal k) (g), Same G (G.last D r) g → ∃ f : Mor (G.B u k) (G.B (D ++ u) k),
    (∀ j, f.deg (unit (D.length + j)) = unit j) ∧ ∀ x, IsMax x → ∀ j ≤ u.length, ch (D.length + j) (f x) = g • ch j x
  | [], _, g, h => have ⟨f, _, d, _, e, _⟩ := Trace.acts (G := G) (w := u) (i := g) (by simpa [Same, last] using h); ⟨f, by simp [d], by simpa using e⟩
  | s :: D, r, g, h => by
    have : G.last (s :: D) r = G.loopSL s.aff (r 0) * G.last D fun j => r (j + 1) :=
      .trans (congrArg (G.last _) (funext (Nat.casesOn · rfl fun _ => rfl))) (Trace.chamber_cons ..)
    obtain ⟨f, d, e⟩ := exists_translate u D (fun j => r (j + 1)) _ (by simpa only [this, inv_mul_cancel_left] using h.mul (G.loopSL s.aff (r 0))⁻¹)
    refine ⟨(Trace.prepend s _ (r 0)).comp f, fun j => .trans (congrArg f.deg ?_) (d j), fun x c j l => ?_⟩
    · rw [Trace.prepend_deg]; funext i; refine (Trace.reindex_apply ..).trans ((dite_eq_left (Nat.succ_lt_succ i.2)).trans ?_); simp [unit, add_right_comm]
    · rw [List.length_cons, add_right_comm]; exact (Trace.chamber_succ_prepend s _ (by simpa) (f.isMax c)).trans (by simp [e x c j l, mul_smul])

theorem numerical_spread (f : Variety.Map Y (G.B u k)) (f' : Variety.Map Y (G.B w k)) [f.Linear] [f'.Linear] {z : Y.Coords K} {a b : Gal K}
    (p : (G.model u k).coords a = z.map f) (q : (G.model w k).coords b = z.map f') (F : Twist k) {D D'} {r r' : Gal k} {g g'} (s : Same G (G.last D r) g)
    (s' : Same G (G.last D' r') g') {i j} (hi : i < u.length) (hj : j < w.length) (e : u[i]? = w[j]?)
    (h : ∀ d ≤ 1, Same G (along (algebraMap k K) g * along F.frob (G.chamber u a (i + d))) (along (algebraMap k K) g' * G.chamber w b (j + d))) :
    F.q • numerical (image z) (f.deg (unit i)) = numerical (image z) (f'.deg (unit j)) := by
  obtain ⟨⟨t, dt, ht⟩, ⟨t', dt', ht'⟩, σ, dσ, hσ⟩ := And.intro (exists_translate u _ _ _ s) (And.intro (exists_translate w _ _ _ s') (exists_frobenius (G := G) F u))
  have := numerical_step (y := z.pt) (z := image z) (Finsupp.single_mem_supported _ _ Set.self_mem_Ici) (t.comp (σ.comp (.of f))) (t'.comp (.of f'))
    (i := D.length + i) (j := D'.length + j) (by simpa) (by simpa) (by simpa [hi, hj] using e) fun x le c d l => by
      obtain ⟨⟨m, e⟩, m', e'⟩ := And.intro (Trace.exists_pt ((Mor.of f).isMax c)) (Trace.exists_pt ((Mor.of f').isMax c))
      have := (spread_pair f f' p q (c := i + d) (d := j + d) (by omega) (by omega)
        (fun {R} _ _ x => (along (algebraMap k R) g')⁻¹ * (along (algebraMap k R) g * along F.frob x))
        (fun φ _ => by simp only [map_mul, map_inv, along_frob, along_along (algebraMap k _), φ.comp_algebraMap]) fun h => ((h.map _).mul _).mul _).1
        (by simpa only [inv_mul_cancel_left] using (h d l).mul (along (algebraMap k K) g')⁻¹) x le c m m' e e'
      simp only [Mor.comp_toFun, ← e, ← e', hσ, add_assoc]
      rw [ht _ (by simp) _ (by omega), ht' _ (by simp) _ (by omega), Trace.chamber_point (by omega), Trace.chamber_point (by omega)]
      exact Same.iff_eq.1 (by simpa [show ∀ g : GL n k⸨X⸩, along (.id k) g = g from fun _ => rfl] using this.mul g')
  simpa only [Mor.comp_deg, AddMonoidHom.comp_apply, Mor.of_deg, dσ, dt, dt', map_nsmul] using this

theorem Pair.Spliced.degree {P : Pair k G w w'} {s a : Gal K} (sp : P.Spliced s a) (Q) :
    degree (image ((G.model (w ++ w) k).coords a)) (Chow.Sym.map (rotated (P.F.q * P.F'.q) w.length P.ℓ) Q) =
      degree (image ((G.model w' k).coords (P.F'.gal s))) (Chow.Sym.lift ((P.F.q : ℂ) • c₁) Q) := by
  obtain ⟨z, p, q⟩ := exists_couple ((G.model w' k).coords (P.F'.gal s)) ((G.model (w ++ w) k).coords a)
  have len : w.length = P.ℓ + P.ℓ ∧ w'.length = P.ℓ + P.ℓ := by simp [congrArg List.length P.word, congrArg List.length P.word']
  suffices (numerical (image z)).comp ((Variety.snd _ _).deg.comp (rotated (P.F.q * P.F'.q) w.length P.ℓ)) = P.F.q • (numerical (image z)).comp (Variety.fst _ _).deg by
    rw [p, q, ← push_image, ← push_image, (isLift _ isUpperSet_univ).degree_push (by simp), (isLift _ isUpperSet_univ).degree_push (by simp)]
    generalize image z = z, (Variety.snd (G.B w' k) (G.B (w ++ w) k)).deg = e, (Variety.fst (G.B w' k) (G.B (w ++ w) k)).deg = f at this ⊢
    suffices ∀ R, Chow.degree z (Chow.Sym.map e (Chow.Sym.map _ Q) * R) = Chow.degree z (Chow.Sym.map f (Chow.Sym.lift _ Q) * R) from by simpa only [mul_one] using! this 1
    induction Q using Chow.Sym.induction with
    | one => simp
    | add _ _ a b => simp [add_mul, a, b]
    | smul _ _ a => simp [a]
    | mul g Q h =>
      intro R; simp only [map_mul, Chow.Sym.map_c₁, mul_assoc]
      rw [mul_left_comm, h, mul_left_comm]; refine congr($this g _).trans ?_
      simp [numerical]; exact .inl congr(Chow.degree z ($((Chow.Sym.map_c₁ f g).symm) * _))
  have nil : Same G (G.last [] P.r) 1 := .refl _
  refine Trace.unit_ext fun j l => ?_
  refine (congrArg (fun g => numerical (image z) ((Variety.snd (G.B w' k) (G.B (w ++ w) k)).deg g)) (Trace.comb_unit _ l)).trans (b := _)
    (c := P.F.q • numerical (image z) ((Variety.fst (G.B w' k) _).deg (unit j))) ?_
  split_ifs with lt
  · rw [mul_smul, map_nsmul, map_nsmul, map_nsmul, map_nsmul]
    refine congrArg _ (numerical_spread (Variety.snd (G.B w' k) (G.B (w ++ w) k)) (Variety.fst _ _) q p P.F'.toTwist nil P.reach (by simp; omega) l ?_ fun d _ => ?_)
    · rw [add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, congrArg (·[P.ℓ + j]?) P.word, congrArg (·[j]?) P.word']
      simp [List.getElem?_append, lt]
    have le : j + d ≤ P.ℓ := by omega
    have := (sp.out _ le).map P.F'.frob
    rw [Pair.out, map_mul, P.frob_base', ← chamber_gal _ s (le.trans P.len'.ge)] at this
    rwa [map_one, one_mul, add_assoc, add_assoc]
  obtain ⟨j, rfl⟩ := Nat.le.dest (not_lt.1 lt)
  rw [show w.length + (P.ℓ + j) - P.ℓ = w.length + j by omega]
  refine (numerical_spread (Variety.fst (G.B w' k) (G.B (w ++ w) k)) (Variety.snd _ _) p q P.F.toTwist P.reach nil l (by simp; omega) ?_ fun d _ => ?_).symm
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, congrArg (·[j]?) P.word, congrArg (·[P.ℓ + j]?) P.word']
    simp [List.getElem?_append, show j < P.ℓ by omega]
  have := (sp.back (j + d) (by omega)).symm
  rw [Pair.back, map_mul, P.frob_base] at this
  rwa [map_one, one_mul, add_assoc, add_assoc]

variable (k G) in
def localised (p : Satake.Sub w → Prop) : Submodule ℂ (Chow.Cycle (G.B w k)) where
  carrier := {z | ∃ μ, Localises z bundle μ ∧ ∀ ε, μ ε ≠ 0 → p ε}
  zero_mem' := ⟨0, Basis.localises_zero, by simp⟩
  add_mem' := fun ⟨μ, a, p⟩ ⟨ν, b, q⟩ => ⟨fun ε => μ ε + ν ε, by simpa using a.linear 1 b, fun ε ne => by_contra fun n => ne (by
    simp [not_not.1 (mt (p ε) n), not_not.1 (mt (q ε) n)])⟩
  smul_mem' c _ := fun ⟨_, a, p⟩ => ⟨_, a.smul c, fun ε ne => p ε (right_ne_zero_of_smul ne)⟩

theorem mem_localised (b : Gal K) {p : Satake.Sub w → Prop} (h : ∀ ε : Satake.Sub w,
    (∀ j ≤ w.length, ∀ y, Same G (G.affLift (loop K) y) (G.chamber w b j) → walk (w.take j) ε.1 = y) → (walk w ε.1 = 1 → ∃ p, G.Birkhoff (G.last w b) p) → p ε) :
    .single ((G.model w k).coords b).pt 1 ∈ localised k G p := by
  let A := Basis.action k G w
  obtain ⟨μ, l, z⟩ := Basis.exists_multiplicities (G := G) (A.forget.pt ((G.model w k).coords b).pt).ideal (z := .single ((G.model w k).coords b).pt 1)
    (Finsupp.single_mem_supported _ _ (A.stack.le_of_forms fun s => (A.forget.mem_pt s.mem).1))
  refine ⟨μ, l, fun ε ne => ?_⟩
  have zero {d f} (m : f ∈ A.part d) (e : ((G.model w k).coords b).eval f = 0) : f ∈ (Basis.origin k G ε).ideal :=
    not_not.1 (mt (z ε) ne) ((A.forget.mem_pt m).2 ((Coords.mem_pt _ (A.part_le _ m)).2 e))
  refine h ε (fun j le y s => ?_) fun e => (G.birkhoff_iff w k _).2 (Ne.isUnit fun z => ?_)
  swap
  · have m := (G.model w k).mem_part (.id _) (f := ⟨_, G.wedge_mem w k _ le_rfl fun _ => G.top _ _⟩) (G.wedge_mem_forms w k _ _)
    exact (G.isUnit_wedge w k _ ((Basis.last_mem (Basis.retracts_free G (c := (0 : ℕ → k)) fun _ _ => rfl)).2 e)).ne_zero ((Coords.mem_pt _ (A.part_le _ m)).1 (zero m z))
  let Γ := (Fin w.length → ℤ) × (ι → ℤ) × ℤ
  let L := FractionRing (AddMonoidAlgebra K Γ)
  let χ : AddChar Γ L := (algebraMap (AddMonoidAlgebra K Γ) L).toMonoidHom.compAddChar (genericChar K Γ)
  let i := IsScalarTower.toAlgHom k K L
  have := (spread (k := k) (G := G) (Word.scale (degrees (Chevalley.slope w)) (χ.compAddMonoidHom ((plain _ w.length).prod (.comp (.id _) (.snd _ _)))) (b.map (i : K →+* L)))
    le le (fun {R} _ _ _ => G.affLift (loop R) y) (fun φ _ => (Loop.maps _).affLift G y) fun _ => .refl _).1
    (by rw [chamber_scale, ← along_chamber]; exact Same.fixed ((Loop.maps (i : K →+* L)).affLift G y ▸ s.map _) ..) (chart (Basis.bits ε) 0) <| (G.B w k).le_of_forms fun f m => by
      have val (d : Γ) : ((G.model w k).coords _).eval (A.stack.O.proj d f.val) = algebraMap (AddMonoidAlgebra K Γ) L (.single d (((G.model w k).coords b).eval (A.stack.O.proj d f.val))) :=
        (A.stack.O.proj_mem d f.val L χ (b.map (i : K →+* L))).trans <| by
          rw [← map_value]; exact (map_mul (algebraMap (AddMonoidAlgebra K Γ) L) _ (algebraMap K _ _)).symm.trans (congrArg _ (by simp [genericChar]; rfl))
      rw [Coords.mem_pt _ f.mem, ← A.stack.O.sum_proj f.val] at m
      have := IsFractionRing.to_map_eq_zero_iff.1 (((map_sum ..).trans (Finset.sum_congr rfl fun d _ => (val d).symm)).trans ((map_sum ..).symm.trans m))
      rw [← A.stack.O.sum_proj f.val]
      exact Ideal.sum_mem _ fun (d : Γ) m => zero (A.stack.O.proj_mem d _) (by simpa [Finsupp.single_apply, m] using congr(($this).coeff d))
  have := Same.iff_eq.2 ((Basis.chamber_origin_eq_affLift_walk le).symm.trans ((Trace.chamber_point le _).trans (Same.iff_eq.1 this).symm))
  exact (G.pos_affLift (loop k) _).symm.trans ((G.pos_eq_iff _ (G.affLift_mem _ _)).2 ⟨1, one_mem _, _, this.symm, by simp⟩)

end ArthurParameters.Limit
