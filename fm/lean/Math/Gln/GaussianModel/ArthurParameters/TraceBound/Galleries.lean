import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Defs
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.Proper
import Gln.GaussianModel.ArthurParameters.Trace.IwahoriAction

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground} {u u' w : List C.Node} {i j : ℕ}

variable (𝔊) in
def frobenius : Frob 𝔊.k := ⟨𝔊.p, 𝔊.F₀.f, 𝔊.F₀.f_pos⟩

@[simp] theorem frobenius_q : (frobenius 𝔊).q = 𝔊.q := 𝔊.F₀.q_eq.symm
@[simp] theorem frobenius_σ : (frobenius 𝔊).σ = frob 𝔊 := by ext; simp [Frob.σ_apply]

variable (G 𝔊) in
abbrev Mixed := GL n (𝔊.L 𝔊.k) ⧸ G.I (𝔊.disc 𝔊.k)

def twist : Mixed G 𝔊 → Mixed G 𝔊 := Quotient.map' 𝔊.σ fun a b h => by
  rw [QuotientGroup.leftRel_apply] at h ⊢
  rw [← map_inv, ← map_mul]; exact σ_mem h

@[simp] theorem twist_mk (g : GL n (𝔊.L 𝔊.k)) : twist (g : Mixed G 𝔊) = 𝔊.σ g := rfl
@[simp] theorem twist_smul (g : GL n (𝔊.L 𝔊.k)) (c : Mixed G 𝔊) : twist (g • c) = 𝔊.σ g • twist c := QuotientGroup.induction_on c fun _ => by simp

theorem twist_injective : Function.Injective (twist (G := G) (𝔊 := 𝔊)) := fun a b => QuotientGroup.induction_on a fun a => QuotientGroup.induction_on b fun b e =>
  QuotientGroup.eq.2 (mem_of_σ (by simpa [QuotientGroup.eq] using! e))

@[irreducible] def mix (j : ℕ) (x : (G.B w 𝔊.k).Point) : Mixed G 𝔊 := G.chain (𝔊.disc 𝔊.k) w (teich 𝔊 (Classical.epsilon (Trace.pt G w · = x))) j

theorem mix_eq_iff (l : G.stride * (i + j) < 𝔊.r) {x : (G.B u 𝔊.k).Point} {y : (G.B w 𝔊.k).Point} : mix i x = mix j y ↔ ch i x = ch j y := by
  rw [mix, mix, ch, ch, QuotientGroup.eq, QuotientGroup.eq, (close_pair ..).mem_iff l]

theorem mix_pt (l : G.stride * (j + j) < 𝔊.r) (le : j ≤ w.length) (m) : mix j (Trace.pt G w m) = G.chain (𝔊.disc 𝔊.k) w (teich 𝔊 m) j := by
  rw [mix, QuotientGroup.eq, (close_pair ..).mem_iff l, ← QuotientGroup.eq, ← chamber_point le m, ch]

theorem mix_mor (l : G.stride * (j + j) < 𝔊.r) (le : j ≤ w.length) {x : (G.B w 𝔊.k).Point} (c : IsMax x) :
    mix j (((frobenius 𝔊).mor w).toFun x) = twist (mix j x) := by
  obtain ⟨m, rfl⟩ := exists_pt c
  simp [mix_pt l le, σ_chain]

theorem over_iff (l : G.stride * (2 * (u.length + w.length)) < 𝔊.r) {x : (G.B (u ++ w) 𝔊.k).Point} (c : IsMax x) :
    (frobenius 𝔊).Over u w x ↔ mix u.length x = twist (mix (u.length + w.length) x) := by
  rw [← mix_mor (by linarith) (by simp) c, mix_eq_iff (by nlinarith), Frob.chamber_mor_eq_act _ (by simp) c, Frob.Over]

theorem exists_action (l : G.stride * (2 * (u.length + w.length)) < 𝔊.r) {g} (m : g ∈ G.I (𝔊.disc 𝔊.k)) (fix : 𝔊.σ g = g) :
    ∃ f : Mor (G.B (u ++ w) 𝔊.k) (G.B (u ++ w) 𝔊.k), (∀ x, IsMax x → ∀ j ≤ u.length + w.length, mix j (f x) = g • mix j x) ∧
      ∀ z ∈ OnHull Ends, push f ((frobenius 𝔊).slice u w z) ≡ (frobenius 𝔊).slice u w z [SMOD Trace.Rat ((frobenius 𝔊).Over u w)] := by
  obtain ⟨g', c⟩ := exists_close m
  refine (slice_invariant (frobenius 𝔊) (c.mem_loop (by omega) m) fun x j le => ?_).imp fun f => .imp_left fun h x cx j le => ?_
  · rw [ch]
    generalize Classical.epsilon (Trace.pt G u · = x) = m
    have d := close_chamber (G := G) (𝔊 := 𝔊) (w := u) m j
    exact QuotientGroup.eq.2 (by simpa using ((c.mul d).σ.inv.mul (c.mul d.σ)).mem_loop (by nlinarith) (by rw [map_mul, fix, inv_mul_cancel]; simp))
  replace h := h x cx j (by simpa)
  simp only [mix, ch, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at h ⊢
  exact (((close_chamber ..).inv.mul (c.mul (close_chamber ..))).mem_iff (by nlinarith)).2 h

variable {𝔖 : Setup G 𝔊 w} {E : Embedding 𝔖} (M : E.Moduli) (S : Side G 𝔊 w)

theorem over_pt (m) : (frobenius 𝔊).Over u w (Trace.pt G _ m) ↔ Carrier.Over G 𝔊 u w m := by
  rw [Frob.Over, chamber_point (by simp), chamber_point (by simp), Frob.act_chamber, eq_comm, QuotientGroup.eq, Carrier.Over, map_chamber, frobenius_σ]

theorem exists_ball (b : Ball 𝔖) : ∃ Φ, IsMap (hull ((frobenius 𝔊).Over b.u w)) Φ ∧ ∀ m h, Φ (Trace.pt G _ m) = (M.germ (b.path (m := m) h)).pt := by
  have scale {m m' : Gal 𝔊.k} (h h') {χ} (e : co G _ (sc _ χ m) = co G _ m') {g a} (mem : a ∈ M.X.deg (M.map.deg g)) :
      (M.germ (b.path (m := m') h')).coords.eval a = χ (b.degree (E.weight g)) * (M.germ (b.path (m := m) h)).coords.eval a :=
    M.eval_eq (χ.compAddMonoidHom (b.degree.comp E.weight)) (fun s => b.value_same (E.isSection s) h h' (co_eq_iff.1 e :)) mem
  have : Nonempty (M.X.Coords 𝔊.k) := M.X.generic.exists_isMax.elim fun _ h => (Variety.Point.exists_coords h.2).nonempty
  obtain ⟨Φ, h⟩ := (Function.factorsThrough_iff (f := fun m : {m // Carrier.Over G 𝔊 b.u w m} => co G (b.u ++ w) m.1) fun m => (M.germ (b.path m.2)).coords).1
    fun m m' e => Variety.Coords.ext <| AlgHom.ext <| DirectSum.Decomposition.inductionOn M.X.deg (by simp) (fun {g} a => by
      obtain ⟨g, rfl⟩ := M.bijective.2 g
      exact (scale m'.2 m.2 (χ := 1) (by rw [sc_one]; exact e.symm) a.2).trans (one_mul _)) (by simp +contextual)
  replace h (m : Gal 𝔊.k) (o) : Φ (co G _ m) = (M.germ (b.path o)).coords := (congrFun h ⟨m, o⟩).symm
  have lies {m} (h : (co G _ m).pt ∈ hull ((frobenius 𝔊).Over b.u w)) := (over_pt m).1 ((mem_hull (isMax_pt m)).1 h)
  let d := AddEquiv.ofBijective _ M.bijective
  refine (exists_isLift (e := (b.degree.comp E.weight).comp d.symm.toAddMonoidHom) (Φ := Φ) (upper_hull ((frobenius 𝔊).Over b.u w))
    fun s => ⟨fun {v v'} χ a e => ?_, fun R _ _ _ _ l top ⟨x, a, z⟩ => ?_⟩).imp fun f l =>
      ⟨l.1, fun m o => (l.pt _ ((mem_hull (isMax_pt m)).2 ((over_pt m).2 o))).trans congr(($(h m o)).pt)⟩
  · have a' := Variety.Coords.pt_eq_iff.2 ⟨χ, e⟩ ▸ a
    obtain ⟨m, rfl⟩ := (G.model _ _).coords_surjective v
    obtain rfl := co_sc.2 e
    rw [h _ (lies a), h _ (lies a')]
    exact scale _ _ rfl (g := d.symm s.deg) ((d.apply_symm_apply _).symm ▸ s.mem)
  obtain ⟨m, e⟩ := (G.model _ _).lift l top
  have o : Carrier.Over G 𝔊 b.u w m := over_of_map (fun φ : R →ₐ[𝔊.k] 𝔊.k => (φ : R →+* 𝔊.k)) (fun _ => eq_zero_of_points) fun φ => lies <| by
    let v : Variety.Coords _ 𝔊.k := ⟨φ.comp l, fun h => RingHom.ker_ne_top φ (top_le_iff.1 (top ▸ Ideal.map_le_iff_le_comap.2 h))⟩
    rw [co_map e (v := v) rfl]
    exact upper_hull _ (v.mem_zeros.2 fun c h => by simp [v, z c h]) a
  obtain ⟨ψ, p, -⟩ := M.existsUnique_eval (b.path o)
  exact ⟨ψ s.val, fun φ v q => by rw [← co_map e q, h _ (o.map _), p, b.map_path]⟩

theorem length_side : S.front.length + S.back.length = w.length ∧ S.word.length = w.length := by
  have a := congr(($S.eq).length)
  have b := congr(($S.word_eq).length)
  simp at a b; omega

def Lies (c : ℕ → Mixed G 𝔊) (z : Path 𝔊.k 𝔖) : Prop :=
  ∀ j ≤ w.length, twist ↑(z.ch j) = if j ≤ S.front.length then twist (c (S.back.length + j)) else c (j - S.front.length)

variable (u) in
theorem exists_map (g : G.points 𝔊.F.K) (le : u.length ≤ 𝔖.radius) : ∃ Φ, IsMap (hull ((frobenius 𝔊).Over (G := G) u S.word)) Φ ∧
    ∀ x, IsMax x → (frobenius 𝔊).Over u S.word x → ∃ z, Φ x = (M.germ z).pt ∧ Lies S (fun j => 𝔊.const 𝔊.k g.1 • mix (u.length + j) x) z := by
  have ⟨len, len'⟩ := length_side S
  have roomy := 𝔖.roomy
  set F := frobenius 𝔊
  have total : (u ++ S.word).length = u.length + w.length := by simp [len']
  let one := Mor.of (.id (G.B (u ++ S.word) 𝔊.k))
  have self (x) : one x = x := Variety.Map.pt_id _
  have cl : IsClosed (hull (F.Over (G := G) u S.word)) := isClosed_hull (isClosed_hull_chamber_eq (i := u.length) (by simp) le_rfl one (F.mor _)) fun x c => by
    simp [mem_hull c, self, F.chamber_mor_eq_act, c, Frob.Over]
  let c (j) (x : (G.B (u ++ S.word) 𝔊.k).Point) := if j ≤ u.length + w.length then ch j ((F.mor _).toFun x) else ch (j - w.length) x
  obtain ⟨r, mr, hr, -⟩ := exists_splice (u ++ S.back ++ w) cl c (fun j => if j < u.length + w.length then (F.mor _).deg (unit j) else one.deg (unit (j - w.length)))
    (by simp [c]) fun j l => by
      by_cases lt : j < u.length + w.length
      · refine ⟨_, F.mor _, j, false, by omega, List.IsPrefix.getElem ⟨S.back, ?_⟩ _, by simp only [lt]; rfl, by simp [c, lt, lt.le]⟩
        simp [← S.word_eq, S.eq]
      refine ⟨_, one, j - w.length, false, by simp at l; omega, ?_, by simp [lt], fun x cx o => ?_⟩
      · have := S.eq; have := S.word_eq; grind
      have succ : j + 1 - w.length = j - w.length + 1 := by omega
      obtain rfl | gt := (not_lt.1 lt).eq_or_lt
      · simpa [c, self, F.chamber_mor_eq_act, cx, len', succ] using o.symm
      · simp [c, self, lt, gt.not_ge, succ]
  obtain ⟨Φ, mΦ, hΦ⟩ := exists_ball M ⟨g, g.2, u ++ S.back, by simp; omega⟩
  have lies (x) (cx : IsMax x) (o : F.Over u S.word x) : F.Over (u ++ S.back) w (r x) := by
    rw [Frob.Over, hr x cx o _ (by simp), hr x cx o _ (by simp; omega)]
    simp only [c, List.length_append, Nat.add_sub_cancel, show u.length + S.back.length ≤ u.length + w.length by omega, ↓reduceIte]
    rw [F.chamber_mor_eq_act (by omega) cx]
    split_ifs with h
    · simpa [show S.back.length = 0 by omega, F.chamber_mor_eq_act, cx, len'] using congr(F.act $o)
    · rfl
  have mor {x : (G.B (u ++ S.word) 𝔊.k).Point} {j} (l : j ≤ u.length + w.length) (c : IsMax x) : mix j ((F.mor _).toFun x) = twist (mix j x) :=
    mix_mor (𝔖.lt (by omega)) (by omega) c
  have onto (x : (G.B (u ++ S.word) 𝔊.k).Point) (c : IsMax x) : ∃ y, IsMax y ∧ (F.mor _).toFun y = x := by
    obtain ⟨m, rfl⟩ := exists_pt c
    let e := RingEquiv.ofBijective F.σ ⟨RingHom.injective _, fun c => IsAlgClosed.exists_pow_nat_eq c (F.one_lt.trans' one_pos)⟩
    exact ⟨_, isMax_pt (m.map e.symm), (F.mor_pt _).trans (congrArg _ (by ext; exact e.apply_symm_apply _))⟩
  obtain ⟨s, ms, -, inv⟩ := ((F.mor (G := G) (u ++ S.word)).comp (F.mor _)).isLift.1.exists_inverse isClosed_univ
    (fun x ⟨_, a⟩ y ⟨_, b⟩ e => chamber_ext a b fun j l => (mix_eq_iff (𝔖.lt (by omega))).1 <| twist_injective <| twist_injective <| by
      simpa [mor (total ▸ l), a, b] using congr(mix j $e)) isUpperSet_univ fun x _ c => by
    obtain ⟨y, d, rfl⟩ := onto x c
    obtain ⟨x, -, rfl⟩ := onto y d
    exact ⟨x, trivial, rfl⟩
  have back (x) (cx : IsMax x) {j} (l : j ≤ u.length + w.length) : mix j x = twist (twist (mix j (s x))) := by
    simpa [mor l, ms.isMax trivial cx] using congr(mix j $(inv (x := x) trivial)).symm
  have os (x) (cx : IsMax x) (o : F.Over u S.word x) : F.Over u S.word (s x) := by
    rw [over_iff (𝔖.lt (by omega)) cx, back x cx (by omega), back x cx (by omega)] at o
    exact (over_iff (𝔖.lt (by omega)) (ms.isMax trivial cx)).2 (twist_injective (twist_injective o))
  replace ms := ms.mono (upper_hull (F.Over u S.word)) (Set.subset_univ _)
  refine ⟨_, (mΦ.comp mr (Trace.maps mr lies)).comp ms (Trace.maps ms os), fun x cx o => ?_⟩
  have cs := ms.isMax ((mem_hull cx).2 o) cx
  obtain ⟨m, e⟩ := exists_pt (mr.isMax ((mem_hull cs).2 (os x cx o)) cs)
  refine ⟨_, congr(Φ $e).symm.trans (hΦ m ((over_pt m).1 (e ▸ lies _ cs (os x cx o)))), fun j l => ?_⟩
  have := hr _ cs (os x cx o) ((u ++ S.back).length + j) (by simp; omega)
  rw [Ball.path_chamber, ← Ball.frobenius_property, ← twist_mk, Ball.ch, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, ← mix_pt (𝔖.lt (by simp; omega)) (by simp; omega), e]
  simp only [c, List.length_append, show u.length + S.back.length + j ≤ u.length + w.length ↔ j ≤ S.front.length by omega] at this ⊢
  split_ifs at this ⊢ <;> rw [(mix_eq_iff (𝔖.lt (by omega))).2 this, back x cx (by omega)]
  · rw [mor (by omega) cs]; simp [add_assoc]
  · rw [show u.length + S.back.length + j - w.length = u.length + (j - S.front.length) by omega]; simp

end ArthurParameters.Bound
