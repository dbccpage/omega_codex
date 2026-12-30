import Gln.GaussianModel.Arakelov.Currents.CycleModels.LatticeVolumes
import Gln.GaussianModel.QuaternionForms.Complements.Fields.SpectralParts.LatticeOnFrame

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace Arakelov.Current
open Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Submodule
open GaussianFoundations (Site)
open QuaternionForms.Text.Parts (exists_copy_lies)
open scoped ENNReal Pointwise Kronecker Classical
variable {X E κ ν : Type} [VField E] [Fintype κ] [Fintype ν]

variable (X E) in
abbrev Lat := Submodule (𝒪 E)ᵐᵒᵖ (X → E)

variable (X) in
structure Region where
  sites : Set Site
  big : ¬sites.Countable
  rel : X → X → Prop

instance instSMulCommClassForallMulOpposite𝒪 : SMulCommClass (X → E) (𝒪 E)ᵐᵒᵖ (X → E) := ⟨fun _ _ _ => funext fun _ => (mul_assoc ..).symm⟩

instance instSMulCommClassMulOpposite𝒪Forall : SMulCommClass (𝒪 E)ᵐᵒᵖ (X → E) (X → E) := .symm ..

def comb (v : κ → X → E) : (κ → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] X → E :=
  ⟨⟨fun c x => ∑ k, v k x * c k, fun _ _ => by ext; simp [mul_add, sum_add_distrib]⟩, fun _ _ => by ext; simp [sum_mul, mul_assoc]⟩

theorem comb_apply (v : κ → X → E) (c x) : comb v c x = ∑ k, v k x * c k := rfl

@[simp] theorem comb_single [DecidableEq κ] (v : κ → X → E) (k) : comb v (Pi.single k 1) = v k := by ext; simp [comb_apply, Pi.single_apply, apply_ite 𝒪.val]

theorem range_comb (v : κ → X → E) : (comb v).range = span _ (.range v) := le_antisymm
  (fun _ ⟨c, e⟩ => (mem_span_range_iff_exists_fun _).2 ⟨(op <| c ·), by rw [← e]; ext; simp [comb_apply]⟩) (span_le.2 (Set.range_subset_iff.2 fun k => ⟨_, comb_single v k⟩))

@[simp] theorem coe_sum (c : κ → 𝒪 E) : ((∑ k, c k : 𝒪 E) : E) = ∑ k, (c k : E) := map_sum (𝒪.incl E) ..

structure Mirrors (v : κ → X → E) (e : Matrix κ κ (𝒪 E)) : Prop where
  sum (j x) : ∑ k, v k x * e k j = v j x
  zero (c : κ → E) : (∀ x, ∑ k, v k x * c k = 0) → ∀ k, ∑ j, e k j * c j = 0

namespace Mirrors
variable {v : κ → X → E} {e : Matrix κ κ (𝒪 E)} (h : Mirrors v e)
include h

theorem comb_lin (c) : comb v (Mx.lin e c) = comb v c := funext fun x => by
  simp only [comb_apply, Mx.lin_apply, Matrix.mulVec, dotProduct, coe_sum, 𝒪.coe_mul, mul_sum, ← mul_assoc]; rw [sum_comm]; simp only [← sum_mul, h.sum]

theorem ker : (comb v).ker = (Mx.lin e).ker := Submodule.ext fun c => ⟨fun (z : _ = _) => funext fun k => 𝒪.ext (by simpa [Matrix.mulVec, dotProduct] using h.zero _ (congrFun z) k),
  fun (z : _ = _) => by rw [LinearMap.mem_ker, ← h.comb_lin, z, map_zero]⟩

theorem rk : Rk (span (𝒪 E)ᵐᵒᵖ (.range v)) ⊥ = .ofReal (Mx.rk e) := by rw [← range_comb, ← Mx.Rk_img, Mx.img, Rk.range_left, Rk.range_left]; exact congrArg _ h.ker

end Mirrors

theorem exists_denominator (c : κ → E) : ∃ d : E, IsUnit d ∧ ∀ k, 0 ≤ v (c k * d) := by
  suffices ∀ s : Finset κ, ∃ d : E, IsUnit d ∧ ∀ k ∈ s, 0 ≤ v (c k * d) by simpa using this univ
  refine Finset.induction ⟨1, by simp⟩ fun k s _ ⟨d, u, h⟩ => ?_
  obtain ⟨b, e, p, q, one⟩ := Valued.LengthLaw.exists_inverse_int (c k * d)
  refine ⟨d * e, u.mul (.of_mul_eq_one_right _ one), forall_mem_insert .. |>.2 ⟨?_, fun j m => mul_assoc (c j) .. ▸ (integers E).mul_mem (h j m) q⟩⟩
  rw [← mul_assoc, eq_sub_of_add_eq ((add_mul ..).symm.trans one)]; exact (integers E).sub_mem (one_mem _) ((integers E).mul_mem p q)

namespace Region
variable (U V : Region X) {L M L' M' : Lat X E} {a v w : X → E}

instance : Max (Region X) := ⟨fun U V => ⟨U.sites ∪ V.sites, by simp [U.big], U.rel ⊓ V.rel⟩⟩

variable (E) in
def ring : Subring (X → E) where
  carrier := {v | Lies U.sites v ∧ ∀ x y, U.rel x y → v x = v y}
  zero_mem' := ⟨.of_fixed (by simp), by simp⟩
  one_mem' := ⟨.of_fixed (by simp), by simp⟩
  neg_mem' h := ⟨h.1.of (by simp), by simpa using h.2⟩
  add_mem' h k := ⟨(lies_prod.2 ⟨h.1, k.1⟩).of (by simp +contextual), fun x y r => congrArg₂ (· + · : E → E → E) (h.2 x y r) (k.2 x y r)⟩
  mul_mem' h k := ⟨(lies_prod.2 ⟨h.1, k.1⟩).of (by simp +contextual), fun x y r => congrArg₂ (· * · : E → E → E) (h.2 x y r) (k.2 x y r)⟩

def Spans (L : Lat X E) : Prop := L ≤ span _ (L ∩ U.ring E)

def times (L M : Lat X E) : Lat X E := span _ ((L ∩ U.ring E : Set (X → E)) * (M ∩ V.ring E : Set (X → E)))

structure Apart : Prop where
  sites : Disjoint U.sites V.sites
  mix (x y) : ∃ z, U.rel z x ∧ V.rel z y

variable {U V}

theorem le_left : U.ring E ≤ (U ⊔ V).ring E := fun _ h => ⟨h.1.mono Set.subset_union_left, (h.2 · · ·.1)⟩

theorem le_right : V.ring E ≤ (U ⊔ V).ring E := fun _ h => ⟨h.1.mono Set.subset_union_right, (h.2 · · ·.2)⟩

theorem const_mem {c : E} (h : Lies U.sites c) : (fun _ => c) ∈ U.ring E := ⟨h.of fun _ e => funext fun _ => e, by simp⟩

theorem lies_entry {S} {e : Matrix κ κ (𝒪 E)} (h : Lies S e) (j k) : Lies S (e j k : E) := 𝒪.lies_coe.2 (h.of fun _ e => congr($e j k))

theorem spans_span {s} (h : s ⊆ (U.ring E : Set (X → E))) : U.Spans (span _ s) := span_mono (Set.subset_inter subset_span h)

theorem Spans.mul_mem (h : U.Spans L) (k : ∀ v ∈ L, v ∈ U.ring E → a * v ∈ M) (m : v ∈ L) : a * v ∈ M := (span_le (p := M.comap (.mulLeft _ a))).2 (fun v h => k v h.1 h.2) (h m)

theorem times_le {N} : U.times V L M ≤ N ↔ ∀ v ∈ L, v ∈ U.ring E → ∀ w ∈ M, w ∈ V.ring E → v * w ∈ N := by simp [times, span_le, Set.mul_subset_iff]

theorem mul_mem_times : v ∈ L → v ∈ U.ring E → w ∈ M → w ∈ V.ring E → v * w ∈ U.times V L M := (times_le.1 le_rfl v · · w)

@[gcongr] theorem times_mono (h : L ≤ L') (k : M ≤ M') : U.times V L M ≤ U.times V L' M' := times_le.2 fun _ a b _ c => mul_mem_times (h a) b (k c)

theorem spans_times : (U ⊔ V).Spans (U.times V L M) := spans_span (Set.mul_subset_iff.2 fun _ h _ k => mul_mem (le_left h.2) (le_right k.2))

theorem mul_mem_left (m : a ∈ U.ring E) (h : ∀ v ∈ L, a * v ∈ L') (i : v ∈ U.times V L M) : a * v ∈ U.times V L' M :=
  (times_le (N := .comap (.mulLeft _ a) (U.times V L' M))).2 (fun v p q w r s => by simpa [mul_assoc] using mul_mem_times (h v p) (mul_mem m q) r s) i

theorem exists_mirrors {v : κ → X → E} (m : ∀ k, v k ∈ U.ring E) : ∃ e, Lies U.sites e ∧ Mirrors v e := by
  obtain ⟨C, c, -⟩ := Saturated.exists_isCompl (Y := (comb v).ker) (saturated_bot_pi_field.comap _)
  obtain ⟨e, eq⟩ := Mx.exists_lin (C.projection _ c)
  have h : Mirrors v e := by
    refine ⟨fun j x => ?_, fun a z k => ?_⟩
    · have := LinearMap.sub_mem_ker_iff.1 (sub_projection_mem c (Pi.single j 1))
      rw [eq, comb_single] at this; simpa [comb_apply] using congrFun this.symm x
    obtain ⟨d, u, h⟩ := exists_denominator a
    have := (projection_apply_eq_zero_iff c (x := fun k => .mk _ (h k))).2 (funext fun x => by simp [comb_apply, ← mul_assoc, ← sum_mul, z])
    simpa [eq, Matrix.mulVec, dotProduct, ← mul_assoc, ← sum_mul, u.mul_left_eq_zero] using congr(($this k : E))
  obtain ⟨g, fix, l⟩ := exists_copy_lies (lies_pi.2 (m · |>.1)) U.big e
  have fix k x : g • v k x = v k x := congr($fix k x)
  refine ⟨_, l, fun j x => by simpa [smul_sum, fix] using congr(g • $(h.sum j x)), fun c z k => ?_⟩
  simpa [smul_sum] using congr(g • $(h.zero (g⁻¹ • c) (fun x => smul_left_cancel g (by simp [smul_sum, fix, z])) k))

def part (U : Region X) (L : Lat X E) (s : Finset (X → E)) : Finset (X → E) := {v ∈ s | v ∈ L ∧ v ∈ U.ring E}

@[simp] theorem mem_part {s} : v ∈ U.part L s ↔ v ∈ s ∧ v ∈ L ∧ v ∈ U.ring E := mem_filter

@[gcongr] theorem part_mono {s t} (h : s ⊆ t) : U.part L s ⊆ U.part L t := filter_subset_filter _ h

theorem Spans.eq (h : U.Spans L) : L = ⨆ s, span _ (U.part L s) :=
  le_antisymm (h.trans (span_le.2 fun v m => mem_iSup_of_mem {v} (subset_span (by simpa using m)))) (iSup_le fun _ => span_le.2 fun _ m => (mem_part.1 m).2.1)

theorem times_eq : U.times V L M = ⨆ s, span _ ((U.part L s : Set (X → E)) * (V.part M s : Set (X → E))) := le_antisymm
  (times_le.2 fun v _ _ w _ _ => mem_iSup_of_mem {v, w} (subset_span (Set.mul_mem_mul (by simp [*]) (by simp [*]))))
  (iSup_le fun _ => span_mono (Set.mul_subset_mul (fun _ m => (mem_part.1 m).2) fun _ m => (mem_part.1 m).2))

theorem range_mul (s t : Finset (X → E)) : Set.range (fun p : s × t => p.1.1 * p.2.1) = (s : Set (X → E)) * (t : Set (X → E)) := by ext; simp [Set.mem_mul]

namespace Apart
variable (h : U.Apart V)
include h

theorem symm : V.Apart U := ⟨h.1.symm, fun x y => (h.2 y x).imp fun _ => .symm⟩

theorem comm {a b : E} (p : Lies U.sites a) (q : Lies V.sites b) : Commute a b := (p.apart q h.1).commute

theorem commute (p : v ∈ U.ring E) (q : w ∈ V.ring E) : Commute v w := funext fun x => h.comm (p.1.apply x) (q.1.apply x)

theorem times_comm : U.times V L M = V.times U M L :=
  le_antisymm (times_le.2 fun _ a b _ c d => (h.commute b d).eq ▸ mul_mem_times c d a b) (times_le.2 fun _ a b _ c d => (h.commute d b).eq ▸ mul_mem_times c d a b)

theorem times_span {s t} (p : s ⊆ (U.ring E : Set (X → E))) (q : t ⊆ (V.ring E : Set (X → E))) : U.times V (span _ s) (span _ t) = span _ (s * t) := by
  refine le_antisymm (times_le.2 fun v a b w c _ => ?_) (span_mono (Set.mul_subset_mul (Set.subset_inter subset_span p) (Set.subset_inter subset_span q)))
  refine (span_le (p := .comap (.mulLeft _ v) (span _ (s * t)))).2 (fun w m => ?_) c
  exact Set.mem_of_eq_of_mem (s := span (𝒪 E)ᵐᵒᵖ (s * t)) (h.commute b (q m))
    ((span_le (p := .comap (.mulLeft _ w) (span _ (s * t)))).2 (fun v n => subset_span ⟨v, n, w, m, h.commute (p n) (q m)⟩) a)

theorem mem_times (s : U.Spans L) (p : w ∈ M) (q : w ∈ V.ring E) : v ∈ L → w * v ∈ U.times V L M := s.mul_mem fun _ a b => (h.commute b q).eq ▸ mul_mem_times a b p q

theorem exact {L : κ → Lat X E} (s : ∀ k, U.Spans (L k)) (d : Matrix κ κ (X → E)) (m : ∀ j k, d j k ∈ U.ring E)
    (exact : ∀ z ∈ Submodule.pi .univ L, d.mulVec z = 0 → ∃ y ∈ Submodule.pi .univ L, d.mulVec y = z) :
    ∀ z ∈ Submodule.pi .univ fun k => U.times V (L k) M, d.mulVec z = 0 → ∃ y ∈ Submodule.pi .univ fun k => U.times V (L k) M, d.mulVec y = z := fun z i zero => by
  obtain ⟨t, k⟩ := (Filter.eventually_all (l := .atTop) (p := fun k t => z k ∈ ⨆ w : V.part M t, (L k).map (.mulLeft _ w.1))).2 (fun k => by
    obtain ⟨t, i⟩ := (mem_iSup_of_directed _ (Monotone.directed_le fun _ _ l => by gcongr <;> exact l)).1 (times_eq.le (i k trivial))
    exact (Filter.eventually_ge_atTop t).mono fun _ l => span_le.2 (Set.mul_subset_iff.2 fun v p w q =>
      mem_iSup_of_mem ⟨w, part_mono l q⟩ (by exact ⟨v, (mem_part.1 p).2.1, (h.commute (mem_part.1 p).2.2 (mem_part.1 q).2.2).symm⟩)) i) |>.exists
  have w (j : V.part M t) := (mem_part.1 j.2).2
  have k i : ∃ u : V.part M t → _, (∀ j, u j ∈ L i) ∧ ∑ j, j.1 * u j = z i := by
    obtain ⟨f, m, e⟩ := (mem_iSup_iff_exists_finsupp _ _).1 (k i)
    choose u m eq using m
    exact ⟨u, m, (sum_congr rfl fun j _ => eq j).trans ((f.sum_fintype _ (by simp)).symm.trans e)⟩
  choose u mem eq using k
  obtain ⟨e, l, mir⟩ := exists_mirrors (w · |>.2)
  have c j k := const_mem (lies_entry l j k)
  have comm {a : V.part M t → _} (p : ∀ j, a j ∈ V.ring E) (u : κ → _ → X → E) k : d.mulVec (∑ j, a j * u · j) k = ∑ j, a j * d.mulVec (u · j) k := by
    simp only [Matrix.mulVec, dotProduct, mul_sum, (h.commute (m _ _) (p _)).left_comm]; exact sum_comm
  choose y p q using fun j => exact (∑ n, (fun _ => (e j n : E)) * u · n) (fun k _ => sum_mem fun n _ =>
    (s k).mul_mem (fun v a b => (h.commute b (c j n)).eq ▸ (L k).smul_mem (op (e j n)) a) (mem k n)) <| funext₂ fun k x => by
      rw [comm (c j), Finset.sum_apply]
      refine mir.zero _ (fun y => ?_) j
      obtain ⟨p, a, b⟩ := h.mix x y
      have same k n : u k n p = u k n x := span_induction (p := fun (v : X → E) _ => v p = v x) (fun _ m => m.2.2 _ _ a) rfl (by simp +contextual) (by simp +contextual) (s k (mem k n))
      have := congr($((comm (w · |>.2) u k).symm.trans (by simpa only [eq] using congrFun zero k)) p)
      simpa [Matrix.mulVec, dotProduct, same, (m _ _).2 _ _ a, (w _).2.2 _ _ b] using this
  refine ⟨(∑ j, j.1 * y j ·), fun k _ => sum_mem fun j _ => h.mem_times (s k) (w j).1 (w j).2 (p j k trivial), funext₂ fun k x => ?_⟩
  rw [comm (w · |>.2), ← eq]
  simp only [q, Finset.sum_apply, Pi.mul_apply, mul_sum, ← mul_assoc]; rw [sum_comm]; simp only [← sum_mul, mir.sum]

theorem mirrors {v : κ → X → E} {w : ν → _} {e f} (p : ∀ k, v k ∈ U.ring E) (q : ∀ k, w k ∈ V.ring E) (a : Lies U.sites e) (b : Lies V.sites f) (m : Mirrors v e) (n : Mirrors w f) :
    Mirrors (fun k : κ × ν => v k.1 * w k.2) (e ⊗ₖ f) := by
  have c i j k x := h.comm (lies_entry a i j) ((q k).1.apply x)
  refine ⟨fun j x => ?_, fun u z k => .trans ?_ (n.zero (fun l => ∑ j, e k.1 j * u (j, l)) (fun y => .trans ?_ (m.zero (fun j => ∑ l, w l y * u (j, l)) (fun x => ?_) k.1)) k.2)⟩
  · rw [Pi.mul_apply, ← m.sum, ← n.sum, sum_mul_sum, Fintype.sum_prod_type]; simp [mul_assoc, (c ..).left_comm]
  · simp [Fintype.sum_prod_type_right, mul_sum, mul_assoc, (h.comm (lies_entry a _ _) (lies_entry b _ _)).left_comm]
  · simp only [mul_sum, (c ..).left_comm]; exact sum_comm
  obtain ⟨t, r, s⟩ := h.mix x y
  simpa [Fintype.sum_prod_type, mul_sum, mul_assoc, (p _).2 _ _ r, (q _).2 _ _ s] using z t

theorem rk (p : U.Spans L) (q : V.Spans M) : Rk (U.times V L M) ⊥ = Rk L ⊥ * Rk M ⊥ := by
  have mono (U : Region X) (L : Lat X E) : Monotone fun s => (span _ (U.part L s) : Lat X E) := fun _ _ l => span_mono (part_mono l)
  conv_rhs => rw [p.eq, q.eq, Rk.iSup_left (mono ..).directed_le, Rk.iSup_left (mono ..).directed_le]
  have e s : Rk (span (𝒪 E)ᵐᵒᵖ ((U.part L s : Set (X → E)) * (V.part M s : Set (X → E)))) ⊥ = Rk (span _ (U.part L s) : Lat X E) ⊥ * Rk (span _ (V.part M s) : Lat X E) ⊥ := by
    have m (U : Region X) (L : Lat X E) (v : U.part L s) := (mem_part.1 v.2).2.2
    obtain ⟨⟨e, a, i⟩, f, b, j⟩ := exists_mirrors (m U L), exists_mirrors (m V M)
    rw [← range_mul, (h.mirrors (m U L) (m V M) a b i j).rk, Mx.rk_kronecker (a.apart b h.1), ENNReal.ofReal_mul (by simp), ← i.rk, ← j.rk, Subtype.range_coe_subtype,
      Subtype.range_coe_subtype]; rfl
  rw [times_eq, Rk.iSup_left (Monotone.directed_le fun _ _ l => by gcongr <;> exact l)]
  simp only [e, ENNReal.iSup_mul, ENNReal.mul_iSup]
  exact le_antisymm (iSup_le fun s => le_iSup₂_of_le s s le_rfl) (iSup₂_le fun s t => le_iSup_of_le (s ∪ t) (by gcongr <;> simp))

theorem share_le (p : U.Spans L) (q : V.Spans M) (l : L' ≤ L) (k : M' ≤ M) {t} (pos : 0 ≤ t) :
    Len (U.times V L' M ⊔ U.times V L M') (mulϖ t (U.times V L M)) + .ofReal t * (share (mulϖ t L) L' * share (mulϖ t M) M') ≤ .ofReal t * Rk (U.times V L M) ⊥ := by
  have lim {U : Region X} {L : Lat X E} (p : U.Spans L) L' : share (mulϖ t L) L' = ⨆ s, share (mulϖ t (span _ (U.part L s))) L' := by
    rw [← share_iSup (Monotone.directed_le fun _ _ l => by gcongr), ← mulϖ_iSup, ← p.eq]
  rw [lim p, lim q, times_eq (L := L'), times_eq (M := M'), ← iSup_sup_eq, Len.iSup_left (Monotone.directed_le fun _ _ l => by gcongr <;> exact l)]
  simp only [ENNReal.iSup_mul, ENNReal.mul_iSup, ENNReal.iSup_add, ENNReal.add_iSup, iSup_le_iff]
  intro a b c
  obtain ⟨s, la, lb, lc⟩ : ∃ s, a ⊆ s ∧ b ⊆ s ∧ c ⊆ s := ⟨a ∪ b ∪ c, by grind⟩
  grw [la, lb, lc]
  have m (U : Region X) (L : Lat X E) (v : U.part L s) := (mem_part.1 v.2).2.2
  let π := Ideal.Quotient.mk (Levels.atLeast E t)
  have split (U : Region X) (L L' : Lat X E) : ∃ e g : Matrix (U.part L s) (U.part L s) (𝒪 E), Lies U.sites e ∧ Lies U.sites g ∧ Mirrors Subtype.val e ∧ g * g = g ∧
      share (mulϖ t (span _ (U.part L s))) L' ≤ .ofReal (Mx.rk g) ∧ ∀ i j, π ((g * e) i j) = π (g i j) ∧ (j.1 ∈ L' → π (g i j) = 0) := by
    obtain ⟨e, a, i⟩ := exists_mirrors (m U L)
    let K := Mx.img (e - 1) ⊔ span _ ((Pi.single · 1) '' {j : U.part L s | j.1 ∈ L'})
    obtain ⟨Z, sat, -, le, rank⟩ := Levels.exists_lower (Y := K) ((Mx.fg_img _).sup (fg_span (Set.toFinite _))) pos
    obtain ⟨C, c, -⟩ := sat.exists_isCompl
    obtain ⟨g, eq⟩ := Mx.exists_lin (C.projection _ c)
    have deep {y} (h : y ∈ K) i : t ≤ QuaternionForms.v (Mx.lin g y i : E) := by
      obtain ⟨z, ⟨-, p⟩, y, q, rfl⟩ := mem_sup.1 (le h)
      rw [map_add, ← eq, (projection_apply_eq_zero_iff c).2 p, zero_add]
      exact mem_mulϖ_top_pi.1 (mulϖ_mono le_rfl le_top ((map_mulϖ _).le ⟨y, span_mono (by exact fun _ ⟨c, l, h⟩ => ⟨c, le_v_of_rks l, h⟩) q, rfl⟩)) i
    obtain ⟨σ, fix, b⟩ := exists_copy_lies a U.big g
    refine ⟨e, _, a, b, i, (smul_mul' σ g g).symm.trans (congrArg _ (Mx.lin_injective (by rw [Mx.lin_mul, ← eq]; exact isIdempotentElem_projection c))), ?_, fun i j => ⟨?_, fun m => ?_⟩⟩
    · rw [Mx.rk_copy, ← Mx.Rk_img, Mx.img, Rk.range_left, ← eq, Submodule.comap_bot, ker_projection, rank, ← Subtype.range_coe (s := (U.part L s : Set (X → E))), ← range_comb, LinearMap.range_eq_map,
        ← map_mulϖ, share_map_left]
      refine share_mono le_rfl (sup_le ?_ (span_le.2 ?_))
      · rintro _ ⟨y, rfl⟩; simpa [Matrix.sub_mulVec] using! Set.mem_of_eq_of_mem (s := L') (sub_eq_zero.2 (i.comb_lin y)) L'.zero_mem
      · rintro _ ⟨j, m, rfl⟩; simpa using m
    · rw [← fix, ← smul_mul']
      exact Ideal.Quotient.eq.2 (show (t : EReal) ≤ _ by
        have := deep (mem_sup_left (LinearMap.mem_range_self _ (Pi.single j 1))) i
        rw [← LinearMap.comp_apply, ← Mx.lin_mul] at this; simpa [← smul_sub, mul_sub] using this)
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (show (t : EReal) ≤ _ by simpa using deep (mem_sup_right (subset_span ⟨j, m, rfl⟩)) i)
  obtain ⟨⟨e, g, a, b, i, gg, le, k⟩, e', g', a', b', i', gg', le', k'⟩ := split U L L', split V M M'
  let c := comb fun p : U.part L s × V.part M s => p.1.1 * p.2.1
  have sub : c.range ≤ U.times V L M := by rw [range_comb, range_mul, times_eq]; exact le_iSup_of_le s le_rfl
  have sat : Saturated (Mx.img (g ⊗ₖ g')) := saturated_of_isCompl (LinearMap.IsIdempotentElem.isCompl (f := Mx.lin (g ⊗ₖ g')) <| (Mx.lin_mul (g ⊗ₖ g') (g ⊗ₖ g')).symm.trans <| by
    rw [← Mx.kronecker_mul _ _ (b.apart b' h.1).symm, gg, gg'])
  grw [le, le', ← ENNReal.ofReal_mul (Mx.rk_nonneg _), ← Mx.rk_kronecker (b.apart b' h.1), ← Mx.Rk_img, ← sub]
  rw [← saturated_bot.Len_level (Mx.fg_img _), ← saturated_bot_pi_field.Len_level (fg_range c), sup_bot_eq, sup_bot_eq]
  let K := (mulϖ t ⊤).comap (Mx.lin (g ⊗ₖ g'))
  have mem {y} (h : ∀ i, π (Mx.lin (g ⊗ₖ g') y i) = 0) : y ∈ K := mem_mulϖ_top_pi.2 fun i => Ideal.Quotient.eq_zero_iff_mem.1 (h i)
  have ker : c.ker ≤ K := (h.mirrors (m U L) (m V M) a a' i i').ker.trans_le fun y (z : _ = _) => mem fun i => by
    have := congr(π (Mx.lin (g ⊗ₖ g') $z i))
    rw [← LinearMap.comp_apply, ← Mx.lin_mul, ← Mx.kronecker_mul _ _ (a.apart b' h.1).symm] at this
    simpa [Matrix.mulVec, dotProduct, (k ..).1, (k' ..).1] using this
  rw [← Len.add_of_le (X := c.range) (Y := K.map c) LinearMap.map_le_range (by
    rw [c.range_eq_map, ← map_mulϖ]; exact map_mono (map_le_iff_le_comap.1 ((map_mulϖ _).trans_le (mulϖ_mono le_rfl le_top)))), add_comm]
  refine add_le_add ?_ (Len.mono_left (sup_le (span_le.2 (Set.mul_subset_iff.2 fun v p w q => ?_)) (span_le.2 (Set.mul_subset_iff.2 fun v p w q => ?_))))
  · rw [c.range_eq_map, Len.map_map, sup_eq_left.2 ker, ← Len.range_left, ← Len.self_inf _ (mulϖ t ⊤), ← Mx.img, sat.inf_mulϖ, inf_top_eq]
  · have p := mem_part.1 p
    exact ⟨Pi.single (⟨v, mem_part.2 ⟨p.1, l p.2.1, p.2.2⟩⟩, ⟨w, q⟩) 1, mem fun _ => by simp [(k ..).2, p], comb_single ..⟩
  · have q := mem_part.1 q
    exact ⟨Pi.single (⟨v, p⟩, ⟨w, mem_part.2 ⟨q.1, ‹M' ≤ M› q.2.1, q.2.2⟩⟩) 1, mem fun _ => by simp [(k' ..).2, q], comb_single ..⟩

end Apart
end Region
end Arakelov.Current
