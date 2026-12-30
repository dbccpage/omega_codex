import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.WeilFormLifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Topology Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Weil2
open GeneralLinearForms.WeilForms (Pre)
open GeneralLinearForms.Twisted (s_dec)
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] {F : Candidate} {i : N →+* Qbar} {m : ℕ}

namespace Datum
variable (D : Datum K N) (s : ∀ k, IsobaricSumProperties (D.E k))
abbrev tree : Twisted.Datum K N :=
  { ι := D.ι, E := D.E, X := D.X, em := D.em, embeddingEquivariant := D.equivariant, f := fun k => (D.P k).toIsobaricSumUnshifted, δ := fun k => (D.P k).roots, has := fun k => ((s k).has _).1 }
abbrev norm : Datum K N :=
  { ι := D.ι, E := D.E, X := D.X, em := D.em, equivariant := D.equivariant, P := D.P, d := fun k => (D.P k).toIsobaricSumUnshifted.rank
    rank := fun k => ((s k).max (D.P k) _ _ ((s k).has _).1 .rfl).2.1.symm }
instance : TopologicalSpace (F.pre.WeilFormLGroup (D.tree s) i) := (fun (G : Pre) (T : Twisted.Datum K N) => (inferInstance : TopologicalSpace (G.WeilFormLGroup T i))) F.pre (D.tree s)
theorem norm_eq : D.norm s = D := by
  have h : (fun k => (D.P k).toIsobaricSumUnshifted.rank) = D.d := funext fun k => ((D.norm s).rank k).symm.trans (D.rank k)
  obtain ⟨ι, E, X, em, e, P, d, r⟩ := D
  obtain rfl : (fun k => (P k).toIsobaricSumUnshifted.rank) = d := h
  rfl
variable {D s} {p : Nat.Primes} {e : Qbar →+* PadicAlgCl p}

theorem local_iff {d : ℕ} {c : ℝ} {w : F.W} (h : c = ((p : ℕ) : ℝ) ^ d) : F.IsLocal e c w ↔ F.pre.IsLocal e d w := h ▸ .rfl
theorem inertia_iff {G : F.pre.WeilFormLGroup (D.tree s) i} : IsInertia (D := D.norm s) e G ↔ Pre.IsInertia e G := and_congr_right' (local_iff (pow_zero _).symm)
theorem satake_iff {Q} {G : F.pre.WeilFormLGroup (D.tree s) i} : IsSatake (D := D.norm s) e Q G ↔ Pre.IsSatake e Q G := by
  refine and_congr_right fun h => ?_
  have l : F.IsLocal e (q (Q.under (𝓞 K))) G.1.2 ↔ _ := local_iff (by rw [q]; exact_mod_cast (s_dec K N p _ Q h).2.1)
  have n (k x j n) : q (Q.under (𝓞 K)) ^ j = q (below (D.em k x) Q) ^ n ↔ Twisted.placeAbsNorm₂ (Q.under (𝓞 K)) ^ (1 * j) = Twisted.placeAbsNorm₂ (Twisted.below (D.em k x) Q) ^ n := by
    rw [one_mul, q, q]
    exact_mod_cast Iff.rfl
  refine ⟨fun ⟨u, f, a, c⟩ => ⟨⟨_, fun k x => ((s k).sat ..).2 ⟨u k x, rfl⟩, by rw [pow_one]; exact f, fun k x j m b d => c k x j m b ((n ..).2 d)⟩, l.1 a⟩,
    fun ⟨⟨a, g, f, c⟩, b⟩ => ⟨fun k x => (((s k).sat ..).1 (g k x)).1, by rw [pow_one] at f; exact f, l.2 b, fun k x j m b d => ?_⟩⟩
  exact (c k x j m b ((n ..).1 d)).trans (congrArg _ (((s k).sat ..).1 (g k x)).2.symm)
theorem satakeOf_iff {r : F.pre.WeilFormLGroup (D.tree s) i → Matrix (Fin m) (Fin m) ℂ} {S} : SatakeOf (D := D.norm s) r S ↔ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q G,
    Pre.IsSatake e Q G → ∀ b, S (Q.under (𝓞 K)) b ↔ b = (r G).charpoly.roots ∧ ∀ J, Pre.IsInertia e J → r J = 1 := by
  have j (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) : (∀ J, IsInertia (D := D.norm s) (F := F) (i := i) e J → r J = 1) ↔ ∀ J, Pre.IsInertia e J → r J = 1 :=
    forall_congr' fun J => imp_congr_left (inertia_iff (s := s) (G := J))
  refine ⟨fun h p e Q G a b => ?_, fun h p _ e Q G a b => ?_⟩
  · rw [← j]
    exact h p e Q G ((satake_iff (s := s) (G := G)).2 a) b
  · have := h ⟨p, Fact.out⟩ e Q G ((satake_iff (s := s) (p := ⟨p, Fact.out⟩) (G := G)).1 a) b
    exact this.trans (and_congr_right' (j ⟨p, Fact.out⟩ e).symm)
theorem isLift_iff (r : UnitaryRep (F.pre.WeilFormLGroup (D.tree s) i) m) (Y) : Datum.IsLift (D := D.norm s) (F := F) (i := i) r Y ↔ Y.rank = m ∧ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q G,
    Pre.IsSatake e Q G → ∀ b, Satake Y (Q.under (𝓞 K)) b ↔ b = (r G).val.charpoly.roots ∧ ∀ J, Pre.IsInertia e J → r J = 1 := by
  have one (U : ComplexUnitaryGroup₂ m) : U = 1 ↔ U.val = 1 := Subtype.ext_iff
  simp only [one]
  exact and_congr_right' (satakeOf_iff (s := s) (r := fun G => (r G).val))
end Datum
open GeneralLinearForms.MainStatements₂.Weil2.Datum

theorem shifted (Y : Isobaric K) (x : ℝ) (Y' : Shifted K) (v b) {u : ℝ} (hu : q v ^ (-x) = u) : ((∀ y ∈ Y.map (·, x) + Y', y.1.conductor v = 0) ∧ Shifted.roots (Y.map (·, x) + Y') v = b) ↔
    ∃ a a', Satake Y v a ∧ ((∀ y ∈ Y', y.1.conductor v = 0) ∧ Y'.roots v = a') ∧ b = a.map (fun z : ℂ => z * (u : ℂ)) + a' := by
  subst hu
  have r : Shifted.roots (Y.map (·, x) + Y') v = (Y.roots v).map (fun z : ℂ => z * ((q v ^ (-x) : ℝ) : ℂ)) + Y'.roots v := by
    simp only [Shifted.roots, Isobaric.roots, Multiset.add_bind, Multiset.bind_map, Multiset.map_bind]
  have c : (∀ y ∈ Y.map (·, x) + Y', y.1.conductor v = 0) ↔ Y.conductor v = 0 ∧ ∀ y ∈ Y', y.1.conductor v = 0 := by
    simp only [Isobaric.conductor, Multiset.mem_add, or_imp, forall_and, Multiset.sum_eq_zero_iff, Multiset.forall_mem_map_iff]
  rw [r, c]
  exact ⟨fun ⟨⟨a, b⟩, e⟩ => ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, e.symm⟩, fun ⟨_, _, ⟨a, e⟩, ⟨b, e'⟩, h⟩ => ⟨⟨a, b⟩, by rw [h, e, e']⟩⟩

theorem unbounded {M : GoodFieldModel.Model} (fd : GoodFieldModel.GoodFieldModelHypotheses M) {F : Pre} {θ} (T : GoodFieldModel.WeilGroup₄.Tied M F θ) (B : F.Basic) {D : Twisted.Datum K N}
    (key : ∀ m (r : UnitaryRep (F.WeilFormLGroup D i) m), ∃ Y : Isobaric K, Y.rank = m ∧ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q G,
      Pre.IsSatake e Q G → ∀ b, Satake Y (Q.under (𝓞 K)) b ↔ b = (r G).val.charpoly.roots ∧ ∀ J, Pre.IsInertia e J → r J = 1) (r : F.WeilFormLGroup D i →ₜ* GL (Fin m) ℂ) :
    (∃ s : Multiset (ℝ × (d : ℕ) × UnitaryRep (F.WeilFormLGroup D i) d), ∀ G, (r G).val.charpoly.roots = s.bind fun x => (x.2.2 G).val.charpoly.roots.map (· * (Real.exp (-x.1 * F.pos G.1.2) : ℂ))) ∧
    ∃ Y : Shifted K, (Y.map (·.1.n)).sum = m ∧ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q G, Pre.IsSatake e Q G → ∀ b,
      ((∀ y ∈ Y, y.1.conductor (Q.under (𝓞 K)) = 0) ∧ Y.roots (Q.under (𝓞 K)) = b) ↔ b = (r G).val.charpoly.roots ∧ ∀ J, Pre.IsInertia e J → (r J).val = 1 := by
  obtain ⟨L, hL⟩ := Lift.line T B D i
  obtain ⟨t, hs⟩ := WeilForms.Unb.pieces L r
  simp only [hL] at hs
  obtain ⟨Y, rk, h⟩ : ∃ Y : Shifted K, (Y.map (·.1.n)).sum = (t.map (·.2.1)).sum ∧ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q (G : F.WeilFormLGroup D i), Pre.IsSatake e Q G → ∀ b,
      ((∀ y ∈ Y, y.1.conductor (Q.under (𝓞 K)) = 0) ∧ Y.roots (Q.under (𝓞 K)) = b) ↔
        (b = t.bind fun x => (x.2.2 G).val.charpoly.roots.map (· * (Real.exp (-x.1 * F.pos G.1.2) : ℂ))) ∧ ∀ x ∈ t, ∀ I, Pre.IsInertia e I → x.2.2 I = 1 := by
    clear hs
    induction t using Multiset.induction_on with
    | empty => exact ⟨0, rfl, fun p e Q G _ b => by simp [Shifted.roots, eq_comm]⟩
    | cons x t ih =>
      obtain ⟨Y', rk, h⟩ := ih
      obtain ⟨Y, rY, l⟩ := key _ x.2.2
      refine ⟨Y.map (·, x.1) + Y', by rw [Multiset.map_add, Multiset.sum_add, rk, Multiset.map_cons, Multiset.sum_cons, ← rY, Multiset.map_map]; rfl, fun p e Q G hG b => ?_⟩
      have k : q (Q.under (𝓞 K)) ^ (-x.1) = Real.exp (-x.1 * F.pos G.1.2) := by
        rw [Lift.pos_eq fd hG.2.2, mul_comm, ← Real.rpow_def_of_pos (pow_pos (Nat.cast_pos.2 p.2.pos) _), ← Nat.cast_pow, ← (s_dec K N p _ Q hG.1).2.1, q]
      rw [shifted _ _ _ _ _ k, Multiset.cons_bind, Multiset.forall_mem_cons]
      constructor
      · rintro ⟨a, a', c, c', rfl⟩
        rw [l p e Q G hG] at c
        rw [h p e Q G hG] at c'
        exact ⟨by rw [c.1, c'.1], c.2, c'.2⟩
      · exact fun c => ⟨_, _, (l p e Q G hG _).2 ⟨rfl, c.2.1⟩, (h p e Q G hG _).2 ⟨rfl, c.2.2⟩, c.1⟩
  refine ⟨⟨t, hs⟩, Y, ?_, fun p e Q G hG b => ?_⟩
  · have := congrArg Multiset.card (hs 1)
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin, Multiset.card_bind] at this
    rw [rk, this]
    exact congrArg _ (Multiset.map_congr rfl fun x _ => by rw [Function.comp_apply, Multiset.card_map, LanglandsGroupStatements.uni_card])
  · have k : ∀ I, Pre.IsInertia e I → ((r I).val = 1 ↔ ∀ x ∈ t, x.2.2 I = 1) := fun I hI => by
      have z : F.pos I.1.2 = 0 := by simpa using Lift.pos_eq fd hI.2
      rw [Units.val_eq_one, WeilForms.Unb.one_iff_on r _ L.cpt ((hL I).trans z), hs]
      simp only [z, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one, Multiset.map_id', Multiset.mem_bind, WeilForms.Unb.one_iff]
      exact ⟨fun h x a c b => h c ⟨x, a, b⟩, fun h c b => b.elim fun x a => h x a.1 c a.2⟩
    exact (h p e Q G hG b).trans (and_congr ⟨fun a => a.trans (hs G).symm, fun a => a.trans (hs G)⟩
      ⟨fun h I hI => (k I hI).2 fun x a => h x a I hI, fun h x a I hI => (k I hI).1 (h I hI) x a⟩)

theorem lifts [Footing] (W : CommonWitness) (gK : Good K) (D : Datum K N) (i : N →+* Qbar) (w : F.IsWeil) (gd : ∀ k, Good (D.E k)) : D.Lifts F i ∧ D.Parameter F i W.L := by
  have s k := (GoodField₂.formProperties_of_good (gd k)).sum
  have A := (GoodField₂.formProperties_of_good gK).sum
  rw [← D.norm_eq s]
  replace w := w.pre
  obtain ⟨θ, T, -⟩ := tied W w
  obtain ⟨Ψ, hΨ⟩ := Lift.param (D := D.tree s) (P := D.P) (i := i) T w gd fun _ => rfl
  have B := (W.api K gK).bijection (i.comp (algebraMap K N))
  have mem {z} {u : F.W} (e : F.gal u = W.L.gal z) : u ∈ F.pre.H (i.comp (algebraMap K N)) → z ∈ W.L.sub (i.comp (algebraMap K N)) := fun h =>
    (Transfers.mem _ _ _).2 (e ▸ Pre.mem_H.1 h)
  have on : ∀ u ∈ F.sub (i.comp (algebraMap K N)), ∃ z, (Ψ z).1.2 = u := fun u hu => by
    obtain ⟨z, rfl⟩ := T.onto u
    exact ⟨⟨z, mem (T.gal z) hu⟩, (hΨ _).2⟩
  have key (m) (r : UnitaryRep (F.pre.WeilFormLGroup (D.tree s) i) m) : ∃ Y, W.L.IsParameter _ Y (r.comp Ψ) ∧ ∀ Y', Datum.IsLift (D := D.norm s) (F := F) (i := i) r Y' ↔ Y' = Y := by
    obtain ⟨Y, hY, -⟩ := B.automorphic m (r.comp Ψ)
    have st := Lift.sat (D := D.tree s) (P := D.P) T w gd (fun _ => rfl) hΨ gK r hY
    refine ⟨Y, hY, fun Y' => (isLift_iff r Y').trans ⟨fun h => A.foundations.unique _ _ ?_, ?_⟩⟩
    · filter_upwards [Transfers.ae A Y, Lift.unique (D := D.tree s) (P := D.P) T w gd (fun _ => rfl) hΨ gK (S := fun v => ∀ b, Satake Y' v b ↔ Satake Y v b)
        fun p e Q G a b => (h.2 p e Q G a b).trans (st p e Q G a b).symm] with v a b
      exact ((b _).2 a).2
    · rintro rfl
      obtain ⟨ρ, hρ⟩ := B.parameter Y'
      exact ⟨by simpa using (hρ 1).symm.trans (hY 1), st⟩
  refine ⟨⟨fun p _ e Q h u => ?_, fun m r => ?_, ⟨Ψ.toMonoidHom.range, fun u hu => (on u hu).elim fun z h => ⟨_, ⟨z, rfl⟩, h⟩, fun m r Y h => ?_⟩, fun m r => ?_⟩,
    Ψ, fun z => (hΨ z).1, on, fun m r Y h z G v => ?_⟩
  · exact (Lift.satake (D := D.tree s) (P := D.P) T w gd (fun _ => rfl) hΨ gK ⟨p, Fact.out⟩ e Q _ h fun k x => ((s k).sat ..).2 ⟨u k x, rfl⟩).imp fun G => (satake_iff (s := s) (p := ⟨p, Fact.out⟩) (G := G)).2
  · obtain ⟨Y, -, h⟩ := key m r
    exact ⟨Y, (h Y).2 rfl, fun Y' => (h Y').1⟩
  · obtain ⟨Y₀, hY, k⟩ := key m r
    obtain rfl := (k Y).1 h
    exact (B.cuspidal Y m _ hY).trans (and_congr_right' (forall_congr' fun V => imp_congr_left ⟨fun a ⟨_, z, e⟩ => e ▸ a z, fun a z => a ⟨_, z, rfl⟩⟩))
  swap
  · obtain ⟨Y₀, hY, k⟩ := key m r
    obtain rfl := (k Y).1 h
    have hz := mem v.1.1 (Pre.Over.mem (F := F.pre) G.2)
    exact (hY ⟨z, hz⟩).trans (Lift.val_trace (D := D.tree s) (P := D.P) (G' := G) w r (hΨ ⟨z, hz⟩).1 v)
  obtain ⟨⟨t, ht⟩, Y, rk, h⟩ := unbounded (D := D.tree s) (i := i) W.liftingCondition T w.1.basic (fun m r => (key m r).imp fun Y h => (isLift_iff (s := s) r Y).1 ((h.2 Y).2 rfl)) r
  exact ⟨⟨t, fun G => by rw [height_eq]; exact ht G⟩, Y, rk, (satakeOf_iff (s := s) (r := fun G => (r G).val)).2 h⟩

variable (K) in
def none : Datum K K where
  ι := Empty
  E _ := K
  X _ := Gal(K/K)
  em k := k.elim
  equivariant k := k.elim
  P k := k.elim
  d k := k.elim
  rank k := k.elim

def proj (F : Candidate) (i : K →+* Qbar) : (none K).weilForm F i →ₜ* F.sub i where
  toFun G := ⟨G.1.2, Pre.Over.mem (F := F.pre) G.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_induced_dom (f := fun G : (none K).weilForm F i => (G.1.1.left, G.1.2))).snd.subtype_mk _
def sect {i : K →+* Qbar} (w : F.sub i) : (none K).weilForm F i := ⟨(1, w), (Pre.over_one (F := F.pre)).2 w.2⟩

theorem gives_iff {i : K →+* Qbar} (r : UnitaryRep (F.sub i) m) (P) : F.Gives r P ↔ Datum.IsLift (r.comp (proj F i)) P := by
  have u (v : Pl K) := WeilForms.WeilUnitaryRepresentations.under v v fun _ => .rfl
  have j {p : ℕ} [Fact p.Prime] (e : Qbar →+* PadicAlgCl p) : (∀ x : F.sub i, F.IsLocal e 1 x → r x = 1) ↔ ∀ J, IsInertia e J → (r.comp (proj F i) J).val = 1 :=
    ⟨fun h J hJ => congrArg _ (h _ hJ.2), fun h x hx => Subtype.ext (h (sect x) ⟨rfl, hx⟩)⟩
  refine and_congr_right' ⟨fun h p _ e Q G a b => ?_, fun h p _ e v w a c b => ?_⟩
  · have c := a.2.2.2.1
    rw [u] at c ⊢
    exact (h p e Q (proj F i G) a.1 c b).trans (and_congr_right' (j e))
  · obtain ⟨σ, hσ⟩ := (LanglandsGroupStatements.s_fr K K).ex v
    have := h p e v (sect w) ⟨a, fun k => k.elim, by rw [Subsingleton.elim (SemidirectProduct.right _) σ]; exact hσ, by rwa [u], fun k => k.elim⟩ b
    rw [u] at this
    exact this.trans (and_congr_right' (j e).symm)

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := by
  obtain ⟨W⟩ := world
  refine ⟨satake_char (GoodField₂.formProperties_of_good g).level, fun F i m r w => ?_, fun F N _ _ _ _ D i w gd => (lifts W g D i w gd).1⟩
  have l := (lifts W g (none K) i w fun k => k.elim).1
  obtain ⟨S, hS, c⟩ := l.cuspidal
  simp only [gives_iff]
  refine ⟨l.lift m _, fun P h => (c m _ P h).trans (and_congr_right' (forall_congr' fun V => imp_congr_left ⟨fun a x => ?_, fun a G => a _⟩))⟩
  obtain ⟨G, hG, e⟩ := hS x x.2
  exact (show proj F i G = x from Subtype.ext e) ▸ a ⟨G, hG⟩

theorem group [Footing] (W : CommonWitness) (K : Type) [Field K] [NumberField K] (g : Good K) : Group Good W.L K := by
  refine ⟨fun F i m r P z x w h k => ?_, fun F N _ _ _ _ D i w gd => (lifts W g D i w gd).2⟩
  obtain ⟨Ψ, -, -, l⟩ := (lifts W g (none K) i w fun k => k.elim).2
  exact l m _ P ((gives_iff r P).1 h) z (sect x) ⟨k, fun k => k.elim⟩

end GeneralLinearForms.MainStatements₂.Weil2
