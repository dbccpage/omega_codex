import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.IndependentCopies
import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.Orders
import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.SymmetricSystem
import Gln.GaussianModel.Cohomology.Field.Defs

noncomputable section
namespace GaussianCohomology.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Laurent Filter
open RamanujanBound.DeFinettiTheory (exists_ringHom_of_rel)
variable {k R W I : Type} [Field k] [OpField R] [Algebra k R] [Ring W] [Algebra k W] {x : I → Finset (R × W)} {r : I → ℝ} (h : ∀ F, Solvable k x r F)
include h

theorem exists_limit : ∃ Y : Limit x r, ∀ s c, Y.w s (algebraMap k W c) = Y.ρ (algebraMap k R c) := by
  choose c inj using fun A : Finset Site => (Set.exists_injOn_iff_injective (s := (A : Set Site))).2 ⟨_, (Fin.succ_injective _).comp A.equivFin.injective⟩
  choose N ρ w ρw ww indep using fun j : Finset Site × Finset I => exists_stage (h j.2) (j.1.card + 1)
  obtain ⟨M, _, Ψ, τ, mean, one, mul, conj⟩ := exists_orders (atTop ×ˢ atTop) fun j => N j
  have ne {s t : Site} (n : s ≠ t) : ∀ᶠ j : Finset Site × Finset I in atTop ×ˢ atTop, c j.1 s ≠ c j.1 t := by
    classical exact ((eventually_ge_atTop {s, t}).prod_inl _).mono fun j l => (inj _).ne (l (by simp)) (l (by simp)) n
  refine ⟨⟨M, Ψ.comp (RingHom.pi fun a => (ρ a.2).toRingHom), fun s => Ψ.comp (RingHom.pi fun a => (w a.2 (c _ (a.1 s))).toRingHom), τ, one, mul _ _,
    fun _ _ => conj _ _, fun _ => conj _ _, fun _ _ _ => mean.commute (.of_forall fun _ => ρw ..),
    fun _ _ n => mean.commute fun g => (ne (g.injective.ne n)).mono fun j n => ww j n _ _, fun {t} f d => ?_⟩,
    fun s z => congrArg Ψ (funext fun a => ((w ..).commutes z).trans ((ρ _).commutes z).symm)⟩
  refine (congrArg (Indep t · _) (funext fun u => map_value Ψ ..)).mp (mean.indep fun g => ?_)
  have a := f.eventually_all.2 fun u m => f.eventually_all.2 fun v n => eventually_imp_distrib_left.2 fun e : u ≠ v =>
    ne (g.injective.ne (Disjoint.ne_of_mem (d m n e) u.mem v.mem))
  have b := f.eventually_all.2 fun u _ => (eventually_ge_atTop ({u.index} : Finset I)).prod_inr (atTop : Filter (Finset Site))
  exact (a.and b).mono fun j e => by simpa [Leaf.op, value] using indep j t (fun s => c _ (g s)) f d e.1 fun u m => e.2 u m (by simp)

theorem exists_ext : ∃ (E : Ext k R) (w : Site → W →ₐ[k] E), (∀ (g : Laurent.Sym) s b, g • w s b = w (g s) b) ∧ (∀ s a b, Commute (E.emb a) (w s b)) ∧
    ∀ s i, ‖value (x i) E.emb (w s)‖ = r i := by
  obtain ⟨Y, scalar⟩ := exists_limit h
  let X := {a // ∃ S : Set Site, S.Countable ∧ Y.Gen S a}
  let _ : MulAction Laurent.Sym X :=
    { smul g a := ⟨fun f => a.1 (f * g), a.2.elim fun _ h => ⟨_, h.1.image g, h.2.copy g⟩⟩, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  let old (a : R) : X := ⟨fun g => Y.ρ (g • a), (exists_lies a).imp fun _ => .imp_right .old⟩
  let new (s : Site) (b : W) : X := ⟨fun g => Y.w (g s) b, {s}, by simp, .new b rfl⟩
  have copy (g : Laurent.Sym) (a) : old (g • a) = g • old a := Subtype.ext (funext fun _ => congrArg Y.ρ (smul_smul ..))
  have base (a) : (old a).1 1 = Y.ρ a := congrArg Y.ρ (one_smul ..)
  obtain ⟨L, _, _, _, A, real⟩ := RamanujanBound.DeFinettiTheory.exists_products (Y := Y.symmetric) (f := fun a : X => a.1 1) (·.2) old copy Y.ρ base
  obtain ⟨j, hj⟩ := exists_ringHom_of_rel real.rel old Y.ρ base
  choose w hw using fun s => exists_ringHom_of_rel real.rel (new s) (Y.w s) fun _ => rfl
  have rel (u v) := real.rel (u - v)
  simp only [map_sub, sub_eq_zero] at rel
  let φ : R →ₒ Op L := ⟨j, fun g a => by rw [hj, hj, ← real.smul, copy], RamanujanBound.norm_ringHom j⟩
  let _ := algebraAlong k φ
  refine ⟨.ofOpHom k φ,
    fun s => ⟨w s, fun c => (hw s (algebraMap k W c)).trans (.trans (congrArg A (Subtype.ext (by simp [new, old, scalar]))) (hj (algebraMap k R c)).symm)⟩,
    fun g s b => ?_, fun s a b => ?_, fun s i => ?_⟩
  · change g • w s b = w (g s) b
    rw [hw, hw, ← real.smul]; rfl
  · change j a * w s b = w s b * j a
    simpa [hj, hw] using rel (.of (old a) * .of (new s b)) (.of (new s b) * .of (old a)) (by simpa [base, new] using (Y.ρ_w a s b).eq)
  obtain ⟨S, c, l⟩ := exists_lies fun p : x i => p.1.1
  let u : Leaf x := ⟨i, 1, s, insert s S, .inl rfl, fun p m => by simpa using (l.apply ⟨p, m⟩).mono (Set.subset_insert s S)⟩
  let t : X := ⟨Y.op u, _, c.insert s, Y.gen_op u⟩
  have := rel (.of t) (value (x i) (fun a => .of (old a)) fun b => .of (new s b)) (by simp [map_value, t, u, old, new, Limit.op_one, Leaf.op])
  simp only [map_value, FreeRing.lift_of, ← hj, ← hw] at this
  exact (congrArg norm this.symm).trans ((real.norm t (c.insert s) ⟨_, .range u le_rfl⟩ ⟨_, .ker u le_rfl⟩).trans (Limit.Test.range u le_rfl).rk_eq)

end GaussianCohomology.DeFinettiTheory
