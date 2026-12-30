import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.SuccessiveMinimaInverse
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.HermitianForms
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.CompactSupports
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.FundamentalFamilies
noncomputable section
open Filter Function Topology Set
namespace ArtinAllFields.Ch.PD.SuccessiveMinimaFlag
open Cut (rk rk_le pre)
variable {K V : Type} [Field K] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} {N m i t u : ℕ} {ev : (Fin N → K) → V →ₗ[ℝ] ℝ}
  {q : GeneralLinearOver K N → CoordSubspace K N → V} {Δ : Subgroup (GeneralLinearOver K N)} {Λ : Submodule ℤ (Fin N → K)} {F : CoordSubspace K N} {v : FibreVertex₂ K N} {x : Fin N → K} {P Q : X} {a b : ℝ} {j j' : ℤ}
variable [NumberField K] [NeZero N] [NeZero m] [MulAction (GeneralLinearOver K N) X] (h : IsForms X ev q) (L : IsLat Δ Λ) (neat : IsNeat Δ) [FiniteDimensional ℝ V]
  {D : ℕ} (o : Orient X D) {c : List (FibreVertex₂ K N) → ℤ} (per : (fib K N m).IsPer Δ (D + 1) c) (cl : ∀ t, ¬ (fib K N m).bd t → bdry c t = 0)
  (one : ∀ᶠ t in atTop, ∀ P, ∀ᶠ u in atTop, dg o (back h m t u) P c = 1)
include L neat per cl one

theorem dual_fib : (fib K N m).IsDual Δ D c :=
  isDual rfl Cut.valid_fib bd_nil o (fun γ => h.inv D o γ) (fun _ => id) (fun _ => .inl) per cl (ev_good h L m)
    (one.mono fun t k => ⟨_, _, geo_fib m h L neat t, fun P _ => k P⟩)

theorem dual_cut (F : CoordSubspace K N) (i) (lo : 0 < i) (hi : i < m) : (cut m F i).IsDual (Δ.subgroupOf (par F)) D ((cut m F i).keep c) := by
  have ok (s) (k : (fib K N m).ok s) := or_iff_not_imp_right.2 (Cut.cut_admissible_of_not_boundary (F := F) lo hi s k)
  refine isDual (S := Good h Λ m) rfl Cut.valid_cut (Cut.cut_bd lo hi _ bd_nil) o (fun γ => h.inv D o γ) (fun _ => And.left) ok (Cut.per_cut per F i)
    (fun t nb => ?_) (fun s => (ev_good h L m s).mono fun t k γ => k ⟨γ, γ.2⟩) ?_
  · rw [bdry_keep Cut.valid_cut (fun s k => ok s (per.supp s k).2.1) nb, cl t (mt (Cut.cut_bd lo hi t) nb)]
  filter_upwards [one, per.toSup.cof.eventually fun s _ => ev_good h L m s] with t one gd
  obtain ⟨U, -, g⟩ := geo h L neat (F := F) ((par F).subtype.comp (Δ.subgroupOf (par F)).subtype) (Subtype.val_injective.comp Subtype.val_injective)
    (by simp [MonoidHom.range_comp]) (fun _ _ => rfl) (fun _ _ => rfl) hi (by omega) (bnd := (cut m F i).bd) (fun s => by
      refine ⟨?_, Or.rec (Cut.cut_bd lo hi s) fun ⟨_, E, a, b⟩ => ⟨_, b, by simp [a, lo.ne', hi.ne]⟩⟩
      rintro ⟨⟨E, j⟩, sh, rfl | rfl | rfl, a, b, c⟩
      exacts [.inl ⟨E, .inl ⟨by simpa using a, sh⟩⟩, .inr ⟨lo, E, by simpa using b, sh⟩, .inl ⟨E, .inr ⟨by simpa using c, sh⟩⟩]) t
  refine ⟨U, _, g, fun P p => ?_⟩
  filter_upwards [one P, g.congr o p (x := (cut m F i).keep c) (y := c) fun s => by
    have a := fun k => ok s (per.supp s k).2.1; have b := gd s; clear * - a b; unfold Fib.keep; grind] with u a b using b.trans a

theorem oriented (γ : GeneralLinearOver K N) : ∃ Δ' w, Δ'.Commensurable Δ ∧ (fib K N m).IsPer Δ' (D + 2) w ∧
    ∀ t, ¬ (fib K N m).bd t → c (t.map ((fib K N m).act γ)) - c t = bdry w t := by
  have v := Cut.valid_fib (K := K) (N := N) (m := m)
  have cm := (isNeat_comap_conj neat γ).arith.trans neat.arith.symm
  set Δ₁ := Δ.comap (MulAut.conj γ).toMonoidHom
  have i₁ : (Δ₁ ⊓ Δ).relIndex Δ ≠ 0 := by rw [Subgroup.inf_relIndex_right]; exact cm.1.relIndex_ne_zero
  have sup := (per.toSup.conj v (γ := γ⁻¹) (Δ' := Δ₁) (by simp [Δ₁, mul_assoc])).index v (Δ' := Δ₁ ⊓ Δ) (by rw [Subgroup.inf_relIndex_left]; exact cm.2.relIndex_ne_zero)
  rw [inv_inv] at sup
  obtain ⟨a, w, -, pw, e⟩ := Fn.dual_int v ((dual_fib h L neat o per cl one).mono v inf_le_right i₁) le_rfl
    (sup.per fun δ k t => by rw [← per.inv _ k.1 (t.map ((fib K N m).act γ)), Fn.mv_mv v, Fn.mv_mv v]; simp)
    fun t => (Fn.del_mv v γ c t).trans (Fn.del_eq_zero.2 (fun t _ => cl t) _)
  suffices a = 1 from ⟨_, w, ⟨⟨i₁⟩, ⟨by simp [Subgroup.relIndex_eq_one.2 inf_le_right]⟩⟩, pw, fun t nb => by simp [e, this, pw.toSup.del_eq nb]⟩
  have cc := per.toSup.cof
  have ca := (per.toSup.smul a).cof
  have cw := (pw.toSup.le inf_le_right).cof
  obtain ⟨t, one, g₁, g₂⟩ := (one.and ((((sup.le inf_le_right).cof.sub (ca.add cw.bdry)).eventually fun s _ => ev_good h L m s).and
    (cc.bdry.eventually fun s _ => ev_good h L m s))).exists
  have g := geo_fib m h L neat t
  obtain ⟨P, -⟩ := g.ne
  obtain ⟨u, ⟨e₁, e₂⟩, off, e₃⟩ := (((one P).and (one (γ⁻¹ • P))).and ((g.off₁ (mem_univ P)).and (g.congr o (mem_univ (γ⁻¹ • P))
    (x := fun t => c (t.map ((fib K N m).act γ))) (y := (c · • a) + bdry w)
    fun s k => ⟨g₁ s (sub_ne_zero.2 k), by_contra fun nb => k (by simp [e, pw.toSup.del_eq nb])⟩))).exists
  have of := (g.proper.of_θ o (γ⁻¹ • P)).map (g.eqv u)
  rw [← g.proper.localDegree_smul o (g.eqv u) h.toIsLin (h.inv D o) γ⁻¹ cc fun s k => off s ⟨g₂ s k, not_imp_comm.1 (cl s) k⟩, dg, ← pair_mv γ] at e₁
  simp only [List.map_map, comp_def, back_smul, inv_smul_smul] at e₁
  refine .trans ?_ (e₃.symm.trans e₁)
  rw [dg, ca.add_pair cw.bdry of, cw.pair_bdry of, pair_eq_zero (c := w) fun s _ => by rw [← ArtinSoluble.Z.K.cob_map, o.closed]; rfl, add_zero]
  exact ((cc.map_pair of (zmultiplesHom ℤ a)).trans (by rw [← dg, e₂]; simp)).symm

end SuccessiveMinimaFlag

open NumberField
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {N : ℕ} [NeZero N] {Δ : Subgroup (GeneralLinearOver K N)}

theorem exists_oriented (m : ℕ) [NeZero m] (neat : IsNeat Δ) : ∃ c, (fib K N m).IsDual Δ (dimX K N) c ∧
    (∀ (F : CoordSubspace K N) i, 0 < i → i < m → (cut m F i).IsDual (Δ.subgroupOf (par F)) (dimX K N) ((cut m F i).keep c)) ∧
    ∀ γ, ∃ Δ' w, Δ'.Commensurable Δ ∧ (fib K N m).IsPer Δ' (dimX K N + 2) w ∧
      ∀ t, ¬ (fib K N m).bd t → c (t.map ((fib K N m).act γ)) - c t = bdry w t := by
  obtain ⟨V, _, _, _, X, _, ev, q, e, h⟩ := exists_forms K N
  obtain ⟨Λ, L⟩ := exists_isLat neat
  obtain ⟨o⟩ := e ▸ nonempty_orient h.isOpen h.convex
  obtain ⟨c, per, cl, one⟩ := SuccessiveMinimaFlag.exists_one m h L neat o
  exact ⟨c, SuccessiveMinimaFlag.dual_fib h L neat o per cl one, SuccessiveMinimaFlag.dual_cut h L neat o per cl one, SuccessiveMinimaFlag.oriented h L neat o per cl one⟩

theorem exists_dual (m : ℕ) [NeZero m] (h : IsNeat Δ) : ∃ c, (fib K N m).IsDual Δ (dimX K N) c ∧
    ∀ (F : CoordSubspace K N) i, 0 < i → i < m → (cut m F i).IsDual (Δ.subgroupOf (par F)) (dimX K N) ((cut m F i).keep c) :=
  (exists_oriented m h).imp fun _ k => ⟨k.1, k.2.1⟩

theorem exists_fund_fib {𝒜 : Type} (m : ℕ) [NeZero m] (α : GeneralLinearOver K N →* Equiv.Perm 𝒜) : ∃ f, (fib K N m).IsFund (dimX K N) α {a | IsNeat (stab α [a])} f := by
  obtain e | ⟨a, ha⟩ := eq_empty_or_nonempty {a | IsNeat (stab α [a])}
  · rw [e]
    exact ⟨fun _ _ => 0, ⟨Cut.valid_fib, by simp, by simp, rfl, fun _ _ => Fn.per_zero, by simp, by simp [bdry]⟩, by simp⟩
  obtain ⟨c, du, -, ori⟩ := exists_oriented m ha
  refine du.exists_fund Cut.valid_fib ori (fun γ b hb => ?_) fun b hb => ⟨hb.arith.trans ha.arith.symm, (exists_dual m hb).imp fun _ => And.left⟩
  refine (congrArg IsNeat (Subgroup.ext fun δ => ?_)).mp (isNeat_comap_conj hb γ⁻¹)
  simp [Fn.mem_stab₁, Equiv.symm_apply_eq]

end ArtinAllFields.Ch.PD
