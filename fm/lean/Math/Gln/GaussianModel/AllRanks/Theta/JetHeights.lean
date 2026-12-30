import Gln.GaussianModel.AllRanks.Theta.ThinCell
import Gln.GaussianModel.AllRanks.Heights.ScalarMatrices
import Gln.GaussianModel.AllRanks.AmbientModel.MonomialModel
namespace Grand.Theta
open GaussianFoundations Maass RankTwoForms.Planes Filter Topology Polynomial Weil
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (F : RankTwoForms.Planes.Frame W Q) {ω ω' : τ → Qbar[X]}
  {B : L.Map Unit Unit} {d d' v ε : ℝ} {c : Qbar} {D V : L.Div} {x y : τ → Qbar}

noncomputable def mulMap (ω : τ → Qbar[X]) (B : L.Map Unit Unit) (d : ℝ) : L.Map Unit Unit := F.mul Unit ω * B * F.cut Unit (1 - d)

theorem mul_C (h : Adm x) : (F.mul Unit fun i => C (x i)) = F.act fun i => x i • 1 :=
  Lin.Map.ext fun y => funext fun k => by simpa [Acts.mul] using F.oper_C_mul h .id y k

theorem mor_jet_mulMap (q : IsMonic Adm Q ω d) (l : d ≤ 1) (b : ∀ v, B.image (F.polys Unit v) = F.polys Unit v)
    (m : (F.jet Unit c ε * B * F.cut Unit v).Mor 0 fun _ => D) (a : Adm x)
    (h : ∀ j : τ → ℕ, (∀ᶠ i in τ.𝒰, j i < Q.len ε i) → W.Size V fun i => x i * (taylor c (ω i)).coeff (j i)) :
    (F.mul Unit (fun i => C (x i)) * F.jet Unit c ε * mulMap F ω B d * F.cut Unit v).Mor 0 fun _ => V + D := by
  have o := IsOper.mul ((IsOper.taylor (Powers.adm c)).poly q.poly)
  have o' := (IsOper.cut (Q.len ε)).comp ((IsOper.cut fun i => Nat.card Unit * Q i).comp o)
  have k := F.mor_oper (κ := Unit) (κ' := Unit) (v := ε) (D := V) ((IsOper.mul (.const a)).comp o') fun j _ u => by
    simp only [coeff_C_mul, coeff_modByMonic_X_pow, coeff_mul_X_pow', mul_ite, mul_zero]
    exact SumClosed.ite (fun l => SumClosed.ite (fun _ => SumClosed.ite (fun _ => h _ (l.mono fun _ => by omega)) fun _ => SumClosed.zero)
      fun _ => SumClosed.zero) fun _ => SumClosed.zero
  refine (((k.add_const D).mono (by simp) (by simp)).comp (m.comp (Lin.Map.mor_zero_iff.2 (F.neutral_cut (v := 1 - d))))).congr fun y => ?_
  simp only [mulMap, Lin.Map.comp_apply, Lin.Map.mul_apply]
  rw [F.jet_mul (.adm _) q.poly q.degLe ((b (1 - d)).le (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩, rfl⟩)) (by linarith) (by simp),
    F.cut_cut, F.cut_cut, min_comm, F.mem_polys.1 (F.jet_mem_polys (.adm _) ..), mul_C F a, F.cut_eq ε, Acts.rem, Acts.mul, F.oper_oper_cut (.cut _) o]
  exact funext (F.oper_C_mul a o' _)

variable {K : Type} [Field K] [NumberField K] {e : K →+* Qbar} {E Dx Dy : Weil.Divisor K}

theorem hasSize_ratioRel_jet (q : IsMonic Adm Q ω d) (q' : IsMonic Adm Q ω' d') (l : d ≤ 1) (l' : d' ≤ 1)
    (b : ∀ v, B.image (F.polys Unit v) = F.polys Unit v) (m : (F.jet Unit c ε * B * F.cut Unit v).Mor 0 fun _ => D) (D0 : 0 ≤ D) (E0 : 0 ≤ E)
    (hx : HasLogs e Dx x) (hy : HasLogs e Dy y) (h : ∀ j : τ → ℕ, (∀ᶠ i in τ.𝒰, j i < Q.len ε i) →
      (Poles e E fun i => x i * (taylor c (ω i)).coeff (j i)) ∧ Poles e E fun i => x i * (y i * (taylor c (ω' i)).coeff (j i))) :
    HasSize (ratioRel (F.jet Unit c ε).ker (F.polys Unit v) (mulMap F ω B d) (mulMap F ω' B d' * number W y)) ((Weil.deg E + ddeg D) * max ε 0) 0 := by
  obtain ⟨u, V, u0, a, a', V0, deg, size⟩ := Weil.exists_unit e W E0
  have ax := a.mul hx.poles.adm
  have m₁ := mor_jet_mulMap F (V := V) q l b m ax fun j l => by simpa only [mul_assoc] using size _ (h j l).1
  have m₂ := mor_jet_mulMap F (V := V) q' l' b m (ax.mul hy.poles.adm) fun j l => by simpa only [mul_assoc] using size _ (h j l).2
  have inj : Function.Injective (F.mul Unit fun i => C (u i * x i)) := Function.LeftInverse.injective fun z =>
    (F.mul_mul (.const (hx.zeros.adm.mul a')) (.const ax) z).trans (by simp only [← C_mul, ← mul_inv_rev, inv_mul_cancel₀ (mul_ne_zero (u0 _) (hx.ne _))]; simp)
  have comm (f : L.Map Unit Unit) (z) : f ((number W y).1 z) = (number W y).1 (f z) :=
    congr($((commute_of_indep (g := f) ⟨∅, hy.on_number, by simp⟩).eq) z).symm
  obtain ⟨f, k, key⟩ : ∃ f : L.Map (Unit ⊕ Unit) Unit, (f.Mor 0 fun _ => V + D) ∧ ∀ z z', f (Sum.elim z z') = F.mul Unit (fun i => C (u i * x i))
      (F.jet Unit c ε (mulMap F ω B d (F.cut Unit v z) - mulMap F ω' B d' ((number W y).1 (F.cut Unit v z')))) :=
    ⟨_, (m₁.copair m₂.neg).mono (by simp) (by simp), fun z z' => by
      rw [map_sub, map_sub, comm, comm, hy.val_eq F, ← mul_C F hy.poles.adm, F.mul_mul (.const ax) (.const hy.poles.adm)]; simp [sub_eq_add_neg]⟩
  have n := Neutral.prod (F.neutral_polys (κ := Unit) (v := v)) (F.neutral_polys (κ := Unit) (v := v))
  rw [show ratioRel _ _ _ _ = (F.polys Unit v).prod (F.polys Unit v) ⊓ f.ker from Lin.Sub.rel_ext fun z z' => by
    rw [rel_ratioRel, Lin.Sub.rel_inf, Lin.Sub.rel_prod]
    refine and_congr_right fun h => ?_
    simp only [Lin.Sub.Rel, Lin.Map.mem_preimage, Lin.Sub.mem_bot, key, map_eq_zero_iff _ inj, F.mem_polys.1 h.1, F.mem_polys.1 h.2, Lin.Map.mul_apply]]
  have r (X) : rk (f.image X) ≤ max ε 0 := by
    refine (rk_mono (Lin.Map.image_le_iff.2 fun z _ => ?_)).trans ((F.rk_polys_eq_min (κ := Unit) (le_max_right ..)).trans_le (min_le_left ..))
    rw [Lin.Map.mem_preimage, ← Sum.elim_comp_inl_inr z, key, ← add_zero (max ε 0)]
    exact F.mul_mem_polys (.const ax) (.const _) (F.polys_mono (le_max_left _ 0) (F.jet_mem_polys (.adm _) _ _)) (le_max_right ..)
  have := k.ht_ker_add_image n.1
  have pos := divisor_degree_nonneg (add_nonneg V0 D0)
  grw [r, n.2, map_add, deg] at this
  exact .of_height_le₂ (Bdl.inf n.1 (k.bundle_preimage₂ Bdl.bot)) (by linarith [ht_nonneg (k.bundle_image n.1)])

end Grand.Theta
