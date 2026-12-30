import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part04

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open PadicInt
variable {p : ℕ} [Fact p.Prime]

theorem et_red_iff (n : ℕ) (x y : ℤ_[p]) : toZModPow n x = toZModPow n y ↔ dist x y ≤ (p : ℝ) ^ (-n : ℤ) := by
  rw [dist_eq_norm, norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

theorem et_cont_iff {X : Type} [TopologicalSpace X] (f : X → ℤ_[p]) :
    Continuous f ↔ ∀ n, IsLocallyConstant fun x => toZModPow n (f x) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  constructor
  · intro hf n
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    simp only [et_red_iff]
    exact hf.continuousAt.eventually (Metric.closedBall_mem_nhds (f x) (zpow_pos hp _))
  · intro hf
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_neg_lt p hε
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (hf n) x] with y hy
    exact ((et_red_iff n _ _).1 hy).trans_lt hn

theorem et_lim (x : ∀ n, ZMod (p ^ n)) (hx : ∀ n, ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)) (x (n + 1)) = x n) :
    ∃ z : ℤ_[p], ∀ n, toZModPow n z = x n := by
  have h : ∀ i, (p : ℤ) ^ i ∣ ((x (i + 1)).val : ℤ) - (x i).val := by
    intro i
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (((x (i + 1)).val : ℤ) - (x i).val) (p ^ i)).1 (by
      have := hx i
      rw [ZMod.castHom_apply] at this
      simp [this])
    exact_mod_cast this
  refine ⟨_, fun n => (toZModPow_ofIntSeq_of_pow_dvd_sub (fun i => ((x i).val : ℤ)) p h n).trans ?_⟩
  simp

variable {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q}

theorem et_ex (H : IsProPSurfaceGroup p a b) (α β : Fin g → ℤ_[p]) : ∃ l : Q →* Multiplicative ℤ_[p], Continuous l ∧
    (∀ i, (l (a i)).toAdd = α i) ∧ ∀ i, (l (b i)).toAdd = β i := by
  have hP : ∀ n, IsPGroup p (Multiplicative (ZMod (p ^ n))) := fun n => IsPGroup.of_card (n := n) (by simp)
  choose t ht using fun n => (H.2.2 _ (hP n) (fun i => Multiplicative.ofAdd (toZModPow n (α i)))
    (fun i => Multiplicative.ofAdd (toZModPow n (β i))) (et_rel_comm _ _)).exists
  have hc : ∀ n, (AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom).comp
      (t (n + 1)) = t n := by
    intro n
    refine et_uniq H (hP n) _ _ ((ht (n + 1)).1.comp _) (ht n).1 ?_ ?_
    · rw [MonoidHom.coe_comp, Function.comp_assoc, (ht _).2.1, (ht _).2.1]
      funext i
      exact congrArg Multiplicative.ofAdd (cast_toZModPow n (n + 1) n.le_succ _)
    · rw [MonoidHom.coe_comp, Function.comp_assoc, (ht _).2.2, (ht _).2.2]
      funext i
      exact congrArg Multiplicative.ofAdd (cast_toZModPow n (n + 1) n.le_succ _)
  choose z hz using fun q : Q => et_lim (fun n => (t n q).toAdd) fun n => congrArg Multiplicative.toAdd (DFunLike.congr_fun (hc n) q)
  refine ⟨MonoidHom.mk' (fun q => Multiplicative.ofAdd (z q)) fun q r => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← ofAdd_add]
    congr 1
    refine ext_of_toZModPow.1 fun n => ?_
    simp [hz]
  · refine continuous_ofAdd.comp ((et_cont_iff z).2 fun n => ?_)
    simp only [hz]
    exact (ht n).1.comp _
  · refine ext_of_toZModPow.1 fun n => ?_
    exact (hz _ n).trans (congrArg Multiplicative.toAdd (congrFun (ht n).2.1 i))
  · refine ext_of_toZModPow.1 fun n => ?_
    exact (hz _ n).trans (congrArg Multiplicative.toAdd (congrFun (ht n).2.2 i))

theorem et_ex_one (H : IsProPSurfaceGroup p a b) : ∃ l m : Q →* Multiplicative ℤ_[p], Continuous l ∧ Continuous m ∧ om p a b l m = 1 := by
  let o : Fin g := ⟨0, by have := H.1; omega⟩
  obtain ⟨l, hl, la, lb⟩ := et_ex H (Pi.single o 1) 0
  obtain ⟨m, hm, ma, mb⟩ := et_ex H 0 (Pi.single o 1)
  refine ⟨l, m, hl, hm, ?_⟩
  simp [om, la, lb, ma, mb, Pi.single_apply]

theorem et_two (H : IsProPSurfaceGroup p a b) (l m l' m' : Q →* Multiplicative ℤ_[p]) (hl : Continuous l) (hm : Continuous m)
    (hl' : Continuous l') (hm' : Continuous m') (h0 : om p a b l m + om p a b l' m' = 0) (c : Q →* Q) :
    om p (c ∘ a) (c ∘ b) l m + om p (c ∘ a) (c ∘ b) l' m' = 0 := by
  refine ext_of_toZModPow.1 fun n => ?_
  let v : Q →* Multiplicative (ZMod (p ^ n) × ZMod (p ^ n) × ZMod (p ^ n) × ZMod (p ^ n)) :=
    MonoidHom.mk' (fun q => Multiplicative.ofAdd (toZModPow n (l q).toAdd, toZModPow n (l' q).toAdd,
      toZModPow n (m q).toAdd, toZModPow n (m' q).toAdd)) fun q r => by
        rw [← ofAdd_add]; simp
  have key : ∀ a b : Fin g → Q, ∑ i, formOnQuadruples (v (a i)).toAdd (v (b i)).toAdd = toZModPow n (om p a b l m + om p a b l' m') := by
    intro a b
    simp only [om, ← Finset.sum_add_distrib, map_sum, map_add, map_sub, map_mul]
    rfl
  have lc : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → IsLocallyConstant fun q => toZModPow n (l q).toAdd :=
    fun l hl => (et_cont_iff _).1 (continuous_toAdd.comp hl) n
  have hv : IsLocallyConstant v := ((lc l hl).prodMk ((lc l' hl').prodMk ((lc m hm).prodMk (lc m' hm')))).comp Multiplicative.ofAdd
  rw [← key, map_zero]
  exact et_fin H n v hv (by rw [key, h0, map_zero]) c

theorem et_scale (H : IsProPSurfaceGroup p a b) (l m l' m' : Q →* Multiplicative ℤ_[p]) (hl : Continuous l) (hm : Continuous m)
    (hl' : Continuous l') (hm' : Continuous m') (h1 : om p a b l' m' = 1) (c : Q →* Q) :
    om p (c ∘ a) (c ∘ b) l m = om p (c ∘ a) (c ∘ b) l' m' * om p a b l m := by
  let k : Q →* Multiplicative ℤ_[p] := (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (-om p a b l m))).comp l'
  have hk : ∀ q, (k q).toAdd = -om p a b l m * (l' q).toAdd := fun _ => rfl
  have kc : Continuous k := continuous_ofAdd.comp
    (show Continuous fun q => -om p a b l m * (l' q).toAdd from continuous_const.mul (continuous_toAdd.comp hl'))
  have e : ∀ a' b' : Fin g → Q, om p a' b' k m' = -om p a b l m * om p a' b' l' m' := by
    intro a' b'
    generalize -om p a b l m = r at hk
    simp only [om, hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have := et_two H l m k m' hl hm kc hm' (by rw [e, h1]; ring) c
  rw [e] at this
  linear_combination this

end FinitelyGeneratedFields
end ProPGrothendieck
