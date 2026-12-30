import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.DeepLocalComponents
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists
noncomputable section
namespace ArtinSoluble.C.Crit.DeepGammaFactors
open Mix Filter Topology Lines
open Z (Twist)
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [hp : Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S : Set (Place p)} {k : GQ → ℤ} {χ θ : Twist K}
  {X : ℕ → GQ → ℂ_[p]} {g : GQ} {s : Γ p} {n : ℕ}

private theorem prod_size {ι : Type} (s : Finset ι) (l : ι → ℤ) : ∏ i ∈ s, Deep.size p n (l i) = √p ^ (-n * ∑ i ∈ s, (2 * l i - 1)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, Deep.size, ← zpow_add₀ (by simp [hp.1.ne_zero])]; congr 1; ring

theorem diagonal {Q : ℝ → ℕ → Prop} (h : ∀ M > 1, ∀ᶠ n in atTop, Q M n) : ∃ M : ℕ → ℝ, Tendsto M atTop (𝓝 1) ∧ ∀ᶠ n in atTop, Q (M n) n := by
  classical
  obtain ⟨u, -, u1, lim⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  exact ⟨fun n => u (Nat.findGreatest (fun j => Q (u j) n) n),
    lim.comp (tendsto_atTop.2 fun j => ((h _ (u1 j)).and (eventually_ge_atTop j)).mono fun n h => Nat.le_findGreatest h.2 h.1),
    (h _ (u1 0)).mono fun n h => Nat.findGreatest_spec (P := fun j => Q (u j) n) n.zero_le h⟩

variable (p) in
theorem exists_small {M : ℝ} (h : 1 < M) (N : ℕ) : ∃ a : IntegersOfPadicAlgCl p, 1 < ‖a.1‖⁻¹ ∧ ‖a.1‖⁻¹ ^ N ≤ M := by
  obtain ⟨j, hj, j0⟩ := (((tendsto_pow_atTop_atTop_of_one_lt h).eventually_ge_atTop (p ^ N)).and (eventually_gt_atTop 0)).exists
  obtain ⟨a, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) j0
  have n : ‖a‖⁻¹ ^ j = p := by rw [inv_pow, ← norm_pow, e, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p, inv_inv]
  exact ⟨⟨a, IsIntegral.of_pow j0 (e ▸ isIntegral_natCast p)⟩, lt_of_pow_lt_pow_left₀ j (by positivity) (by rw [n]; simpa using hp.1.one_lt),
    le_of_pow_le_pow_left₀ j0.ne' (by positivity) (by rwa [pow_right_comm, n])⟩

variable (fr : Frame t K) (z : P.Roots p)

structure Slot (χ : Twist K) (a : Qp p) (l : ℂ_[p]) (c : Fin fr.n → Γ p →₀ Qp p) (i : Fin fr.n) : Prop where
  le : ∀ g, ‖c i g‖ ≤ 1
  mem : ∀ g ∈ (c i).support, g ∈ fr.H i
  star : ∀ h ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)), expStar z (fr.loc χ i) (fr.s i) h = l * ((c i).sum fun g a => a * h g : Qp p)
  dual : ∃ h ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)), (∀ g ∈ fr.H i, ‖h g‖ ≤ 1) ∧
    ∀ j, fr.base j = fr.base i → ((c j).sum fun g a => a * h g) = if j = i then a else 0

theorem of_slots {a : IntegersOfPadicAlgCl p} {l : Fin fr.n → ℂ_[p]} {c} (H : ∀ i, Slot fr z χ a.1 (l i) c i) (l0 : ∀ i, l i ≠ 0) {j : Fin fr.n → ℕ}
    (wt : ∀ i, P.wt (fr.loc χ i) (fr.s i) = -j i) (ρ : MatRep K.toSubgroup Unit (IntegersOfPadicAlgCl p)) (hρ : ∀ g, (ρ g () ()).1 = χ g) :
    ∃ d : fr.Vec (IntegersOfPadicAlgCl p), Gal.IsPrim ℤ_[p] ρ fr.place d a ∧
      fr.IsStar z χ fun i => algebraMap ℂ_[p] (𝕌 p) (l i) • (d i).mapRange integersEmbedding (map_zero _) := by
  classical
  have : ∀ i, ∃ d : 𝔾 p →₀ IntegersOfPadicAlgCl p, (∀ g ∈ d.support, g ∈ (fr.place i).D ⊓ K.toSubgroup) ∧
      ∀ y : 𝔾 p → Qp p, (d.sum fun g a => a.1 * y g) = (c i).sum fun g a => a * y (decAt B (fr.base i) g) := fun i => by
    let e : Γ p →₀ IntegersOfPadicAlgCl p := ⟨(c i).support, fun g => ⟨c i g, PointsOnArcs.isIntegral_of_norm_le ((H i).le g)⟩, by simp [Subtype.ext_iff]⟩
    refine ⟨e.embDomain ⟨_, Loc.dec_inj fr i⟩, ?_, fun y => Finsupp.sum_embDomain⟩
    exact Finset.forall_mem_map.2 fun s m => (Loc.toLoc fr i ⟨s, (H i).mem s m⟩).2
  choose d mem sum using this
  have coc : ∀ i j, fr.base j = fr.base i → ∀ (x : Tate.Loc K.toSubgroup (fr.place i) → Unit → IntegersOfPadicAlgCl p) (h : Γ p → Qp p),
      (∀ s : fr.H i, (x (Loc.toLoc fr i s) ()).1 = h s) → (Gal.evalChainOnCocycle (d j) x).1 = (c j).sum fun g a => a * h g := fun i j e x h hx => by
    refine ((map_finsuppSum (algebraMap (IntegersOfPadicAlgCl p) (Qp p)) _ _).trans (sum j fun g => (x (inK _ g) ()).1)).trans (Finsupp.sum_congr fun s m => ?_)
    have m : s ∈ fr.H i := by rw [Frame.H, ← e]; exact (H j).mem s m
    rw [e, ← hx ⟨s, m⟩, ← inK_coe _ (Loc.toLoc fr i ⟨s, m⟩)]; rfl
  have lin : ∀ g x, (ρ.lin g x ()).1 = χ g * (x ()).1 := fun g x => by simp [MatRep.lin_apply, Matrix.mulVec, dotProduct, hρ]
  refine ⟨d, ⟨fun i => ⟨mem i, Subtype.ext ?_⟩, fun i => ?_⟩,
    fun i g m => mem i g (Finsupp.support_mapRange (Finsupp.support_smul m)), fun i h m => ?_⟩
  · obtain ⟨L, Ω, -, L0, hL⟩ := expStar_linear z B.odd (Loc.isOpen_H fr i) (Loc.isChar fr χ i) (wt i)
    refine ((map_finsuppSum (algebraMap (IntegersOfPadicAlgCl p) (Qp p)) _ _).trans (sum i fun g => (cobd ρ.lin 1 (inK _ g) ()).1)).trans ?_
    have b : (fun s => (cobd ρ.lin 1 (inK _ (decAt B (fr.base i) s)) ()).1) ∈ P.B1 (fr.H i) (P.ofChar (fr.loc χ i)) :=
      ⟨1, fun s _ => by rw [Loc.ofChar_eq]; exact congrArg (· - (1 : Qp p)) (lin _ 1)⟩
    have m := Loc.B1_le (Loc.isChar fr χ i) b
    have := hL _ m
    rwa [(H i).star _ m, L0 _ b, PadicComplex.coe_eq, PadicComplex.coe_eq, map_zero, zero_div, mul_eq_zero_iff_left (l0 i), map_eq_zero] at this
  · obtain ⟨h, m, le, e⟩ := (H i).dual
    have : ∀ g, ∃ x : IntegersOfPadicAlgCl p, x.1 = Loc.res fr i h g () := (Loc.toLoc_surj fr i).forall.2 fun s =>
      ⟨⟨_, PointsOnArcs.isIntegral_of_norm_le (le s s.2)⟩, (Loc.res_apply fr i h s ()).symm⟩
    choose x hx using this
    obtain ⟨m1, m2⟩ := Loc.mem_localCocycles_ofChar_iff.1 ((Loc.res_mem fr χ i).2 m)
    simp only [← hx] at m1 m2
    refine ⟨fun g _ => x g, ⟨fun a b => funext fun _ => Subtype.ext ((m1 a b).trans
      (congrArg ((x a).1 + ·) (lin (Tate.toK a) fun _ => x b).symm)),
      .pi fun _ => .of_injective (integralClosure ℤ_[p] (PadicAlgCl p)).val.toLinearMap Subtype.val_injective m2, fun _ h => h.elim⟩,
      fun j hj => Subtype.ext ?_⟩
    have b := fr.same i j ⟨1, one_mem _, (one_smul _ _).trans hj.symm⟩
    rw [coc i j b _ h fun s => (hx _).trans (Loc.res_apply fr i h s ()), e j b]; split_ifs <;> rfl
  · rw [(H i).star _ m, map_mul, Gal.val, map_smul, smul_eq_mul]
    refine congrArg (_ * ·) (.trans ?_ (congrArg emb (sum i h)))
    rw [map_finsuppSum, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    exact Finsupp.sum_congr fun g _ => (map_mul emb _ _).symm

theorem prim (ht : t.Good) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) (alg : MixedFunctionalEquation.Alg B k χ X) (crit : t.Crit k)
    (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) {M : ℝ} (hM : 1 < M) : ∀ᶠ n : ℕ in atTop,
    ∀ (θ : Twist K) (ρ : MatRep K.toSubgroup Unit (IntegersOfPadicAlgCl p)), IsDepth S n θ → (∀ g, (ρ g () ()).1 = (χ * θ) g) →
      ∃ (c : fr.Vec (IntegersOfPadicAlgCl p)) (a : IntegersOfPadicAlgCl p) (l : Fin fr.n → 𝕌 p), Gal.IsPrim ℤ_[p] ρ fr.place c a ∧ ‖a.1‖⁻¹ ∈ Set.Icc 1 M ∧
        ‖∏ i, l i * (-k (embOf fr i)).toNat.factorial‖ / √p ^ (-n * ∑ i, (2 * k (embOf fr i) - 1)) ∈ Set.Icc 1 M ∧
        fr.IsStar z (χ * θ) (fun i => l i • (c i).mapRange integersEmbedding (map_zero _)) ∧
        fr.BK .univ (χ * θ) fun i => l i • (c i).mapRange integersEmbedding (map_zero _) := by
  classical
  have L := fun i => (Loc.lists fr i ht hK).2
  have ab : ∀ i, fr.place i ∈ above p .univ := fun i => base_mem_above.2 trivial
  have wt : ∀ i, ∀ s ∉ fr.typ i, P.wt (fr.loc χ i) s = -(-k (toAbsoluteGalois p (B.dec 1 s * fr.base i))).toNat := fun i s m => by
    have := mt (crit _).1 m
    rw [(frame_eq fixed fr i).2, wt_lc fixed alg, ← toAbsoluteGalois_dec_mul]; norm_cast; omega
  have cy : ∀ {n θ} i, IsDepth S n θ → Deep.IsCyc (fr.H i) n (fr.loc θ i) := fun i h => by
    rw [(frame_eq fixed fr i).1, (frame_eq fixed fr i).2]; exact isCyc_lc h
  obtain ⟨N, N0, hN⟩ := Frame.Hyp.exists_spans (fr := fr) (I := .univ) (χ := χ) B.odd ht hK fun i s =>
    ⟨fun _ m => ⟨_, wt i s m⟩, fun h => (h (ab i)).elim⟩
  obtain ⟨a, a1, a2⟩ := exists_small p hM (fr.n + 1)
  have loc := fun i => Deep.exists_primitive z B.odd (L i).isOpen (fun s m => by
      have := (PadicInt.norm_lt_one_iff_dvd _).2 (mu (B.dec _ s) ((frame_eq fixed fr i).1.le m))
      rwa [B.eps_dec, PadicInt.norm_def, ← norm_algebraMap' (Qp p), PadicInt.coe_sub, PadicInt.coe_one, map_sub, map_one] at this)
    (Loc.isChar fr χ i) (fun _ _ => alg.pro _) (L i).inj (fun j => wt i _ ((L i).off j)) a1
  filter_upwards [eventually_all.2 loc, eventually_all.2 fun i => order_large B S (toAbsoluteGalois p (fr.base i)) mu N0] with n h1 h2 θ ρ dp hρ
  have : ∀ b ∈ Set.range fr.base, ∃ c, ∀ i, fr.base i = b → ∃ l, Slot fr z (χ * θ) a.1 l c i ∧
      ‖l * (-k (embOf fr i)).toNat.factorial‖ / Deep.size p n (k (embOf fr i)) ∈ Set.Icc 1 ‖a.1‖⁻¹ := by
    rintro _ ⟨o, rfl⟩
    obtain ⟨l, c, c1, c2, c3, c4, c5⟩ := h1 o _ (cy o dp)
    obtain ⟨c, rfl⟩ := Subtype.val_injective.surjective_comp_right c
    refine ⟨c, fun i e => ⟨l ⟨i, e⟩, ?_, ?_⟩⟩
    · have eH : fr.H i = fr.H o := by rw [Frame.H, e, Frame.H]
      have eL : fr.loc (χ * θ) i = fr.loc χ o * fr.loc θ o := by unfold Frame.loc; rw [e]; rfl
      refine ⟨c2 ⟨i, e⟩, eH ▸ c3 ⟨i, e⟩, ?_, ?_⟩ <;> rw [eH, eL]
      exacts [c4 ⟨i, e⟩, (c5 a.1 mul_inv_le_one ⟨i, e⟩).imp fun h m => ⟨m.1, m.2.1, fun j e' => by simpa using m.2.2 ⟨j, e'.trans e⟩⟩]
    · have lt : ¬ 1 ≤ k (embOf fr i) := mt (crit _).1 ((L i).off ⟨i, rfl⟩)
      have := c1 ⟨i, e⟩
      rwa [show toAbsoluteGalois p (B.dec 1 (fr.s i) * fr.base o) = embOf fr i by rw [← e], Int.toNat_of_nonneg (by omega), neg_neg] at this
  clear h1 loc
  choose! c hc using this
  choose l sl sz using fun i => hc _ ⟨i, rfl⟩ i rfl
  obtain ⟨d, pr, st⟩ := of_slots fr z (χ := χ * θ) (a := a) (l := l) (c := fun i => c (fr.base i) i)
    (fun i => ⟨(sl i).le, (sl i).mem, (sl i).star, (sl i).dual.imp fun h m => ⟨m.1, m.2.1, fun j e => by rw [e]; exact m.2.2 j e⟩⟩)
    (fun i e => by have := (sz i).1; norm_num [e] at this)
    (fun i => (wt_cyc (L i).isOpen (Loc.isChar fr χ i) (cy i dp)).trans (wt i _ ((L i).off ⟨i, rfl⟩))) ρ hρ
  refine ⟨d, a, _, pr, ⟨a1.le, (le_self_pow₀ a1.le (by omega)).trans a2⟩, ?_, st, ?_⟩
  · rw [← prod_size, norm_prod, ← Finset.prod_div_distrib]
    simp only [← map_natCast (algebraMap ℂ_[p] (𝕌 p)), ← map_mul, norm_algebraMap']
    refine ⟨Finset.one_le_prod₀ fun i _ => (sz i).1, (Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (sz i).1) fun i _ => (sz i).2).trans ?_⟩
    rw [Fin.prod_const]; exact (pow_le_pow_right₀ a1.le fr.n.le_succ).trans a2
  obtain ⟨j, hj⟩ := dp.finite
  obtain ⟨e, he⟩ := hN θ (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.1.pos j, DFunLike.ext _ _ fun g => by simpa using hj g⟩) fun i tr => by
    obtain ⟨s, m, ne⟩ := h2 i θ dp
    lift s to fr.H i using (frame_eq fixed fr i).1.ge m
    rw [← (frame_eq fixed fr i).2, Loc.loc_eq] at ne
    refine ne (Units.map_injective (f := emb.toMonoidHom) emb.injective ?_)
    rw [map_pow, map_one]; exact tr _ (Loc.toLoc fr i s).2.1
  refine ⟨he.hyp, he.ne_eps, he.gen, st.mem, fun i h m => ?_⟩
  rw [Frame.sub, if_pos (ab i)] at m
  rw [st.val i h m.1, m.2 z _ ((L i).off ⟨i, rfl⟩), map_zero]

end ArtinSoluble.C.Crit.DeepGammaFactors
