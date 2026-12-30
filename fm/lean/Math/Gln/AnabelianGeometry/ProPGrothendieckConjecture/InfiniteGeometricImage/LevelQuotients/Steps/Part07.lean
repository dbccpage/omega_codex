import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.DescentChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.RankAndTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.IndependentForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.Coefficients

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Multiplicative Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Pointwise
set_option maxHeartbeats 800000 in
theorem levelFamilyChain_of_cyclicCoveringFixedClasses : BoundedFunctionRingProperties → CyclicCoveringFixedClasses → LevelFamilyChain := by
  rintro bf fk p _ Q _ _ _ _ _ _ g a₀ b₀ G hp pp sf inn hG P iP cP U₀ J L cr H ⟨S₀, s0, s1⟩
  classical
  have hh : ∀ {U : Subgroup Q} {f : Q → ℤ_[p]}, IsZeroExtendedHom U f → ∃ m : U →* Multiplicative ℤ_[p], Continuous m ∧ ∀ y, m y = ofAdd (f y) := fun {U f} o =>
    ⟨.mk' (fun y => ofAdd (f y)) fun u v => o.2.2 _ u.2 _ v.2, o.1.comp continuous_subtype_val, fun _ => rfl⟩
  have kk : ∀ U : Subgroup Q, IsOpen (U : Set Q) → ocK p U := fun U o => by
    obtain ⟨h, x, χ, -, s, cχ, hx⟩ := universalStatement_holds p Q g a₀ b₀ G hp pp sf inn hG U o
    have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
    obtain ⟨l, l1, l2, l3, -, l5⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p U h _ _ (proP_of_isOpen_subgroup₅ pp o) s
    refine ⟨(kf_holds p Q g a₀ b₀ G hp pp sf inn hG U U o o).1, fun y z ψ c => l5 ψ.ker (isClosed_eq c continuous_const) (y1_cm ψ) y (.inl fun i => z _ (l1 i).1), (bf p U _ x χ (proP_of_isOpen_subgroup₅ pp o) cχ hx
      (SurfaceGroupOuterActions.M.mk_dense (proP_of_isOpen_subgroup₅ pp o) s _ (Subgroup.isClosed_topologicalClosure _) (by rintro (i | i) <;> exact subset_closure (Subgroup.subset_closure ⟨_, rfl⟩)))).2.1, fun y n => ?_⟩
    have : Nonempty (Fin h ⊕ Fin h) := ⟨.inl ⟨0, zero_lt_two.trans_le s.1⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖((l i y).toAdd : ℚ_[p])‖
    have c0 : ((l i y).toAdd : ℚ_[p]) ≠ 0 := fun z => n fun m c => (l3 m c y).trans (Finset.sum_eq_zero fun j _ => by rw [show (l j y).toAdd = 0 by simpa [z] using hi j, zero_mul])
    obtain ⟨t, ht⟩ := l2 fun j => ⟨((l j y).toAdd : ℚ_[p]) / ((l i y).toAdd : ℚ_[p]), by rw [norm_div]; exact div_le_one_of_le₀ (hi j) (norm_nonneg _)⟩
    refine ⟨t, l i, _, (l1 i).1, (ht i).trans (Subtype.ext (div_self c0)), fun z => c0 (congrArg _ z), fun m c => (l3 m c y).trans ?_⟩
    rw [l3 m c t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ht]; exact congrArg (· * _) (Subtype.ext (mul_div_cancel₀ _ c0).symm)
  have ct : ∀ {U : Subgroup Q} {S : Set (Pt p U)}, IsPrimeDivisorOfDisc S → ∀ ψ ∈ S, Continuous ψ := fun ⟨⟨_, _, e⟩, _⟩ ψ m => (e.le m).1
  have wl : ∀ U ≤ U₀, IsOpen (U : Set Q) → ∀ S ∈ L U, 1 ∈ S → ∃ (t : U) (l : U →* Multiplicative ℤ_[p]), Continuous l ∧ l t = ofAdd 1 ∧ S = characterWall t 1 := fun U le o S m m1 => by
    obtain ⟨jf, jp, lj, j2, j4, Y, y1, j5⟩ := H U le o
    have k := kk U o
    have pd := (jp S (lj m)).1
    have := k.1.1
    let St : ∀ {V : Subgroup Q}, Set (Pt p V) → Submonoid (Pt p V) := fun S => ⟨⟨{s | s ∈ FiniteOrderCharacters₂ p _ ∧ ∀ χ ∈ S, χ * s ∈ S}, fun a b => ⟨a.1.mul b.1, fun χ c => mul_assoc χ _ _ ▸ b.2 _ (a.2 χ c)⟩⟩, .const 1, by simp⟩
    obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a₀ b₀ G hp pp sf inn hG U o
    obtain ⟨l, l1, l2, l3, -⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p U h _ _ (proP_of_isOpen_subgroup₅ pp o) u.2.1
    rw [Sum.elim_comp_inl_inr] at l1 l3
    have h2 := u.2.1.1
    by_contra nw
    obtain ⟨t, a, ta, d0⟩ : ∃ (t : Fin 2 → U) (a : Fin 2 → U →* Multiplicative ℤ_[p]), (∀ i, (∀ r ∈ St S, r (t i) = 1) ∧ Continuous (a i)) ∧ (a 0 (t 0)).toAdd * (a 1 (t 1)).toAdd - (a 0 (t 1)).toAdd * (a 1 (t 0)).toAdd ≠ 0 := by
      by_contra! z
      obtain ⟨t, n, c, e, w⟩ : ∃ (t : U) (n : U →* Multiplicative ℤ_[p]), Continuous n ∧ n t = ofAdd 1 ∧ ∀ y, (∀ r ∈ St S, r y = 1) → ∀ b : U →* Multiplicative ℤ_[p], Continuous b → b y = ofAdd ((n y).toAdd * (b t).toAdd) := by
        by_cases v : ∀ y, (∀ r ∈ St S, r y = 1) → killedByPadicCharacters p y
        · exact ⟨x (.inl ⟨0, by omega⟩), _, (l1 _).1, ((l1 _).2 _).trans (if_pos rfl), fun y w b c => by simp [v y w b c, v y w _ (l1 _).1]⟩
        obtain ⟨y, v⟩ := not_forall.1 v
        obtain ⟨v, v'⟩ := Classical.not_imp.1 v
        obtain ⟨t, n, c, n1, n2, c0, w⟩ := k.2.2.2 y v'
        refine ⟨t, n, n1, n2, fun y' w' b d => show (b y').toAdd = _ * _ from mul_left_cancel₀ c0 ?_⟩
        have := z ![y, y'] ![n, b] (Fin.forall_fin_two.2 ⟨⟨v, n1⟩, w', d⟩)
        simp only [cons_val_zero, cons_val_one, w n n1, w b d, n2, toAdd_ofAdd] at this
        linear_combination this
      obtain ⟨κ, k1, k2, -, k3⟩ := exists_one_parameter_subgroup_character_eq k t
      exact nw ⟨t, n, c, e, (padicInt_hom_eq_of_trivial_on_characterWall k c e).2.1 S pd fun s q v => one_mul s ▸ (mem_submonoid_of_forall_eq_one (St S) (fun _ => And.left) q fun y o => (k3 y _ (w y o) s q.continuous).trans
        (DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (s.comp κ) 1 (q.continuous.comp k1) continuous_const ((congrArg s k2).trans v)) _)).2 1 m1⟩
    obtain ⟨w, w1, w0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (toLin' (of fun j i => (l i (t j)).toAdd))) fun z => by
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 z)
      simp at this; omega
    obtain ⟨yw, hw⟩ := l2 (symplecticRow w)
    obtain ⟨n₀, n1, n2⟩ := exists_padicInt_hom_ne_one_on_finset (p := p) (insert yw Y) (Finset.forall_mem_insert _ _ _ |>.2 ⟨fun z => w0 (funext (by
      rintro (i | i)
      exacts [(hw (.inr i)).symm.trans (z _ (l1 _).1), neg_eq_zero.1 ((hw (.inl i)).symm.trans (z _ (l1 _).1))])), y1⟩)
    obtain ⟨n, y₁, cn, e1, n3⟩ := exists_padicInt_hom_eq_ofAdd_one_ker_le n1 (n2 yw (by simp))
    replace n2 := fun y o => mt (n3 y) (n2 y o)
    obtain ⟨κ, k1, k2, k3, -⟩ := exists_one_parameter_subgroup_character_eq k y₁
    let μ := kaPhi fun i => (n (x i)).toAdd
    have μ0 : μ w ≠ 0 := fun z => n2 yw (by simp) ((l3 n cn yw).trans (by simp only [hw]; exact (mu_eq_symplecticRow_dotProduct _ _).symm.trans ((y1_as _ _).trans (neg_eq_zero.2 z))))
    obtain ⟨c, hc⟩ := ((eventually_all_finset _).2 fun y o => eventually_dvd_prime_pow_padicInt (a := (n y).toAdd) (n2 y o)).exists
    obtain ⟨e, he⟩ := (eventually_dvd_prime_pow_padicInt (mul_ne_zero μ0 d0)).exists
    obtain ⟨r, hr⟩ : ∃ r, r = e + c + Nat.card (J U) := ⟨_, rfl⟩
    obtain ⟨E, E1, E2, E3⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) (e + r + c)
    obtain ⟨F, F1, -, F3⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) (e + r)
    let O := (E.comp n).ker.map U.subtype
    have ok : O.subgroupOf U = (E.comp n).ker := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
    have oo : IsOpen ((E.comp n).ker : Set U) := (E1.comp_continuous cn).isOpen_fiber 1
    have ab : IsOpenAbelianQuotient O U := ⟨o.isOpenMap_subtype_val _ oo, Subgroup.map_subtype_le _, Subgroup.commutator_le.2 fun u a v b => ⟨_, y1_cm (E.comp n) ⟨u, a⟩ ⟨v, b⟩, rfl⟩⟩
    have k' := kk O ab.1
    have := k'.1.1
    let ι := Subgroup.inclusion ab.2.1
    have cι : Continuous ι := continuous_inclusion ab.2.1
    have tv : ∀ ψ : Pt p U, (E.comp n).ker ≤ ψ.ker → Continuous (ψ.comp κ) ∧ ∀ y, ψ y = ψ (κ (n y)) := fun ψ z => ⟨(mem_finiteOrderCharacters_of_isOpen_le_ker oo z).continuous.comp k1, fun y => by
      rw [← inv_mul_cancel_right y (κ (n y)), map_mul ψ, z (show E (n _) = 1 by simp [show n (κ (n y)) = n y by simpa [e1] using k3 n (n y).toAdd cn]), one_mul, inv_mul_cancel_right]⟩
    obtain ⟨S', m', sub⟩ := (j4 O ab).2 S m
    have th := (j4 O ab).1 S' m'
    obtain ⟨-, jp', lj', -⟩ := H O (ab.2.1.trans le) ab.1
    have pd' := (jp' S' (lj' m')).1
    obtain ⟨f, f1, f2⟩ := IR.exists_extension_of_continuous_additive₂ o (f := fun y => (n y).toAdd) cn (by simp)
    have fx : ∀ y : O, (∀ r ∈ St S', r y = 1) → ∃ s : ℤ_[p], ∀ b : Q → ℤ_[p], IsZeroExtendedHom U b → (p : ℤ_[p]) ^ (e + r) ∣ b y - s * SurfaceGroupOuterActions.mu (fun i => f (x i)) fun i => b (x i) := fun y z =>
      fk p Q g a₀ b₀ G hp pp sf inn hG U O h x χ f _ c y u f1 ⟨y₁, by simp [f2, e1]⟩ (fun y => ⟨fun ⟨v, a, b⟩ => b ▸ ⟨v.2, f2 v ▸ (E3 _).1 a⟩, fun a => ⟨⟨y, a.1⟩, (E3 _).2 (f2 ⟨y, a.1⟩ ▸ a.2), rfl⟩⟩) y.2 fun q qU ⟨v, dq⟩ b ho => by
        have := (E.comp n).ker.quotient_finite_of_isOpen oo
        have fi := (E.comp n).ker.finiteIndex_of_finite_quotient
        obtain ⟨I, _, _, ψ, -, s, w⟩ := exists_characters_of_finite_abelian_quotient (F := ℂ_[p]) (E.comp n).ker (y1_cm _)
        have kψ := fun i => (s _).1 ⟨i, rfl⟩
        obtain ⟨d, d1, _, d2⟩ := sh_holds U ℂ_[p] _ I 1 ψ (.mk0 _ (Nat.cast_ne_zero.2 fi.1)) oo continuous_const rfl fi.1 kψ w (fun y => zC p (b y))
          (mem_Zc_iff_continuous_cocycle.2 ⟨SurfaceActionWeightCriterion.continuous_zC.comp (ho.1.comp (continuous_subtype_val.comp continuous_subtype_val)), fun u v => by simpa using congrArg (zC p) (ho.2.2 _ ⟨_, u.2, rfl⟩ _ ⟨_, v.2, rfl⟩)⟩)
        simp only [one_mul] at d1
        have yo : ∀ y : O, ι y ∈ (E.comp n).ker := fun y => ok.le y.2
        refine Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective ((d2 ⟨_, (E.comp n).normal_ker.1 _ (yo y) ⟨q, qU⟩⟩).trans (.trans (congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)) (d2 ⟨_, yo y⟩).symm)))
        rw [twisted_cocycle_conj (mem_Zc_iff_continuous_cocycle.1 (d1 i)).2, kψ i (yo y), sub_self, zero_mul, sub_zero]
        obtain ⟨t1, t2⟩ := tv _ (kψ i)
        have t3 := fun a (z : ψ i (κ (ofAdd a)) = 1) => map_ofAdd_mul_eq_of_eq (g := 1) t1 continuous_const (b := 0) z
        by_cases gn : ψ i (κ (ofAdd (p ^ c))) = 1
        · rw [t2, show n ⟨q, qU⟩ = ofAdd (v * p ^ c) from (f2 _).symm.trans (dq.trans (mul_comm _ _)), show ψ i _ = 1 from t3 _ gn v, one_mul]
        have q1 := mem_finiteOrderCharacters_of_isOpen_le_ker oo (kψ i)
        rcases j5 _ q1 (fun b o => k.2.1 b o _ q1.continuous) (fun y o z => let ⟨v, e⟩ := hc y (Finset.mem_insert_of_mem o); gn (by rw [e, mul_comm]; exact t3 _ ((t2 y).symm.trans z) v)) O ab
          (MonoidHom.ext fun y => kψ i (yo y)) S' m' with ⟨y', ⟨_, -, ⟨θ, -, a1, a2⟩, a3⟩, a4⟩ | a
        · obtain ⟨t', -, -, -, rfl⟩ := exists_eq_characterWall k' pd' (sub 1 m1) (fun z => a3 θ trivial a1 a2 (k'.2.1 _ z θ a1)) a4
          obtain ⟨_, -, ⟨θ, -, a1, a2⟩, a3⟩ := th
          exact (nw (exists_eq_characterWall k pd m1 (fun z => a3 θ trivial a1 a2 ⟨a1.comp cι, k.2.1 _ z θ a1⟩) fun ψ o => (sub ψ o).2)).elim
        rw [show d i (ι y) = 0 from by_contra fun v => ?_, mul_zero]
        obtain ⟨s, s1, s2, s3⟩ := exists_mem_ch_ne_one_of_additive (c := d i ∘ ι) ((mem_Zc_iff_continuous_cocycle.1 (d1 i)).1.comp cι) (fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 (d1 i)).2, show ψ i _ = 1 from kψ i (yo u)]) v
        exact s2 (z s ⟨s1, a _ (d1 i) s s1.continuous s3⟩)
    let σ := fun A : _ → ℤ_[p] => F.comp (.mk' (fun y => ofAdd (∑ i, (l i y).toAdd * A i)) fun u v => by simp [add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type, -ofAdd_sum])
    have c1 : ∀ A : _ → ℤ_[p], Continuous fun y => ∑ i, (l i y).toAdd * A i := fun A => continuous_finsetSum _ fun i _ => (continuous_toAdd.comp (l1 i).1).mul continuous_const
    have σ1 : ∀ A, σ A ∈ FiniteOrderCharacters₂ p U := fun A => F1.comp_continuous (c1 A)
    let A := fun α β : ℤ_[p] => μ w • (α • (fun i => (a 0 (x i)).toAdd) + β • fun i => (a 1 (x i)).toAdd) - μ (α • (fun i => (a 0 (x i)).toAdd) + β • fun i => (a 1 (x i)).toAdd) • w
    have : ∀ z : Fin (p ^ r) × Fin (p ^ r), ∃ v : Fin (p ^ (e + r + c)) × J U, (· * E.comp n ^ v.1.1) '' ((· * σ (A z.1 z.2)) '' S) = v.2 := fun z => by
      generalize hB : A z.1 z.2 = B
      obtain ⟨b, b1, b2⟩ := IR.exists_extension_of_continuous_additive₂ o (c1 B) (map_mul (σ B |> fun _ => MonoidHom.mk' (fun y => ofAdd (∑ i, (l i y).toAdd * B i)) fun u v => by simp [add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type, -ofAdd_sum]))
      have := (mem_submonoid_of_forall_eq_one (St S') (fun _ => And.left) (s := (σ B).comp ι) ((σ1 B).comp_continuous cι) fun y o => by
        obtain ⟨s, v⟩ := fx y o
        replace v := v b b1
        rw [show (fun i => b (x i)) = B from funext fun i => by simp [b2, (l1 _).2, -Fintype.sum_sum_type], show SurfaceGroupOuterActions.mu _ B = μ B by simp only [f2]; rfl, show μ B = 0 by rw [← hB, map_sub, map_smul, map_smul μ _ w, smul_eq_mul, smul_eq_mul, mul_comm, sub_self],
          mul_zero, sub_zero] at v
        exact (F3 _).2 (v.trans (b2 (ι y)).dvd)).2
      obtain ⟨ζ, z1, z2⟩ := j2 O ab S' (lj' m') _ (divisor_image_mul_finiteOrderCharacter k pd (σ1 B)) (by rintro _ ⟨ψ, o, rfl⟩; exact this _ (sub ψ o)) th
      have kz : (E.comp n).ker ≤ ζ.ker := fun y o => show ζ y = 1 from DFunLike.congr_fun z1 ⟨y, ok.ge o⟩
      have : NeZero (p ^ (e + r + c)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      obtain ⟨i, i1, i2⟩ := E2.eq_pow_of_pow_eq_one (ξ := ζ y₁) ((map_pow ζ _ _).symm.trans (kz (show E (n _) = 1 by rw [map_pow, e1, map_pow, E2.pow_eq_one])))
      refine ⟨(⟨i, i1⟩, ⟨_, z2⟩), congrArg (fun s => (· * s) '' _) (MonoidHom.ext fun y => .trans ?_ ((tv ζ kz).2 y).symm)⟩
      simpa using DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (E ^ i) (ζ.comp κ) ((E1.continuous.pow i).congr fun y => (MonoidHom.pow_apply ..).symm) (tv ζ kz).1 (by simp [k2, i2])) (n y)
    choose v hv using this
    have := jf.to_subtype
    have := Nat.card_le_card_of_injective v fun z z' q => by
      have st : σ (A z.1 z.2 - A z'.1 z'.2) ∈ St S := ⟨σ1 _, fun ψ o => by
        obtain ⟨_, ⟨ψ', o', rfl⟩, w⟩ := ((hv z).trans (q ▸ (hv z').symm)).le ⟨_, ⟨ψ, o, rfl⟩, rfl⟩
        convert o'
        refine MonoidHom.ext fun y => ((Group.isUnit y).map (σ (A z'.1 z'.2))).mul_right_cancel (.trans ?_ (((Group.isUnit y).map _).mul_right_cancel (DFunLike.congr_fun w y)).symm)
        simp [σ, mul_assoc, ← map_mul, mul_sub, -Fintype.sum_sum_type, -ofAdd_sum, -map_div]⟩
      have dv := fun j => (F3 _).1 ((ta j).1 _ st)
      have : ∀ α β j, ∑ i, (l i (t j)).toAdd * A α β i = μ w * (α * (a 0 (t j)).toAdd + β * (a 1 (t j)).toAdd) := fun α β j => by
        have : ∑ i, (l i (t j)).toAdd * w i = 0 := congrFun w1 j
        simp only [A, l3 _ (ta _).2 (t j), Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_left_comm _ (μ _), Finset.sum_sub_distrib, ← Finset.mul_sum, this, mul_zero, sub_zero]
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_left_comm]
      simp only [MonoidHom.mk'_apply, toAdd_ofAdd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, this] at dv
      have fe : ∀ i j : Fin (p ^ r), (p : ℤ_[p]) ^ (e + r) ∣ μ w * ((a 0 (t 0)).toAdd * (a 1 (t 1)).toAdd - (a 0 (t 1)).toAdd * (a 1 (t 0)).toAdd) * (i - j) → i = j := fun i j o => by
        replace o := o.trans (mul_dvd_mul_right he _)
        rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ PadicInt.prime_p.ne_zero), ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, map_natCast, sub_eq_zero,
          ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at o
        exact Fin.ext o
      exact Prod.ext (fe _ _ (by convert dvd_sub ((dv 0).mul_right (a 1 (t 1)).toAdd) ((dv 1).mul_right (a 1 (t 0)).toAdd) using 1; ring))
        (fe _ _ (by convert dvd_sub ((dv 1).mul_right (a 0 (t 0)).toAdd) ((dv 0).mul_right (a 0 (t 1)).toAdd) using 1; ring))
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, show r + r = e + r + c + Nat.card (J U) by omega, pow_add] at this
    exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).not_ge (le_of_mul_le_mul_left this (pow_pos (Fact.out : p.Prime).pos _))
  refine (descentWithChain_holds p Q g a₀ b₀ G hp pp sf inn hG P iP cP {w | ∃ (U : Subgroup Q) (t : U) (a : ℕ) (l : U →* Multiplicative ℤ_[p]), w = (U, t.1, a) ∧ U ≤ U₀ ∧ IsOpen (U : Set Q) ∧ Continuous l ∧ l t = ofAdd 1 ∧ characterWall t 1 ∈ L U ∧
    ∀ (ζ : ℂ_[p]) n, ζ ^ p ^ n = 1 → characterWall t ζ ∈ J U → ζ ^ p ^ a = 1} ?_ ?_).imp fun x w => ⟨w.1, fun O cr => by
      obtain ⟨U, _, _, ⟨_, t, _, l, ⟨⟩, le, o, c, e, m, -⟩, u, v⟩ := w.2 O cr
      exact ⟨U, le, t, o, m, u, v, fun y z => ⟨(l y).toAdd, fun b q => let ⟨n, n1, n2⟩ := hh q; (n2 y).symm.trans (((padicInt_hom_eq_of_trivial_on_characterWall (kk U o) c e).2.2 y z n n1).trans (by rw [n2]; rfl))⟩⟩⟩
  · obtain ⟨t, l, c, e, rfl⟩ := wl U₀ le_rfl cr.1 S₀ s0 s1
    obtain ⟨a, ha⟩ := ((eventually_all_finite (I := {ζ : ℂ_[p] | (∃ n, ζ ^ p ^ n = 1) ∧ characterWall t ζ ∈ J U₀}) (p := fun ζ a => ζ ^ p ^ a = 1) (l := atTop) (Set.Finite.of_finite_image (f := characterWall t)
      ((H U₀ le_rfl cr.1).1.subset (by rintro _ ⟨_, o, rfl⟩; exact o.2)) fun ζ o _ _ w => let ⟨_, m⟩ := (((H U₀ le_rfl cr.1).2.1 _ o.2).1).2.1; m.2.symm.trans (w.le m).2)).2 fun ζ ⟨⟨n, o⟩, _⟩ =>
        (eventually_ge_atTop n).mono fun a w => by rw [← Nat.add_sub_cancel' w, pow_add, pow_mul, o, one_pow]).exists
    exact ⟨_, U₀, t, a, l, rfl, le_rfl, cr.1, c, e, s0, fun ζ n u v => ha ζ ⟨⟨n, u⟩, v⟩⟩
  rintro U _ a ⟨_, t, _, l, ⟨⟩, le, o, c, e, m, ha⟩
  obtain ⟨jf, jp, lj, j2, j4, -⟩ := H U le o
  have k := kk U o
  have := k.1.1
  have pr := fun y w (b : Q → ℤ_[p]) (q : IsZeroExtendedHom U b) => show b y.1 = (l y).toAdd * b t from let ⟨n, n1, n2⟩ := hh q; (n2 y).symm.trans (((padicInt_hom_eq_of_trivial_on_characterWall k c e).2.2 y w n n1).trans (by rw [n2]; rfl))
  refine ⟨o, t.2, (IR.exists_extension_of_continuous_additive₂ o (f := fun y => (l y).toAdd) c (by simp)).imp fun b w => ⟨w.1, by simp [w.2, e]⟩, ?_, fun f f1 _ f2 => ?_⟩
  · obtain ⟨N, n1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o U.one_mem
    have := N.isNormal'
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    have := QuotientGroup.discreteTopology N.isOpen
    let F := fun S : Set (Pt p U) => Subtype.val '' {y | ∀ ψ ∈ S, ψ y = 1}
    let P₁ := MulAction.stabilizer P (U : Set Q)
    have st : ∀ (q : P₁) y, q.1.1 y ∈ U ↔ y ∈ U := fun q y => (Set.ext_iff.1 q.2 _).symm.trans (Set.smul_mem_smul_set_iff (a := q.1))
    refine ⟨((MulAction.stabilizer P₁ (F (characterWall t 1))).map P₁.subtype).map P.subtype, Subgroup.map_subtype_le _, ?_, ?_⟩
    · rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective P.subtype_injective, Subgroup.index_map_subtype, MulAction.index_stabilizer, MulAction.index_stabilizer]
      refine mul_ne_zero (Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) ((jf.image F).subset ?_)) (Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) ((Set.finite_range fun v => {y | ∀ s : Q →* Q ⧸ N.toSubgroup, Continuous s → s ∘ Sum.elim a₀ b₀ = v → s y ∈ U.map (QuotientGroup.mk' _)}).subset ?_))
      · rintro _ ⟨q, rfl⟩
        refine ⟨_, (jp _ (lj m)).2 ((q⁻¹.1.1.toMonoidHom.comp U.subtype).codRestrict U fun y => (st q⁻¹ y).2 y.2) ⟨_, q⁻¹.1.2, fun _ => rfl⟩, Set.ext fun y => .trans ?_ Set.mem_smul_set_iff_inv_smul_mem.symm⟩
        refine ⟨?_, fun ⟨z, w, v⟩ => ⟨⟨y, (st q⁻¹ y).1 (Set.mem_of_eq_of_mem v.symm z.2)⟩, ?_, rfl⟩⟩
        · rintro ⟨y, w, rfl⟩
          exact ⟨⟨_, (st q⁻¹ y).2 y.2⟩, fun ψ v => w _ ⟨ψ, v, rfl⟩, rfl⟩
        · rintro _ ⟨ψ, u, rfl⟩
          exact (congrArg ψ (Subtype.ext v.symm)).trans (w ψ u)
      · rintro _ ⟨q, rfl⟩
        have cq : Continuous ((QuotientGroup.mk' N.toSubgroup).comp q⁻¹.1.toMonoidHom) := QuotientGroup.continuous_mk.comp (cP _ q⁻¹.2)
        refine ⟨_, Set.ext fun y => .trans ⟨fun w => w _ cq rfl, fun w s u v => SurfaceGroupOuterActions.A.monoidHom_ext_surface_generators pp sf _ _ u cq (congrFun v) ▸ w⟩ (.trans ?_ Set.mem_smul_set_iff_inv_smul_mem.symm)⟩
        exact SetLike.ext_iff.1 (Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le n1)) _
    · rintro _ ⟨_, ⟨q, w, rfl⟩, rfl⟩
      obtain ⟨y, u, v⟩ := (show q • F _ = F _ from w).le ⟨t, ⟨t, fun _ => And.right, rfl⟩, rfl⟩
      exact ⟨st q, fun b b' q1 q2 => by rw [show (P.subtype (P₁.subtype q)) t = y from v.symm, pr y u b q1, pr y u b' q2]; ring⟩
  let φ : U →* Multiplicative (ZMod p) := .mk' (fun y => ofAdd (f y)) fun u v => f1.2.2 _ u.2 _ v.2
  have ab : IsOpenAbelianQuotient (φ.ker.map U.subtype) U := ⟨o.isOpenMap_subtype_val _ ((isOpen_discrete {0}).preimage (f1.1.comp continuous_subtype_val)), Subgroup.map_subtype_le _,
    Subgroup.commutator_le.2 fun u a v b => ⟨⟨u, a⟩ * ⟨v, b⟩ * ⟨u, a⟩⁻¹ * ⟨v, b⟩⁻¹, Abelianization.commutator_subset_ker φ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)), rfl⟩⟩
  have mem : ∀ y, y ∈ φ.ker.map U.subtype ↔ y ∈ U ∧ f y = 0 := fun y => ⟨fun ⟨v, a, b⟩ => b ▸ ⟨v.2, a⟩, fun a => ⟨⟨y, a.1⟩, a.2, rfl⟩⟩
  generalize φ.ker.map U.subtype = O at ab mem
  obtain ⟨S', m', sub⟩ := (j4 O ab).2 _ m
  obtain ⟨t', l', c', e', rfl⟩ := wl O (ab.2.1.trans le) ab.1 S' m' (sub 1 ⟨continuous_const, rfl⟩)
  obtain ⟨_, -, ⟨θ, -, a1, a2⟩, a3⟩ := (j4 O ab).1 _ m'
  have cι : Continuous (Subgroup.inclusion ab.2.1) := continuous_inclusion ab.2.1
  have := (kk O ab.1).1.1
  obtain ⟨-, jp', lj', -⟩ := H O (ab.2.1.trans le) ab.1
  have w := (padicInt_hom_eq_of_trivial_on_characterWall k c e).2.2 _ fun ψ o => (sub ψ o).2
  have pr' := pr _ fun ψ o => (sub ψ o).2
  generalize (l (Subgroup.inclusion ab.2.1 t')).toAdd = d at w pr'
  have d0 : d ≠ 0 := fun z => a3 θ trivial a1 a2 ⟨a1.comp cι, k.2.1 _ (fun b q => by simp [w b q, z]) θ a1⟩
  obtain ⟨κ, k1, k2, -, k3⟩ := exists_one_parameter_subgroup_character_eq k t
  have key : ∀ E ∈ FiniteOrderCharacters₂ p (Multiplicative ℤ_[p]), ∀ n, E (ofAdd 1) ^ p ^ n = 1 → characterWall t' (E (ofAdd d)) ∈ J O → E (ofAdd 1) ^ p ^ a = 1 := fun E q n u v => by
    obtain ⟨ζ, z1, z2⟩ := j2 O ab _ v _ (pd_characterWall k c e u) (fun ψ o => ⟨o.1.comp cι, (k3 _ d w ψ o.1).trans (DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (ψ.comp κ) E (o.1.comp k1) q.continuous ((congrArg ψ k2).trans o.2)) _)⟩)
      ((em (E (ofAdd d) = 1)).elim (fun z => holdsOffThinSet_comp_not_mem_divisor k cι (jp' _ v).1 a1 (z ▸ a3 θ trivial a1 a2)) fun z => holdsOffThinSet_comp_not_mem_divisor k cι (jp' _ v).1 (ψ := 1) continuous_const fun o => z o.2.symm)
    refine ha _ n u (divisor_eq_of_subset k (jp _ z2).1 (pd_characterWall k c e u) ?_ ▸ z2)
    rintro _ ⟨ψ, o, rfl⟩
    exact ⟨ct (jp _ z2).1 _ ⟨ψ, o, rfl⟩, by rw [MonoidHom.mul_apply, o.2, show ζ t = 1 from DFunLike.congr_fun z1 ⟨t, (mem _).2 ⟨t.2, f2⟩⟩, mul_one]⟩
  have sp := PadicInt.unitCoeff_spec d0
  have va : d.valuation ≤ a := by
    obtain ⟨E, e1, e2, e3⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) d.valuation
    exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).1 (e2.dvd_of_pow_eq_one _ (key E e1 _ e2.pow_eq_one (((e3 (ofAdd d)).2 (Dvd.intro_left _ sp.symm)).symm ▸ lj' m')))
  refine ⟨O, t', a - d.valuation, d, ⟨O, t', _, l', rfl, ab.2.1.trans le, ab.1, c', e', m', fun ζ n u v => ?_⟩, mem, d0, by omega, pr'⟩
  generalize PadicInt.unitCoeff d0 = s at sp
  generalize d.valuation = i at *
  obtain ⟨E', e1, rfl, e2⟩ := exists_padicInt_character_apply_one_eq u
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (E' (ofAdd s⁻¹.1)) (pow_pos (Fact.out : p.Prime).pos i)
  have pw : ∀ (E : Multiplicative ℤ_[p] →* ℂ_[p]) z (j : ℕ), E (ofAdd z) ^ p ^ j = E (ofAdd (z * p ^ j)) := fun E z j => by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm, Nat.cast_pow]
  have u' : η ^ p ^ (i + n) = 1 := by rw [pow_add, pow_mul, hη, pw]; exact (e2 _).1 (Dvd.intro_left _ rfl)
  obtain ⟨E, e3, rfl, -⟩ := exists_padicInt_character_apply_one_eq u'
  have q := map_ofAdd_mul_eq_of_eq e3.continuous e1.continuous ((pw E 1 i).symm.trans hη) s
  rw [one_mul, ← sp, s.mul_inv] at q
  have := map_ofAdd_mul_eq_of_eq (g := 1) e3.continuous continuous_const (b := 0) ((pw E 1 a).symm.trans (key E e3 _ u' (q ▸ v))) s
  rwa [← q, pw, sp, mul_assoc, ← pow_add, Nat.add_sub_cancel' va, ← one_mul (_ ^ a)]
end ProPGrothendieck.VirtuallySolubleAction
