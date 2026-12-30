import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Transfer.Lemmas

noncomputable section
namespace ProPGrothendieck.SO.A
open MulAction Subgroup Topology Filter Multiplicative AbsoluteGrothendieck.SecondMomentDistributions PadicInt ProPGrothendieck.SO.V
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open scoped Pointwise
theorem normDivisibility_c1 : V.ForallPrimeIndexSubgroups fun p _ _ _ _ _ C => IsFreeProPQuotient p (Subgroup.closure {z | ∃ c ∈ C, z * c = c * z}) := by
  intro p hp B _ _ _ t pr de F o nF fr i b nb
  obtain ⟨dt, m, s, sC, cj, H⟩ := freeProPQuotient_d1 p B t pr de F o nF fr i b nb
  refine fr_core pr de fun c z c1 c2 => ?_
  have kc : ∀ x, x ^ p = 1 ∧ b⁻¹ * x ∈ F → ∀ g ∈ centralizer {x}, ∀ h ∈ centralizer {x}, c g h = c 1 1 := fun x k g a h l => by
    rw [← one_mul g, ← one_mul h, c1 _ _ (Subgroup.subset_closure ⟨x, k, mem_centralizer_singleton_iff.1 a⟩), c2 _ _ _ (Subgroup.subset_closure ⟨x, k, mem_centralizer_singleton_iff.1 l⟩)]
  obtain ⟨u, hu⟩ := dt _ 1 c (sh_one fun m => ⟨1, by simp⟩) z fun x k => ⟨fun _ => c 1 1, .const _, fun g a h l => by simp [kc x k g a h l]⟩
  obtain ⟨lu, cu⟩ := isCoboundaryOn_top_iff.1 hu
  replace cu : ∀ g h, u (g * h) = u g + u h - c g h := fun g h => by rw [cu]; simp
  have a1 : ∀ g, c g 1 = u 1 := fun g => by simpa [eq_sub_iff_add_eq] using cu g 1
  have a2 : ∀ g, c 1 g = u 1 := fun g => by simpa [eq_sub_iff_add_eq, add_comm] using cu 1 g
  obtain ⟨χ, cχ, eχ⟩ := H (fun j => .mk' (fun g => ofAdd (u g - u 1)) fun g h => congrArg ofAdd (show u (g * h) - u 1 = u g - u 1 + (u h - u 1) by rw [cu, kc _ (sC j) _ g.2 _ h.2, a1]; ring)) fun j => ((lu.continuous.comp continuous_subtype_val).sub continuous_const :)
  refine ⟨fun g => u g - (χ g).toAdd, fun g w k => ?_, isCoboundaryOn_top_iff.2 ⟨lu.sub ((IsLocallyConstant.iff_continuous _).2 cχ), fun g h => by simp [cu]; ring⟩⟩
  induction k using closure_induction generalizing g with
  | one => rw [mul_one]
  | mul x y _ _ a b => rw [← mul_assoc]; exact (b _).trans (a _)
  | inv x _ a => simpa using (a (g * x⁻¹)).symm
  | mem x k =>
    obtain ⟨y, ky, e⟩ := id k
    obtain ⟨j, q, -⟩ := cj y ky
    obtain ⟨a, rfl⟩ := isConj_iff.1 q
    obtain ⟨x, rfl⟩ : ∃ x', x = a * x' * a⁻¹ := ⟨a⁻¹ * x * a, by group⟩
    replace e : x * s j = s j * x := (MulAut.conj a).injective (by rwa [map_mul, map_mul])
    have e1 : (χ (a * x * a⁻¹)).toAdd = u x - u 1 := (show _ = (χ x).toAdd by simp).trans (eχ j ⟨x, mem_centralizer_singleton_iff.2 e⟩)
    have e2 := (cu a x).symm.trans ((congrArg u (inv_mul_cancel_right _ a).symm).trans (cu _ a))
    have := c2 a 1 _ (Subgroup.subset_closure ⟨_, sC j, e⟩)
    have := congrFun (c1 1 _ (Subgroup.subset_closure k)) a
    have := c2 g 1 _ (Subgroup.subset_closure k)
    generalize a * x * a⁻¹ = w at *
    simp only [one_mul, a1, a2, cu, map_mul, toAdd_mul] at *
    grind
theorem exists_pow_eq_on_centralizers_of_dvd : V.ForallPrimeIndexSubgroups fun p _ B _ _ F C => ∀ τ : B →* Multiplicative ℤ_[p], Continuous τ → (∀ c ∈ C, ∀ z ∈ F, z * c = c * z → (p : ℤ_[p]) ∣ (τ z).toAdd) → ∃ u : B →* Multiplicative ℤ_[p], Continuous u ∧ ∀ c ∈ C, ∀ z, z * c = c * z → τ z = u z ^ p := by
  intro p hp B _ _ _ t pr de F o nF fr i b nb τ cτ dv
  obtain ⟨-, m, s, sC, cj, H⟩ := freeProPQuotient_d1 p B t pr de F o nF fr i b nb
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have tr : ∀ {G : Type} [Group G] (f : G →* Multiplicative ℤ_[p]) c, c ^ p = 1 → f c = 1 := fun f c e => (pow_eq_one_iff_left hp.1.ne_zero).1 (by rw [← map_pow, e, map_one])
  obtain ⟨K, hK⟩ : ∃ K, K = (Subgroup.closure {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}).topologicalClosure := ⟨_, rfl⟩
  have : K.Normal := hK ▸ @is_normal_topologicalClosure _ _ _ _ _ ⟨fun x k g => (Subgroup.map_le_iff_le_comap.2 ((closure_le _).2 fun c q => Subgroup.subset_closure ⟨by simp [conj_pow, q.1], QuotientGroup.eq.1 ((QuotientGroup.eq.2 q.2).trans (by simp [d1_cm i (g : B ⧸ F)]))⟩) : Subgroup.map (MulAut.conj g).toMonoidHom (Subgroup.closure {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}) ≤ Subgroup.closure {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}) ⟨x, k, rfl⟩⟩
  have L := (exists_padicInt_lift_of_zmod_character pr de (K := K) (hK ▸ isClosed_topologicalClosure _) ((freeProPQuotient_c1 p B t pr de F o nF fr i b nb).imp fun _ => Exists.imp fun _ q P _ _ g α => (existsUnique_congr fun f => and_congr_right fun l => and_congr_left' ⟨fun a => hK ▸ topologicalClosure_minimal _ a (l.isClosed_fiber 1), (hK ▸ le_topologicalClosure _ :).trans⟩).1 (q P g α))).2
  have A : ∀ k (ψ : ∀ j, centralizer {s j} →* Multiplicative ℤ_[p]), (∀ j, Continuous (ψ j)) → ∃ u : B →* Multiplicative ℤ_[p], Continuous u ∧ ∀ j y, (p : ℤ_[p]) ^ k ∣ (ψ j y).toAdd - (u y).toAdd := fun k ψ c => by
    induction k with
    | zero => exact ⟨1, continuous_const, by simp⟩
    | succ k ih =>
      obtain ⟨u, cu, e⟩ := ih
      choose w cw ew using fun j => exists_padicInt_character_eq_mul_of_dvd (pow_ne_zero k p0) (t := ψ j / u.comp (Subgroup.subtype _)) ((c j).div' (cu.comp continuous_subtype_val)) (e j)
      obtain ⟨χ, cχ, eχ⟩ := H (fun j => (AddMonoidHom.toMultiplicative toZMod.toAddMonoidHom).comp (w j)) fun j => continuous_toZMod₃.comp (cw j)
      obtain ⟨v, cv, -, ev⟩ := L χ cχ (hK ▸ topologicalClosure_minimal _ ((closure_le _).2 fun x q => (cj x q).exists.elim fun j r => (isConj_iff_eq.1 (χ.map_isConj r)).symm.trans ((eχ j ⟨_, mem_centralizer_singleton_iff.2 rfl⟩).trans (by rw [MonoidHom.comp_apply, tr _ _ (Subtype.ext (sC j).1), map_one]))) (isClosed_eq cχ continuous_const))
      refine ⟨u * v ^ p ^ k, cu.mul (cv.pow _), fun j y => ?_⟩
      have := (RingHom.sub_mem_ker_iff _).2 ((ev y).trans (congrArg toAdd (eχ j y)) : toZMod (v y).toAdd = toZMod (w j y).toAdd).symm
      rw [ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
      refine (pow_succ _ _).dvd.trans <| (mul_dvd_mul_left (p ^ k : ℤ_[p]) this).trans (dvd_of_eq ?_)
      rw [mul_sub, ← ew]; simp [sub_sub]
  choose ψ cψ eψ using fun j => exists_padicInt_character_eq_mul_of_dvd p0 (t := τ.comp (centralizer {s j}).subtype) (cτ.comp continuous_subtype_val) fun y => by
    obtain ⟨n, e⟩ := (d1_bi i (x := s j) fun q => nb (by simpa using mul_mem ((QuotientGroup.eq_one_iff _).1 q) (inv_mem (sC j).2))).2 y.1
    simpa [tr τ _ (sC j).1] using dv _ (sC j) _ ((QuotientGroup.eq (a := s j ^ n.1)).1 e) (((Commute.refl _).pow_left n.1).inv_left.mul_left (mem_centralizer_singleton_iff.1 y.2))
  choose U cU eU using fun k => A k ψ cψ
  obtain ⟨y, gy, ey⟩ := gc_lim (S := PUnit) de atTop (fun k g _ => (U k g).toAdd) fun j => .of_forall fun k => ⟨fun _ => (isLocallyConstant_toZModPow₇ j).continuous.comp (cU k), fun g h _ => by simp⟩
  refine ⟨.mk' (fun g => ofAdd (y g 0)) fun g h => gy.2 g h 0, gy.1 0, fun c q z e => ?_⟩
  obtain ⟨j, r, -⟩ := cj c q
  obtain ⟨a, rfl⟩ := isConj_iff.1 r
  obtain ⟨z, rfl⟩ : ∃ x', z = a * x' * a⁻¹ := ⟨a⁻¹ * z * a, by group⟩
  lift z to centralizer {s j} using mem_centralizer_singleton_iff.2 ((MulAut.conj a).injective (by rwa [map_mul, map_mul]))
  simp only [map_mul, map_inv, mul_inv_cancel_comm]
  refine toAdd.injective ((eψ j z).trans ((congrArg _ (ext_of_toZModPow.1 fun n => ?_)).trans (nsmul_eq_mul p (y z 0)).symm))
  obtain ⟨k, a, l⟩ := ((ey n).and_eventually (eventually_ge_atTop n)).exists
  exact ((RingHom.sub_mem_ker_iff _).1 (by rw [ker_toZModPow]; exact Ideal.mem_span_singleton.2 ((pow_dvd_pow _ l).trans (eU k j z)))).trans (a _ _).symm
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B]
variable (p) in
def TransferDivisible (V : Subgroup B) (m : ℕ) : Prop := SmallIndexNormsVanishModP p V m → ∀ [V.FiniteIndex] (τ : V →* Multiplicative ℤ_[p]), Continuous τ → ∀ g, (p : ℤ_[p]) ^ m ∣ (τ.transfer g).toAdd
variable [MeasureValuedCocycles.Pf B]
theorem prime_pow_dvd_transfer_of_trivial_on_subgroup {F V : Subgroup B} (o : IsOpen (F : Set B)) (l : F ≤ V) [V.FiniteIndex] {D : Set B} (dF : D ⊆ F) (cj : ∀ g, ∀ d ∈ D, g * d * g⁻¹ ∈ D) (fr : IsFreeProPQuotient p (Subgroup.closure (Subtype.val ⁻¹' D) : Subgroup F)) {m}
    (ih : ∀ (B' : Type) [Group B'] [TopologicalSpace B'] [MeasureValuedCocycles.Pf B'] (π : B →* B'), Continuous π → Function.Surjective π → π.ker ≤ F → IsOpen (F.map π : Set B') → IsFreeProPQuotient p (⊥ : Subgroup (F.map π)) → TransferDivisible p (V.map π) m)
    (hy : ∀ (X : Type) [Fintype X] [MulAction B X] (y : B → X → ℤ_[p]), IsCoinducedCocycle y → (∀ x : X, V ≤ stabilizer B x ∧ V.relIndex (stabilizer B x) < p ^ m) → (∀ d ∈ D, ∀ x, y d x = 0) → ∀ g, (p : ℤ_[p]) ∣ ∑ x, y g x)
    {τ : V →* Multiplicative ℤ_[p]} (c : Continuous τ) (k : ∀ d : V, d.1 ∈ D → τ d = 1) (g) : (p : ℤ_[p]) ^ m ∣ (τ.transfer g).toAdd := by
  let N := (normalClosure D).topologicalClosure
  have : N.Normal := is_normal_topologicalClosure _
  have := profinite_quo N (isClosed_topologicalClosure _)
  have mn : ∀ H : Subgroup B, IsClosed (H : Set B) → D ⊆ H → N ≤ H := fun H a b => topologicalClosure_minimal _ ((closure_le _).2 fun x m => by
    obtain ⟨c, mc, j⟩ := Group.mem_conjugatesOfSet_iff.1 m
    exact (isConj_iff.1 j).elim fun g e => e ▸ b (cj g c mc)) a
  have kl : ∀ (W : Subgroup B) (K : Subgroup W), F ≤ W → IsClosed (K : Set W) → (∀ d : W, d.1 ∈ D → d ∈ K) → ((QuotientGroup.mk' N).subgroupMap W).ker ≤ K := fun W K a b e y q =>
    (mem_map_iff_mem W.subtype_injective).1 (mn (K.map W.subtype) ((isClosed_of_isOpen _ (isOpen_mono a o)).isClosedMap_subtype_val _ b) (fun d r => ⟨⟨d, a (dF r)⟩, e _ r, rfl⟩) ((QuotientGroup.eq_one_iff y.1).1 (congrArg Subtype.val q)))
  have kF : (QuotientGroup.mk' N).ker ≤ F := (QuotientGroup.ker_mk' N).trans_le (mn F (isClosed_of_isOpen F o) dF)
  have dN : ∀ d ∈ D, QuotientGroup.mk' N d = 1 := fun d r => (QuotientGroup.eq_one_iff d).2 (le_topologicalClosure _ (subset_normalClosure r))
  have cπ : Continuous (QuotientGroup.mk' N) := QuotientGroup.continuous_mk
  have sπ := QuotientGroup.mk'_surjective N
  have oF : IsOpen (F.map (QuotientGroup.mk' N) : Set (B ⧸ N)) := QuotientGroup.isOpenMap_coe _ o
  generalize QuotientGroup.mk' N = π at *
  have := profinite_of_isClosed₃ (isClosed_of_isOpen F o)
  have := profinite_of_isClosed₃ (isClosed_of_isOpen V (isOpen_mono l o))
  have oV := isOpen_mono (map_mono (f := π) l) oF
  have := finiteIndex_of_isOpen_subgroup oV
  have cm := comap_map_eq_self (kF.trans l)
  obtain ⟨τ', c', e'⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift (π.subgroupMap V) τ ((cπ.comp continuous_subtype_val).subtype_mk _) (π.subgroupMap_surjective V) c (kl V τ.ker l (isClosed_eq c continuous_const) k)
  have H := ih _ π cπ sπ kF oF (freeQuotient_bot_image (π.subgroupMap F) ((cπ.comp continuous_subtype_val).subtype_mk _) (π.subgroupMap_surjective F) fr (fun P _ _ t lt kt => kl F _ le_rfl (lt.isClosed_fiber 1) fun d r => kt (Subgroup.subset_closure r)) ((closure_le _).2 fun d r => Subtype.ext (dN d r))) (fun X _ _ y gy hX => sπ.forall.2 (
    let _ := MulAction.compHom X π
    hy X (fun g => y (π g)) ⟨fun x => (gy.1 x).comp cπ, fun g h x => by beta_reduce; rw [map_mul, gy.2, ← map_inv]; rfl⟩ (fun x => ⟨Subgroup.map_le_iff_le_comap.1 (hX x).1, by rw [← cm, relIndex_comap, show stabilizer B x = (stabilizer (B ⧸ N) x).comap π from rfl, map_comap_eq_self_of_surjective sπ]; exact (hX x).2⟩) fun d r x => by simpa [dN d r] using gy.2 1 1 x)) τ' c' (π g)
  obtain ⟨gy, ey⟩ := gc_of oV c' ⟨Quotient.out, Quotient.out_eq⟩
  have mF : ∀ a b : B, (π a)⁻¹ * π b ∈ V.map π ↔ a⁻¹ * b ∈ V := fun a b => by rw [← map_inv, ← map_mul]; exact SetLike.ext_iff.1 cm _
  let e : B ⧸ V → (B ⧸ N) ⧸ V.map π := Quotient.map' π fun a b m => QuotientGroup.leftRel_apply.2 ((mF a b).2 (QuotientGroup.leftRel_apply.1 m))
  have bi : Function.Bijective e := ⟨QuotientGroup.mk_surjective.forall₂.2 fun a b m => QuotientGroup.eq.2 ((mF a b).1 (QuotientGroup.eq.1 m)), QuotientGroup.mk_surjective.forall.2 (sπ.forall.2 fun g => ⟨g, rfl⟩)⟩
  rw [gy.tr ey, ← finsum_comp e bi] at H
  rwa [IsCoinducedCocycle.tr (y := fun g q => (τ' (ka _ (π g) (e q))).toAdd) ⟨fun q => (gy.1 _).comp cπ, fun g h => QuotientGroup.mk_surjective.forall.2 fun x => by
    beta_reduce; rw [map_mul, show e (g⁻¹ • (x : B ⧸ V)) = (π g)⁻¹ • e x from congrArg QuotientGroup.mk (by simp)]; exact gy.2 ..⟩ fun a => by rw [← e', ey, show e (1 : B) = (1 : B ⧸ N) from congrArg QuotientGroup.mk π.map_one]; rfl]
theorem transferDivisible_of_index_le (n : ℕ) : V.ForallOpenNormalSubgroups fun p _ _ _ _ F => F.index ≤ n → ∀ V ≥ F, V.Normal → ∀ m, TransferDivisible p V m := by
  classical
  induction n with
  | zero => exact fun p _ B _ _ _ s h d F o _ _ i => absurd (Nat.le_zero.1 i) (finiteIndex_of_isOpen_subgroup o).index_ne_zero
  | succ n ih =>
  intro p hp B _ _ _ s pr de F o nF fr i V le nV m hy _ τ cτ g
  have tr : ∀ {G : Type} [Group G] (f : G →* Multiplicative ℤ_[p]) c, c ^ p = 1 → f c = 1 := fun f c e => (pow_eq_one_iff_left hp.1.ne_zero).1 (by rw [← map_pow, e, map_one])
  have IH : ∀ F₁ ≥ F, F₁.Normal → F.relIndex F₁ = p → ∀ V ≥ F₁, V.Normal → ∀ m (B' : Type) [Group B'] [TopologicalSpace B'] [MeasureValuedCocycles.Pf B'] (π : B →* B'), Continuous π → Function.Surjective π → π.ker ≤ F₁ → IsOpen (F₁.map π : Set B') → IsFreeProPQuotient p (⊥ : Subgroup (F₁.map π)) → TransferDivisible p (V.map π) m :=
    fun F₁ l n₁ ri V l' nV m B' _ _ _ π c u k o' f => (proP_finitelyGenerated_of_surjective pr de π c u).2.elim fun s' d' => ih p B' s' (proP_finitelyGenerated_of_surjective pr de π c u).1 d' _ o' (n₁.map _ u) f (by
      have a := relIndex_mul_index l
      have b := Nat.mul_le_mul_right F₁.index hp.out.two_le
      have c := (finiteIndex_of_isOpen_subgroup (isOpen_mono l o)).index_ne_zero
      rw [index_map_eq F₁ u k, ri] at *; omega) _ (map_mono l') (nV.map _ u) m
  have C1 : ∀ F₁ ≥ F, F.relIndex F₁ = p → ∀ b ∈ F₁, b ∉ F → IsFreeProPQuotient p (Subgroup.closure (Subtype.val ⁻¹' {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}) : Subgroup F₁) := fun F₁ l ri b m q => by
    convert property_of_open_subgroup freeProPQuotient_c1 pr de (isOpen_mono l o) (F.subgroupOf F₁) (o.preimage continuous_subtype_val) inferInstance ((freeQuotient_bot_iff_subgroupOf l).1 fr) ri ⟨b, m⟩ q using 2
    exact Set.ext fun c => and_congr_left' (Subtype.ext_iff (a1 := c ^ p) (a2 := 1)).symm
  obtain ne | rfl := ne_or_eq F V
  · obtain ⟨F₁, b, n₁, l1, l2, bF, ri, cV, cj⟩ := v2_w1 pr o nF nV le ne
    exact prime_pow_dvd_transfer_of_trivial_on_subgroup (isOpen_mono l1 o) l2 (D := {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}) (fun c q => cV c q.2) (fun g c q => ⟨by simp [conj_pow, q.1], cj g c q.2⟩) (C1 _ l1 ri b (cV b (by simp)) bF) (IH _ l1 n₁ ri V l2 nV m) (fun X _ _ y a b _ => hy X y a b) cτ (fun d q => tr τ d (Subtype.ext q.1)) g
  obtain ⟨y, gy, ey⟩ := (isSumOverFiniteGSet_iff_transfer o).2 ⟨τ, cτ, rfl⟩
  have := F.fintypeQuotientOfFiniteIndex
  rw [show (τ.transfer g).toAdd = _ from ey g, finsum_eq_sum_of_fintype]
  clear ey
  rcases m with _ | m
  · simp
  obtain rfl | ne := eq_or_ne F ⊤
  · have : ∀ k (z : B →* Multiplicative ℤ_[p]), Continuous z → (p : ℤ_[p]) ^ k ∣ (z g).toAdd := fun k => k.rec (by simp) fun k q z c => by
      obtain ⟨u, cu, e⟩ := exists_padicInt_character_eq_mul_of_dvd (Nat.cast_ne_zero.2 hp.1.ne_zero) c fun g => by simpa using hy PUnit (fun g _ => (z g).toAdd) ⟨fun _ => c, by simp⟩ (fun x => ⟨fun _ _ => rfl, by simpa using hp.1.one_lt⟩) g
      rw [e, pow_succ']; exact mul_dvd_mul_left _ (q u cu)
    exact Finset.dvd_sum fun q _ => this _ (.mk' (fun g => ofAdd (y g q)) fun a b => (gy.2 a b q).trans (by rw [QuotientGroup.subsingleton_quotient_top.elim (a⁻¹ • q) q]; rfl)) (gy.1 q)
  obtain ⟨F₁, b, n₁, l1, -, bF, ri, cV, cj⟩ := v2_w1 pr o nF inferInstance le_top ne
  have o₁ := isOpen_mono l1 o
  have := finiteIndex_of_isOpen_subgroup o₁
  have := F₁.fintypeQuotientOfFiniteIndex
  have b1 := cV b (by simp)
  have φe : ∀ (g : B) q, quotientMapOfLE l1 (g • q) = g • quotientMapOfLE l1 q := fun g => QuotientGroup.mk_surjective.forall.2 fun _ => rfl
  have g1 : IsCoinducedCocycle fun (g : B) r => ∑ q with quotientMapOfLE l1 q = r, y g q := ⟨fun r => continuous_finsetSum _ fun q _ => gy.1 q, fun g l r => by
    simp only [gy.2, Finset.sum_add_distrib, add_right_inj]; exact Finset.sum_equiv (toPerm g⁻¹) (by simp [φe]) fun _ _ => rfl⟩
  obtain ⟨t, ct, et⟩ := g1.hom (O := F₁) (s := (1 : B)) fun a m => QuotientGroup.eq.2 (by simpa using m)
  have fP : ∀ g ∈ F, ∀ q : B ⧸ F, g • q = q := fun g m => QuotientGroup.mk_surjective.forall.2 fun x => show (g : B ⧸ F) * x = x by simp [m]
  obtain ⟨u, cu, eu⟩ := property_of_open_subgroup exists_pow_eq_on_centralizers_of_dvd pr de o₁ (F.subgroupOf F₁) (o.preimage continuous_subtype_val) inferInstance ((freeQuotient_bot_iff_subgroupOf l1).1 fr) ri ⟨b, b1⟩ bF t ct fun c q z mz e => by
    have bi := d1_bi (F := F.subgroupOf F₁) ri (x := c) fun r => bF (by simpa using mul_mem ((QuotientGroup.eq_one_iff c).1 r) (inv_mem q.2) : (⟨b, b1⟩ : F₁) ∈ F.subgroupOf F₁)
    rw [et, toAdd_ofAdd, ← Finset.sum_bij (s := Finset.univ) (f := fun _ : Fin p => y z 1) (fun j _ => ((c ^ j.1).1 : B ⧸ F)) (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (QuotientGroup.eq_one_iff _).2 (c ^ j.1).2⟩) (fun j _ k _ r => bi.1 (QuotientGroup.eq.2 (QuotientGroup.eq.1 r :)))
      (QuotientGroup.mk_surjective.forall.2 fun x r => (bi.2 (⟨x, (QuotientGroup.eq_one_iff _).1 (Finset.mem_filter.1 r).2⟩ : F₁)).elim fun j a => ⟨j, Finset.mem_univ _, QuotientGroup.eq.2 ((QuotientGroup.eq (s := F.subgroupOf F₁) (a := c ^ j.1)).1 a :)⟩) fun j _ => by
        have := (gy.2 _ z ((c ^ j.1).1 : B ⧸ F)).symm.trans ((congrArg (y ·.1 _) (Commute.pow_right e j.1).eq.symm).trans (gy.2 z _ _))
        rwa [fP z.1⁻¹ (inv_mem mz), add_comm, add_left_inj, show (c ^ j.1).1⁻¹ • ((c ^ j.1).1 : B ⧸ F) = 1 from congrArg QuotientGroup.mk (inv_mul_cancel _)] at this]
    simp
  rw [← Finset.sum_fiberwise Finset.univ (quotientMapOfLE l1), ← finsum_eq_sum_of_fintype, ← g1.tr et, show (t.transfer g).toAdd = ((t / u ^ p).transfer g).toAdd + (u.transfer g).toAdd * p by
    simp [MonoidHom.transfer_def _ default, leftTransversals.diff, toAdd_prod, Finset.mul_sum, mul_comm]]
  refine dvd_add (prime_pow_dvd_transfer_of_trivial_on_subgroup o₁ le_rfl (D := {z ∈ F₁ | ∃ c, (c ^ p = 1 ∧ b⁻¹ * c ∈ F) ∧ z * c = c * z}) (fun _ q => q.1) (fun g z ⟨a, c, q, e⟩ => ⟨n₁.conj_mem _ a g, g * c * g⁻¹, ⟨by simp [conj_pow, q.1], cj g c q.2⟩, by rw [conj_mul, conj_mul, e]⟩) ?_ (IH _ l1 n₁ ri _ le_rfl n₁ _)
    (fun X _ _ y a hX k => prime_dvd_sum_of_vanish_on_centralizers pr de o fr l1 ri b1 (QuotientGroup.mk_surjective.forall.2 fun g => mul_inv_eq_iff_eq_mul.1 (QuotientGroup.eq.2 (cj g b (by simp))).symm) hy a hX fun c q r z mz e => k z ⟨mz, c, ⟨q, r⟩, e⟩) (ct.div' (cu.pow p)) (fun d ⟨_, c, q, e⟩ => div_eq_one.2 (eu ⟨c, cV c q.2⟩ ⟨Subtype.ext q.1, q.2⟩ d (Subtype.ext e))) g)
    ((pow_succ _ _).dvd.trans <| mul_dvd_mul_right (prime_pow_dvd_transfer_of_trivial_on_subgroup o₁ le_rfl (D := {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}) (fun c q => cV c q.2) (fun g c q => ⟨by simp [conj_pow, q.1], cj g c q.2⟩) (C1 _ l1 ri b b1 bF) (IH _ l1 n₁ ri _ le_rfl n₁ m) (fun X _ _ y a hX _ => hy X y a fun x => ⟨l1.trans (hX x).1, by
      rw [← relIndex_mul_relIndex _ _ _ l1 (hX x).1, ri, pow_succ']; exact Nat.mul_lt_mul_of_pos_left (hX x).2 hp.1.pos⟩) cu (fun d q => tr u d (Subtype.ext q.1)) g) _)
  convert property_of_open_subgroup normDivisibility_c1 pr de o₁ (F.subgroupOf F₁) (o.preimage continuous_subtype_val) inferInstance ((freeQuotient_bot_iff_subgroupOf l1).1 fr) ri ⟨b, b1⟩ bF using 2
  exact Set.ext fun z => ⟨fun ⟨_, c, q, e⟩ => ⟨⟨c, cV c q.2⟩, ⟨Subtype.ext q.1, q.2⟩, Subtype.ext e⟩, fun ⟨c, q, e⟩ => ⟨z.2, c, ⟨congrArg Subtype.val q.1, q.2⟩, congrArg Subtype.val e⟩⟩
theorem prime_pow_dvd_transfer : V.ForallOpenNormalSubgroups fun p _ B _ _ _ => ∀ (V : Subgroup B) [V.FiniteIndex] m, IsOpen (V : Set B) → V.Normal → (∀ (N : Subgroup B) [N.FiniteIndex] (c : N →* Multiplicative ℤ_[p]), V ≤ N → V.relIndex N < p ^ m → Continuous c → ∀ g, (p : ℤ_[p]) ∣ (c.transfer g).toAdd) →
    ∀ w : V →* Multiplicative ℤ_[p], Continuous w → ∀ g, (p : ℤ_[p]) ^ m ∣ (w.transfer g).toAdd := by
  classical
  intro p hp B _ _ _ s pr de F o nF fr V _ m oV nV H
  refine transferDivisible_of_index_le _ p B s pr de (F ⊓ V) (o.inter oV) inferInstance (v0_sub pr de fz_holds o fr (o.inter oV) inf_le_left) le_rfl V inf_le_right nV m fun X _ _ y gy hX g => ?_
  have fi := fun x => finiteIndex_of_isOpen_subgroup (isOpen_mono (hX x).1 oV)
  have := fun x : X => (stabilizer B x).fintypeQuotientOfFiniteIndex
  rw [← (selfEquivSigmaOrbitsQuotientStabilizer B X).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  have g1 : IsCoinducedCocycle fun (g : B) q => y g (ofQuotientStabilizer B ω.out q) := ⟨fun _ => gy.1 _, fun a b q => by beta_reduce; rw [gy.2, ofQuotientStabilizer_smul]⟩
  obtain ⟨c, cc, e⟩ := g1.hom (O := stabilizer B ω.out) (s := (1 : B)) fun a m => QuotientGroup.eq.2 (by simpa using m)
  have := H _ c (hX _).1 (hX _).2 cc g
  rw [g1.tr e, finsum_eq_sum_of_fintype] at this
  exact this
end ProPGrothendieck.SO.A
