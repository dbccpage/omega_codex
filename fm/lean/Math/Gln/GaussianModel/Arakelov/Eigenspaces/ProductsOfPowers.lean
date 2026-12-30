import Gln.GaussianModel.Arakelov.Transfer.Sections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open Filter Topology GaussianVarieties RamanujanBound Arakelov.Transfer
open MvPolynomial (rename)
variable {S : Blocks} {X : Variety Qbar} [e : Embedded X S] {Y : Factor} {D : ℕ} {m : S.Mark}

abbrev ruler (b : ℕ) : Ruler := ⟨atTop, fun u => (b + 1) * u, tendsto_id.const_mul_atTop' b.succ_pos, False⟩

def words (G : Set (MvPolynomial Y.Var Qbar)) (moving : Bool) : Submonoid (ℕ → MvPolynomial Y.Var Qbar) :=
  .closure {f | ∃ p n, (ruler 0).HasRateOrEventuallyConst moving n ∧ (p ∈ Set.range .X ∨ (p ∈ Submonoid.closure G ∧ ∃ d, p.IsHomogeneous d) ∧ ∀ᶠ u in atTop, n u ≠ 0) ∧ (p ^ n ·) = f}

theorem ideal_conj (σ : Qbar ≃+* Qbar) (q u : ℕ) (m : Y.Mark) (f) : f.map σ.toRingHom ∈ Factor.Mark.ideal (X := Y) (m.map fun p => (MvPolynomial.map σ.toRingHom '' p.1, q * p.2)) u ↔ f ∈ m.ideal (q * u) := by
  rw [Factor.Mark.mem_ideal, Factor.Mark.mem_ideal]
  refine forall_congr' fun j => exists_congr fun k => .trans (iff_of_eq ?_) (Ideal.apply_mem_of_equiv_iff (f := MvPolynomial.mapEquiv Y.Var σ))
  congr 1; swap; simp
  rw [Ideal.map_sup]; congr 1
  · rw [Factor.Mark.product, Factor.Mark.product, ← Ideal.mapHom_apply, map_list_prod, List.map_map, List.map_map]; congr 2; funext p
    simp only [Function.comp, Ideal.mapHom_apply, Ideal.map_pow, Ideal.map_span, Nat.cast_mul, mul_comm _ p.2, mul_assoc]
    congr 2; refine (Set.image_inter_preimage ..).symm.trans (congrArg _ (Set.sep_ext_iff.2 fun _ _ => exists_congr fun _ => ⟨.of_map σ.injective, (·.map _)⟩))
  · simp [Ideal.map_span, Set.image_image, MvPolynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom Qbar)]

variable (S) in
def onBlock (σ : Qbar ≃+* Qbar) (k : S.ι) := if S.moving k then σ else .refl _

theorem ideal_move (σ : Qbar ≃+* Qbar) (q u : ℕ) (k f) : MvPolynomial.map (onBlock S σ k).toRingHom f ∈ (m.move σ q k).ideal (S.units u k) ↔ f ∈ (m k).ideal (S.units (q * u) k) := by
  unfold onBlock Blocks.Mark.move Blocks.units; split_ifs; exacts [ideal_conj .., by simp [MvPolynomial.map_id]]

variable (X) in
def word (σ : Qbar ≃+* Qbar) (f : ∀ k, MvPolynomial (S.factor k).Var Qbar) : X.A := ∏ k, e.reduce (rename (Sigma.mk k) ((f k).map (onBlock S σ k).toRingHom))

theorem word_mem {σ f} {h : S.ι → ℕ} (hom : ∀ k, MvPolynomial.IsHomogeneous (f k) (h k)) : word X σ f ∈ X.deg (e.unit h) := by
  rw [word, ← map_prod]; refine e.reduce_mem ?_
  simp only [MvPolynomial.rename_eq_aeval]
  convert! MvPolynomial.IsWeightedHomogeneous.prod .univ _ _ fun k _ => S.aeval_mem_forms (A := Qbar) ((hom k).map (onBlock S σ k).toRingHom) using 0
  refine iff_of_eq (congrArg (MvPolynomial.IsWeightedHomogeneous _ _) (funext (by simp [Pi.single_apply])))

theorem word_mark {σ : Qbar ≃+* Qbar} {f k} {q u : ℕ} (h : f k ∈ (m k).ideal (S.units (q * u) k)) : word X σ f ∈ mark X (m.move σ q) u :=
  Ideal.prod_mem _ (Finset.mem_univ k) (Ideal.mem_map_of_mem _ (Ideal.mem_iSup_of_mem k (Ideal.mem_map_of_mem _ ((ideal_move ..).2 h))))

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_fill {J : Type} [Finite J] (σ : J → Qbar ≃+* Qbar) {q : J → ℕ} (pq : ∀ j, 0 < q j) {G : ∀ k, Finset _} (high : ∀ k, IsHigh (m k) (S.moving k) (G k) D) {d : S.ι → ℕ} (le : ∀ k, D ≤ d k)
    {a : J → S.ι → ℕ} (pa : ∀ j k, 0 < a j k) {ε} (pos : 0 < ε) : ∃ (α : Type) (_ : Fintype α) (f : α → ℕ → ∀ k, _), (∀ p k, (f p · k) ∈ words (G k) (S.moving k)) ∧
      (∀ p, ∀ᶠ u in atTop, (∀ k, (f p u k).IsHomogeneous (d k * S.units u k)) ∧ ∃ k, f p u k ∈ (m k).ideal (S.units u k)) ∧ ∀ j, ∀ᶠ u : ℕ in atTop,
        dim (X.deg (e.unit (d * S.units (q j * u) + a j * S.units u)) ⊓ mark X (m.move (σ j) (q j)) u) -
          dim (⨆ p, (X.deg (e.unit (a j * S.units u))).map (.mulRight Qbar (word X (σ j) (f p (q j * u))))) ≤ ε * S.vol (S.units (u : ℝ)) := by
  choose η' p' cont using fun j => exists_continuity X (fun _ : Unit => m.move (σ j) (q j)) (a := fun k => (d k * S.units (q j) k + a j k : ℕ)) (fun k => Nat.cast_pos.2 (Nat.add_pos_right _ (pa j k))) (half_pos pos)
  obtain ⟨η, p, small, -⟩ := exists_small (fun j => div_pos (p' j) (Nat.cast_pos.2 (pq j))) pos 1 1
  choose m' near δ pδ s hs all using fun k => high k η p
  replace all := eventually_all.2 all
  have ceil {δ : ℝ} (p : 0 ≤ δ) (m) : (ruler 0).HasRateOrEventuallyConst m fun u => if m then ⌈δ * u⌉₊ else 1 := by simpa [Ruler.part] using Ruler.HasRateOrEventuallyConst.ite (U := ruler 0) (m := m) (.part p) p 1
  let n (k u) := if S.moving k then ⌈δ k * (u : ℕ)⌉₊ else 1
  let r (a : Σ k, s k) (u) : S.ι → ℕ := Pi.single a.1 (a.2.1.totalDegree * n a.1 u)
  have hom (a : Σ k, s k) (u) : (a.2.1 ^ n a.1 u).IsHomogeneous (a.2.1.totalDegree * n a.1 u) := .pow ((hs _ _ a.2.2).2.elim fun _ h =>
    (eq_or_ne a.2.1 0).elim (· ▸ MvPolynomial.isHomogeneous_zero ..) fun n => h.totalDegree n ▸ h) _
  choose T x paced sum fine using fun a => exists_pieces (U := ruler 0) (h := fun u => d * S.units u - r a u) (fun k => by
    have := (ceil zero_le_one (S.moving k)).mul (d k)
    obtain rfl | ne := eq_or_ne k a.1
    · simpa [r, n, Blocks.units] using! this.sub ((ceil (pδ a.1).le _).mul a.2.1.totalDegree)
    · simpa [r, ne, Blocks.units] using! this) (δ := (Finite.exists_le q).choose.succ.cast⁻¹) (by positivity)
  have total (a) : ∀ᶠ u in atTop, ∑ t, x a u t + r a u = d * S.units u := all.mono fun u h => sum a u ▸ tsub_add_cancel_of_le fun k => by
    obtain rfl | ne := eq_or_ne k a.1
    exacts [by simpa only [r, Pi.single_eq_same] using! ((h _).1 _ a.2.2).trans (Nat.mul_le_mul_right _ (le a.1)), by simp [r, ne]]
  let f (p : Σ a, Fin (T a) → ∀ k, (S.factor k).Var) (u) := (fun k => ∏ t, .X (p.2 t k) ^ x p.1 u t k) * Pi.mulSingle (M := fun k => MvPolynomial (S.factor k).Var Qbar) p.1.1 (p.1.2.1 ^ n p.1.1 u)
  have mem (p) : ∀ᶠ u in atTop, (∀ k, (f p u k).IsHomogeneous (d k * S.units u k)) ∧ ∃ k, f p u k ∈ (m k).ideal (S.units u k) := by
    filter_upwards [all, total p.1] with u all total
    refine ⟨fun k => ?_, p.1.1, Ideal.mul_mem_left _ _ ((all _).2.1 (Ideal.subset_span ⟨_, p.1.2.2, by rw [Pi.mulSingle_eq_same]; rfl⟩))⟩
    rw [← Pi.mul_apply d, ← total, Pi.add_apply, Finset.sum_apply]
    refine .mul (.prod _ _ _ fun _ _ => MvPolynomial.isHomogeneous_X_pow ..) ?_
    obtain rfl | ne := eq_or_ne k p.1.1 <;> simp [r, MvPolynomial.isHomogeneous_one, hom, *]
  refine ⟨_, inferInstance, f, fun p k => mul_mem ?_ ?_, mem, fun j => ?_⟩
  · beta_reduce; rw [← Finset.prod_fn]; exact prod_mem fun t _ => Submonoid.subset_closure ⟨_, _, paced _ t k, .inl ⟨_, rfl⟩, rfl⟩
  · obtain rfl | ne := eq_or_ne k p.1.1
    · exact Submonoid.subset_closure ⟨_, _, ceil (pδ p.1.1).le _, .inr ⟨hs _ _ p.1.2.2, (eventually_gt_atTop 0).mono fun _ _ => by have := pδ p.1.1; split_ifs <;> positivity⟩,
        funext fun _ => by rw [Pi.mulSingle_eq_same]⟩
    · simpa only [Pi.mulSingle_eq_of_ne ne] using! one_mem _
  have big := tendsto_id.const_mul_atTop' (pq j)
  filter_upwards [big.eventually (all.and ((eventually_all.2 mem).and (eventually_all.2 fun a => (total a).and (fine a)))), cont j] with u ⟨all, mem, cover⟩ ⟨v, cont⟩
  dsimp only [id] at all mem cover
  have close (k) : letI g := (d * S.units (q j * u) + a j * S.units u) k; letI a : ℝ := (d k * S.units (q j) k + a j k : ℕ); if S.moving k then |g - a * u| ≤ η' j * u else g = ⌈a⌉ := by
    have := p' j
    split_ifs with h <;> simp only [Int.ceil_natCast, Pi.add_apply] <;> simp [Blocks.units, h, add_mul, mul_assoc]; positivity
  have x := abs_le.1 (cont _ _ (fun _ => GaussianVarieties.Transfer.near_self _ (p' j)) close)
  have y := abs_le.1 (cont (fun _ => Blocks.Mark.move (σ j) (q j) m') _ (fun _ k => by
    have near := near k; have := Nat.cast_pos (α := ℝ) |>.2 (pq j)
    unfold Blocks.Mark.move; split_ifs at near ⊢; swap; exact near
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact near.imp fun _ _ h => ⟨by simp [h.1], by simp [this, h.2.1], by grw [← mul_sub, abs_mul, h.2.2, ← one_mul η, small j]; simp [mul_div_cancel₀ _ this.ne']⟩) close)
  rw [iInf_const] at x y
  have := Submodule.finiteDimensional_of_le (S₁ := ⨆ p, (X.deg (e.unit (a j * S.units u))).map (.mulRight Qbar (word X (σ j) (f p (q j * u)))))
    (iSup_le fun p => Submodule.map_le_iff_le_comap.2 fun _ h => X.mul_mem h (word_mem (mem p).1) rfl)
  refine le_trans (sub_le_sub_left (dim_mono (mark_le (m := .move (σ j) (q j) m') (n := u) (G := d * S.units (q j * u) + a j * S.units u)
    (s := fun k => (fun p : MvPolynomial _ Qbar => (p ^ n k (q j * u)).map (onBlock S (σ j) k).toRingHom) '' s k) (fun k => ?_) fun k => Set.forall_mem_image.2 fun p h => ?_)) _) (by linarith)
  · refine (MvPolynomial.map_surjective (onBlock S (σ j) k).toRingHom (RingEquiv.surjective _)).forall.2 fun p h => ?_
    convert Ideal.mem_map_of_mem (MvPolynomial.map (onBlock S (σ j) k).toRingHom) ((all k).2.2 ((d * S.units (q j * u) + a j * S.units u) k)
      (le_add_right (Nat.mul_le_mul_right _ (le k))) p ((ideal_move ..).1 h)) using 1
    · simp [Ideal.map_sup, GaussianVarieties.Transfer.bracket, GaussianVarieties.Transfer.ideal, Ideal.map_span, Set.image_image, MvPolynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom Qbar), n, -pow_ite]
    · ext; simp [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map, apply_ite (onBlock ..)]
  obtain ⟨total, fine⟩ := cover ⟨k, p, h⟩
  refine ⟨_, _, (hom ⟨k, p, h⟩ _).map _, (add_right_comm ..).trans congr($total + _), fun _ d => ?_⟩
  rw [← LinearMap.mulRight_apply (R := Qbar) (A := X.A), ← Submodule.mem_comap]
  refine deg_le_prod (e := e) _ (fine _ fun k m => Nat.ceil_le.2 ?_) (fun t v d => ?_) d
  · rw [inv_mul_le_iff₀ (by positivity)]; norm_cast
    simpa [Blocks.units, m] using Nat.mul_le_mul (Nat.le_succ_of_le ((Finite.exists_le q).choose_spec j)) (Nat.le_mul_of_pos_left u (pa j k))
  refine Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem ⟨⟨k, p, h⟩, t⟩ ⟨v, d, ?_⟩)
  simp only [LinearMap.mulRight_apply, word, f, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  rw [mul_comm _ v, mul_assoc]; congr 2
  · simpa using! Finset.prod_comm
  · rw [Fintype.prod_eq_single k] <;> simp +contextual

end Arakelov.Eigen
