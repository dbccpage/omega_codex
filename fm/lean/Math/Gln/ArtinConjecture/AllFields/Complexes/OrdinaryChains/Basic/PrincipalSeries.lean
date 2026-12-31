import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BaseChange
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology
namespace ArtinAllFields.Cx.BorelIwasawa
open Ch Ind Lc
variable {p N n : ℕ} {K R R' W : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] (X : Side p K)
  {S S' : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem coef_enlarge {U : Subgroup (GA K N)} {π : Submodule R (GA K N → W)} (le : S ⊆ S') (hU : IsLevelSubgroup p U) :
    coef S U π = coef S' U ((coef S U π).map (LinearMap.funLeft R W (part S'))) := by
  have i : S' ∩ S = S := Set.inter_eq_right.2 le
  have j : S'ᶜ ∩ Sᶜ = S'ᶜ := Set.inter_eq_left.2 (Set.compl_subset_compl.2 le)
  refine le_antisymm (fun f h => ?_) fun f ⟨a, b, sm, C, c, z⟩ => ?_
  · have ⟨_, b, sm, C, c, z⟩ := h
    exact ⟨fun x => ⟨_, coef_left h x, rfl⟩, fun u m => by simpa only [part_part, Set.inter_comm Sᶜ, j] using b _ (hU.part S'ᶜ u m), sm,
      _, c.image (continuous_part S'ᶜ), fun a n => z a fun m => n ⟨_, m, by rw [part_part, j]⟩⟩
  choose F m e using a
  replace e (x a) : f (x * part S' a) = F x (part S' a) := (congrFun (e x) a).symm
  refine ⟨fun x => ?_, fun u k a => ?_, sm, ?_⟩
  · convert (m x).1 1 using 2 with a
    simpa [part_part, i] using e x (part S a)
  · rw [← part_mul_compl S' (part Sᶜ u), ← mul_assoc, b _ (hU.part _ u k), e, show f a = F a 1 by simpa using e a 1]
    simpa [part_part, Set.inter_comm] using (m a).2.1 _ (hU.part S' u k) 1
  choose D d zD using fun x => (m x).2.2.2
  obtain ⟨T, -, cov⟩ := c.elim_nhds_subcover _ fun x _ =>
    (lc_of_smooth (f := fun x a => f (x * a)) (sm.mono fun x h y => by simp only [mul_assoc, h])).eventually_eq x
  refine ⟨_, (T.isCompact_biUnion fun x _ => d x).mul c, fun a => not_imp_comm.1 fun n => ?_⟩
  have k := not_imp_comm.1 (z a) n
  obtain ⟨x, mx, h⟩ := Set.mem_iUnion₂.1 (cov k)
  have : f (part S'ᶜ a * part S'ᶜᶜ a) = f (x * _) := congrFun h _
  rw [part_mul_compl, compl_compl, e] at this
  exact ⟨_, Set.mem_iUnion₂.2 ⟨x, mx, not_imp_comm.1 (zD x _) (this ▸ n)⟩, _, k,
    by simpa only [part_part, j, Set.inter_comm S'] using part_mul_compl S' (part Sᶜ a)⟩

theorem isTri_one {h : GA K 1} {x} : X.IsTri h (fun _ => x) ↔ X.cls h = x := by
  refine ⟨fun k => by simp [cls_tri X k], ?_⟩
  obtain ⟨t, k⟩ : ∃ t, X.IsTri h t := ⟨_, isTri_tor X ⟨h, fun i j (l : j < i) => by omega⟩⟩
  rintro rfl
  rwa [show (fun _ => X.cls h) = t from funext (by simp [cls_tri X k])]

theorem isTri_snoc (w) {m : GA K n × GA K 1} {t x} : X.IsTri (rad true w * levi m) (Fin.snoc t x) ↔ X.IsTri m.1 t ∧ X.cls m.2 = x := by
  rw [← isTri_one]
  simp [Side.IsTri, nat_diag, val_diag, Fin.forall_fin_succ' (n := n), Matrix.mul_apply, Fin.sum_univ_castSucc, diagonal_apply,
    fun i : Fin n => (Fin.castSucc_ne_last i).symm]

variable [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']

theorem wt_apply (t) : X.wt S δ t = ∏ i, (δ i (part S (t i)) * eps p X.P R (part S (t i)) ^ i.1 * eps p X.Pᶜ R (part S (t i)) ^ i.rev.1)⁻¹ :=
  MonoidHom.finsetProd_apply ..

theorem wt_snoc (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (t x) : X.wt S δ (Fin.snoc t x) =
    eps p X.P R (part S (∏ i, t i)) * X.wt S (fun i => eps p .univ R * δ i.castSucc) t * (δ (.last n) * eps p X.P R ^ n)⁻¹ (part S x) := by
  have e (x) : eps p .univ R x = eps p X.P R x * eps p X.Pᶜ R x := by simp only [eps, MonoidHom.comp_apply, ← map_mul, part_mul_compl, part_univ]
  rw [wt_apply, wt_apply, Fin.prod_univ_castSucc, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => Additive.ofMul.injective ?_) (by simp)
  simp only [Fin.snoc_castSucc, Fin.rev_castSucc, Fin.val_succ, Fin.val_castSucc, pow_succ, MonoidHom.mul_apply, e, ofMul_mul, ofMul_inv]
  abel

theorem principalSeries_succ_eq_ind (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) :
    X.principalSeriesAt W S δ = X.ind S (X.principalSeriesAt W S fun i => eps p .univ R * δ i.castSucc) (δ (.last n)) := by
  ext f
  have ws := wt_snoc X (S := S) δ
  generalize (fun i : Fin n => eps p .univ R * δ i.castSucc) = δ' at ws
  have low (a) : (fun g => (eps p X.P R (X.cls g)⁻¹ : R) • f (a * part S (levi (g, 1)))) ∈ X.principalSeriesAt W S δ' ↔ ∀ b t, X.IsTri b t → ∀ g,
      f (a * part S (levi (g, 1)) * part S (levi (b, 1))) = (eps p X.P R (part S (∏ i, t i)) * X.wt S δ' t) • f (a * part S (levi (g, 1))) := by
    refine forall₄_congr fun b t h g => ?_
    have : part S (levi (g * part S b, 1)) = part S (levi (g, 1)) * part S (levi (b, 1)) := by
      simp only [part_levi, ← map_mul levi]; simp [part_part]
    simp only [← Units.smul_def, this, ← mul_assoc, map_inv, inv_smul_eq_iff, smul_smul, map_mul, cls_part, cls_tri X h]
    rw [mul_assoc (eps p X.P R (X.cls g)), mul_inv_cancel_comm]
  constructor
  · intro h a
    have k (w b g t) (i : X.IsTri b t) := h _ _ ((isTri_snoc X w (m := (b, g))).2 ⟨i, rfl⟩)
    have one : X.IsTri (1 : GA K n) 1 := by simp [Side.IsTri]
    simp only [ws] at k
    exact ⟨fun w => by simpa [Prod.mk_one_one] using k w 1 1 1 one a, fun g => by simpa using k 0 1 g 1 one a,
      (low a).2 fun b t i g => by simpa [Units.smul_def] using k 0 b 1 t i _⟩
  intro h b t i a
  obtain ⟨w, m, rfl⟩ := (exists_rad_levi_iff true).2 fun j => ((isTri_iff X).1 i).1 (Fin.castSucc_lt_last j)
  induction t using Fin.snocCases with | _ t x
  obtain ⟨j, rfl⟩ := (isTri_snoc X w).1 i
  have k (a) := (low a).1 (h a).2.2 _ _ j 1
  simp only [Prod.mk_one_one, map_one, mul_one] at k
  rw [show levi m = levi (1, m.2) * levi (m.1, 1) by simp [← map_mul], map_mul, map_mul, ← mul_assoc, ← mul_assoc, k, (h _).2.1, (h _).1, ws]
  exact smul_smul (M := Rˣ) _ _ _

theorem twist_mem {χ : (Af K)ˣ →* Rˣ} (h : IsClassFn S χ) {f} (m : f ∈ X.ps W S (δ · * χ)) : X.twist (fun x => (χ x : R)) f ∈ X.ps W S δ := by
  rw [mem_ps] at m ⊢
  change IsInd _ fun a => χ (X.cls a) • f a
  refine ⟨fun a b => ?_, (h.smooth.comp_continuous (continuous_cls X)).comp₂ m.lc (· • ·), by simpa only [smul_ne_zero_iff_ne] using m.cpt⟩
  obtain ⟨t, i⟩ : ∃ t, X.IsTri (part S b.1) t := ⟨_, isTri_tor X ⟨_, b.2.1⟩⟩
  have e := h.unram (part S (X.cls b.1)) _ (isSUnit_cls X S (mem_stb_iff_part_mem.1 b.2).2)
  have j := isTri_part X i S
  rw [part_part, Set.inter_self] at j
  rw [cls_part, part_part, Set.inter_self, part_mul_compl, ← cls_part, cls_tri X j] at e
  simp only [m.eqv, smul_smul, chi_eq X i, map_mul, e, wt_apply, map_prod]
  rw [mul_assoc, mul_comm, ← Finset.prod_mul_distrib]
  congr 3 with i : 1
  refine Additive.ofMul.injective ?_
  simp only [MonoidHom.mul_apply, ofMul_mul, ofMul_inv]
  abel

theorem smul_mem_ps {f} (m : f ∈ X.ps R S δ) (w : W) : (f · • w) ∈ X.ps W S δ := by
  rw [mem_ps] at m ⊢
  exact ⟨fun a h => by rw [m.eqv, smul_assoc], m.lc.comp (· • w), m.cpt.imp fun _ h => ⟨h.1, fun a n => h.2 a (left_ne_zero_of_smul n)⟩⟩

theorem vanish_empty {Y : Type} : vanish R W (∅ : Set Y) = ⊤ := by ext; simp

variable [Algebra R R'] [Module R' W] [IsScalarTower R R' W] (h : IsChar p S δ) {δ' : Fin N → (Af K)ˣ →* R'ˣ}
  (e : ∀ i x, δ' i (part S x) = algebraMap R R' (δ i (part S x)))
include h e

theorem wt_change (t) : X.wt S δ' t = Units.map (algebraMap R R' : R →* R') (X.wt S δ t) := by
  obtain ⟨k, z⟩ := h.nil.map (algebraMap R R')
  rw [map_natCast] at z
  have u (x) : algebraMap ℤ_[p] R' x = algebraMap R R' (algebraMap _ _ x) := by
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k x)
    rw [sub_eq_iff_eq_add.1 e]
    simp [z]
  have a (T : Set (Pl K)) (x) : eps p T R' x = Units.map (algebraMap R R' : R →* R') (eps p T R x) := Units.ext (u _)
  have b (i x) : δ' i (part S x) = Units.map (algebraMap R R' : R →* R') (δ i (part S x)) := Units.ext (e i x)
  simp only [wt_apply, a, b, map_prod, map_inv, map_mul, map_pow]

theorem ps_change {f} : f ∈ X.ps W S δ' ↔ f ∈ X.ps W S δ :=
  and_congr_left' (forall₅_congr fun _ _ _ _ _ => by simp [wt_change X h e])

variable (W)

theorem bas_rel (Z₀ Z : Set (GA K N)) : ∃ (ι : Type) (b : ι → GA K N → R), (∀ k, b k ∈ X.ps R S δ ⊓ vanish R R Z₀) ∧
    IsBas b (X.ps R S δ ⊓ vanish R R Z₀) (vanish R R Z) ∧ IsBas b (X.ps W S δ' ⊓ vanish R' W Z₀) (vanish R' W Z) := by
  obtain ⟨ι, b, i, z, k⟩ := tower.exists_basis isClosed_stb_coe (chi_smooth X h) Z₀ Z
  exact ⟨ι, b, fun k => ⟨(mem_ps X).2 (i k), z k⟩,
    ⟨(k R).1, fun f m => ((k R).2 f ((mem_ps X).1 m.1) m.2).imp fun _ h a m => sub_eq_zero.2 (h a m)⟩,
    ⟨(k W).1, fun f m => ((k W).2 f ((mem_ps X).1 ((ps_change X h e).1 m.1)) m.2).imp fun _ h a m => sub_eq_zero.2 (h a m)⟩⟩

theorem bas_sys (Z : Set (GA K N)) : ∃ (ι : Type) (b : ι → GA K N → R), (∀ k, b k ∈ X.ps R S δ) ∧
    IsBas b (X.ps R S δ) (vanish R R Z) ∧ IsBas b (X.ps W S δ') (vanish R' W Z) := by
  simpa only [vanish_empty, inf_top_eq] using bas_rel W X h e ∅ Z

theorem tensor_sys (A : Set (Pos K)) : ∃ E : W ⊗[R] (X.ord S δ A R).Ch ≃ₗ[R'] (X.ord S δ' A W).Ch,
    ∀ w s, ∀ f ∈ X.ps R S δ, E (w ⊗ₜ Sys.of _ s f) = Sys.of _ s (f · • w) :=
  exists_tensor (valid_sys X) (valid_sys X) rfl (fun _ _ _ => rfl) (fun w _ _ m => (ps_change X h e).2 (smul_mem_ps X m w))
    (fun w _ _ z a m => smul_eq_zero_of_left (z a m) w) fun _ => bas_sys W X h e _

theorem tensor_rel (A₀ A : Set (Pos K)) : ∃ E : W ⊗[R] (X.rel (X.ps R S δ) A₀ A).Ch ≃ₗ[R'] (X.rel (X.ps W S δ') A₀ A).Ch,
    ∀ w s, ∀ f ∈ (X.rel (X.ps R S δ) A₀ A).sub s, E (w ⊗ₜ Sys.of _ s f) = Sys.of _ s (f · • w) :=
  exists_tensor (valid_rel X) (valid_rel X) rfl (fun _ _ _ => rfl)
    (fun w _ _ m => ⟨(ps_change X h e).2 (smul_mem_ps X m.1 w), fun a k => smul_eq_zero_of_left (m.2 a k) w⟩)
    (fun w _ _ z a m => smul_eq_zero_of_left (z a m) w) fun _ => bas_rel W X h e _ _

end ArtinAllFields.Cx.BorelIwasawa
