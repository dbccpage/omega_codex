import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Main

noncomputable section
namespace ProPGrothendieck.SO.D
open MulAction Subgroup Topology Multiplicative Filter PadicInt AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SO.V
variable {p : ℕ} [hp : Fact p.Prime] {G M I : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [MeasureValuedCocycles.Pf G] {x : I → G}
variable (p G) in
def continuousAdditiveFormsModP : Submodule (ZMod p) (G → ZMod p) where
  carrier := {f | Continuous f ∧ ∀ a b, f (a * b) = f a + f b}
  add_mem' a b := ⟨a.1.add b.1, fun g h => by simp only [Pi.add_apply, a.2, b.2]; abel⟩
  zero_mem' := ⟨continuous_const, by simp⟩
  smul_mem' c f a := ⟨a.1.const_smul c, fun g h => by simp [a.2, mul_add]⟩
def fbH (f : continuousAdditiveFormsModP p G) : G →* Multiplicative (ZMod p) := .mk' (fun g => ofAdd (f.1 g)) f.2.2
theorem exists_mem_eval_eq_linear_form {N : Subgroup G} (c : IsClosed (N : Set G)) (φ : continuousAdditiveFormsModP p G →ₗ[ZMod p] ZMod p) (h : ∀ f : continuousAdditiveFormsModP p G, (∀ y ∈ N, f.1 y = 0) → φ f = 0) : ∃ y ∈ N, ∀ f : continuousAdditiveFormsModP p G, f.1 y = φ f := by
  classical
  obtain ⟨y, a, b⟩ := c.isCompact.inter_iInter_nonempty (fun f : continuousAdditiveFormsModP p G => {y | f.1 y = φ f}) (fun f => isClosed_eq f.2.1 continuous_const) fun J => by
    let W := AddSubgroup.toZModSubmodule p (N.map (.mk' (fun g => ofAdd fun f : J => f.1.1 g) fun a b => funext fun f => f.1.2.2 a b : G →* Multiplicative (J → ZMod p))).toAddSubgroup'
    by_contra n
    obtain ⟨l, l1, l2⟩ := W.exists_dual_map_eq_bot_of_notMem (x := fun f => φ f.1) (fun ⟨y, m, e⟩ => n ⟨y, m, Set.mem_iInter₂.2 fun f k => congrFun e ⟨f, k⟩⟩) inferInstance
    refine l1 ((LinearMap.pi_apply_eq_sum_univ l _).trans (.trans ?_ (h (∑ f : J, (l fun j => if f = j then 1 else 0) • f.1) fun y m => .trans ?_ ((LinearMap.pi_apply_eq_sum_univ l fun f => f.1.1 y).symm.trans (l2.le ⟨_, ⟨y, m, rfl⟩, rfl⟩))))) <;> simp [mul_comm]
  exact ⟨y, a, Set.mem_iInter.1 b⟩
theorem exists_generators_dual_characters [FirstCountableTopology G] (pr : ProP p G) : ∃ (I : Type) (x : I → G), Tendsto x .cofinite (𝓝 1) ∧ Dense (Subgroup.closure (Set.range x) : Set G) ∧
    ∀ a : I →₀ ZMod p, ∃ χ : G →* Multiplicative (ZMod p), Continuous χ ∧ ∀ i, (χ (x i)).toAdd = a i := by
  let b := Module.Basis.ofVectorSpace (ZMod p) (continuousAdditiveFormsModP p G)
  obtain ⟨U, hU⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose O o nO l using fun n => exists_open_normal_subset₂ (isOpen_interior (s := U n)) (mem_interior_iff_mem_nhds.2 (hU.mem n))
  let N := fun n => ⨅ k : Fin n, O k
  have oN : ∀ n, IsOpen (N n : Set G) := fun n => by rw [coe_iInf]; exact isOpen_iInter_of_finite fun k => o k
  have : ∀ i, ∃ y, (∀ f : continuousAdditiveFormsModP p G, f.1 y = b.coord i f) ∧ ∀ n, (∃ y ∈ N n, ∀ f : continuousAdditiveFormsModP p G, f.1 y = b.coord i f) → y ∈ N n := fun i => by
    have h0 := exists_mem_eval_eq_linear_form (isClosed_of_isOpen _ (oN 0)) (b.coord i) fun f q => by rw [show f = 0 from Subtype.ext (funext fun y => q y (by simp [N])), map_zero]
    have cl : ∀ n, IsClosed {y ∈ N n | ∀ f : continuousAdditiveFormsModP p G, f.1 y = b.coord i f} := fun n => (isClosed_of_isOpen _ (oN n)).inter (by
      change IsClosed {y | _}; rw [Set.setOf_forall]; exact isClosed_iInter fun f => isClosed_eq f.2.1 continuous_const)
    have : Nonempty {n // ∃ y ∈ N n, ∀ f : continuousAdditiveFormsModP p G, f.1 y = b.coord i f} := ⟨⟨0, h0⟩⟩
    obtain ⟨y, q⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun n : {n // ∃ y ∈ N n, ∀ f : continuousAdditiveFormsModP p G, f.1 y = b.coord i f} => {y ∈ N n | ∀ f : continuousAdditiveFormsModP p G, f.1 y = b.coord i f})
      (directed_of_isDirected_le fun a c h y m => ⟨mem_iInf.2 fun k => mem_iInf.1 m.1 (k.castLE h), m.2⟩) (·.2) (fun n => (cl n).isCompact) fun n => cl n
    exact ⟨y, (Set.mem_iInter.1 q ⟨0, h0⟩).2, fun n m => (Set.mem_iInter.1 q ⟨n, m⟩).1⟩
  choose x e m using this
  refine ⟨_, x, hU.1.tendsto_right_iff.2 fun n _ => ?_, by_contra fun d => ?_, fun a => ⟨fbH (b.repr.symm a), (b.repr.symm a).2.1, fun i => (e i _).trans (by simp)⟩⟩
  · have := (N (n + 1)).quotient_finite_of_isOpen (oN _)
    have : Finite {f : continuousAdditiveFormsModP p G // ∀ y ∈ N (n + 1), f.1 y = 0} := .of_injective (fun f (q : G ⧸ N (n + 1)) => f.1.1 q.out) fun f g h => Subtype.ext (Subtype.ext (funext fun y => by
      obtain ⟨k, r⟩ := QuotientGroup.mk_out_eq_mul (N (n + 1)) y
      simpa [r, f.1.2.2, g.1.2.2, f.2 _ k.2, g.2 _ k.2] using congrFun h y))
    exact (eventually_all.2 fun f : {f : continuousAdditiveFormsModP p G // ∀ y ∈ N (n + 1), f.1 y = 0} => (b.repr f.1).support.eventually_cofinite_notMem).mono fun i q =>
      interior_subset (l n (mem_iInf.1 (m i _ (exists_mem_eval_eq_linear_form (isClosed_of_isOpen _ (oN _)) _ fun f r => Finsupp.notMem_support_iff.1 (q ⟨f, r⟩))) (Fin.last n)))
  obtain ⟨χ, c, u, k⟩ := exists_character_of_not_dense pr d
  obtain ⟨g, r⟩ := u (ofAdd 1)
  have := b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => (e i ⟨fun g => (χ g).toAdd, c, χ.map_mul⟩).symm.trans (k (Subgroup.subset_closure ⟨i, rfl⟩)))
  exact one_ne_zero ((congrArg toAdd r).symm.trans (congrFun (congrArg Subtype.val this) g))
theorem eventually_cofinite_eq_of_isLocallyConstant (tx : Tendsto x .cofinite (𝓝 1)) {A : Type} {f : G → A} (l : IsLocallyConstant f) : ∀ᶠ i in .cofinite, f (x i) = f 1 := tx.eventually (l.eventually_eq 1)
theorem exists_locallyConstant_hom_comp_eq (tx : Tendsto x .cofinite (𝓝 1)) (hx : ∀ a : I →₀ ZMod p, ∃ χ : G →* Multiplicative (ZMod p), Continuous χ ∧ ∀ i, (χ (x i)).toAdd = a i) (h : H2 p G) (P : Type) (_ : Group P) (_ : Finite P) (pg : IsPGroup p P) (α : I → P)
    (a1 : ∀ᶠ i in .cofinite, α i = 1) : ∃ t : G →* P, IsLocallyConstant t ∧ t ∘ x = α := by
  induction' e : Nat.card P using Nat.strong_induction_on with N ih generalizing P
  cases subsingleton_or_nontrivial P
  · exact ⟨1, .const 1, Subsingleton.elim _ _⟩
  have := pg.center_nontrivial
  obtain ⟨z, oz⟩ := exists_prime_orderOf_dvd_card' (G := center P) p ((pg.to_subgroup _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  let ι : Multiplicative (ZMod p) →* P := (center P).subtype.comp ((zpowers z).subtype.comp (mulEquivOfPrimeCardEq (p := p) (by simp) ((Nat.card_zpowers z).trans oz)).toMonoidHom)
  have i1 : Function.Injective ι := Subtype.val_injective.comp (Subtype.val_injective.comp (MulEquiv.injective _))
  have i2 : ∀ a b, b * ι a = ι a * b := fun a => mem_center_iff.1 (Subtype.property _)
  clear_value ι
  have : ι.range.Normal := ⟨by rintro _ ⟨a, rfl⟩ b; exact ⟨a, by rw [i2, mul_inv_cancel_right]⟩⟩
  obtain ⟨t, lt, et⟩ := ih _ (by
    rw [← e, card_eq_card_quotient_mul_card_subgroup ι.range]
    exact (Nat.lt_mul_iff_one_lt_right Nat.card_pos).2 ((one_lt_card_iff_ne_bot _).2 fun o => one_ne_zero (ofAdd.injective (i1 ((mem_bot.1 (o.le ⟨ofAdd 1, rfl⟩)).trans ι.map_one.symm))))) (P ⧸ ι.range) inferInstance inferInstance (pg.to_quotient _) (fun i => α i) (a1.mono fun i o => by rw [o]; rfl) rfl
  have q : ∀ a b : P, (a : P ⧸ ι.range) = b → ∃ r : ZMod p, b = a * ι (ofAdd r) := fun a b o => (QuotientGroup.eq.1 o).elim fun r e => ⟨r.toAdd, by simp [e]⟩
  choose c hc using fun a b : P ⧸ ι.range => q (a * b).out (a.out * b.out) (by simp)
  obtain ⟨u, du⟩ := h (fun g k => c (t g) (t k)) ⟨(lt.comp_continuous continuous_fst).comp₂ (lt.comp_continuous continuous_snd) c, fun g k l => ofAdd.injective (i1 (mul_left_cancel (a := (t g * t k * t l).out) (by
      simp only [map_mul, ofAdd_add, MonoidHom.one_apply, Module.End.one_apply]
      rw [← mul_assoc _ (ι (ofAdd (c (_ * _) _))), ← hc, mul_assoc (t g * t k).out, i2 _ (t l).out, ← mul_assoc (t g * t k).out, ← hc, i2 _ (ι _), ← mul_assoc, mul_assoc (t g), ← hc, mul_assoc, ← hc, mul_assoc])))⟩
  obtain ⟨lu, cu⟩ := isCoboundaryOn_top_iff.1 du
  choose r hr using fun i => q ((t (x i)).out * ι (ofAdd (-u (x i)))) (α i) (by rw [QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.2 ⟨_, rfl⟩)]; exact (Quotient.out_eq _).trans (congrFun et i))
  have o1 : (t 1).out * ι (ofAdd (-u 1)) = 1 := by
    have := hc (t 1) (t 1)
    rw [← map_mul, mul_one, mul_right_inj, show c (t 1) (t 1) = u 1 by simpa using cu 1 1] at this
    rw [this, ← map_mul]; simp
  obtain ⟨χ, cχ, eχ⟩ := hx (.ofSupportFinite r ((a1.and ((eventually_cofinite_eq_of_isLocallyConstant tx lt).and (eventually_cofinite_eq_of_isLocallyConstant tx lu))).mono (q := (r · = 0)) fun i o => by
    have := hr i
    rw [o.1, o.2.1, o.2.2, o1, one_mul] at this
    exact i1 (this.symm.trans ι.map_one.symm)))
  replace eχ : ∀ i, (χ (x i)).toAdd = r i := eχ
  let T : G →* P := .mk' (fun g => (t g).out * ι (ofAdd (-u g) * χ g)) fun g k => by
    rw [mul_assoc, ← mul_assoc (ι _), ← i2 _ (t k).out, mul_assoc, ← mul_assoc, hc, mul_assoc, ← map_mul ι, ← map_mul ι, map_mul t, show c (t g) (t k) = u g + u k - u (g * k) from cu g k]
    congr 2; exact toAdd.injective (by simp; abel)
  refine ⟨T, (lt.comp Quotient.out).mul (lu.comp₂ ((IsLocallyConstant.iff_continuous χ).2 cχ) fun a b => ι (ofAdd (-a) * b)), funext fun i => ?_⟩
  · rw [hr, ← eχ, mul_assoc, ← map_mul]; rfl
theorem basisTendingToOne_holds : BasisTendingToOne := by
  intro p hp G _ _ _ _ pr h2
  obtain ⟨I, x, tx, dx, hx⟩ := exists_generators_dual_characters pr
  have z1 : ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ G M), IsSmoothPrimaryTorsion p ρ → ∀ a : I →₀ M, ∃ d, Z1 ⊤ ρ d ∧ d ∘ x = a := fun M _ ρ sh a => by
    have fa := a.finite_range
    obtain ⟨O, o, nO, l⟩ := exists_open_normal_subset₂ (fa.isOpen_biInter fun m _ => (sh m).1) (by simp)
    have := O.quotient_finite_of_isOpen o
    have := QuotientGroup.discreteTopology o
    have pg := IsPGroup.iff_card.2 (pr O o nO)
    let N := Submodule.span ℤ (⋃ i, Set.range (ρ · (a i)))
    have : Module.Finite ℤ N := .span_of_finite _ (by simpa using fa.biUnion fun m _ => (sh.lc continuous_id (.const m)).range_finite)
    have tn : ∀ m : N, ∃ k, p ^ k • m = 0 := fun m => (sh m).2.imp fun k e => Subtype.ext e
    have : Finite N := Module.finite_of_fg_torsion N fun m => (tn m).elim fun k e => ⟨⟨(p ^ k : ℕ), mem_nonZeroDivisors_of_ne_zero (by simp [hp.1.ne_zero])⟩, (natCast_zsmul m _).trans e⟩
    let τ := ρ.subrepresentation N fun g => Submodule.span_le.2 (by rintro _ ⟨_, ⟨i, rfl⟩, k, rfl⟩; exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, g * k, by simp⟩)
    let φ₀ : G →* MulAut (Multiplicative N) := .mk' (fun g => AddEquiv.toMultiplicative (LinearMap.GeneralLinearGroup.toLinearEquiv (τ.toHomUnits g)).toAddEquiv) fun g k => MulEquiv.ext fun m => LinearMap.congr_fun (map_mul τ g k) m
    let φ := QuotientGroup.lift O φ₀ fun g m => MulEquiv.ext fun y => Subtype.ext ((Submodule.span_le (p := LinearMap.eqLocus (ρ g) .id)).2 (by
      rintro _ ⟨_, ⟨i, rfl⟩, k, rfl⟩
      have : ρ (k⁻¹ * g * k) (a i) = a i := Set.mem_iInter₂.1 (l (nO.conj_mem' g m k)) _ ⟨i, rfl⟩
      change ρ g (ρ k _) = ρ k _
      conv_rhs => rw [← this]
      simp) y.2)
    have : Finite (Multiplicative N ⋊[φ] (G ⧸ O)) := .of_equiv _ SemidirectProduct.equivProd.symm
    obtain ⟨t, lt, e⟩ := (exists_locallyConstant_hom_comp_eq tx hx h2 (Multiplicative N ⋊[φ] (G ⧸ O)) _ this (fun y => by
      obtain ⟨j, hj⟩ := pg y.right
      obtain ⟨m, hm⟩ := SemidirectProduct.range_inl_eq_ker_rightHom.ge (show y ^ p ^ j ∈ _ from (map_pow SemidirectProduct.rightHom y _).trans hj)
      exact (tn m.toAdd).elim fun k e => ⟨j + k, by rw [pow_add, pow_mul, ← hm, ← map_pow, show m ^ p ^ k = 1 from e, map_one]⟩) fun i => ⟨ofAdd ⟨a i, Submodule.subset_span ⟨_, ⟨i, rfl⟩, 1, by simp⟩⟩, x i⟩) ((a.support.eventually_cofinite_notMem.and (tx.eventually (o.mem_nhds (one_mem O)))).mono fun i q => SemidirectProduct.ext (Subtype.ext (Finsupp.notMem_support_iff.1 q.1)) ((QuotientGroup.eq_one_iff _).2 q.2))
    have r : SemidirectProduct.rightHom.comp t = QuotientGroup.mk' O := hom_ext_of_dense_closure dx (lt.comp (·.right)) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (by rintro _ ⟨i, rfl⟩; exact congrArg (·.right) (congrFun e i))
    refine ⟨fun g => (t g).left.toAdd.1, z1_top.2 ⟨lt.comp (·.left.toAdd.1), fun g k => ?_⟩, funext fun i => congrArg (·.left.toAdd.1) (congrFun e i)⟩
    rw [map_mul, SemidirectProduct.mul_left, show (t g).right = g from DFunLike.congr_fun r g]; rfl
  refine ⟨I, x, tx, dx, fun M _ ρ sh => ⟨z1 M ρ sh, fun c z => ?_⟩⟩
  have lZ : IsLocallyConstant (fun g y : G => c g (g⁻¹ * y)).uncurry := z.1.comp_continuous (continuous_fst.prodMk (continuous_fst.inv.mul continuous_snd))
  have dZ : ∀ g k y, cu lZ g y + ρ g (cu lZ k (g⁻¹ • y)) = cu lZ (g * k) y + c g k := fun g k y => by
    change c g _ + ρ g (c k (k⁻¹ * (g⁻¹ * y))) = c _ _ + _
    simpa [add_comm, mul_assoc] using z.2 g k (k⁻¹ * (g⁻¹ * y))
  obtain ⟨d, hd, e⟩ := z1 _ _ (sh.fn (S := G)) (.ofSupportFinite (fun i => cu lZ (x i) - cu lZ 1) ((eventually_cofinite_eq_of_isLocallyConstant tx (isLocallyConstant_curry₃ lZ)).mono (q := fun i => cu lZ (x i) - cu lZ 1 = 0) fun i => sub_eq_zero.2))
  obtain ⟨ld, cd⟩ := z1_top.1 hd
  have := isCoboundaryOn_unique_of_dense (ρ := dq G ρ) (c := 0) (u := (cs G M).mkQ ∘ cu lZ) (v := (cs G M).mkQ ∘ d) (s := Set.range x) dx (isCoboundaryOn_top_iff.2 ⟨(isLocallyConstant_curry₃ lZ).comp _, fun g k => (sub_eq_zero.2 ((mkQ_eq_iff_exists_add_const (f := cu lZ g + fn G ρ g (cu lZ k))).2 ⟨_, dZ g k⟩)).symm⟩)
    (isCoboundaryOn_top_iff.2 ⟨ld.comp _, fun g k => (sub_eq_zero.2 (congrArg (cs G M).mkQ (cd g k)).symm).symm⟩) (by rintro _ ⟨i, rfl⟩; exact mkQ_eq_iff_exists_add_const.2 ⟨c 1 1, fun y => (eq_add_of_sub_eq (DFunLike.congr_fun (congrFun e i) y).symm).trans (congrArg _ (show c 1 (1⁻¹ * y) = _ by simpa using z.2 1 1 y))⟩)
  choose u hu using fun g => mkQ_eq_iff_exists_add_const.1 (congrFun this g)
  refine ⟨u, isCoboundaryOn_top_iff.2 ⟨?_, fun g k => ?_⟩⟩
  · convert ((isLocallyConstant_curry₃ lZ).sub ld).comp (· 1) using 1
    exact funext fun g => eq_sub_of_add_eq' (hu g 1).symm
  · have := dZ g k 1
    rw [hu, hu, hu, show d (g * k) 1 = d g 1 + ρ g (d k (g⁻¹ • 1)) from DFunLike.congr_fun (cd g k) 1, map_add] at this
    linear_combination (norm := abel) -this
end ProPGrothendieck.SO.D
