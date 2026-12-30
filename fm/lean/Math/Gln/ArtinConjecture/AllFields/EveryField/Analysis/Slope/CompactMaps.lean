import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.EF.An.SmallSlope
open CategoryTheory Limits Sh Topology Filter
variable {R G H α : Type} [CommRing R] [Group G] [Group H] {c r r' : ℕ}

section
variable {W W' W₁ W₂ : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {κ κ' : W →ₗ[R] W'}

def HasRankLeModulo (c r : ℕ) (κ : W →ₗ[R] W') : Prop := ∃ (s : W →ₗ[R] Fin r → R) (t : _ →ₗ[R] W') (e : W →ₗ[R] W'), κ = t ∘ₗ s + c • e

theorem HasRankLeModulo.of [Fintype α] (b : Module.Basis α R W₁) (n : Fintype.card α = r) (s : W →ₗ[R] W₁) (t : W₁ →ₗ[R] W') (e : W →ₗ[R] W') (h : κ = t ∘ₗ s + c • e) : HasRankLeModulo c r κ :=
  have E := (b.reindex (Fintype.equivFinOfCardEq n)).equivFun
  ⟨E.toLinearMap ∘ₗ s, t ∘ₗ E.symm.toLinearMap, e, by ext; simp [h]⟩

theorem HasRankLeModulo.pi [Fintype α] (κ : (α → R) →ₗ[R] W) : HasRankLeModulo c (Fintype.card α) κ := .of (Pi.basisFun R α) rfl .id κ 0 (by simp)

theorem HasRankLeModulo.add : HasRankLeModulo c r κ → HasRankLeModulo c r' κ' → HasRankLeModulo c (r + r') (κ + κ') := fun ⟨s, t, e, h⟩ ⟨s', t', e', h'⟩ =>
  .of ((Pi.basisFun R (Fin r)).prod (Pi.basisFun R (Fin r'))) (by simp) (s.prod s') (t.coprod t') (e + e') (by simp [h, h']; abel)

theorem HasRankLeModulo.comp (h : HasRankLeModulo c r κ) (f : W₁ →ₗ[R] W) (g : W' →ₗ[R] W₂) : HasRankLeModulo c r (g ∘ₗ κ ∘ₗ f) :=
  have ⟨s, t, e, h⟩ := h
  ⟨s ∘ₗ f, g ∘ₗ t, g ∘ₗ e ∘ₗ f, by ext; simp [h]⟩

theorem HasRankLeModulo.sum {κ : α → W →ₗ[R] W'} (h : ∀ a, HasRankLeModulo c r (κ a)) (s : Finset α) : HasRankLeModulo c (s.card * r) (∑ a ∈ s, κ a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 0, 0, by rw [LinearMap.zero_comp]; simp⟩
  | cons a s _ ih => rw [Finset.card_cons, Finset.sum_cons, Nat.succ_mul, add_comm (κ a)]; exact ih.add (h a)

theorem rk_baseChange {κ : W →ₗ[R] W} (h : ∃ P : Submodule R W, P.FG ∧ ∀ f, ∃ g, κ f - c • g ∈ P) (b : α → W) :
    ∃ r, ∀ (A : Type) [CommRing A] [Algebra R A], (∃ B : Module.Basis α A (A ⊗[R] W), ∀ i, B i = 1 ⊗ₜ b i) → ∀ a : A, HasRankLeModulo c r (a • κ.baseChange A) := by
  obtain ⟨P, fg, h⟩ := h
  obtain ⟨r, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  simp only [Submodule.mem_span_range_iff_exists_fun, eq_sub_iff_add_eq] at h
  choose g s h using h
  refine ⟨r, fun A _ _ ⟨B, e⟩ a => HasRankLeModulo.comp (κ := κ.baseChange A) ?_ .id (a • .id)⟩
  refine ⟨B.constr A fun i j => algebraMap R A (s (b i) j), Fintype.linearCombination A (1 ⊗ₜ v ·), B.constr A fun i => 1 ⊗ₜ g (b i), B.ext fun i => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, B.constr_basis]
  simp [e, ← h, Fintype.linearCombination_apply, TensorProduct.tmul_add, TensorProduct.tmul_sum]

variable [Fintype α] {M : α → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]

theorem multi_mod (μ : MultilinearMap R M W) (a e : ∀ u, M u) : ∃ E, (μ fun u => a u + c • e u) = μ a + c • E := by
  suffices (μ fun u => a u + c • e u) - μ a ∈ (c • .id : W →ₗ[R] W).range from this.imp fun E h => sub_eq_iff_eq_add'.1 h.symm
  have key (x u y) (h : x u = c • y) : μ x ∈ (c • .id : W →ₗ[R] W).range :=
    ⟨μ.toLinearMap x u y, (map_nsmul (μ.toLinearMap x u) c y).symm.trans (by simp [← h])⟩
  rw [show (fun u => a u + c • e u) = c • e + a from add_comm a (c • e), μ.map_add_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), Finset.piecewise_empty, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun s h => (Finset.nonempty_of_ne_empty (Finset.ne_of_mem_erase h)).elim fun u m => key _ u (e u) (Finset.piecewise_eq_of_mem _ _ _ m)

theorem HasRankLeModulo.tensor {k : ∀ a, M a →ₗ[R] M a} {r : α → ℕ} (h : ∀ a, HasRankLeModulo c (r a) (k a)) : HasRankLeModulo c (∏ a, r a) (PiTensorProduct.map k) := by
  choose s t e h using h
  obtain ⟨E, l⟩ := multi_mod (c := c) (PiTensorProduct.mapMultilinear R M M) (fun a => t a ∘ₗ s a) e
  refine .of (Basis.piTensorProduct fun a => Pi.basisFun R (Fin (r a))) (by simp) (PiTensorProduct.map s) (PiTensorProduct.map t) E ?_
  rw [← PiTensorProduct.map_comp, funext h]; exact l

theorem tensor_mod {k : ∀ a, M a →ₗ[R] M a} (h : ∀ a w, ∃ y, k a w = w + c • y) (w) : ∃ y, PiTensorProduct.map k w = w + c • y := by
  choose y h using h
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    obtain ⟨E, l⟩ := multi_mod (c := c) (PiTensorProduct.tprod R) m fun a => y a (m a)
    exact ⟨r • E, by simp [h, l, smul_comm r c]⟩
  | add _ _ a b => obtain ⟨a, e⟩ := a; obtain ⟨b, e'⟩ := b; exact ⟨a + b, by rw [map_add, e, e']; exact (add_add_add_comm ..).trans (congrArg _ (nsmul_add a b c).symm)⟩
end

theorem exists_prod (W W' : Rep.{0} R H) : ∃ e : ↥(W ⊞ W') ≃ₗ[R] W × W', ∀ g x, e ((W ⊞ W').ρ g x) = (W.ρ g (e x).1, W'.ρ g (e x).2) := by
  have ap {A B C : Rep.{0} R H} {f : A ⟶ B} {g : B ⟶ C} {k} (h : f ≫ g = k) (x) : g.hom (f.hom x) = k.hom x := congr(($h).hom x)
  refine ⟨⟨.prod (biprod.fst : W ⊞ W' ⟶ _).hom.toLinearMap (biprod.snd : W ⊞ W' ⟶ _).hom.toLinearMap, fun x => (biprod.inl : _ ⟶ W ⊞ W').hom x.1 + (biprod.inr : _ ⟶ W ⊞ W').hom x.2,
    fun x => congrArg (·.hom x) (biprod.total (X := W) (Y := W')), fun x => Prod.ext ?_ ?_⟩, fun g x => Prod.ext (Rep.hom_comm_apply _ g x) (Rep.hom_comm_apply _ g x)⟩
  · exact (map_add (biprod.fst : W ⊞ W' ⟶ _).hom _ _).trans (by rw [ap biprod.inl_fst, ap biprod.inr_fst]; exact add_zero _)
  · exact (map_add (biprod.snd : W ⊞ W' ⟶ _).hom _ _).trans (by rw [ap biprod.inl_snd, ap biprod.inr_snd]; exact zero_add _)

section
variable [TopologicalSpace H] (Φ : Rep.{0} R H ⥤ Rep.{0} R G) {A B : Rep.{0} R G} {t t' : A ⟶ A}

def Fac (c r : ℕ) (t : A ⟶ A) : Prop := ∃ (W W' : Rep.{0} R H) (κ : W ⟶ W'), (∀ᶠ g in 𝓝 1, W.ρ g = 1 ∧ W'.ρ g = 1) ∧ HasRankLeModulo c r κ.hom.toLinearMap ∧ ∃ f g, t = f ≫ Φ.map κ ≫ g

def IsInducedFromSmooth (c : ℕ) (P : H → Prop) (A : Rep.{0} R G) : Prop := ∃ W : Rep.{0} R H, IsSmoothRep W ∧ Module.Free R W ∧ (∀ g, P g → ∀ w, ∃ y, W.ρ g w = w + c • y) ∧ Nonempty (A ≅ Φ.obj W)

variable {Φ}

theorem Fac.comp (h : Fac Φ c r t) (a : B ⟶ A) (b : A ⟶ B) : Fac Φ c r (a ≫ t ≫ b) :=
  have ⟨_, _, κ, s, k, f, g, e⟩ := h
  ⟨_, _, κ, s, k, a ≫ f, g ≫ b, by simp [e]⟩

variable [Φ.Additive]

theorem Fac.add : Fac Φ c r t → Fac Φ c r' t' → Fac Φ c (r + r') (t + t') := by
  rintro ⟨V, W, κ, s, k, f, g, rfl⟩ ⟨V', W', κ', s', k', f', g', rfl⟩
  have o {W W' : Rep.{0} R H} {g} (a : W.ρ g = 1) (b : W'.ρ g = 1) : (W ⊞ W').ρ g = 1 :=
    have ⟨e, h⟩ := exists_prod W W'
    LinearMap.ext fun x => e.injective (by rw [h, a, b]; rfl)
  refine ⟨V ⊞ V', W ⊞ W', biprod.fst ≫ κ ≫ biprod.inl + biprod.snd ≫ κ' ≫ biprod.inr, (s.and s').mono fun _ h => ⟨o h.1.1 h.2.1, o h.1.2 h.2.2⟩,
    (k.comp (biprod.fst : V ⊞ V' ⟶ _).hom.toLinearMap (biprod.inl : _ ⟶ W ⊞ W').hom.toLinearMap).add (k'.comp (biprod.snd : V ⊞ V' ⟶ _).hom.toLinearMap (biprod.inr : _ ⟶ W ⊞ W').hom.toLinearMap),
    f ≫ Φ.map biprod.inl + f' ≫ Φ.map biprod.inr, Φ.map biprod.fst ≫ g + Φ.map biprod.snd ≫ g', ?_⟩
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← Φ.map_comp_assoc]
  simp

theorem IsInducedFromSmooth.zero {P} (h : IsZero A) : IsInducedFromSmooth Φ c P A := ⟨.trivial R H PUnit, fun _ => .of_forall fun _ => rfl, inferInstanceAs (Module.Free R PUnit), fun _ _ _ => ⟨0, rfl⟩,
  ⟨h.iso (Φ.map_isZero ((IsZero.iff_id_eq_zero _).2 rfl))⟩⟩

theorem IsInducedFromSmooth.add {P C} (E : C ≅ A ⊞ B) : IsInducedFromSmooth Φ c P A → IsInducedFromSmooth Φ c P B → IsInducedFromSmooth Φ c P C := fun ⟨W, s, _, m, ⟨i⟩⟩ ⟨W', s', _, m', ⟨i'⟩⟩ => by
  obtain ⟨e, h⟩ := exists_prod W W'
  have := preservesBinaryBiproducts_of_preservesBiproducts Φ
  refine ⟨W ⊞ W', fun x => ((s (e x).1).and (s' (e x).2)).mono fun g k => e.injective (by rw [h, k.1, k.2]), .of_equiv e.symm, fun g k x => ?_, ⟨E ≪≫ biprod.mapIso i i' ≪≫ (Φ.mapBiprod _ _).symm⟩⟩
  obtain ⟨y, a⟩ := m g k (e x).1
  obtain ⟨z, b⟩ := m' g k (e x).2
  exact ⟨e.symm (y, z), e.injective (by rw [h, a, b, map_add, map_nsmul, e.apply_symm_apply]; rfl)⟩
end

variable [TopologicalSpace G] [IsTopologicalGroup G] [Fintype α] {J : Subgroup G} {𝔅 : Set (G × J × R)} {W : Rep.{0} R J}

variable (𝔅 W) in
theorem exists_res (g : α → G) : ∃ (Q : Rep.{0} R J) (q : indSub 𝔅 W →ₗ[R] Q) (ev : α → Q →ₗ[R] W), Function.Surjective q ∧ (∀ j f, Q.ρ j (q f) = q (indRho 𝔅 W j f)) ∧
    (∀ f f', (∀ a, ∀ j ∈ J, f.1 (j * g a) = f'.1 (j * g a)) → q f = q f') ∧ ∀ a f, ev a (q f) = f.1 (g a) := by
  let v (x : G) : indSub 𝔅 W →ₗ[R] W := ⟨⟨(·.1 x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨Z, h⟩ : ∃ Z : Submodule R (indSub 𝔅 W), ∀ {f}, f ∈ Z ↔ ∀ a, ∀ j ∈ J, f.1 (j * g a) = 0 := ⟨⨅ a, ⨅ j ∈ J, (v (j * g a)).ker, by simp [v]⟩
  refine ⟨.of (Representation.quotient ((indRho 𝔅 W).comp J.subtype) Z fun x f m => h.2 fun a j k => ?_), Z.mkQ, fun a => Z.liftQ (v (g a)) fun f m => ?_,
    Z.mkQ_surjective, fun _ _ => rfl, fun f f' e => (Submodule.Quotient.eq Z).2 (h.2 fun a j k => sub_eq_zero.2 (e a j k)), fun _ _ => rfl⟩
  · simpa [mul_assoc] using h.1 m a _ (mul_mem x⁻¹.2 k)
  · simpa [v] using h.1 m a 1 (one_mem _)

theorem fac_of_sum (π : G →* G) (ct : Continuous π) (idem : ∀ g, π (π g) = π g) (fix : ∀ j ∈ J, π j = j) (cp : IsCompact (J : Set G)) (op : IsOpen (π ⁻¹' (J : Set G)))
    (h𝔅 : ∀ {b}, b ∈ 𝔅 ↔ π b.1 = b.2.1 ∧ b.2.2 = 1) (sm : ∀ᶠ g in 𝓝 1, W.ρ g = 1) (t : (ind 𝔅).obj W ⟶ (ind 𝔅).obj W) (g : α → G) (γ : R) (k : α → W →ₗ[R] W)
    (hk : ∀ a, HasRankLeModulo c r (k a)) (e : ∀ f y, (t.hom f).1 y = γ • ∑ a, k a (f.1 (y * g a))) : Fac (ind 𝔅) c (Fintype.card α * r) t := by
  obtain ⟨Q, q, ev, su, eqv, inj, hev⟩ := exists_res 𝔅 W g
  have rel (f : indSub 𝔅 W) (y b) (j : J) (h : π b = j) : W.ρ j (f.1 (y * b)) = f.1 y := by simpa using f.2.1 (b, j, 1) (h𝔅.2 ⟨h, rfl⟩) y
  have off (f : indSub 𝔅 W) {x y} (h : π x = π y) : f.1 x = f.1 y := by simpa using rel f y (y⁻¹ * x) 1 (by simp [h])
  obtain ⟨κ, rk, hκ⟩ : ∃ κ : Q →ₗ[R] W, HasRankLeModulo c (Fintype.card α * r) κ ∧ ∀ y f, κ (q (indRho 𝔅 W y f)) = (t.hom f).1 y⁻¹ :=
    ⟨_, HasRankLeModulo.sum (fun a => (hk a).comp (ev a) (γ • .id)) .univ, fun y f => by rw [e]; simp [hev, Finset.smul_sum]⟩
  have mem (f : indSub 𝔅 W) : (fun y => q (indRho 𝔅 W y⁻¹ f)) ∈ indSub 𝔅 Q := by
    obtain ⟨-, s, C, cC, z⟩ := f.2
    refine ⟨fun b m y => ?_, s.mono fun x h y => inj _ _ fun a j _ => ?_, _, (cC.image ct).mul (((cp.mul (Set.finite_range g).isCompact).image ct).mul cp).inv,
      fun y n => (inj (indRho 𝔅 W y⁻¹ f) 0 fun a j m => z (y⁻¹⁻¹ * (j * g a)) fun b l k => n (y⁻¹ * π y, 1, 1) (h𝔅.2 (by simp [idem])) ?_).trans q.map_zero⟩
    · rw [(h𝔅.1 m).2, one_smul, eqv, ← (h𝔅.1 m).1]
      exact inj _ _ fun a j _ => off f (by simp [idem, mul_assoc])
    · simp only [indRho_apply, inv_inv, mul_assoc, h]
    · exact ⟨_, ⟨_, k, rfl⟩, _, Set.inv_mem_inv.2 (Set.mul_mem_mul ⟨_, Set.mul_mem_mul m ⟨a, rfl⟩, rfl⟩ b.2.1.2), by simp [(h𝔅.1 l).1, mul_assoc]⟩
  refine ⟨Q, W, Rep.ofHom ⟨κ, fun j => LinearMap.ext (su.forall.2 fun f => ?_)⟩, .and ?_ sm, rk,
    Rep.ofHom ⟨(LinearMap.pi fun y => q ∘ₗ indRho 𝔅 W y⁻¹).codRestrict _ mem, fun x => LinearMap.ext fun f => Subtype.ext (funext fun y => inj _ _ fun _ _ _ => by simp)⟩, 𝟙 _,
    Rep.hom_ext (DFunLike.ext _ _ fun f => Subtype.ext (funext fun y => ((hκ y⁻¹ f).trans (by rw [inv_inv])).symm))⟩
  · have := hκ 1 f
    rw [map_one, Module.End.one_apply] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, eqv, hκ, this, ← rel _ j.1⁻¹ j j (fix _ j.2), inv_mul_cancel, inv_one]
  · have near : ∀ᶠ b in 𝓝 1, ∀ (f : indSub 𝔅 W) y, f.1 (y * b) = f.1 y := by
      rw [nhds_induced, eventually_comap] at sm
      filter_upwards [(ct.tendsto' 1 1 π.map_one).eventually sm, op.mem_nhds (x := 1) (by simp)] with b h m f y
      simpa [h ⟨_, m⟩ rfl] using rel f y b ⟨_, m⟩ rfl
    have (a : α) : ∀ᶠ x : J in 𝓝 1, ∀ j ∈ (J : Set G), ∀ f : indSub 𝔅 W, f.1 (x.1⁻¹ * (j * g a)) = f.1 (j * g a) := by
      refine cp.eventually_forall_of_forall_eventually fun j _ => ?_
      have : Continuous fun z : J × G => (z.2 * g a)⁻¹ * (z.1.1⁻¹ * (z.2 * g a)) := by fun_prop
      exact ((this.tendsto' (1, j) 1 (by simp [mul_assoc])).eventually near).mono fun z h f => by simpa only [mul_inv_cancel_left] using h f (z.2 * g a)
    exact (eventually_all.2 this).mono fun x h => LinearMap.ext (su.forall.2 fun f => (eqv ..).trans (inj _ _ fun a j m => h a j m f))

end ArtinAllFields.EF.An.SmallSlope
