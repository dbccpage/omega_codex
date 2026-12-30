import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.VertexForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.PrescribedProduct

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U Finset
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {U₀ U : Subgroup Y.Q} {I : Type} [Fintype I]
def FormArraySum {V : Type} (τ : Finset (Subgroup Y.Q × V)) (y : I → Subgroup Y.Q × V → ℂ_[p]) (s : I → Subgroup Y.Q → ℂ_[p]) (b : V → Finset I → ℂ_[p]) : ℂ_[p] := ∑ i, ∑ t ∈ τ, y i t * ph (s · t.1) (univ.erase i) (b t.2)
variable (G U₀) in
def FormArrayDescentCondition (C : Finset I → Prop) (B : Finset I) : Prop := ∀ U ≤ U₀, ∀ (L : RelatorLayer U) τ (g : I → _) (y : I → _) (s : I → _) (ψ : I → ContinuousCharacterPoint p U), IsVertexCommutatorSet G τ → (∀ i, IsDualBoundaryFamily G L τ (g i) (y i) (s i)) → ∏ i ∈ B, (ψ i).1 = 1 →
  ∀ ω b, ω * ∏ i, (ψ i).1 = 1 → IsTensorCocycle (ψ ·) (fun i => vl (ψ i) ∘ g i) ω b → (∀ u K, ¬ C K → b u K = 0) → FormArraySum τ (fun i => vl (ψ i) ∘ y i) (fun i => vl (ψ i) ∘ s i) b = 0
theorem generic_apply_ne_one_of_padicInt_hom_ne_one {V : Type} [Group V] [TopologicalSpace V] {l : V →* Multiplicative ℤ_[p]} (c : Continuous l) {y} (n : l y ≠ 1) : HoldsOffThinSet fun ψ : Pt p V => ψ y ≠ 1 := by
  obtain ⟨j, q⟩ := not_forall.1 (mt (PadicInt.ext_of_toZModPow (x := (l y).toAdd) (y := 0)).1 n)
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ j)
  refine Th_iff_exists_ne_zero_function.2 ⟨uc p V y - 1, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨⟨(AddChar.zmodChar _ z.pow_eq_one).toMonoidHom.comp ((AddMonoidHom.toMultiplicative (PadicInt.toZModPow j).toAddMonoidHom).comp l),
    (((SO.V.isLocallyConstant_toZModPow₇ j).comp_continuous c).comp (AddChar.zmodChar _ z.pow_eq_one)).continuous⟩, fun o => q ?_⟩, fun Ψ o => sub_ne_zero.1 o⟩
  exact ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt ((z.pow_eq_one_iff_dvd _).1 ((AddChar.zmodChar_apply z.pow_eq_one _).symm.trans (sub_eq_zero.1 o))) (ZMod.val_lt _))).trans (map_zero _).symm
theorem vertex_map_conj (cp : In Y ≤ G) {F} (h : IsVertexSubgroup G F) (q : Y.Q) : IsVertexSubgroup G (F.map (MulAut.conj q).toMonoidHom) := vertex_map_mulAut (Subgroup.le_normalizer (cp ⟨q, rfl⟩)) h
theorem exists_mem_vertex_generic_apply_ne_one (lo : Lo G U₀) {O} (h : IsOpenAbelianQuotient O U) (l : U ≤ U₀) {F} (v : IsVertexSubgroup G F) : ∃ a : O, a.1 ∈ F ∧ HoldsOffThinSet fun ψ : Pt p U => ψ (Subgroup.inclusion h.2.1 a) ≠ 1 := by
  obtain ⟨y, f, a, b⟩ := (lo.2.2 U l (Subgroup.isOpen_mono h.2.1 h.1) F v).1
  obtain ⟨j, n⟩ : ∃ j, f 0 (y j) ≠ 1 := not_forall.1 fun o => b (det_eq_zero_of_row_eq_zero 0 fun j => congrArg Multiplicative.toAdd (o j))
  have : (O.subgroupOf U).Normal := .of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  exact ⟨⟨_, (O.subgroupOf U).pow_index_mem (y j)⟩, pow_mem (a j).1 _, generic_apply_ne_one_of_padicInt_hom_ne_one (a 0).2 (y := y j ^ _) (by rw [map_pow]; exact fun o => n ((pow_eq_one_iff_left (relIndex_ne_zero_of_isOpen₃ h.1)).1 o))⟩
theorem la_eq_zero_of_zv_of_support (pn : PairingAndRestriction) (cp : In Y ≤ G) (lo : Lo G U₀) (ex : CoveringValuesExtend G U₀) {C} {B : Finset I} (H : FormArrayDescentCondition G U₀ C B) (l : U ≤ U₀) (L : RelatorLayer U) {τ} {g : I → _} {y : I → _} {s : I → _} (ad : IsVertexCommutatorSet G τ) (fm : ∀ i, IsDualBoundaryFamily G L τ (g i) (y i) (s i)) {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p U) :
    ∃ R : I → Pt p U → Prop, (∀ i, HoldsOffThinSet (R i)) ∧ ∀ ψ : I → ContinuousCharacterPoint p U, (∀ i, (ψ i).1 ∈ FiniteOrderCharacters₂ p U ∧ R i (ψ i).1) → ∏ i ∈ B, (ψ i).1 = ζ → ∀ ω b, ω * ∏ i, (ψ i).1 = 1 → IsTensorCocycle (ψ ·) (fun i => vl (ψ i) ∘ g i) ω b → (∀ u K, ¬ C K → b u K = 0) →
      FormArraySum τ (fun i => vl (ψ i) ∘ y i) (fun i => vl (ψ i) ∘ s i) b = 0 := by
  obtain ⟨O, h, hO⟩ := lb_ab L.uv.1 z
  obtain ⟨L'⟩ := fd_holds p Y O h.1
  obtain ⟨n, an, n0, pn⟩ := (pn p Y U L).2 O h L'
  have fv := fv_holds₂ (ub_of_uv (SO.C.proP_surfaceGroup Y) L.uv)
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U fv
  have := fv.1
  have := (O.subgroupOf U).quotient_finite_of_isOpen (h.1.preimage continuous_subtype_val)
  have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  have ij := Subgroup.inclusion_injective h.2.1
  have cj : Continuous (Subgroup.inclusion h.2.1) := continuous_subtype_val.subtype_mk _
  generalize ej : Subgroup.inclusion h.2.1 = j at ij cj pn
  have jv : ∀ a, (j a).1 = a.1 := fun a => ej ▸ rfl
  choose! a aF aT using fun F (v : IsVertexSubgroup G F) => ej ▸ exists_mem_vertex_generic_apply_ne_one lo h l v
  choose! κ hκ using fun (q : U) (t : Subgroup Y.Q × U) (m : t ∈ τ) => show ∃ k, j k = q * t.2 * q⁻¹ from ⟨⟨_, commutator_le_of_isOpenAbelianQuotient h (Subgroup.Normal.conj_mem inferInstance _ (ad t m).2.2 q)⟩, Subtype.ext (jv _)⟩
  obtain ⟨F, hF⟩ : ∃ F : (U ⧸ O.subgroupOf U) × Subgroup Y.Q × U → Subgroup Y.Q, ∀ r, F r = r.2.1.map (MulAut.conj r.1.out.1).toMonoidHom := ⟨_, fun _ => rfl⟩
  have vF : ∀ r ∈ univ ×ˢ τ, IsVertexSubgroup G (F r) := fun r m => hF r ▸ vertex_map_conj cp (ad _ (mem_product.1 m).2).1 _
  obtain ⟨e, he⟩ : ∃ e : _ → Subgroup Y.Q × O, ∀ r, e r = (F r, a (F r) * κ r.1.out r.2 * (a (F r))⁻¹ * (κ r.1.out r.2)⁻¹) := ⟨_, fun _ => rfl⟩
  obtain ⟨τ', sub, ad', E⟩ := ex U l O h L' ((univ ×ˢ τ).image e) (forall_mem_image.2 fun {r} m => by
    have k : (κ r.1.out r.2).1 ∈ F r := by rw [← jv, hκ _ _ (mem_product.1 m).2, hF]; exact ⟨_, (ad _ (mem_product.1 m).2).2.1, rfl⟩
    have := aF _ (vF r m)
    rw [he]; exact ⟨vF r m, mul_mem (mul_mem (mul_mem this k) (inv_mem this)) (inv_mem k), Subgroup.commutator_mem_commutator trivial trivial⟩)
  rw [ej] at E
  refine ⟨_, fun i => Th_and_of_isDomain (Th_and_of_isDomain E (fm i).2) (holdsOffThinSet_forall_finite (univ ×ˢ τ).finite_toSet fun r m => aT _ (vF r m)), fun ψ hψ e1 ω b e2 zb sb => ?_⟩
  let ψ' : I → ContinuousCharacterPoint p O := fun i => ⟨(ψ i).1.comp j, (ψ i).2.comp cj⟩
  have al := fun i => (triangular_cocycle_lemma_holds p U fv (ψ i) (hψ i).1).1
  obtain ⟨w, hw⟩ : ∃ w : I → _ → ℂ_[p], ∀ i r, w i r = n * ((ψ i).1 r.1.out * vl (ψ i) (y i r.2)) / ((ψ i).1 (j (a (F r)))⁻¹ - 1) := ⟨_, fun _ _ => rfl⟩
  have sm : ∀ i (f : _ → ℂ_[p]), ∑ t ∈ τ', (∑ r ∈ univ ×ˢ τ with e r = t, w i r) * f t = ∑ r ∈ univ ×ˢ τ, w i r * f (e r) := fun i f => by
    rw [← sum_fiberwise_of_maps_to (fun r m => sub (mem_image_of_mem e m))]
    exact sum_congr rfl fun t _ => by rw [sum_mul]; exact sum_congr rfl fun r m => by rw [(mem_filter.1 m).2]
  have nz : ∀ i, ∀ r ∈ univ ×ˢ τ, (ψ i).1 (j (a (F r)))⁻¹ - 1 ≠ 0 := fun i r m o => (hψ i).2.2 r m (by rw [map_inv, sub_eq_zero, inv_eq_one] at o; exact o)
  have k1 : ∀ t ∈ τ, ∀ θ : Pt p U, θ t.2 = 1 := fun t m θ => congrArg Units.val (Abelianization.commutator_subset_ker θ.toHomUnits (ad t m).2.2)
  choose g' y' s' f' eg ey using fun i => (((hψ i).2.1.1 (ψ' i) rfl (IsLocallyConstant.comp_continuous (g := (ψ i).1) (hψ i).1 cj)).2 _ ((hψ i).2.1.2 (ψ i).2).1 ((hψ i).2.1.2 (ψ i).2).2 fun u => al i _).2 (fun t => ∑ r ∈ univ ×ˢ τ with e r = t, w i r)
    (fun t => (algebraMap (PadicAlgCl p) ℂ_[p]).fieldRange.sum_mem fun r _ => hw i r ▸ div_mem (mul_mem (an 0) (mul_mem (al i (uc p U _)) (al i _))) (sub_mem (al i (uc p U _)) (one_mem _))) fun χ o c m => by
      rw [← pn _ τ _ (ψ i).2 _ ((fm i).1 (ψ i)).1.1 (fun t m => (ad t m).2.2) ((fm i).1 (ψ i)).2 χ o c m, sm, finsum_eq_sum_of_fintype, ← sum_product', mul_sum]
      refine sum_congr rfl fun r q => ?_
      have q' := (mem_product.1 q).2
      have t1 : χ (κ r.1.out r.2) = 1 := by rw [eq_invCharacter_of_mul_eq_one o, invCharacter_apply]; change (ψ i).1 (j _) = 1; rw [map_inv, hκ _ _ q', map_inv, map_mul, map_mul, k1 _ q', mul_one, ← map_mul]; simp
      have t2 : χ (a (F r)) = (ψ i).1 (j (a (F r)))⁻¹ := by rw [eq_invCharacter_of_mul_eq_one o, ← map_inv j]; rfl
      have c1 := (mem_Zc_iff_continuous_cocycle.1 m).2 (a (F r) * κ r.1.out r.2 * (a (F r))⁻¹ * (κ r.1.out r.2)⁻¹) (κ r.1.out r.2 * a (F r))
      rw [lb_c1, ← mul_assoc, inv_mul_cancel_right, inv_mul_cancel_right, (mem_Zc_iff_continuous_cocycle.1 m).2, (mem_Zc_iff_continuous_cocycle.1 m).2 (κ _ _), t1, t2] at c1
      rw [← hκ _ _ q', ij.extend_apply, hw, he, div_mul_eq_mul_div, div_eq_iff (nz i r q)]
      simp only [Function.comp]; linear_combination (-n * ((ψ i).1 r.1.out * vl (ψ i) (y i r.2))) * c1
  have := H O (h.2.1.trans l) L' τ' g' y' s' ψ' ad' f' (MonoidHom.ext fun u => by rw [MonoidHom.finsetProd_apply]; exact (MonoidHom.finsetProd_apply (fun i => (ψ i).1) B (j u)).symm.trans ((DFunLike.congr_fun e1 (j u)).trans ((hO _).1 (jv u ▸ u.2))))
    (ω.comp j) (b ∘ j) (MonoidHom.ext fun u => by simpa [ψ'] using DFunLike.congr_fun e2 (j u)) ⟨zb.1.comp cj, fun u v => by simp only [eg, Function.comp_apply, map_mul, zb.2]; rfl⟩ fun u => sb _
  rw [show FormArraySum τ' _ _ _ = n * Fintype.card (U ⧸ O.subgroupOf U) * FormArraySum τ (fun i => vl (ψ i) ∘ y i) (fun i => vl (ψ i) ∘ s i) b by
    rw [FormArraySum, FormArraySum, mul_sum]
    refine sum_congr rfl fun i _ => ((sum_congr rfl fun t m => by rw [Function.comp, ey i t m]).trans (sm i fun t => ph (fun x => (vl (ψ' x) ∘ s' x) t.1) (univ.erase i) ((b ∘ j) t.2))).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_product', mul_sum]
    refine sum_congr rfl fun r q => ?_
    have q' := (mem_product.1 q).2
    have sa : ∀ x, (vl (ψ x) ∘ g x) (j (a (F r))) = (vl (ψ' x) ∘ s' x) (F r) * ((ψ x).1 (j (a (F r))) - 1) := fun x => (congrFun (eg x) _).symm.trans (by
      have := ((f' x).1 (ψ' x)).1.2 _ (sub (mem_image_of_mem e q)) (a (F r)); rw [he] at this; exact this (aF _ (vF r q)))
    have o : invCharacter (ψ i).1 = ω * ∏ x ∈ univ.erase i, (ψ x).1 := (eq_invCharacter_of_mul_eq_one (by rw [mul_assoc, prod_erase_mul _ _ (mem_univ i), e2])).symm
    simp only [he, Function.comp_apply (f := b), map_mul j, map_inv j, hκ _ _ q']
    rw [vertexForm_conj_commutator zb (fun x => ((fm x).1 (ψ x)).1.1) (s := fun x => (vl (ψ x) ∘ s x) r.2.1) o (k1 _ q') (fun x => by rw [((fm x).1 (ψ x)).1.2 _ q' _ (ad _ q').2.1, k1 _ q']; simp) (fun x => mul_right_cancel₀ (sub_ne_zero.2 ((hψ x).2.2 r q)) (by
      obtain ⟨z, k⟩ := ((fm x).1 (ψ x)).1
      have c1 := (mem_Zc_iff_continuous_cocycle.1 z).2 r.1.out (r.1.out⁻¹ * j (a (F r)) * r.1.out)
      rw [k _ q' (_ * _ * _) (by obtain ⟨u, m, d⟩ := (hF r).le (aF _ (vF r q)); simpa [jv, ← d, mul_assoc] using m), ← mul_assoc, mul_inv_cancel_left, (mem_Zc_iff_continuous_cocycle.1 z).2, sa, map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one] at c1
      linear_combination c1)) sa, hw, invCharacter_apply, invCharacter_apply, map_inv _ r.1.out]
    have := nz i r q; have := lb_u (ψ i).1 r.1.out
    simp only [Function.comp]; field_simp] at this
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero n0 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
end ProPGrothendieck.SO.X
