import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.TransformImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.ClassUpToUnit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck.SecondMomentDistributions Multiplicative Module Finset PadicInt ProPGrothendieck.IR Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
attribute [local instance] tw_t2
variable {p : ℕ} [hp : Fact p.Prime]
theorem tw_z {a : ℤ_[p]} : toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
theorem tw_fg {h : ℕ} (h2 : 2 ≤ h) {B : Submodule ℤ_[p] (Fin h ⊕ Fin h → ℤ_[p])} (s : twS B) (r : 2 ≤ finrank ℤ_[p] B) {t} (m : t ∈ B) : ∃ F G, toZMod (t ⬝ᵥ F) = 0 ∧ toZMod (SurfaceGroupOuterActions.mu F G) = 0 ∧ (∃ v, toZMod (v ⬝ᵥ F) ≠ 0) ∧
    ∀ M, (∀ y ∈ M, toZMod (y ⬝ᵥ F) = 0) → p ∣ twI M B ∧ ((∀ y ∈ M, toZMod (y ⬝ᵥ G) = 0) → p * p ∣ twI M B) := by
  let ρ : (Fin h ⊕ Fin h → ℤ_[p]) →+ Fin h ⊕ Fin h → ZMod p := toZMod.toAddMonoidHom.compLeft _
  have N : ∀ u ∈ B, ∃ v ∈ B, ρ v ∉ ZMod p ∙ ρ u := fun u a => by_contra fun n => r.not_gt (Nat.lt_succ_of_le ((Submodule.finrank_mono (Submodule.le_of_le_smul_of_le_jacobson_bot (N := ℤ_[p] ∙ u) (IsNoetherian.noetherian B)
      (IsLocalRing.maximalIdeal_le_jacobson _) fun v b => by
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 (by_contra fun o => n ⟨v, b, o⟩)
    choose y hy using fun j => (tw_z (a := (v - c.val • u) j)).1 (by rw [Pi.sub_apply, map_sub, Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, sub_eq_zero]; exact (congrFun e j).symm)
    have k : v - c.val • u = p • y := funext fun j => by simpa using hy j
    rw [eq_add_of_sub_eq' k, ← Nat.cast_smul_eq_nsmul ℤ_[p] p]
    exact Submodule.add_mem_sup (nsmul_mem (Submodule.mem_span_singleton_self u) _) (Submodule.smul_mem_smul (maximalIdeal_eq_span_p.ge (Ideal.mem_span_singleton_self _))
      (tw_sat s hp.out.ne_zero (k ▸ sub_mem b (nsmul_mem a _)))))).trans ((finrank_span_le_card _).trans (by simp))))
  obtain ⟨u, a, u0, ut⟩ : ∃ u ∈ B, ρ u ≠ 0 ∧ ρ t ∈ ZMod p ∙ ρ u := by
    by_cases o : ρ t = 0
    · exact let ⟨u, a, b⟩ := N t m; ⟨u, a, fun e => b (e ▸ zero_mem _), o ▸ zero_mem _⟩
    · exact ⟨t, m, o, Submodule.mem_span_singleton_self _⟩
  obtain ⟨v, b, uv⟩ := N u a
  let e (i j : Fin h ⊕ Fin h) : ZMod p := if i = j then 1 else 0
  obtain ⟨f, g, f1, f2, g1, g2⟩ := tw_lin (LinearMap.pi (Sum.elim (fun i => -LinearMap.applyₗ (e (.inr i))) fun i => LinearMap.applyₗ (e (.inl i)))) ((injective_iff_map_eq_zero _).2 fun f o => LinearMap.ext fun y => by
    rw [f.pi_apply_eq_sum_univ]
    exact sum_eq_zero fun i _ => smul_eq_zero_of_right _ (i.rec (fun i => congrFun o (.inr i)) fun i => neg_eq_zero.1 (congrFun o (.inl i)))) (by simp; omega) u0 uv
  have L (f : Dual (ZMod p) _) : ∃ F, (∀ i, toZMod (F i) = f (e i)) ∧ ∀ y, toZMod (y ⬝ᵥ F) = f (ρ y) := by
    choose F hF using fun i => ZMod.ringHom_surjective (toZMod (p := p)) (f (e i))
    exact ⟨F, hF, fun y => by rw [f.pi_apply_eq_sum_univ, dotProduct, map_sum]; exact sum_congr rfl fun i _ => by rw [map_mul, hF]; rfl⟩
  obtain ⟨F, F1, F2⟩ := L f
  obtain ⟨G, G1, G2⟩ := L g
  have D {N : Type} [AddCommGroup N] (φ : _ →+ N) (M) (k : ∀ y ∈ M, φ y = 0) (o : ∀ n, ∃ y ∈ B, φ y = n) : Nat.card N ∣ twI M B := by
    have := AddSubgroup.relIndex_dvd_of_le_left B.toAddSubgroup (show M.toAddSubgroup ≤ φ.ker from k)
    rwa [AddSubgroup.relIndex_ker, (AddSubgroup.eq_top_iff' (B.toAddSubgroup.map φ)).2 o, AddSubgroup.card_top] at this
  have S (n : ZMod p × ZMod p) : ∃ y ∈ B, (f (ρ y), g (ρ y)) = n := ⟨((n.2 - n.1 / f (ρ v) * g (ρ v)) / g (ρ u)).val • u + (n.1 / f (ρ v)).val • v, add_mem (nsmul_mem a _) (nsmul_mem b _), by
    simp only [map_add, map_nsmul]
    simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, f1]
    ext <;> simp [f2, g1]⟩
  refine ⟨F, G, ?_⟩
  simp only [F2, G2]
  obtain ⟨c, k⟩ := Submodule.mem_span_singleton.1 ut
  refine ⟨by rw [← k, map_smul, f1, smul_zero], ?_, ⟨v, f2⟩, fun M k => ⟨by simpa using D (f.toAddMonoidHom.comp ρ) M k fun n => (S (n, 0)).imp fun y o => ⟨o.1, congrArg Prod.fst o.2⟩,
    fun l => by simpa using D ((f.prod g).toAddMonoidHom.comp ρ) M (fun y o => Prod.ext (k y o) (l y o)) S⟩⟩
  rw [g.pi_apply_eq_sum_univ, Fintype.sum_sum_type, add_comm, ← sum_add_distrib] at g2
  rw [SurfaceGroupOuterActions.mu, map_sum, ← g2]
  exact sum_congr rfl fun i _ => by simp [F1, G1, e, sub_eq_add_neg]
variable {Q : Type} [Group Q] [TopologicalSpace Q]
structure twL (U : Subgroup Q) (i : (U →* ℂ_[p]) → ℤ) (j : ℕ) where
  h : ℕ
  x : Fin h ⊕ Fin h → U
  χ : U →* SurfacePowerSeriesRing p h
  uv : IsUniversalSurfaceCharacter x χ
  π : U →* Multiplicative (Fin h ⊕ Fin h → ℤ_[p])
  ct : Continuous π
  su : ∀ t, ∃ y, (π y).toAdd = t
  bs : ∀ k, (π (x k)).toAdd = Pi.single k 1
  li : ∀ l : U →* Multiplicative ℤ_[p], Continuous l → ∀ y, (l y).toAdd = (π y).toAdd ⬝ᵥ fun k => (l (x k)).toAdd
  kr : ∀ ψ ∈ FiniteOrderCharacters₂ p U, ∃ ψ' ∈ FiniteOrderCharacters₂ p _, ψ'.comp π = ψ
  c : twW p (Fin h ⊕ Fin h) →₀ ℤ
  ch : ∀ w ∈ c.support, w.2 ∈ FiniteOrderCharacters₂ p _ ∧ twS w.1
  nz : ∀ w ∈ c.support, finrank ℤ_[p] w.1 ≤ j ∧ ∃ t ∈ w.1, twF c w.1 t ≠ 0
  eq : ∀ ψ ∈ FiniteOrderCharacters₂ p _, i (ψ.comp π) = va c ψ
variable {U U' : Subgroup Q} {i : (U →* ℂ_[p]) → ℤ} {i' : (U' →* ℂ_[p]) → ℤ} {j : ℕ}
theorem nonempty_layer_coordinates [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (fl : FlatDecomposition) (uq : TransformUniqueRankLeOrder) (hP : ProP p Q) {h x} {χ : U →* SurfacePowerSeriesRing p h} (uv : IsUniversalSurfaceCharacter x χ) (fc : IsGenericallyConstantOnFlats i) (od : HasCharacterSumOrder i j) : Nonempty (twL U i j) := by
  have u := ub_of_uv hP uv
  have := u.1
  obtain ⟨l, l1, l2, l3, -, l4⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p U h _ _ u.2.2.1 uv.2.1
  rw [Sum.elim_comp_inl_inr] at l1 l3
  let π : U →* Multiplicative (Fin h ⊕ Fin h → ℤ_[p]) := MonoidHom.pi l
  have ct : Continuous π := continuous_pi fun k => (l1 k).1
  have su : Function.Surjective π := fun t => (l2 t).imp fun _ => funext
  have cm ψ (m : ψ ∈ FiniteOrderCharacters₂ p _) : ψ.comp π ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp_continuous (g := ψ) m ct
  have kr ψ (m : ψ ∈ FiniteOrderCharacters₂ p U) := tw_ext ct m fun y e => l4 ψ.ker (isClosed_eq m.continuous continuous_const) (fun a b => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (ψ a), mul_assoc, ← map_mul, ← map_mul, ← map_mul]; simp) y (.inl (congrFun e))
  have ij : Function.Injective fun ψ : _ →* ℂ_[p] => ψ.comp π := fun _ _ => (MonoidHom.cancel_right su).1
  obtain ⟨c, c1, c2⟩ := fl p _ (fun ψ => i (ψ.comp π)) fun B s ζ z => by
    obtain ⟨a, S, s1, s2⟩ := fc (π ⁻¹' B) (fun y n => let ⟨l, a, b, c⟩ := s _ n; ⟨l.comp π, a.comp ct, b, fun y => c _⟩) _ (cm ζ z)
    exact ⟨a, S.image π, forall_mem_image.2 s1, fun ψ m e n => s2 _ (cm ψ m) (fun y => e _) fun y o => n _ (mem_image_of_mem _ o)⟩
  obtain ⟨d, d1, d2⟩ := tw_nf c1
  refine ⟨h, x, χ, uv, π, ct, su, fun k => funext fun m => ((l1 m).2 k).trans (by simp [Pi.single_apply]), l3, kr, d, fun w o => (d1 w o).1, fun w o => ⟨not_lt.1 fun n => ?_, (d1 w o).2⟩, fun ψ m => (c2 ψ m).trans (d2 ψ).symm⟩
  obtain ⟨t, m, e⟩ := (d1 w o).2
  refine e ((transform_eq_of_support (fun w o => (d1 w o).1.2) m).symm.trans (uq p _ d _ t (fun w o => (d1 w o).1.1) (d1 w o).1.2 (.inr ⟨j, od.imp fun a k n y S s => ?_, n⟩)))
  obtain ⟨y, rfl⟩ := su y
  have := k n y (S.image fun ψ => ψ.comp π) fun ψ => mem_image.trans ⟨fun ⟨φ, a, b⟩ => b ▸ ⟨cm φ ((s φ).1 a).1, MonoidHom.ext fun z => by simpa using DFunLike.congr_fun ((s φ).1 a).2 (π z)⟩, fun ⟨a, b⟩ =>
    let ⟨φ, c, e⟩ := kr ψ a; ⟨φ, (s φ).2 ⟨c, MonoidHom.ext (su.forall.2 fun z => by simpa [← e] using DFunLike.congr_fun b z)⟩, e⟩⟩
  rw [sum_image ij.injOn, card_image_of_injective _ ij] at this
  refine (congrArg (‖·‖ * _) (sum_congr rfl fun ψ m => ?_)).trans_le this
  rw [d2, ← c2 ψ ((s ψ).1 m).1]
  rfl
variable (L : twL U i j) (L' : twL U' i' j)
theorem tw_ho {l : Q → ℤ_[p]} (h : IsZeroExtendedHom U l) (y : U) : l y = (L.π y).toAdd ⬝ᵥ fun k => l (L.x k) :=
  L.li (.mk' (fun y => ofAdd (l y)) fun a b => h.2.2 _ a.2 _ b.2) (h.1.comp continuous_subtype_val) y
theorem tw_mk [IsTopologicalGroup Q] (F) : ∃ l : Q → ℤ_[p], IsZeroExtendedHom U l ∧ (fun k => l (L.x k)) = F := by
  obtain ⟨l, a, b⟩ := exists_extension_of_continuous_additive L.uv.1 (m := fun y => (L.π y).toAdd ⬝ᵥ F) (Continuous.dotProduct L.ct continuous_const) fun x y => by rw [map_mul, toAdd_mul, add_dotProduct]
  exact ⟨l, a, funext fun k => by rw [b, L.bs, single_dotProduct, one_mul]⟩
theorem tw_map (k : U' →* U) (c : Continuous k) : ∃ A : _ →ₗ[ℤ_[p]] _, ∀ y, A (L'.π y).toAdd = (L.π (k y)).toAdd := ⟨Fintype.linearCombination ℤ_[p] fun m => (L.π (k (L'.x m))).toAdd, fun y => funext fun m => by
  rw [Fintype.linearCombination_apply, Finset.sum_apply]
  exact (L'.li ((Pi.evalAddMonoidHom _ m).toMultiplicative.comp (L.π.comp k)) ((continuous_apply m).comp (L.ct.comp c)) y).symm⟩
theorem tw_st (uq : TransformUniqueRankLeOrder) {k : U' →* U} {A : _ →ₗ[ℤ_[p]] _} (a : ∀ y, A (L'.π y).toAdd = (L.π (k y)).toAdd) {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p U) {n : ℕ} (zn : ζ ^ n = 1) (e : ∀ ψ ∈ FiniteOrderCharacters₂ p U, i' (ψ.comp k) = ∑ a ∈ range n, i (ψ * ζ ^ a))
    {B} (sa : twS B) (r : ∀ w ∈ L'.c.support, finrank ℤ_[p] w.1 ≤ finrank ℤ_[p] B) {y} (m : (L.π y).toAdd ∈ B) (o : ζ y = 1) :
    n * twF L.c B (L.π y).toAdd = ∑ C ∈ twX L'.c A B (L.π y).toAdd, twI (C.map A) B * twF L'.c C (Function.invFunOn A C (L.π y).toAdd) := by
  obtain ⟨ζ, z', rfl⟩ := L.kr ζ z
  refine tw_push uq A L.ch (fun w o => ⟨(L'.ch w o).1, r w o⟩) z' (MonoidHom.ext fun t => let ⟨y, b⟩ := L.su t; by simpa [show L.π y = t from b] using DFunLike.congr_fun zn y) (fun ψ s => ?_) sa m o
  rw [← L'.eq _ (IsLocallyConstant.comp_continuous (g := ψ) s A.continuous_on_pi), show MonoidHom.comp _ L'.π = (ψ.comp L.π).comp k from MonoidHom.ext fun y => congrArg (ψ ∘ ofAdd) (a y), e _ (IsLocallyConstant.comp_continuous (g := ψ) s L.ct)]
  exact sum_congr rfl fun b _ => (congrArg i (MonoidHom.ext fun y => by simp)).trans (L.eq _ (s.mul (pow_mem_finiteOrderCharacters z' b)))
theorem tw_mem {I : Type} {c : twW p I →₀ ℤ} {B t} (h : twF c B t ≠ 0) : B ∈ c.support.image Prod.fst := let ⟨w, a, _⟩ := exists_ne_zero_of_sum_ne_zero h; mem_image.2 ⟨w, mem_filter.1 a⟩
theorem tw_act (uq : TransformUniqueRankLeOrder) {Γ : Type} [Group Γ] (a : Γ →* MulAut Q) (c : ∀ g, Continuous (a g) ∧ (∀ y, a g y ∈ U ↔ y ∈ U) ∧ ∀ ψ ∈ FiniteOrderCharacters₂ p U, ∀ ψ' : U →* ℂ_[p], (∀ y z : U, z = a g y → ψ' z = ψ y) → i ψ' = i ψ) :
    ∃ α : Γ →* End ℤ_[p] _, (∀ g (y z : U), z = a g y → α g (L.π y).toAdd = (L.π z).toAdd) ∧ ∀ g, ∀ B ∈ L.c.support.image Prod.fst, (∀ w ∈ L.c.support, finrank ℤ_[p] w.1 ≤ finrank ℤ_[p] B) →
      B.comap (α g) ∈ L.c.support.image Prod.fst ∧ ∀ t, α g t ∈ B → twF L.c (B.comap (α g)) t = twF L.c B (α g t) := by
  let k g : U →* U := ((a g).toMonoidHom.comp U.subtype).codRestrict U fun y => ((c g).2.1 y).2 y.2
  have kc g : Continuous (k g) := ((c g).1.comp continuous_subtype_val).subtype_mk _
  choose A hA using fun g => tw_map L L (k g) (kc g)
  let α : Γ →* End ℤ_[p] _ := ⟨⟨A, LinearMap.ext fun t => let ⟨y, e⟩ := L.su t; by rw [← e, hA, show k 1 y = y from Subtype.ext (by simp [k])]; rfl⟩, fun g g' => LinearMap.ext fun t => let ⟨y, e⟩ := L.su t; by
    rw [← e, End.mul_apply, hA, hA, hA, show k (g * g') y = k g (k g' y) from Subtype.ext (by simp [k])]⟩
  refine ⟨α, fun g y z e => (hA g y).trans (by rw [show k g y = z from Subtype.ext e.symm]), fun g B m r => ?_⟩
  have bj : Function.Bijective (A g) := (End.isUnit_iff _).1 ((Group.isUnit g).map α)
  obtain ⟨w, o, rfl⟩ := mem_image.1 m
  have key t (h : A g t ∈ w.1) : twF L.c (w.1.comap (A g)) t = twF L.c w.1 (A g t) := by
    obtain ⟨y, e⟩ := L.su (A g t)
    have := tw_st L L uq (hA g) (ζ := 1) (IsLocallyConstant.const 1) (n := 1) (one_pow 1) (fun ψ s => by
      simpa using ((c g).2.2 (ψ.comp (k g)) (IsLocallyConstant.comp_continuous (g := ψ) s (kc g)) ψ fun y z e => congrArg ψ (Subtype.ext e)).symm) (L.ch w o).2 r (e ▸ h) rfl
    have q := Submodule.map_comap_eq_of_surjective bj.2 w.1
    rw [e, sum_eq_single (w.1.comap (A g)), q, bj.1 (Function.invFunOn_eq ⟨t, h, rfl⟩)] at this
    · simpa using this.symm
    · intro C x n
      obtain ⟨x, x1, -, x2⟩ := mem_filter.1 x
      obtain ⟨v, x', rfl⟩ := mem_image.1 x
      refine (n ((Submodule.map_le_iff_le_comap.1 x1).antisymm fun s b => tw_sat (L.ch v x').2 x2 ?_)).elim
      obtain ⟨s', d, f⟩ := index_smul_mem₂ (M := v.1.map (A g)) (B := w.1) (t := A g s) b
      rwa [← bj.1 (f.trans (map_nsmul _ _ _).symm)]
    · exact fun n => mul_eq_zero_of_right _ (by_contra fun x => n (mem_filter.2 ⟨tw_mem x, q.le, q.ge h, by simp [q]⟩))
  obtain ⟨t, a, b⟩ := (L.nz w o).2
  obtain ⟨t, rfl⟩ := bj.2 t
  exact ⟨tw_mem ((key t a).trans_ne b), key⟩
omit L L' in
theorem tw_sub [IsTopologicalGroup Q] (o : IsOpen (U : Set Q)) {f : Q → ZMod p} (h : IsZeroExtendedHom U f) (n : f ≠ 0) : ∃ U' ≤ U, IsOpen (U' : Set Q) ∧ (∀ y, y ∈ U' ↔ y ∈ U ∧ f y = 0) ∧ ∃ ζ ∈ FiniteOrderCharacters₂ p U, ζ ≠ 1 ∧ ζ ^ p = 1 ∧ U'.subgroupOf U = ζ.ker := by
  obtain ⟨ω, w⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  let ζ : U →* ℂ_[p] := (AddChar.zmodChar p w.pow_eq_one).toMonoidHom.comp (.mk' (fun y => ofAdd (f y)) fun a b => h.2.2 _ a.2 _ b.2)
  have e y : ζ y = 1 ↔ f y = 0 := (AddChar.zmodChar_primitive_of_primitive_root p w).zmod_char_eq_one_iff p _
  have z : ζ ∈ FiniteOrderCharacters₂ p U := ((IsLocallyConstant.iff_continuous _).2 (h.1.comp continuous_subtype_val)).comp (AddChar.zmodChar p w.pow_eq_one)
  refine ⟨ζ.ker.map U.subtype, U.map_subtype_le _, o.isOpenMap_subtype_val _ (z {1}), fun y => ⟨?_, fun a => ⟨⟨y, a.1⟩, (e _).2 a.2, rfl⟩⟩, ζ, z, fun k => n (funext fun y => ?_), MonoidHom.ext fun y => ?_, Subgroup.comap_map_eq_self_of_injective U.subtype_injective _⟩
  · rintro ⟨y, a, rfl⟩
    exact ⟨y.2, (e y).1 a⟩
  · exact (em (y ∈ U)).elim (fun m => (e ⟨y, m⟩).1 (by rw [k]; rfl)) (h.2.1 y)
  · rw [MonoidHom.pow_apply]
    exact (pow_right_comm ω _ p).trans (by rw [w.pow_eq_one, one_pow]; rfl)
end ProPGrothendieck.VirtuallySolubleAction
