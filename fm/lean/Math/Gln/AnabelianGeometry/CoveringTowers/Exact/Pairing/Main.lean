import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Steps
import Gln.AnabelianGeometry.CoveringTowers.Exact.Pairing.Cup
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Multiplier
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Function Matrix

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

namespace Pairing

variable (P : Presentation p g Φ.kernel)

theorem degree_conj (hg : 0 < g) (h : Φ.LiesOver ρ) (e : Φ.group) :
    P.degree (MulAut.conjNormal e : MulAut Φ.kernel) = ρ.multiplier (Φ.proj e) := by
  obtain ⟨f, hf, hρ⟩ := h
  have hc : Continuous fun u => (f u).toAdd := continuous_toAdd.comp f.continuous
  let A (x : Fin g ⊕ Fin g → Φ.kernel) : Matrix _ _ ℤ_[p] := .of fun i k => (f (x k)).toAdd i
  have hA (x i j) : evaluate x (fun u v => (f v).toAdd i * (f u).toAdd j) =
      (A x * J (Fin g) ℤ_[p] * (A x)ᵀ) i j := by
    simp only [evaluate, map_positive f, map_negative f, ← mul_sub]
    rw [Fintype.sum_sum_type, add_comm]
    simp [A, positive, negative, initial_eq_one, handle, Matrix.mul_apply, J, Matrix.one_apply]
  let Ω := A P.gen * J (Fin g) ℤ_[p] * (A P.gen)ᵀ
  have key (e : Φ.group) : ρ.hom (Φ.proj e) * Ω * (ρ.hom (Φ.proj e))ᵀ =
      P.degree (MulAut.conjNormal e : MulAut Φ.kernel) • Ω := by
    have he : A (fun i => MulAut.conjNormal e (P.gen i)) = ρ.hom (Φ.proj e) * A P.gen :=
      Matrix.ext fun i k => congrFun (hρ e _) i
    ext i j
    have := P.evaluate_map (MulAut.conjNormal e : MulAut Φ.kernel)
      (c := fun u v => (f v).toAdd i * (f u).toAdd j)
      ⟨((continuous_apply i).comp hc).snd'.mul ((continuous_apply j).comp hc).fst', by simp,
        fun _ _ _ => by simp only [map_mul, toAdd_mul, Pi.add_apply]; ring⟩
    have := (evaluate_comp (MulAut.conjNormal e) P.gen fun u v => (f v).toAdd i * (f u).toAdd j).trans this
    simpa only [hA, he, Ω, transpose_mul, mul_assoc, Matrix.smul_apply] using this
  have unit : IsUnit (A P.gen) := mulVec_surjective_iff_isUnit.1 fun v => by
    obtain ⟨u, rfl⟩ := (Multiplicative.toAdd.surjective.comp (hf.comp P.surjective)) v
    refine ⟨exponents u, .trans ?_ (eq_sum_exponents_smul _ (hc.comp P.hom.continuous) (by simp) u).symm⟩
    ext i
    rw [Finset.sum_apply, mulVec, dotProduct_comm]
    rfl
  have : NeZero g := ⟨hg.ne'⟩
  refine smul_left_injective _ ((unit.mul ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _))).mul
    ((isUnit_transpose _).2 unit)).ne_zero ((key e).symm.trans ?_)
  exact ρ.mul_mul_transpose_eq_smul (by simp [Ω, mul_assoc])
    (Φ.proj_surjective.forall.2 fun e => ⟨_, key e⟩) _

theorem span_gen : Ideal.span (Set.range fun j => Iwasawa.of p (Layer.mk _ (P.gen j)) - 1) =
    Iwasawa.augmentationIdeal p (Layer Φ.kernel) :=
  (Iwasawa.augmentationIdeal_eq_span (P.topologicallyGenerates.range_comp _ (Layer.mk_surjective _))).symm

variable (M : Model Φ) {x y : Φ.kernel} {z : Φ.kernel → Iwasawa p (Layer Φ.kernel)}

open Classical in
def classOf (x : Φ.kernel) : M.complex.module :=
  if h : x.1 ∈ derived Φ.kernel 1 then (M.hom ⟨x, h⟩).toAdd else 0

theorem classOf_eq (hx : Layer.mk _ x = 1) :
    classOf M x = (M.hom ⟨x, Layer.mk_eq_one_iff.1 hx⟩).toAdd := by
  simp [classOf, Layer.mk_eq_one_iff.1 hx]

theorem exists_classOf (v : M.complex.module) : ∃ x, Layer.mk _ x = 1 ∧ classOf M x = v := by
  obtain ⟨x, hx⟩ := M.surjective (.ofAdd v)
  have : Layer.mk Φ.kernel ⟨x, derived_le Φ.isClosed_kernel 1 x.2⟩ = 1 := Layer.mk_eq_one_iff.2 x.2
  exact ⟨_, this, (classOf_eq M this).trans hx⟩

omit [Fact p.Prime] in
theorem mk_conjNormal (e : Φ.group) (hx : Layer.mk _ x = 1) : Layer.mk _ (MulAut.conjNormal e x) = 1 :=
  (congrArg (layerAction Φ e) hx).trans (map_one _)

theorem classOf_conjNormal (e : Φ.group) (hx : Layer.mk _ x = 1) :
    classOf M (MulAut.conjNormal e x) = M.action.rep e (classOf M x) := by
  rw [classOf_eq M hx, classOf_eq M (mk_conjNormal e hx), ← M.hom_conj]
  rfl

theorem classOf_conj (u : Φ.kernel) (hx : Layer.mk _ x = 1) :
    classOf M (u * x * u⁻¹) = Iwasawa.of p (Layer.mk _ u) • classOf M x :=
  (classOf_conjNormal M u hx).trans (M.inner u _)

theorem IsCrossed.exists_linearForm (h : IsCrossed (character p (Layer.mk _)) z) :
    ∃ f : Module.Dual (Iwasawa p (Layer Φ.kernel)) M.complex.module,
      ∀ x, Layer.mk _ x = 1 → f (classOf M x) = z x := by
  have := Profinite.compactSpace_of_isClosed (isClosed_derived_succ Φ.kernel 0)
  have : T2Space (Multiplicative M.complex.module) := inferInstanceAs (T2Space M.complex.module)
  have : T2Space (Multiplicative (Iwasawa p (Layer Φ.kernel))) := inferInstanceAs (T2Space (Iwasawa _ _))
  have hle := derived_le Φ.isClosed_kernel 1
  have hi (x) : Layer.mk _ (Subgroup.inclusion hle x) = 1 := Layer.mk_eq_one_iff.2 x.2
  let r : derived Φ.kernel 1 →ₜ* Multiplicative (Iwasawa p (Layer Φ.kernel)) :=
    ⟨.mk' (fun x => .ofAdd (z (Subgroup.inclusion hle x))) fun x y => by simp [h.mul, hi],
      continuous_ofAdd.comp (h.continuous.comp (continuous_inclusion hle))⟩
  obtain ⟨m, hm⟩ : ∃ m : _ →ₜ* _, ∀ x, m (M.hom x) = r x :=
    ⟨_, Profinite.descend_apply _ M.surjective r fun x hx => Layer.apply_eq_one r ((M.hom_eq_one x).1 hx)⟩
  obtain ⟨f, hc, hf⟩ : ∃ f : M.complex.module →+ Iwasawa p (Layer Φ.kernel), Continuous f ∧
      ∀ x, Layer.mk _ x = 1 → f (classOf M x) = z x :=
    ⟨AddMonoidHom.toMultiplicative.symm m.toMonoidHom, m.continuous, fun x hx => by
      rw [classOf_eq M hx]; exact hm _⟩
  refine ⟨⟨f.toAddHom, fun a v => Iwasawa.map_smul_of_equivariant f hc (fun t => ?_) a⟩, hf⟩
  obtain ⟨u, rfl⟩ := Layer.mk_surjective _ t
  obtain ⟨x, hx, rfl⟩ := exists_classOf M v
  rw [← classOf_conj M u hx, hf x hx, hf _ (by simpa), h.conj u (by simp [hx]), character_apply]

include P in
theorem exists_isCrossed_of_linearForm (f : Module.Dual (Iwasawa p (Layer Φ.kernel)) M.complex.module) :
    ∃ z, IsCrossed (character p (Layer.mk _)) z ∧ ∀ x, Layer.mk _ x = 1 → f (classOf M x) = z x := by
  refine exists_extension P ?_ ?_ (fun x y hx hy => ?_) fun u x hx => ?_
  · rw [span_gen, ← M.complex.span_param]
    exact M.complex.hasDepthGE_param (by norm_num)
  · refine (IsModuleTopology.continuous_of_linearMap f).comp_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 (.congr ?_ fun x => (classOf_eq M x.2).symm))
    exact continuous_toAdd.comp (M.hom.continuous.comp (.subtype_mk (by fun_prop) _))
  · rw [classOf_eq M hx, classOf_eq M hy, classOf_eq M (by simp [hx, hy]), ← map_add, ← toAdd_mul,
      ← map_mul M.hom]
    rfl
  · rw [classOf_conj M u hx, map_smul, smul_eq_mul]

theorem exists_isDual_classOf (v : M.complex.module) :
    ∃ (x : Φ.kernel) (z : _), IsDual (Layer.mk _) z x P ∧ classOf M x = v :=
  let ⟨x, hx, hv⟩ := exists_classOf M v
  ⟨x, (exists_isDual P hx).imp fun _ h => ⟨h, hv⟩⟩

theorem exists_form : ∃ B : M.complex.module → Module.Dual (Iwasawa p (Layer Φ.kernel)) M.complex.module,
    ∀ {z y x}, IsDual (Layer.mk _) z y P → Layer.mk _ x = 1 → B (classOf M y) (classOf M x) = z x := by
  choose y₀ z₀ h₀ hy₀ using exists_isDual_classOf P M
  choose B hB using fun w => (h₀ w).isCrossed.exists_linearForm M
  refine ⟨B, fun {z y x} h hx => ?_⟩
  obtain ⟨z', h'⟩ := exists_isDual P hx
  obtain ⟨f, hf⟩ := h'.isCrossed.exists_linearForm M
  rw [hB _ x hx, h'.skew h, h'.skew (h₀ _), ← hf _ h.eq_one, ← hf _ (h₀ _).eq_one, hy₀]

theorem dvd_of_sum_handle {n : ℕ} (hn : n < g) (a : Fin n → Iwasawa p (Layer Φ.kernel))
    (w : M.complex.module) (h : ∑ i, a i • classOf M (handle P.gen (i.castLE hn.le)) = p • w) (i : Fin n) :
    (p : Iwasawa p (Layer Φ.kernel)) ∣ a i := by
  have := M.complex.isFree
  obtain ⟨e⟩ : Nonempty (Fin g ⊕ Fin g ≃ Fin M.complex.rank) :=
    Fintype.card_eq.1 (by simp [M.rank_eq, two_mul])
  let X (k : Fin g) := Iwasawa.of p (Layer.mk _ (P.gen (.inl k))) - 1
  have hX (k) : ¬(p : Iwasawa p (Layer Φ.kernel)) ∣ X k := by
    simpa [Ideal.mem_span_singleton] using (M.complex.isBasis.reindex e).notMem_span_insert_image
      (span_gen P) (Set.notMem_empty (.inl k))
  obtain ⟨z, hz, hgen⟩ := exists_isCrossed (Layer.mk _) P 0
    (Pi.single (i.castLE hn.le) (X ⟨n, hn⟩) - Pi.single ⟨n, hn⟩ (X (i.castLE hn.le))) <| by
      change X ⬝ᵥ _ = _
      rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm]
      simp
  obtain ⟨f, hf⟩ := hz.exists_linearForm M
  have hf (k : Fin n) : f (classOf M (handle P.gen (k.castLE hn.le))) =
      if k = i then X (k.castLE hn.le) * X ⟨n, hn⟩ else 0 := by
    have : k.castLE hn.le ≠ ⟨n, hn⟩ := Fin.ne_of_lt k.2
    rw [handle, hf _ (by simp), hz.commutator, hgen, hgen]
    simp [X, Pi.single_apply, this]
  have hp := Iwasawa.prime_p p (Layer Φ.kernel)
  exact (hp.dvd_or_dvd ⟨f w, by simpa [hf] using congrArg f h⟩).resolve_right
    (hp.not_dvd_mul (hX (i.castLE hn.le)) (hX ⟨n, hn⟩))

end Pairing

open Pairing in
theorem pairingStep (h : Setting ρ Φ) : PairingStep ρ Φ := by
  intro M
  have hg : 2 < g := h.genus
  obtain ⟨P⟩ : Nonempty (Presentation p g Φ.kernel) :=
    Φ.nonempty_equiv.map fun e => .ofBijective (e.symm : _ →ₜ* Φ.kernel) e.symm.bijective
  obtain ⟨B, hB⟩ := exists_form P M
  have skew (v w) : B v w = -involution (B w v) := by
    obtain ⟨x, z, hx, rfl⟩ := exists_isDual_classOf P M v
    obtain ⟨y, z', hy, rfl⟩ := exists_isDual_classOf P M w
    rw [hB hx hy.eq_one, hB hy hx.eq_one, hy.skew hx]
  have surjective : Surjective B := fun f => by
    obtain ⟨z, hz, hf⟩ := exists_isCrossed_of_linearForm P M f
    obtain ⟨y, hy⟩ := hz.exists_isDual P (Layer.mk_surjective _)
    refine ⟨classOf M y, LinearMap.ext fun v => ?_⟩
    obtain ⟨x, hx, rfl⟩ := exists_classOf M v
    rw [hB hy hx, hf x hx]
  have injective : Injective B := fun w w' hw =>
    (Module.bijective_dual_eval (Iwasawa p (Layer Φ.kernel)) _).1 <| LinearMap.ext <|
      surjective.forall.2 fun v => by simp only [Module.Dual.eval_apply, skew v, hw]
  obtain ⟨form, hform⟩ : ∃ form : M.complex.module →+ M.complex.module →+ Iwasawa p (Layer Φ.kernel),
      ∀ v w, form v w = B w v :=
    ⟨.mk' (fun v => .mk' (B · v) fun w w' => by
      rw [skew (w + w'), skew w, skew w', map_add, map_add, neg_add])
      fun v v' => AddMonoidHom.ext fun w => map_add (B w) v v', fun _ _ => rfl⟩
  refine ⟨form, ?_, ?_, fun f => ?_, fun e v w => ?_, _, fun i j => ?_, dvd_of_sum_handle P M hg⟩ <;>
    simp only [hform]
  · exact fun a v w => (B w).map_smul a v
  · exact skew
  · simpa only [LinearMap.ext_iff] using Bijective.existsUnique ⟨injective, surjective⟩ f
  · obtain ⟨x, hx, rfl⟩ := exists_classOf M v
    obtain ⟨y, z, hy, rfl⟩ := exists_isDual_classOf P M w
    have hc (e : Φ.group) : Continuous (MulAut.conjNormal e : MulAut Φ.kernel) :=
      .subtype_mk (by fun_prop : Continuous fun x : Φ.kernel => e * x * e⁻¹) _
    let φ : Φ.kernel ≃ₜ* Φ.kernel := ⟨MulAut.conjNormal e, hc e, hc e⁻¹⟩
    rw [← classOf_conjNormal M e hx, ← classOf_conjNormal M e hy.eq_one, hB hy hx,
      ← degree_conj P (by omega) h.liesOver]
    refine (hB (x := φ x) (hy.map φ (Layer.conjugateEquiv e (by simp)) fun _ => rfl)
      (mk_conjNormal e hx)).trans ?_
    rw [φ.symm_apply_apply]
    rfl
  · obtain ⟨z, hz, h₀⟩ := exists_isDual_handle (Layer.mk _) P (j.castLE hg.le)
    rw [hB hz (by simp [handle]), h₀]

end MainClauses.AnabelianReciprocity.Tower.Exact
