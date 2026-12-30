import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension Topology Filter
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E]
  {χ : B →* ℤ_[p]ˣ} (X : Mx χ 0 r P E)
private theorem exists_inclusion_eq_conj (e : E) (q : P) : ∃ y, X.j y = e * X.j q * e⁻¹ := (X.ex _).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
private def meF (e : E) (q : P) : P := (exists_inclusion_eq_conj X e q).choose
private theorem inclusion_extensionConj (e : E) (q : P) : X.j (meF X e q) = e * X.j q * e⁻¹ := (exists_inclusion_eq_conj X e q).choose_spec
private def extensionConjAut (e : E) : MulAut P where
  toFun := meF X e
  invFun := meF X e⁻¹
  left_inv q := X.inj (by simp [inclusion_extensionConj, mul_assoc])
  right_inv q := X.inj (by simp [inclusion_extensionConj, mul_assoc])
  map_mul' x y := X.inj (by simp [inclusion_extensionConj, mul_assoc])
private theorem inclusion_extensionConjAut (e : E) (q : P) : X.j (extensionConjAut X e q) = e * X.j q * e⁻¹ := inclusion_extensionConj X e q
variable [Pf P] [Pf E]
private theorem continuous_extensionConj : Continuous fun x : E × P => meF X x.1 x.2 :=
  (X.j.continuous.isClosedEmbedding X.inj).isEmbedding.continuous_iff.2 (by
    show Continuous fun x : E × P => X.j (meF X x.1 x.2)
    simp only [inclusion_extensionConj]; fun_prop)
private theorem extensionConjAut_standard_cusp (e : E) (i) : ∃ i' q, ∀ t, extensionConjAut X e (X.S.c i (ofAdd t)) = q * X.S.c i' (ofAdd (χ (X.π e) * t)) * q⁻¹ := by
  obtain ⟨i', h⟩ := (X.mark e _ (inclusion_extensionConjAut X e)).1 i
  obtain ⟨q, h⟩ := isConj_iff.1 h
  refine ⟨i', q, fun t => ?_⟩
  have c := fun i => (X.S.c i).continuous
  have d : Continuous (extensionConjAut X e) := (continuous_extensionConj X).comp (Continuous.prodMk_right e)
  refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq (d.comp ((c i).comp continuous_ofAdd)) (by
    have := (c i').comp (continuous_ofAdd.comp (continuous_const_mul (χ (X.π e) : ℤ_[p])))
    exact (continuous_const.mul this).mul continuous_const)) fun n => ?_
  rw [mul_comm _ (n : ℤ_[p]), ← nsmul_eq_mul, ← nsmul_one, ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, map_pow, ← h, conj_pow]
private def extensionCuspAction (e : E) (a : Cusp₂ X.S) : Cusp₂ X.S := ⟨fun t => extensionConjAut X e (a.1 (χ (X.π e⁻¹) * t)), by
  obtain ⟨i, y, h⟩ := a.2
  obtain ⟨i', q, k⟩ := extensionConjAut_standard_cusp X e i
  exact ⟨i', extensionConjAut X e y * q, fun t => by simp [h, k, mul_assoc]⟩⟩
private theorem extensionCuspAction_mul (e e' : E) (a : Cusp₂ X.S) : extensionCuspAction X (e * e') a = extensionCuspAction X e (extensionCuspAction X e' a) :=
  Subtype.ext (funext fun t => X.inj (by simp [extensionCuspAction, inclusion_extensionConjAut, mul_assoc]))
private theorem extensionCuspAction_one (a : Cusp₂ X.S) : extensionCuspAction X 1 a = a := Subtype.ext (funext fun t => X.inj (by simp [extensionCuspAction, inclusion_extensionConjAut]))
private def meK : E →* CuspidalAut X.S := MonoidHom.mk' (fun e => ⟨(extensionConjAut X e, χ (X.π e), ⟨extensionCuspAction X e, extensionCuspAction X e⁻¹, fun a => by simp [← extensionCuspAction_mul, extensionCuspAction_one], fun a => by simp [← extensionCuspAction_mul, extensionCuspAction_one]⟩),
    (continuous_extensionConj X).comp (Continuous.prodMk_right e), (continuous_extensionConj X).comp (Continuous.prodMk_right e⁻¹), fun a t => by simp [extensionCuspAction]⟩)
  fun e e' => Subtype.ext (Prod.ext (MulEquiv.ext fun q => X.inj (by simp [inclusion_extensionConjAut, mul_assoc])) (Prod.ext (by simp) (Equiv.ext (extensionCuspAction_mul X e e'))))
omit [Pf P] [Pf E] in
private theorem extensionConj_one (q : P) : meF X 1 q = q := X.inj (by simp [inclusion_extensionConj])
variable {X} {O : Subgroup P}
private theorem eventually_extensionConj_mem (o : IsOpen (O : Set P)) : ∀ᶠ e in 𝓝 (1 : E), ∀ q ∈ (O : Set P), meF X e q ∈ O :=
  (O.isClosed_of_isOpen o).isCompact.eventually_forall_of_forall_eventually fun q m =>
    (continuous_extensionConj X).continuousAt.eventually_mem (o.mem_nhds (by simpa [extensionConj_one] using m))
private theorem eventually_sameCuspClass_or (o : IsOpen (O : Set P)) (k : LayerProperties X.S O) {a c : Cusp₂ X.S} (h : ¬ SameCuspClass O c a) :
    ∀ᶠ e in 𝓝 (1 : E), SameCuspClass O ((meK X e).1.2.2 a) a ∨ SameCuspClass O ((meK X e).1.2.2 a) c := by
  have d : ContinuousAt (fun e => meF X e (gn O a)) 1 := ((continuous_extensionConj X).comp (Continuous.prodMk_left _)).continuousAt
  have f : ContinuousAt (fun e => ps O a c (meF X e (gn O a))) 1 :=
    ContinuousAt.comp (by rw [extensionConj_one]; exact (k.ps a c).1.continuousAt (o.mem_nhds (k.gm a))) d
  filter_upwards [eventually_extensionConj_mem (X := X) o, f.eventually_ne (y := 0) (by simp [extensionConj_one, (k.ps a c).2.2, dv, SameCuspClass.rfl, mt SameCuspClass.symm h])] with e l n
  by_contra z
  rw [not_or] at z
  obtain ⟨i, g, -⟩ := k.cusp a
  obtain ⟨j, -, u, v⟩ := k.cusp ((meK X e).1.2.2 a)
  have w : meF X e (gn O a) = _ := g ▸ (meK X e).2.2.2 a (p ^ i)
  obtain ⟨t, s⟩ := (u _).1 (w ▸ l _ (k.gm a))
  exact n (by rw [w, s, v _ _ _ (k.ps a c)]; simp [dv, z.1, z.2])
private theorem eventually_cuspidalAut_keeps_classes (g : IsGenusZeroSubgroup X.S O) (k : LayerProperties X.S O) : ∀ᶠ e in 𝓝 (1 : E), CuspidalAut.PreservesLayerAndCuspClasses (meK X e) O := by
  obtain ⟨T, -, t, -⟩ := g.2
  have w : ∀ a ∈ T, ∀ᶠ e in 𝓝 (1 : E), SameCuspClass O ((meK X e).1.2.2 a) a := fun a _ => by
    obtain ⟨b, h, -⟩ := g.third a a
    obtain ⟨c, h', h''⟩ := g.third a b
    filter_upwards [eventually_sameCuspClass_or g.1 k h, eventually_sameCuspClass_or g.1 k h'] with e x y
    exact x.elim id fun x => y.elim id fun y => (h'' (y.symm.trans x)).elim
  have l := eventually_extensionConj_mem (X := X) g.1
  filter_upwards [(eventually_all_finset T).2 w, l, (continuous_inv.tendsto' (1 : E) 1 inv_one).eventually l] with e x y z
  refine ⟨le_antisymm (Subgroup.map_le_iff_le_comap.2 y) fun q m => ⟨_, z q m, (extensionConjAut X e).apply_symm_apply q⟩, fun a => ?_⟩
  obtain ⟨b, ⟨m, s, u, rfl⟩, -⟩ := t a
  rw [CuspidalAut.smul]
  exact (SameCuspClass.trans ⟨_, y s u, rfl⟩ (x b m)).trans (SameCuspClass.symm ⟨s, u, rfl⟩)
theorem cuspidalActionExists_of_layersGenusZero (ly : LayersGenusZero) : CuspidalActionExists := fun p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ => ⟨meK X, fun e => ⟨inclusion_extensionConjAut X e, rfl⟩, fun O l => isOpen_iff_mem_nhds.2 fun e h => by
  filter_upwards [((continuous_const_mul e⁻¹).tendsto' e 1 (inv_mul_cancel e)).eventually (eventually_cuspidalAut_keeps_classes (ly p n P X.S O l).1 (ly p n P X.S O l).2.1)] with x k
  rw [← mul_inv_cancel_left e x, map_mul]
  exact ⟨by rw [CuspidalAut.mp_mul, k.1, h.1], fun a => (h.2 _).trans (k.2 a)⟩⟩
end ProPGrothendieck.AbsoluteGenusZero
