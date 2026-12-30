import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.EqualRankValueAtZero
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.WhittakerModels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Locality

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top Locality Models
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)
namespace Injective
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

def Conj (V : Type) : Type := V
instance : AddCommGroup (Conj V) := ‹AddCommGroup V›
instance : Module ℂ (Conj V) := Module.compHom V (starRingEnd ℂ)
def conjRep (π : Representation ℂ (GLv v n) V) : Representation ℂ (GLv v n) (Conj V) where
  toFun h := ⟨⟨π h, (π h).map_add⟩, fun a x => (π h).map_smul (conj a) x⟩
  map_one' := LinearMap.ext fun x => DFunLike.congr_fun π.map_one x
  map_mul' g h := LinearMap.ext fun x => DFunLike.congr_fun (π.map_mul g h) x
def conjMap {X : Type} (i : V →ₗ[ℂ] X → ℂ) : Conj V →ₗ[ℂ] X → ℂ where
  toFun x g := conj (i x g)
  map_add' x y := funext fun g => (congrArg (fun φ : X → ℂ => conj (φ g)) (i.map_add x y)).trans (map_add _ _ _)
  map_smul' a x := funext fun g => (congrArg (fun φ : X → ℂ => conj (φ g)) (i.map_smul (conj a) x)).trans (by simp)
theorem conj_smul (a : ℂ) (x : V) : @Eq V (a • x) (conj a • show Conj V from x) := by
  show _ = conj (conj a) • x
  rw [conj_conj]
theorem conjRep_irr {π : Representation ℂ (GLv v n) V} (h : π.IsIrreducible) : (conjRep π).IsIrreducible := by
  let e : Subrepresentation (conjRep π) ≃o Subrepresentation π :=
    { toFun := fun U => ⟨⟨U.1.toAddSubmonoid, fun a x m => (conj_smul a x).symm ▸ U.1.smul_mem (conj a) m⟩, U.2⟩
      invFun := fun U => ⟨⟨U.1.toAddSubmonoid, fun a x m => U.1.smul_mem (conj a) m⟩, U.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder
theorem component {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) (hf : Eigen f) : IsComponent (bar f) (conjRep π) (conjMap i) :=
  ⟨conjRep_irr c.irr, fun h x g => congrArg conj (c.comm h x g), fun x hx => bar_cl hf (c.cl x hx)⟩
theorem mem_conj (L : Place v) {π : Representation ℂ (GLv v n) V} {W} : W ∈ whittakerModel (conjRep π) L.ψ⁻¹ ↔ ∃ W' ∈ whittakerModel π L.ψ, W = fun g => conj (W' g) := by
  have e x : L.ψ⁻¹ x = conj (L.ψ x) := by rw [AddChar.inv_apply', inv_eq_conj (L.self.norm x)]
  constructor
  · rintro ⟨Λ, x, h, rfl⟩
    exact ⟨_, ⟨⟨⟨fun y => conj (Λ y), fun y z => (congrArg conj (Λ.map_add y z)).trans (map_add _ _ _)⟩, fun a y =>
      (congrArg (fun z => conj (Λ z)) (conj_smul a y)).trans ((congrArg conj (Λ.map_smul (conj a) y)).trans (by simp))⟩, x, fun u y hu => (congrArg conj (h u y hu)).trans (by rw [e, map_mul, conj_conj]; rfl), rfl⟩,
      funext fun g => (conj_conj _).symm⟩
  · rintro ⟨_, ⟨Λ, x, h, rfl⟩, rfl⟩
    exact ⟨⟨⟨fun y => conj (Λ y), fun y z => (congrArg conj (Λ.map_add y z)).trans (map_add _ _ _)⟩, fun a y => (congrArg conj (Λ.map_smul (conj a) y)).trans (by simp)⟩, x,
      fun u y hu => (congrArg conj (h u y hu)).trans (by rw [e, map_mul]; rfl), rfl⟩

variable [AdeleTopologyProperties K]
theorem equiv {f : Form K} {π : Representation ℂ (GLv v f.n) V} {π' : Representation ℂ (GLv v f.n) V'} {i} (c : IsComponent f π i) (irr : π'.IsIrreducible) (ad : IsAdmissible π')
    (l : V' → Module.Dual ℂ V) (add : ∀ a y y' x, l (a • y + y') x = conj a * l y x + l y' x) (inv : ∀ h y x, l (π' h y) (π h x) = l y x) {y₀ x₀} (ne : l y₀ x₀ ≠ 0) : Nonempty (π.Equiv π') := by
  have A := s_coeffs K (s_model K) f v V π i c
  have l0 x : l 0 x = 0 := by simpa using add 1 0 0 x
  obtain ⟨b, hb, bi⟩ := A.form
  have can h x : π h (π h⁻¹ x) = x := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have sm y : SmoothVector π.dual (l y) := Model.smooth (mem_of_superset ((ad.1 y).mem_nhds (show π' 1 y = y by simp)) fun h (hh : π' h y = y) =>
    LinearMap.ext fun x => show l y (π h⁻¹ x) = l y x by rw [← inv h, hh, can])
  choose T hT using fun y => (A.riesz _).1 (sm y)
  simp only [← hb] at hT
  have ext y y' (h : ∀ x, b.inner y x = b.inner y' x) : y = y' := sub_eq_zero.1 (b.definite _ (by
    have := b.add_left (y - y') y' (y - y')
    rw [sub_add_cancel] at this
    linear_combination h (y - y') - this))
  let L : V' →ₗ[ℂ] V := ⟨⟨T, fun y y' => ext _ _ fun x => by rw [b.add_left, ← hT, ← hT, ← hT]; simpa using add 1 y y' x⟩, fun a y => ext _ _ fun x => by
    rw [RingHom.id_apply, b.smul_left, ← hT, ← hT]; simpa [l0] using add a y 0 x⟩
  let E : π'.IntertwiningMap π := ⟨L, fun h => LinearMap.ext fun y => ext (T (π' h y)) (π h (T y)) fun x => by
    rw [← can h x, bi, ← hT, ← hT, inv]⟩
  have := c.irr
  refine ⟨(E.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero E).resolve_right fun e => ne ?_)).symm⟩
  have z : T y₀ = 0 := by
    have : E y₀ = 0 := by rw [e]; rfl
    exact this
  have := b.smul_left (0 : V) x₀ 0
  rw [hT, z]
  simpa using this

theorem whittaker {ψ} {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) {Λ} (h : Functional π ψ Λ) (x : V) :
    IsWhittaker ψ (WeightedShifting.coef π Λ x) ∧ ∀ z g, ‖WeightedShifting.coef π Λ x (g * blockScalarDiagonal f.n z)‖ = ‖WeightedShifting.coef π Λ x g‖ := by
  refine ⟨⟨h.left x, (smooth c x).imp fun t ht => ⟨ht.1, smoothOfLevel_coef ht.2⟩⟩, fun z g => ?_⟩
  by_cases x0 : x = 0
  · simp [x0, WeightedShifting.coef]
  obtain ⟨η, hη⟩ := Twists.exists_centre f
  rw [WeightedShifting.coef, map_mul, Module.End.mul_apply, show π (blockScalarDiagonal f.n z) x = cu η v z • x from Model.inj c (funext fun g => by rw [c.comm, Twists.centre hη (c.cl x x0), map_smul]; rfl),
    map_smul, map_smul, norm_smul, cu, hη.1.abs, one_mul, WeightedShifting.coef]

omit [AdeleTopologyProperties K] in
theorem lims {L : Place v} {π : Representation ℂ (GLv v n) V} {π' : Representation ℂ (GLv v n) V'} {β ε} (H : HasFactors L.μ L.ψ L.ϖ le_rfl (rankinSelbergData (whittakerModel π L.ψ) (whittakerModel (conjRep π') L.ψ⁻¹)) β ε)
    {Λ Λ'} (h : Functional π L.ψ Λ) (h' : Functional π' L.ψ Λ') {x y} (w : IsWhittaker L.ψ (WeightedShifting.coef π Λ x)) (w' : IsWhittaker L.ψ (WeightedShifting.coef π' Λ' y)) (Φ) (T : Test Φ) :
    ∃ a, Lim L β (prod (WeightedShifting.coef π Λ x) (WeightedShifting.coef π' Λ' y) Φ) a := by
  obtain ⟨F, -, r, -⟩ := H.equation ⟨_, _, Φ⟩ ⟨⟨Λ, x, h, rfl⟩, (mem_conj L).2 ⟨_, ⟨Λ', y, h', rfl⟩, rfl⟩, T⟩
  exact ⟨_, of_ratio (smoothUnipotentInvariant_prod w w' T) (by rw [← left_eq]; exact r)⟩
end Injective
open Injective

theorem s_injective (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h23 : St_invariant K) (h21 : St_factors K) (h24 : St_rootsUnique K) : St_injective K :=
    fun P dg R i l n hn φ φ' hφ hφ' v V V' _ _ _ _ π π' j j' p t c c' pl hR => by
  beta_reduce at hR
  have ur := P.2.2.2.1.1.1
  have e := (s_model K _ v _ _ _ c).1
  have e' := (s_model K _ v _ _ _ c').1
  obtain ⟨L, hL⟩ := exists_standard' K
  obtain ⟨_, H⟩ := factors (h21 P) (L v) (hL v) (by exact le_refl n) c (component c' e')
  obtain ⟨_, H1⟩ := factors (h21 P) (L v) (hL v) (by exact le_refl n) c (component c e)
  obtain ⟨_, H2⟩ := factors (h21 P) (L v) (hL v) (by exact le_refl n) c' (component c' e')
  obtain ⟨F, f, g⟩ := pair ur i l e e' pl
  obtain ⟨F1, f1, g1⟩ := pair ur i l e e pl
  obtain ⟨F2, f2, g2⟩ := pair ur i l e' e' pl
  rw [h24 dg p t v _ _ _ _ pl (fun x hx => by rw [g x hx, g1 x hx, ← hR x hx]) f1 f] at H1
  rw [h24 dg p t v _ _ _ _ pl (fun x hx => by rw [g x hx, g2 x hx, ← hR x hx]) f2 f] at H2
  generalize lr _ v = β at H H1 H2
  generalize L v = L at H H1 H2
  obtain ⟨F, ⟨⟨_, W', Φ⟩, ⟨⟨Λ, x₀, hΛ, rfl⟩, hW, T⟩, r⟩, F0⟩ : ∃ F ∈ {F | ∃ d ∈ rankinSelbergData (whittakerModel π L.ψ) (whittakerModel (conjRep π') L.ψ⁻¹), IsRatio L.μ L.ϖ n β (d.left le_rfl) F}, F 0 ≠ 0 := by
    by_contra! h
    exact one_ne_zero (α := ℂ) (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ℂ => ℂ) 0)) |>.2 h (H.left.ge Locality.one_mem) :)
  obtain ⟨_, ⟨Λ', y₀, hΛ', rfl⟩, rfl⟩ := (mem_conj L).1 hW
  have w := whittaker c hΛ
  have w' := whittaker c' hΛ'
  have ex x y := lims H hΛ hΛ' (w x).1 (w' y).1
  have T1 : Test (ballTruncatedRowCharacter L.ψ 1 (0 : Fin n → kv v) 0) := isLocallyConstant_hasCompactSupport_wave L _ _ _
  choose b hb using fun x y => ex x y _ T1
  have val x y Φ (T : Test Φ) a (h : Lim L β (prod (WeightedShifting.coef π Λ x) (WeightedShifting.coef π' Λ' y) Φ) a) : a = Φ 0 * b x y := by
    obtain ⟨d, hd⟩ := ex x y _ (T1.add T (-Φ 0))
    have := (hb x y).add h hd (-Φ 0) fun g => by simp only [prod]; ring
    rw [vanish h23 (w x).2 (w' y).2 (lims H1 hΛ hΛ (w x).1 (w x).1) (lims H2 hΛ' hΛ' (w' y).1 (w' y).1) (T1.add T _) (by simp [ballTruncatedRowCharacter]) hd] at this
    linear_combination -this
  have lin a x x' y : b (a • x + x') y = a * b x y + b x' y := (hb x y).add (hb x' y) (hb _ y) a fun g => by simp [prod, WeightedShifting.coef]; ring
  have b0 y : b 0 y = 0 := by simpa using lin 1 0 0 y
  refine equiv c c'.irr (s_model K _ v _ _ _ c').2.adm (fun y => ⟨⟨(b · y), fun x x' => by simpa using lin 1 x x' y⟩, fun a x => by simpa [b0] using lin a x 0 y⟩)
    (fun a y y' x => (hb x y).add (hb x y') (hb x _) _ fun g => by simp [prod, WeightedShifting.coef]; ring) (fun h y x => ?_) (y₀ := y₀) (x₀ := x₀) ?_
  · obtain ⟨d, hd⟩ := ex (π h x) (π' h y) _ (T1.move h)
    exact Eq.trans (by simpa [ballTruncatedRowCharacter] using (val _ _ _ (T1.move h) d hd).symm) ((hb x y).move h23 hd h fun g => by simp [prod, WeightedShifting.coef, lastRow_mul₂])
  · exact right_ne_zero_of_mul (val x₀ y₀ Φ T _ (of_ratio (smoothUnipotentInvariant_prod (w _).1 (w' _).1 T) (by rw [← left_eq]; exact r)) ▸ F0)

end GeneralLinearForms.Pairs
